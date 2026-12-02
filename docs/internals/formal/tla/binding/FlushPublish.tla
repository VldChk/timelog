---------------------------- MODULE FlushPublish ----------------------------
(***************************************************************************)
(* tl_flush() waiting for a compaction publish (F-214 option C), beside   *)
(* the worker's own flushes and publishes. Code at 5476c3e, the same at  *)
(* 6ce7dbb in every cited line.                                           *)
(*                                                                         *)
(* F = the thread in tl_flush() (core/src/tl_timelog.c:1082-1170).        *)
(* W = the maintenance worker (tl__maint_worker_entry, :1742-1889): its    *)
(*     tl__flush_one() (:1058-1080) and tl_compact_one() ->               *)
(*     tl_compact_publish() (core/src/maint/tl_compaction.c:1179-1268).   *)
(* writer_mu and memtable_mu are abstracted: every holder of them is      *)
(* short and takes no lock to their left, so they add no wait edge here.  *)
(*                                                                         *)
(* BUG selects a seeded defect:                                            *)
(*   "none"          the landed code                                       *)
(*   "dec_after_unlock"  publish_unlock_flush lowers publish_waiting and  *)
(*                   broadcasts after TL_UNLOCK_FLUSH (lost wakeup)        *)
(*   "if_not_while"  flush_let_publish_first waits with `if`, not `while`  *)
(*   "raise_after_lock" the publish raises publish_waiting only after it  *)
(*                   holds flush_mu (1.4.0's unfair hand-off, F-214)       *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS NMem,     \* memruns F's drain publishes
          NComp,    \* compaction publishes by W
          NWFlush,  \* memruns W's tl__flush_one publishes
          SPUR,     \* allow spurious condvar wakeups
          BUG

VARIABLES mu,        \* flush_mu: "F", "W" or "none"
          waiting,   \* tl->publish_waiting
          cvF,       \* F on publish_done: "no", "wait" (in the wait set), "woken"
          pcF, pcW,
          fdone, cdone, wfdone,
          sinceReq   \* F's publishes since W raised publish_waiting, -1 when none raised

vars == <<mu, waiting, cvF, pcF, pcW, fdone, cdone, wfdone, sinceReq>>

Init == /\ mu = "none" /\ waiting = 0 /\ cvF = "no"
        /\ pcF = "lock" /\ pcW = "idle"
        /\ fdone = 0 /\ cdone = 0 /\ wfdone = 0 /\ sinceReq = -1

(* ---------------- F: tl_flush ---------------- *)
\* tl_timelog.c:1087 TL_LOCK_FLUSH
FLock == /\ pcF = "lock" /\ mu = "none"
         /\ mu' = "F" /\ pcF' = "check"
         /\ UNCHANGED <<waiting, cvF, pcW, fdone, cdone, wfdone, sinceReq>>

\* :1047-1049 while (publish_waiting != 0) tl_cond_wait(&publish_done, &flush_mu)
\* (the top of every iteration of the drain loop, :1093)
\* the load of publish_waiting and pthread_cond_wait's atomic enqueue+unlock
\* are two steps: a wake-up between them is lost unless the waker holds flush_mu
FCheck == /\ pcF = "check" /\ mu = "F"
          /\ pcF' = IF waiting # 0 THEN "enq"
                     ELSE IF fdone < NMem THEN "pub" ELSE "unlock"
          /\ UNCHANGED <<mu, cvF, waiting, pcW, fdone, cdone, wfdone, sinceReq>>

FEnq == /\ pcF = "enq" /\ mu = "F"
        /\ mu' = "none" /\ cvF' = "wait" /\ pcF' = "wait"
        /\ UNCHANGED <<waiting, pcW, fdone, cdone, wfdone, sinceReq>>

\* pthread_cond_wait's return: reacquire flush_mu once woken
FReacq == /\ pcF = "wait" /\ cvF = "woken" /\ mu = "none"
          /\ mu' = "F" /\ cvF' = "no"
          /\ pcF' = IF BUG = "if_not_while"
                      THEN (IF fdone < NMem THEN "pub" ELSE "unlock")
                      ELSE "check"
          /\ UNCHANGED <<waiting, pcW, fdone, cdone, wfdone, sinceReq>>

\* :1094-1156 seal + peek + flush_one_memrun -> flush_publish, under flush_mu
FPub == /\ pcF = "pub" /\ mu = "F"
        /\ fdone' = fdone + 1
        /\ sinceReq' = IF sinceReq >= 0 THEN sinceReq + 1 ELSE sinceReq
        /\ pcF' = "check"
        /\ UNCHANGED <<mu, waiting, cvF, pcW, cdone, wfdone>>

\* :1158 TL_UNLOCK_FLUSH after the loop's break
FUnlock == /\ pcF = "unlock" /\ mu = "F"
           /\ mu' = "none" /\ pcF' = "done"
           /\ UNCHANGED <<waiting, cvF, pcW, fdone, cdone, wfdone, sinceReq>>

Spurious == /\ SPUR /\ cvF = "wait" /\ cvF' = "woken"
            /\ UNCHANGED <<mu, waiting, pcF, pcW, fdone, cdone, wfdone, sinceReq>>

(* ---------------- W: the worker ---------------- *)
\* the worker's choice of step: a flush (tl_timelog.c:1828-1836) or a compaction (:1858-1862)
WIdle == /\ pcW = "idle"
         /\ \/ /\ wfdone < NWFlush /\ pcW' = "fl_lock"
            \/ /\ cdone < NComp /\ pcW' = "merge"
            \/ /\ wfdone = NWFlush /\ cdone = NComp /\ pcW' = "done"
         /\ UNCHANGED <<mu, waiting, cvF, pcF, fdone, cdone, wfdone, sinceReq>>

\* tl__flush_one: tl_timelog.c:1061 TL_LOCK_FLUSH, publish, :1078 TL_UNLOCK_FLUSH (no hand-off wait)
WFlLock == /\ pcW = "fl_lock" /\ mu = "none"
           /\ mu' = "W" /\ pcW' = "fl_pub"
           /\ UNCHANGED <<waiting, cvF, pcF, fdone, cdone, wfdone, sinceReq>>
WFlPub == /\ pcW = "fl_pub" /\ mu = "W"
          /\ wfdone' = wfdone + 1 /\ mu' = "none" /\ pcW' = "idle"
          /\ UNCHANGED <<waiting, cvF, pcF, fdone, cdone, sinceReq>>

\* tl_compact_select + tl_compact_merge: no flush_mu
\* the publish asks for flush_mu right after this step: with raise_after_lock
\* the request is the lock itself, so the count of F publishes starts here
WMerge == /\ pcW = "merge"
          /\ pcW' = IF BUG = "raise_after_lock" THEN "lock" ELSE "raise"
          /\ sinceReq' = IF BUG = "raise_after_lock" THEN 0 ELSE sinceReq
          /\ UNCHANGED <<mu, waiting, cvF, pcF, fdone, cdone, wfdone>>

\* tl_compaction.c:1204 fetch_add(publish_waiting)
WRaise == /\ pcW = "raise"
          /\ waiting' = waiting + 1
          /\ sinceReq' = IF BUG = "raise_after_lock" THEN sinceReq ELSE 0
          /\ pcW' = IF BUG = "raise_after_lock" THEN "swap" ELSE "lock"
          /\ UNCHANGED <<mu, cvF, pcF, fdone, cdone, wfdone>>

\* :1208 TL_LOCK_FLUSH
WLock == /\ pcW = "lock" /\ mu = "none"
         /\ mu' = "W"
         /\ pcW' = IF BUG = "raise_after_lock" THEN "raise" ELSE "swap"
         /\ UNCHANGED <<waiting, cvF, pcF, fdone, cdone, wfdone, sinceReq>>

\* :1209-1244 build (at most twice) + compare/swap under writer_mu, flush_mu held
WSwap == /\ pcW = "swap" /\ mu = "W"
         /\ cdone' = cdone + 1
         /\ pcW' = IF BUG = "dec_after_unlock" THEN "unlock" ELSE "dec"
         /\ UNCHANGED <<mu, waiting, cvF, pcF, fdone, wfdone, sinceReq>>

\* publish_unlock_flush :1180-1181: fetch_sub + broadcast (under flush_mu in the code)
WDec == /\ pcW = "dec"
        /\ (BUG # "dec_after_unlock" => mu = "W")
        /\ waiting' = waiting - 1
        /\ cvF' = IF cvF = "wait" THEN "woken" ELSE cvF
        /\ sinceReq' = -1
        /\ pcW' = IF BUG = "dec_after_unlock" THEN "idle" ELSE "unlock"
        /\ UNCHANGED <<mu, pcF, fdone, cdone, wfdone>>

\* :1182 TL_UNLOCK_FLUSH
WUnlock == /\ pcW = "unlock" /\ mu = "W"
           /\ mu' = "none"
           /\ pcW' = IF BUG = "dec_after_unlock" THEN "dec" ELSE "idle"
           /\ UNCHANGED <<waiting, cvF, pcF, fdone, cdone, wfdone, sinceReq>>

Terminated == /\ pcF = "done" /\ pcW = "done" /\ UNCHANGED vars

FSteps == FLock \/ FCheck \/ FEnq \/ FReacq \/ FPub \/ FUnlock
WSteps == WIdle \/ WFlLock \/ WFlPub \/ WMerge \/ WRaise \/ WLock \/ WSwap \/ WDec \/ WUnlock

Next == FSteps \/ WSteps \/ Spurious \/ Terminated

\* Weak fairness per thread, none on spurious wakeups. A mutex free infinitely
\* often is eventually taken by a thread waiting for it (strong fairness on the
\* acquisitions): without it TLC starves W with endless spurious wake-ups of F.
Spec == Init /\ [][Next]_vars /\ WF_vars(FSteps) /\ WF_vars(WSteps)
        /\ SF_vars(WLock) /\ SF_vars(WFlLock) /\ SF_vars(FLock) /\ SF_vars(FReacq)

\* Weak fairness only, the brief's assumption, for comparison.
SpecWF == Init /\ [][Next]_vars /\ WF_vars(FSteps) /\ WF_vars(WSteps)

(* ---------------- properties ---------------- *)
TypeOK == /\ mu \in {"F", "W", "none"} /\ waiting \in 0..NComp
          /\ cvF \in {"no", "wait", "woken"}

\* F-214: at most one F publish between a raised publish_waiting and its swap
HandOff == sinceReq <= 1

\* a waiting F holds no flush_mu (the wait gives it up)
WaitGivesUp == pcF = "wait" => mu # "F"

\* no lost wakeup, the wait ends: F always finishes
FFinishes == <>(pcF = "done")
WaitEnds == (pcF = "wait") ~> (pcF # "wait")
=============================================================================
