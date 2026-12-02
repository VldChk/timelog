----------------------------- MODULE Backpressure -----------------------------
(***************************************************************************)
(* A write's wait for relief at 6ce7dbb with FW-1's fix: the sealed        *)
(* queue's backpressure, the binding's wait of sealed_wait_ms, the busy    *)
(* policies with the busy flush, the maintenance worker, and               *)
(* tl_maint_stop and tl_maint_start.                                       *)
(* It carries October's M6 to the shipped code, with time: a tick clock    *)
(* that advances only when every thread waits, so a step the code takes at *)
(* once takes no time.                                                     *)
(*                                                                         *)
(* One writer makes calls: append, one chunk, or extend, two chunks of a   *)
(* stream. A chunk is one engine write; its rows are one unit here.        *)
(*                                                                         *)
(* Code, at the lines cited-lines.txt records:                             *)
(*  write    core/src/tl_timelog.c:680-791 the four writes, :657-676       *)
(*           tl__finish_write, :563-635 handle_seal_with_backpressure: the *)
(*           binding opens the engine with sealed_wait_ms 0               *)
(*           (bindings/cpython/src/py_timelog.c:2001-2003), so a seal that *)
(*           finds the queue full returns TL_EBUSY at once                 *)
(*  wait     py_timelog.c:1260-1285 tl_py_unlock_after_write, under the op *)
(*           token; tl_timelog.c:795-827 tl_wait_backpressure;             *)
(*           core/src/delta/tl_memtable.c:960-991 tl_memtable_wait_for_space *)
(*  busy     py_timelog.c:909-938 tl_py_handle_write_ebusy: raise, silent, *)
(*           or flush (:1231-1245 tl_flush under the op token);            *)
(*           :2588-2624 tl_py_finish_batch_insert, :2759-2870 extend's     *)
(*           stream: a busy chunk under raise is noted, the stream goes on *)
(*           and raises once at its end; a flush that fails in tl_flush    *)
(*           asks the worker, tl_timelog.c:1146-1155 and :1185-1200 (FW-1) *)
(*  worker   tl_timelog.c:1742-1890 tl__maint_worker_entry; :1058-1080      *)
(*           tl__flush_one; tl_memtable.c:922-947 the pop signals the wait *)
(*  stop     tl_timelog.c:1965-2013 tl_maint_stop; :1899-1950 tl_maint_start *)
(*                                                                         *)
(* Variant plants one ledger bug from its fix's diff, reverted:            *)
(*  "f031"     F-031, 7bf4990: no wait-free return when no worker runs     *)
(*  "cp2aa4"   CP2A-A-4, 9f64f68: a stop neither signals the wait nor ends *)
(*             its loop                                                    *)
(*  "f031cp2aa4" both: the wait of 1.4.0 (CONC-6)                          *)
(*  "f196"     F-196, 4bc9403: a restart leaves queued runs to the timed   *)
(*             wake-up                                                     *)
(*  "f198"     F-198, b93896c: a failed compaction sleeps the worker       *)
(*  "f022"     F-022, 0f8ceff: a failed delete leaves the tombstones       *)
(*             non-canonical, and the memrun's flush fails forever         *)
(*  "f209"     F-209, 047ee64: a write whose insert was busy and left no   *)
(*             seal pending waits for nothing and reports success          *)
(*  "cpv41"    CP4-V-1, cp4-fix-b: after a relieved wait the insert's busy *)
(*             is dropped                                                  *)
(*  "cp4b3"    CP4-B-3's mutant: a timed-out wait reports success          *)
(*  "f091"     F-091, fixstack 03: a busy chunk under raise ends the stream *)
(*             at once, with the message that every row is stored          *)
(*  "f036"     F-036, e8e0cff: on Windows sealed_wait_ms = UINT32_MAX     *)
(*             waits without end                                           *)
(*  "retry"    a plant, no ledger finding: the busy path writes the chunk  *)
(*             again after the busy flush                                  *)
(*  "fw1"      FW-1, as at 0deec50: a failed busy flush asks the worker    *)
(*             for nothing, so its memrun waits for the timed wake-up      *)
(*                                                                         *)
(* Abstracted: records, the engine's flush and seal (RecordLife checks     *)
(* them), the op token and the locks (WriterLock), the length of a flush   *)
(* or a compaction: each takes no time.                                    *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS Cap,        \* sealed_max_runs
          T,          \* the write's wait, sealed_wait_ms, in ticks
          P,          \* maintenance_wakeup_ms in ticks
          Bk,         \* a failed step's backoff sleep in ticks, at its cap
          NCalls,     \* calls the writer makes; 0 means without bound
          Kinds,      \* a subset of {"append", "extend"}
          Policy,     \* "raise", "silent" or "flush"
          AllowStop,  \* tl_maint_stop and tl_maint_start between any steps
          FlushFails, \* the worker's flush may fail with a transient error (TL_ENOMEM)
          BFlushFails,\* the busy flush's tl_flush may fail so, after its own seal
          FlushHeals, \* a flush retried without end succeeds in the end
          CompFails,  \* a compaction may fail
          InsBusy,    \* an insert may return TL_EBUSY itself (its OOO head flush)
          Sig,        \* a signal may arrive while the write waits or flushes
          Variant

VARIABLES q,        \* the sealed queue: one flag per memrun, TRUE = its flush fails forever
          act,      \* the active memtable holds rows
          full,     \* the active memtable must seal (tl_memtable_should_seal)
          apois,    \* the active tombstones are non-canonical (F-022 only)
          running,  \* maint_running
          shutdown, \* maint_shutdown
          kst,      \* the worker's place in its loop
          fp,       \* flush_pending
          cw,       \* this iteration compacts
          dst,      \* the drain loop's status: "eof", "ok" or "fail"
          kt,       \* ticks to the worker's timed wake-up
          bt,       \* ticks left in the worker's backoff sleep
          cback,    \* a failed compaction backs off (compact_at in the future)
          lastFail, \* the last flush the worker tried failed
          wpc, call, chunk, ibusy, est, stb, stored, busySeen, gt, sig, outcome,
          ncalls, wt, wfail, bad

eng == <<q, act, full, apois>>
wk == <<running, shutdown, kst, fp, cw, dst, kt, bt, cback, lastFail>>
wr == <<wpc, call, chunk, ibusy, est, stb, stored, busySeen, gt, sig, outcome, ncalls, wt, wfail, bad>>
vars == <<eng, wk, wr>>

QFull == Len(q) >= Cap
NCh(c) == IF c = "extend" THEN 2 ELSE 1
Deadline == Variant # "f036"
StopEndsWait == Variant \notin {"cp2aa4", "f031cp2aa4"}
NoWorkerNoWait == Variant \notin {"f031", "f031cp2aa4"}

Init == /\ q = <<>> /\ act = FALSE /\ full = FALSE /\ apois = FALSE
        /\ running = TRUE /\ shutdown = FALSE /\ kst = "idle" /\ fp = FALSE
        /\ cw = FALSE /\ dst = "eof" /\ kt = P /\ bt = 0 /\ cback = FALSE /\ lastFail = FALSE
        /\ wpc = "idle" /\ call = "none" /\ chunk = 0 /\ ibusy = FALSE
        /\ est = "ok" /\ stb = "ok" /\ stored = 0 /\ busySeen = FALSE /\ gt = FALSE
        /\ sig = FALSE /\ outcome = "none" /\ ncalls = 0 /\ wt = 0
        /\ wfail = FALSE /\ bad = FALSE

\* the seal: the active memtable becomes the queue's newest memrun, and the
\* worker is asked to flush (tl__maint_request_flush sets flush_pending)
Seal == /\ q' = Append(q, apois) /\ apois' = FALSE /\ act' = FALSE /\ full' = FALSE
        /\ fp' = TRUE

(* ---------------- the writer ---------------- *)
WCall == /\ wpc = "idle" /\ (NCalls = 0 \/ ncalls < NCalls)
         /\ \E c \in Kinds : call' = c
         /\ chunk' = 1 /\ stored' = 0 /\ busySeen' = FALSE /\ gt' = FALSE /\ sig' = FALSE
         /\ outcome' = "none" /\ wpc' = "ins"
         /\ ncalls' = IF NCalls = 0 THEN ncalls ELSE ncalls + 1
         /\ UNCHANGED <<eng, wk, ibusy, est, stb, wt, wfail, bad>>

\* the engine write under writer_mu: insert, then tl__finish_write's seal
WIns == /\ wpc = "ins"
        /\ \E ib \in (IF InsBusy THEN BOOLEAN ELSE {FALSE}), f \in {full, TRUE} :
             /\ ibusy' = ib /\ stored' = stored + 1
             /\ IF f /\ ~QFull
                  THEN Seal /\ est' = IF ib THEN "busy" ELSE "ok"
                  ELSE /\ act' = TRUE /\ full' = f /\ UNCHANGED <<q, apois, fp>>
                       /\ est' = IF ib \/ f THEN "busy" ELSE "ok"
        /\ wpc' = "bp"
        /\ UNCHANGED <<running, shutdown, kst, cw, dst, kt, bt, cback, lastFail>>
        /\ UNCHANGED <<call, chunk, stb, busySeen, gt, sig, outcome, ncalls, wt, wfail, bad>>

\* tl_py_unlock_after_write and tl_wait_backpressure's checks
WBp == /\ wpc = "bp"
       /\ IF est = "ok" \/ T = 0
            THEN stb' = est /\ wpc' = "post" /\ UNCHANGED <<eng, wt, wfail, fp>>
          ELSE IF (NoWorkerNoWait /\ ~running) \/ (~full /\ Variant # "f209")
            THEN stb' = "busy" /\ wpc' = "post" /\ UNCHANGED <<eng, wt, wfail, fp>>
          ELSE IF ~full          \* f209: nothing to seal, and the seal's OK is returned
            THEN stb' = "ok" /\ wpc' = "post" /\ UNCHANGED <<eng, wt, wfail, fp>>
          ELSE IF ~QFull         \* room already: the wait returns at once, then the seal
            THEN Seal /\ stb' = (IF ibusy /\ Variant # "cpv41" THEN "busy" ELSE "ok")
                 /\ wpc' = "post" /\ UNCHANGED <<wt, wfail>>
          ELSE wt' = T /\ wfail' = lastFail /\ wpc' = "wait"
               /\ UNCHANGED <<eng, stb, fp>>
       /\ UNCHANGED <<running, shutdown, kst, cw, dst, kt, bt, cback, lastFail>>
       /\ UNCHANGED <<call, chunk, ibusy, est, stored, busySeen, gt, sig, outcome, ncalls, bad>>

\* the wait's three ends: a slot freed (the pop signals), a stop, the deadline
WRelief == /\ wpc = "wait" /\ ~QFull
           /\ Seal /\ stb' = IF ibusy /\ Variant # "cpv41" THEN "busy" ELSE "ok"
           /\ wpc' = "post" /\ wt' = 0
           /\ UNCHANGED <<running, shutdown, kst, cw, dst, kt, bt, cback, lastFail>>
           /\ UNCHANGED <<call, chunk, ibusy, est, stored, busySeen, gt, sig, outcome, ncalls, wfail, bad>>
WStopped == /\ wpc = "wait" /\ QFull /\ ~running /\ StopEndsWait
            /\ stb' = "busy" /\ wpc' = "post" /\ wt' = 0
            /\ UNCHANGED <<eng, wk>>
            /\ UNCHANGED <<call, chunk, ibusy, est, stored, busySeen, gt, sig, outcome, ncalls, wfail, bad>>
WTimeout == /\ wpc = "wait" /\ QFull /\ Deadline /\ wt = 0
            /\ stb' = IF Variant = "cp4b3" THEN "ok" ELSE "busy"
            /\ bad' = (bad \/ ~wfail) /\ wpc' = "post"
            /\ UNCHANGED <<eng, wk>>
            /\ UNCHANGED <<call, chunk, ibusy, est, stored, busySeen, gt, sig, outcome, ncalls, wt, wfail>>

\* a Ctrl-C, or another signal's handler, while the write waits or flushes
WSig == /\ Sig /\ wpc \in {"wait", "bflush"} /\ ~sig /\ sig' = TRUE
        /\ UNCHANGED <<eng, wk>>
        /\ UNCHANGED <<wpc, call, chunk, ibusy, est, stb, stored, busySeen, gt, outcome, ncalls, wt, wfail, bad>>

\* after the wait: a pending signal raises (the chunk is stored), else the busy policy
WPost == /\ wpc = "post"
         /\ gt' = (gt \/ ibusy \/ full)     \* the chunk's truth: its insert or its seal was busy
         /\ IF sig THEN outcome' = "kbi" /\ wpc' = "end" /\ UNCHANGED busySeen
            ELSE IF stb = "busy" /\ Policy = "raise" /\ (call = "append" \/ Variant = "f091")
              THEN outcome' = "busy" /\ wpc' = "end" /\ UNCHANGED busySeen
            ELSE IF stb = "busy" /\ Policy = "raise"
              THEN busySeen' = TRUE /\ wpc' = "next" /\ UNCHANGED outcome
            ELSE IF stb = "busy" /\ Policy = "flush"
              THEN wpc' = "bflush" /\ UNCHANGED <<outcome, busySeen>>
            ELSE wpc' = "next" /\ UNCHANGED <<outcome, busySeen>>
         /\ UNCHANGED <<eng, wk>>
         /\ UNCHANGED <<call, chunk, ibusy, est, stb, stored, sig, ncalls, wt, wfail, bad>>

\* busy_policy="flush": tl_flush seals the active memtable and flushes the
\* queue, one memrun per step (flush_mu serializes it with the worker). Its
\* own seal asks the worker for nothing; a flush that fails ends it and asks
\* the worker to flush (FW-1's fix), unless Variant "fw1"
BFail == wpc' = "bfdone" /\ fp' = (fp \/ Variant # "fw1") /\ UNCHANGED eng
WBFlush == /\ wpc = "bflush"
           /\ IF act /\ ~QFull
                THEN /\ q' = Append(q, apois) /\ apois' = FALSE /\ act' = FALSE /\ full' = FALSE
                     /\ UNCHANGED <<wpc, fp>>
              ELSE IF Len(q) > 0 /\ Head(q) THEN BFail
              ELSE IF Len(q) > 0
                THEN \E ok \in (IF BFlushFails THEN BOOLEAN ELSE {TRUE}) :
                       IF ok THEN q' = Tail(q) /\ UNCHANGED <<act, full, apois, wpc, fp>>
                             ELSE BFail
              ELSE wpc' = "bfdone" /\ UNCHANGED <<eng, fp>>
           /\ UNCHANGED <<running, shutdown, kst, cw, dst, kt, bt, cback, lastFail>>
           /\ UNCHANGED <<call, chunk, ibusy, est, stb, stored, busySeen, gt, sig, outcome, ncalls, wt, wfail, bad>>
WBDone == /\ wpc = "bfdone"
          /\ IF sig THEN outcome' = "kbi" /\ wpc' = "end" /\ UNCHANGED <<stored, act>>
             ELSE IF Variant = "retry"
                    THEN stored' = stored + 1 /\ act' = TRUE /\ wpc' = "next" /\ UNCHANGED outcome
                    ELSE wpc' = "next" /\ UNCHANGED <<outcome, stored, act>>
          /\ UNCHANGED <<q, full, apois>> /\ UNCHANGED wk
          /\ UNCHANGED <<call, chunk, ibusy, est, stb, busySeen, gt, sig, ncalls, wt, wfail, bad>>
WNext == /\ wpc = "next"
         /\ IF chunk < NCh(call)
              THEN chunk' = chunk + 1 /\ wpc' = "ins" /\ UNCHANGED outcome
              ELSE outcome' = (IF busySeen THEN "busy" ELSE "ret") /\ wpc' = "end"
                   /\ UNCHANGED chunk
         /\ UNCHANGED <<eng, wk>>
         /\ UNCHANGED <<call, ibusy, est, stb, stored, busySeen, gt, sig, ncalls, wt, wfail, bad>>
WEnd == /\ wpc = "end" /\ wpc' = "idle"
        /\ UNCHANGED <<eng, wk>>
        /\ UNCHANGED <<call, chunk, ibusy, est, stb, stored, busySeen, gt, sig, outcome, ncalls, wt, wfail, bad>>

(* ---------------- the worker ---------------- *)
\* the loop's top: a signal, the timed wake-up, or the stop; sample and clear flush_pending
KWake == /\ kst = "idle" /\ (fp \/ kt = 0 \/ shutdown)
         /\ IF shutdown
              THEN kst' = "stopped" /\ UNCHANGED <<fp, kt>>
              ELSE /\ fp' = FALSE /\ kt' = P
                   /\ kst' = IF fp \/ Len(q) > 0 THEN "drain" ELSE "idle"
         /\ dst' = "eof"
         /\ UNCHANGED <<eng, running, shutdown, cw, bt, cback, lastFail>> /\ UNCHANGED wr
\* one turn of the drain loop: flush the oldest memrun while running (:1828-1836)
KDrainOK == /\ kst = "drain" /\ running /\ Len(q) > 0 /\ ~Head(q)
            /\ q' = Tail(q) /\ dst' = "ok" /\ lastFail' = FALSE
            /\ \E cut \in (IF CompFails /\ ~cback THEN BOOLEAN ELSE {FALSE}) :
                  /\ cw' = cut
                  /\ kst' = IF cut THEN "after" ELSE "drain"
            /\ UNCHANGED <<act, full, apois, running, shutdown, fp, kt, bt, cback>> /\ UNCHANGED wr
KDrainFail == /\ kst = "drain" /\ running /\ Len(q) > 0 /\ (Head(q) \/ FlushFails)
              /\ dst' = "fail" /\ kst' = "after" /\ lastFail' = TRUE
              /\ wfail' = (wfail \/ wpc = "wait")
              /\ UNCHANGED <<eng, running, shutdown, fp, cw, kt, bt, cback>>
              /\ UNCHANGED <<wpc, call, chunk, ibusy, est, stb, stored, busySeen, gt, sig, outcome, ncalls, wt, bad>>
KDrainEnd == /\ kst = "drain" /\ (~running \/ Len(q) = 0)
             /\ kst' = "after"
             /\ UNCHANGED <<eng, running, shutdown, fp, cw, dst, kt, bt, cback, lastFail>> /\ UNCHANGED wr
\* a failed flush sleeps the worker; then flush_pending is re-armed if runs wait
KAfter == /\ kst = "after"
          /\ IF dst = "fail" THEN kst' = "sleep" /\ bt' = Bk ELSE kst' = "rearm" /\ UNCHANGED bt
          /\ UNCHANGED <<eng, running, shutdown, fp, cw, dst, kt, cback, lastFail>> /\ UNCHANGED wr
KSleepEnd == /\ kst = "sleep" /\ bt = 0 /\ kst' = "rearm"
             /\ UNCHANGED <<eng, running, shutdown, fp, cw, dst, kt, bt, cback, lastFail>> /\ UNCHANGED wr
KRearm == /\ kst = "rearm"
          /\ fp' = (fp \/ (dst # "eof" /\ Len(q) > 0))
          /\ kst' = "comp"
          /\ UNCHANGED <<eng, running, shutdown, cw, dst, kt, bt, cback, lastFail>> /\ UNCHANGED wr
\* the compaction, if the drain cut in for it and the worker still runs (:1859-1889)
KComp == /\ kst = "comp"
         /\ IF cw /\ running
              THEN \E ok \in (IF CompFails THEN BOOLEAN ELSE {TRUE}) :
                     IF ok \/ Variant # "f198"
                       THEN kst' = "idle" /\ cback' = (cback \/ ~ok) /\ UNCHANGED bt
                       ELSE kst' = "csleep" /\ bt' = Bk /\ UNCHANGED cback
              ELSE kst' = "idle" /\ UNCHANGED <<bt, cback>>
         /\ cw' = FALSE
         /\ UNCHANGED <<eng, running, shutdown, fp, dst, kt, lastFail>> /\ UNCHANGED wr
KCSleepEnd == /\ kst = "csleep" /\ bt = 0 /\ kst' = "idle"
              /\ UNCHANGED <<eng, running, shutdown, fp, cw, dst, kt, bt, cback, lastFail>> /\ UNCHANGED wr

\* tl_maint_stop from another thread: the worker finishes its step and exits;
\* the stop signals the write's wait, which ends when maint_running clears
KStop == /\ AllowStop /\ running
         /\ running' = FALSE /\ shutdown' = TRUE
         /\ UNCHANGED <<eng, kst, fp, cw, dst, kt, bt, cback, lastFail>> /\ UNCHANGED wr
\* tl_maint_start once the join is done: queued runs are flush work (F-196)
KStart == /\ AllowStop /\ kst = "stopped"
          /\ running' = TRUE /\ shutdown' = FALSE /\ kst' = "idle" /\ kt' = P
          /\ fp' = IF Variant = "f196" THEN fp ELSE (fp \/ Len(q) > 0)
          /\ UNCHANGED <<eng, cw, dst, bt, cback, lastFail>> /\ UNCHANGED wr
\* F-022: a delete that returned TL_ENOMEM left the active tombstones non-canonical
Poison == /\ Variant = "f022" /\ ~apois /\ apois' = TRUE
          /\ UNCHANGED <<q, act, full>> /\ UNCHANGED wk /\ UNCHANGED wr

(* ---------------- time ---------------- *)
\* Time passes only while every thread waits: the writer between calls or in
\* its wait with no end enabled, the worker idle, asleep or stopped.
WQuiet == \/ wpc = "idle"
          \/ /\ wpc = "wait" /\ QFull /\ (running \/ ~StopEndsWait)
             /\ (wt > 0 \/ ~Deadline)
KQuiet == \/ kst = "idle" /\ ~fp /\ kt > 0 /\ ~shutdown
          \/ kst \in {"sleep", "csleep"} /\ bt > 0
          \/ kst = "stopped"
Tick == /\ WQuiet /\ KQuiet
        /\ wt' = IF wpc = "wait" /\ wt > 0 /\ Deadline THEN wt - 1 ELSE wt
        /\ kt' = IF kst = "idle" /\ kt > 0 THEN kt - 1 ELSE kt
        /\ bt' = IF kst \in {"sleep", "csleep"} /\ bt > 0 THEN bt - 1 ELSE bt
        /\ cback' = FALSE
        /\ UNCHANGED <<eng, running, shutdown, kst, fp, cw, dst, lastFail>>
        /\ UNCHANGED <<wpc, call, chunk, ibusy, est, stb, stored, busySeen, gt, sig, outcome, ncalls, wfail, bad>>

WSteps == WIns \/ WBp \/ WRelief \/ WStopped \/ WTimeout \/ WPost \/ WBFlush \/ WBDone \/ WNext \/ WEnd
KSteps == KWake \/ KDrainOK \/ KDrainFail \/ KDrainEnd \/ KAfter \/ KSleepEnd \/ KRearm
          \/ KComp \/ KCSleepEnd
Env == WCall \/ WSig \/ KStop \/ KStart \/ Poison
Next == WSteps \/ KSteps \/ Tick \/ Env

\* The writer's steps are strongly fair: a stop that comes and goes without
\* end still ends its wait at one of the times it is signalled. The worker's
\* steps are weakly fair. Time is strongly fair: calls without end do not
\* stop the clock. FlushHeals: a flush the worker retries without end
\* succeeds in the end (a transient failure). No fairness on calls, signals,
\* stops and starts: those are the program's choices.
Spec == /\ Init /\ [][Next]_vars
        /\ SF_vars(WSteps) /\ WF_vars(KSteps) /\ SF_vars(Tick)
        /\ (FlushHeals => SF_vars(KDrainOK))

(* ---------------- properties ---------------- *)
TypeOK == /\ Len(q) <= Cap /\ wt \in 0..T /\ kt \in 0..P /\ bt \in 0..Bk
          /\ stored \in 0..4

\* What a finished call reports, as docs/errors-and-retry-semantics.md reads it:
\* a return or TimelogBusyError means every row of the call is stored; an
\* interrupt carries extend()'s note, or, with none, sends the loader to read
\* the log, which gives the truth.
Reported == IF outcome \in {"ret", "busy"} THEN NCh(call) ELSE stored
RowsAsDocs == wpc = "end" => Reported = stored

\* Under busy_policy="raise" a call raises TimelogBusyError exactly when one of
\* its chunks was busy: its insert, or a seal its wait could not complete.
BusyAsDocs == (wpc = "end" /\ Policy = "raise" /\ outcome \in {"ret", "busy"})
                => ((outcome = "busy") = gt)

\* The writer's wait ends by relief, by a stop at once, or by its deadline
\* only when a flush failed during it, or the worker's last flush before it
\* had failed.
WaitEndsByRelief == ~bad

\* The writer's own liveness, never a bystander's. A call ends. And a writer
\* that waits again and again gets a slot at one of its waits, once the worker
\* runs for good and the worker's own transient flush failures have stopped.
\* A busy flush that keeps failing is not excused, and needs no excuse: each
\* failed flush in it asks the worker, BPi_fw1_live.cfg. A memrun whose
\* flush fails forever is a bug this catches (F-022), and FW-1 restored is
\* another, BPv_fw1_live.cfg.
WriterCallEnds == (wpc # "idle") ~> (wpc = "idle")
WriterGetsRoom == (/\ <>[]running
                   /\ <>[][~(KDrainFail /\ ~Head(q))]_vars
                   /\ []<>(wpc = "wait"))
                  => []<><<WRelief>>_vars
=============================================================================
