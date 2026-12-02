----------------------------- MODULE WriterLock -----------------------------
(***************************************************************************)
(* The waiting writer's lock waits in the binding at 6ce7dbb. It carries   *)
(* October's M1, BindingLocks and BindingGil, to the shipped code: the     *)
(* free-threaded F-001 retry loop, the op token of the long calls (F-002), *)
(* the GIL on GIL builds, stop-the-world on free-threaded builds, and      *)
(* interpreter finalization, which freezes a daemon at its next attach.   *)
(*                                                                         *)
(* W is the writer whose wait the properties are about. L makes long      *)
(* calls under the op token: flush, compact, maint_step, stop_maintenance, *)
(* a write's backpressure wait or busy flush. R is a reader. On GIL builds *)
(* "attached" means holding the GIL.                                       *)
(*                                                                         *)
(* Code, bindings/cpython at 6ce7dbb:                                      *)
(*  TL_PY_LOCK          include/timelogpy/py_timelog.h:349-366: GIL builds *)
(*                      block attached; free-threaded builds try, else     *)
(*                      TL_PY_WAIT_FREE(core_lock) and try again           *)
(*  TL_PY_WAIT_FREE     py_timelog.h:327-341: free-threaded detach,        *)
(*                      acquire, release, re-attach; GIL builds acquire    *)
(*                      and release attached                               *)
(*  tl_py_lock_writable src/py_timelog.c:963-981: core_lock, then wait     *)
(*                      while op_busy for op_lock, then core_lock again    *)
(*  op token            py_timelog.c:989-1002, begin sets op_busy and takes *)
(*                      op_lock attached under core_lock, end clears and   *)
(*                      releases before re-attaching                       *)
(*  long call           py_timelog.c:1197-1226 tl_py_core_call_strict,    *)
(*                      :1231-1245 the busy flush, :1260-1285 the wait     *)
(*  write               py_timelog.c:2523-2528 append: prenote and lock,   *)
(*                      engine call, unlock; then the drain                *)
(*  reader              py_timelog.c:1307-1332: core_lock, pins_enter      *)
(*                      (pin_lock) and the snapshot in one hold;           *)
(*                      release :1350-1362, pins exit and drain            *)
(*  pin_lock            src/py_handle.c:44-54 and include/timelogpy/        *)
(*                      py_compat.h:144-161: spins attached, never parks   *)
(*                      (F-167); PinPark puts back 1.4.0's PyMutex         *)
(*  tp_traverse         py_timelog.c:2333-2362: free-threaded builds read  *)
(*                      handle_ctx with no lock                            *)
(*                                                                         *)
(* Variant plants one ledger bug from its diff:                            *)
(*  "tip"          the code at 6ce7dbb                                     *)
(*  "fourline"     V-FIX-2: the free-threaded waits compiled on GIL builds *)
(*                 too, as fixstack-b's 4-line change had them            *)
(*  "aswritten"    FIXSTACK-1 and FIXSTACK-2: F-001's first fix, try, else *)
(*                 a detached acquire, then re-attach owning core_lock    *)
(*  "opafter"      CP4-C-2: the op token given back after re-attaching    *)
(*  "attachedwait" F-001's lock half reverted: core_lock waited for        *)
(*                 attached on free-threaded builds, as in 1.4.0           *)
(*  "trylocktrav"  F-001's traverse half reverted: tp_traverse try-locks   *)
(*                 core_lock on free-threaded builds                       *)
(* PinPark: F-167 reverted. LongHoldsCore: F-002 reverted, a long call     *)
(* holds core_lock detached and there is no op token.                      *)
(*                                                                         *)
(* Abstracted: the engine (each engine call is one step), payloads, the   *)
(* drain's work beyond its pin_lock hold, close and reopen, time.          *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Build,          \* "gil" or "ft"
          Variant,
          PinPark, LongHoldsCore,
          WithL, WithR,   \* whether L and R exist
          LMax, RMax,     \* most long calls and reads; 0 means without bound
          GCMax,          \* most collections that stop the world, free-threaded only
          WithFin,        \* interpreter finalization may start
          InstantAtomic   \* TRUE: a try never lands inside another waiter's
                          \* instant hold of TL_PY_WAIT_FREE (a timing assumption)

None == "none"
GIL == Build = "gil"
Thr == {"W"} \cup (IF WithL THEN {"L"} ELSE {}) \cup (IF WithR THEN {"R"} ELSE {})

\* The waits compiled, per build and variant.
CoreForm == CASE Variant = "aswritten" -> "owning"
              [] Variant = "attachedwait" -> "plain"
              [] Variant = "fourline" -> "retry"
              [] OTHER -> IF GIL THEN "plain" ELSE "retry"
OpForm == IF ~GIL \/ Variant = "fourline" THEN "det" ELSE "att"
TravLockFree == ~GIL /\ Variant # "trylocktrav"

PyPos == {"idle", "hold"}                                  \* bytecode: a safepoint
AttWait == {"lk_ra", "wf_ra", "ra", "pin_ra", "ra_own", "dr_ra"}   \* detached, waiting to attach

VARIABLES pc, ret, att, susp, core, op, opbusy, pin, stw, trv2, trv3,
          fin, lc, rc, gc, wbusy
vars == <<pc, ret, att, susp, core, op, opbusy, pin, stw, trv2, trv3,
          fin, lc, rc, gc, wbusy>>

Init == /\ pc = [t \in Thr |-> "idle"]
        /\ ret = [t \in Thr |-> "chk"]
        /\ att = [t \in Thr |-> ~GIL]
        /\ susp = [t \in Thr |-> FALSE]
        /\ core = None /\ op = None /\ pin = None /\ opbusy = FALSE
        /\ stw = "none" /\ trv2 = "-" /\ trv3 = "-"
        /\ fin = FALSE /\ lc = 0 /\ rc = 0 /\ gc = 0 /\ wbusy = FALSE

Go(t, p) == pc' = [pc EXCEPT ![t] = p]
SetAtt(t, b) == att' = [att EXCEPT ![t] = b]
\* GIL builds: the GIL is free; both builds: no stop holds the thread, and
\* after finalization started no daemon attaches again (it is frozen there).
CanAttach(t) == /\ ~susp[t]
                /\ ~(fin /\ t # "W")
                /\ GIL => \A u \in Thr : ~att[u]

Locks == <<core, op, opbusy, pin>>
Glob == <<stw, trv2, trv3, fin, lc, rc, gc, wbusy>>

(* ------------- TL_PY_LOCK, then the caller's continuation ret[t] -------- *)
\* A waiter's instant hold: TL_PY_WAIT_FREE took core_lock detached and gives
\* it back at once, py_timelog.h:327-334.
InInstant == core # None /\ pc[core] = "lk_rel"
Lk(t) == /\ pc[t] = "lk" /\ att[t]
         /\ ~(InstantAtomic /\ InInstant)
         /\ IF core = None
              THEN core' = t /\ Go(t, ret[t]) /\ UNCHANGED att
              ELSE IF CoreForm = "plain"
                     THEN Go(t, "lk_blk") /\ UNCHANGED <<core, att>>
                     ELSE Go(t, "lk_acq") /\ SetAtt(t, FALSE) /\ UNCHANGED core
         /\ UNCHANGED <<ret, susp, op, opbusy, pin>> /\ UNCHANGED Glob
LkBlk(t) == /\ pc[t] = "lk_blk" /\ core = None              \* blocked attached
            /\ core' = t /\ Go(t, ret[t])
            /\ UNCHANGED <<ret, att, susp, op, opbusy, pin>> /\ UNCHANGED Glob
LkAcq(t) == /\ pc[t] = "lk_acq" /\ core = None              \* detached blocking acquire
            /\ core' = t /\ Go(t, IF CoreForm = "owning" THEN "lk_ra" ELSE "lk_rel")
            /\ UNCHANGED <<ret, att, susp, op, opbusy, pin>> /\ UNCHANGED Glob
LkRel(t) == /\ pc[t] = "lk_rel" /\ core' = None /\ Go(t, "lk_ra")
            /\ UNCHANGED <<ret, att, susp, op, opbusy, pin>> /\ UNCHANGED Glob
LkRa(t) == /\ pc[t] = "lk_ra" /\ CanAttach(t) /\ SetAtt(t, TRUE)
           /\ Go(t, IF CoreForm = "owning" THEN ret[t] ELSE "lk")
           /\ UNCHANGED <<ret, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob

(* ------------- tl_py_lock_writable: wait while a long call runs --------- *)
Chk(t) == /\ pc[t] = "chk" /\ att[t]
          /\ Go(t, CASE LongHoldsCore /\ t = "L" -> "det"
                     [] ~opbusy -> IF t = "W" THEN "eng" ELSE "beg"
                     [] OTHER -> "unl")
          /\ UNCHANGED <<ret, att, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
Unl(t) == /\ pc[t] = "unl" /\ core' = None /\ Go(t, "wf")
          /\ UNCHANGED <<ret, att, susp, op, opbusy, pin>> /\ UNCHANGED Glob
Wf(t) == /\ pc[t] = "wf" /\ att[t]
         /\ IF OpForm = "att" THEN Go(t, "wf_blk") /\ UNCHANGED att
                              ELSE Go(t, "wf_acq") /\ SetAtt(t, FALSE)
         /\ UNCHANGED <<ret, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
WfBlk(t) == /\ pc[t] = "wf_blk" /\ op = None /\ op' = t /\ Go(t, "wf_rel")
            /\ UNCHANGED <<ret, att, susp, core, opbusy, pin>> /\ UNCHANGED Glob
WfRel(t) == /\ pc[t] = "wf_rel" /\ op' = None /\ Go(t, "lk")
            /\ UNCHANGED <<ret, att, susp, core, opbusy, pin>> /\ UNCHANGED Glob
WfAcq(t) == /\ pc[t] = "wf_acq" /\ op = None /\ op' = t /\ Go(t, "wf_rel2")
            /\ UNCHANGED <<ret, att, susp, core, opbusy, pin>> /\ UNCHANGED Glob
WfRel2(t) == /\ pc[t] = "wf_rel2" /\ op' = None /\ Go(t, "wf_ra")
             /\ UNCHANGED <<ret, att, susp, core, opbusy, pin>> /\ UNCHANGED Glob
WfRa(t) == /\ pc[t] = "wf_ra" /\ CanAttach(t) /\ SetAtt(t, TRUE) /\ Go(t, "lk")
           /\ UNCHANGED <<ret, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob

(* ------------- W: a write ------------------------------------------------ *)
WStart == /\ pc["W"] = "idle" /\ att["W"]
          /\ wbusy' = TRUE /\ Go("W", "lk") /\ ret' = [ret EXCEPT !["W"] = "chk"]
          /\ UNCHANGED <<att, susp, core, op, opbusy, pin, stw, trv2, trv3, fin, lc, rc, gc>>
Eng == /\ pc["W"] = "eng" /\ Go("W", "unl_w")                 \* tl_append, attached
       /\ UNCHANGED <<ret, att, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
UnlW == /\ pc["W"] = "unl_w" /\ core' = None /\ Go("W", "drain")
        /\ UNCHANGED <<ret, att, susp, op, opbusy, pin>> /\ UNCHANGED Glob
WDone == /\ pc["W"] = "done" /\ wbusy' = FALSE /\ Go("W", "idle")
         /\ UNCHANGED <<ret, att, susp, core, op, opbusy, pin, stw, trv2, trv3, fin, lc, rc, gc>>

(* ------------- the drain's pin_lock hold (W after a write, L after a call, *)
(* R at its pin exit) --------------------------------------------------- *)
Drain(t) == /\ pc[t] = "drain" /\ att[t]
            /\ IF pin = None
                 THEN pin' = t /\ Go(t, "dr_rel") /\ UNCHANGED att
                 ELSE PinPark /\ Go(t, "dr_park") /\ SetAtt(t, FALSE) /\ UNCHANGED pin
            /\ UNCHANGED <<ret, susp, core, op, opbusy>> /\ UNCHANGED Glob
DrPark(t) == /\ pc[t] = "dr_park" /\ pin = None /\ pin' = t /\ Go(t, "dr_ra")
             /\ UNCHANGED <<ret, att, susp, core, op, opbusy>> /\ UNCHANGED Glob
DrRa(t) == /\ pc[t] = "dr_ra" /\ CanAttach(t) /\ SetAtt(t, TRUE) /\ Go(t, "dr_rel")
           /\ UNCHANGED <<ret, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
DrRel(t) == /\ pc[t] = "dr_rel" /\ pin' = None /\ Go(t, IF t = "W" THEN "done" ELSE "idle")
            /\ UNCHANGED <<ret, att, susp, core, op, opbusy>> /\ UNCHANGED Glob

(* ------------- L: a long call under the op token ------------------------- *)
LStart == /\ WithL /\ pc["L"] = "idle" /\ att["L"] /\ (LMax = 0 \/ lc < LMax)
          /\ lc' = IF LMax = 0 THEN lc ELSE lc + 1
          /\ Go("L", "lk") /\ ret' = [ret EXCEPT !["L"] = "chk"]
          /\ UNCHANGED <<att, susp, core, op, opbusy, pin, stw, trv2, trv3, fin, rc, gc, wbusy>>
Beg == /\ pc["L"] = "beg" /\ opbusy' = TRUE /\ Go("L", "beg_op")
       /\ UNCHANGED <<ret, att, susp, core, op, pin>> /\ UNCHANGED Glob
BegOp == /\ pc["L"] = "beg_op" /\ op = None /\ op' = "L" /\ Go("L", "beg_unl")
         /\ UNCHANGED <<ret, att, susp, core, opbusy, pin>> /\ UNCHANGED Glob
BegUnl == /\ pc["L"] = "beg_unl" /\ core' = None /\ Go("L", "det")
          /\ UNCHANGED <<ret, att, susp, op, opbusy, pin>> /\ UNCHANGED Glob
Det == /\ pc["L"] = "det" /\ SetAtt("L", FALSE) /\ Go("L", "call")   \* Py_BEGIN_ALLOW_THREADS
       /\ UNCHANGED <<ret, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
Call == /\ pc["L"] = "call"                                     \* the engine call, detached
        /\ Go("L", CASE LongHoldsCore -> "rel_core"
                     [] Variant = "opafter" -> "ra_own"
                     [] OTHER -> "end")
        /\ UNCHANGED <<ret, att, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
End == /\ pc["L"] = "end" /\ opbusy' = FALSE /\ op' = None /\ Go("L", "ra")
       /\ UNCHANGED <<ret, att, susp, core, pin>> /\ UNCHANGED Glob
RelCore == /\ pc["L"] = "rel_core" /\ core' = None /\ Go("L", "ra")  \* 1.4.0: released detached
           /\ UNCHANGED <<ret, att, susp, op, opbusy, pin>> /\ UNCHANGED Glob
Ra == /\ pc["L"] = "ra" /\ CanAttach("L") /\ SetAtt("L", TRUE) /\ Go("L", "drain")
      /\ UNCHANGED <<ret, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
RaOwn == /\ pc["L"] = "ra_own" /\ CanAttach("L") /\ SetAtt("L", TRUE) /\ Go("L", "end_att")
         /\ UNCHANGED <<ret, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
EndAtt == /\ pc["L"] = "end_att" /\ opbusy' = FALSE /\ op' = None /\ Go("L", "drain")
          /\ UNCHANGED <<ret, att, susp, core, pin>> /\ UNCHANGED Glob

(* ------------- R: a read ------------------------------------------------- *)
RStart == /\ WithR /\ pc["R"] = "idle" /\ att["R"] /\ (RMax = 0 \/ rc < RMax)
          /\ rc' = IF RMax = 0 THEN rc ELSE rc + 1
          /\ Go("R", "lk") /\ ret' = [ret EXCEPT !["R"] = "pin"]
          /\ UNCHANGED <<att, susp, core, op, opbusy, pin, stw, trv2, trv3, fin, lc, gc, wbusy>>
Pin == /\ pc["R"] = "pin" /\ att["R"]                       \* pins_enter under core_lock
       /\ IF pin = None
            THEN pin' = "R" /\ Go("R", "snap") /\ UNCHANGED att
            ELSE PinPark /\ Go("R", "pin_park") /\ SetAtt("R", FALSE) /\ UNCHANGED pin
       /\ UNCHANGED <<ret, susp, core, op, opbusy>> /\ UNCHANGED Glob
PinParked == /\ pc["R"] = "pin_park" /\ pin = None /\ pin' = "R" /\ Go("R", "pin_ra")
             /\ UNCHANGED <<ret, att, susp, core, op, opbusy>> /\ UNCHANGED Glob
PinRa == /\ pc["R"] = "pin_ra" /\ CanAttach("R") /\ SetAtt("R", TRUE) /\ Go("R", "snap")
         /\ UNCHANGED <<ret, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
Snap == /\ pc["R"] = "snap" /\ pin' = None /\ Go("R", "snap2")
        /\ UNCHANGED <<ret, att, susp, core, op, opbusy>> /\ UNCHANGED Glob
Snap2 == /\ pc["R"] = "snap2" /\ core' = None /\ Go("R", "hold")
         /\ UNCHANGED <<ret, att, susp, op, opbusy, pin>> /\ UNCHANGED Glob
RRel == /\ pc["R"] = "hold" /\ att["R"] /\ Go("R", "drain")   \* the snapshot's release
        /\ UNCHANGED <<ret, att, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob

(* ------------- the runtime: GIL hand-off, stop-the-world, finalization --- *)
\* a thread in bytecode takes the GIL, or re-attaches after a stop
AttachPy(t) == /\ pc[t] \in PyPos /\ ~att[t] /\ CanAttach(t) /\ SetAtt(t, TRUE)
               /\ UNCHANGED <<pc, ret, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
\* GIL builds: a thread in bytecode drops the GIL on a drop request
WantsGil(u) == ~att[u] /\ pc[u] \in PyPos \cup AttWait
Yield(t) == /\ GIL /\ att[t] /\ pc[t] \in PyPos /\ \E u \in Thr \ {t} : WantsGil(u)
            /\ SetAtt(t, FALSE)
            /\ UNCHANGED <<pc, ret, susp, core, op, opbusy, pin>> /\ UNCHANGED Glob
ReqStw == /\ ~GIL /\ stw = "none" /\ gc < GCMax /\ stw' = "req" /\ gc' = gc + 1
          /\ UNCHANGED <<pc, ret, att, susp, core, op, opbusy, pin, trv2, trv3, fin, lc, rc, wbusy>>
MarkSusp(t) == /\ stw = "req" /\ ~att[t] /\ ~susp[t] /\ susp' = [susp EXCEPT ![t] = TRUE]
               /\ UNCHANGED <<pc, ret, att, core, op, opbusy, pin>> /\ UNCHANGED Glob
SafeSusp(t) == /\ stw = "req" /\ att[t] /\ pc[t] \in PyPos
               /\ SetAtt(t, FALSE) /\ susp' = [susp EXCEPT ![t] = TRUE]
               /\ UNCHANGED <<pc, ret, core, op, opbusy, pin>> /\ UNCHANGED Glob
StopDone == /\ stw = "req" /\ \A t \in Thr : ~att[t] /\ susp[t] /\ stw' = "p2"
            /\ UNCHANGED <<pc, ret, att, susp, core, op, opbusy, pin, trv2, trv3, fin, lc, rc, gc, wbusy>>
Trav == IF TravLockFree \/ core = None THEN "ok" ELSE "skip"
Pass2 == /\ stw = "p2" /\ trv2' = Trav /\ stw' = "p3"
         /\ UNCHANGED <<pc, ret, att, susp, core, op, opbusy, pin, trv3, fin, lc, rc, gc, wbusy>>
Pass3 == /\ stw = "p3" /\ trv3' = Trav /\ stw' = "start"
         /\ UNCHANGED <<pc, ret, att, susp, core, op, opbusy, pin, trv2, fin, lc, rc, gc, wbusy>>
StartWorld == /\ stw = "start" /\ stw' = "none" /\ susp' = [t \in Thr |-> FALSE]
              /\ trv2' = "-" /\ trv3' = "-"
              /\ UNCHANGED <<pc, ret, att, core, op, opbusy, pin, fin, lc, rc, gc, wbusy>>
Fin == /\ WithFin /\ ~fin /\ pc["W"] = "idle" /\ fin' = TRUE
       /\ UNCHANGED <<pc, ret, att, susp, core, op, opbusy, pin, stw, trv2, trv3, lc, rc, gc, wbusy>>

(* ------------- the specification ------------------------------------------ *)
LockWait(t) == LkBlk(t) \/ LkAcq(t) \/ WfBlk(t) \/ WfAcq(t) \/ Drain(t) \/ DrPark(t)
               \/ (t = "L" /\ BegOp) \/ (t = "R" /\ (Pin \/ PinParked))
Attach(t) == LkRa(t) \/ WfRa(t) \/ DrRa(t) \/ AttachPy(t)
             \/ (t = "L" /\ (Ra \/ RaOwn)) \/ (t = "R" /\ PinRa)
Run(t) == Lk(t) \/ LkRel(t) \/ Chk(t) \/ Unl(t) \/ Wf(t) \/ WfRel(t) \/ WfRel2(t) \/ DrRel(t)
          \/ (t = "W" /\ (Eng \/ UnlW \/ WDone))
          \/ (t = "L" /\ (Beg \/ BegUnl \/ Det \/ Call \/ End \/ RelCore \/ EndAtt))
          \/ (t = "R" /\ (Snap \/ Snap2))
Start(t) == (t = "W" /\ WStart) \/ (t = "L" /\ LStart) \/ (t = "R" /\ (RStart \/ RRel))
World == ReqStw \/ StopDone \/ Pass2 \/ Pass3 \/ StartWorld \/ Fin
         \/ \E t \in Thr : MarkSusp(t) \/ SafeSusp(t) \/ Yield(t)

Next == World \/ \E t \in Thr : Run(t) \/ LockWait(t) \/ Attach(t) \/ Start(t)

\* Each thread's steps are weakly fair, its lock waits and attaches too, and so
\* is the end of a long call: the engine call finishes. The writer's own lock
\* waits and attaches are strongly fair: a lock or the GIL free infinitely
\* often is one it gets infinitely often, so no trace starves it by an unfair
\* lock alone. A thread in bytecode drops the GIL on request only while it
\* stays there (weak fairness): a loop shorter than the switch interval may
\* never drop it. A stop suspends threads with strong fairness, as CPython
\* parks detached threads every millisecond and stops attached ones at the
\* next safepoint. No fairness on starting a call, releasing a snapshot, a
\* collection, or finalization: those are the program's choices.
Suspend == \E t \in Thr : MarkSusp(t) \/ SafeSusp(t)
Spec == /\ Init /\ [][Next]_vars
        /\ \A t \in Thr : /\ WF_vars(Run(t)) /\ WF_vars(LockWait(t)) /\ WF_vars(Attach(t))
                          /\ WF_vars(Yield(t))
        /\ SF_vars(LockWait("W")) /\ SF_vars(Attach("W")) /\ SF_vars(Suspend)
        /\ WF_vars(StopDone) /\ WF_vars(Pass2) /\ WF_vars(Pass3) /\ WF_vars(StartWorld)

(* ------------- properties --------------------------------------------------- *)
TypeOK == /\ core \in Thr \cup {None} /\ op \in Thr \cup {None} /\ pin \in Thr \cup {None}
          /\ GIL => \A u, v \in Thr : (att[u] /\ att[v]) => u = v

\* The writer's own liveness: a write that starts finishes.
WriterFinishes == wbusy ~> ~wbusy

\* What the writer waits for: the owner of the lock it waits for is at work,
\* never itself waiting to attach (for the GIL, the end of a stop, or frozen
\* by finalization). Its wait is then bounded by the owner's section.
BlockedOn(t) == CASE pc[t] \in {"lk_blk", "lk_acq"} -> core
                  [] pc[t] \in {"wf_blk", "wf_acq"} -> op
                  [] pc[t] \in {"drain", "dr_park"} -> pin
                  [] OTHER -> None
WaitsOnlyForWork == LET o == BlockedOn("W") IN
                      (o # None /\ o # "W") => pc[o] \notin AttWait

\* tp_traverse reports the log's payload edges the same way in both passes of
\* one collection: reported in the first and skipped in the second would let
\* the collector free a payload the log still holds.
GcTraverseConsistent == ~(trv2 = "ok" /\ trv3 = "skip")
=============================================================================
