------------------------------ MODULE Lifecycle ------------------------------
(***************************************************************************)
(* A log's lifecycle in the CPython binding at 6ce7dbb, and what can run    *)
(* beside it. The log object L: close(), reopen(), `with` and its exit, the *)
(* finalizer and dealloc of a log dropped open, tp_clear in gc.collect() of *)
(* a cycle through a payload, interpreter exit with daemon threads inside a *)
(* call, a subinterpreter's end, fork(). Beside them: a reader's release by *)
(* close, exhaustion or its own dealloc, payload drains and the retired     *)
(* queue, the maintenance worker's drops, maintenance stop and start.       *)
(*                                                                          *)
(* Threads: Python threads PyThreads, each running its Script, and the     *)
(* engine's worker K, a C thread. Free-threaded interleavings: a Python    *)
(* thread is attached, detached, frozen or gone. Every label names the C   *)
(* or Python lines it stands for at 6ce7dbb, by these short names, which   *)
(* cite_check.py reads:                                                    *)
(*   pt = bindings/cpython/src/py_timelog.c                                *)
(*   ph = bindings/cpython/src/py_handle.c                                 *)
(*   pi = bindings/cpython/src/py_iter.c                                   *)
(*   tt = core/src/tl_timelog.c                                            *)
(*   fa = python/timelog/__init__.py                                       *)
(*                                                                          *)
(* The gate of the drain is abstracted: a retired node waits while a live  *)
(* reader's snapshot holds its row, which DrainGate, Drain2 and Drain3     *)
(* check against the gate's code. One step stands for each section under   *)
(* core_lock, pin_lock or live_lock that runs no Python and never detaches *)
(* (the holder rule, ph header), so it cannot be stopped or frozen inside. *)
(*                                                                          *)
(* Variant "tip" is the code at 6ce7dbb. Each other value plants one       *)
(* historical bug, its fix's diff reverted at the tip:                     *)
(*  F001      a5e2349, e29513c: core_lock waited for attached, with        *)
(*            1.4.0's pin_lock, a PyMutex that parks detached              *)
(*  F001alone the attached core_lock wait alone, pin_lock as at the tip    *)
(*  F005      a5c32f3: no initializing flag; init drops the kept context,  *)
(*            publishes handle_ctx before tl_open and the rest after, no   *)
(*            lock                                                         *)
(*  F006      c3cd4e4: the finalizer with live pins detaches handle_ctx    *)
(*  F008      efbca76: release_all's scratch array can fail to allocate,   *)
(*            and the table is emptied with nothing released               *)
(*  F030      2faf66f: tl_close in a fork() child joins the worker         *)
(*  F092      6845295: a write registers its payload after the unlock      *)
(*  F093      e925ddb: dealloc untracks before the finalizer call          *)
(*  F097      486b1c5: tp_clear drops handle_ctx only of a closed log      *)
(*  F098      1876474: __exit__ swallows close()'s error, no fallback      *)
(*  F158      84a53eb: a failed live-table growth stores the row untracked *)
(*  F167      cee07a0: pin_lock is a PyMutex: a contended waiter parks     *)
(*            detached and can be handed the lock                          *)
(*  F174      3ae338c: close() on a closed log drops the kept context      *)
(*            without core_lock                                            *)
(*  F177      321f302: close() reads the pin count relaxed: the model     *)
(*            lets the reader's decrement be seen before its snapshot      *)
(*            release, the reorder a relaxed load allows                   *)
(* Three more values plant a bug no release had, so that a property can    *)
(* be seen to fail, each in its LCp_ configuration:                        *)
(*  gate      the drain releases every node it claims, gate or no gate:    *)
(*            PayloadSafe                                                  *)
(*  defer     a close with live readers frees the engine at once, not at   *)
(*            the last reader's release: RowsReadable                      *)
(*  spin      close() refuses with no reader left too, and returns 1: the  *)
(*            main thread's close() loop never ends, MainEnds              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS Variant,       \* "tip" or a planted bug, above
          PyThreads,     \* the Python threads, "M" the main thread
          Daemon,        \* the daemon threads: exit does not join them
          Script,        \* [PyThreads -> Seq(op)]: each thread's calls
          Start,         \* "open"; "closed"; "finkept": closed by its finalizer, kept context, resurrected, its
                         \* engine gone; "finreader": the same while the start's readers still own the engine
          StartRows,     \* rows stored in engine 1 at the start
          StartReaders,  \* [Rds -> thread or "none"]: live readers of engine 1 at the start, and who holds each
          StartLVars,    \* the threads whose variables hold the log at the start
          Rows, Objs, Obj, Rds, NE,
          Cycle,         \* "none"; "log": payload CycObj holds the log; "reader": it holds reader 1
          CycObj,
          PayloadClear,  \* CycObj's type has tp_clear (a list); a tuple has none
          Subclass,      \* a user subclass whose __del__ replaces tp_finalize (F-097)
          Resurrect,     \* a finalizer in the cycle may store the log in a global
          PyDebug,       \* a debug CPython 3.14: PyObject_CallFinalizerFromDealloc asserts the object is tracked
          Faults,        \* allocations that can fail: live-table growth; release_all's scratch in 1.4.0
          Interp,        \* "main": exit is Py_FinalizeEx; "sub": Py_EndInterpreter of a subinterpreter
          PayloadDel,    \* a payload's release runs Python (a __del__): a safe point inside the drain
          CheckEnd       \* the scripts drop every reference: at the end everything is released

Engs == 1..NE
NoRow == 0

(* --algorithm Lifecycle {
variables
  \* the log object L (the PyTimelog struct, py_timelog.h:104-249): closed, tl, engine_ctx, handle_ctx, initializing
  lclosed = (Start # "open"), ltl = IF Start = "open" THEN 1 ELSE 0,
  lectx = IF Start = "open" THEN 1 ELSE 0, lhctx = IF Start = "closed" THEN 0 ELSE 1,
  linit = FALSE, lfin = (Start \in {"finkept", "finreader"}), ltracked = TRUE, ldead = FALSE,
  lvars = StartLVars,
  lref = Cardinality(StartLVars) + Cardinality({i \in Rds : StartReaders[i] # "none"})
         + (IF Cycle = "log" THEN 1 ELSE 0),
  core = "none", opbusy = FALSE, opl = "none",
  \* engines: one per open; the engine context's refcount; the worker (tt:1899-2014)
  eng = [e \in Engs |-> IF e = 1 THEN (IF Start \in {"open", "finreader"} THEN "open" ELSE "freed") ELSE "none"],
  ecnt = [e \in Engs |-> IF e = 1 /\ Start \in {"open", "finreader"}
                          THEN (IF Start = "open" THEN 1 ELSE 0) + Cardinality({i \in Rds : StartReaders[i] # "none"}) ELSE 0],
  kst = [e \in Engs |-> IF e = 1 THEN (IF Start \in {"open", "finreader"} THEN "run" ELSE "stopped") ELSE "none"],
  kgone = [e \in Engs |-> FALSE],
  esnap = [e \in Engs |-> IF e = 1 /\ Start \in {"open", "finreader"} THEN Cardinality({i \in Rds : StartReaders[i] # "none"}) ELSE 0],
  ended = [e \in Engs |-> e = 1 /\ Start # "open"],
  closeReq = [e \in Engs |-> e = 1 /\ Start = "finreader"],
  nexte = 2,
  \* handle contexts, one per engine, same id (ph:589-703): refcount, pins, live table, retired stack, guard
  hcnt = [c \in Engs |-> IF c = 1 /\ Start # "closed" THEN 1 + Cardinality({i \in Rds : StartReaders[i] # "none"}) ELSE 0],
  hfree = [c \in Engs |-> c = 1 /\ Start = "closed"],
  pins = [c \in Engs |-> IF c = 1 THEN Cardinality({i \in Rds : StartReaders[i] # "none"}) ELSE 0],
  pinl = [c \in Engs |-> "none"], park = [c \in Engs |-> {}],
  live = [c \in Engs |-> [o \in Objs |-> IF c = 1 /\ Start # "closed" THEN Cardinality({x \in StartRows : Obj[x] = o}) ELSE 0]],
  ret = [c \in Engs |-> {}],
  guard = [c \in Engs |-> "none"], again = [c \in Engs |-> FALSE],
  heldc = [c \in Engs |-> [o \in Objs |-> IF c = 1 /\ Start # "closed" THEN Cardinality({x \in StartRows : Obj[x] = o}) ELSE 0]],
  \* rows and payload objects: held = the references the log owns
  rst = [x \in Rows |-> IF x \in StartRows /\ Start # "closed" THEN "stored" ELSE "none"],
  reng = [x \in Rows |-> IF x \in StartRows /\ Start # "closed" THEN 1 ELSE 0],
  held = [o \in Objs |-> IF Start # "closed" THEN Cardinality({x \in StartRows : Obj[x] = o}) ELSE 0],
  uref = [o \in Objs |-> TRUE], ofree = [o \in Objs |-> FALSE],
  cycEdge = (Cycle = "log"),
  \* readers (iterators, page spans): pi:106-222
  rd = [i \in Rds |-> IF StartReaders[i] # "none" THEN "live" ELSE "none"],
  rctx = [i \in Rds |-> IF StartReaders[i] # "none" THEN 1 ELSE 0],
  reng_ = [i \in Rds |-> IF StartReaders[i] # "none" THEN 1 ELSE 0],
  rsnap = [i \in Rds |-> IF StartReaders[i] # "none" THEN StartRows ELSE {}],
  rhold = [i \in Rds |-> IF StartReaders[i] # "none" THEN {StartReaders[i]} ELSE {}],
  blk = [i \in Rds |-> {}],
  \* thread states and the interpreter
  ts = [t \in PyThreads |-> "att"], stw = FALSE, mustExit = FALSE, finalizing = FALSE,
  initialized = TRUE, forked = FALSE, exited = FALSE,
  step = [t \in PyThreads |-> 1], res = [t \in PyThreads |-> 0], lw = [t \in PyThreads |-> "ok"],
  \* what went wrong
  uaf = {}, crash = "none", relbad = {};

define {
  LiveOn(c) == {i \in Rds : rd[i] = "live" /\ rctx[i] = c}
  Blocker(c, y) == CHOOSE i \in LiveOn(c) : y \in rsnap[i]
  \* a reader object's references: its holders, and the payload of the cycle
  RdRefs(i) == Cardinality(rhold[i]) + (IF Cycle = "reader" /\ i = 1 /\ cycEdge /\ ~ofree[CycObj] THEN 1 ELSE 0)
  \* what the log's tp_traverse reports of CycObj: its live-table entries, lock-free on 3.14t (pt:2333-2363, ph:1354-1433)
  Rep == IF lhctx # 0 /\ ~ldead THEN live[lhctx][CycObj] ELSE 0
  \* the cycle is garbage: no thread holds the log, a reader or CycObj, and every reference to CycObj is reported
  Garbage == /\ Cycle # "none" /\ ~ofree[CycObj] /\ ~uref[CycObj] /\ cycEdge /\ ~ldead
             /\ lvars = {}
             /\ \A i \in Rds : rd[i] # "gone" => rhold[i] = {}
             /\ held[CycObj] = Rep
  SafeLabels == {"SP", "Done"}
  \* invariants
  NoUAF == uaf = {}
  NoCrash == crash = "none"
  NoOverRelease == \A o \in Objs : held[o] >= 0
  PayloadSafe == \A i \in Rds : rd[i] = "live" => \A x \in rsnap[i] : held[Obj[x]] > 0
  RowsReadable == /\ \A x \in Rows : rst[x] = "stored" /\ reng[x] # 0 /\ ~ended[reng[x]] =>
                                       eng[reng[x]] = "open" /\ ltl = reng[x]
                  /\ \A i \in Rds : rd[i] = "live" => eng[reng_[i]] = "open"
  ReleaseExact == relbad = {}
  AllDone == \A t \in PyThreads \ Daemon : pc[t] = "Done"
  EndClean == (CheckEnd /\ AllDone /\ ~forked) =>
                /\ \A o \in Objs : held[o] = 0
                /\ \A e \in Engs : eng[e] # "open"
                /\ \A c \in Engs : hcnt[c] = 0
  \* liveness: the closer and the exiting interpreter, never a bystander
  MainEnds == <>(pc["M"] = "Done")
  CloseFinishes == \A e \in Engs : (closeReq[e] /\ ~\E i \in Rds : rd[i] = "live" /\ reng_[i] = e) ~> (eng[e] # "open")
}

\* ---------------- thread states ----------------
\* the eval breaker between two calls, or Python code a release runs: a safe point.
\* Stopped there while the world is stopped; a daemon freezes there once finalization marked it.
procedure Safe()
{
SP: await (~stw \/ self = "M") /\ ts[self] # "gone";
    if (mustExit /\ self # "M" /\ self \in Daemon) { ts[self] := "frozen"; goto SPfrozen; } else { return; };
SPfrozen: await FALSE;
}

\* Py_END_ALLOW_THREADS: waits out a stop-the-world; a daemon re-attaching after finalization began hangs for ever
procedure Reattach()
{
RA: await ~stw \/ self = "M";
    if (mustExit /\ self # "M" /\ self \in Daemon) { ts[self] := "frozen"; goto RAfrozen; }
    else { ts[self] := "att"; return; };
RAfrozen: await FALSE;
}

\* ---------------- core_lock: TL_PY_LOCK (py_timelog.h:349-357) ----------------
procedure LockCore()
{
LK1: if (core = "none") { core := self; return; }                   \* PyThread_acquire_lock(core_lock, 0)
     else if (Variant \in {"F001", "F001alone"}) { goto LKatt; }
     else { ts[self] := "det"; };                                   \* TL_PY_WAIT_FREE (py_timelog.h:327-334): detach
LKwait: await core = "none";                                        \* acquire and release core_lock, detached
LKre: call Reattach();
LKretry: goto LK1;
LKatt: await core = "none";                                         \* F-001 planted: the blocking acquire, attached
     core := self; return;
}

\* tl_py_lock_writable (pt:963-981): core_lock, then no long call holds the op token. lw = "ok" or "closed"
procedure LockWritable()
{
LW1: call LockCore();
LW2: if (lclosed \/ ltl = 0) { core := "none"; lw[self] := "closed"; return; }
     else if (~opbusy) { lw[self] := "ok"; return; }
     else { core := "none"; ts[self] := "det"; };                   \* TL_PY_UNLOCK; TL_PY_WAIT_FREE(op_lock)
LW3: await opl = "none";
LW4: call Reattach();
LW5: goto LW1;
}

\* ---------------- pin_lock: TL_PY_MUTEX_LOCK (py_compat.h:144-159, ph:47-54) ----------------
procedure LockPin(lpC)
{
LP1: if (pinl[lpC] = "none") { pinl[lpC] := self; return; }
     else if (Variant \in {"F167", "F001"}) { park[lpC] := park[lpC] \cup {self}; ts[self] := "det"; goto LPpark; };
LPspin: await pinl[lpC] = "none";                                     \* tl_py_mutex_wait: spins attached, yields
     pinl[lpC] := self; return;
LPpark: await self \notin park[lpC];                                  \* 1.4.0's PyMutex: parked detached
LPre: call Reattach();
LPown: if (pinl[lpC] = self) { return; } else { goto LP1; };
}

procedure UnlockPin(upC)
{
UP1: if (park[upC] # {}) {                                            \* 1.4.0: CPython hands the mutex to a waiter parked
       with (w \in park[upC]) {                                       \* over 1 ms (lock.c), else wakes it to retry
         either { pinl[upC] := w; } or { pinl[upC] := "none"; };
         park[upC] := park[upC] \ {w};
       };
     } else { pinl[upC] := "none"; };
     return;
}

\* ---------------- the engine ----------------
\* tl_py_engine_ctx_close (pt:135-151), tl_close (tt:384-441)
procedure CloseEngine(ceE, ceAllow)
{
CE0: if (ceAllow) { ts[self] := "det"; };                             \* Py_BEGIN_ALLOW_THREADS (pt:145)
CE1: if (forked /\ Variant # "F030") { goto CEre; }                 \* a fork child leaves it to its exit (tt:395-397)
     else if (eng[ceE] = "freed") { uaf := uaf \cup {"tl_close of a freed engine"}; goto CEre; }
     else if (kst[ceE] = "stopping") { crash := "tl_close aborts: the worker is being stopped (tt:406-411)"; goto CEre; }
     else if (kst[ceE] = "run") { kst[ceE] := "stopping"; }          \* tl_maint_stop (tt:1965-2014)
     else { goto CEfree; };
CE2: await ~kgone[ceE];                                               \* tl_thread_join (tt:2002)
     kst[ceE] := "stopped";
CEfree: eng[ceE] := "freed";                                          \* free_fn(tl) (tt:440)
CEre: if (ceAllow) { call Reattach(); };
CEret: return;
}

\* tl_py_engine_ctx_decref (pt:153-177): the last reference closes the engine, detached unless finalizing
procedure EctxDecref(edE)
{
ED1: if (ecnt[edE] = 1) { ecnt[edE] := 0; } else { ecnt[edE] := ecnt[edE] - 1; return; };
ED2: if (eng[edE] = "open") { call CloseEngine(edE, ~finalizing); };
ED3: return;
}

\* ---------------- the handle context ----------------
\* tl_py_handle_ctx_decref (ph:623-664): the last reference drains with force and releases the live table
procedure HctxDecref(hdC)
{
HD1: if (hfree[hdC]) { uaf := uaf \cup {"decref of a freed handle context"}; return; }
     else if (hcnt[hdC] = 1) { hcnt[hdC] := 0; }
     else { hcnt[hdC] := hcnt[hdC] - 1; return; };
HD2: if (initialized /\ pins[hdC] = 0) { call Drain(hdC, TRUE); }        \* tl_py_attached_to_interp and the pins (ph:645-649)
     else { goto HD4; };
HD3: call ReleaseAll(hdC);
HD4: \* tl_py_handle_ctx_destroy (ph:660, :666-703): outside the main interpreter's exit, every reference given back
     if (initialized /\ \E o \in Objs : heldc[hdC][o] # 0) { relbad := relbad \cup {hdC}; };
     hfree[hdC] := TRUE;
     return;
}

\* tl_py_live_release_all (ph:1308-1352)
procedure ReleaseAll(raC)
  variables raTab = [o \in Objs |-> 0];
{
RE1: either { raTab := live[raC]; }                                     \* detach the tables under live_lock (ph:1322-1329)
     or { await Variant = "F008" /\ Faults; raTab := [o \in Objs |-> 0]; };   \* F-008 planted: the scratch malloc failed
     live[raC] := [o \in Objs |-> 0];
RE2: held := [o \in Objs |-> held[o] - raTab[o]];                     \* Py_DECREF once per record (ph:1340-1348)
     heldc[raC] := [o \in Objs |-> heldc[raC][o] - raTab[o]];
RE3: call FreePayloads();
RE4: return;
}

\* the dealloc of CycObj when its last reference goes: it drops what it holds
procedure FreePayloads()
{
FP1: if (Cycle # "none" /\ ~ofree[CycObj] /\ ~uref[CycObj] /\ held[CycObj] = 0) {
       ofree[CycObj] := TRUE;
       if (cycEdge) {
         if (Cycle = "log") { call DecL(); } else { call DropRdRef(1); };
       };
     };
FP2: return;
}

\* tl_py_drain_retired (ph:1126-1151) and tl_py_drain_pass (ph:942-1124); the gate abstracted
procedure Drain(drC, drForce)
  variables drRel = {};
{
DR0: if (hfree[drC]) { uaf := uaf \cup {"drain of a freed handle context"}; return; }
     else if (~drForce /\ ret[drC] = {}) { return; };                    \* the fast path (ph:1134-1136)
DR1: if (guard[drC] = "none") { guard[drC] := self; }                 \* tl_py_begin_drain (ph:492-500), one step here:
     else { again[drC] := TRUE; return; };                            \* Drain2 checks its two test-and-sets apart
DR2: call LockPin(drC);
DR3: if (drForce) {                                                   \* teardown: what live pins block too (ph:953-968)
       drRel := ret[drC] \cup UNION {blk[i] : i \in {j \in Rds : rctx[j] = drC}};
       blk := [i \in Rds |-> IF rctx[i] = drC THEN {} ELSE blk[i]];
     } else if (Variant = "gate") {                                 \* the gate planted away
       drRel := ret[drC];
     } else {                                                       \* claim (ph:974-977), gate (ph:1050-1067)
       drRel := {y \in ret[drC] : LiveOn(drC) = {} \/ ~\E i \in LiveOn(drC) : y \in rsnap[i]};
       blk := [i \in Rds |-> blk[i] \cup {y \in ret[drC] : LiveOn(drC) # {} /\ (\E j \in LiveOn(drC) : y \in rsnap[j])
                                                          /\ Blocker(drC, y) = i}];
     };
     ret[drC] := {};
DR4: call UnlockPin(drC);
DR5: while (drRel # {}) {                                             \* release, no lock held (ph:1077-1108)
       with (y \in drRel) {
         drRel := drRel \ {y};
         live[drC][Obj[y]] := IF live[drC][Obj[y]] > 0 THEN live[drC][Obj[y]] - 1 ELSE 0;   \* note_drop: no entry, no-op
         held[Obj[y]] := held[Obj[y]] - 1;                          \* Py_DECREF
         heldc[drC][Obj[y]] := heldc[drC][Obj[y]] - 1;
       };
DR6:   call FreePayloads();
DR6b:  if (PayloadDel) { call Safe(); };
     };
DR7: guard[drC] := "none";                                            \* tl_py_end_drain (ph:479-482, at :1146)
     if (again[drC]) { again[drC] := FALSE; goto DR1; } else { return; };   \* drain_again (ph:1147-1149)
}

\* ---------------- readers ----------------
\* tl_py_pins_enter (ph:718-745), under core_lock (pt:1328)
procedure PinsEnter(pnC)
{
PN1: call LockPin(pnC);
PN2: pins[pnC] := pins[pnC] + 1;
PN3: call UnlockPin(pnC);
PN4: return;
}

\* tl_py_pins_exit_and_maybe_drain (ph:747-788), the pin_lock part (:755-781): hand back the blocked nodes, then the decrement
procedure PinsExit(pxC, pxI)
{
PX1: call LockPin(pxC);
PX2: if (hfree[pxC]) { uaf := uaf \cup {"pin exit on a freed handle context"}; };
     ret[pxC] := ret[pxC] \cup blk[pxI]; blk[pxI] := {};
     pins[pxC] := pins[pxC] - 1;
PX3: call UnlockPin(pxC);
PX4: return;
}

\* tl_py_acquire_snapshot_pinned (pt:1307-1348) for reader rdI
procedure Read(rdI)
  variables rdC = 0, rdE = 0;
{
RD1: if (rd[rdI] # "none") { return; } else { call LockCore(); };
RD2: if (lclosed \/ ltl = 0) { core := "none"; return; }           \* tl_py_lock_checked (pt:945-954)
     else if (lhctx = 0) { crash := "a call reached an open log whose handle_ctx is NULL"; return; }
     else {
       rdC := lhctx; rdE := lectx;
       if (hfree[lhctx]) { uaf := uaf \cup {"incref of a freed handle context"}; };
       hcnt[lhctx] := hcnt[lhctx] + 1; ecnt[lectx] := ecnt[lectx] + 1;
     };
RD3: call PinsEnter(rdC);
RD4: if (eng[rdE] # "open") { uaf := uaf \cup {"snapshot of a freed engine"}; };   \* tl_snapshot_acquire
     rsnap[rdI] := {x \in Rows : rst[x] = "stored" /\ reng[x] = rdE};
     esnap[rdE] := esnap[rdE] + 1;
     rd[rdI] := "live"; rctx[rdI] := rdC; reng_[rdI] := rdE; rhold[rdI] := {self};
     lref := lref + 1;                                              \* the iterator's owner reference
     core := "none";
     return;
}

\* pytimelogiter_cleanup (pi:181-199): pytimelogiter_detach_locked once (pi:106-143), then
\* pytimelogiter_release_resources in order (pi:145-179)
procedure Release(rlI)
  variables rlC = 0, rlE = 0;
{
RL1: if (rd[rlI] # "live") { return; }
     else {
       rd[rlI] := "rel"; rlC := rctx[rlI]; rlE := reng_[rlI];
       if (Variant = "F177") { goto RLx1; };
     };
RL2: if (eng[rlE] = "freed") { uaf := uaf \cup {"snapshot release after the engine was freed"}; };   \* tl_snapshot_release (pi:161) reads tl->alloc
     esnap[rlE] := esnap[rlE] - 1;
RL3: call PinsExit(rlC, rlI);
RL4: if (initialized) { call Drain(rlC, FALSE); };                     \* ph:785-787: on the owning interpreter
RL5: call EctxDecref(rlE);
RL6: call HctxDecref(rlC);
RL7: call DecL();                                                    \* Py_XDECREF(owner) (pi:176)
RL8: return;
RLx1: call PinsExit(rlC, rlI);                                           \* F-177 planted
RLx2: if (eng[rlE] = "freed") { uaf := uaf \cup {"snapshot release after the engine was freed"}; };
     esnap[rlE] := esnap[rlE] - 1;
     goto RL4;
}

\* a thread drops its reference to reader ddI; at none left, tp_dealloc (pi:218-222)
procedure DropRd(ddT, ddI)
{
DD1: if (ddT \notin rhold[ddI]) { return; }
     else {
       rhold[ddI] := rhold[ddI] \ {ddT};
       if (Cardinality(rhold[ddI] \ {ddT}) + (IF Cycle = "reader" /\ ddI = 1 /\ cycEdge /\ ~ofree[CycObj] THEN 1 ELSE 0) > 0) { return; };
     };
DD2: call Release(ddI);
DD3: rd[ddI] := "gone"; return;
}

\* CycObj's dealloc drops its reference to reader 1
procedure DropRdRef(dfI)
{
DF1: cycEdge := FALSE;
     if (Cardinality(rhold[dfI]) > 0 \/ rd[dfI] = "gone") { return; };
DF2: call Release(dfI);
DF3: rd[dfI] := "gone"; return;
}

\* ---------------- the log object's references ----------------
procedure DecL()
{
DL0: if (lref = 1) { lref := 0; } else { lref := lref - 1; return; };
DL1: call DeallocL();
DL2: return;
}

\* PyTimelog_dealloc (pt:2298-2330); F-093 planted: 1.4.0 untracked first
procedure DeallocL()
  variables daE = 0, daH = 0;
{
DA1: if (Variant = "F093") { ltracked := FALSE; } else { ltracked := TRUE; };
DA2: if (PyDebug /\ ~ltracked) { crash := "CPython 3.14 debug: finalizer called on an untracked object"; };
     if (~lfin) { lfin := TRUE; lref := 1; call Finalize(); }      \* PyObject_CallFinalizerFromDealloc (pt:2308)
     else { lref := 1; };
DA3: if (lref > 1) { lref := lref - 1; return; }                     \* resurrected: the dealloc stops
     else { lref := 0; ltracked := FALSE; };                          \* PyObject_GC_UnTrack (pt:2311)
DA4: daE := lectx; lectx := 0; ldead := TRUE;                          \* free the locks (pt:2315-2324), drop engine_ctx (pt:2325)
     if (daE # 0) { call EctxDecref(daE); };
DA5: daH := lhctx; lhctx := 0;                                         \* tl_py_timelog_drop_handle_ctx (pt:2326, :98-111)
     if (daH # 0) { call HctxDecref(daH); };
DA6: return;
}

\* tp_finalize: PyTimelog_finalize (pt:2286-2295), or a subclass's __del__
procedure Finalize()
{
FZ1: if (Subclass) {
       if (Resurrect) { either { lvars := lvars \cup {"G"}; lref := lref + 1; } or { skip; }; };
     } else { call CloseNoRaise(TRUE, FALSE); };
FZ2: return;
}

procedure DropLog(dgT)
{
DG1: if (dgT \notin lvars) { return; } else { lvars := lvars \ {dgT}; call DecL(); };
DG2: return;
}

\* ---------------- lifecycle calls ----------------
\* pytimelog_close_no_raise (pt:2113-2236). res = the pins that refused it, 0 otherwise
procedure CloseNoRaise(cnFin, cnDet)
  variables cnH = 0, cnE = 0, cnP = 0, cnDefer = FALSE;
{
CN1: if (lclosed \/ ltl = 0) { res[self] := 0; return; };            \* the unlocked guard (pt:2125-2128)
CN2: call LockWritable();                                            \* pt:2138
CN3: if (lw[self] = "closed") { res[self] := 0; return; }
     else if (~cnFin /\ lhctx # 0 /\ (pins[lhctx] # 0 \/ Variant = "spin")) {   \* tl_py_pins_count, acquire (pt:2141-2142)
       core := "none"; res[self] := IF Variant = "spin" THEN 1 ELSE pins[lhctx]; return;   \* close() refuses (pt:2152-2155)
     } else {
       cnDefer := (lhctx # 0 /\ pins[lhctx] # 0);
       lclosed := TRUE; ended[ltl] := TRUE; closeReq[ltl] := TRUE;
       cnE := lectx; ltl := 0; lectx := 0;                            \* pt:2156-2160
       if (lhctx # 0 /\ pins[lhctx] # 0 /\ Variant # "F006") { cnH := 0; }   \* V-MEM-6 (pt:2178-2183)
       else { cnH := lhctx; lhctx := 0; };
       core := "none";
     };
CN4: if (~cnDefer \/ Variant = "defer") { call CloseEngine(cnE, ~finalizing /\ cnDet); };    \* pt:2185-2187
CN5: call EctxDecref(cnE);                                             \* pt:2189
CN6: if (cnH # 0) { call HctxDecref(cnH); };                             \* pt:2208-2210
CN7: res[self] := 0; return;
}

\* PyTimelog_close (pt:2239-2278); loop: the caller calls close() again while it raises
procedure Close(clLoop)
  variables clLeft = 0;
{
CL1: if (lclosed \/ ltl = 0) {
       if (Variant = "F174") { goto CLv1; } else { goto CLc1; };
     };
CL2: call CloseNoRaise(FALSE, TRUE);
CL3: if (res[self] # 0 /\ clLoop) { goto CL1; } else { return; };
CLc1: call LockCore();                                               \* the closed path under core_lock (pt:2241-2262)
CLc2: if (ltl = 0) {
        lclosed := TRUE;
        if (lhctx # 0 /\ pins[lhctx] = 0) { clLeft := lhctx; lhctx := 0; };
      };
      core := "none"; res[self] := 0;
CLc3: if (clLeft # 0) { call HctxDecref(clLeft); };
CLc4: return;
CLv1: if (lhctx # 0 /\ pins[lhctx] = 0) { res[self] := 0; } else { res[self] := 0; return; };   \* F-174 planted: 1.4.0
CLv2: clLeft := lhctx; lhctx := 0;                                     \* tl_py_timelog_drop_handle_ctx, no lock
CLv3: if (clLeft # 0) { call HctxDecref(clLeft); };
CLv4: return;
}

\* PyTimelog_exit (pt:3759-3787); exc: the with body raised. The with statement promises the close
procedure WithExit(wxExc)
{
WX1: if (ltl # 0) { closeReq[ltl] := TRUE; };
     call Close(FALSE);
WX2: if (res[self] # 0 /\ wxExc /\ Variant # "F098") { call CloseNoRaise(TRUE, TRUE); };   \* F-098's fallback (pt:3769-3781)
WX3: return;
}

\* the facade's reopen and configure (fa:308-325), PyTimelog_init (pt:2081-2099), pytimelog_init_impl (pt:1621-2058)
procedure Reopen()
  variables roPrev = 0, roPP = 0, roNE = 0;
{
RO0: if (~lclosed) { return; }                                      \* "Timelog must be closed to reopen" (fa:317-318)
     else if (Variant = "F005") { goto ROv1; };
RO1: if (linit) { return; } else { linit := TRUE; };                \* the compare-and-swap (pt:2087-2091)
RO2: if (ltl # 0) { linit := FALSE; return; }                        \* "Timelog already initialized" (pt:1624-1627)
     else { lclosed := TRUE; call LockCore(); };
RO4: if (lhctx # 0 /\ pins[lhctx] # 0) { core := "none"; linit := FALSE; return; }   \* pt:1644-1653: "Cannot reopen"
     else { core := "none"; };
RO5: roNE := nexte; nexte := nexte + 1;                               \* tl_py_handle_ctx_new, tl_open, which starts the
     eng[roNE] := "open"; kst[roNE] := "run"; ecnt[roNE] := 1; hcnt[roNE] := 1;   \* worker, engine_ctx_new (pt:1988, :2008, :2027)
RO6: call LockCore();
RO7: roPrev := lhctx; lhctx := roNE; lectx := roNE; ltl := roNE; lclosed := FALSE;   \* the publication (pt:2042-2055)
     core := "none";
RO8: if (roPrev # 0) { call HctxDecref(roPrev); };                       \* pt:2056
RO9: linit := FALSE; return;
ROv1: if (ltl # 0 \/ (lhctx # 0 /\ pins[lhctx] # 0)) { return; };  \* F-005 planted: 1.4.0's PyTimelog_init, no lock
ROv2: roPrev := lhctx; lhctx := 0;                                     \* tl_py_timelog_drop_handle_ctx before the conversions
     if (roPrev # 0) { call HctxDecref(roPrev); };
ROv3: roNE := nexte; nexte := nexte + 1; hcnt[roNE] := 1; lhctx := roNE;   \* handle_ctx published before tl_open
ROv4: eng[roNE] := "open"; kst[roNE] := "run"; ecnt[roNE] := 1;            \* tl_open: on_drop_ctx = that context
ROv5: lectx := roNE; ltl := roNE; lclosed := FALSE;
     return;
}

\* PyTimelog_append (pt:2391-2556) with tl_py_prenote_and_lock (pt:1138-1171)
procedure Write(wrX)
  variables wrC = 0, wrE = 0;
{
WR1: if (rst[wrX] # "none") { return; } else { call LockWritable(); };
WR2: if (lw[self] = "closed") { return; }
     else if (lhctx = 0) { crash := "a call reached an open log whose handle_ctx is NULL"; return; }
     else {
       wrC := lhctx; wrE := ltl;
       if (hfree[lhctx]) { uaf := uaf \cup {"incref of a freed handle context"}; };
       hcnt[lhctx] := hcnt[lhctx] + 1;                                \* tl_py_own_handle_ctx_locked
       if (Variant = "F092") { goto WRlate; }
       else if (Faults) { either { goto WRfail; } or { skip; }; };
     };
WR3: live[wrC][Obj[wrX]] := live[wrC][Obj[wrX]] + 1;                         \* Py_INCREF (pt:2515), then the entry (pt:1149)
     held[Obj[wrX]] := held[Obj[wrX]] + 1; heldc[wrC][Obj[wrX]] := heldc[wrC][Obj[wrX]] + 1;
WR4: if (eng[wrE] # "open") { uaf := uaf \cup {"tl_append on a freed engine"}; };   \* tl_append (pt:2527)
     rst[wrX] := "stored"; reng[wrX] := wrE;
     core := "none";                                                 \* tl_py_unlock_after_write (pt:2528)
WR5: if (initialized) { call Drain(wrC, FALSE); };                     \* pt:2553
WR6: call HctxDecref(wrC);
WR7: return;
WRfail: if (Variant = "F158") {                                      \* F-158 planted: stored, not tracked
          held[Obj[wrX]] := held[Obj[wrX]] + 1; heldc[wrC][Obj[wrX]] := heldc[wrC][Obj[wrX]] + 1; goto WR4;
        } else { core := "none"; };                                  \* MemoryError, nothing stored (pt:1157-1169, :2523-2525)
WRf2: call HctxDecref(wrC);
WRf3: return;
WRlate: held[Obj[wrX]] := held[Obj[wrX]] + 1; heldc[wrC][Obj[wrX]] := heldc[wrC][Obj[wrX]] + 1;   \* F-092 planted
     if (eng[wrE] # "open") { uaf := uaf \cup {"tl_append on a freed engine"}; };
     rst[wrX] := "stored"; reng[wrX] := wrE;
     core := "none";
WRlate2: live[wrC][Obj[wrX]] := live[wrC][Obj[wrX]] + 1;                     \* tl_py_live_note_insert after the unlock
     goto WR5;
}

\* delete_range (pt:3256-3275), tl_py_finish_tombstone_write (pt:3234-3253)
procedure Delete(deX)
  variables deC = 0, deE = 0;
{
DE1: call LockWritable();
DE2: if (lw[self] = "closed") { return; }
     else if (lhctx = 0) { crash := "a call reached an open log whose handle_ctx is NULL"; return; }
     else {
       deC := lhctx; deE := ltl; hcnt[lhctx] := hcnt[lhctx] + 1;
       if (eng[ltl] # "open") { uaf := uaf \cup {"tl_delete on a freed engine"}; };
       if (rst[deX] = "stored" /\ reng[deX] = ltl) { rst[deX] := "deleted"; };
       core := "none";
     };
DE3: if (initialized) { call Drain(deC, FALSE); };
DE4: call HctxDecref(deC);
DE5: return;
}

\* flush(): tl_py_core_call_strict (pt:1197-1226), the long call under the op token
procedure Flush()
  variables flC = 0, flE = 0;
{
FL1: call LockWritable();
FL2: if (lw[self] = "closed") { return; }
     else if (lhctx = 0) { crash := "a call reached an open log whose handle_ctx is NULL"; return; }
     else {
       flC := lhctx; flE := ltl; hcnt[lhctx] := hcnt[lhctx] + 1;
       opbusy := TRUE; opl := self; core := "none"; ts[self] := "det";   \* tl_py_begin_long_op_locked (pt:989-994), detach
     };
FL3: uaf := uaf \cup (IF eng[flE] # "open" THEN {"tl_flush on a freed engine"} ELSE {})
                \cup (IF hfree[flC] THEN {"on_drop into a freed handle context"} ELSE {});
     ret[flC] := ret[flC] \cup {x \in Rows : rst[x] = "deleted" /\ reng[x] = flE};   \* on_drop (ph:824-855)
     rst := [x \in Rows |-> IF rst[x] = "deleted" /\ reng[x] = flE THEN "dropped" ELSE rst[x]];
FL4: opbusy := FALSE; opl := "none";                                 \* tl_py_end_long_op (pt:998-1002), before re-attaching
FL5: call Reattach();
FL6: if (initialized) { call Drain(flC, FALSE); };
FL7: call HctxDecref(flC);
FL8: return;
}

\* stop_maintenance() (pt:3719-3732): tl_maint_stop under the op token
procedure StopMaint()
  variables smC = 0, smE = 0;
{
SM1: call LockWritable();
SM2: if (lw[self] = "closed") { return; }
     else if (lhctx = 0) { crash := "a call reached an open log whose handle_ctx is NULL"; return; }
     else {
       smC := lhctx; smE := ltl; hcnt[lhctx] := hcnt[lhctx] + 1;
       opbusy := TRUE; opl := self; core := "none"; ts[self] := "det";
     };
SM3: if (kst[smE] = "run") { kst[smE] := "stopping"; } else { goto SM5; };   \* tl_maint_stop (tt:1965-2014)
SM4: await ~kgone[smE]; kst[smE] := "stopped";
SM5: opbusy := FALSE; opl := "none";
SM6: call Reattach();
SM7: if (initialized) { call Drain(smC, FALSE); };
SM8: call HctxDecref(smC);
SM9: return;
}

\* start_maintenance() and the with statement's enter (pt:3681-3712, :3739-3755): tl_maint_start under core_lock
procedure StartMaint()
{
ST1: call LockWritable();
ST2: if (lw[self] = "closed") { return; }
     else {
       if (~forked /\ kst[ltl] = "stopped") { kst[ltl] := "run"; };   \* tt:1899-1951
       core := "none";
       return;
     };
}

\* a getter that takes an owned context reference: retired_queue_len (pt:4114-4122, :1027-1033)
procedure Getter()
  variables gtH = 0;
{
GT1: call LockCore();
GT2: gtH := lhctx;                                                     \* pt:1016-1017
GT3: if (gtH # 0) {
       if (hfree[gtH]) { uaf := uaf \cup {"incref of a freed handle context"}; };
       hcnt[gtH] := hcnt[gtH] + 1;                                       \* pt:1019
     };
     core := "none";
GT4: if (gtH # 0) {
       if (hfree[gtH]) { uaf := uaf \cup {"read of a freed handle context"}; };
       call HctxDecref(gtH);
     };
GT5: return;
}

\* ---------------- the cycle collector ----------------
\* PyTimelog_clear (pt:2366-2380)
procedure ClearL()
  variables ccH = 0;
{
CC1: if (ldead) { return; }
     else {
       lref := lref + 1;                                              \* delete_garbage holds a reference across tp_clear
       if (Variant = "F097") {                                        \* F-097 planted: only a closed log lets go
         if (lclosed \/ ltl = 0) { goto CC3; } else { goto CC4; };
       };
     };
CC2: call CloseNoRaise(TRUE, FALSE);
CC3: ccH := lhctx; lhctx := 0;                                         \* tl_py_timelog_drop_handle_ctx
     if (ccH # 0) { call HctxDecref(ccH); };
CC4: call DecL();
CC5: return;
}

\* gc.collect(): the traversal with the world stopped, finalizers once, the traversal again, then tp_clear
procedure GC()
  variables gcPick = "none", gcDone = {};
{
GC1: if (~Garbage) { return; };
GC2: if (Resurrect /\ ~Subclass) { either { lvars := lvars \cup {"G"}; lref := lref + 1; } or { skip; }; };
GC3: if (~lfin) { lfin := TRUE; call Finalize(); };
GC4: if (~Garbage) { return; };                                      \* handle_resurrected_objects
GC5: if ((~ldead /\ "L" \notin gcDone) \/ (Cycle = "reader" /\ rd[1] = "live" /\ "R" \notin gcDone)
         \/ (~ofree[CycObj] /\ cycEdge /\ PayloadClear /\ "P" \notin gcDone)) {  \* delete_garbage: tp_clear once each
       either { await ~ldead /\ "L" \notin gcDone; gcPick := "L"; }
       or { await Cycle = "reader" /\ rd[1] = "live" /\ "R" \notin gcDone; gcPick := "R"; }
       or { await ~ofree[CycObj] /\ cycEdge /\ PayloadClear /\ "P" \notin gcDone; gcPick := "P"; };
       gcDone := gcDone \cup {gcPick};
     } else { return; };
GC6: if (gcPick = "L") { call ClearL(); }
     else if (gcPick = "R") { call Release(1); }                        \* PyTimelogIter_clear (pi:212-216)
     else { cycEdge := FALSE;                                         \* the payload's tp_clear drops its reference
            if (Cycle = "log") { call DecL(); } else { call DropRdRef(1); }; };
GC7: if (~ldead /\ lref = 0) { call DeallocL(); };
GC8: goto GC5;
}

\* ---------------- process lifecycle ----------------
\* Py_FinalizeEx, or Py_EndInterpreter of a subinterpreter
procedure Exit()
  variables exPick = 0;
{
EX1: await \A t \in PyThreads \ ({"M"} \cup Daemon) : pc[t] = "Done";   \* wait_for_thread_shutdown
     if (Interp = "main") { finalizing := TRUE; stw := TRUE; };
EX2: await \A t \in PyThreads \ {"M"} : ts[t] \in {"det", "frozen", "gone"} \/ pc[t] \in SafeLabels;
     if (Interp = "main") { mustExit := TRUE; stw := FALSE; initialized := FALSE; };   \* daemons marked
     ended := [e \in Engs |-> TRUE];
EX3: \* finalize_modules: the main thread's globals go, in some order
     if (({"M", "G"} \cap lvars # {}) \/ \E i \in Rds : "M" \in rhold[i]) {
       either { await "M" \in lvars; exPick := 0; }
       or { await "G" \in lvars; exPick := -1; }
       or { with (i \in {j \in Rds : "M" \in rhold[j]}) { exPick := i; }; };
     } else { goto EX5; };
EX4: if (exPick = 0) { call DropLog("M"); } else if (exPick = -1) { call DropLog("G"); } else { call DropRd("M", exPick); };
EX4b: goto EX3;
EX5: call GC();
EX6: exited := TRUE; return;
}

\* os.fork() in the main thread; the rest of its script runs in the child (docs/operations.md:159-171)
procedure Fork()
{
FK1: await \A t \in PyThreads \ {"M"} : pc[t] \in SafeLabels;       \* no other thread inside a call
     forked := TRUE;
     ts := [t \in PyThreads |-> IF t = "M" THEN ts[t] ELSE "gone"];
     kgone := [e \in Engs |-> kst[e] \in {"run", "stopping"}];
     return;
}

procedure Join()
{
JN1: await \A t \in PyThreads \ ({"M"} \cup Daemon) : pc[t] = "Done";
     return;
}

\* ---------------- the threads ----------------
fair process (P \in PyThreads)
  variables op = <<"none">>;
{
PNext:
  while (step[self] <= Len(Script[self])) {
    op := Script[self][step[self]];
PSafe:
    call Safe();
PAny:
    if (op[1] = "any") { with (o \in op[2]) { op := o; }; };
PDo:
    if (op[1] = "read") { call Read(op[2]); }
    else if (op[1] = "rel") { call Release(op[2]); }
    else if (op[1] = "droprd") { call DropRd(self, op[2]); }
    else if (op[1] = "write") { call Write(op[2]); }
    else if (op[1] = "del") { call Delete(op[2]); }
    else if (op[1] = "flush") { call Flush(); }
    else if (op[1] = "close") { call Close(FALSE); }
    else if (op[1] = "closeloop") { call Close(TRUE); }
    else if (op[1] = "reopen") { call Reopen(); }
    else if (op[1] = "withexit") { call WithExit(op[2]); }
    else if (op[1] = "get") { call Getter(); }
    else if (op[1] = "stopm") { call StopMaint(); }
    else if (op[1] = "startm") { call StartMaint(); }
    else if (op[1] = "droplog") { call DropLog(self); }
    else if (op[1] = "dropobj") { uref[op[2]] := FALSE; call FreePayloads(); }
    else if (op[1] = "cycle") { rhold[1] := rhold[1] \ {self}; cycEdge := TRUE; }   \* CycObj takes reader 1 over
    else if (op[1] = "gc") { call GC(); }
    else if (op[1] = "exit") { call Exit(); }
    else if (op[1] = "fork") { call Fork(); }
    else if (op[1] = "join") { call Join(); }
    else { skip; };
PInc:
    step[self] := step[self] + 1;
  };
}

\* the engine's worker: a flush or compaction drops deleted rows, on_drop pushes a node each (ph:824-855)
fair process (K = "K")
{
KLoop:
  while (TRUE) {
    either {
      with (e \in {d \in Engs : kst[d] = "run" /\ eng[d] = "open" /\ ~kgone[d]},
            x \in {y \in Rows : rst[y] = "deleted" /\ reng[y] = e}) {
        if (hfree[e]) { uaf := uaf \cup {"on_drop into a freed handle context"}; };
        rst[x] := "dropped"; ret[e] := ret[e] \cup {x};
      };
    } or {
      await pc["M"] = "Done";   \* the run is over: a stutter, so an ended run is no deadlock
    };
  };
}
} *)
\* BEGIN TRANSLATION
CONSTANT defaultInitValue
VARIABLES lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, ldead, lvars, 
          lref, core, opbusy, opl, eng, ecnt, kst, kgone, esnap, ended, 
          closeReq, nexte, hcnt, hfree, pins, pinl, park, live, ret, guard, 
          again, heldc, rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
          reng_, rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
          initialized, forked, exited, step, res, lw, uaf, crash, relbad, pc, 
          stack

(* define statement *)
LiveOn(c) == {i \in Rds : rd[i] = "live" /\ rctx[i] = c}
Blocker(c, y) == CHOOSE i \in LiveOn(c) : y \in rsnap[i]

RdRefs(i) == Cardinality(rhold[i]) + (IF Cycle = "reader" /\ i = 1 /\ cycEdge /\ ~ofree[CycObj] THEN 1 ELSE 0)

Rep == IF lhctx # 0 /\ ~ldead THEN live[lhctx][CycObj] ELSE 0

Garbage == /\ Cycle # "none" /\ ~ofree[CycObj] /\ ~uref[CycObj] /\ cycEdge /\ ~ldead
           /\ lvars = {}
           /\ \A i \in Rds : rd[i] # "gone" => rhold[i] = {}
           /\ held[CycObj] = Rep
SafeLabels == {"SP", "Done"}

NoUAF == uaf = {}
NoCrash == crash = "none"
NoOverRelease == \A o \in Objs : held[o] >= 0
PayloadSafe == \A i \in Rds : rd[i] = "live" => \A x \in rsnap[i] : held[Obj[x]] > 0
RowsReadable == /\ \A x \in Rows : rst[x] = "stored" /\ reng[x] # 0 /\ ~ended[reng[x]] =>
                                     eng[reng[x]] = "open" /\ ltl = reng[x]
                /\ \A i \in Rds : rd[i] = "live" => eng[reng_[i]] = "open"
ReleaseExact == relbad = {}
AllDone == \A t \in PyThreads \ Daemon : pc[t] = "Done"
EndClean == (CheckEnd /\ AllDone /\ ~forked) =>
              /\ \A o \in Objs : held[o] = 0
              /\ \A e \in Engs : eng[e] # "open"
              /\ \A c \in Engs : hcnt[c] = 0

MainEnds == <>(pc["M"] = "Done")
CloseFinishes == \A e \in Engs : (closeReq[e] /\ ~\E i \in Rds : rd[i] = "live" /\ reng_[i] = e) ~> (eng[e] # "open")

VARIABLES lpC, upC, ceE, ceAllow, edE, hdC, raC, raTab, drC, drForce, drRel, 
          pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
          daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, clLeft, 
          wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, 
          smC, smE, gtH, ccH, gcPick, gcDone, exPick, op

vars == << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, ldead, lvars, 
           lref, core, opbusy, opl, eng, ecnt, kst, kgone, esnap, ended, 
           closeReq, nexte, hcnt, hfree, pins, pinl, park, live, ret, guard, 
           again, heldc, rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
           reng_, rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
           initialized, forked, exited, step, res, lw, uaf, crash, relbad, pc, 
           stack, lpC, upC, ceE, ceAllow, edE, hdC, raC, raTab, drC, drForce, 
           drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
           daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
           clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
           flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, op >>

ProcSet == (PyThreads) \cup {"K"}

Init == (* Global variables *)
        /\ lclosed = (Start # "open")
        /\ ltl = (IF Start = "open" THEN 1 ELSE 0)
        /\ lectx = (IF Start = "open" THEN 1 ELSE 0)
        /\ lhctx = (IF Start = "closed" THEN 0 ELSE 1)
        /\ linit = FALSE
        /\ lfin = (Start \in {"finkept", "finreader"})
        /\ ltracked = TRUE
        /\ ldead = FALSE
        /\ lvars = StartLVars
        /\ lref = Cardinality(StartLVars) + Cardinality({i \in Rds : StartReaders[i] # "none"})
                  + (IF Cycle = "log" THEN 1 ELSE 0)
        /\ core = "none"
        /\ opbusy = FALSE
        /\ opl = "none"
        /\ eng = [e \in Engs |-> IF e = 1 THEN (IF Start \in {"open", "finreader"} THEN "open" ELSE "freed") ELSE "none"]
        /\ ecnt = [e \in Engs |-> IF e = 1 /\ Start \in {"open", "finreader"}
                                   THEN (IF Start = "open" THEN 1 ELSE 0) + Cardinality({i \in Rds : StartReaders[i] # "none"}) ELSE 0]
        /\ kst = [e \in Engs |-> IF e = 1 THEN (IF Start \in {"open", "finreader"} THEN "run" ELSE "stopped") ELSE "none"]
        /\ kgone = [e \in Engs |-> FALSE]
        /\ esnap = [e \in Engs |-> IF e = 1 /\ Start \in {"open", "finreader"} THEN Cardinality({i \in Rds : StartReaders[i] # "none"}) ELSE 0]
        /\ ended = [e \in Engs |-> e = 1 /\ Start # "open"]
        /\ closeReq = [e \in Engs |-> e = 1 /\ Start = "finreader"]
        /\ nexte = 2
        /\ hcnt = [c \in Engs |-> IF c = 1 /\ Start # "closed" THEN 1 + Cardinality({i \in Rds : StartReaders[i] # "none"}) ELSE 0]
        /\ hfree = [c \in Engs |-> c = 1 /\ Start = "closed"]
        /\ pins = [c \in Engs |-> IF c = 1 THEN Cardinality({i \in Rds : StartReaders[i] # "none"}) ELSE 0]
        /\ pinl = [c \in Engs |-> "none"]
        /\ park = [c \in Engs |-> {}]
        /\ live = [c \in Engs |-> [o \in Objs |-> IF c = 1 /\ Start # "closed" THEN Cardinality({x \in StartRows : Obj[x] = o}) ELSE 0]]
        /\ ret = [c \in Engs |-> {}]
        /\ guard = [c \in Engs |-> "none"]
        /\ again = [c \in Engs |-> FALSE]
        /\ heldc = [c \in Engs |-> [o \in Objs |-> IF c = 1 /\ Start # "closed" THEN Cardinality({x \in StartRows : Obj[x] = o}) ELSE 0]]
        /\ rst = [x \in Rows |-> IF x \in StartRows /\ Start # "closed" THEN "stored" ELSE "none"]
        /\ reng = [x \in Rows |-> IF x \in StartRows /\ Start # "closed" THEN 1 ELSE 0]
        /\ held = [o \in Objs |-> IF Start # "closed" THEN Cardinality({x \in StartRows : Obj[x] = o}) ELSE 0]
        /\ uref = [o \in Objs |-> TRUE]
        /\ ofree = [o \in Objs |-> FALSE]
        /\ cycEdge = (Cycle = "log")
        /\ rd = [i \in Rds |-> IF StartReaders[i] # "none" THEN "live" ELSE "none"]
        /\ rctx = [i \in Rds |-> IF StartReaders[i] # "none" THEN 1 ELSE 0]
        /\ reng_ = [i \in Rds |-> IF StartReaders[i] # "none" THEN 1 ELSE 0]
        /\ rsnap = [i \in Rds |-> IF StartReaders[i] # "none" THEN StartRows ELSE {}]
        /\ rhold = [i \in Rds |-> IF StartReaders[i] # "none" THEN {StartReaders[i]} ELSE {}]
        /\ blk = [i \in Rds |-> {}]
        /\ ts = [t \in PyThreads |-> "att"]
        /\ stw = FALSE
        /\ mustExit = FALSE
        /\ finalizing = FALSE
        /\ initialized = TRUE
        /\ forked = FALSE
        /\ exited = FALSE
        /\ step = [t \in PyThreads |-> 1]
        /\ res = [t \in PyThreads |-> 0]
        /\ lw = [t \in PyThreads |-> "ok"]
        /\ uaf = {}
        /\ crash = "none"
        /\ relbad = {}
        (* Procedure LockPin *)
        /\ lpC = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure UnlockPin *)
        /\ upC = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure CloseEngine *)
        /\ ceE = [ self \in ProcSet |-> defaultInitValue]
        /\ ceAllow = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure EctxDecref *)
        /\ edE = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure HctxDecref *)
        /\ hdC = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure ReleaseAll *)
        /\ raC = [ self \in ProcSet |-> defaultInitValue]
        /\ raTab = [ self \in ProcSet |-> [o \in Objs |-> 0]]
        (* Procedure Drain *)
        /\ drC = [ self \in ProcSet |-> defaultInitValue]
        /\ drForce = [ self \in ProcSet |-> defaultInitValue]
        /\ drRel = [ self \in ProcSet |-> {}]
        (* Procedure PinsEnter *)
        /\ pnC = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure PinsExit *)
        /\ pxC = [ self \in ProcSet |-> defaultInitValue]
        /\ pxI = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure Read *)
        /\ rdI = [ self \in ProcSet |-> defaultInitValue]
        /\ rdC = [ self \in ProcSet |-> 0]
        /\ rdE = [ self \in ProcSet |-> 0]
        (* Procedure Release *)
        /\ rlI = [ self \in ProcSet |-> defaultInitValue]
        /\ rlC = [ self \in ProcSet |-> 0]
        /\ rlE = [ self \in ProcSet |-> 0]
        (* Procedure DropRd *)
        /\ ddT = [ self \in ProcSet |-> defaultInitValue]
        /\ ddI = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure DropRdRef *)
        /\ dfI = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure DeallocL *)
        /\ daE = [ self \in ProcSet |-> 0]
        /\ daH = [ self \in ProcSet |-> 0]
        (* Procedure DropLog *)
        /\ dgT = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure CloseNoRaise *)
        /\ cnFin = [ self \in ProcSet |-> defaultInitValue]
        /\ cnDet = [ self \in ProcSet |-> defaultInitValue]
        /\ cnH = [ self \in ProcSet |-> 0]
        /\ cnE = [ self \in ProcSet |-> 0]
        /\ cnP = [ self \in ProcSet |-> 0]
        /\ cnDefer = [ self \in ProcSet |-> FALSE]
        (* Procedure Close *)
        /\ clLoop = [ self \in ProcSet |-> defaultInitValue]
        /\ clLeft = [ self \in ProcSet |-> 0]
        (* Procedure WithExit *)
        /\ wxExc = [ self \in ProcSet |-> defaultInitValue]
        (* Procedure Reopen *)
        /\ roPrev = [ self \in ProcSet |-> 0]
        /\ roPP = [ self \in ProcSet |-> 0]
        /\ roNE = [ self \in ProcSet |-> 0]
        (* Procedure Write *)
        /\ wrX = [ self \in ProcSet |-> defaultInitValue]
        /\ wrC = [ self \in ProcSet |-> 0]
        /\ wrE = [ self \in ProcSet |-> 0]
        (* Procedure Delete *)
        /\ deX = [ self \in ProcSet |-> defaultInitValue]
        /\ deC = [ self \in ProcSet |-> 0]
        /\ deE = [ self \in ProcSet |-> 0]
        (* Procedure Flush *)
        /\ flC = [ self \in ProcSet |-> 0]
        /\ flE = [ self \in ProcSet |-> 0]
        (* Procedure StopMaint *)
        /\ smC = [ self \in ProcSet |-> 0]
        /\ smE = [ self \in ProcSet |-> 0]
        (* Procedure Getter *)
        /\ gtH = [ self \in ProcSet |-> 0]
        (* Procedure ClearL *)
        /\ ccH = [ self \in ProcSet |-> 0]
        (* Procedure GC *)
        /\ gcPick = [ self \in ProcSet |-> "none"]
        /\ gcDone = [ self \in ProcSet |-> {}]
        (* Procedure Exit *)
        /\ exPick = [ self \in ProcSet |-> 0]
        (* Process P *)
        /\ op = [self \in PyThreads |-> <<"none">>]
        /\ stack = [self \in ProcSet |-> << >>]
        /\ pc = [self \in ProcSet |-> CASE self \in PyThreads -> "PNext"
                                        [] self = "K" -> "KLoop"]

SP(self) == /\ pc[self] = "SP"
            /\ (~stw \/ self = "M") /\ ts[self] # "gone"
            /\ IF mustExit /\ self # "M" /\ self \in Daemon
                  THEN /\ ts' = [ts EXCEPT ![self] = "frozen"]
                       /\ pc' = [pc EXCEPT ![self] = "SPfrozen"]
                       /\ stack' = stack
                  ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                       /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                       /\ ts' = ts
            /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                            ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                            kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                            hfree, pins, pinl, park, live, ret, guard, again, 
                            heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                            rctx, reng_, rsnap, rhold, blk, stw, mustExit, 
                            finalizing, initialized, forked, exited, step, res, 
                            lw, uaf, crash, relbad, lpC, upC, ceE, ceAllow, 
                            edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                            pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                            dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                            cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, roNE, 
                            wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, smE, 
                            gtH, ccH, gcPick, gcDone, exPick, op >>

SPfrozen(self) == /\ pc[self] = "SPfrozen"
                  /\ FALSE
                  /\ pc' = [pc EXCEPT ![self] = "Error"]
                  /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                                  ltracked, ldead, lvars, lref, core, opbusy, 
                                  opl, eng, ecnt, kst, kgone, esnap, ended, 
                                  closeReq, nexte, hcnt, hfree, pins, pinl, 
                                  park, live, ret, guard, again, heldc, rst, 
                                  reng, held, uref, ofree, cycEdge, rd, rctx, 
                                  reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                                  finalizing, initialized, forked, exited, 
                                  step, res, lw, uaf, crash, relbad, stack, 
                                  lpC, upC, ceE, ceAllow, edE, hdC, raC, raTab, 
                                  drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                                  rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                                  dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                                  clLoop, clLeft, wxExc, roPrev, roPP, roNE, 
                                  wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                                  smE, gtH, ccH, gcPick, gcDone, exPick, op >>

Safe(self) == SP(self) \/ SPfrozen(self)

RA(self) == /\ pc[self] = "RA"
            /\ ~stw \/ self = "M"
            /\ IF mustExit /\ self # "M" /\ self \in Daemon
                  THEN /\ ts' = [ts EXCEPT ![self] = "frozen"]
                       /\ pc' = [pc EXCEPT ![self] = "RAfrozen"]
                       /\ stack' = stack
                  ELSE /\ ts' = [ts EXCEPT ![self] = "att"]
                       /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                       /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
            /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                            ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                            kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                            hfree, pins, pinl, park, live, ret, guard, again, 
                            heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                            rctx, reng_, rsnap, rhold, blk, stw, mustExit, 
                            finalizing, initialized, forked, exited, step, res, 
                            lw, uaf, crash, relbad, lpC, upC, ceE, ceAllow, 
                            edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                            pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                            dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                            cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, roNE, 
                            wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, smE, 
                            gtH, ccH, gcPick, gcDone, exPick, op >>

RAfrozen(self) == /\ pc[self] = "RAfrozen"
                  /\ FALSE
                  /\ pc' = [pc EXCEPT ![self] = "Error"]
                  /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                                  ltracked, ldead, lvars, lref, core, opbusy, 
                                  opl, eng, ecnt, kst, kgone, esnap, ended, 
                                  closeReq, nexte, hcnt, hfree, pins, pinl, 
                                  park, live, ret, guard, again, heldc, rst, 
                                  reng, held, uref, ofree, cycEdge, rd, rctx, 
                                  reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                                  finalizing, initialized, forked, exited, 
                                  step, res, lw, uaf, crash, relbad, stack, 
                                  lpC, upC, ceE, ceAllow, edE, hdC, raC, raTab, 
                                  drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                                  rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                                  dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                                  clLoop, clLeft, wxExc, roPrev, roPP, roNE, 
                                  wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                                  smE, gtH, ccH, gcPick, gcDone, exPick, op >>

Reattach(self) == RA(self) \/ RAfrozen(self)

LK1(self) == /\ pc[self] = "LK1"
             /\ IF core = "none"
                   THEN /\ core' = self
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ ts' = ts
                   ELSE /\ IF Variant \in {"F001", "F001alone"}
                              THEN /\ pc' = [pc EXCEPT ![self] = "LKatt"]
                                   /\ ts' = ts
                              ELSE /\ ts' = [ts EXCEPT ![self] = "det"]
                                   /\ pc' = [pc EXCEPT ![self] = "LKwait"]
                        /\ UNCHANGED << core, stack >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

LKwait(self) == /\ pc[self] = "LKwait"
                /\ core = "none"
                /\ pc' = [pc EXCEPT ![self] = "LKre"]
                /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                                ltracked, ldead, lvars, lref, core, opbusy, 
                                opl, eng, ecnt, kst, kgone, esnap, ended, 
                                closeReq, nexte, hcnt, hfree, pins, pinl, park, 
                                live, ret, guard, again, heldc, rst, reng, 
                                held, uref, ofree, cycEdge, rd, rctx, reng_, 
                                rsnap, rhold, blk, ts, stw, mustExit, 
                                finalizing, initialized, forked, exited, step, 
                                res, lw, uaf, crash, relbad, stack, lpC, upC, 
                                ceE, ceAllow, edE, hdC, raC, raTab, drC, 
                                drForce, drRel, pnC, pxC, pxI, rdI, rdC, rdE, 
                                rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                                cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                                clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, 
                                wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                                ccH, gcPick, gcDone, exPick, op >>

LKre(self) == /\ pc[self] = "LKre"
              /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Reattach",
                                                       pc        |->  "LKretry" ] >>
                                                   \o stack[self]]
              /\ pc' = [pc EXCEPT ![self] = "RA"]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                              rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                              dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                              wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                              ccH, gcPick, gcDone, exPick, op >>

LKretry(self) == /\ pc[self] = "LKretry"
                 /\ pc' = [pc EXCEPT ![self] = "LK1"]
                 /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                                 ltracked, ldead, lvars, lref, core, opbusy, 
                                 opl, eng, ecnt, kst, kgone, esnap, ended, 
                                 closeReq, nexte, hcnt, hfree, pins, pinl, 
                                 park, live, ret, guard, again, heldc, rst, 
                                 reng, held, uref, ofree, cycEdge, rd, rctx, 
                                 reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                                 finalizing, initialized, forked, exited, step, 
                                 res, lw, uaf, crash, relbad, stack, lpC, upC, 
                                 ceE, ceAllow, edE, hdC, raC, raTab, drC, 
                                 drForce, drRel, pnC, pxC, pxI, rdI, rdC, rdE, 
                                 rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                                 cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                                 clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, 
                                 wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                                 ccH, gcPick, gcDone, exPick, op >>

LKatt(self) == /\ pc[self] = "LKatt"
               /\ core = "none"
               /\ core' = self
               /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
               /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
               /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                               ltracked, ldead, lvars, lref, opbusy, opl, eng, 
                               ecnt, kst, kgone, esnap, ended, closeReq, nexte, 
                               hcnt, hfree, pins, pinl, park, live, ret, guard, 
                               again, heldc, rst, reng, held, uref, ofree, 
                               cycEdge, rd, rctx, reng_, rsnap, rhold, blk, ts, 
                               stw, mustExit, finalizing, initialized, forked, 
                               exited, step, res, lw, uaf, crash, relbad, lpC, 
                               upC, ceE, ceAllow, edE, hdC, raC, raTab, drC, 
                               drForce, drRel, pnC, pxC, pxI, rdI, rdC, rdE, 
                               rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                               cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                               clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, 
                               wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                               ccH, gcPick, gcDone, exPick, op >>

LockCore(self) == LK1(self) \/ LKwait(self) \/ LKre(self) \/ LKretry(self)
                     \/ LKatt(self)

LW1(self) == /\ pc[self] = "LW1"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockCore",
                                                      pc        |->  "LW2" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LK1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

LW2(self) == /\ pc[self] = "LW2"
             /\ IF lclosed \/ ltl = 0
                   THEN /\ core' = "none"
                        /\ lw' = [lw EXCEPT ![self] = "closed"]
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ ts' = ts
                   ELSE /\ IF ~opbusy
                              THEN /\ lw' = [lw EXCEPT ![self] = "ok"]
                                   /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                                   /\ UNCHANGED << core, ts >>
                              ELSE /\ core' = "none"
                                   /\ ts' = [ts EXCEPT ![self] = "det"]
                                   /\ pc' = [pc EXCEPT ![self] = "LW3"]
                                   /\ UNCHANGED << lw, stack >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, uaf, crash, relbad, lpC, upC, ceE, ceAllow, 
                             edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                             pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

LW3(self) == /\ pc[self] = "LW3"
             /\ opl = "none"
             /\ pc' = [pc EXCEPT ![self] = "LW4"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

LW4(self) == /\ pc[self] = "LW4"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Reattach",
                                                      pc        |->  "LW5" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "RA"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

LW5(self) == /\ pc[self] = "LW5"
             /\ pc' = [pc EXCEPT ![self] = "LW1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

LockWritable(self) == LW1(self) \/ LW2(self) \/ LW3(self) \/ LW4(self)
                         \/ LW5(self)

LP1(self) == /\ pc[self] = "LP1"
             /\ IF pinl[lpC[self]] = "none"
                   THEN /\ pinl' = [pinl EXCEPT ![lpC[self]] = self]
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ lpC' = [lpC EXCEPT ![self] = Head(stack[self]).lpC]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ UNCHANGED << park, ts >>
                   ELSE /\ IF Variant \in {"F167", "F001"}
                              THEN /\ park' = [park EXCEPT ![lpC[self]] = park[lpC[self]] \cup {self}]
                                   /\ ts' = [ts EXCEPT ![self] = "det"]
                                   /\ pc' = [pc EXCEPT ![self] = "LPpark"]
                              ELSE /\ pc' = [pc EXCEPT ![self] = "LPspin"]
                                   /\ UNCHANGED << park, ts >>
                        /\ UNCHANGED << pinl, stack, lpC >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, upC, ceE, ceAllow, edE, hdC, raC, 
                             raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

LPspin(self) == /\ pc[self] = "LPspin"
                /\ pinl[lpC[self]] = "none"
                /\ pinl' = [pinl EXCEPT ![lpC[self]] = self]
                /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                /\ lpC' = [lpC EXCEPT ![self] = Head(stack[self]).lpC]
                /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                                ltracked, ldead, lvars, lref, core, opbusy, 
                                opl, eng, ecnt, kst, kgone, esnap, ended, 
                                closeReq, nexte, hcnt, hfree, pins, park, live, 
                                ret, guard, again, heldc, rst, reng, held, 
                                uref, ofree, cycEdge, rd, rctx, reng_, rsnap, 
                                rhold, blk, ts, stw, mustExit, finalizing, 
                                initialized, forked, exited, step, res, lw, 
                                uaf, crash, relbad, upC, ceE, ceAllow, edE, 
                                hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                                pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                                dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                                cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, 
                                roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                                flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                                exPick, op >>

LPpark(self) == /\ pc[self] = "LPpark"
                /\ self \notin park[lpC[self]]
                /\ pc' = [pc EXCEPT ![self] = "LPre"]
                /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                                ltracked, ldead, lvars, lref, core, opbusy, 
                                opl, eng, ecnt, kst, kgone, esnap, ended, 
                                closeReq, nexte, hcnt, hfree, pins, pinl, park, 
                                live, ret, guard, again, heldc, rst, reng, 
                                held, uref, ofree, cycEdge, rd, rctx, reng_, 
                                rsnap, rhold, blk, ts, stw, mustExit, 
                                finalizing, initialized, forked, exited, step, 
                                res, lw, uaf, crash, relbad, stack, lpC, upC, 
                                ceE, ceAllow, edE, hdC, raC, raTab, drC, 
                                drForce, drRel, pnC, pxC, pxI, rdI, rdC, rdE, 
                                rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                                cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                                clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, 
                                wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                                ccH, gcPick, gcDone, exPick, op >>

LPre(self) == /\ pc[self] = "LPre"
              /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Reattach",
                                                       pc        |->  "LPown" ] >>
                                                   \o stack[self]]
              /\ pc' = [pc EXCEPT ![self] = "RA"]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                              rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                              dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                              wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                              ccH, gcPick, gcDone, exPick, op >>

LPown(self) == /\ pc[self] = "LPown"
               /\ IF pinl[lpC[self]] = self
                     THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                          /\ lpC' = [lpC EXCEPT ![self] = Head(stack[self]).lpC]
                          /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                     ELSE /\ pc' = [pc EXCEPT ![self] = "LP1"]
                          /\ UNCHANGED << stack, lpC >>
               /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                               ltracked, ldead, lvars, lref, core, opbusy, opl, 
                               eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                               nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                               guard, again, heldc, rst, reng, held, uref, 
                               ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                               blk, ts, stw, mustExit, finalizing, initialized, 
                               forked, exited, step, res, lw, uaf, crash, 
                               relbad, upC, ceE, ceAllow, edE, hdC, raC, raTab, 
                               drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                               rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                               dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                               clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                               wrC, wrE, deX, deC, deE, flC, flE, smC, smE, 
                               gtH, ccH, gcPick, gcDone, exPick, op >>

LockPin(self) == LP1(self) \/ LPspin(self) \/ LPpark(self) \/ LPre(self)
                    \/ LPown(self)

UP1(self) == /\ pc[self] = "UP1"
             /\ IF park[upC[self]] # {}
                   THEN /\ \E w \in park[upC[self]]:
                             /\ \/ /\ pinl' = [pinl EXCEPT ![upC[self]] = w]
                                \/ /\ pinl' = [pinl EXCEPT ![upC[self]] = "none"]
                             /\ park' = [park EXCEPT ![upC[self]] = park[upC[self]] \ {w}]
                   ELSE /\ pinl' = [pinl EXCEPT ![upC[self]] = "none"]
                        /\ park' = park
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ upC' = [upC EXCEPT ![self] = Head(stack[self]).upC]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, lpC, ceE, ceAllow, edE, hdC, raC, 
                             raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

UnlockPin(self) == UP1(self)

CE0(self) == /\ pc[self] = "CE0"
             /\ IF ceAllow[self]
                   THEN /\ ts' = [ts EXCEPT ![self] = "det"]
                   ELSE /\ TRUE
                        /\ ts' = ts
             /\ pc' = [pc EXCEPT ![self] = "CE1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

CE1(self) == /\ pc[self] = "CE1"
             /\ IF forked /\ Variant # "F030"
                   THEN /\ pc' = [pc EXCEPT ![self] = "CEre"]
                        /\ UNCHANGED << kst, uaf, crash >>
                   ELSE /\ IF eng[ceE[self]] = "freed"
                              THEN /\ uaf' = (uaf \cup {"tl_close of a freed engine"})
                                   /\ pc' = [pc EXCEPT ![self] = "CEre"]
                                   /\ UNCHANGED << kst, crash >>
                              ELSE /\ IF kst[ceE[self]] = "stopping"
                                         THEN /\ crash' = "tl_close aborts: the worker is being stopped (tt:406-411)"
                                              /\ pc' = [pc EXCEPT ![self] = "CEre"]
                                              /\ kst' = kst
                                         ELSE /\ IF kst[ceE[self]] = "run"
                                                    THEN /\ kst' = [kst EXCEPT ![ceE[self]] = "stopping"]
                                                         /\ pc' = [pc EXCEPT ![self] = "CE2"]
                                                    ELSE /\ pc' = [pc EXCEPT ![self] = "CEfree"]
                                                         /\ kst' = kst
                                              /\ crash' = crash
                                   /\ uaf' = uaf
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, relbad, stack, lpC, upC, ceE, ceAllow, 
                             edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                             pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

CE2(self) == /\ pc[self] = "CE2"
             /\ ~kgone[ceE[self]]
             /\ kst' = [kst EXCEPT ![ceE[self]] = "stopped"]
             /\ pc' = [pc EXCEPT ![self] = "CEfree"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

CEfree(self) == /\ pc[self] = "CEfree"
                /\ eng' = [eng EXCEPT ![ceE[self]] = "freed"]
                /\ pc' = [pc EXCEPT ![self] = "CEre"]
                /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                                ltracked, ldead, lvars, lref, core, opbusy, 
                                opl, ecnt, kst, kgone, esnap, ended, closeReq, 
                                nexte, hcnt, hfree, pins, pinl, park, live, 
                                ret, guard, again, heldc, rst, reng, held, 
                                uref, ofree, cycEdge, rd, rctx, reng_, rsnap, 
                                rhold, blk, ts, stw, mustExit, finalizing, 
                                initialized, forked, exited, step, res, lw, 
                                uaf, crash, relbad, stack, lpC, upC, ceE, 
                                ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                                drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                                rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, 
                                cnDet, cnH, cnE, cnP, cnDefer, clLoop, clLeft, 
                                wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, 
                                deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                                gcDone, exPick, op >>

CEre(self) == /\ pc[self] = "CEre"
              /\ IF ceAllow[self]
                    THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Reattach",
                                                                  pc        |->  "CEret" ] >>
                                                              \o stack[self]]
                         /\ pc' = [pc EXCEPT ![self] = "RA"]
                    ELSE /\ pc' = [pc EXCEPT ![self] = "CEret"]
                         /\ stack' = stack
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                              rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                              dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                              wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                              ccH, gcPick, gcDone, exPick, op >>

CEret(self) == /\ pc[self] = "CEret"
               /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
               /\ ceE' = [ceE EXCEPT ![self] = Head(stack[self]).ceE]
               /\ ceAllow' = [ceAllow EXCEPT ![self] = Head(stack[self]).ceAllow]
               /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
               /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                               ltracked, ldead, lvars, lref, core, opbusy, opl, 
                               eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                               nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                               guard, again, heldc, rst, reng, held, uref, 
                               ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                               blk, ts, stw, mustExit, finalizing, initialized, 
                               forked, exited, step, res, lw, uaf, crash, 
                               relbad, lpC, upC, edE, hdC, raC, raTab, drC, 
                               drForce, drRel, pnC, pxC, pxI, rdI, rdC, rdE, 
                               rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                               cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                               clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, 
                               wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                               ccH, gcPick, gcDone, exPick, op >>

CloseEngine(self) == CE0(self) \/ CE1(self) \/ CE2(self) \/ CEfree(self)
                        \/ CEre(self) \/ CEret(self)

ED1(self) == /\ pc[self] = "ED1"
             /\ IF ecnt[edE[self]] = 1
                   THEN /\ ecnt' = [ecnt EXCEPT ![edE[self]] = 0]
                        /\ pc' = [pc EXCEPT ![self] = "ED2"]
                        /\ UNCHANGED << stack, edE >>
                   ELSE /\ ecnt' = [ecnt EXCEPT ![edE[self]] = ecnt[edE[self]] - 1]
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ edE' = [edE EXCEPT ![self] = Head(stack[self]).edE]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, hdC, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

ED2(self) == /\ pc[self] = "ED2"
             /\ IF eng[edE[self]] = "open"
                   THEN /\ /\ ceAllow' = [ceAllow EXCEPT ![self] = ~finalizing]
                           /\ ceE' = [ceE EXCEPT ![self] = edE[self]]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "CloseEngine",
                                                                    pc        |->  "ED3",
                                                                    ceE       |->  ceE[self],
                                                                    ceAllow   |->  ceAllow[self] ] >>
                                                                \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "CE0"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "ED3"]
                        /\ UNCHANGED << stack, ceE, ceAllow >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                             clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                             wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                             ccH, gcPick, gcDone, exPick, op >>

ED3(self) == /\ pc[self] = "ED3"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ edE' = [edE EXCEPT ![self] = Head(stack[self]).edE]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, hdC, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

EctxDecref(self) == ED1(self) \/ ED2(self) \/ ED3(self)

HD1(self) == /\ pc[self] = "HD1"
             /\ IF hfree[hdC[self]]
                   THEN /\ uaf' = (uaf \cup {"decref of a freed handle context"})
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ hdC' = [hdC EXCEPT ![self] = Head(stack[self]).hdC]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ hcnt' = hcnt
                   ELSE /\ IF hcnt[hdC[self]] = 1
                              THEN /\ hcnt' = [hcnt EXCEPT ![hdC[self]] = 0]
                                   /\ pc' = [pc EXCEPT ![self] = "HD2"]
                                   /\ UNCHANGED << stack, hdC >>
                              ELSE /\ hcnt' = [hcnt EXCEPT ![hdC[self]] = hcnt[hdC[self]] - 1]
                                   /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                   /\ hdC' = [hdC EXCEPT ![self] = Head(stack[self]).hdC]
                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ uaf' = uaf
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, crash, relbad, lpC, upC, ceE, ceAllow, 
                             edE, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

HD2(self) == /\ pc[self] = "HD2"
             /\ IF initialized /\ pins[hdC[self]] = 0
                   THEN /\ /\ drC' = [drC EXCEPT ![self] = hdC[self]]
                           /\ drForce' = [drForce EXCEPT ![self] = TRUE]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Drain",
                                                                    pc        |->  "HD3",
                                                                    drRel     |->  drRel[self],
                                                                    drC       |->  drC[self],
                                                                    drForce   |->  drForce[self] ] >>
                                                                \o stack[self]]
                        /\ drRel' = [drRel EXCEPT ![self] = {}]
                        /\ pc' = [pc EXCEPT ![self] = "DR0"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "HD4"]
                        /\ UNCHANGED << stack, drC, drForce, drRel >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

HD3(self) == /\ pc[self] = "HD3"
             /\ /\ raC' = [raC EXCEPT ![self] = hdC[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "ReleaseAll",
                                                         pc        |->  "HD4",
                                                         raTab     |->  raTab[self],
                                                         raC       |->  raC[self] ] >>
                                                     \o stack[self]]
             /\ raTab' = [raTab EXCEPT ![self] = [o \in Objs |-> 0]]
             /\ pc' = [pc EXCEPT ![self] = "RE1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

HD4(self) == /\ pc[self] = "HD4"
             /\ IF initialized /\ \E o \in Objs : heldc[hdC[self]][o] # 0
                   THEN /\ relbad' = (relbad \cup {hdC[self]})
                   ELSE /\ TRUE
                        /\ UNCHANGED relbad
             /\ hfree' = [hfree EXCEPT ![hdC[self]] = TRUE]
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ hdC' = [hdC EXCEPT ![self] = Head(stack[self]).hdC]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, lpC, upC, ceE, ceAllow, edE, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                             clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                             wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                             ccH, gcPick, gcDone, exPick, op >>

HctxDecref(self) == HD1(self) \/ HD2(self) \/ HD3(self) \/ HD4(self)

RE1(self) == /\ pc[self] = "RE1"
             /\ \/ /\ raTab' = [raTab EXCEPT ![self] = live[raC[self]]]
                \/ /\ Variant = "F008" /\ Faults
                   /\ raTab' = [raTab EXCEPT ![self] = [o \in Objs |-> 0]]
             /\ live' = [live EXCEPT ![raC[self]] = [o \in Objs |-> 0]]
             /\ pc' = [pc EXCEPT ![self] = "RE2"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, drC, drForce, drRel, pnC, 
                             pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

RE2(self) == /\ pc[self] = "RE2"
             /\ held' = [o \in Objs |-> held[o] - raTab[self][o]]
             /\ heldc' = [heldc EXCEPT ![raC[self]] = [o \in Objs |-> heldc[raC[self]][o] - raTab[self][o]]]
             /\ pc' = [pc EXCEPT ![self] = "RE3"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             rst, reng, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, stack, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

RE3(self) == /\ pc[self] = "RE3"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "FreePayloads",
                                                      pc        |->  "RE4" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "FP1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

RE4(self) == /\ pc[self] = "RE4"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ raTab' = [raTab EXCEPT ![self] = Head(stack[self]).raTab]
             /\ raC' = [raC EXCEPT ![self] = Head(stack[self]).raC]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

ReleaseAll(self) == RE1(self) \/ RE2(self) \/ RE3(self) \/ RE4(self)

FP1(self) == /\ pc[self] = "FP1"
             /\ IF Cycle # "none" /\ ~ofree[CycObj] /\ ~uref[CycObj] /\ held[CycObj] = 0
                   THEN /\ ofree' = [ofree EXCEPT ![CycObj] = TRUE]
                        /\ IF cycEdge
                              THEN /\ IF Cycle = "log"
                                         THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DecL",
                                                                                       pc        |->  "FP2" ] >>
                                                                                   \o stack[self]]
                                              /\ pc' = [pc EXCEPT ![self] = "DL0"]
                                              /\ dfI' = dfI
                                         ELSE /\ /\ dfI' = [dfI EXCEPT ![self] = 1]
                                                 /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DropRdRef",
                                                                                          pc        |->  "FP2",
                                                                                          dfI       |->  dfI[self] ] >>
                                                                                      \o stack[self]]
                                              /\ pc' = [pc EXCEPT ![self] = "DF1"]
                              ELSE /\ pc' = [pc EXCEPT ![self] = "FP2"]
                                   /\ UNCHANGED << stack, dfI >>
                   ELSE /\ pc' = [pc EXCEPT ![self] = "FP2"]
                        /\ UNCHANGED << ofree, stack, dfI >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, daE, daH, dgT, cnFin, cnDet, cnH, 
                             cnE, cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

FP2(self) == /\ pc[self] = "FP2"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

FreePayloads(self) == FP1(self) \/ FP2(self)

DR0(self) == /\ pc[self] = "DR0"
             /\ IF hfree[drC[self]]
                   THEN /\ uaf' = (uaf \cup {"drain of a freed handle context"})
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ drRel' = [drRel EXCEPT ![self] = Head(stack[self]).drRel]
                        /\ drC' = [drC EXCEPT ![self] = Head(stack[self]).drC]
                        /\ drForce' = [drForce EXCEPT ![self] = Head(stack[self]).drForce]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                   ELSE /\ IF ~drForce[self] /\ ret[drC[self]] = {}
                              THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                   /\ drRel' = [drRel EXCEPT ![self] = Head(stack[self]).drRel]
                                   /\ drC' = [drC EXCEPT ![self] = Head(stack[self]).drC]
                                   /\ drForce' = [drForce EXCEPT ![self] = Head(stack[self]).drForce]
                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                              ELSE /\ pc' = [pc EXCEPT ![self] = "DR1"]
                                   /\ UNCHANGED << stack, drC, drForce, drRel >>
                        /\ uaf' = uaf
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, crash, relbad, lpC, upC, ceE, ceAllow, 
                             edE, hdC, raC, raTab, pnC, pxC, pxI, rdI, rdC, 
                             rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                             cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

DR1(self) == /\ pc[self] = "DR1"
             /\ IF guard[drC[self]] = "none"
                   THEN /\ guard' = [guard EXCEPT ![drC[self]] = self]
                        /\ pc' = [pc EXCEPT ![self] = "DR2"]
                        /\ UNCHANGED << again, stack, drC, drForce, drRel >>
                   ELSE /\ again' = [again EXCEPT ![drC[self]] = TRUE]
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ drRel' = [drRel EXCEPT ![self] = Head(stack[self]).drRel]
                        /\ drC' = [drC EXCEPT ![self] = Head(stack[self]).drC]
                        /\ drForce' = [drForce EXCEPT ![self] = Head(stack[self]).drForce]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ guard' = guard
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, pnC, pxC, pxI, rdI, rdC, rdE, rlI, 
                             rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, 
                             cnDet, cnH, cnE, cnP, cnDefer, clLoop, clLeft, 
                             wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, 
                             deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                             gcDone, exPick, op >>

DR2(self) == /\ pc[self] = "DR2"
             /\ /\ lpC' = [lpC EXCEPT ![self] = drC[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockPin",
                                                         pc        |->  "DR3",
                                                         lpC       |->  lpC[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LP1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, upC, ceE, ceAllow, 
                             edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                             pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DR3(self) == /\ pc[self] = "DR3"
             /\ IF drForce[self]
                   THEN /\ drRel' = [drRel EXCEPT ![self] = ret[drC[self]] \cup UNION {blk[i] : i \in {j \in Rds : rctx[j] = drC[self]}}]
                        /\ blk' = [i \in Rds |-> IF rctx[i] = drC[self] THEN {} ELSE blk[i]]
                   ELSE /\ IF Variant = "gate"
                              THEN /\ drRel' = [drRel EXCEPT ![self] = ret[drC[self]]]
                                   /\ blk' = blk
                              ELSE /\ drRel' = [drRel EXCEPT ![self] = {y \in ret[drC[self]] : LiveOn(drC[self]) = {} \/ ~\E i \in LiveOn(drC[self]) : y \in rsnap[i]}]
                                   /\ blk' = [i \in Rds |-> blk[i] \cup {y \in ret[drC[self]] : LiveOn(drC[self]) # {} /\ (\E j \in LiveOn(drC[self]) : y \in rsnap[j])
                                                                                               /\ Blocker(drC[self], y) = i}]
             /\ ret' = [ret EXCEPT ![drC[self]] = {}]
             /\ pc' = [pc EXCEPT ![self] = "DR4"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, pnC, 
                             pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DR4(self) == /\ pc[self] = "DR4"
             /\ /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "UnlockPin",
                                                         pc        |->  "DR5",
                                                         upC       |->  upC[self] ] >>
                                                     \o stack[self]]
                /\ upC' = [upC EXCEPT ![self] = drC[self]]
             /\ pc' = [pc EXCEPT ![self] = "UP1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, ceE, ceAllow, 
                             edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                             pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DR5(self) == /\ pc[self] = "DR5"
             /\ IF drRel[self] # {}
                   THEN /\ \E y \in drRel[self]:
                             /\ drRel' = [drRel EXCEPT ![self] = drRel[self] \ {y}]
                             /\ live' = [live EXCEPT ![drC[self]][Obj[y]] = IF live[drC[self]][Obj[y]] > 0 THEN live[drC[self]][Obj[y]] - 1 ELSE 0]
                             /\ held' = [held EXCEPT ![Obj[y]] = held[Obj[y]] - 1]
                             /\ heldc' = [heldc EXCEPT ![drC[self]][Obj[y]] = heldc[drC[self]][Obj[y]] - 1]
                        /\ pc' = [pc EXCEPT ![self] = "DR6"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "DR7"]
                        /\ UNCHANGED << live, heldc, held, drRel >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, ret, guard, again, rst, 
                             reng, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, stack, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

DR6(self) == /\ pc[self] = "DR6"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "FreePayloads",
                                                      pc        |->  "DR6b" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "FP1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

DR6b(self) == /\ pc[self] = "DR6b"
              /\ IF PayloadDel
                    THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Safe",
                                                                  pc        |->  "DR5" ] >>
                                                              \o stack[self]]
                         /\ pc' = [pc EXCEPT ![self] = "SP"]
                    ELSE /\ pc' = [pc EXCEPT ![self] = "DR5"]
                         /\ stack' = stack
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                              rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                              dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                              wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                              ccH, gcPick, gcDone, exPick, op >>

DR7(self) == /\ pc[self] = "DR7"
             /\ guard' = [guard EXCEPT ![drC[self]] = "none"]
             /\ IF again[drC[self]]
                   THEN /\ again' = [again EXCEPT ![drC[self]] = FALSE]
                        /\ pc' = [pc EXCEPT ![self] = "DR1"]
                        /\ UNCHANGED << stack, drC, drForce, drRel >>
                   ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ drRel' = [drRel EXCEPT ![self] = Head(stack[self]).drRel]
                        /\ drC' = [drC EXCEPT ![self] = Head(stack[self]).drC]
                        /\ drForce' = [drForce EXCEPT ![self] = Head(stack[self]).drForce]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ again' = again
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, pnC, pxC, pxI, rdI, rdC, rdE, rlI, 
                             rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, 
                             cnDet, cnH, cnE, cnP, cnDefer, clLoop, clLeft, 
                             wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, 
                             deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                             gcDone, exPick, op >>

Drain(self) == DR0(self) \/ DR1(self) \/ DR2(self) \/ DR3(self)
                  \/ DR4(self) \/ DR5(self) \/ DR6(self) \/ DR6b(self)
                  \/ DR7(self)

PN1(self) == /\ pc[self] = "PN1"
             /\ /\ lpC' = [lpC EXCEPT ![self] = pnC[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockPin",
                                                         pc        |->  "PN2",
                                                         lpC       |->  lpC[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LP1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, upC, ceE, ceAllow, 
                             edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                             pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

PN2(self) == /\ pc[self] = "PN2"
             /\ pins' = [pins EXCEPT ![pnC[self]] = pins[pnC[self]] + 1]
             /\ pc' = [pc EXCEPT ![self] = "PN3"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

PN3(self) == /\ pc[self] = "PN3"
             /\ /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "UnlockPin",
                                                         pc        |->  "PN4",
                                                         upC       |->  upC[self] ] >>
                                                     \o stack[self]]
                /\ upC' = [upC EXCEPT ![self] = pnC[self]]
             /\ pc' = [pc EXCEPT ![self] = "UP1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, ceE, ceAllow, 
                             edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                             pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

PN4(self) == /\ pc[self] = "PN4"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ pnC' = [pnC EXCEPT ![self] = Head(stack[self]).pnC]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, 
                             ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, 
                             cnE, cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

PinsEnter(self) == PN1(self) \/ PN2(self) \/ PN3(self) \/ PN4(self)

PX1(self) == /\ pc[self] = "PX1"
             /\ /\ lpC' = [lpC EXCEPT ![self] = pxC[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockPin",
                                                         pc        |->  "PX2",
                                                         lpC       |->  lpC[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LP1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, upC, ceE, ceAllow, 
                             edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                             pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

PX2(self) == /\ pc[self] = "PX2"
             /\ IF hfree[pxC[self]]
                   THEN /\ uaf' = (uaf \cup {"pin exit on a freed handle context"})
                   ELSE /\ TRUE
                        /\ uaf' = uaf
             /\ ret' = [ret EXCEPT ![pxC[self]] = ret[pxC[self]] \cup blk[pxI[self]]]
             /\ blk' = [blk EXCEPT ![pxI[self]] = {}]
             /\ pins' = [pins EXCEPT ![pxC[self]] = pins[pxC[self]] - 1]
             /\ pc' = [pc EXCEPT ![self] = "PX3"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pinl, park, live, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, crash, 
                             relbad, stack, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                             clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                             wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                             ccH, gcPick, gcDone, exPick, op >>

PX3(self) == /\ pc[self] = "PX3"
             /\ /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "UnlockPin",
                                                         pc        |->  "PX4",
                                                         upC       |->  upC[self] ] >>
                                                     \o stack[self]]
                /\ upC' = [upC EXCEPT ![self] = pxC[self]]
             /\ pc' = [pc EXCEPT ![self] = "UP1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, ceE, ceAllow, 
                             edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                             pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

PX4(self) == /\ pc[self] = "PX4"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ pxC' = [pxC EXCEPT ![self] = Head(stack[self]).pxC]
             /\ pxI' = [pxI EXCEPT ![self] = Head(stack[self]).pxI]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

PinsExit(self) == PX1(self) \/ PX2(self) \/ PX3(self) \/ PX4(self)

RD1(self) == /\ pc[self] = "RD1"
             /\ IF rd[rdI[self]] # "none"
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ rdC' = [rdC EXCEPT ![self] = Head(stack[self]).rdC]
                        /\ rdE' = [rdE EXCEPT ![self] = Head(stack[self]).rdE]
                        /\ rdI' = [rdI EXCEPT ![self] = Head(stack[self]).rdI]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                   ELSE /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockCore",
                                                                 pc        |->  "RD2" ] >>
                                                             \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "LK1"]
                        /\ UNCHANGED << rdI, rdC, rdE >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

RD2(self) == /\ pc[self] = "RD2"
             /\ IF lclosed \/ ltl = 0
                   THEN /\ core' = "none"
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ rdC' = [rdC EXCEPT ![self] = Head(stack[self]).rdC]
                        /\ rdE' = [rdE EXCEPT ![self] = Head(stack[self]).rdE]
                        /\ rdI' = [rdI EXCEPT ![self] = Head(stack[self]).rdI]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ UNCHANGED << ecnt, hcnt, uaf, crash >>
                   ELSE /\ IF lhctx = 0
                              THEN /\ crash' = "a call reached an open log whose handle_ctx is NULL"
                                   /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                   /\ rdC' = [rdC EXCEPT ![self] = Head(stack[self]).rdC]
                                   /\ rdE' = [rdE EXCEPT ![self] = Head(stack[self]).rdE]
                                   /\ rdI' = [rdI EXCEPT ![self] = Head(stack[self]).rdI]
                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                                   /\ UNCHANGED << ecnt, hcnt, uaf >>
                              ELSE /\ rdC' = [rdC EXCEPT ![self] = lhctx]
                                   /\ rdE' = [rdE EXCEPT ![self] = lectx]
                                   /\ IF hfree[lhctx]
                                         THEN /\ uaf' = (uaf \cup {"incref of a freed handle context"})
                                         ELSE /\ TRUE
                                              /\ uaf' = uaf
                                   /\ hcnt' = [hcnt EXCEPT ![lhctx] = hcnt[lhctx] + 1]
                                   /\ ecnt' = [ecnt EXCEPT ![lectx] = ecnt[lectx] + 1]
                                   /\ pc' = [pc EXCEPT ![self] = "RD3"]
                                   /\ UNCHANGED << crash, stack, rdI >>
                        /\ core' = core
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, opbusy, opl, eng, kst, kgone, 
                             esnap, ended, closeReq, nexte, hfree, pins, pinl, 
                             park, live, ret, guard, again, heldc, rst, reng, 
                             held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, 
                             relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                             raTab, drC, drForce, drRel, pnC, pxC, pxI, rlI, 
                             rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, 
                             cnDet, cnH, cnE, cnP, cnDefer, clLoop, clLeft, 
                             wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, 
                             deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                             gcDone, exPick, op >>

RD3(self) == /\ pc[self] = "RD3"
             /\ /\ pnC' = [pnC EXCEPT ![self] = rdC[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "PinsEnter",
                                                         pc        |->  "RD4",
                                                         pnC       |->  pnC[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "PN1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, 
                             ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, 
                             cnE, cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

RD4(self) == /\ pc[self] = "RD4"
             /\ IF eng[rdE[self]] # "open"
                   THEN /\ uaf' = (uaf \cup {"snapshot of a freed engine"})
                   ELSE /\ TRUE
                        /\ uaf' = uaf
             /\ rsnap' = [rsnap EXCEPT ![rdI[self]] = {x \in Rows : rst[x] = "stored" /\ reng[x] = rdE[self]}]
             /\ esnap' = [esnap EXCEPT ![rdE[self]] = esnap[rdE[self]] + 1]
             /\ rd' = [rd EXCEPT ![rdI[self]] = "live"]
             /\ rctx' = [rctx EXCEPT ![rdI[self]] = rdC[self]]
             /\ reng_' = [reng_ EXCEPT ![rdI[self]] = rdE[self]]
             /\ rhold' = [rhold EXCEPT ![rdI[self]] = {self}]
             /\ lref' = lref + 1
             /\ core' = "none"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ rdC' = [rdC EXCEPT ![self] = Head(stack[self]).rdC]
             /\ rdE' = [rdE EXCEPT ![self] = Head(stack[self]).rdE]
             /\ rdI' = [rdI EXCEPT ![self] = Head(stack[self]).rdI]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, opbusy, opl, eng, ecnt, kst, kgone, 
                             ended, closeReq, nexte, hcnt, hfree, pins, pinl, 
                             park, live, ret, guard, again, heldc, rst, reng, 
                             held, uref, ofree, cycEdge, blk, ts, stw, 
                             mustExit, finalizing, initialized, forked, exited, 
                             step, res, lw, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rlI, rlC, rlE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

Read(self) == RD1(self) \/ RD2(self) \/ RD3(self) \/ RD4(self)

RL1(self) == /\ pc[self] = "RL1"
             /\ IF rd[rlI[self]] # "live"
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ rlC' = [rlC EXCEPT ![self] = Head(stack[self]).rlC]
                        /\ rlE' = [rlE EXCEPT ![self] = Head(stack[self]).rlE]
                        /\ rlI' = [rlI EXCEPT ![self] = Head(stack[self]).rlI]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ rd' = rd
                   ELSE /\ rd' = [rd EXCEPT ![rlI[self]] = "rel"]
                        /\ rlC' = [rlC EXCEPT ![self] = rctx[rlI[self]]]
                        /\ rlE' = [rlE EXCEPT ![self] = reng_[rlI[self]]]
                        /\ IF Variant = "F177"
                              THEN /\ pc' = [pc EXCEPT ![self] = "RLx1"]
                              ELSE /\ pc' = [pc EXCEPT ![self] = "RL2"]
                        /\ UNCHANGED << stack, rlI >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

RL2(self) == /\ pc[self] = "RL2"
             /\ IF eng[rlE[self]] = "freed"
                   THEN /\ uaf' = (uaf \cup {"snapshot release after the engine was freed"})
                   ELSE /\ TRUE
                        /\ uaf' = uaf
             /\ esnap' = [esnap EXCEPT ![rlE[self]] = esnap[rlE[self]] - 1]
             /\ pc' = [pc EXCEPT ![self] = "RL3"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

RL3(self) == /\ pc[self] = "RL3"
             /\ /\ pxC' = [pxC EXCEPT ![self] = rlC[self]]
                /\ pxI' = [pxI EXCEPT ![self] = rlI[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "PinsExit",
                                                         pc        |->  "RL4",
                                                         pxC       |->  pxC[self],
                                                         pxI       |->  pxI[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "PX1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

RL4(self) == /\ pc[self] = "RL4"
             /\ IF initialized
                   THEN /\ /\ drC' = [drC EXCEPT ![self] = rlC[self]]
                           /\ drForce' = [drForce EXCEPT ![self] = FALSE]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Drain",
                                                                    pc        |->  "RL5",
                                                                    drRel     |->  drRel[self],
                                                                    drC       |->  drC[self],
                                                                    drForce   |->  drForce[self] ] >>
                                                                \o stack[self]]
                        /\ drRel' = [drRel EXCEPT ![self] = {}]
                        /\ pc' = [pc EXCEPT ![self] = "DR0"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "RL5"]
                        /\ UNCHANGED << stack, drC, drForce, drRel >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

RL5(self) == /\ pc[self] = "RL5"
             /\ /\ edE' = [edE EXCEPT ![self] = rlE[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "EctxDecref",
                                                         pc        |->  "RL6",
                                                         edE       |->  edE[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "ED1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, hdC, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

RL6(self) == /\ pc[self] = "RL6"
             /\ /\ hdC' = [hdC EXCEPT ![self] = rlC[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                         pc        |->  "RL7",
                                                         hdC       |->  hdC[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "HD1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

RL7(self) == /\ pc[self] = "RL7"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DecL",
                                                      pc        |->  "RL8" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "DL0"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

RL8(self) == /\ pc[self] = "RL8"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ rlC' = [rlC EXCEPT ![self] = Head(stack[self]).rlC]
             /\ rlE' = [rlE EXCEPT ![self] = Head(stack[self]).rlE]
             /\ rlI' = [rlI EXCEPT ![self] = Head(stack[self]).rlI]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

RLx1(self) == /\ pc[self] = "RLx1"
              /\ /\ pxC' = [pxC EXCEPT ![self] = rlC[self]]
                 /\ pxI' = [pxI EXCEPT ![self] = rlI[self]]
                 /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "PinsExit",
                                                          pc        |->  "RLx2",
                                                          pxC       |->  pxC[self],
                                                          pxI       |->  pxI[self] ] >>
                                                      \o stack[self]]
              /\ pc' = [pc EXCEPT ![self] = "PX1"]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, rdI, rdC, rdE, 
                              rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                              cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                              clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                              deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                              gcPick, gcDone, exPick, op >>

RLx2(self) == /\ pc[self] = "RLx2"
              /\ IF eng[rlE[self]] = "freed"
                    THEN /\ uaf' = (uaf \cup {"snapshot release after the engine was freed"})
                    ELSE /\ TRUE
                         /\ uaf' = uaf
              /\ esnap' = [esnap EXCEPT ![rlE[self]] = esnap[rlE[self]] - 1]
              /\ pc' = [pc EXCEPT ![self] = "RL4"]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, ended, closeReq, nexte, 
                              hcnt, hfree, pins, pinl, park, live, ret, guard, 
                              again, heldc, rst, reng, held, uref, ofree, 
                              cycEdge, rd, rctx, reng_, rsnap, rhold, blk, ts, 
                              stw, mustExit, finalizing, initialized, forked, 
                              exited, step, res, lw, crash, relbad, stack, lpC, 
                              upC, ceE, ceAllow, edE, hdC, raC, raTab, drC, 
                              drForce, drRel, pnC, pxC, pxI, rdI, rdC, rdE, 
                              rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                              cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                              clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                              deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                              gcPick, gcDone, exPick, op >>

Release(self) == RL1(self) \/ RL2(self) \/ RL3(self) \/ RL4(self)
                    \/ RL5(self) \/ RL6(self) \/ RL7(self) \/ RL8(self)
                    \/ RLx1(self) \/ RLx2(self)

DD1(self) == /\ pc[self] = "DD1"
             /\ IF ddT[self] \notin rhold[ddI[self]]
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ ddT' = [ddT EXCEPT ![self] = Head(stack[self]).ddT]
                        /\ ddI' = [ddI EXCEPT ![self] = Head(stack[self]).ddI]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ rhold' = rhold
                   ELSE /\ rhold' = [rhold EXCEPT ![ddI[self]] = rhold[ddI[self]] \ {ddT[self]}]
                        /\ IF Cardinality(rhold'[ddI[self]] \ {ddT[self]}) + (IF Cycle = "reader" /\ ddI[self] = 1 /\ cycEdge /\ ~ofree[CycObj] THEN 1 ELSE 0) > 0
                              THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                   /\ ddT' = [ddT EXCEPT ![self] = Head(stack[self]).ddT]
                                   /\ ddI' = [ddI EXCEPT ![self] = Head(stack[self]).ddI]
                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                              ELSE /\ pc' = [pc EXCEPT ![self] = "DD2"]
                                   /\ UNCHANGED << stack, ddT, ddI >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DD2(self) == /\ pc[self] = "DD2"
             /\ /\ rlI' = [rlI EXCEPT ![self] = ddI[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Release",
                                                         pc        |->  "DD3",
                                                         rlC       |->  rlC[self],
                                                         rlE       |->  rlE[self],
                                                         rlI       |->  rlI[self] ] >>
                                                     \o stack[self]]
             /\ rlC' = [rlC EXCEPT ![self] = 0]
             /\ rlE' = [rlE EXCEPT ![self] = 0]
             /\ pc' = [pc EXCEPT ![self] = "RL1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DD3(self) == /\ pc[self] = "DD3"
             /\ rd' = [rd EXCEPT ![ddI[self]] = "gone"]
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ ddT' = [ddT EXCEPT ![self] = Head(stack[self]).ddT]
             /\ ddI' = [ddI EXCEPT ![self] = Head(stack[self]).ddI]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DropRd(self) == DD1(self) \/ DD2(self) \/ DD3(self)

DF1(self) == /\ pc[self] = "DF1"
             /\ cycEdge' = FALSE
             /\ IF Cardinality(rhold[dfI[self]]) > 0 \/ rd[dfI[self]] = "gone"
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ dfI' = [dfI EXCEPT ![self] = Head(stack[self]).dfI]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "DF2"]
                        /\ UNCHANGED << stack, dfI >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, daE, daH, dgT, cnFin, cnDet, cnH, 
                             cnE, cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

DF2(self) == /\ pc[self] = "DF2"
             /\ /\ rlI' = [rlI EXCEPT ![self] = dfI[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Release",
                                                         pc        |->  "DF3",
                                                         rlC       |->  rlC[self],
                                                         rlE       |->  rlE[self],
                                                         rlI       |->  rlI[self] ] >>
                                                     \o stack[self]]
             /\ rlC' = [rlC EXCEPT ![self] = 0]
             /\ rlE' = [rlE EXCEPT ![self] = 0]
             /\ pc' = [pc EXCEPT ![self] = "RL1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, ddT, ddI, 
                             dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DF3(self) == /\ pc[self] = "DF3"
             /\ rd' = [rd EXCEPT ![dfI[self]] = "gone"]
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ dfI' = [dfI EXCEPT ![self] = Head(stack[self]).dfI]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, daE, daH, dgT, cnFin, cnDet, cnH, 
                             cnE, cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

DropRdRef(self) == DF1(self) \/ DF2(self) \/ DF3(self)

DL0(self) == /\ pc[self] = "DL0"
             /\ IF lref = 1
                   THEN /\ lref' = 0
                        /\ pc' = [pc EXCEPT ![self] = "DL1"]
                        /\ stack' = stack
                   ELSE /\ lref' = lref - 1
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, core, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

DL1(self) == /\ pc[self] = "DL1"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DeallocL",
                                                      pc        |->  "DL2",
                                                      daE       |->  daE[self],
                                                      daH       |->  daH[self] ] >>
                                                  \o stack[self]]
             /\ daE' = [daE EXCEPT ![self] = 0]
             /\ daH' = [daH EXCEPT ![self] = 0]
             /\ pc' = [pc EXCEPT ![self] = "DA1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DL2(self) == /\ pc[self] = "DL2"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

DecL(self) == DL0(self) \/ DL1(self) \/ DL2(self)

DA1(self) == /\ pc[self] = "DA1"
             /\ IF Variant = "F093"
                   THEN /\ ltracked' = FALSE
                   ELSE /\ ltracked' = TRUE
             /\ pc' = [pc EXCEPT ![self] = "DA2"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ldead, 
                             lvars, lref, core, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

DA2(self) == /\ pc[self] = "DA2"
             /\ IF PyDebug /\ ~ltracked
                   THEN /\ crash' = "CPython 3.14 debug: finalizer called on an untracked object"
                   ELSE /\ TRUE
                        /\ crash' = crash
             /\ IF ~lfin
                   THEN /\ lfin' = TRUE
                        /\ lref' = 1
                        /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Finalize",
                                                                 pc        |->  "DA3" ] >>
                                                             \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "FZ1"]
                   ELSE /\ lref' = 1
                        /\ pc' = [pc EXCEPT ![self] = "DA3"]
                        /\ UNCHANGED << lfin, stack >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, ltracked, 
                             ldead, lvars, core, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, relbad, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DA3(self) == /\ pc[self] = "DA3"
             /\ IF lref > 1
                   THEN /\ lref' = lref - 1
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ daE' = [daE EXCEPT ![self] = Head(stack[self]).daE]
                        /\ daH' = [daH EXCEPT ![self] = Head(stack[self]).daH]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ UNCHANGED ltracked
                   ELSE /\ lref' = 0
                        /\ ltracked' = FALSE
                        /\ pc' = [pc EXCEPT ![self] = "DA4"]
                        /\ UNCHANGED << stack, daE, daH >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ldead, 
                             lvars, core, opbusy, opl, eng, ecnt, kst, kgone, 
                             esnap, ended, closeReq, nexte, hcnt, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, dgT, 
                             cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

DA4(self) == /\ pc[self] = "DA4"
             /\ daE' = [daE EXCEPT ![self] = lectx]
             /\ lectx' = 0
             /\ ldead' = TRUE
             /\ IF daE'[self] # 0
                   THEN /\ /\ edE' = [edE EXCEPT ![self] = daE'[self]]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "EctxDecref",
                                                                    pc        |->  "DA5",
                                                                    edE       |->  edE[self] ] >>
                                                                \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "ED1"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "DA5"]
                        /\ UNCHANGED << stack, edE >>
             /\ UNCHANGED << lclosed, ltl, lhctx, linit, lfin, ltracked, lvars, 
                             lref, core, opbusy, opl, eng, ecnt, kst, kgone, 
                             esnap, ended, closeReq, nexte, hcnt, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, lpC, upC, ceE, ceAllow, hdC, raC, 
                             raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daH, dgT, 
                             cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

DA5(self) == /\ pc[self] = "DA5"
             /\ daH' = [daH EXCEPT ![self] = lhctx]
             /\ lhctx' = 0
             /\ IF daH'[self] # 0
                   THEN /\ /\ hdC' = [hdC EXCEPT ![self] = daH'[self]]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                                    pc        |->  "DA6",
                                                                    hdC       |->  hdC[self] ] >>
                                                                \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "HD1"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "DA6"]
                        /\ UNCHANGED << stack, hdC >>
             /\ UNCHANGED << lclosed, ltl, lectx, linit, lfin, ltracked, ldead, 
                             lvars, lref, core, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DA6(self) == /\ pc[self] = "DA6"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ daE' = [daE EXCEPT ![self] = Head(stack[self]).daE]
             /\ daH' = [daH EXCEPT ![self] = Head(stack[self]).daH]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DeallocL(self) == DA1(self) \/ DA2(self) \/ DA3(self) \/ DA4(self)
                     \/ DA5(self) \/ DA6(self)

FZ1(self) == /\ pc[self] = "FZ1"
             /\ IF Subclass
                   THEN /\ IF Resurrect
                              THEN /\ \/ /\ lvars' = (lvars \cup {"G"})
                                         /\ lref' = lref + 1
                                      \/ /\ TRUE
                                         /\ UNCHANGED <<lvars, lref>>
                              ELSE /\ TRUE
                                   /\ UNCHANGED << lvars, lref >>
                        /\ pc' = [pc EXCEPT ![self] = "FZ2"]
                        /\ UNCHANGED << stack, cnFin, cnDet, cnH, cnE, cnP, 
                                        cnDefer >>
                   ELSE /\ /\ cnDet' = [cnDet EXCEPT ![self] = FALSE]
                           /\ cnFin' = [cnFin EXCEPT ![self] = TRUE]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "CloseNoRaise",
                                                                    pc        |->  "FZ2",
                                                                    cnH       |->  cnH[self],
                                                                    cnE       |->  cnE[self],
                                                                    cnP       |->  cnP[self],
                                                                    cnDefer   |->  cnDefer[self],
                                                                    cnFin     |->  cnFin[self],
                                                                    cnDet     |->  cnDet[self] ] >>
                                                                \o stack[self]]
                        /\ cnH' = [cnH EXCEPT ![self] = 0]
                        /\ cnE' = [cnE EXCEPT ![self] = 0]
                        /\ cnP' = [cnP EXCEPT ![self] = 0]
                        /\ cnDefer' = [cnDefer EXCEPT ![self] = FALSE]
                        /\ pc' = [pc EXCEPT ![self] = "CN1"]
                        /\ UNCHANGED << lvars, lref >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, core, opbusy, opl, eng, ecnt, kst, kgone, 
                             esnap, ended, closeReq, nexte, hcnt, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

FZ2(self) == /\ pc[self] = "FZ2"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

Finalize(self) == FZ1(self) \/ FZ2(self)

DG1(self) == /\ pc[self] = "DG1"
             /\ IF dgT[self] \notin lvars
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ dgT' = [dgT EXCEPT ![self] = Head(stack[self]).dgT]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ lvars' = lvars
                   ELSE /\ lvars' = lvars \ {dgT[self]}
                        /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DecL",
                                                                 pc        |->  "DG2" ] >>
                                                             \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "DL0"]
                        /\ dgT' = dgT
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lref, core, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, cnFin, cnDet, cnH, 
                             cnE, cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

DG2(self) == /\ pc[self] = "DG2"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ dgT' = [dgT EXCEPT ![self] = Head(stack[self]).dgT]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, cnFin, cnDet, cnH, 
                             cnE, cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

DropLog(self) == DG1(self) \/ DG2(self)

CN1(self) == /\ pc[self] = "CN1"
             /\ IF lclosed \/ ltl = 0
                   THEN /\ res' = [res EXCEPT ![self] = 0]
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ cnH' = [cnH EXCEPT ![self] = Head(stack[self]).cnH]
                        /\ cnE' = [cnE EXCEPT ![self] = Head(stack[self]).cnE]
                        /\ cnP' = [cnP EXCEPT ![self] = Head(stack[self]).cnP]
                        /\ cnDefer' = [cnDefer EXCEPT ![self] = Head(stack[self]).cnDefer]
                        /\ cnFin' = [cnFin EXCEPT ![self] = Head(stack[self]).cnFin]
                        /\ cnDet' = [cnDet EXCEPT ![self] = Head(stack[self]).cnDet]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "CN2"]
                        /\ UNCHANGED << res, stack, cnFin, cnDet, cnH, cnE, 
                                        cnP, cnDefer >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, lw, 
                             uaf, crash, relbad, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, clLoop, clLeft, wxExc, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

CN2(self) == /\ pc[self] = "CN2"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockWritable",
                                                      pc        |->  "CN3" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LW1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

CN3(self) == /\ pc[self] = "CN3"
             /\ IF lw[self] = "closed"
                   THEN /\ res' = [res EXCEPT ![self] = 0]
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ cnH' = [cnH EXCEPT ![self] = Head(stack[self]).cnH]
                        /\ cnE' = [cnE EXCEPT ![self] = Head(stack[self]).cnE]
                        /\ cnP' = [cnP EXCEPT ![self] = Head(stack[self]).cnP]
                        /\ cnDefer' = [cnDefer EXCEPT ![self] = Head(stack[self]).cnDefer]
                        /\ cnFin' = [cnFin EXCEPT ![self] = Head(stack[self]).cnFin]
                        /\ cnDet' = [cnDet EXCEPT ![self] = Head(stack[self]).cnDet]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ UNCHANGED << lclosed, ltl, lectx, lhctx, core, 
                                        ended, closeReq >>
                   ELSE /\ IF ~cnFin[self] /\ lhctx # 0 /\ (pins[lhctx] # 0 \/ Variant = "spin")
                              THEN /\ core' = "none"
                                   /\ res' = [res EXCEPT ![self] = IF Variant = "spin" THEN 1 ELSE pins[lhctx]]
                                   /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                   /\ cnH' = [cnH EXCEPT ![self] = Head(stack[self]).cnH]
                                   /\ cnE' = [cnE EXCEPT ![self] = Head(stack[self]).cnE]
                                   /\ cnP' = [cnP EXCEPT ![self] = Head(stack[self]).cnP]
                                   /\ cnDefer' = [cnDefer EXCEPT ![self] = Head(stack[self]).cnDefer]
                                   /\ cnFin' = [cnFin EXCEPT ![self] = Head(stack[self]).cnFin]
                                   /\ cnDet' = [cnDet EXCEPT ![self] = Head(stack[self]).cnDet]
                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                                   /\ UNCHANGED << lclosed, ltl, lectx, lhctx, 
                                                   ended, closeReq >>
                              ELSE /\ cnDefer' = [cnDefer EXCEPT ![self] = (lhctx # 0 /\ pins[lhctx] # 0)]
                                   /\ lclosed' = TRUE
                                   /\ ended' = [ended EXCEPT ![ltl] = TRUE]
                                   /\ closeReq' = [closeReq EXCEPT ![ltl] = TRUE]
                                   /\ cnE' = [cnE EXCEPT ![self] = lectx]
                                   /\ ltl' = 0
                                   /\ lectx' = 0
                                   /\ IF lhctx # 0 /\ pins[lhctx] # 0 /\ Variant # "F006"
                                         THEN /\ cnH' = [cnH EXCEPT ![self] = 0]
                                              /\ lhctx' = lhctx
                                         ELSE /\ cnH' = [cnH EXCEPT ![self] = lhctx]
                                              /\ lhctx' = 0
                                   /\ core' = "none"
                                   /\ pc' = [pc EXCEPT ![self] = "CN4"]
                                   /\ UNCHANGED << res, stack, cnFin, cnDet, 
                                                   cnP >>
             /\ UNCHANGED << linit, lfin, ltracked, ldead, lvars, lref, opbusy, 
                             opl, eng, ecnt, kst, kgone, esnap, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, lw, 
                             uaf, crash, relbad, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, clLoop, clLeft, wxExc, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

CN4(self) == /\ pc[self] = "CN4"
             /\ IF ~cnDefer[self] \/ Variant = "defer"
                   THEN /\ /\ ceAllow' = [ceAllow EXCEPT ![self] = ~finalizing /\ cnDet[self]]
                           /\ ceE' = [ceE EXCEPT ![self] = cnE[self]]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "CloseEngine",
                                                                    pc        |->  "CN5",
                                                                    ceE       |->  ceE[self],
                                                                    ceAllow   |->  ceAllow[self] ] >>
                                                                \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "CE0"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "CN5"]
                        /\ UNCHANGED << stack, ceE, ceAllow >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                             clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                             wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                             ccH, gcPick, gcDone, exPick, op >>

CN5(self) == /\ pc[self] = "CN5"
             /\ /\ edE' = [edE EXCEPT ![self] = cnE[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "EctxDecref",
                                                         pc        |->  "CN6",
                                                         edE       |->  edE[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "ED1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, hdC, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

CN6(self) == /\ pc[self] = "CN6"
             /\ IF cnH[self] # 0
                   THEN /\ /\ hdC' = [hdC EXCEPT ![self] = cnH[self]]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                                    pc        |->  "CN7",
                                                                    hdC       |->  hdC[self] ] >>
                                                                \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "HD1"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "CN7"]
                        /\ UNCHANGED << stack, hdC >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

CN7(self) == /\ pc[self] = "CN7"
             /\ res' = [res EXCEPT ![self] = 0]
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ cnH' = [cnH EXCEPT ![self] = Head(stack[self]).cnH]
             /\ cnE' = [cnE EXCEPT ![self] = Head(stack[self]).cnE]
             /\ cnP' = [cnP EXCEPT ![self] = Head(stack[self]).cnP]
             /\ cnDefer' = [cnDefer EXCEPT ![self] = Head(stack[self]).cnDefer]
             /\ cnFin' = [cnFin EXCEPT ![self] = Head(stack[self]).cnFin]
             /\ cnDet' = [cnDet EXCEPT ![self] = Head(stack[self]).cnDet]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, lw, 
                             uaf, crash, relbad, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, clLoop, clLeft, wxExc, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

CloseNoRaise(self) == CN1(self) \/ CN2(self) \/ CN3(self) \/ CN4(self)
                         \/ CN5(self) \/ CN6(self) \/ CN7(self)

CL1(self) == /\ pc[self] = "CL1"
             /\ IF lclosed \/ ltl = 0
                   THEN /\ IF Variant = "F174"
                              THEN /\ pc' = [pc EXCEPT ![self] = "CLv1"]
                              ELSE /\ pc' = [pc EXCEPT ![self] = "CLc1"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "CL2"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

CL2(self) == /\ pc[self] = "CL2"
             /\ /\ cnDet' = [cnDet EXCEPT ![self] = TRUE]
                /\ cnFin' = [cnFin EXCEPT ![self] = FALSE]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "CloseNoRaise",
                                                         pc        |->  "CL3",
                                                         cnH       |->  cnH[self],
                                                         cnE       |->  cnE[self],
                                                         cnP       |->  cnP[self],
                                                         cnDefer   |->  cnDefer[self],
                                                         cnFin     |->  cnFin[self],
                                                         cnDet     |->  cnDet[self] ] >>
                                                     \o stack[self]]
             /\ cnH' = [cnH EXCEPT ![self] = 0]
             /\ cnE' = [cnE EXCEPT ![self] = 0]
             /\ cnP' = [cnP EXCEPT ![self] = 0]
             /\ cnDefer' = [cnDefer EXCEPT ![self] = FALSE]
             /\ pc' = [pc EXCEPT ![self] = "CN1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, clLoop, clLeft, 
                             wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, 
                             deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                             gcDone, exPick, op >>

CL3(self) == /\ pc[self] = "CL3"
             /\ IF res[self] # 0 /\ clLoop[self]
                   THEN /\ pc' = [pc EXCEPT ![self] = "CL1"]
                        /\ UNCHANGED << stack, clLoop, clLeft >>
                   ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ clLeft' = [clLeft EXCEPT ![self] = Head(stack[self]).clLeft]
                        /\ clLoop' = [clLoop EXCEPT ![self] = Head(stack[self]).clLoop]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, wxExc, roPrev, roPP, roNE, 
                             wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, smE, 
                             gtH, ccH, gcPick, gcDone, exPick, op >>

CLc1(self) == /\ pc[self] = "CLc1"
              /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockCore",
                                                       pc        |->  "CLc2" ] >>
                                                   \o stack[self]]
              /\ pc' = [pc EXCEPT ![self] = "LK1"]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                              rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                              dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                              wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                              ccH, gcPick, gcDone, exPick, op >>

CLc2(self) == /\ pc[self] = "CLc2"
              /\ IF ltl = 0
                    THEN /\ lclosed' = TRUE
                         /\ IF lhctx # 0 /\ pins[lhctx] = 0
                               THEN /\ clLeft' = [clLeft EXCEPT ![self] = lhctx]
                                    /\ lhctx' = 0
                               ELSE /\ TRUE
                                    /\ UNCHANGED << lhctx, clLeft >>
                    ELSE /\ TRUE
                         /\ UNCHANGED << lclosed, lhctx, clLeft >>
              /\ core' = "none"
              /\ res' = [res EXCEPT ![self] = 0]
              /\ pc' = [pc EXCEPT ![self] = "CLc3"]
              /\ UNCHANGED << ltl, lectx, linit, lfin, ltracked, ldead, lvars, 
                              lref, opbusy, opl, eng, ecnt, kst, kgone, esnap, 
                              ended, closeReq, nexte, hcnt, hfree, pins, pinl, 
                              park, live, ret, guard, again, heldc, rst, reng, 
                              held, uref, ofree, cycEdge, rd, rctx, reng_, 
                              rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                              initialized, forked, exited, step, lw, uaf, 
                              crash, relbad, stack, lpC, upC, ceE, ceAllow, 
                              edE, hdC, raC, raTab, drC, drForce, drRel, pnC, 
                              pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                              dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                              cnDefer, clLoop, wxExc, roPrev, roPP, roNE, wrX, 
                              wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                              ccH, gcPick, gcDone, exPick, op >>

CLc3(self) == /\ pc[self] = "CLc3"
              /\ IF clLeft[self] # 0
                    THEN /\ /\ hdC' = [hdC EXCEPT ![self] = clLeft[self]]
                            /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                                     pc        |->  "CLc4",
                                                                     hdC       |->  hdC[self] ] >>
                                                                 \o stack[self]]
                         /\ pc' = [pc EXCEPT ![self] = "HD1"]
                    ELSE /\ pc' = [pc EXCEPT ![self] = "CLc4"]
                         /\ UNCHANGED << stack, hdC >>
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, raC, raTab, 
                              drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                              rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                              cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                              clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                              deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                              gcPick, gcDone, exPick, op >>

CLc4(self) == /\ pc[self] = "CLc4"
              /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
              /\ clLeft' = [clLeft EXCEPT ![self] = Head(stack[self]).clLeft]
              /\ clLoop' = [clLoop EXCEPT ![self] = Head(stack[self]).clLoop]
              /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                              rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                              dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, wxExc, 
                              roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                              flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                              exPick, op >>

CLv1(self) == /\ pc[self] = "CLv1"
              /\ IF lhctx # 0 /\ pins[lhctx] = 0
                    THEN /\ res' = [res EXCEPT ![self] = 0]
                         /\ pc' = [pc EXCEPT ![self] = "CLv2"]
                         /\ UNCHANGED << stack, clLoop, clLeft >>
                    ELSE /\ res' = [res EXCEPT ![self] = 0]
                         /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                         /\ clLeft' = [clLeft EXCEPT ![self] = Head(stack[self]).clLeft]
                         /\ clLoop' = [clLoop EXCEPT ![self] = Head(stack[self]).clLoop]
                         /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, lw, uaf, crash, relbad, 
                              lpC, upC, ceE, ceAllow, edE, hdC, raC, raTab, 
                              drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                              rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                              cnFin, cnDet, cnH, cnE, cnP, cnDefer, wxExc, 
                              roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                              flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                              exPick, op >>

CLv2(self) == /\ pc[self] = "CLv2"
              /\ clLeft' = [clLeft EXCEPT ![self] = lhctx]
              /\ lhctx' = 0
              /\ pc' = [pc EXCEPT ![self] = "CLv3"]
              /\ UNCHANGED << lclosed, ltl, lectx, linit, lfin, ltracked, 
                              ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                              kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                              hfree, pins, pinl, park, live, ret, guard, again, 
                              heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                              rctx, reng_, rsnap, rhold, blk, ts, stw, 
                              mustExit, finalizing, initialized, forked, 
                              exited, step, res, lw, uaf, crash, relbad, stack, 
                              lpC, upC, ceE, ceAllow, edE, hdC, raC, raTab, 
                              drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                              rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                              cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                              wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, 
                              deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                              gcDone, exPick, op >>

CLv3(self) == /\ pc[self] = "CLv3"
              /\ IF clLeft[self] # 0
                    THEN /\ /\ hdC' = [hdC EXCEPT ![self] = clLeft[self]]
                            /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                                     pc        |->  "CLv4",
                                                                     hdC       |->  hdC[self] ] >>
                                                                 \o stack[self]]
                         /\ pc' = [pc EXCEPT ![self] = "HD1"]
                    ELSE /\ pc' = [pc EXCEPT ![self] = "CLv4"]
                         /\ UNCHANGED << stack, hdC >>
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, raC, raTab, 
                              drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                              rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                              cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                              clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                              deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                              gcPick, gcDone, exPick, op >>

CLv4(self) == /\ pc[self] = "CLv4"
              /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
              /\ clLeft' = [clLeft EXCEPT ![self] = Head(stack[self]).clLeft]
              /\ clLoop' = [clLoop EXCEPT ![self] = Head(stack[self]).clLoop]
              /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                              rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                              dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, wxExc, 
                              roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                              flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                              exPick, op >>

Close(self) == CL1(self) \/ CL2(self) \/ CL3(self) \/ CLc1(self)
                  \/ CLc2(self) \/ CLc3(self) \/ CLc4(self) \/ CLv1(self)
                  \/ CLv2(self) \/ CLv3(self) \/ CLv4(self)

WX1(self) == /\ pc[self] = "WX1"
             /\ IF ltl # 0
                   THEN /\ closeReq' = [closeReq EXCEPT ![ltl] = TRUE]
                   ELSE /\ TRUE
                        /\ UNCHANGED closeReq
             /\ /\ clLoop' = [clLoop EXCEPT ![self] = FALSE]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Close",
                                                         pc        |->  "WX2",
                                                         clLeft    |->  clLeft[self],
                                                         clLoop    |->  clLoop[self] ] >>
                                                     \o stack[self]]
             /\ clLeft' = [clLeft EXCEPT ![self] = 0]
             /\ pc' = [pc EXCEPT ![self] = "CL1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, wxExc, roPrev, roPP, roNE, 
                             wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, smE, 
                             gtH, ccH, gcPick, gcDone, exPick, op >>

WX2(self) == /\ pc[self] = "WX2"
             /\ IF res[self] # 0 /\ wxExc[self] /\ Variant # "F098"
                   THEN /\ /\ cnDet' = [cnDet EXCEPT ![self] = TRUE]
                           /\ cnFin' = [cnFin EXCEPT ![self] = TRUE]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "CloseNoRaise",
                                                                    pc        |->  "WX3",
                                                                    cnH       |->  cnH[self],
                                                                    cnE       |->  cnE[self],
                                                                    cnP       |->  cnP[self],
                                                                    cnDefer   |->  cnDefer[self],
                                                                    cnFin     |->  cnFin[self],
                                                                    cnDet     |->  cnDet[self] ] >>
                                                                \o stack[self]]
                        /\ cnH' = [cnH EXCEPT ![self] = 0]
                        /\ cnE' = [cnE EXCEPT ![self] = 0]
                        /\ cnP' = [cnP EXCEPT ![self] = 0]
                        /\ cnDefer' = [cnDefer EXCEPT ![self] = FALSE]
                        /\ pc' = [pc EXCEPT ![self] = "CN1"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "WX3"]
                        /\ UNCHANGED << stack, cnFin, cnDet, cnH, cnE, cnP, 
                                        cnDefer >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, clLoop, clLeft, 
                             wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, 
                             deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                             gcDone, exPick, op >>

WX3(self) == /\ pc[self] = "WX3"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ wxExc' = [wxExc EXCEPT ![self] = Head(stack[self]).wxExc]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, roPrev, 
                             roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                             flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                             op >>

WithExit(self) == WX1(self) \/ WX2(self) \/ WX3(self)

RO0(self) == /\ pc[self] = "RO0"
             /\ IF ~lclosed
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ roPrev' = [roPrev EXCEPT ![self] = Head(stack[self]).roPrev]
                        /\ roPP' = [roPP EXCEPT ![self] = Head(stack[self]).roPP]
                        /\ roNE' = [roNE EXCEPT ![self] = Head(stack[self]).roNE]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                   ELSE /\ IF Variant = "F005"
                              THEN /\ pc' = [pc EXCEPT ![self] = "ROv1"]
                              ELSE /\ pc' = [pc EXCEPT ![self] = "RO1"]
                        /\ UNCHANGED << stack, roPrev, roPP, roNE >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, smE, 
                             gtH, ccH, gcPick, gcDone, exPick, op >>

RO1(self) == /\ pc[self] = "RO1"
             /\ IF linit
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ roPrev' = [roPrev EXCEPT ![self] = Head(stack[self]).roPrev]
                        /\ roPP' = [roPP EXCEPT ![self] = Head(stack[self]).roPP]
                        /\ roNE' = [roNE EXCEPT ![self] = Head(stack[self]).roNE]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ linit' = linit
                   ELSE /\ linit' = TRUE
                        /\ pc' = [pc EXCEPT ![self] = "RO2"]
                        /\ UNCHANGED << stack, roPrev, roPP, roNE >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, lfin, ltracked, ldead, 
                             lvars, lref, core, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, smE, 
                             gtH, ccH, gcPick, gcDone, exPick, op >>

RO2(self) == /\ pc[self] = "RO2"
             /\ IF ltl # 0
                   THEN /\ linit' = FALSE
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ roPrev' = [roPrev EXCEPT ![self] = Head(stack[self]).roPrev]
                        /\ roPP' = [roPP EXCEPT ![self] = Head(stack[self]).roPP]
                        /\ roNE' = [roNE EXCEPT ![self] = Head(stack[self]).roNE]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ UNCHANGED lclosed
                   ELSE /\ lclosed' = TRUE
                        /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockCore",
                                                                 pc        |->  "RO4" ] >>
                                                             \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "LK1"]
                        /\ UNCHANGED << linit, roPrev, roPP, roNE >>
             /\ UNCHANGED << ltl, lectx, lhctx, lfin, ltracked, ldead, lvars, 
                             lref, core, opbusy, opl, eng, ecnt, kst, kgone, 
                             esnap, ended, closeReq, nexte, hcnt, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                             clLoop, clLeft, wxExc, wrX, wrC, wrE, deX, deC, 
                             deE, flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

RO4(self) == /\ pc[self] = "RO4"
             /\ IF lhctx # 0 /\ pins[lhctx] # 0
                   THEN /\ core' = "none"
                        /\ linit' = FALSE
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ roPrev' = [roPrev EXCEPT ![self] = Head(stack[self]).roPrev]
                        /\ roPP' = [roPP EXCEPT ![self] = Head(stack[self]).roPP]
                        /\ roNE' = [roNE EXCEPT ![self] = Head(stack[self]).roNE]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                   ELSE /\ core' = "none"
                        /\ pc' = [pc EXCEPT ![self] = "RO5"]
                        /\ UNCHANGED << linit, stack, roPrev, roPP, roNE >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, lfin, ltracked, ldead, 
                             lvars, lref, opbusy, opl, eng, ecnt, kst, kgone, 
                             esnap, ended, closeReq, nexte, hcnt, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                             clLoop, clLeft, wxExc, wrX, wrC, wrE, deX, deC, 
                             deE, flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

RO5(self) == /\ pc[self] = "RO5"
             /\ roNE' = [roNE EXCEPT ![self] = nexte]
             /\ nexte' = nexte + 1
             /\ eng' = [eng EXCEPT ![roNE'[self]] = "open"]
             /\ kst' = [kst EXCEPT ![roNE'[self]] = "run"]
             /\ ecnt' = [ecnt EXCEPT ![roNE'[self]] = 1]
             /\ hcnt' = [hcnt EXCEPT ![roNE'[self]] = 1]
             /\ pc' = [pc EXCEPT ![self] = "RO6"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, kgone, 
                             esnap, ended, closeReq, hfree, pins, pinl, park, 
                             live, ret, guard, again, heldc, rst, reng, held, 
                             uref, ofree, cycEdge, rd, rctx, reng_, rsnap, 
                             rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, stack, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, wrX, 
                             wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                             ccH, gcPick, gcDone, exPick, op >>

RO6(self) == /\ pc[self] = "RO6"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockCore",
                                                      pc        |->  "RO7" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LK1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

RO7(self) == /\ pc[self] = "RO7"
             /\ roPrev' = [roPrev EXCEPT ![self] = lhctx]
             /\ lhctx' = roNE[self]
             /\ lectx' = roNE[self]
             /\ ltl' = roNE[self]
             /\ lclosed' = FALSE
             /\ core' = "none"
             /\ pc' = [pc EXCEPT ![self] = "RO8"]
             /\ UNCHANGED << linit, lfin, ltracked, ldead, lvars, lref, opbusy, 
                             opl, eng, ecnt, kst, kgone, esnap, ended, 
                             closeReq, nexte, hcnt, hfree, pins, pinl, park, 
                             live, ret, guard, again, heldc, rst, reng, held, 
                             uref, ofree, cycEdge, rd, rctx, reng_, rsnap, 
                             rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, stack, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPP, roNE, wrX, 
                             wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                             ccH, gcPick, gcDone, exPick, op >>

RO8(self) == /\ pc[self] = "RO8"
             /\ IF roPrev[self] # 0
                   THEN /\ /\ hdC' = [hdC EXCEPT ![self] = roPrev[self]]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                                    pc        |->  "RO9",
                                                                    hdC       |->  hdC[self] ] >>
                                                                \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "HD1"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "RO9"]
                        /\ UNCHANGED << stack, hdC >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

RO9(self) == /\ pc[self] = "RO9"
             /\ linit' = FALSE
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ roPrev' = [roPrev EXCEPT ![self] = Head(stack[self]).roPrev]
             /\ roPP' = [roPP EXCEPT ![self] = Head(stack[self]).roPP]
             /\ roNE' = [roNE EXCEPT ![self] = Head(stack[self]).roNE]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, lfin, ltracked, ldead, 
                             lvars, lref, core, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, smE, 
                             gtH, ccH, gcPick, gcDone, exPick, op >>

ROv1(self) == /\ pc[self] = "ROv1"
              /\ IF ltl # 0 \/ (lhctx # 0 /\ pins[lhctx] # 0)
                    THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                         /\ roPrev' = [roPrev EXCEPT ![self] = Head(stack[self]).roPrev]
                         /\ roPP' = [roPP EXCEPT ![self] = Head(stack[self]).roPP]
                         /\ roNE' = [roNE EXCEPT ![self] = Head(stack[self]).roNE]
                         /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                    ELSE /\ pc' = [pc EXCEPT ![self] = "ROv2"]
                         /\ UNCHANGED << stack, roPrev, roPP, roNE >>
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                              rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                              dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, wrX, wrC, wrE, deX, deC, 
                              deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                              gcDone, exPick, op >>

ROv2(self) == /\ pc[self] = "ROv2"
              /\ roPrev' = [roPrev EXCEPT ![self] = lhctx]
              /\ lhctx' = 0
              /\ IF roPrev'[self] # 0
                    THEN /\ /\ hdC' = [hdC EXCEPT ![self] = roPrev'[self]]
                            /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                                     pc        |->  "ROv3",
                                                                     hdC       |->  hdC[self] ] >>
                                                                 \o stack[self]]
                         /\ pc' = [pc EXCEPT ![self] = "HD1"]
                    ELSE /\ pc' = [pc EXCEPT ![self] = "ROv3"]
                         /\ UNCHANGED << stack, hdC >>
              /\ UNCHANGED << lclosed, ltl, lectx, linit, lfin, ltracked, 
                              ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                              kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                              hfree, pins, pinl, park, live, ret, guard, again, 
                              heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                              rctx, reng_, rsnap, rhold, blk, ts, stw, 
                              mustExit, finalizing, initialized, forked, 
                              exited, step, res, lw, uaf, crash, relbad, lpC, 
                              upC, ceE, ceAllow, edE, raC, raTab, drC, drForce, 
                              drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                              rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                              cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                              roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                              flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                              op >>

ROv3(self) == /\ pc[self] = "ROv3"
              /\ roNE' = [roNE EXCEPT ![self] = nexte]
              /\ nexte' = nexte + 1
              /\ hcnt' = [hcnt EXCEPT ![roNE'[self]] = 1]
              /\ lhctx' = roNE'[self]
              /\ pc' = [pc EXCEPT ![self] = "ROv4"]
              /\ UNCHANGED << lclosed, ltl, lectx, linit, lfin, ltracked, 
                              ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                              kst, kgone, esnap, ended, closeReq, hfree, pins, 
                              pinl, park, live, ret, guard, again, heldc, rst, 
                              reng, held, uref, ofree, cycEdge, rd, rctx, 
                              reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                              finalizing, initialized, forked, exited, step, 
                              res, lw, uaf, crash, relbad, stack, lpC, upC, 
                              ceE, ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                              drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                              rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                              cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                              roPrev, roPP, wrX, wrC, wrE, deX, deC, deE, flC, 
                              flE, smC, smE, gtH, ccH, gcPick, gcDone, exPick, 
                              op >>

ROv4(self) == /\ pc[self] = "ROv4"
              /\ eng' = [eng EXCEPT ![roNE[self]] = "open"]
              /\ kst' = [kst EXCEPT ![roNE[self]] = "run"]
              /\ ecnt' = [ecnt EXCEPT ![roNE[self]] = 1]
              /\ pc' = [pc EXCEPT ![self] = "ROv5"]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              kgone, esnap, ended, closeReq, nexte, hcnt, 
                              hfree, pins, pinl, park, live, ret, guard, again, 
                              heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                              rctx, reng_, rsnap, rhold, blk, ts, stw, 
                              mustExit, finalizing, initialized, forked, 
                              exited, step, res, lw, uaf, crash, relbad, stack, 
                              lpC, upC, ceE, ceAllow, edE, hdC, raC, raTab, 
                              drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                              rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                              cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                              clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                              deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                              gcPick, gcDone, exPick, op >>

ROv5(self) == /\ pc[self] = "ROv5"
              /\ lectx' = roNE[self]
              /\ ltl' = roNE[self]
              /\ lclosed' = FALSE
              /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
              /\ roPrev' = [roPrev EXCEPT ![self] = Head(stack[self]).roPrev]
              /\ roPP' = [roPP EXCEPT ![self] = Head(stack[self]).roPP]
              /\ roNE' = [roNE EXCEPT ![self] = Head(stack[self]).roNE]
              /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
              /\ UNCHANGED << lhctx, linit, lfin, ltracked, ldead, lvars, lref, 
                              core, opbusy, opl, eng, ecnt, kst, kgone, esnap, 
                              ended, closeReq, nexte, hcnt, hfree, pins, pinl, 
                              park, live, ret, guard, again, heldc, rst, reng, 
                              held, uref, ofree, cycEdge, rd, rctx, reng_, 
                              rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                              initialized, forked, exited, step, res, lw, uaf, 
                              crash, relbad, lpC, upC, ceE, ceAllow, edE, hdC, 
                              raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                              rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                              daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, wrX, wrC, wrE, deX, deC, 
                              deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                              gcDone, exPick, op >>

Reopen(self) == RO0(self) \/ RO1(self) \/ RO2(self) \/ RO4(self)
                   \/ RO5(self) \/ RO6(self) \/ RO7(self) \/ RO8(self)
                   \/ RO9(self) \/ ROv1(self) \/ ROv2(self) \/ ROv3(self)
                   \/ ROv4(self) \/ ROv5(self)

WR1(self) == /\ pc[self] = "WR1"
             /\ IF rst[wrX[self]] # "none"
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ wrC' = [wrC EXCEPT ![self] = Head(stack[self]).wrC]
                        /\ wrE' = [wrE EXCEPT ![self] = Head(stack[self]).wrE]
                        /\ wrX' = [wrX EXCEPT ![self] = Head(stack[self]).wrX]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                   ELSE /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockWritable",
                                                                 pc        |->  "WR2" ] >>
                                                             \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "LW1"]
                        /\ UNCHANGED << wrX, wrC, wrE >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

WR2(self) == /\ pc[self] = "WR2"
             /\ IF lw[self] = "closed"
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ wrC' = [wrC EXCEPT ![self] = Head(stack[self]).wrC]
                        /\ wrE' = [wrE EXCEPT ![self] = Head(stack[self]).wrE]
                        /\ wrX' = [wrX EXCEPT ![self] = Head(stack[self]).wrX]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ UNCHANGED << hcnt, uaf, crash >>
                   ELSE /\ IF lhctx = 0
                              THEN /\ crash' = "a call reached an open log whose handle_ctx is NULL"
                                   /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                   /\ wrC' = [wrC EXCEPT ![self] = Head(stack[self]).wrC]
                                   /\ wrE' = [wrE EXCEPT ![self] = Head(stack[self]).wrE]
                                   /\ wrX' = [wrX EXCEPT ![self] = Head(stack[self]).wrX]
                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                                   /\ UNCHANGED << hcnt, uaf >>
                              ELSE /\ wrC' = [wrC EXCEPT ![self] = lhctx]
                                   /\ wrE' = [wrE EXCEPT ![self] = ltl]
                                   /\ IF hfree[lhctx]
                                         THEN /\ uaf' = (uaf \cup {"incref of a freed handle context"})
                                         ELSE /\ TRUE
                                              /\ uaf' = uaf
                                   /\ hcnt' = [hcnt EXCEPT ![lhctx] = hcnt[lhctx] + 1]
                                   /\ IF Variant = "F092"
                                         THEN /\ pc' = [pc EXCEPT ![self] = "WRlate"]
                                         ELSE /\ IF Faults
                                                    THEN /\ \/ /\ pc' = [pc EXCEPT ![self] = "WRfail"]
                                                            \/ /\ TRUE
                                                               /\ pc' = [pc EXCEPT ![self] = "WR3"]
                                                    ELSE /\ pc' = [pc EXCEPT ![self] = "WR3"]
                                   /\ UNCHANGED << crash, stack, wrX >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, relbad, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                             clLoop, clLeft, wxExc, roPrev, roPP, roNE, deX, 
                             deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                             gcDone, exPick, op >>

WR3(self) == /\ pc[self] = "WR3"
             /\ live' = [live EXCEPT ![wrC[self]][Obj[wrX[self]]] = live[wrC[self]][Obj[wrX[self]]] + 1]
             /\ held' = [held EXCEPT ![Obj[wrX[self]]] = held[Obj[wrX[self]]] + 1]
             /\ heldc' = [heldc EXCEPT ![wrC[self]][Obj[wrX[self]]] = heldc[wrC[self]][Obj[wrX[self]]] + 1]
             /\ pc' = [pc EXCEPT ![self] = "WR4"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, ret, guard, again, rst, 
                             reng, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, stack, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

WR4(self) == /\ pc[self] = "WR4"
             /\ IF eng[wrE[self]] # "open"
                   THEN /\ uaf' = (uaf \cup {"tl_append on a freed engine"})
                   ELSE /\ TRUE
                        /\ uaf' = uaf
             /\ rst' = [rst EXCEPT ![wrX[self]] = "stored"]
             /\ reng' = [reng EXCEPT ![wrX[self]] = wrE[self]]
             /\ core' = "none"
             /\ pc' = [pc EXCEPT ![self] = "WR5"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, crash, 
                             relbad, stack, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                             clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                             wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                             ccH, gcPick, gcDone, exPick, op >>

WR5(self) == /\ pc[self] = "WR5"
             /\ IF initialized
                   THEN /\ /\ drC' = [drC EXCEPT ![self] = wrC[self]]
                           /\ drForce' = [drForce EXCEPT ![self] = FALSE]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Drain",
                                                                    pc        |->  "WR6",
                                                                    drRel     |->  drRel[self],
                                                                    drC       |->  drC[self],
                                                                    drForce   |->  drForce[self] ] >>
                                                                \o stack[self]]
                        /\ drRel' = [drRel EXCEPT ![self] = {}]
                        /\ pc' = [pc EXCEPT ![self] = "DR0"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "WR6"]
                        /\ UNCHANGED << stack, drC, drForce, drRel >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

WR6(self) == /\ pc[self] = "WR6"
             /\ /\ hdC' = [hdC EXCEPT ![self] = wrC[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                         pc        |->  "WR7",
                                                         hdC       |->  hdC[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "HD1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

WR7(self) == /\ pc[self] = "WR7"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ wrC' = [wrC EXCEPT ![self] = Head(stack[self]).wrC]
             /\ wrE' = [wrE EXCEPT ![self] = Head(stack[self]).wrE]
             /\ wrX' = [wrX EXCEPT ![self] = Head(stack[self]).wrX]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

WRfail(self) == /\ pc[self] = "WRfail"
                /\ IF Variant = "F158"
                      THEN /\ held' = [held EXCEPT ![Obj[wrX[self]]] = held[Obj[wrX[self]]] + 1]
                           /\ heldc' = [heldc EXCEPT ![wrC[self]][Obj[wrX[self]]] = heldc[wrC[self]][Obj[wrX[self]]] + 1]
                           /\ pc' = [pc EXCEPT ![self] = "WR4"]
                           /\ core' = core
                      ELSE /\ core' = "none"
                           /\ pc' = [pc EXCEPT ![self] = "WRf2"]
                           /\ UNCHANGED << heldc, held >>
                /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                                ltracked, ldead, lvars, lref, opbusy, opl, eng, 
                                ecnt, kst, kgone, esnap, ended, closeReq, 
                                nexte, hcnt, hfree, pins, pinl, park, live, 
                                ret, guard, again, rst, reng, uref, ofree, 
                                cycEdge, rd, rctx, reng_, rsnap, rhold, blk, 
                                ts, stw, mustExit, finalizing, initialized, 
                                forked, exited, step, res, lw, uaf, crash, 
                                relbad, stack, lpC, upC, ceE, ceAllow, edE, 
                                hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                                pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, 
                                dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                                cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, 
                                roPP, roNE, wrX, wrC, wrE, deX, deC, deE, flC, 
                                flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                                exPick, op >>

WRf2(self) == /\ pc[self] = "WRf2"
              /\ /\ hdC' = [hdC EXCEPT ![self] = wrC[self]]
                 /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                          pc        |->  "WRf3",
                                                          hdC       |->  hdC[self] ] >>
                                                      \o stack[self]]
              /\ pc' = [pc EXCEPT ![self] = "HD1"]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, raC, raTab, 
                              drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                              rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                              cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                              clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                              deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                              gcPick, gcDone, exPick, op >>

WRf3(self) == /\ pc[self] = "WRf3"
              /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
              /\ wrC' = [wrC EXCEPT ![self] = Head(stack[self]).wrC]
              /\ wrE' = [wrE EXCEPT ![self] = Head(stack[self]).wrE]
              /\ wrX' = [wrX EXCEPT ![self] = Head(stack[self]).wrX]
              /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                              rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                              dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, roPrev, roPP, roNE, deX, 
                              deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                              gcDone, exPick, op >>

WRlate(self) == /\ pc[self] = "WRlate"
                /\ held' = [held EXCEPT ![Obj[wrX[self]]] = held[Obj[wrX[self]]] + 1]
                /\ heldc' = [heldc EXCEPT ![wrC[self]][Obj[wrX[self]]] = heldc[wrC[self]][Obj[wrX[self]]] + 1]
                /\ IF eng[wrE[self]] # "open"
                      THEN /\ uaf' = (uaf \cup {"tl_append on a freed engine"})
                      ELSE /\ TRUE
                           /\ uaf' = uaf
                /\ rst' = [rst EXCEPT ![wrX[self]] = "stored"]
                /\ reng' = [reng EXCEPT ![wrX[self]] = wrE[self]]
                /\ core' = "none"
                /\ pc' = [pc EXCEPT ![self] = "WRlate2"]
                /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                                ltracked, ldead, lvars, lref, opbusy, opl, eng, 
                                ecnt, kst, kgone, esnap, ended, closeReq, 
                                nexte, hcnt, hfree, pins, pinl, park, live, 
                                ret, guard, again, uref, ofree, cycEdge, rd, 
                                rctx, reng_, rsnap, rhold, blk, ts, stw, 
                                mustExit, finalizing, initialized, forked, 
                                exited, step, res, lw, crash, relbad, stack, 
                                lpC, upC, ceE, ceAllow, edE, hdC, raC, raTab, 
                                drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                                rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                                dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                                clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                                wrC, wrE, deX, deC, deE, flC, flE, smC, smE, 
                                gtH, ccH, gcPick, gcDone, exPick, op >>

WRlate2(self) == /\ pc[self] = "WRlate2"
                 /\ live' = [live EXCEPT ![wrC[self]][Obj[wrX[self]]] = live[wrC[self]][Obj[wrX[self]]] + 1]
                 /\ pc' = [pc EXCEPT ![self] = "WR5"]
                 /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                                 ltracked, ldead, lvars, lref, core, opbusy, 
                                 opl, eng, ecnt, kst, kgone, esnap, ended, 
                                 closeReq, nexte, hcnt, hfree, pins, pinl, 
                                 park, ret, guard, again, heldc, rst, reng, 
                                 held, uref, ofree, cycEdge, rd, rctx, reng_, 
                                 rsnap, rhold, blk, ts, stw, mustExit, 
                                 finalizing, initialized, forked, exited, step, 
                                 res, lw, uaf, crash, relbad, stack, lpC, upC, 
                                 ceE, ceAllow, edE, hdC, raC, raTab, drC, 
                                 drForce, drRel, pnC, pxC, pxI, rdI, rdC, rdE, 
                                 rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                                 cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                                 clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, 
                                 wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                                 ccH, gcPick, gcDone, exPick, op >>

Write(self) == WR1(self) \/ WR2(self) \/ WR3(self) \/ WR4(self)
                  \/ WR5(self) \/ WR6(self) \/ WR7(self) \/ WRfail(self)
                  \/ WRf2(self) \/ WRf3(self) \/ WRlate(self)
                  \/ WRlate2(self)

DE1(self) == /\ pc[self] = "DE1"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockWritable",
                                                      pc        |->  "DE2" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LW1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

DE2(self) == /\ pc[self] = "DE2"
             /\ IF lw[self] = "closed"
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ deC' = [deC EXCEPT ![self] = Head(stack[self]).deC]
                        /\ deE' = [deE EXCEPT ![self] = Head(stack[self]).deE]
                        /\ deX' = [deX EXCEPT ![self] = Head(stack[self]).deX]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ UNCHANGED << core, hcnt, rst, uaf, crash >>
                   ELSE /\ IF lhctx = 0
                              THEN /\ crash' = "a call reached an open log whose handle_ctx is NULL"
                                   /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                   /\ deC' = [deC EXCEPT ![self] = Head(stack[self]).deC]
                                   /\ deE' = [deE EXCEPT ![self] = Head(stack[self]).deE]
                                   /\ deX' = [deX EXCEPT ![self] = Head(stack[self]).deX]
                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                                   /\ UNCHANGED << core, hcnt, rst, uaf >>
                              ELSE /\ deC' = [deC EXCEPT ![self] = lhctx]
                                   /\ deE' = [deE EXCEPT ![self] = ltl]
                                   /\ hcnt' = [hcnt EXCEPT ![lhctx] = hcnt[lhctx] + 1]
                                   /\ IF eng[ltl] # "open"
                                         THEN /\ uaf' = (uaf \cup {"tl_delete on a freed engine"})
                                         ELSE /\ TRUE
                                              /\ uaf' = uaf
                                   /\ IF rst[deX[self]] = "stored" /\ reng[deX[self]] = ltl
                                         THEN /\ rst' = [rst EXCEPT ![deX[self]] = "deleted"]
                                         ELSE /\ TRUE
                                              /\ rst' = rst
                                   /\ core' = "none"
                                   /\ pc' = [pc EXCEPT ![self] = "DE3"]
                                   /\ UNCHANGED << crash, stack, deX >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, reng, 
                             held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, 
                             relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                             raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

DE3(self) == /\ pc[self] = "DE3"
             /\ IF initialized
                   THEN /\ /\ drC' = [drC EXCEPT ![self] = deC[self]]
                           /\ drForce' = [drForce EXCEPT ![self] = FALSE]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Drain",
                                                                    pc        |->  "DE4",
                                                                    drRel     |->  drRel[self],
                                                                    drC       |->  drC[self],
                                                                    drForce   |->  drForce[self] ] >>
                                                                \o stack[self]]
                        /\ drRel' = [drRel EXCEPT ![self] = {}]
                        /\ pc' = [pc EXCEPT ![self] = "DR0"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "DE4"]
                        /\ UNCHANGED << stack, drC, drForce, drRel >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

DE4(self) == /\ pc[self] = "DE4"
             /\ /\ hdC' = [hdC EXCEPT ![self] = deC[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                         pc        |->  "DE5",
                                                         hdC       |->  hdC[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "HD1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

DE5(self) == /\ pc[self] = "DE5"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ deC' = [deC EXCEPT ![self] = Head(stack[self]).deC]
             /\ deE' = [deE EXCEPT ![self] = Head(stack[self]).deE]
             /\ deX' = [deX EXCEPT ![self] = Head(stack[self]).deX]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

Delete(self) == DE1(self) \/ DE2(self) \/ DE3(self) \/ DE4(self)
                   \/ DE5(self)

FL1(self) == /\ pc[self] = "FL1"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockWritable",
                                                      pc        |->  "FL2" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LW1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

FL2(self) == /\ pc[self] = "FL2"
             /\ IF lw[self] = "closed"
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ flC' = [flC EXCEPT ![self] = Head(stack[self]).flC]
                        /\ flE' = [flE EXCEPT ![self] = Head(stack[self]).flE]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ UNCHANGED << core, opbusy, opl, hcnt, ts, crash >>
                   ELSE /\ IF lhctx = 0
                              THEN /\ crash' = "a call reached an open log whose handle_ctx is NULL"
                                   /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                   /\ flC' = [flC EXCEPT ![self] = Head(stack[self]).flC]
                                   /\ flE' = [flE EXCEPT ![self] = Head(stack[self]).flE]
                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                                   /\ UNCHANGED << core, opbusy, opl, hcnt, ts >>
                              ELSE /\ flC' = [flC EXCEPT ![self] = lhctx]
                                   /\ flE' = [flE EXCEPT ![self] = ltl]
                                   /\ hcnt' = [hcnt EXCEPT ![lhctx] = hcnt[lhctx] + 1]
                                   /\ opbusy' = TRUE
                                   /\ opl' = self
                                   /\ core' = "none"
                                   /\ ts' = [ts EXCEPT ![self] = "det"]
                                   /\ pc' = [pc EXCEPT ![self] = "FL3"]
                                   /\ UNCHANGED << crash, stack >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, eng, ecnt, kst, kgone, esnap, 
                             ended, closeReq, nexte, hfree, pins, pinl, park, 
                             live, ret, guard, again, heldc, rst, reng, held, 
                             uref, ofree, cycEdge, rd, rctx, reng_, rsnap, 
                             rhold, blk, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                             raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

FL3(self) == /\ pc[self] = "FL3"
             /\ uaf' = (uaf \cup (IF eng[flE[self]] # "open" THEN {"tl_flush on a freed engine"} ELSE {})
                            \cup (IF hfree[flC[self]] THEN {"on_drop into a freed handle context"} ELSE {}))
             /\ ret' = [ret EXCEPT ![flC[self]] = ret[flC[self]] \cup {x \in Rows : rst[x] = "deleted" /\ reng[x] = flE[self]}]
             /\ rst' = [x \in Rows |-> IF rst[x] = "deleted" /\ reng[x] = flE[self] THEN "dropped" ELSE rst[x]]
             /\ pc' = [pc EXCEPT ![self] = "FL4"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, guard, again, 
                             heldc, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

FL4(self) == /\ pc[self] = "FL4"
             /\ opbusy' = FALSE
             /\ opl' = "none"
             /\ pc' = [pc EXCEPT ![self] = "FL5"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, eng, ecnt, kst, kgone, 
                             esnap, ended, closeReq, nexte, hcnt, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, stack, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

FL5(self) == /\ pc[self] = "FL5"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Reattach",
                                                      pc        |->  "FL6" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "RA"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

FL6(self) == /\ pc[self] = "FL6"
             /\ IF initialized
                   THEN /\ /\ drC' = [drC EXCEPT ![self] = flC[self]]
                           /\ drForce' = [drForce EXCEPT ![self] = FALSE]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Drain",
                                                                    pc        |->  "FL7",
                                                                    drRel     |->  drRel[self],
                                                                    drC       |->  drC[self],
                                                                    drForce   |->  drForce[self] ] >>
                                                                \o stack[self]]
                        /\ drRel' = [drRel EXCEPT ![self] = {}]
                        /\ pc' = [pc EXCEPT ![self] = "DR0"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "FL7"]
                        /\ UNCHANGED << stack, drC, drForce, drRel >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

FL7(self) == /\ pc[self] = "FL7"
             /\ /\ hdC' = [hdC EXCEPT ![self] = flC[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                         pc        |->  "FL8",
                                                         hdC       |->  hdC[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "HD1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

FL8(self) == /\ pc[self] = "FL8"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ flC' = [flC EXCEPT ![self] = Head(stack[self]).flC]
             /\ flE' = [flE EXCEPT ![self] = Head(stack[self]).flE]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             smC, smE, gtH, ccH, gcPick, gcDone, exPick, op >>

Flush(self) == FL1(self) \/ FL2(self) \/ FL3(self) \/ FL4(self)
                  \/ FL5(self) \/ FL6(self) \/ FL7(self) \/ FL8(self)

SM1(self) == /\ pc[self] = "SM1"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockWritable",
                                                      pc        |->  "SM2" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LW1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

SM2(self) == /\ pc[self] = "SM2"
             /\ IF lw[self] = "closed"
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ smC' = [smC EXCEPT ![self] = Head(stack[self]).smC]
                        /\ smE' = [smE EXCEPT ![self] = Head(stack[self]).smE]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ UNCHANGED << core, opbusy, opl, hcnt, ts, crash >>
                   ELSE /\ IF lhctx = 0
                              THEN /\ crash' = "a call reached an open log whose handle_ctx is NULL"
                                   /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                   /\ smC' = [smC EXCEPT ![self] = Head(stack[self]).smC]
                                   /\ smE' = [smE EXCEPT ![self] = Head(stack[self]).smE]
                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                                   /\ UNCHANGED << core, opbusy, opl, hcnt, ts >>
                              ELSE /\ smC' = [smC EXCEPT ![self] = lhctx]
                                   /\ smE' = [smE EXCEPT ![self] = ltl]
                                   /\ hcnt' = [hcnt EXCEPT ![lhctx] = hcnt[lhctx] + 1]
                                   /\ opbusy' = TRUE
                                   /\ opl' = self
                                   /\ core' = "none"
                                   /\ ts' = [ts EXCEPT ![self] = "det"]
                                   /\ pc' = [pc EXCEPT ![self] = "SM3"]
                                   /\ UNCHANGED << crash, stack >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, eng, ecnt, kst, kgone, esnap, 
                             ended, closeReq, nexte, hfree, pins, pinl, park, 
                             live, ret, guard, again, heldc, rst, reng, held, 
                             uref, ofree, cycEdge, rd, rctx, reng_, rsnap, 
                             rhold, blk, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                             raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

SM3(self) == /\ pc[self] = "SM3"
             /\ IF kst[smE[self]] = "run"
                   THEN /\ kst' = [kst EXCEPT ![smE[self]] = "stopping"]
                        /\ pc' = [pc EXCEPT ![self] = "SM4"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "SM5"]
                        /\ kst' = kst
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

SM4(self) == /\ pc[self] = "SM4"
             /\ ~kgone[smE[self]]
             /\ kst' = [kst EXCEPT ![smE[self]] = "stopped"]
             /\ pc' = [pc EXCEPT ![self] = "SM5"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

SM5(self) == /\ pc[self] = "SM5"
             /\ opbusy' = FALSE
             /\ opl' = "none"
             /\ pc' = [pc EXCEPT ![self] = "SM6"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, eng, ecnt, kst, kgone, 
                             esnap, ended, closeReq, nexte, hcnt, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, stack, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

SM6(self) == /\ pc[self] = "SM6"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Reattach",
                                                      pc        |->  "SM7" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "RA"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

SM7(self) == /\ pc[self] = "SM7"
             /\ IF initialized
                   THEN /\ /\ drC' = [drC EXCEPT ![self] = smC[self]]
                           /\ drForce' = [drForce EXCEPT ![self] = FALSE]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Drain",
                                                                    pc        |->  "SM8",
                                                                    drRel     |->  drRel[self],
                                                                    drC       |->  drC[self],
                                                                    drForce   |->  drForce[self] ] >>
                                                                \o stack[self]]
                        /\ drRel' = [drRel EXCEPT ![self] = {}]
                        /\ pc' = [pc EXCEPT ![self] = "DR0"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "SM8"]
                        /\ UNCHANGED << stack, drC, drForce, drRel >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, pnC, pxC, pxI, rdI, 
                             rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                             dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, 
                             clLeft, wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, 
                             deX, deC, deE, flC, flE, smC, smE, gtH, ccH, 
                             gcPick, gcDone, exPick, op >>

SM8(self) == /\ pc[self] = "SM8"
             /\ /\ hdC' = [hdC EXCEPT ![self] = smC[self]]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                         pc        |->  "SM9",
                                                         hdC       |->  hdC[self] ] >>
                                                     \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "HD1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

SM9(self) == /\ pc[self] = "SM9"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ smC' = [smC EXCEPT ![self] = Head(stack[self]).smC]
             /\ smE' = [smE EXCEPT ![self] = Head(stack[self]).smE]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, gtH, ccH, gcPick, gcDone, exPick, op >>

StopMaint(self) == SM1(self) \/ SM2(self) \/ SM3(self) \/ SM4(self)
                      \/ SM5(self) \/ SM6(self) \/ SM7(self) \/ SM8(self)
                      \/ SM9(self)

ST1(self) == /\ pc[self] = "ST1"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockWritable",
                                                      pc        |->  "ST2" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LW1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

ST2(self) == /\ pc[self] = "ST2"
             /\ IF lw[self] = "closed"
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ UNCHANGED << core, kst >>
                   ELSE /\ IF ~forked /\ kst[ltl] = "stopped"
                              THEN /\ kst' = [kst EXCEPT ![ltl] = "run"]
                              ELSE /\ TRUE
                                   /\ kst' = kst
                        /\ core' = "none"
                        /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, opbusy, opl, eng, ecnt, kgone, 
                             esnap, ended, closeReq, nexte, hcnt, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                             clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                             wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                             ccH, gcPick, gcDone, exPick, op >>

StartMaint(self) == ST1(self) \/ ST2(self)

GT1(self) == /\ pc[self] = "GT1"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "LockCore",
                                                      pc        |->  "GT2" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "LK1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

GT2(self) == /\ pc[self] = "GT2"
             /\ gtH' = [gtH EXCEPT ![self] = lhctx]
             /\ pc' = [pc EXCEPT ![self] = "GT3"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, ccH, gcPick, gcDone, exPick, 
                             op >>

GT3(self) == /\ pc[self] = "GT3"
             /\ IF gtH[self] # 0
                   THEN /\ IF hfree[gtH[self]]
                              THEN /\ uaf' = (uaf \cup {"incref of a freed handle context"})
                              ELSE /\ TRUE
                                   /\ uaf' = uaf
                        /\ hcnt' = [hcnt EXCEPT ![gtH[self]] = hcnt[gtH[self]] + 1]
                   ELSE /\ TRUE
                        /\ UNCHANGED << hcnt, uaf >>
             /\ core' = "none"
             /\ pc' = [pc EXCEPT ![self] = "GT4"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, crash, 
                             relbad, stack, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                             daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                             clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                             wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                             ccH, gcPick, gcDone, exPick, op >>

GT4(self) == /\ pc[self] = "GT4"
             /\ IF gtH[self] # 0
                   THEN /\ IF hfree[gtH[self]]
                              THEN /\ uaf' = (uaf \cup {"read of a freed handle context"})
                              ELSE /\ TRUE
                                   /\ uaf' = uaf
                        /\ /\ hdC' = [hdC EXCEPT ![self] = gtH[self]]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                                    pc        |->  "GT5",
                                                                    hdC       |->  hdC[self] ] >>
                                                                \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "HD1"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "GT5"]
                        /\ UNCHANGED << uaf, stack, hdC >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, crash, relbad, lpC, upC, ceE, ceAllow, 
                             edE, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

GT5(self) == /\ pc[self] = "GT5"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ gtH' = [gtH EXCEPT ![self] = Head(stack[self]).gtH]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, ccH, gcPick, gcDone, exPick, 
                             op >>

Getter(self) == GT1(self) \/ GT2(self) \/ GT3(self) \/ GT4(self)
                   \/ GT5(self)

CC1(self) == /\ pc[self] = "CC1"
             /\ IF ldead
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ ccH' = [ccH EXCEPT ![self] = Head(stack[self]).ccH]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                        /\ lref' = lref
                   ELSE /\ lref' = lref + 1
                        /\ IF Variant = "F097"
                              THEN /\ IF lclosed \/ ltl = 0
                                         THEN /\ pc' = [pc EXCEPT ![self] = "CC3"]
                                         ELSE /\ pc' = [pc EXCEPT ![self] = "CC4"]
                              ELSE /\ pc' = [pc EXCEPT ![self] = "CC2"]
                        /\ UNCHANGED << stack, ccH >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, core, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, gcPick, gcDone, exPick, 
                             op >>

CC2(self) == /\ pc[self] = "CC2"
             /\ /\ cnDet' = [cnDet EXCEPT ![self] = FALSE]
                /\ cnFin' = [cnFin EXCEPT ![self] = TRUE]
                /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "CloseNoRaise",
                                                         pc        |->  "CC3",
                                                         cnH       |->  cnH[self],
                                                         cnE       |->  cnE[self],
                                                         cnP       |->  cnP[self],
                                                         cnDefer   |->  cnDefer[self],
                                                         cnFin     |->  cnFin[self],
                                                         cnDet     |->  cnDet[self] ] >>
                                                     \o stack[self]]
             /\ cnH' = [cnH EXCEPT ![self] = 0]
             /\ cnE' = [cnE EXCEPT ![self] = 0]
             /\ cnP' = [cnP EXCEPT ![self] = 0]
             /\ cnDefer' = [cnDefer EXCEPT ![self] = FALSE]
             /\ pc' = [pc EXCEPT ![self] = "CN1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, clLoop, clLeft, 
                             wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, 
                             deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                             gcDone, exPick, op >>

CC3(self) == /\ pc[self] = "CC3"
             /\ ccH' = [ccH EXCEPT ![self] = lhctx]
             /\ lhctx' = 0
             /\ IF ccH'[self] # 0
                   THEN /\ /\ hdC' = [hdC EXCEPT ![self] = ccH'[self]]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "HctxDecref",
                                                                    pc        |->  "CC4",
                                                                    hdC       |->  hdC[self] ] >>
                                                                \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "HD1"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "CC4"]
                        /\ UNCHANGED << stack, hdC >>
             /\ UNCHANGED << lclosed, ltl, lectx, linit, lfin, ltracked, ldead, 
                             lvars, lref, core, opbusy, opl, eng, ecnt, kst, 
                             kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, raC, raTab, drC, drForce, drRel, 
                             pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, 
                             ddI, dfI, daE, daH, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, gcPick, gcDone, exPick, op >>

CC4(self) == /\ pc[self] = "CC4"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DecL",
                                                      pc        |->  "CC5" ] >>
                                                  \o stack[self]]
             /\ pc' = [pc EXCEPT ![self] = "DL0"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

CC5(self) == /\ pc[self] = "CC5"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ ccH' = [ccH EXCEPT ![self] = Head(stack[self]).ccH]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, gcPick, gcDone, exPick, 
                             op >>

ClearL(self) == CC1(self) \/ CC2(self) \/ CC3(self) \/ CC4(self)
                   \/ CC5(self)

GC1(self) == /\ pc[self] = "GC1"
             /\ IF ~Garbage
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ gcPick' = [gcPick EXCEPT ![self] = Head(stack[self]).gcPick]
                        /\ gcDone' = [gcDone EXCEPT ![self] = Head(stack[self]).gcDone]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "GC2"]
                        /\ UNCHANGED << stack, gcPick, gcDone >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, exPick, op >>

GC2(self) == /\ pc[self] = "GC2"
             /\ IF Resurrect /\ ~Subclass
                   THEN /\ \/ /\ lvars' = (lvars \cup {"G"})
                              /\ lref' = lref + 1
                           \/ /\ TRUE
                              /\ UNCHANGED <<lvars, lref>>
                   ELSE /\ TRUE
                        /\ UNCHANGED << lvars, lref >>
             /\ pc' = [pc EXCEPT ![self] = "GC3"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, core, opbusy, opl, eng, ecnt, kst, kgone, 
                             esnap, ended, closeReq, nexte, hcnt, hfree, pins, 
                             pinl, park, live, ret, guard, again, heldc, rst, 
                             reng, held, uref, ofree, cycEdge, rd, rctx, reng_, 
                             rsnap, rhold, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, stack, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

GC3(self) == /\ pc[self] = "GC3"
             /\ IF ~lfin
                   THEN /\ lfin' = TRUE
                        /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Finalize",
                                                                 pc        |->  "GC4" ] >>
                                                             \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "FZ1"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "GC4"]
                        /\ UNCHANGED << lfin, stack >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

GC4(self) == /\ pc[self] = "GC4"
             /\ IF ~Garbage
                   THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ gcPick' = [gcPick EXCEPT ![self] = Head(stack[self]).gcPick]
                        /\ gcDone' = [gcDone EXCEPT ![self] = Head(stack[self]).gcDone]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "GC5"]
                        /\ UNCHANGED << stack, gcPick, gcDone >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, exPick, op >>

GC5(self) == /\ pc[self] = "GC5"
             /\ IF (~ldead /\ "L" \notin gcDone[self]) \/ (Cycle = "reader" /\ rd[1] = "live" /\ "R" \notin gcDone[self])
                   \/ (~ofree[CycObj] /\ cycEdge /\ PayloadClear /\ "P" \notin gcDone[self])
                   THEN /\ \/ /\ ~ldead /\ "L" \notin gcDone[self]
                              /\ gcPick' = [gcPick EXCEPT ![self] = "L"]
                           \/ /\ Cycle = "reader" /\ rd[1] = "live" /\ "R" \notin gcDone[self]
                              /\ gcPick' = [gcPick EXCEPT ![self] = "R"]
                           \/ /\ ~ofree[CycObj] /\ cycEdge /\ PayloadClear /\ "P" \notin gcDone[self]
                              /\ gcPick' = [gcPick EXCEPT ![self] = "P"]
                        /\ gcDone' = [gcDone EXCEPT ![self] = gcDone[self] \cup {gcPick'[self]}]
                        /\ pc' = [pc EXCEPT ![self] = "GC6"]
                        /\ stack' = stack
                   ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                        /\ gcPick' = [gcPick EXCEPT ![self] = Head(stack[self]).gcPick]
                        /\ gcDone' = [gcDone EXCEPT ![self] = Head(stack[self]).gcDone]
                        /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, exPick, op >>

GC6(self) == /\ pc[self] = "GC6"
             /\ IF gcPick[self] = "L"
                   THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "ClearL",
                                                                 pc        |->  "GC7",
                                                                 ccH       |->  ccH[self] ] >>
                                                             \o stack[self]]
                        /\ ccH' = [ccH EXCEPT ![self] = 0]
                        /\ pc' = [pc EXCEPT ![self] = "CC1"]
                        /\ UNCHANGED << cycEdge, rlI, rlC, rlE, dfI >>
                   ELSE /\ IF gcPick[self] = "R"
                              THEN /\ /\ rlI' = [rlI EXCEPT ![self] = 1]
                                      /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Release",
                                                                               pc        |->  "GC7",
                                                                               rlC       |->  rlC[self],
                                                                               rlE       |->  rlE[self],
                                                                               rlI       |->  rlI[self] ] >>
                                                                           \o stack[self]]
                                   /\ rlC' = [rlC EXCEPT ![self] = 0]
                                   /\ rlE' = [rlE EXCEPT ![self] = 0]
                                   /\ pc' = [pc EXCEPT ![self] = "RL1"]
                                   /\ UNCHANGED << cycEdge, dfI >>
                              ELSE /\ cycEdge' = FALSE
                                   /\ IF Cycle = "log"
                                         THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DecL",
                                                                                       pc        |->  "GC7" ] >>
                                                                                   \o stack[self]]
                                              /\ pc' = [pc EXCEPT ![self] = "DL0"]
                                              /\ dfI' = dfI
                                         ELSE /\ /\ dfI' = [dfI EXCEPT ![self] = 1]
                                                 /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DropRdRef",
                                                                                          pc        |->  "GC7",
                                                                                          dfI       |->  dfI[self] ] >>
                                                                                      \o stack[self]]
                                              /\ pc' = [pc EXCEPT ![self] = "DF1"]
                                   /\ UNCHANGED << rlI, rlC, rlE >>
                        /\ ccH' = ccH
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, ddT, ddI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, gcPick, gcDone, exPick, op >>

GC7(self) == /\ pc[self] = "GC7"
             /\ IF ~ldead /\ lref = 0
                   THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DeallocL",
                                                                 pc        |->  "GC8",
                                                                 daE       |->  daE[self],
                                                                 daH       |->  daH[self] ] >>
                                                             \o stack[self]]
                        /\ daE' = [daE EXCEPT ![self] = 0]
                        /\ daH' = [daH EXCEPT ![self] = 0]
                        /\ pc' = [pc EXCEPT ![self] = "DA1"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "GC8"]
                        /\ UNCHANGED << stack, daE, daH >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, dgT, cnFin, cnDet, cnH, cnE, 
                             cnP, cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

GC8(self) == /\ pc[self] = "GC8"
             /\ pc' = [pc EXCEPT ![self] = "GC5"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

GC(self) == GC1(self) \/ GC2(self) \/ GC3(self) \/ GC4(self) \/ GC5(self)
               \/ GC6(self) \/ GC7(self) \/ GC8(self)

EX1(self) == /\ pc[self] = "EX1"
             /\ \A t \in PyThreads \ ({"M"} \cup Daemon) : pc[t] = "Done"
             /\ IF Interp = "main"
                   THEN /\ finalizing' = TRUE
                        /\ stw' = TRUE
                   ELSE /\ TRUE
                        /\ UNCHANGED << stw, finalizing >>
             /\ pc' = [pc EXCEPT ![self] = "EX2"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, mustExit, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, stack, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

EX2(self) == /\ pc[self] = "EX2"
             /\ \A t \in PyThreads \ {"M"} : ts[t] \in {"det", "frozen", "gone"} \/ pc[t] \in SafeLabels
             /\ IF Interp = "main"
                   THEN /\ mustExit' = TRUE
                        /\ stw' = FALSE
                        /\ initialized' = FALSE
                   ELSE /\ TRUE
                        /\ UNCHANGED << stw, mustExit, initialized >>
             /\ ended' = [e \in Engs |-> TRUE]
             /\ pc' = [pc EXCEPT ![self] = "EX3"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, ts, finalizing, forked, 
                             exited, step, res, lw, uaf, crash, relbad, stack, 
                             lpC, upC, ceE, ceAllow, edE, hdC, raC, raTab, drC, 
                             drForce, drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, 
                             rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, 
                             cnDet, cnH, cnE, cnP, cnDefer, clLoop, clLeft, 
                             wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, 
                             deC, deE, flC, flE, smC, smE, gtH, ccH, gcPick, 
                             gcDone, exPick, op >>

EX3(self) == /\ pc[self] = "EX3"
             /\ IF ({"M", "G"} \cap lvars # {}) \/ \E i \in Rds : "M" \in rhold[i]
                   THEN /\ \/ /\ "M" \in lvars
                              /\ exPick' = [exPick EXCEPT ![self] = 0]
                           \/ /\ "G" \in lvars
                              /\ exPick' = [exPick EXCEPT ![self] = -1]
                           \/ /\ \E i \in {j \in Rds : "M" \in rhold[j]}:
                                   exPick' = [exPick EXCEPT ![self] = i]
                        /\ pc' = [pc EXCEPT ![self] = "EX4"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "EX5"]
                        /\ UNCHANGED exPick
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, stack, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, op >>

EX4(self) == /\ pc[self] = "EX4"
             /\ IF exPick[self] = 0
                   THEN /\ /\ dgT' = [dgT EXCEPT ![self] = "M"]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DropLog",
                                                                    pc        |->  "EX4b",
                                                                    dgT       |->  dgT[self] ] >>
                                                                \o stack[self]]
                        /\ pc' = [pc EXCEPT ![self] = "DG1"]
                        /\ UNCHANGED << ddT, ddI >>
                   ELSE /\ IF exPick[self] = -1
                              THEN /\ /\ dgT' = [dgT EXCEPT ![self] = "G"]
                                      /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DropLog",
                                                                               pc        |->  "EX4b",
                                                                               dgT       |->  dgT[self] ] >>
                                                                           \o stack[self]]
                                   /\ pc' = [pc EXCEPT ![self] = "DG1"]
                                   /\ UNCHANGED << ddT, ddI >>
                              ELSE /\ /\ ddI' = [ddI EXCEPT ![self] = exPick[self]]
                                      /\ ddT' = [ddT EXCEPT ![self] = "M"]
                                      /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DropRd",
                                                                               pc        |->  "EX4b",
                                                                               ddT       |->  ddT[self],
                                                                               ddI       |->  ddI[self] ] >>
                                                                           \o stack[self]]
                                   /\ pc' = [pc EXCEPT ![self] = "DD1"]
                                   /\ dgT' = dgT
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, dfI, daE, daH, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

EX4b(self) == /\ pc[self] = "EX4b"
              /\ pc' = [pc EXCEPT ![self] = "EX3"]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, stack, lpC, upC, ceE, ceAllow, edE, hdC, 
                              raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                              rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                              daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                              wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                              ccH, gcPick, gcDone, exPick, op >>

EX5(self) == /\ pc[self] = "EX5"
             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "GC",
                                                      pc        |->  "EX6",
                                                      gcPick    |->  gcPick[self],
                                                      gcDone    |->  gcDone[self] ] >>
                                                  \o stack[self]]
             /\ gcPick' = [gcPick EXCEPT ![self] = "none"]
             /\ gcDone' = [gcDone EXCEPT ![self] = {}]
             /\ pc' = [pc EXCEPT ![self] = "GC1"]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, exPick, op >>

EX6(self) == /\ pc[self] = "EX6"
             /\ exited' = TRUE
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ exPick' = [exPick EXCEPT ![self] = Head(stack[self]).exPick]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, step, res, lw, 
                             uaf, crash, relbad, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, op >>

Exit(self) == EX1(self) \/ EX2(self) \/ EX3(self) \/ EX4(self)
                 \/ EX4b(self) \/ EX5(self) \/ EX6(self)

FK1(self) == /\ pc[self] = "FK1"
             /\ \A t \in PyThreads \ {"M"} : pc[t] \in SafeLabels
             /\ forked' = TRUE
             /\ ts' = [t \in PyThreads |-> IF t = "M" THEN ts[t] ELSE "gone"]
             /\ kgone' = [e \in Engs |-> kst[e] \in {"run", "stopping"}]
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, esnap, ended, closeReq, nexte, hcnt, hfree, 
                             pins, pinl, park, live, ret, guard, again, heldc, 
                             rst, reng, held, uref, ofree, cycEdge, rd, rctx, 
                             reng_, rsnap, rhold, blk, stw, mustExit, 
                             finalizing, initialized, exited, step, res, lw, 
                             uaf, crash, relbad, lpC, upC, ceE, ceAllow, edE, 
                             hdC, raC, raTab, drC, drForce, drRel, pnC, pxC, 
                             pxI, rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                             daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                             roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, smC, 
                             smE, gtH, ccH, gcPick, gcDone, exPick, op >>

Fork(self) == FK1(self)

JN1(self) == /\ pc[self] = "JN1"
             /\ \A t \in PyThreads \ ({"M"} \cup Daemon) : pc[t] = "Done"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, uref, ofree, cycEdge, rd, 
                             rctx, reng_, rsnap, rhold, blk, ts, stw, mustExit, 
                             finalizing, initialized, forked, exited, step, 
                             res, lw, uaf, crash, relbad, lpC, upC, ceE, 
                             ceAllow, edE, hdC, raC, raTab, drC, drForce, 
                             drRel, pnC, pxC, pxI, rdI, rdC, rdE, rlI, rlC, 
                             rlE, ddT, ddI, dfI, daE, daH, dgT, cnFin, cnDet, 
                             cnH, cnE, cnP, cnDefer, clLoop, clLeft, wxExc, 
                             roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, deE, 
                             flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                             exPick, op >>

Join(self) == JN1(self)

PNext(self) == /\ pc[self] = "PNext"
               /\ IF step[self] <= Len(Script[self])
                     THEN /\ op' = [op EXCEPT ![self] = Script[self][step[self]]]
                          /\ pc' = [pc EXCEPT ![self] = "PSafe"]
                     ELSE /\ pc' = [pc EXCEPT ![self] = "Done"]
                          /\ op' = op
               /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                               ltracked, ldead, lvars, lref, core, opbusy, opl, 
                               eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                               nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                               guard, again, heldc, rst, reng, held, uref, 
                               ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                               blk, ts, stw, mustExit, finalizing, initialized, 
                               forked, exited, step, res, lw, uaf, crash, 
                               relbad, stack, lpC, upC, ceE, ceAllow, edE, hdC, 
                               raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                               rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, 
                               daE, daH, dgT, cnFin, cnDet, cnH, cnE, cnP, 
                               cnDefer, clLoop, clLeft, wxExc, roPrev, roPP, 
                               roNE, wrX, wrC, wrE, deX, deC, deE, flC, flE, 
                               smC, smE, gtH, ccH, gcPick, gcDone, exPick >>

PSafe(self) == /\ pc[self] = "PSafe"
               /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Safe",
                                                        pc        |->  "PAny" ] >>
                                                    \o stack[self]]
               /\ pc' = [pc EXCEPT ![self] = "SP"]
               /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                               ltracked, ldead, lvars, lref, core, opbusy, opl, 
                               eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                               nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                               guard, again, heldc, rst, reng, held, uref, 
                               ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                               blk, ts, stw, mustExit, finalizing, initialized, 
                               forked, exited, step, res, lw, uaf, crash, 
                               relbad, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                               raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                               rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                               daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                               clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                               wrC, wrE, deX, deC, deE, flC, flE, smC, smE, 
                               gtH, ccH, gcPick, gcDone, exPick, op >>

PAny(self) == /\ pc[self] = "PAny"
              /\ IF op[self][1] = "any"
                    THEN /\ \E o \in op[self][2]:
                              op' = [op EXCEPT ![self] = o]
                    ELSE /\ TRUE
                         /\ op' = op
              /\ pc' = [pc EXCEPT ![self] = "PDo"]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, step, res, lw, uaf, crash, 
                              relbad, stack, lpC, upC, ceE, ceAllow, edE, hdC, 
                              raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                              rdI, rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, 
                              daH, dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                              wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                              ccH, gcPick, gcDone, exPick >>

PDo(self) == /\ pc[self] = "PDo"
             /\ IF op[self][1] = "read"
                   THEN /\ /\ rdI' = [rdI EXCEPT ![self] = op[self][2]]
                           /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Read",
                                                                    pc        |->  "PInc",
                                                                    rdC       |->  rdC[self],
                                                                    rdE       |->  rdE[self],
                                                                    rdI       |->  rdI[self] ] >>
                                                                \o stack[self]]
                        /\ rdC' = [rdC EXCEPT ![self] = 0]
                        /\ rdE' = [rdE EXCEPT ![self] = 0]
                        /\ pc' = [pc EXCEPT ![self] = "RD1"]
                        /\ UNCHANGED << uref, cycEdge, rhold, rlI, rlC, rlE, 
                                        ddT, ddI, dgT, clLoop, clLeft, wxExc, 
                                        roPrev, roPP, roNE, wrX, wrC, wrE, deX, 
                                        deC, deE, flC, flE, smC, smE, gtH, 
                                        gcPick, gcDone, exPick >>
                   ELSE /\ IF op[self][1] = "rel"
                              THEN /\ /\ rlI' = [rlI EXCEPT ![self] = op[self][2]]
                                      /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Release",
                                                                               pc        |->  "PInc",
                                                                               rlC       |->  rlC[self],
                                                                               rlE       |->  rlE[self],
                                                                               rlI       |->  rlI[self] ] >>
                                                                           \o stack[self]]
                                   /\ rlC' = [rlC EXCEPT ![self] = 0]
                                   /\ rlE' = [rlE EXCEPT ![self] = 0]
                                   /\ pc' = [pc EXCEPT ![self] = "RL1"]
                                   /\ UNCHANGED << uref, cycEdge, rhold, ddT, 
                                                   ddI, dgT, clLoop, clLeft, 
                                                   wxExc, roPrev, roPP, roNE, 
                                                   wrX, wrC, wrE, deX, deC, 
                                                   deE, flC, flE, smC, smE, 
                                                   gtH, gcPick, gcDone, exPick >>
                              ELSE /\ IF op[self][1] = "droprd"
                                         THEN /\ /\ ddI' = [ddI EXCEPT ![self] = op[self][2]]
                                                 /\ ddT' = [ddT EXCEPT ![self] = self]
                                                 /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DropRd",
                                                                                          pc        |->  "PInc",
                                                                                          ddT       |->  ddT[self],
                                                                                          ddI       |->  ddI[self] ] >>
                                                                                      \o stack[self]]
                                              /\ pc' = [pc EXCEPT ![self] = "DD1"]
                                              /\ UNCHANGED << uref, cycEdge, 
                                                              rhold, dgT, 
                                                              clLoop, clLeft, 
                                                              wxExc, roPrev, 
                                                              roPP, roNE, wrX, 
                                                              wrC, wrE, deX, 
                                                              deC, deE, flC, 
                                                              flE, smC, smE, 
                                                              gtH, gcPick, 
                                                              gcDone, exPick >>
                                         ELSE /\ IF op[self][1] = "write"
                                                    THEN /\ /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Write",
                                                                                                     pc        |->  "PInc",
                                                                                                     wrC       |->  wrC[self],
                                                                                                     wrE       |->  wrE[self],
                                                                                                     wrX       |->  wrX[self] ] >>
                                                                                                 \o stack[self]]
                                                            /\ wrX' = [wrX EXCEPT ![self] = op[self][2]]
                                                         /\ wrC' = [wrC EXCEPT ![self] = 0]
                                                         /\ wrE' = [wrE EXCEPT ![self] = 0]
                                                         /\ pc' = [pc EXCEPT ![self] = "WR1"]
                                                         /\ UNCHANGED << uref, 
                                                                         cycEdge, 
                                                                         rhold, 
                                                                         dgT, 
                                                                         clLoop, 
                                                                         clLeft, 
                                                                         wxExc, 
                                                                         roPrev, 
                                                                         roPP, 
                                                                         roNE, 
                                                                         deX, 
                                                                         deC, 
                                                                         deE, 
                                                                         flC, 
                                                                         flE, 
                                                                         smC, 
                                                                         smE, 
                                                                         gtH, 
                                                                         gcPick, 
                                                                         gcDone, 
                                                                         exPick >>
                                                    ELSE /\ IF op[self][1] = "del"
                                                               THEN /\ /\ deX' = [deX EXCEPT ![self] = op[self][2]]
                                                                       /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Delete",
                                                                                                                pc        |->  "PInc",
                                                                                                                deC       |->  deC[self],
                                                                                                                deE       |->  deE[self],
                                                                                                                deX       |->  deX[self] ] >>
                                                                                                            \o stack[self]]
                                                                    /\ deC' = [deC EXCEPT ![self] = 0]
                                                                    /\ deE' = [deE EXCEPT ![self] = 0]
                                                                    /\ pc' = [pc EXCEPT ![self] = "DE1"]
                                                                    /\ UNCHANGED << uref, 
                                                                                    cycEdge, 
                                                                                    rhold, 
                                                                                    dgT, 
                                                                                    clLoop, 
                                                                                    clLeft, 
                                                                                    wxExc, 
                                                                                    roPrev, 
                                                                                    roPP, 
                                                                                    roNE, 
                                                                                    flC, 
                                                                                    flE, 
                                                                                    smC, 
                                                                                    smE, 
                                                                                    gtH, 
                                                                                    gcPick, 
                                                                                    gcDone, 
                                                                                    exPick >>
                                                               ELSE /\ IF op[self][1] = "flush"
                                                                          THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Flush",
                                                                                                                        pc        |->  "PInc",
                                                                                                                        flC       |->  flC[self],
                                                                                                                        flE       |->  flE[self] ] >>
                                                                                                                    \o stack[self]]
                                                                               /\ flC' = [flC EXCEPT ![self] = 0]
                                                                               /\ flE' = [flE EXCEPT ![self] = 0]
                                                                               /\ pc' = [pc EXCEPT ![self] = "FL1"]
                                                                               /\ UNCHANGED << uref, 
                                                                                               cycEdge, 
                                                                                               rhold, 
                                                                                               dgT, 
                                                                                               clLoop, 
                                                                                               clLeft, 
                                                                                               wxExc, 
                                                                                               roPrev, 
                                                                                               roPP, 
                                                                                               roNE, 
                                                                                               smC, 
                                                                                               smE, 
                                                                                               gtH, 
                                                                                               gcPick, 
                                                                                               gcDone, 
                                                                                               exPick >>
                                                                          ELSE /\ IF op[self][1] = "close"
                                                                                     THEN /\ /\ clLoop' = [clLoop EXCEPT ![self] = FALSE]
                                                                                             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Close",
                                                                                                                                      pc        |->  "PInc",
                                                                                                                                      clLeft    |->  clLeft[self],
                                                                                                                                      clLoop    |->  clLoop[self] ] >>
                                                                                                                                  \o stack[self]]
                                                                                          /\ clLeft' = [clLeft EXCEPT ![self] = 0]
                                                                                          /\ pc' = [pc EXCEPT ![self] = "CL1"]
                                                                                          /\ UNCHANGED << uref, 
                                                                                                          cycEdge, 
                                                                                                          rhold, 
                                                                                                          dgT, 
                                                                                                          wxExc, 
                                                                                                          roPrev, 
                                                                                                          roPP, 
                                                                                                          roNE, 
                                                                                                          smC, 
                                                                                                          smE, 
                                                                                                          gtH, 
                                                                                                          gcPick, 
                                                                                                          gcDone, 
                                                                                                          exPick >>
                                                                                     ELSE /\ IF op[self][1] = "closeloop"
                                                                                                THEN /\ /\ clLoop' = [clLoop EXCEPT ![self] = TRUE]
                                                                                                        /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Close",
                                                                                                                                                 pc        |->  "PInc",
                                                                                                                                                 clLeft    |->  clLeft[self],
                                                                                                                                                 clLoop    |->  clLoop[self] ] >>
                                                                                                                                             \o stack[self]]
                                                                                                     /\ clLeft' = [clLeft EXCEPT ![self] = 0]
                                                                                                     /\ pc' = [pc EXCEPT ![self] = "CL1"]
                                                                                                     /\ UNCHANGED << uref, 
                                                                                                                     cycEdge, 
                                                                                                                     rhold, 
                                                                                                                     dgT, 
                                                                                                                     wxExc, 
                                                                                                                     roPrev, 
                                                                                                                     roPP, 
                                                                                                                     roNE, 
                                                                                                                     smC, 
                                                                                                                     smE, 
                                                                                                                     gtH, 
                                                                                                                     gcPick, 
                                                                                                                     gcDone, 
                                                                                                                     exPick >>
                                                                                                ELSE /\ IF op[self][1] = "reopen"
                                                                                                           THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Reopen",
                                                                                                                                                         pc        |->  "PInc",
                                                                                                                                                         roPrev    |->  roPrev[self],
                                                                                                                                                         roPP      |->  roPP[self],
                                                                                                                                                         roNE      |->  roNE[self] ] >>
                                                                                                                                                     \o stack[self]]
                                                                                                                /\ roPrev' = [roPrev EXCEPT ![self] = 0]
                                                                                                                /\ roPP' = [roPP EXCEPT ![self] = 0]
                                                                                                                /\ roNE' = [roNE EXCEPT ![self] = 0]
                                                                                                                /\ pc' = [pc EXCEPT ![self] = "RO0"]
                                                                                                                /\ UNCHANGED << uref, 
                                                                                                                                cycEdge, 
                                                                                                                                rhold, 
                                                                                                                                dgT, 
                                                                                                                                wxExc, 
                                                                                                                                smC, 
                                                                                                                                smE, 
                                                                                                                                gtH, 
                                                                                                                                gcPick, 
                                                                                                                                gcDone, 
                                                                                                                                exPick >>
                                                                                                           ELSE /\ IF op[self][1] = "withexit"
                                                                                                                      THEN /\ /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "WithExit",
                                                                                                                                                                       pc        |->  "PInc",
                                                                                                                                                                       wxExc     |->  wxExc[self] ] >>
                                                                                                                                                                   \o stack[self]]
                                                                                                                              /\ wxExc' = [wxExc EXCEPT ![self] = op[self][2]]
                                                                                                                           /\ pc' = [pc EXCEPT ![self] = "WX1"]
                                                                                                                           /\ UNCHANGED << uref, 
                                                                                                                                           cycEdge, 
                                                                                                                                           rhold, 
                                                                                                                                           dgT, 
                                                                                                                                           smC, 
                                                                                                                                           smE, 
                                                                                                                                           gtH, 
                                                                                                                                           gcPick, 
                                                                                                                                           gcDone, 
                                                                                                                                           exPick >>
                                                                                                                      ELSE /\ IF op[self][1] = "get"
                                                                                                                                 THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Getter",
                                                                                                                                                                               pc        |->  "PInc",
                                                                                                                                                                               gtH       |->  gtH[self] ] >>
                                                                                                                                                                           \o stack[self]]
                                                                                                                                      /\ gtH' = [gtH EXCEPT ![self] = 0]
                                                                                                                                      /\ pc' = [pc EXCEPT ![self] = "GT1"]
                                                                                                                                      /\ UNCHANGED << uref, 
                                                                                                                                                      cycEdge, 
                                                                                                                                                      rhold, 
                                                                                                                                                      dgT, 
                                                                                                                                                      smC, 
                                                                                                                                                      smE, 
                                                                                                                                                      gcPick, 
                                                                                                                                                      gcDone, 
                                                                                                                                                      exPick >>
                                                                                                                                 ELSE /\ IF op[self][1] = "stopm"
                                                                                                                                            THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "StopMaint",
                                                                                                                                                                                          pc        |->  "PInc",
                                                                                                                                                                                          smC       |->  smC[self],
                                                                                                                                                                                          smE       |->  smE[self] ] >>
                                                                                                                                                                                      \o stack[self]]
                                                                                                                                                 /\ smC' = [smC EXCEPT ![self] = 0]
                                                                                                                                                 /\ smE' = [smE EXCEPT ![self] = 0]
                                                                                                                                                 /\ pc' = [pc EXCEPT ![self] = "SM1"]
                                                                                                                                                 /\ UNCHANGED << uref, 
                                                                                                                                                                 cycEdge, 
                                                                                                                                                                 rhold, 
                                                                                                                                                                 dgT, 
                                                                                                                                                                 gcPick, 
                                                                                                                                                                 gcDone, 
                                                                                                                                                                 exPick >>
                                                                                                                                            ELSE /\ IF op[self][1] = "startm"
                                                                                                                                                       THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "StartMaint",
                                                                                                                                                                                                     pc        |->  "PInc" ] >>
                                                                                                                                                                                                 \o stack[self]]
                                                                                                                                                            /\ pc' = [pc EXCEPT ![self] = "ST1"]
                                                                                                                                                            /\ UNCHANGED << uref, 
                                                                                                                                                                            cycEdge, 
                                                                                                                                                                            rhold, 
                                                                                                                                                                            dgT, 
                                                                                                                                                                            gcPick, 
                                                                                                                                                                            gcDone, 
                                                                                                                                                                            exPick >>
                                                                                                                                                       ELSE /\ IF op[self][1] = "droplog"
                                                                                                                                                                  THEN /\ /\ dgT' = [dgT EXCEPT ![self] = self]
                                                                                                                                                                          /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "DropLog",
                                                                                                                                                                                                                   pc        |->  "PInc",
                                                                                                                                                                                                                   dgT       |->  dgT[self] ] >>
                                                                                                                                                                                                               \o stack[self]]
                                                                                                                                                                       /\ pc' = [pc EXCEPT ![self] = "DG1"]
                                                                                                                                                                       /\ UNCHANGED << uref, 
                                                                                                                                                                                       cycEdge, 
                                                                                                                                                                                       rhold, 
                                                                                                                                                                                       gcPick, 
                                                                                                                                                                                       gcDone, 
                                                                                                                                                                                       exPick >>
                                                                                                                                                                  ELSE /\ IF op[self][1] = "dropobj"
                                                                                                                                                                             THEN /\ uref' = [uref EXCEPT ![op[self][2]] = FALSE]
                                                                                                                                                                                  /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "FreePayloads",
                                                                                                                                                                                                                           pc        |->  "PInc" ] >>
                                                                                                                                                                                                                       \o stack[self]]
                                                                                                                                                                                  /\ pc' = [pc EXCEPT ![self] = "FP1"]
                                                                                                                                                                                  /\ UNCHANGED << cycEdge, 
                                                                                                                                                                                                  rhold, 
                                                                                                                                                                                                  gcPick, 
                                                                                                                                                                                                  gcDone, 
                                                                                                                                                                                                  exPick >>
                                                                                                                                                                             ELSE /\ IF op[self][1] = "cycle"
                                                                                                                                                                                        THEN /\ rhold' = [rhold EXCEPT ![1] = rhold[1] \ {self}]
                                                                                                                                                                                             /\ cycEdge' = TRUE
                                                                                                                                                                                             /\ pc' = [pc EXCEPT ![self] = "PInc"]
                                                                                                                                                                                             /\ UNCHANGED << stack, 
                                                                                                                                                                                                             gcPick, 
                                                                                                                                                                                                             gcDone, 
                                                                                                                                                                                                             exPick >>
                                                                                                                                                                                        ELSE /\ IF op[self][1] = "gc"
                                                                                                                                                                                                   THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "GC",
                                                                                                                                                                                                                                                 pc        |->  "PInc",
                                                                                                                                                                                                                                                 gcPick    |->  gcPick[self],
                                                                                                                                                                                                                                                 gcDone    |->  gcDone[self] ] >>
                                                                                                                                                                                                                                             \o stack[self]]
                                                                                                                                                                                                        /\ gcPick' = [gcPick EXCEPT ![self] = "none"]
                                                                                                                                                                                                        /\ gcDone' = [gcDone EXCEPT ![self] = {}]
                                                                                                                                                                                                        /\ pc' = [pc EXCEPT ![self] = "GC1"]
                                                                                                                                                                                                        /\ UNCHANGED exPick
                                                                                                                                                                                                   ELSE /\ IF op[self][1] = "exit"
                                                                                                                                                                                                              THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Exit",
                                                                                                                                                                                                                                                            pc        |->  "PInc",
                                                                                                                                                                                                                                                            exPick    |->  exPick[self] ] >>
                                                                                                                                                                                                                                                        \o stack[self]]
                                                                                                                                                                                                                   /\ exPick' = [exPick EXCEPT ![self] = 0]
                                                                                                                                                                                                                   /\ pc' = [pc EXCEPT ![self] = "EX1"]
                                                                                                                                                                                                              ELSE /\ IF op[self][1] = "fork"
                                                                                                                                                                                                                         THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Fork",
                                                                                                                                                                                                                                                                       pc        |->  "PInc" ] >>
                                                                                                                                                                                                                                                                   \o stack[self]]
                                                                                                                                                                                                                              /\ pc' = [pc EXCEPT ![self] = "FK1"]
                                                                                                                                                                                                                         ELSE /\ IF op[self][1] = "join"
                                                                                                                                                                                                                                    THEN /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Join",
                                                                                                                                                                                                                                                                                  pc        |->  "PInc" ] >>
                                                                                                                                                                                                                                                                              \o stack[self]]
                                                                                                                                                                                                                                         /\ pc' = [pc EXCEPT ![self] = "JN1"]
                                                                                                                                                                                                                                    ELSE /\ TRUE
                                                                                                                                                                                                                                         /\ pc' = [pc EXCEPT ![self] = "PInc"]
                                                                                                                                                                                                                                         /\ stack' = stack
                                                                                                                                                                                                                   /\ UNCHANGED exPick
                                                                                                                                                                                                        /\ UNCHANGED << gcPick, 
                                                                                                                                                                                                                        gcDone >>
                                                                                                                                                                                             /\ UNCHANGED << cycEdge, 
                                                                                                                                                                                                             rhold >>
                                                                                                                                                                                  /\ uref' = uref
                                                                                                                                                                       /\ dgT' = dgT
                                                                                                                                                 /\ UNCHANGED << smC, 
                                                                                                                                                                 smE >>
                                                                                                                                      /\ gtH' = gtH
                                                                                                                           /\ wxExc' = wxExc
                                                                                                                /\ UNCHANGED << roPrev, 
                                                                                                                                roPP, 
                                                                                                                                roNE >>
                                                                                                     /\ UNCHANGED << clLoop, 
                                                                                                                     clLeft >>
                                                                               /\ UNCHANGED << flC, 
                                                                                               flE >>
                                                                    /\ UNCHANGED << deX, 
                                                                                    deC, 
                                                                                    deE >>
                                                         /\ UNCHANGED << wrX, 
                                                                         wrC, 
                                                                         wrE >>
                                              /\ UNCHANGED << ddT, ddI >>
                                   /\ UNCHANGED << rlI, rlC, rlE >>
                        /\ UNCHANGED << rdI, rdC, rdE >>
             /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                             ldead, lvars, lref, core, opbusy, opl, eng, ecnt, 
                             kst, kgone, esnap, ended, closeReq, nexte, hcnt, 
                             hfree, pins, pinl, park, live, ret, guard, again, 
                             heldc, rst, reng, held, ofree, rd, rctx, reng_, 
                             rsnap, blk, ts, stw, mustExit, finalizing, 
                             initialized, forked, exited, step, res, lw, uaf, 
                             crash, relbad, lpC, upC, ceE, ceAllow, edE, hdC, 
                             raC, raTab, drC, drForce, drRel, pnC, pxC, pxI, 
                             dfI, daE, daH, cnFin, cnDet, cnH, cnE, cnP, 
                             cnDefer, ccH, op >>

PInc(self) == /\ pc[self] = "PInc"
              /\ step' = [step EXCEPT ![self] = step[self] + 1]
              /\ pc' = [pc EXCEPT ![self] = "PNext"]
              /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, 
                              ltracked, ldead, lvars, lref, core, opbusy, opl, 
                              eng, ecnt, kst, kgone, esnap, ended, closeReq, 
                              nexte, hcnt, hfree, pins, pinl, park, live, ret, 
                              guard, again, heldc, rst, reng, held, uref, 
                              ofree, cycEdge, rd, rctx, reng_, rsnap, rhold, 
                              blk, ts, stw, mustExit, finalizing, initialized, 
                              forked, exited, res, lw, uaf, crash, relbad, 
                              stack, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                              raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, 
                              rdC, rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, 
                              dgT, cnFin, cnDet, cnH, cnE, cnP, cnDefer, 
                              clLoop, clLeft, wxExc, roPrev, roPP, roNE, wrX, 
                              wrC, wrE, deX, deC, deE, flC, flE, smC, smE, gtH, 
                              ccH, gcPick, gcDone, exPick, op >>

P(self) == PNext(self) \/ PSafe(self) \/ PAny(self) \/ PDo(self)
              \/ PInc(self)

KLoop == /\ pc["K"] = "KLoop"
         /\ \/ /\ \E e \in {d \in Engs : kst[d] = "run" /\ eng[d] = "open" /\ ~kgone[d]}:
                    \E x \in {y \in Rows : rst[y] = "deleted" /\ reng[y] = e}:
                      /\ IF hfree[e]
                            THEN /\ uaf' = (uaf \cup {"on_drop into a freed handle context"})
                            ELSE /\ TRUE
                                 /\ uaf' = uaf
                      /\ rst' = [rst EXCEPT ![x] = "dropped"]
                      /\ ret' = [ret EXCEPT ![e] = ret[e] \cup {x}]
            \/ /\ pc["M"] = "Done"
               /\ UNCHANGED <<ret, rst, uaf>>
         /\ pc' = [pc EXCEPT !["K"] = "KLoop"]
         /\ UNCHANGED << lclosed, ltl, lectx, lhctx, linit, lfin, ltracked, 
                         ldead, lvars, lref, core, opbusy, opl, eng, ecnt, kst, 
                         kgone, esnap, ended, closeReq, nexte, hcnt, hfree, 
                         pins, pinl, park, live, guard, again, heldc, reng, 
                         held, uref, ofree, cycEdge, rd, rctx, reng_, rsnap, 
                         rhold, blk, ts, stw, mustExit, finalizing, 
                         initialized, forked, exited, step, res, lw, crash, 
                         relbad, stack, lpC, upC, ceE, ceAllow, edE, hdC, raC, 
                         raTab, drC, drForce, drRel, pnC, pxC, pxI, rdI, rdC, 
                         rdE, rlI, rlC, rlE, ddT, ddI, dfI, daE, daH, dgT, 
                         cnFin, cnDet, cnH, cnE, cnP, cnDefer, clLoop, clLeft, 
                         wxExc, roPrev, roPP, roNE, wrX, wrC, wrE, deX, deC, 
                         deE, flC, flE, smC, smE, gtH, ccH, gcPick, gcDone, 
                         exPick, op >>

K == KLoop

Next == K
           \/ (\E self \in ProcSet:  \/ Safe(self) \/ Reattach(self)
                                     \/ LockCore(self) \/ LockWritable(self)
                                     \/ LockPin(self) \/ UnlockPin(self)
                                     \/ CloseEngine(self) \/ EctxDecref(self)
                                     \/ HctxDecref(self) \/ ReleaseAll(self)
                                     \/ FreePayloads(self) \/ Drain(self)
                                     \/ PinsEnter(self) \/ PinsExit(self)
                                     \/ Read(self) \/ Release(self)
                                     \/ DropRd(self) \/ DropRdRef(self)
                                     \/ DecL(self) \/ DeallocL(self)
                                     \/ Finalize(self) \/ DropLog(self)
                                     \/ CloseNoRaise(self) \/ Close(self)
                                     \/ WithExit(self) \/ Reopen(self)
                                     \/ Write(self) \/ Delete(self) \/ Flush(self)
                                     \/ StopMaint(self) \/ StartMaint(self)
                                     \/ Getter(self) \/ ClearL(self) \/ GC(self)
                                     \/ Exit(self) \/ Fork(self) \/ Join(self))
           \/ (\E self \in PyThreads: P(self))

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in PyThreads : /\ WF_vars(P(self))
                                   /\ WF_vars(Safe(self))
                                   /\ WF_vars(Read(self))
                                   /\ WF_vars(Release(self))
                                   /\ WF_vars(DropRd(self))
                                   /\ WF_vars(Write(self))
                                   /\ WF_vars(Delete(self))
                                   /\ WF_vars(Flush(self))
                                   /\ WF_vars(Close(self))
                                   /\ WF_vars(Reopen(self))
                                   /\ WF_vars(WithExit(self))
                                   /\ WF_vars(Getter(self))
                                   /\ WF_vars(StopMaint(self))
                                   /\ WF_vars(StartMaint(self))
                                   /\ WF_vars(DropLog(self))
                                   /\ WF_vars(FreePayloads(self))
                                   /\ WF_vars(GC(self))
                                   /\ WF_vars(Exit(self))
                                   /\ WF_vars(Fork(self))
                                   /\ WF_vars(Join(self))
                                   /\ WF_vars(Reattach(self))
                                   /\ WF_vars(LockCore(self))
                                   /\ WF_vars(LockPin(self))
                                   /\ WF_vars(UnlockPin(self))
                                   /\ WF_vars(PinsEnter(self))
                                   /\ WF_vars(LockWritable(self))
                                   /\ WF_vars(CloseEngine(self))
                                   /\ WF_vars(EctxDecref(self))
                                   /\ WF_vars(HctxDecref(self))
                                   /\ WF_vars(ReleaseAll(self))
                                   /\ WF_vars(Drain(self))
                                   /\ WF_vars(PinsExit(self))
                                   /\ WF_vars(DropRdRef(self))
                                   /\ WF_vars(DecL(self))
                                   /\ WF_vars(DeallocL(self))
                                   /\ WF_vars(Finalize(self))
                                   /\ WF_vars(CloseNoRaise(self))
                                   /\ WF_vars(ClearL(self))
        /\ WF_vars(K)

\* END TRANSLATION 

\* ---------------- scenarios: the configurations name these ----------------
ObjAB == [x \in 1..2 |-> IF x = 1 THEN "a" ELSE "b"]
SR(m) == [i \in 1..4 |-> IF i \in DOMAIN m THEN m[i] ELSE "none"]
NoReaders == SR(<<>>)
SR_T1 == SR(<<"T">>)                                   \* reader 1 held by T
SR_M13 == SR(<<"M", "none", "M">>)                      \* readers 1 and 3 held by M
SR_T1M3 == SR(<<"T", "none", "M">>)                     \* reader 1 held by T, reader 3 by M
Two(m, t) == [x \in {"M", "T"} |-> IF x = "M" THEN m ELSE t]
Three(m, t, u) == [x \in {"M", "T", "U"} |-> IF x = "M" THEN m ELSE IF x = "T" THEN t ELSE u]
\* close() polled against a reader's release in another thread (F-177)
S_close == Two(<< <<"del", 1>>, <<"closeloop">>, <<"join">>, <<"droplog">>, <<"gc">> >>,
               << <<"rel", 1>>, <<"droprd", 1>>, <<"droplog">> >>)
\* a with body that raised while another thread's reader is open (F-098); the log stays referenced
S_with == Two(<< <<"withexit", TRUE>> >>, << <<"rel", 1>>, <<"droprd", 1>>, <<"droplog">> >>)
\* a finalizer-closed, resurrected log that kept its context: close() or reopen() beside a getter (F-174)
S_kept_close == Two(<< <<"close">>, <<"join">>, <<"droplog">>, <<"gc">> >>, << <<"get">>, <<"droplog">> >>)
S_kept_reopen == Two(<< <<"reopen">>, <<"join">>, <<"close">>, <<"droplog">>, <<"gc">> >>,
                     << <<"get">>, <<"droplog">> >>)
\* two reopens of a closed log; the same interleavings as a reopen re-entered from a conversion (F-005)
S_reopen == Two(<< <<"reopen">>, <<"write", 1>>, <<"join">>, <<"close">>, <<"droplog">>, <<"gc">> >>,
                << <<"reopen">>, <<"droplog">> >>)
\* the same, while the finalizer's readers still own the engine: reopen() and close() beside the last release
S_finreader == Two(<< <<"reopen">>, <<"join">>, <<"reopen">>, <<"close">>, <<"droplog">>, <<"gc">> >>,
                   << <<"rel", 1>>, <<"droprd", 1>>, <<"droplog">> >>)
\* one thread, allocation failures (F-158, F-008)
S_faults == [x \in {"M"} |-> << <<"write", 1>>, <<"close">>, <<"droplog">>, <<"gc">> >>]
\* two writers, beyond the one-writer contract (F-092)
S_writers == Two(<< <<"del", 1>>, <<"flush">>, <<"join">>, <<"close">>, <<"droplog">>, <<"gc">> >>,
                 << <<"write", 1>>, <<"droplog">> >>)
\* interpreter exit while a daemon reads; the main thread's globals hold a live reader (F-167)
S_exit == Two(<< <<"rel", 1>>, <<"exit">> >>, << <<"read", 2>>, <<"rel", 2>>, <<"droprd", 2>>, <<"droplog">> >>)
\* the same with two daemons reading (F-001)
S_exit3 == Three(<< <<"rel", 1>>, <<"exit">> >>, << <<"read", 2>>, <<"rel", 2>> >>, << <<"read", 4>>, <<"rel", 4>> >>)
\* interpreter exit while a daemon drains, a payload's release running Python; the main thread's reader 3 holds
\* row 1, so the daemon writes and deletes row 2 to have a payload its drain releases
S_exitdel == Two(<< <<"exit">> >>, << <<"write", 2>>, <<"del", 2>>, <<"rel", 1>>, <<"droprd", 1>>, <<"droplog">> >>)
\* a subinterpreter ends while it holds a reader; its other thread is joined
S_sub == Two(<< <<"read", 1>>, <<"exit">> >>, << <<"read", 2>>, <<"rel", 2>>, <<"droprd", 2>>, <<"droplog">> >>)
\* a cycle payload -> reader -> log, collected (F-006)
S_gcr == [x \in {"M"} |-> << <<"read", 1>>, <<"cycle">>, <<"dropobj", "a">>, <<"droplog">>, <<"gc">> >>]
\* the same, a finalizer resurrects the log, then the program uses it and exits
S_gcres == [x \in {"M"} |-> << <<"read", 1>>, <<"cycle">>, <<"dropobj", "a">>, <<"droplog">>, <<"gc">>,
                              <<"close">>, <<"reopen">>, <<"exit">> >>]
\* a cycle payload -> log through an open log, a subclass's __del__ (F-097)
S_gcl == [x \in {"M"} |-> << <<"write", 1>>, <<"dropobj", "a">>, <<"droplog">>, <<"gc">> >>]
\* a log dropped open, on a debug CPython (F-093)
S_drop == [x \in {"M"} |-> << <<"droplog">>, <<"gc">> >>]
\* fork() and close() in the child (F-030)
S_fork == [x \in {"M"} |-> << <<"fork">>, <<"close">> >>]
\* any write, maintenance and lifecycle call against a reader thread, beyond the contract
S_broad == Two(<< <<"any", {<<"write", 2>>, <<"del", 1>>, <<"flush">>, <<"stopm">>}>>,
                  <<"any", {<<"close">>, <<"withexit", TRUE>>, <<"withexit", FALSE>>}>>,
                  <<"any", {<<"reopen">>, <<"startm">>, <<"get">>}>>,
                  <<"join">>, <<"droplog">>, <<"gc">> >>,
               << <<"any", {<<"read", 2>>, <<"get">>}>>, <<"rel", 1>>, <<"rel", 2>>,
                  <<"droprd", 1>>, <<"droprd", 2>>, <<"droplog">> >>)

\* ---------------- witnesses: LCw_<scenario>.cfg checks the negation of one; TLC must find it violated ----------------
\* so each scenario at the tip reaches the path it is there for
InStack(t, l) == \E k \in 1..Len(stack[t]) : stack[t][k].pc = l
W_refused == ~\E t \in PyThreads : pc[t] = "CL3" /\ res[t] # 0                     \* close() refused a pinned reader
W_readerCloses == ~\E t \in PyThreads : pc[t] = "CEfree" /\ InStack(t, "RL6")       \* a reader's release frees the engine
W_withDefers == ~(lclosed /\ eng[1] = "open" /\ \E i \in Rds : rd[i] = "live")        \* closed, the engine left to a reader
W_keptReleased == ~(lfin /\ lhctx = 0 /\ hfree[1])                                    \* close() let the kept context go
W_keptReopened == ~(lfin /\ ~lclosed)                                                 \* a finalizer-closed log reopened
W_reopenRefused == ~\E t \in PyThreads : pc[t] = "RO4" /\ lhctx # 0 /\ pins[lhctx] # 0   \* reopen() refused a pinned reader
W_reopenRaced == ~\E t \in PyThreads : pc[t] = "RO1" /\ linit                         \* a second reopen() met the CAS
W_memError == ~\E t \in PyThreads : pc[t] = "WRf2"                                     \* a write's MemoryError
W_drainReleases == ~\E t \in PyThreads : pc[t] = "DR6"                                 \* a drain released a payload
W_frozen == ~\E t \in PyThreads : ts[t] = "frozen"                                     \* a daemon froze at exit
W_frozenDrain == ~\E t \in PyThreads : ts[t] = "frozen" /\ \E c \in Engs : guard[c] = t   \* frozen inside a drain
W_subReleases == ~(exited /\ \A o \in Objs : held[o] = 0)                              \* a subinterpreter's end releases all
W_clearPayload == ~\E t \in PyThreads : pc[t] = "GC6" /\ gcPick[t] = "P"               \* gc ran the payload's tp_clear
W_resurrected == ~("G" \in lvars /\ lfin /\ ~lclosed)                                 \* a resurrected log reopened
W_subclassClear == ~\E t \in PyThreads : pc[t] = "CC2"                                 \* tp_clear closes an open log
W_dropCloses == ~(ldead /\ eng[1] = "freed")                                          \* a dropped log's dealloc closed it
W_forkClose == ~(forked /\ \E t \in PyThreads : pc[t] = "CE1")                         \* close() in the child reaches tl_close
W_blocked == ~\E i \in Rds : blk[i] # {}                                               \* the gate held a payload for a reader
=============================================================================
