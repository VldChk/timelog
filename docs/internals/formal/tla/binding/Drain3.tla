------------------------------ MODULE Drain3 ------------------------------
(* The landed drain of bindings/cpython/src/py_handle.c at 5476c3e (unchanged since dbdf813; the
   line numbers name 6ce7dbb, where the cited lines are unchanged): the
   interval gate (pins, pin_epoch, insert epochs), the retired stack, the
   reader exit's hand-back and the drain_guard / drain_again second pass.
   Every label names the C lines it stands for. Abstractions: one payload per
   record (live count 1 while unreleased), no OOM and no tp_traverse walker,
   drain_batch_limit 0 unless Unlimited = FALSE. Unlimited = FALSE takes away
   only the loop's second pass ((force || limit == 0) is false): a pass's
   budget, at most max(limit, chunk) nodes gated and limit released
   (L930-935, L1022-1026), is not modeled, so pending and ready, which keep
   what a limited pass leaves (L1057-1063), stay empty here.
   Variant: "landed" = the code; seeded bugs: "prefix" (9ea9f3e: one
   test-and-set, no drain_again), "no_retry" (no second test-and-set),
   "xchg_first" (exchange drain_again before clearing the guard),
   "oldest" (gate against the oldest pin, not the youngest <= stamp).
   Drain3 (verifier cp12f-1): payload objects Obj[r] shared between records,
   the insert epoch per object (its first live insert, F-170), the live count
   and the free per object; and with Force a closer that force-drains after
   every other process ends (tl_py_handle_ctx_decref's last reference,
   py_handle.c L591-594: pins 0, nobody else holds the context).
   WorkerK (review dur-c): the remover K is the background worker, whose
   on_drop pushes from tl__flush_one and tl_compact_one and never drains, so
   its nodes can wait in the retired stack for the closer. NoSpecial: R2 exits
   as R1 does, so every reader is gone and the closer force-drains. *)
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS Recs, PreIns, SpecialRec, Variant, Unlimited, Drainers, Obj, Force, WorkerK, NoSpecial

Objs == {Obj[r] : r \in Recs}

Readers == {"R1", "R2"}
SpecialReader == "R2"
NONE == "none"

(* --algorithm Drain2 {
variables
  epoch = 0, core = "free",
  pub = [r \in Recs |-> r \in PreIns], inserted = [r \in Recs |-> r \in PreIns],
  insEp = [o \in Objs |-> 0], cnt = [o \in Objs |-> Cardinality({r \in PreIns : Obj[r] = o})],
  freed = [o \in Objs |-> FALSE], released = [r \in Recs |-> 0],
  retired = <<>>,
  pins = <<>>, stamp = [p \in Readers |-> 0], snap = [p \in Readers |-> {}],
  live = [p \in Readers |-> FALSE], blocked = [p \in Readers |-> <<>>],
  guard = FALSE, again = 0;

define {
  YoungestLE(s) == LET c == {i \in 1..Len(pins) : stamp[pins[i]] <= s}
                   IN IF c = {} THEN NONE ELSE pins[CHOOSE i \in c : \A j \in c : j <= i]
  OldestLE(s) == LET c == {i \in 1..Len(pins) : stamp[pins[i]] <= s}
                 IN IF c = {} THEN NONE ELSE pins[CHOOSE i \in c : \A j \in c : j >= i]
  Blocker(n) == LET p == IF Variant = "oldest" THEN OldestLE(n.stamp) ELSE YoungestLE(n.stamp)
                IN IF p # NONE /\ stamp[p] > n.ins THEN p ELSE NONE
  Strip(sq) == [i \in 1..Len(sq) |-> [rec |-> sq[i].rec, stamp |-> sq[i].stamp]]
  Without(sq, x) == SelectSeq(sq, LAMBDA y : y # x)
  Safe == \A p \in Readers : live[p] => \A r \in snap[p] : ~freed[Obj[r]]
  NoDouble == (\A r \in Recs : released[r] <= 1) /\ \A o \in Objs : cnt[o] >= 0
}

procedure Drain(force)
  variables todo = <<>>, slots = <<>>, rel = <<>>, cur = [rec |-> 0, stamp |-> 0], hadAgain = 0;
{
DFast:      \* L1080: if (!force && !tl_py_drain_lists_nonempty(ctx)) return 0;
  if (~force /\ retired = <<>>) { return; };
DTas1:      \* L440 tl_py_begin_drain: test_and_set(drain_guard, acquire)
  if (guard) {
DStore:     \* L442 store(drain_again, 1, seq_cst); the pre-fix code returned 0 here
    if (Variant = "prefix") { return; } else { again := 1; };
DTas2:      \* L443 return !test_and_set(drain_guard, seq_cst)
    if (Variant = "no_retry" \/ guard) { return; } else { guard := TRUE; };
  } else { guard := TRUE; };
DClaim:     \* L888-923 tl_py_drain_pass: leftovers (empty), then todo = exchange(retired_head, NULL)
  if (force) {   \* L899-915: the retired stack and every pin's blocked list
    todo := IF Variant = "force_noretired" THEN blocked["R1"] \o blocked["R2"] ELSE retired \o blocked["R1"] \o blocked["R2"];
    blocked := [p \in Readers |-> <<>>];
  } else { todo := retired; };
  retired := <<>>;
DIns:       \* L975-979 insert epochs, one live_lock hold (0 = no entry)
  slots := [i \in 1..Len(todo) |-> [rec |-> todo[i].rec, stamp |-> todo[i].stamp,
                                     ins |-> IF cnt[Obj[todo[i].rec]] > 0 THEN insEp[Obj[todo[i].rec]] ELSE 0]];
DGate:      \* L993-1015 under pin_lock: youngest live pin with stamp <= node.stamp blocks if stamp > ins
  if (force) { rel := Strip(slots); } else {
    blocked := [p \in Readers |-> blocked[p] \o Strip(SelectSeq(slots, LAMBDA n : Blocker(n) = p))];
    rel := Strip(SelectSeq(slots, LAMBDA n : Blocker(n) = NONE));
  };
  todo := <<>>; slots := <<>>;
DRel:       \* L1023-1055 release loop, no lock held
  while (rel # <<>>) {
    cur := Head(rel); rel := Tail(rel);
    \* L1043 tl_py_live_note_drop, L1052 Py_DECREF (the payload's last reference)
    cnt[Obj[cur.rec]] := cnt[Obj[cur.rec]] - 1;
    released[cur.rec] := released[cur.rec] + 1;
    \* the payload dies at its last reference: the engine's are gone and the caller, which keeps one until it has
    \* stored the object for the last time, has stored it in every record that holds it
    if (cnt[Obj[cur.rec]] = 0 /\ \A r \in Recs : Obj[r] = Obj[cur.rec] => inserted[r]) { freed[Obj[cur.rec]] := TRUE; };
    if (Obj[cur.rec] = Obj[SpecialRec] /\ cnt[Obj[cur.rec]] = 0 /\ (\A r \in Recs : Obj[r] = Obj[cur.rec] => inserted[r])
        /\ ~NoSpecial /\ live[SpecialReader]) {
DNestExit:  \* the payload's dealloc closes a reader: L700-728 tl_py_pins_exit_and_maybe_drain, pin_lock part L701-727 (push L717)
      pins := Without(pins, SpecialReader);
      retired := blocked[SpecialReader] \o retired;
      blocked[SpecialReader] := <<>>;
      live[SpecialReader] := FALSE;
DNestFast:  \* its drain (L732): L1080 fast path
      if (retired # <<>>) {
DNestStore: \* L440-443: the guard is ours, so test_and_set fails, drain_again = 1, test_and_set fails again
        if (Variant # "prefix") { again := 1; };
      };
    };
  };
DEnd:       \* L427 tl_py_end_drain (called L1092): clear(drain_guard, seq_cst)
  if (Variant = "xchg_first") {
    hadAgain := again; again := 0;
DEnd2:
    guard := FALSE;
    if ((force \/ Unlimited) /\ hadAgain = 1) { goto DReTas1; } else { return; };
  } else {
    guard := FALSE;
  };
DXchg:      \* L1093-1094: (force || limit == 0) && exchange(drain_again, 0, seq_cst)
  if (Variant # "prefix" /\ (force \/ Unlimited) /\ again = 1) { again := 0; } else { return; };
DReTas1:    \* L1095 && tl_py_begin_drain(ctx): L440
  if (guard) {
DReStore:   \* L442
    again := 1;
DReTas2:    \* L443
    if (Variant = "no_retry" \/ guard) { return; } else { guard := TRUE; goto DClaim; };
  } else { guard := TRUE; goto DClaim; };
}

process (W = "W")
  variables wi = 1;
{
WIns:       \* a write: prenote + engine insert in one core_lock hold (py_timelog.c:1137-1171 tl_py_prenote_and_lock, the epoch and the note :1149, the insert in the same hold :2523-2528; F-152)
  while (wi <= Cardinality(Recs)) {
    if (wi \notin PreIns) {
      await core = "free";
      insEp[Obj[wi]] := IF cnt[Obj[wi]] = 0 \/ Variant = "newest_ins" THEN epoch ELSE insEp[Obj[wi]];   \* seeded: newest
      cnt[Obj[wi]] := cnt[Obj[wi]] + 1; pub[wi] := TRUE; inserted[wi] := TRUE;
    };
    wi := wi + 1;
  };
}

process (K = "K")
  variables ki = 1, kst = 0;
{
KUnpub:     \* the engine publishes the removal (compaction or a tombstone's flush)
  while (ki <= Cardinality(Recs)) {
    await inserted[ki];
    pub[ki] := FALSE;
KStamp:     \* L794 on_drop: stamp = load(pin_epoch, seq_cst)
    kst := epoch;
KPush:      \* L797 tl_py_retired_push (CAS acq_rel)
    retired := <<[rec |-> ki, stamp |-> kst]>> \o retired;
    ki := ki + 1;
  };
KDrain:     \* the flush() caller drains after its call (py_timelog.c:1216-1225); the worker never does
  if (~WorkerK) { call Drain(FALSE); };
}

process (R \in Readers)
{
PEnter:     \* L664-691 tl_py_pins_enter under core_lock and pin_lock
  await core = "free";
  core := self; epoch := epoch + 1; stamp[self] := epoch;   \* PlusCal: sees the new epoch, as fetch_add + 1 does
  pins := Append(pins, self); live[self] := TRUE;
PSnap:      \* tl_snapshot_acquire in the same core_lock hold (py_timelog.c:1328-1332)
  snap[self] := {r \in Recs : pub[r]}; core := "free";
  if (self = SpecialReader /\ ~NoSpecial) { goto Done; };
PExit:      \* L700-728 tl_py_pins_exit_and_maybe_drain, pin_lock part L701-727 (push L717)
  pins := Without(pins, self);
  retired := blocked[self] \o retired; blocked[self] := <<>>;
  live[self] := FALSE;
PDrain:     \* L731-733
  call Drain(FALSE);
}

process (D \in Drainers)
{
DCall:      \* another thread's write or read drains (py_timelog.c:2553 after a write, :1179-1186 tl_py_drain_owned)
  call Drain(FALSE);
}

process (C = "C")
{
CWait:      \* the context's last reference: every other user is gone, no pin is open
  if (Force) {
    await \A q \in Readers \cup Drainers \cup {"W", "K"} : pc[q] = "Done";
    if (pins = <<>>) {   \* L591: a pin holds a context reference, so the last decref sees pins 0
CForce:     \* L593 tl_py_drain_retired(ctx, 1)
      call Drain(TRUE);
    };
  };
}
} *)
\* BEGIN TRANSLATION
CONSTANT defaultInitValue
VARIABLES epoch, core, pub, inserted, insEp, cnt, freed, released, retired, 
          pins, stamp, snap, live, blocked, guard, again, pc, stack

(* define statement *)
YoungestLE(s) == LET c == {i \in 1..Len(pins) : stamp[pins[i]] <= s}
                 IN IF c = {} THEN NONE ELSE pins[CHOOSE i \in c : \A j \in c : j <= i]
OldestLE(s) == LET c == {i \in 1..Len(pins) : stamp[pins[i]] <= s}
               IN IF c = {} THEN NONE ELSE pins[CHOOSE i \in c : \A j \in c : j >= i]
Blocker(n) == LET p == IF Variant = "oldest" THEN OldestLE(n.stamp) ELSE YoungestLE(n.stamp)
              IN IF p # NONE /\ stamp[p] > n.ins THEN p ELSE NONE
Strip(sq) == [i \in 1..Len(sq) |-> [rec |-> sq[i].rec, stamp |-> sq[i].stamp]]
Without(sq, x) == SelectSeq(sq, LAMBDA y : y # x)
Safe == \A p \in Readers : live[p] => \A r \in snap[p] : ~freed[Obj[r]]
NoDouble == (\A r \in Recs : released[r] <= 1) /\ \A o \in Objs : cnt[o] >= 0

VARIABLES force, todo, slots, rel, cur, hadAgain, wi, ki, kst

vars == << epoch, core, pub, inserted, insEp, cnt, freed, released, retired, 
           pins, stamp, snap, live, blocked, guard, again, pc, stack, force, 
           todo, slots, rel, cur, hadAgain, wi, ki, kst >>

ProcSet == {"W"} \cup {"K"} \cup (Readers) \cup (Drainers) \cup {"C"}

Init == (* Global variables *)
        /\ epoch = 0
        /\ core = "free"
        /\ pub = [r \in Recs |-> r \in PreIns]
        /\ inserted = [r \in Recs |-> r \in PreIns]
        /\ insEp = [o \in Objs |-> 0]
        /\ cnt = [o \in Objs |-> Cardinality({r \in PreIns : Obj[r] = o})]
        /\ freed = [o \in Objs |-> FALSE]
        /\ released = [r \in Recs |-> 0]
        /\ retired = <<>>
        /\ pins = <<>>
        /\ stamp = [p \in Readers |-> 0]
        /\ snap = [p \in Readers |-> {}]
        /\ live = [p \in Readers |-> FALSE]
        /\ blocked = [p \in Readers |-> <<>>]
        /\ guard = FALSE
        /\ again = 0
        (* Procedure Drain *)
        /\ force = [ self \in ProcSet |-> defaultInitValue]
        /\ todo = [ self \in ProcSet |-> <<>>]
        /\ slots = [ self \in ProcSet |-> <<>>]
        /\ rel = [ self \in ProcSet |-> <<>>]
        /\ cur = [ self \in ProcSet |-> [rec |-> 0, stamp |-> 0]]
        /\ hadAgain = [ self \in ProcSet |-> 0]
        (* Process W *)
        /\ wi = 1
        (* Process K *)
        /\ ki = 1
        /\ kst = 0
        /\ stack = [self \in ProcSet |-> << >>]
        /\ pc = [self \in ProcSet |-> CASE self = "W" -> "WIns"
                                        [] self = "K" -> "KUnpub"
                                        [] self \in Readers -> "PEnter"
                                        [] self \in Drainers -> "DCall"
                                        [] self = "C" -> "CWait"]

DFast(self) == /\ pc[self] = "DFast"
               /\ IF ~force[self] /\ retired = <<>>
                     THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                          /\ todo' = [todo EXCEPT ![self] = Head(stack[self]).todo]
                          /\ slots' = [slots EXCEPT ![self] = Head(stack[self]).slots]
                          /\ rel' = [rel EXCEPT ![self] = Head(stack[self]).rel]
                          /\ cur' = [cur EXCEPT ![self] = Head(stack[self]).cur]
                          /\ hadAgain' = [hadAgain EXCEPT ![self] = Head(stack[self]).hadAgain]
                          /\ force' = [force EXCEPT ![self] = Head(stack[self]).force]
                          /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                     ELSE /\ pc' = [pc EXCEPT ![self] = "DTas1"]
                          /\ UNCHANGED << stack, force, todo, slots, rel, cur, 
                                          hadAgain >>
               /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                               released, retired, pins, stamp, snap, live, 
                               blocked, guard, again, wi, ki, kst >>

DTas1(self) == /\ pc[self] = "DTas1"
               /\ IF guard
                     THEN /\ pc' = [pc EXCEPT ![self] = "DStore"]
                          /\ guard' = guard
                     ELSE /\ guard' = TRUE
                          /\ pc' = [pc EXCEPT ![self] = "DClaim"]
               /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                               released, retired, pins, stamp, snap, live, 
                               blocked, again, stack, force, todo, slots, rel, 
                               cur, hadAgain, wi, ki, kst >>

DStore(self) == /\ pc[self] = "DStore"
                /\ IF Variant = "prefix"
                      THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                           /\ todo' = [todo EXCEPT ![self] = Head(stack[self]).todo]
                           /\ slots' = [slots EXCEPT ![self] = Head(stack[self]).slots]
                           /\ rel' = [rel EXCEPT ![self] = Head(stack[self]).rel]
                           /\ cur' = [cur EXCEPT ![self] = Head(stack[self]).cur]
                           /\ hadAgain' = [hadAgain EXCEPT ![self] = Head(stack[self]).hadAgain]
                           /\ force' = [force EXCEPT ![self] = Head(stack[self]).force]
                           /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                           /\ again' = again
                      ELSE /\ again' = 1
                           /\ pc' = [pc EXCEPT ![self] = "DTas2"]
                           /\ UNCHANGED << stack, force, todo, slots, rel, cur, 
                                           hadAgain >>
                /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                                released, retired, pins, stamp, snap, live, 
                                blocked, guard, wi, ki, kst >>

DTas2(self) == /\ pc[self] = "DTas2"
               /\ IF Variant = "no_retry" \/ guard
                     THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                          /\ todo' = [todo EXCEPT ![self] = Head(stack[self]).todo]
                          /\ slots' = [slots EXCEPT ![self] = Head(stack[self]).slots]
                          /\ rel' = [rel EXCEPT ![self] = Head(stack[self]).rel]
                          /\ cur' = [cur EXCEPT ![self] = Head(stack[self]).cur]
                          /\ hadAgain' = [hadAgain EXCEPT ![self] = Head(stack[self]).hadAgain]
                          /\ force' = [force EXCEPT ![self] = Head(stack[self]).force]
                          /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                          /\ guard' = guard
                     ELSE /\ guard' = TRUE
                          /\ pc' = [pc EXCEPT ![self] = "DClaim"]
                          /\ UNCHANGED << stack, force, todo, slots, rel, cur, 
                                          hadAgain >>
               /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                               released, retired, pins, stamp, snap, live, 
                               blocked, again, wi, ki, kst >>

DClaim(self) == /\ pc[self] = "DClaim"
                /\ IF force[self]
                      THEN /\ todo' = [todo EXCEPT ![self] = IF Variant = "force_noretired" THEN blocked["R1"] \o blocked["R2"] ELSE retired \o blocked["R1"] \o blocked["R2"]]
                           /\ blocked' = [p \in Readers |-> <<>>]
                      ELSE /\ todo' = [todo EXCEPT ![self] = retired]
                           /\ UNCHANGED blocked
                /\ retired' = <<>>
                /\ pc' = [pc EXCEPT ![self] = "DIns"]
                /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                                released, pins, stamp, snap, live, guard, 
                                again, stack, force, slots, rel, cur, hadAgain, 
                                wi, ki, kst >>

DIns(self) == /\ pc[self] = "DIns"
              /\ slots' = [slots EXCEPT ![self] = [i \in 1..Len(todo[self]) |-> [rec |-> todo[self][i].rec, stamp |-> todo[self][i].stamp,
                                                                                  ins |-> IF cnt[Obj[todo[self][i].rec]] > 0 THEN insEp[Obj[todo[self][i].rec]] ELSE 0]]]
              /\ pc' = [pc EXCEPT ![self] = "DGate"]
              /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                              released, retired, pins, stamp, snap, live, 
                              blocked, guard, again, stack, force, todo, rel, 
                              cur, hadAgain, wi, ki, kst >>

DGate(self) == /\ pc[self] = "DGate"
               /\ IF force[self]
                     THEN /\ rel' = [rel EXCEPT ![self] = Strip(slots[self])]
                          /\ UNCHANGED blocked
                     ELSE /\ blocked' = [p \in Readers |-> blocked[p] \o Strip(SelectSeq(slots[self], LAMBDA n : Blocker(n) = p))]
                          /\ rel' = [rel EXCEPT ![self] = Strip(SelectSeq(slots[self], LAMBDA n : Blocker(n) = NONE))]
               /\ todo' = [todo EXCEPT ![self] = <<>>]
               /\ slots' = [slots EXCEPT ![self] = <<>>]
               /\ pc' = [pc EXCEPT ![self] = "DRel"]
               /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                               released, retired, pins, stamp, snap, live, 
                               guard, again, stack, force, cur, hadAgain, wi, 
                               ki, kst >>

DRel(self) == /\ pc[self] = "DRel"
              /\ IF rel[self] # <<>>
                    THEN /\ cur' = [cur EXCEPT ![self] = Head(rel[self])]
                         /\ rel' = [rel EXCEPT ![self] = Tail(rel[self])]
                         /\ cnt' = [cnt EXCEPT ![Obj[cur'[self].rec]] = cnt[Obj[cur'[self].rec]] - 1]
                         /\ released' = [released EXCEPT ![cur'[self].rec] = released[cur'[self].rec] + 1]
                         /\ IF cnt'[Obj[cur'[self].rec]] = 0 /\ \A r \in Recs : Obj[r] = Obj[cur'[self].rec] => inserted[r]
                               THEN /\ freed' = [freed EXCEPT ![Obj[cur'[self].rec]] = TRUE]
                               ELSE /\ TRUE
                                    /\ freed' = freed
                         /\ IF Obj[cur'[self].rec] = Obj[SpecialRec] /\ cnt'[Obj[cur'[self].rec]] = 0 /\ (\A r \in Recs : Obj[r] = Obj[cur'[self].rec] => inserted[r])
                               /\ ~NoSpecial /\ live[SpecialReader]
                               THEN /\ pc' = [pc EXCEPT ![self] = "DNestExit"]
                               ELSE /\ pc' = [pc EXCEPT ![self] = "DRel"]
                    ELSE /\ pc' = [pc EXCEPT ![self] = "DEnd"]
                         /\ UNCHANGED << cnt, freed, released, rel, cur >>
              /\ UNCHANGED << epoch, core, pub, inserted, insEp, retired, pins, 
                              stamp, snap, live, blocked, guard, again, stack, 
                              force, todo, slots, hadAgain, wi, ki, kst >>

DNestExit(self) == /\ pc[self] = "DNestExit"
                   /\ pins' = Without(pins, SpecialReader)
                   /\ retired' = blocked[SpecialReader] \o retired
                   /\ blocked' = [blocked EXCEPT ![SpecialReader] = <<>>]
                   /\ live' = [live EXCEPT ![SpecialReader] = FALSE]
                   /\ pc' = [pc EXCEPT ![self] = "DNestFast"]
                   /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, 
                                   freed, released, stamp, snap, guard, again, 
                                   stack, force, todo, slots, rel, cur, 
                                   hadAgain, wi, ki, kst >>

DNestFast(self) == /\ pc[self] = "DNestFast"
                   /\ IF retired # <<>>
                         THEN /\ pc' = [pc EXCEPT ![self] = "DNestStore"]
                         ELSE /\ pc' = [pc EXCEPT ![self] = "DRel"]
                   /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, 
                                   freed, released, retired, pins, stamp, snap, 
                                   live, blocked, guard, again, stack, force, 
                                   todo, slots, rel, cur, hadAgain, wi, ki, 
                                   kst >>

DNestStore(self) == /\ pc[self] = "DNestStore"
                    /\ IF Variant # "prefix"
                          THEN /\ again' = 1
                          ELSE /\ TRUE
                               /\ again' = again
                    /\ pc' = [pc EXCEPT ![self] = "DRel"]
                    /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, 
                                    freed, released, retired, pins, stamp, 
                                    snap, live, blocked, guard, stack, force, 
                                    todo, slots, rel, cur, hadAgain, wi, ki, 
                                    kst >>

DEnd(self) == /\ pc[self] = "DEnd"
              /\ IF Variant = "xchg_first"
                    THEN /\ hadAgain' = [hadAgain EXCEPT ![self] = again]
                         /\ again' = 0
                         /\ pc' = [pc EXCEPT ![self] = "DEnd2"]
                         /\ guard' = guard
                    ELSE /\ guard' = FALSE
                         /\ pc' = [pc EXCEPT ![self] = "DXchg"]
                         /\ UNCHANGED << again, hadAgain >>
              /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                              released, retired, pins, stamp, snap, live, 
                              blocked, stack, force, todo, slots, rel, cur, wi, 
                              ki, kst >>

DEnd2(self) == /\ pc[self] = "DEnd2"
               /\ guard' = FALSE
               /\ IF (force[self] \/ Unlimited) /\ hadAgain[self] = 1
                     THEN /\ pc' = [pc EXCEPT ![self] = "DReTas1"]
                          /\ UNCHANGED << stack, force, todo, slots, rel, cur, 
                                          hadAgain >>
                     ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                          /\ todo' = [todo EXCEPT ![self] = Head(stack[self]).todo]
                          /\ slots' = [slots EXCEPT ![self] = Head(stack[self]).slots]
                          /\ rel' = [rel EXCEPT ![self] = Head(stack[self]).rel]
                          /\ cur' = [cur EXCEPT ![self] = Head(stack[self]).cur]
                          /\ hadAgain' = [hadAgain EXCEPT ![self] = Head(stack[self]).hadAgain]
                          /\ force' = [force EXCEPT ![self] = Head(stack[self]).force]
                          /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
               /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                               released, retired, pins, stamp, snap, live, 
                               blocked, again, wi, ki, kst >>

DXchg(self) == /\ pc[self] = "DXchg"
               /\ IF Variant # "prefix" /\ (force[self] \/ Unlimited) /\ again = 1
                     THEN /\ again' = 0
                          /\ pc' = [pc EXCEPT ![self] = "DReTas1"]
                          /\ UNCHANGED << stack, force, todo, slots, rel, cur, 
                                          hadAgain >>
                     ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                          /\ todo' = [todo EXCEPT ![self] = Head(stack[self]).todo]
                          /\ slots' = [slots EXCEPT ![self] = Head(stack[self]).slots]
                          /\ rel' = [rel EXCEPT ![self] = Head(stack[self]).rel]
                          /\ cur' = [cur EXCEPT ![self] = Head(stack[self]).cur]
                          /\ hadAgain' = [hadAgain EXCEPT ![self] = Head(stack[self]).hadAgain]
                          /\ force' = [force EXCEPT ![self] = Head(stack[self]).force]
                          /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                          /\ again' = again
               /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                               released, retired, pins, stamp, snap, live, 
                               blocked, guard, wi, ki, kst >>

DReTas1(self) == /\ pc[self] = "DReTas1"
                 /\ IF guard
                       THEN /\ pc' = [pc EXCEPT ![self] = "DReStore"]
                            /\ guard' = guard
                       ELSE /\ guard' = TRUE
                            /\ pc' = [pc EXCEPT ![self] = "DClaim"]
                 /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                                 released, retired, pins, stamp, snap, live, 
                                 blocked, again, stack, force, todo, slots, 
                                 rel, cur, hadAgain, wi, ki, kst >>

DReStore(self) == /\ pc[self] = "DReStore"
                  /\ again' = 1
                  /\ pc' = [pc EXCEPT ![self] = "DReTas2"]
                  /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, 
                                  freed, released, retired, pins, stamp, snap, 
                                  live, blocked, guard, stack, force, todo, 
                                  slots, rel, cur, hadAgain, wi, ki, kst >>

DReTas2(self) == /\ pc[self] = "DReTas2"
                 /\ IF Variant = "no_retry" \/ guard
                       THEN /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                            /\ todo' = [todo EXCEPT ![self] = Head(stack[self]).todo]
                            /\ slots' = [slots EXCEPT ![self] = Head(stack[self]).slots]
                            /\ rel' = [rel EXCEPT ![self] = Head(stack[self]).rel]
                            /\ cur' = [cur EXCEPT ![self] = Head(stack[self]).cur]
                            /\ hadAgain' = [hadAgain EXCEPT ![self] = Head(stack[self]).hadAgain]
                            /\ force' = [force EXCEPT ![self] = Head(stack[self]).force]
                            /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                            /\ guard' = guard
                       ELSE /\ guard' = TRUE
                            /\ pc' = [pc EXCEPT ![self] = "DClaim"]
                            /\ UNCHANGED << stack, force, todo, slots, rel, 
                                            cur, hadAgain >>
                 /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                                 released, retired, pins, stamp, snap, live, 
                                 blocked, again, wi, ki, kst >>

Drain(self) == DFast(self) \/ DTas1(self) \/ DStore(self) \/ DTas2(self)
                  \/ DClaim(self) \/ DIns(self) \/ DGate(self)
                  \/ DRel(self) \/ DNestExit(self) \/ DNestFast(self)
                  \/ DNestStore(self) \/ DEnd(self) \/ DEnd2(self)
                  \/ DXchg(self) \/ DReTas1(self) \/ DReStore(self)
                  \/ DReTas2(self)

WIns == /\ pc["W"] = "WIns"
        /\ IF wi <= Cardinality(Recs)
              THEN /\ IF wi \notin PreIns
                         THEN /\ core = "free"
                              /\ insEp' = [insEp EXCEPT ![Obj[wi]] = IF cnt[Obj[wi]] = 0 \/ Variant = "newest_ins" THEN epoch ELSE insEp[Obj[wi]]]
                              /\ cnt' = [cnt EXCEPT ![Obj[wi]] = cnt[Obj[wi]] + 1]
                              /\ pub' = [pub EXCEPT ![wi] = TRUE]
                              /\ inserted' = [inserted EXCEPT ![wi] = TRUE]
                         ELSE /\ TRUE
                              /\ UNCHANGED << pub, inserted, insEp, cnt >>
                   /\ wi' = wi + 1
                   /\ pc' = [pc EXCEPT !["W"] = "WIns"]
              ELSE /\ pc' = [pc EXCEPT !["W"] = "Done"]
                   /\ UNCHANGED << pub, inserted, insEp, cnt, wi >>
        /\ UNCHANGED << epoch, core, freed, released, retired, pins, stamp, 
                        snap, live, blocked, guard, again, stack, force, todo, 
                        slots, rel, cur, hadAgain, ki, kst >>

W == WIns

KUnpub == /\ pc["K"] = "KUnpub"
          /\ IF ki <= Cardinality(Recs)
                THEN /\ inserted[ki]
                     /\ pub' = [pub EXCEPT ![ki] = FALSE]
                     /\ pc' = [pc EXCEPT !["K"] = "KStamp"]
                ELSE /\ pc' = [pc EXCEPT !["K"] = "KDrain"]
                     /\ pub' = pub
          /\ UNCHANGED << epoch, core, inserted, insEp, cnt, freed, released, 
                          retired, pins, stamp, snap, live, blocked, guard, 
                          again, stack, force, todo, slots, rel, cur, hadAgain, 
                          wi, ki, kst >>

KStamp == /\ pc["K"] = "KStamp"
          /\ kst' = epoch
          /\ pc' = [pc EXCEPT !["K"] = "KPush"]
          /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                          released, retired, pins, stamp, snap, live, blocked, 
                          guard, again, stack, force, todo, slots, rel, cur, 
                          hadAgain, wi, ki >>

KPush == /\ pc["K"] = "KPush"
         /\ retired' = <<[rec |-> ki, stamp |-> kst]>> \o retired
         /\ ki' = ki + 1
         /\ pc' = [pc EXCEPT !["K"] = "KUnpub"]
         /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                         released, pins, stamp, snap, live, blocked, guard, 
                         again, stack, force, todo, slots, rel, cur, hadAgain, 
                         wi, kst >>

KDrain == /\ pc["K"] = "KDrain"
          /\ IF ~WorkerK
                THEN /\ /\ force' = [force EXCEPT !["K"] = FALSE]
                        /\ stack' = [stack EXCEPT !["K"] = << [ procedure |->  "Drain",
                                                                pc        |->  "Done",
                                                                todo      |->  todo["K"],
                                                                slots     |->  slots["K"],
                                                                rel       |->  rel["K"],
                                                                cur       |->  cur["K"],
                                                                hadAgain  |->  hadAgain["K"],
                                                                force     |->  force["K"] ] >>
                                                            \o stack["K"]]
                     /\ todo' = [todo EXCEPT !["K"] = <<>>]
                     /\ slots' = [slots EXCEPT !["K"] = <<>>]
                     /\ rel' = [rel EXCEPT !["K"] = <<>>]
                     /\ cur' = [cur EXCEPT !["K"] = [rec |-> 0, stamp |-> 0]]
                     /\ hadAgain' = [hadAgain EXCEPT !["K"] = 0]
                     /\ pc' = [pc EXCEPT !["K"] = "DFast"]
                ELSE /\ pc' = [pc EXCEPT !["K"] = "Done"]
                     /\ UNCHANGED << stack, force, todo, slots, rel, cur, 
                                     hadAgain >>
          /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                          released, retired, pins, stamp, snap, live, blocked, 
                          guard, again, wi, ki, kst >>

K == KUnpub \/ KStamp \/ KPush \/ KDrain

PEnter(self) == /\ pc[self] = "PEnter"
                /\ core = "free"
                /\ core' = self
                /\ epoch' = epoch + 1
                /\ stamp' = [stamp EXCEPT ![self] = epoch']
                /\ pins' = Append(pins, self)
                /\ live' = [live EXCEPT ![self] = TRUE]
                /\ pc' = [pc EXCEPT ![self] = "PSnap"]
                /\ UNCHANGED << pub, inserted, insEp, cnt, freed, released, 
                                retired, snap, blocked, guard, again, stack, 
                                force, todo, slots, rel, cur, hadAgain, wi, ki, 
                                kst >>

PSnap(self) == /\ pc[self] = "PSnap"
               /\ snap' = [snap EXCEPT ![self] = {r \in Recs : pub[r]}]
               /\ core' = "free"
               /\ IF self = SpecialReader /\ ~NoSpecial
                     THEN /\ pc' = [pc EXCEPT ![self] = "Done"]
                     ELSE /\ pc' = [pc EXCEPT ![self] = "PExit"]
               /\ UNCHANGED << epoch, pub, inserted, insEp, cnt, freed, 
                               released, retired, pins, stamp, live, blocked, 
                               guard, again, stack, force, todo, slots, rel, 
                               cur, hadAgain, wi, ki, kst >>

PExit(self) == /\ pc[self] = "PExit"
               /\ pins' = Without(pins, self)
               /\ retired' = blocked[self] \o retired
               /\ blocked' = [blocked EXCEPT ![self] = <<>>]
               /\ live' = [live EXCEPT ![self] = FALSE]
               /\ pc' = [pc EXCEPT ![self] = "PDrain"]
               /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                               released, stamp, snap, guard, again, stack, 
                               force, todo, slots, rel, cur, hadAgain, wi, ki, 
                               kst >>

PDrain(self) == /\ pc[self] = "PDrain"
                /\ /\ force' = [force EXCEPT ![self] = FALSE]
                   /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Drain",
                                                            pc        |->  "Done",
                                                            todo      |->  todo[self],
                                                            slots     |->  slots[self],
                                                            rel       |->  rel[self],
                                                            cur       |->  cur[self],
                                                            hadAgain  |->  hadAgain[self],
                                                            force     |->  force[self] ] >>
                                                        \o stack[self]]
                /\ todo' = [todo EXCEPT ![self] = <<>>]
                /\ slots' = [slots EXCEPT ![self] = <<>>]
                /\ rel' = [rel EXCEPT ![self] = <<>>]
                /\ cur' = [cur EXCEPT ![self] = [rec |-> 0, stamp |-> 0]]
                /\ hadAgain' = [hadAgain EXCEPT ![self] = 0]
                /\ pc' = [pc EXCEPT ![self] = "DFast"]
                /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                                released, retired, pins, stamp, snap, live, 
                                blocked, guard, again, wi, ki, kst >>

R(self) == PEnter(self) \/ PSnap(self) \/ PExit(self) \/ PDrain(self)

DCall(self) == /\ pc[self] = "DCall"
               /\ /\ force' = [force EXCEPT ![self] = FALSE]
                  /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Drain",
                                                           pc        |->  "Done",
                                                           todo      |->  todo[self],
                                                           slots     |->  slots[self],
                                                           rel       |->  rel[self],
                                                           cur       |->  cur[self],
                                                           hadAgain  |->  hadAgain[self],
                                                           force     |->  force[self] ] >>
                                                       \o stack[self]]
               /\ todo' = [todo EXCEPT ![self] = <<>>]
               /\ slots' = [slots EXCEPT ![self] = <<>>]
               /\ rel' = [rel EXCEPT ![self] = <<>>]
               /\ cur' = [cur EXCEPT ![self] = [rec |-> 0, stamp |-> 0]]
               /\ hadAgain' = [hadAgain EXCEPT ![self] = 0]
               /\ pc' = [pc EXCEPT ![self] = "DFast"]
               /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                               released, retired, pins, stamp, snap, live, 
                               blocked, guard, again, wi, ki, kst >>

D(self) == DCall(self)

CWait == /\ pc["C"] = "CWait"
         /\ IF Force
               THEN /\ \A q \in Readers \cup Drainers \cup {"W", "K"} : pc[q] = "Done"
                    /\ IF pins = <<>>
                          THEN /\ pc' = [pc EXCEPT !["C"] = "CForce"]
                          ELSE /\ pc' = [pc EXCEPT !["C"] = "Done"]
               ELSE /\ pc' = [pc EXCEPT !["C"] = "Done"]
         /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                         released, retired, pins, stamp, snap, live, blocked, 
                         guard, again, stack, force, todo, slots, rel, cur, 
                         hadAgain, wi, ki, kst >>

CForce == /\ pc["C"] = "CForce"
          /\ /\ force' = [force EXCEPT !["C"] = TRUE]
             /\ stack' = [stack EXCEPT !["C"] = << [ procedure |->  "Drain",
                                                     pc        |->  "Done",
                                                     todo      |->  todo["C"],
                                                     slots     |->  slots["C"],
                                                     rel       |->  rel["C"],
                                                     cur       |->  cur["C"],
                                                     hadAgain  |->  hadAgain["C"],
                                                     force     |->  force["C"] ] >>
                                                 \o stack["C"]]
          /\ todo' = [todo EXCEPT !["C"] = <<>>]
          /\ slots' = [slots EXCEPT !["C"] = <<>>]
          /\ rel' = [rel EXCEPT !["C"] = <<>>]
          /\ cur' = [cur EXCEPT !["C"] = [rec |-> 0, stamp |-> 0]]
          /\ hadAgain' = [hadAgain EXCEPT !["C"] = 0]
          /\ pc' = [pc EXCEPT !["C"] = "DFast"]
          /\ UNCHANGED << epoch, core, pub, inserted, insEp, cnt, freed, 
                          released, retired, pins, stamp, snap, live, blocked, 
                          guard, again, wi, ki, kst >>

C == CWait \/ CForce

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == W \/ K \/ C
           \/ (\E self \in ProcSet: Drain(self))
           \/ (\E self \in Readers: R(self))
           \/ (\E self \in Drainers: D(self))
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION

AllDone == \A q \in ProcSet : pc[q] = "Done"
NoStrand == AllDone => retired = <<>>
ObjSep == [r \in Recs |-> r]                                  \* each record its own payload (Drain2)
ObjOne == [r \in Recs |-> 1]                                  \* one payload object stored in every record
ObjSpecialOwn == [r \in Recs |-> IF r = SpecialRec THEN 0 ELSE 1]   \* the others share one object
ForceClean == (Force /\ AllDone /\ pins = <<>>) => (\A o \in Objs : freed[o]) /\ \A p \in Readers : blocked[p] = <<>>
=============================================================================
