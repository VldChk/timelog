------------------------------- MODULE DrainGate -------------------------------
(***************************************************************************)
(* The payload drain gate and the first-insert epoch, mapped at 5476c3e;  *)
(* the line numbers name 6ce7dbb, where the cited lines are unchanged    *)
(* (F-152, F-170, F-171, F-252), bindings/cpython/src/py_handle.c:        *)
(*   pins_enter :718-745 (stamp = ++pin_epoch :733-734, seq_cst, under    *)
(*     pin_lock), called with core_lock held, the snapshot taken in the   *)
(*     same hold (py_timelog.c:1318-1332, py_span_iter.c:141-176)           *)
(*   writers: ins = pin_epoch sampled in the core_lock hold of the insert *)
(*     and registered in the live table (tl_py_prenote_and_lock,          *)
(*     py_timelog.c:1137-1171, :1149); a batch of more than 4,096 samples    *)
(*     and registers before it takes core_lock (F-211, :1086-1135)          *)
(*   live table: one entry per payload, epoch = the oldest live insert    *)
(*     (tl_py_live_insert_locked py_handle.c:1167-1190, :1175-1176),      *)
(*     dropped at count 0 (tl_py_live_drop_locked :1192-1214)             *)
(*   on_drop py_handle.c:824-855: after the engine's publish, node.stamp  *)
(*     = pin_epoch :848, push :851                                        *)
(*   drain py_handle.c:1126-1151: guard tl_py_begin_drain :491-499; pass *)
(*     :942-1124: claim (exchange) :974-977; per chunk: the epochs under  *)
(*     live_lock :1029-1033, the gate under pin_lock :1050-1069: the         *)
(*     youngest live pin with stamp <= node.stamp blocks the node if its  *)
(*     stamp > ins; then release :1074-1109: note_drop + Py_DECREF, no    *)
(*     lock; end_drain :478-482 at :1146, then drain_again :1147-1149     *)
(*     (F-252)                                                            *)
(*   pins_exit py_handle.c:747-788: unlink, hand the blocked list back    *)
(*     :771, then a drain :784-787                                        *)
(* BUG: "none" | "ins_after_unlock" (the insert epoch sampled after the   *)
(*   core_lock hold) | "split_pin" (stamp and snapshot in two holds) |    *)
(*   "stamp_before_publish" (on_drop stamps before the removal publishes) *)
(*   | "lt_not_le" (the gate takes pins with stamp < node.stamp) |        *)
(*   "epoch_newest" (the entry keeps the newest insert epoch)             *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS NRec, NRd, LARGE, BUG, WDRAIN   \* WDRAIN: the writer drains after each write (E stands for any later call)

Recs == 1..NRec
\* the last record holds payload Y, all others the shared payload X
Pay == [r \in Recs |-> IF r = NRec THEN "Y" ELSE "X"]
Payloads == {Pay[r] : r \in Recs}
Rd == 1..NRd
RD == <<"R1", "R2", "R3">>
Drainers == {"W", "E"} \cup {RD[i] : i \in Rd}
None == "none"

VARIABLES again, epoch, rst, cnt, eep, nstamp, retired, fromExit,
          todo, slotins, ready, guard,
          pst, pstamp, psnap, pblk,
          core, wpc, wr, rpc, dpc, dret

vars == <<again, epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready,
          guard, pst, pstamp, psnap, pblk, core, wpc, wr, rpc, dpc, dret>>

Init == /\ again = FALSE /\ epoch = 0
        /\ rst = [r \in Recs |-> "new"]
        /\ cnt = [x \in Payloads |-> 0] /\ eep = [x \in Payloads |-> -1]
        /\ nstamp = [r \in Recs |-> 0] /\ retired = {} /\ fromExit = {}
        /\ todo = {} /\ slotins = [r \in Recs |-> 0] /\ ready = {} /\ guard = None
        /\ pst = [i \in Rd |-> "idle"] /\ pstamp = [i \in Rd |-> 0]
        /\ psnap = [i \in Rd |-> {}] /\ pblk = [i \in Rd |-> {}]
        /\ core = None /\ wpc = "w_next" /\ wr = 1
        /\ rpc = [i \in Rd |-> "r_lock"]
        /\ dpc = [d \in Drainers |-> "off"] /\ dret = [d \in Drainers |-> "x"]

Min(a, b) == IF a < b THEN a ELSE b
\* register r's payload: count + 1, the entry's epoch the oldest live insert
Register(r, e) ==
  /\ cnt' = [cnt EXCEPT ![Pay[r]] = @ + 1]
  /\ eep' = [eep EXCEPT ![Pay[r]] = IF @ = -1 \/ BUG = "epoch_newest" THEN e ELSE Min(@, e)]

LivePins == {i \in Rd : pst[i] \in {"stamped", "live"}}
\* published: in the engine; "stamped" exists only with the seeded stamp_before_publish
Visible(r) == rst[r] \in {"vis", "stamped"}

(* ---------------- W: the writer, records in order ---------------- *)
\* small write (py_timelog.c:1137-1171, :2523-2528): core_lock; sample + register (live_lock) :1149; insert; unlock
WLock == /\ wpc = "w_next" /\ wr <= NRec /\ core = None
         /\ IF LARGE THEN wpc' = "w_pre" /\ UNCHANGED core
            ELSE core' = "W" /\ wpc' = IF BUG = "ins_after_unlock" THEN "w_ins" ELSE "w_reg"
         /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready,
                        guard, pst, pstamp, psnap, pblk, wr, rpc, dpc, dret>>
\* F-211 (py_timelog.c:1086-1135): sample :1096 and register :1110 before core_lock :1113
WPre == /\ wpc = "w_pre"
        /\ Register(wr, epoch)
        /\ wpc' = "w_lock2"
        /\ UNCHANGED <<epoch, rst, nstamp, retired, fromExit, todo, slotins, ready, guard,
                       pst, pstamp, psnap, pblk, core, wr, rpc, dpc, dret>>
WLock2 == /\ wpc = "w_lock2" /\ core = None /\ core' = "W" /\ wpc' = "w_ins"
          /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready,
                         guard, pst, pstamp, psnap, pblk, wr, rpc, dpc, dret>>
WReg == /\ wpc = "w_reg"
        /\ Register(wr, epoch)
        /\ wpc' = IF BUG = "ins_after_unlock" THEN "w_drain" ELSE "w_ins"
        /\ UNCHANGED <<epoch, rst, nstamp, retired, fromExit, todo, slotins, ready, guard,
                       pst, pstamp, psnap, pblk, core, wr, rpc, dpc, dret>>
\* tl_append under core_lock :2527, then the unlock :2528
WIns == /\ wpc = "w_ins" /\ core = "W"
        /\ rst' = [rst EXCEPT ![wr] = "vis"] /\ core' = None
        /\ wpc' = IF BUG = "ins_after_unlock" THEN "w_reg" ELSE "w_drain"
        /\ UNCHANGED <<epoch, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready, guard,
                       pst, pstamp, psnap, pblk, wr, rpc, dpc, dret>>
\* the opportunistic drain after the write (py_timelog.c:2553)
WDrain == /\ wpc = "w_drain" /\ dpc["W"] = "off"
          /\ dpc' = [dpc EXCEPT !["W"] = IF WDRAIN THEN "d_guard" ELSE "off"]
          /\ dret' = [dret EXCEPT !["W"] = "w_back"]
          /\ wpc' = "w_wait"
          /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready,
                         guard, pst, pstamp, psnap, pblk, core, wr, rpc>>
WBack == /\ wpc = "w_wait" /\ dpc["W"] = "off"
         /\ wr' = wr + 1 /\ wpc' = IF wr + 1 > NRec THEN "w_done" ELSE "w_next"
         /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready,
                        guard, pst, pstamp, psnap, pblk, core, rpc, dpc, dret>>

(* ---------------- Ri: a reader: enter (stamp + snapshot), exit, drain ---------------- *)
RLock(i) == /\ rpc[i] \in {"r_lock", "r_lock2"} /\ core = None /\ core' = RD[i]
            /\ rpc' = [rpc EXCEPT ![i] = IF @ = "r_lock" THEN "r_stamp" ELSE "r_snap"]
            /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready,
                           guard, pst, pstamp, psnap, pblk, wpc, wr, dpc, dret>>
\* tl_py_pins_enter (py_handle.c:718-745): ++pin_epoch under pin_lock :733-734, the pin joins the list
RStamp(i) == /\ rpc[i] = "r_stamp" /\ core = RD[i]
             /\ epoch' = epoch + 1 /\ pstamp' = [pstamp EXCEPT ![i] = epoch + 1]
             /\ pst' = [pst EXCEPT ![i] = "stamped"]
             /\ IF BUG = "split_pin" THEN core' = None /\ rpc' = [rpc EXCEPT ![i] = "r_lock2"]
                ELSE UNCHANGED core /\ rpc' = [rpc EXCEPT ![i] = "r_snap"]
             /\ UNCHANGED <<rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready, guard,
                            psnap, pblk, wpc, wr, dpc, dret>>
\* tl_snapshot_acquire (writer_mu) in the same core_lock hold (py_timelog.c:1330-1332): what is published now; then unlock
RSnap(i) == /\ rpc[i] = "r_snap" /\ core = RD[i]
            /\ psnap' = [psnap EXCEPT ![i] = {r \in Recs : Visible(r)}]
            /\ pst' = [pst EXCEPT ![i] = "live"] /\ core' = None
            /\ rpc' = [rpc EXCEPT ![i] = "r_live"]
            /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready,
                           guard, pstamp, pblk, wpc, wr, dpc, dret>>
\* pins_exit (py_handle.c:747-788): unlink, hand the blocked list back to the retired stack :771 (pin_lock), then drain :784-787
RExit(i) == /\ rpc[i] = "r_live"
            /\ pst' = [pst EXCEPT ![i] = "gone"] /\ psnap' = [psnap EXCEPT ![i] = {}]
            /\ retired' = retired \cup pblk[i] /\ fromExit' = fromExit \cup pblk[i]
            /\ pblk' = [pblk EXCEPT ![i] = {}]
            /\ dpc' = [dpc EXCEPT ![RD[i]] = "d_guard"] /\ dret' = [dret EXCEPT ![RD[i]] = "r_back"]
            /\ rpc' = [rpc EXCEPT ![i] = "r_wait"]
            /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, todo, slotins, ready, guard, pstamp,
                           core, wpc, wr>>
RBack(i) == /\ rpc[i] = "r_wait" /\ dpc[RD[i]] = "off" /\ rpc' = [rpc EXCEPT ![i] = "r_done"]
            /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready,
                           guard, pst, pstamp, psnap, pblk, core, wpc, wr, dpc, dret>>

(* ---------------- K: the engine removes a record (any thread, no binding lock) ---------------- *)
\* the publish that unlinks r (manifest swap and pop, tl_timelog.c:902-914; compaction swap, tl_compaction.c:1243-1244; a seal, tl_memtable.c:769-808)
Unpub(r) == /\ rst[r] = (IF BUG = "stamp_before_publish" THEN "stamped" ELSE "vis")
            /\ cnt[Pay[r]] > 0     \* registered (the seeded ins_after_unlock registers late)
            /\ rst' = [rst EXCEPT ![r] = IF BUG = "stamp_before_publish" THEN "node" ELSE "unpub"]
            /\ IF BUG = "stamp_before_publish" THEN retired' = retired \cup {r} ELSE UNCHANGED retired
            /\ UNCHANGED <<epoch, cnt, eep, nstamp, fromExit, todo, slotins, ready, guard,
                           pst, pstamp, psnap, pblk, core, wpc, wr, rpc, dpc, dret>>
\* tl_py_on_drop_handle (py_handle.c:824-855): node.stamp = pin_epoch (seq_cst) :848, push :851
OnDrop(r) == /\ rst[r] = (IF BUG = "stamp_before_publish" THEN "vis" ELSE "unpub")
             /\ cnt[Pay[r]] > 0
             /\ nstamp' = [nstamp EXCEPT ![r] = epoch]
             /\ rst' = [rst EXCEPT ![r] = IF BUG = "stamp_before_publish" THEN "stamped" ELSE "node"]
             /\ IF BUG = "stamp_before_publish" THEN UNCHANGED retired ELSE retired' = retired \cup {r}
             /\ UNCHANGED <<epoch, cnt, eep, fromExit, todo, slotins, ready, guard,
                            pst, pstamp, psnap, pblk, core, wpc, wr, rpc, dpc, dret>>

(* ---------------- the drain of drainer d ---------------- *)
\* tl_py_begin_drain :491-499 (F-252): test-and-set; the loser stores drain_again, then tries once more
DGuard(d) == /\ dpc[d] \in {"d_guard", "d_retry"}
             /\ IF guard = None THEN guard' = d /\ dpc' = [dpc EXCEPT ![d] = "d_claim"] /\ UNCHANGED again
                ELSE IF dpc[d] = "d_guard"
                     THEN UNCHANGED guard /\ again' = TRUE /\ dpc' = [dpc EXCEPT ![d] = "d_retry"]
                     ELSE UNCHANGED <<guard, again>> /\ dpc' = [dpc EXCEPT ![d] = "off"]
             /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready,
                            pst, pstamp, psnap, pblk, core, wpc, wr, rpc, dret>>
\* 1. claim (py_handle.c:974-977): exchange the retired stack, once the previous claim is gated
DClaim(d) == /\ dpc[d] = "d_claim"
             /\ IF todo = {} THEN todo' = retired /\ retired' = {} ELSE UNCHANGED <<todo, retired>>
             /\ dpc' = [dpc EXCEPT ![d] = "d_look"]
             /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, fromExit, slotins, ready, guard,
                            pst, pstamp, psnap, pblk, core, wpc, wr, rpc, dret>>
\* 2b. the insert epochs, under live_lock (py_handle.c:1029-1033; 0 without an entry)
DLook(d) == /\ dpc[d] = "d_look"
            /\ slotins' = [r \in Recs |-> IF r \in todo
                             THEN (IF eep[Pay[r]] = -1 THEN 0 ELSE eep[Pay[r]]) ELSE slotins[r]]
            /\ dpc' = [dpc EXCEPT ![d] = "d_gate"]
            /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, ready, guard,
                           pst, pstamp, psnap, pblk, core, wpc, wr, rpc, dret>>
\* 2d. the gate, under pin_lock (py_handle.c:1050-1069)
Cands(s) == {i \in LivePins : IF BUG = "lt_not_le" THEN pstamp[i] < s ELSE pstamp[i] <= s}
Blocker(r) == LET C == Cands(nstamp[r]) IN
              IF C = {} THEN 0
              ELSE LET y == CHOOSE i \in C : \A j \in C : pstamp[j] <= pstamp[i]
                   IN IF pstamp[y] > slotins[r] THEN y ELSE 0
DGate(d) == /\ dpc[d] = "d_gate"
            /\ pblk' = [i \in Rd |-> pblk[i] \cup {r \in todo : Blocker(r) = i}]
            /\ ready' = ready \cup {r \in todo : Blocker(r) = 0}
            /\ todo' = {}
            /\ slotins' = [r \in Recs |-> 0]
            /\ dpc' = [dpc EXCEPT ![d] = "d_rel"]
            /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, guard,
                           pst, pstamp, psnap, core, wpc, wr, rpc, dret>>
\* 3. release one (py_handle.c:1094-1108): tl_py_live_note_drop + Py_DECREF
DRel(d) == /\ dpc[d] = "d_rel"
           /\ IF ready = {}
                THEN /\ dpc' = [dpc EXCEPT ![d] = "d_end"]
                     /\ UNCHANGED <<rst, cnt, eep, ready>>
                ELSE \E r \in ready :
                       /\ ready' = ready \ {r}
                       /\ rst' = [rst EXCEPT ![r] = "rel"]
                       /\ cnt' = [cnt EXCEPT ![Pay[r]] = @ - 1]
                       /\ eep' = [eep EXCEPT ![Pay[r]] = IF cnt[Pay[r]] = 1 THEN -1 ELSE @]
                       /\ UNCHANGED dpc
           /\ UNCHANGED <<epoch, nstamp, retired, fromExit, todo, slotins, guard,
                          pst, pstamp, psnap, pblk, core, wpc, wr, rpc, dret>>
\* tl_py_end_drain :478-482 at :1146; then :1147-1149: exchange drain_again, set -> tl_py_begin_drain again
DEnd(d) == /\ dpc[d] = "d_end" /\ guard' = None /\ dpc' = [dpc EXCEPT ![d] = "d_again"]
           /\ fromExit' = fromExit \ {r \in Recs : rst[r] = "rel"}
           /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, todo, slotins, ready,
                          pst, pstamp, psnap, pblk, core, wpc, wr, rpc, dret>>
DAgain(d) == /\ dpc[d] = "d_again" /\ again' = FALSE
             /\ dpc' = [dpc EXCEPT ![d] = IF again THEN "d_guard" ELSE "off"]
             /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready, guard,
                            pst, pstamp, psnap, pblk, core, wpc, wr, rpc, dret>>
Drain(d) == DAgain(d) \/ DGuard(d) \/ DClaim(d) \/ DLook(d) \/ DGate(d) \/ DRel(d) \/ DEnd(d)

\* E: any later call into the log (it drains: py_timelog.c:1179-1186, :1216-1225, :2553)
ECall == /\ dpc["E"] = "off" /\ (retired # {} \/ todo # {})
         /\ dpc' = [dpc EXCEPT !["E"] = "d_guard"]
         /\ UNCHANGED <<epoch, rst, cnt, eep, nstamp, retired, fromExit, todo, slotins, ready,
                        guard, pst, pstamp, psnap, pblk, core, wpc, wr, rpc, dret>>

WSteps == WLock \/ WPre \/ WLock2 \/ WReg \/ WIns \/ WDrain \/ WBack
RSteps(i) == RLock(i) \/ RStamp(i) \/ RSnap(i) \/ RExit(i) \/ RBack(i)
KSteps == \E r \in Recs : Unpub(r) \/ OnDrop(r)
Keep == UNCHANGED again
Next0 == WSteps \/ (\E i \in Rd : RSteps(i)) \/ KSteps \/ (\E d \in Drainers : Drain(d)) \/ ECall
Next == \/ (\E d \in Drainers : DGuard(d) \/ DAgain(d))
        \/ (Next0 /\ Keep /\ ~(\E d \in Drainers : DGuard(d) \/ DAgain(d)))

\* fairness of each thread's own steps; only DGuard and DAgain write drain_again
DrainK(d) == DAgain(d) \/ DGuard(d) \/ ((DClaim(d) \/ DLook(d) \/ DGate(d) \/ DRel(d) \/ DEnd(d)) /\ Keep)
Spec == Init /\ [][Next]_vars /\ WF_vars(WSteps /\ Keep) /\ (\A i \in Rd : WF_vars(RSteps(i) /\ Keep))
        /\ (\A d \in Drainers : WF_vars(DrainK(d))) /\ WF_vars(ECall /\ Keep)
        /\ (\A r \in Recs : WF_vars(OnDrop(r) /\ Keep))

(* ---------------- properties ---------------- *)
\* no record's own reference is released while a live reader's snapshot holds it
RecordSafe == \A i \in Rd : pst[i] = "live" => \A r \in psnap[i] : rst[r] # "rel"
\* no payload loses its last reference held by the log while a live reader can yield it
PayloadSafe == \A i \in Rd : pst[i] = "live" => \A r \in psnap[i] : cnt[Pay[r]] > 0
\* every removed record is released once its node is pushed (readers all leave)
Released == \A r \in Recs : (rst[r] = "node") ~> (rst[r] = "rel")
\* "every pin exit is a drain opportunity" (py_handle.c:784): with no drain
\* running, no node a closing reader handed back still waits in the stack
NoStranded == (guard = None /\ \A d \in Drainers : dpc[d] = "off") => fromExit \cap retired = {}
=============================================================================
