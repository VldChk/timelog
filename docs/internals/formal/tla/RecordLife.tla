----------------------------- MODULE RecordLife -----------------------------
(***************************************************************************)
(* A stored record's life in the timelog C core at 5476c3e: from its      *)
(* insert through seal, flush and compaction to every later snapshot,     *)
(* under the real lock splits. It joins three models that passed before:  *)
(* TombWatermark (records, deletes, watermarks), SnapshotConsistency (the *)
(* capture and the memview cache) and CompactionSafety (the rebasing      *)
(* publish), and moves them to the code at 5476c3e.                       *)
(*                                                                        *)
(* Threads: one writer; one flusher, standing for tl_flush and the        *)
(* worker's tl__flush_one; one compactor, the worker's tl_compact_one;    *)
(* and the reader slots in Slots. Each action is one writer_mu hold. Work *)
(* off writer_mu reads immutable or thread-private data, so it commutes   *)
(* with every other thread and is merged into the next hold.              *)
(*                                                                        *)
(* Records are op seqs with a timestamp in 1..NT (ts = 0: the seq is a    *)
(* delete, kept in dels as [lo, hi) with its seq). Every source keeps the *)
(* watermark the C code keeps, and a read hides a record iff a tombstone  *)
(* present covers it with a seq above that watermark (tl_filter.c:64-65). *)
(*                                                                        *)
(* The guarantee checked: a snapshot taken at op_seq s yields each record *)
(* r with r <= s exactly once iff no delete d with r < d <= s covers it,  *)
(* and no other record (AbsVisible, Exact). on_drop gets a record at most *)
(* once, only once it is deleted and in no live source.                   *)
(*                                                                        *)
(* Abstracted, with where each is checked instead: pages and page sharing *)
(* (the page-sharing proof and enum_ops), interval canonical form (the    *)
(* interval proof), the window grid, epochs and the cut (a cut republishes*)
(* one L1 segment with the same records and watermark: the identity here; *)
(* tl_window proofs and enum_ops E3), allocation failure (enum_ops        *)
(* faults; every failure path here leaves the state as it was), and the  *)
(* order of records inside a source. A batch is one hold of inserts that  *)
(* share a seq with no delete between them: Ins steps cover its           *)
(* visibility. The in-write wait, tl_wait_backpressure and tl_flush's own *)
(* seal are each a Seal in a later hold: the standalone Seal covers them. *)
(*                                                                        *)
(* Variant "none" is the code. Each other value plants one bug:           *)
(*  pop_after          PL-39 tl_timelog.c:940-952 swap, then the pop in a *)
(*                     second writer_mu hold                              *)
(*  pop_before         PL-38 the pop, then the swap in a second hold      *)
(*  rebase_stale       PL-19 tl_compaction.c:1200 the publish swaps the   *)
(*                     manifest built on its stale base                   *)
(*  seal_ignores_seq   PL-03 tl_memtable.c:256, :791 the seal drops a run *)
(*                     record any delete covers                           *)
(*  flush_skips_one    PL-01 tl_flush.c:217 the flush keeps one fewer     *)
(*  publish_skips_window PL-11 tl_compaction.c:1134 the last output       *)
(*                     window is not added                                *)
(*  select_by_records  tl_compaction.c:417 L1 selection by record range,  *)
(*                     not by window                                      *)
(*  pop_no_epoch       tl_memtable.c:944 the pop leaves the epoch alone   *)
(*  install_no_check   tl_snapshot.c:149 the install skips the recheck    *)
(*  drop_at_merge      tl_compaction.c:1058-1063 on_drop fires at the     *)
(*                     merge, before the publish (:1458-1465)             *)
(*  wm_from_input      tl_compaction.c:874 the L1 output takes the oldest *)
(*                     input watermark, not the snapshot's op_seq         *)
(*  keep_cache         PL-40 tl_timelog.c:732 an append keeps the cached  *)
(*                     memview and tl_snapshot.c:114 a cache is reused    *)
(*                     whatever its epoch                                 *)
(*  phantom_del        a delete also stores its own seq as a record: a    *)
(*                     row that was never appended                        *)
(*                                                                        *)
(* No bound on L0: every L0 segment needs a seal, and every seal an op    *)
(* since the last one, so MaxSeq bounds L0 as it bounds the C.            *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS MaxSeq,   \* op seqs: every append and delete takes the next one
          NT,       \* timestamps 1..NT
          WinSize,  \* L1 window width: ts x is in window (x - 1) \div WinSize
          Cap,      \* sealed_max_runs
          Slots,    \* reader slots that use the memview cache; {} for none
          Variant

Seqs == 1..MaxSeq
TS == 1..NT
Wins == 0..((NT - 1) \div WinSize)
Win(x) == (x - 1) \div WinSize
Ranges == {rg \in [lo : TS, hi : 2..NT + 1] : rg.lo < rg.hi}
Covers(t, x) == t.lo <= x /\ x < t.hi
Hidden(T, x, w) == \E t \in T : Covers(t, x) /\ t.s > w
Max(S) == CHOOSE m \in S : \A y \in S : y <= m
Min(S) == CHOOSE m \in S : \A y \in S : m <= y

NoSeg == [has |-> FALSE, recs |-> {}, wm |-> 0]                 \* an empty L1 window
NoL0 == [recs |-> {}, wm |-> 0, tombs |-> {}]
NoMv == [has |-> FALSE, run |-> {}, head |-> {}, oruns |-> {}, atombs |-> {}, queue |-> <<>>]

VARIABLES
  seq, ts, dels,                            \* ghost history: op_seq, timestamps, every delete
  run, head, oruns, atombs, lastts, pend,   \* memtable: run, OOO head, OOO runs, tombstones,
                                            \* last_inorder_ts, pending_drops (the sink)
  queue,                                    \* sealed memruns, oldest first
  l0, l1,                                   \* manifest: L0 in generation order; L1 by window
  fpc, fseg, fdrop,                         \* flusher: step, built segment, its drops
  cpc, ck, cbl, csel, cout, cdrop,          \* compactor: step, L0 inputs (a prefix), base L0
                                            \* length, L1 inputs, outputs by window, drops
  cache, cfresh, rpend, rmv, rmoved,        \* memview cache, its epoch still current; per slot:
                                            \* install pending, captured memview, epoch moved since
  dropped, bad                              \* ghost: handed to on_drop; failed checks

Hist == <<seq, ts, dels>>
Mem == <<run, head, oruns, atombs, lastts, pend>>
Man == <<l0, l1>>
Fl == <<fpc, fseg, fdrop>>
Co == <<cpc, ck, cbl, csel, cout, cdrop>>
Ca == <<cache, cfresh, rpend, rmv, rmoved>>
vars == <<Hist, Mem, queue, Man, Fl, Co, Ca, dropped, bad>>

Init ==
  /\ seq = 0 /\ ts = [i \in Seqs |-> 0] /\ dels = {}
  /\ run = {} /\ head = {} /\ oruns = {} /\ atombs = {} /\ lastts = 0 /\ pend = {}
  /\ queue = <<>> /\ l0 = <<>> /\ l1 = [w \in Wins |-> NoSeg]
  /\ fpc = "idle" /\ fseg = NoL0 /\ fdrop = {}
  /\ cpc = "idle" /\ ck = 0 /\ cbl = 0 /\ csel = {} /\ cout = [w \in Wins |-> NoSeg] /\ cdrop = {}
  /\ cache = NoMv /\ cfresh = FALSE
  /\ rpend = [k \in Slots |-> FALSE] /\ rmv = [k \in Slots |-> NoMv] /\ rmoved = [k \in Slots |-> FALSE]
  /\ dropped = {} /\ bad = {}

(* ---- reads ------------------------------------------------------------- *)
QTombs(q) == UNION {q[i].tombs : i \in 1..Len(q)}
L0Tombs == UNION {l0[i].tombs : i \in 1..Len(l0)}
AllTombs == atombs \cup QTombs(queue) \cup L0Tombs

\* <<record, watermark, source>> for every record a memview value holds: the run and
\* head carry each record's own seq, an OOO run its applied_seq, a memrun's run the
\* memrun's applied_seq (tl_iter_build.c, tl_flush.c:110, :125)
MvPl(mv) ==
       {<<q, q, <<"a", 0, 0>>>> : q \in mv.run}
  \cup {<<q, q, <<"h", 0, 0>>>> : q \in mv.head}
  \cup UNION {{<<q, o.wm, <<"o", 0, o.wm>>>> : q \in o.recs} : o \in mv.oruns}
  \cup UNION {{<<q, mv.queue[i].wm, <<"m", i, 0>>>> : q \in mv.queue[i].run} : i \in 1..Len(mv.queue)}
  \cup UNION {UNION {{<<q, o.wm, <<"n", i, o.wm>>>> : q \in o.recs} : o \in mv.queue[i].oruns}
              : i \in 1..Len(mv.queue)}
ManPl ==
       UNION {{<<q, l0[i].wm, <<"z", i, 0>>>> : q \in l0[i].recs} : i \in 1..Len(l0)}
  \cup UNION {{<<q, l1[w].wm, <<"y", w, 0>>>> : q \in l1[w].recs} : w \in Wins}
LiveMv == [has |-> TRUE, run |-> run, head |-> head, oruns |-> oruns, atombs |-> atombs, queue |-> queue]
LivePl == MvPl(LiveMv) \cup ManPl

\* the contract: visible iff no delete issued after the record covers it
AbsVisible == {r \in 1..seq : ts[r] > 0 /\ ~\E d \in dels : Covers(d, ts[r]) /\ d.s > r}
Exact(P, T) == /\ \A p \in P : p[1] \in 1..seq /\ ts[p[1]] > 0      \* nothing that was not stored
               /\ \A r \in 1..seq :
                    ts[r] > 0 => Cardinality({p \in P : p[1] = r /\ ~Hidden(T, ts[r], p[2])})
                                   = IF r \in AbsVisible THEN 1 ELSE 0
\* a snapshot: the manifest it pins and the memview it captures or reuses
SnapOK(mv) == Exact(MvPl(mv) \cup ManPl, mv.atombs \cup QTombs(mv.queue) \cup L0Tombs)

(* ---- the memtable epoch and the memview cache -------------------------- *)
\* tl_memtable.epoch moves at an insert (tl_memtable.c:451), a delete (:618), a head
\* flush (:385), a seal (:859) and a pop (:944): a pending install sees it at its
\* recheck (tl_snapshot.c:149), and the cache's epoch no longer matches (:114).
\* Every write, seal and pop also drops the cache first (tl_timelog.c:493-498).
EpochMoves(dropCache) ==
  /\ cache' = IF dropCache THEN NoMv ELSE cache
  /\ cfresh' = FALSE
  /\ rmoved' = [k \in Slots |-> rpend[k]]
  /\ UNCHANGED <<rpend, rmv>>

(* ---- writer: tl_append, tl_delete_range, the seal ---------------------- *)
\* tl_append (tl_timelog.c:718-740): op_seq :727, cache drop :732, tl_memtable_insert
\* (tl_memtable.c:412-466): the run if ts >= last_inorder_ts :419-428, else the head
\* :430-449; f: the opportunistic head flush :458-463, memtable_flush_ooo_head
\* (:276-387) stamped with this insert's seq, a head record a newer delete covers
\* goes to the sink :339-352, the rest to a new OOO run :356-379.
Ins(x, f) ==
  /\ seq < MaxSeq
  /\ LET r == seq + 1
         tsx == [ts EXCEPT ![r] = x]
         inorder == x >= lastts
         head1 == IF inorder THEN head ELSE head \cup {r}
         hd == {h \in head1 : Hidden(atombs, tsx[h], h)}
         hk == head1 \ hd
     IN /\ seq' = r /\ ts' = tsx
        /\ run' = IF inorder THEN run \cup {r} ELSE run
        /\ lastts' = IF inorder THEN x ELSE lastts
        /\ IF f /\ head1 # {}
             THEN /\ head' = {}
                  /\ oruns' = IF hk = {} THEN oruns ELSE oruns \cup {[recs |-> hk, wm |-> r]}
                  /\ pend' = pend \cup hd
             ELSE /\ head' = head1 /\ UNCHANGED <<oruns, pend>>
  /\ EpochMoves(Variant # "keep_cache")
  /\ UNCHANGED <<dels, atombs, queue, Man, Fl, Co, dropped, bad>>

\* tl_delete_range / tl_delete_before (tl_timelog.c:778-829): op_seq, cache drop,
\* tl_memtable_insert_tombstone (tl_memtable.c:604-623)
Del(rg) ==
  /\ seq < MaxSeq
  /\ LET t == [lo |-> rg.lo, hi |-> rg.hi, s |-> seq + 1]
     IN /\ seq' = seq + 1 /\ atombs' = atombs \cup {t} /\ dels' = dels \cup {t}
  /\ run' = IF Variant = "phantom_del" THEN run \cup {seq + 1} ELSE run
  /\ EpochMoves(TRUE)
  /\ UNCHANGED <<ts, head, oruns, lastts, pend, queue, Man, Fl, Co, dropped, bad>>

\* try_seal_once (tl_timelog.c:555-580) in a write's hold (:620), after the in-write
\* wait (:665), from tl_wait_backpressure (:863-864) or tl_flush (:1138-1165):
\* tl_memtable_seal_ex (tl_memtable.c:670-896) with applied_seq = op_seq. Room :690-695.
\* The head flush :761 drops head records a newer delete covers; the run drops
\* :780-808; existing OOO runs move as they are; the memrun takes the tombstones
\* :774-776 and is queued :850-855. The sink's drops go to on_drop after the unlock
\* (tl_timelog.c:709, :1169); the records are out of every source already.
Seal ==
  /\ run # {} \/ head # {} \/ oruns # {} \/ atombs # {}
  /\ Len(queue) < Cap
  /\ LET hd == {h \in head : Hidden(atombs, ts[h], h)}
         hk == head \ hd
         rd == IF Variant = "seal_ignores_seq"
                 THEN {q \in run : \E t \in atombs : Covers(t, ts[q])}
                 ELSE {q \in run : Hidden(atombs, ts[q], q)}
         ors == IF hk = {} THEN oruns ELSE oruns \cup {[recs |-> hk, wm |-> seq]}
         d == pend \cup hd \cup rd
     IN /\ queue' = Append(queue, [run |-> run \ rd, oruns |-> ors, wm |-> seq, tombs |-> atombs])
        /\ dropped' = dropped \cup d
        /\ bad' = IF d \cap dropped # {} THEN bad \cup {"ddrop"} ELSE bad
  /\ run' = {} /\ head' = {} /\ oruns' = {} /\ atombs' = {} /\ lastts' = 0 /\ pend' = {}
  /\ EpochMoves(TRUE)
  /\ UNCHANGED <<Hist, Man, Fl, Co>>

(* ---- flusher: flush_one_memrun under flush_mu -------------------------- *)
\* The merge's last record (ts, then tie order), for flush_skips_one.
LastRec(S) == CHOOSE r \in S : \A q \in S : ts[q] < ts[r] \/ (ts[q] = ts[r] /\ q <= r)

\* peek (tl_timelog.c:1101-1104, :1172-1174), gen :1007-1009, the snapshot :1014-1018 with
\* every tombstone it holds :1027-1037 and its op_seq as applied_seq :1045, then
\* tl_flush_build off-lock (tl_flush.c:10-261): a record stays iff no tombstone
\* covers it with a seq above its source's watermark :174-194; kept :217.
FlushBuild ==
  /\ fpc = "idle" /\ Len(queue) > 0
  /\ LET m == Head(queue)
         src == {<<q, m.wm>> : q \in m.run} \cup UNION {{<<q, o.wm>> : q \in o.recs} : o \in m.oruns}
         keep0 == {p[1] : p \in {pp \in src : ~Hidden(AllTombs, ts[pp[1]], pp[2])}}
         keep == IF Variant = "flush_skips_one" /\ keep0 # {} THEN keep0 \ {LastRec(keep0)} ELSE keep0
     IN /\ fseg' = [recs |-> keep, wm |-> seq, tombs |-> m.tombs]
        /\ fdrop' = {p[1] : p \in src} \ keep0
  /\ fpc' = "built"
  /\ UNCHANGED <<Hist, Mem, queue, Man, Co, Ca, dropped, bad>>

\* tl_memtable_pop_oldest (tl_memtable.c:922-949), after the cache drop
\* (tl_timelog.c:949, :969)
Pop ==
  /\ queue' = Tail(queue)
  /\ IF Variant = "pop_no_epoch"
       THEN cache' = NoMv /\ UNCHANGED <<cfresh, rpend, rmv, rmoved>>
       ELSE EpochMoves(TRUE)

\* the drops go to on_drop after the publish (tl_timelog.c:1062, :1067-1068)
FlushHand ==
  /\ dropped' = dropped \cup fdrop
  /\ bad' = IF fdrop \cap dropped # {} THEN bad \cup {"ddrop"} ELSE bad
  /\ fpc' = "idle" /\ fseg' = NoL0 /\ fdrop' = {}

FlushEmpty == fseg.recs = {} /\ fseg.tombs = {}

\* no segment: flush_discard_memrun (tl_timelog.c:1060-1063, :964-977), one hold
FlushDiscard ==
  /\ fpc = "built" /\ FlushEmpty
  /\ Pop /\ FlushHand
  /\ UNCHANGED <<Hist, Mem, Man, Co>>

\* flush_publish (tl_timelog.c:896-962): flush_mu makes the compare :932 pass; the
\* swap :940-941 and the pop :949-952 in one writer_mu hold
FlushPublish ==
  /\ fpc = "built" /\ ~FlushEmpty
  /\ CASE Variant = "pop_after" ->
            /\ l0' = Append(l0, fseg) /\ fpc' = "swapped"
            /\ UNCHANGED <<queue, Ca, fseg, fdrop, dropped, bad>>
       [] Variant = "pop_before" ->
            /\ Pop /\ fpc' = "popped"
            /\ UNCHANGED <<l0, fseg, fdrop, dropped, bad>>
       [] OTHER ->
            /\ l0' = Append(l0, fseg) /\ Pop /\ FlushHand
  /\ UNCHANGED <<Hist, Mem, l1, Co>>

\* seeded only: the other half in a later writer_mu hold
FlushSecond ==
  /\ \/ fpc = "swapped" /\ Pop /\ UNCHANGED l0
     \/ fpc = "popped" /\ l0' = Append(l0, fseg) /\ UNCHANGED <<queue, Ca>>
  /\ FlushHand
  /\ UNCHANGED <<Hist, Mem, l1, Co>>

(* ---- compactor: tl_compact_one ----------------------------------------- *)
Recs(P) == {p[1] : p \in P}
MinTs(S) == Min({ts[q] : q \in S})
MaxTs(S) == Max({ts[q] : q \in S})

\* tl_compact_select (tl_compaction.c:586-625): the snapshot :593, applied_seq :598,
\* base :599; a prefix of L0, oldest first, any length a cap allows (:490-580); L1
\* inputs (:393-458): the segment of each window an input record is in :417-427, and
\* each segment an input tombstone newer than it overlaps :430-442. tl_compact_merge
\* off-lock (:868-1107): the snapshot's tombstones :883-912, a record dropped iff one
\* covers it with a seq above its segment's watermark :1027-1042, outputs by window
\* :1051-1060 stamped with applied_seq :850.
CompactSelect(k) ==
  /\ cpc = "idle" /\ k \in 1..Len(l0)
  /\ LET in0 == UNION {{<<q, l0[i].wm>> : q \in l0[i].recs} : i \in 1..k}
         itombs == UNION {l0[i].tombs : i \in 1..k}
         occ == {w \in Wins : l1[w].has}
         selA == IF Variant = "select_by_records"
                   THEN {w \in occ : \E p \in in0 : MinTs(l1[w].recs) <= ts[p[1]] /\ ts[p[1]] <= MaxTs(l1[w].recs)}
                   ELSE {w \in occ : \E p \in in0 : Win(ts[p[1]]) = w}
         selB == {w \in occ : \E t \in itombs : t.s > l1[w].wm /\ t.lo <= MaxTs(l1[w].recs)
                                                 /\ MinTs(l1[w].recs) < t.hi}
         sel == selA \cup selB
         ins == in0 \cup UNION {{<<q, l1[w].wm>> : q \in l1[w].recs} : w \in sel}
         surv == Recs({p \in ins : ~Hidden(AllTombs, ts[p[1]], p[2])})
         owm == IF Variant = "wm_from_input" /\ ins # {} THEN Min({p[2] : p \in ins}) ELSE seq
         drop == Recs(ins) \ surv
     IN /\ cout' = [w \in Wins |-> LET rs == {q \in surv : Win(ts[q]) = w}
                                   IN IF rs = {} THEN NoSeg ELSE [has |-> TRUE, recs |-> rs, wm |-> owm]]
        /\ csel' = sel /\ ck' = k /\ cbl' = Len(l0)
        /\ IF Variant = "drop_at_merge"
             THEN /\ cdrop' = {} /\ dropped' = dropped \cup drop
                  /\ bad' = IF drop \cap dropped # {} THEN bad \cup {"ddrop"} ELSE bad
             ELSE /\ cdrop' = drop /\ UNCHANGED <<dropped, bad>>
  /\ cpc' = "merged"
  /\ UNCHANGED <<Hist, Mem, queue, Man, Fl, Ca>>

\* tl_compact_publish (tl_compaction.c:1185-1268): publish_waiting and flush_mu
\* :1204-1208, so a flusher between its build and its publish goes first; build
\* (:1134-1169) and compare :1224; a flush that published since the select moved
\* the manifest: rebase on the live one :1233-1239, whose L0 is the base's plus the
\* new segments; the swap :1243-1244. tl_manifest_builder_build refuses two L1
\* segments in one window (tl_manifest.c:573-587). The drops go to on_drop after
\* the publish (tl_compaction.c:1453-1467).
CompactPublish ==
  /\ cpc = "merged" /\ fpc = "idle"
  /\ LET outW == {w \in Wins : cout[w].has}
         skip == IF Variant = "publish_skips_window" /\ outW # {} THEN {Max(outW)} ELSE {}
         refused == \E w \in outW : w \notin csel /\ l1[w].has
         nl0 == IF Variant = "rebase_stale" THEN SubSeq(l0, ck + 1, cbl) ELSE SubSeq(l0, ck + 1, Len(l0))
         nl1 == [w \in Wins |-> IF w \in outW \ skip THEN cout[w]
                                ELSE IF w \in csel \cup skip THEN NoSeg ELSE l1[w]]
         kept == {nl0[i] : i \in 1..Len(nl0)}
         lost == \E i \in cbl + 1..Len(l0) : l0[i] \notin kept
     IN IF refused
          THEN /\ bad' = bad \cup {"refused"} /\ UNCHANGED <<l0, l1, dropped>>
          ELSE /\ l0' = nl0 /\ l1' = nl1
               /\ dropped' = dropped \cup cdrop
               /\ bad' = bad \cup (IF lost THEN {"lost"} ELSE {})
                             \cup (IF cdrop \cap dropped # {} THEN {"ddrop"} ELSE {})
  /\ cpc' = "idle" /\ ck' = 0 /\ cbl' = 0 /\ csel' = {} /\ cout' = [w \in Wins |-> NoSeg] /\ cdrop' = {}
  /\ UNCHANGED <<Hist, Mem, queue, Fl, Ca>>

(* ---- readers ------------------------------------------------------------ *)
\* tl_snapshot_acquire_internal (tl_snapshot.c:81-133), one writer_mu hold: the
\* manifest :109, the cached memview if its epoch is current :113-116, else a fresh
\* capture :117-129, op_seq :131. The read's result is fixed here: its sources are
\* values, so it is checked here, and Release changes nothing the model holds.
Acquire(k) ==
  /\ ~rpend[k]
  /\ LET hit == cache.has /\ (cfresh \/ Variant = "keep_cache")
         mv == IF hit THEN cache ELSE LiveMv
     IN /\ bad' = IF SnapOK(mv) THEN bad ELSE bad \cup {"snap"}
        /\ IF hit THEN UNCHANGED <<rpend, rmv, rmoved>>
           ELSE /\ rpend' = [rpend EXCEPT ![k] = TRUE]
                /\ rmv' = [rmv EXCEPT ![k] = mv]
                /\ rmoved' = [rmoved EXCEPT ![k] = FALSE]
  /\ UNCHANGED <<Hist, Mem, queue, Man, Fl, Co, cache, cfresh, dropped>>

\* after the off-lock head sort, a second hold (tl_snapshot.c:148-159): install the
\* fresh memview iff the epoch did not move :149 and no cache of that epoch is in place
\* :150-151, keyed by the captured epoch :156
CacheInstall(k) ==
  /\ rpend[k]
  /\ IF (~rmoved[k] \/ Variant = "install_no_check") /\ ~(cache.has /\ cfresh)
       THEN cache' = rmv[k] /\ cfresh' = ~rmoved[k]
       ELSE UNCHANGED <<cache, cfresh>>
  /\ rpend' = [rpend EXCEPT ![k] = FALSE] /\ rmv' = [rmv EXCEPT ![k] = NoMv]
  /\ rmoved' = [rmoved EXCEPT ![k] = FALSE]
  /\ UNCHANGED <<Hist, Mem, queue, Man, Fl, Co, dropped, bad>>

Next ==
  \/ \E x \in TS, f \in BOOLEAN : Ins(x, f)
  \/ \E rg \in Ranges : Del(rg)
  \/ Seal
  \/ FlushBuild \/ FlushDiscard \/ FlushPublish \/ FlushSecond
  \/ \E k \in 1..Len(l0) : CompactSelect(k)
  \/ CompactPublish
  \/ \E k \in Slots : Acquire(k) \/ CacheInstall(k)

Spec == Init /\ [][Next]_vars

(* ---- invariants --------------------------------------------------------- *)
\* every state is a writer_mu boundary, so a fresh snapshot could see it: the live
\* sources yield every visible record exactly once and nothing else
LiveExact == Exact(LivePl, AllTombs)
\* no record sits in two live sources, hidden or not
PhysOnce == \A r \in 1..seq : Cardinality({p \in LivePl : p[1] = r}) <= 1
\* on_drop and the sink hold only deleted records that no live source holds, once
DropSafe == /\ "ddrop" \notin bad
            /\ \A r \in dropped \cup pend : r \notin AbsVisible /\ ~\E p \in LivePl : p[1] = r
\* every snapshot a reader took, cached memview or fresh, was exact
SnapExact == "snap" \notin bad
\* a compaction publish keeps every L0 segment a flush added after its select
NoLostRebase == "lost" \notin bad
\* no publish is refused: in background mode a refusal only retries, silently
NoRefusal == "refused" \notin bad
=============================================================================
