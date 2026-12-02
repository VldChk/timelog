------------------------------- MODULE Outcome -------------------------------
(**************************************************************************)
(* What a write tells its caller, at 2e4d8dd, whose code 6ce7dbb shares:  *)
(* whether it returned, the exception it raised, that exception's type    *)
(* and extend() note, and whether it changed an error other code holds.   *)
(* RecordLife checks what the engine stores; this model checks what the   *)
(* caller is told about it.                                               *)
(*                                                                        *)
(* One loader makes MaxCalls calls on one log, in order. A call is one    *)
(* step: the code it runs, the engine, the binding's choice of the error  *)
(* it raises (bindings/cpython/src/py_timelog.c) and the facade's         *)
(* (python/timelog/__init__.py and _api.py). Inside the step, set-valued  *)
(* operators follow that code line by line, and each names the lines it   *)
(* stands for. A failure can strike at any line that can fail, up to      *)
(* MaxFaults per call: an allocation, which raises a fresh MemoryError,   *)
(* or CPython's shared one when its free list is empty; the stack's end,  *)
(* which raises a fresh RecursionError, refuses a recursion guard, or     *)
(* makes a unique object read as shared on 3.14t; CPython's own           *)
(* unwinding, which puts a MemoryError or SystemError in an error's       *)
(* place; a signal handler, which raises a KeyboardInterrupt, an          *)
(* exception of its own class (SigGen), or another write's                *)
(* TimelogBusyError. Hook code is part of an error's class: its copy, its *)
(* __setattr__, its __notes__.                                            *)
(*                                                                        *)
(* Errors are values. One that other code holds lives in the pool, by     *)
(* name, so a change the binding makes to it reaches every later reader.  *)
(* A note is [k, c, n]: an extend() note of call c that counts n chunks   *)
(* of 1,024 rows, or a note of the caller's own (k = "ctx"). Call 0 is a  *)
(* call outside the model, such as a nested extend() of another log.      *)
(*                                                                        *)
(* The loader acts as docs/errors-and-retry-semantics.md says, on what a  *)
(* program sees: the call, the error's class and its notes. A return, or  *)
(* a TimelogBusyError or a group that holds one, which except* takes,     *)
(* means every row is stored; an extend() note means its N; no note means *)
(* nothing stored, unless the docs' observable rule sends it to read the  *)
(* log back by the recipe at the docs' end, which gives the true count:   *)
(* a MemoryError, SystemError, RecursionError, KeyboardInterrupt or a     *)
(* signal handler's own exception from any write, and any other error of  *)
(* extend(). It reads a result at once or after later calls, as a loader  *)
(* that collects its failures and then retries.                           *)
(*                                                                        *)
(* Invariants: LoaderExact, the loader's count of each call's rows equals *)
(* the rows stored, so none is lost or stored twice; NoForeignNote, no    *)
(* raised error, nor a member of it, carries another call's extend()      *)
(* note; HeldUnchanged, no write changes the notes, cause or context of   *)
(* an error other code holds.                                             *)
(*                                                                        *)
(* Variant "tip" is the code at 2e4d8dd, with FO-2's change: what a       *)
(* failed TimelogError build for another call's outcome raised takes the  *)
(* call's note, by tl_py_made. Each other value plants one historical     *)
(* bug, its fix's diff reverted at the tip:                               *)
(*  F264    7b5f9a7: a plain MemoryError takes the note in place          *)
(*  F265    6871d00: another write's TimelogBusyError is not converted    *)
(*  F266    af02119: another extend()'s note is not dropped               *)
(*  F269    726be6b: the close path raises its error as it is             *)
(*  F270    0ac570e: an error other code holds changes in place           *)
(*  F271    2faae34: the close path does not test for another call's      *)
(*          outcome                                                       *)
(*  F272    2faae34: tl_py_noted does not read the notes back             *)
(*  F273    2faae34: copy.copy's result need not be held only here        *)
(*  F275    2b25039: a held stop raised in the copy gets no copy and no   *)
(*          TimelogError                                                  *)
(*  F276    e98fae6: the walk does not test members for a busy error      *)
(*  F281    586191b: the walk does not test members' notes                *)
(*  F283    790a94e: the facade's deletes only test for a busy error      *)
(*  F287    823941c: with neither a copy nor TimelogError, exc as it is   *)
(*  F288    2ee2073: notes are read through the class's code, and a read  *)
(*          that fails counts as no notes                                 *)
(*  F294    2eea305: the same, but a read that fails with RecursionError  *)
(*          or MemoryError counts as unknown                              *)
(*  VFDURO4 verify-dur-p's vf-dur-o-4.patch: 823941c's last fallback,     *)
(*          what the build raised, else what the copy raised              *)
(**************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS Variant,     \* "tip", or a planted bug, above
          MaxCalls,    \* the loader's calls
          NChunks,     \* chunks of 1,024 rows an extend() input stores at most
          MaxFaults,   \* failures per call
          Kinds,       \* the calls drawn: subset of AllKinds
          Shapes,      \* what code a call runs raises: subset of AllShapes
          Build,       \* "gil"; "ft314", 3.14t; "ft313", 3.13t
          RelaxD6,     \* an extend() error without its note: a note can be missing (D6, owner items 3, 14, 21)
          RelaxEdge,   \* a MemoryError or SystemError from any write does not prove nothing was stored (F-263, F-277)
          RelaxStack,  \* a RecursionError does not prove it either: the stack's end (F-286, owner item 14)
          RelaxSig,    \* a KeyboardInterrupt, or a signal handler's own exception, may follow a stored write (F-267)
          HandlerBusy  \* a signal handler can let out another write's TimelogBusyError (F-296: the docs forbid it)

AllKinds == {"append", "bulk", "delC", "delF", "extStream", "extSized", "extClose"}
ExtendKinds == {"extStream", "extSized", "extClose"}

Range(s) == {s[i] : i \in DOMAIN s}

-----------------------------------------------------------------------------
(* Notes and errors *)

CTX == [k |-> "ctx", c |-> 0, n |-> 0]
Ext(c, n) == [k |-> "ext", c |-> c, n |-> n]
X2 == Ext(0, NChunks + 1)   \* "extend(): 2048 record(s) ...", kept on an error for a report
XN == Ext(0, NChunks + 2)   \* a nested extend() of another log, failed after its chunks
IsExt(nt) == nt.k = "ext"

\* held: "no", only the raise holds it; "user", other code holds it; "facade", only an except clause of the facade
Err(cls, notes, mem, held) == [cls |-> cls, notes |-> notes, mem |-> mem, held |-> held, ref |-> ""]
Ref(id) == [cls |-> "", notes |-> <<>>, mem |-> <<>>, held |-> "user", ref |-> id]
NULL == Err("NULL", <<>>, <<>>, "no")
OK == Err("OK", <<>>, <<>>, "no")   \* the call returned
Fresh(cls) == Err(cls, <<>>, <<>>, "no")

StopCls == {"KI", "Halt", "BGroup"}   \* not an Exception
GroupCls == {"Group", "BGroup"}
\* tl_py_notes (py_timelog.c:645-660): notes known only from an exact list in the error's own __dict__, under the
\* generic getattro and setattro, with no __notes__ in the MRO
TipKnown(cls) == cls \notin {"Frozen", "Tupled", "ReadOnly", "Drops", "Proxy"}
\* what the class does with tl_py_noted's setattr (py_timelog.c:724-726)
SetKind(cls) == CASE cls \in {"Frozen", "ReadOnly", "Proxy"} -> "fails"   \* frozen dataclass, read-only property
                  [] cls = "Drops" -> "drops"                             \* a __setattr__ that drops the write
                  [] OTHER -> "takes"
\* what copy.copy does with an error of the class. A GIL build calls it (tl_py_copy, py_timelog.c:630); free-threaded
\* 3.14 and later take its steps in C, with no list (tl_py_copy_steps :543-600, called at :628); 3.13t: see Copy
CopyKind(cls) == CASE cls \in {"Fetch", "Halt", "Frozen"} -> "raisesExc"  \* __init__ takes other arguments
                   [] cls = "CopyRaises" -> "raisesDrops"   \* __copy__ raises a Drops error
                   [] cls = "Other" -> "other"              \* __copy__ returns another type
                   [] cls = "Cached" -> "cached"            \* __copy__ returns one cached instance
                   [] cls = "CopyStopsF" -> "stopFresh"     \* __copy__ raises a stop made there
                   [] cls = "CopyStopsK" -> "stopKept"      \* __copy__ raises a stop other code keeps
                   [] cls = "CopyStopsH" -> "stopKeptH"     \* the same, a stop copy.copy cannot rebuild
                   [] OTHER -> "fresh"
\* reads before F-294: a property runs code; a tuple is not a list
CodeRead(cls) == cls \in {"ReadOnly", "Proxy"}
Listed(cls) == cls # "Tupled"

\* Errors other code holds. CACHED is the one instance Cached's copy returns; KEPT and HALTK the stops the copies of
\* CopyStopsK and CopyStopsH raise; SM is CPython's shared MemoryError; PROXY a task wrapper whose __notes__ shows
\* its inner error's.
PoolIds == {"FUT", "FUTX", "FETCH", "FETCHX", "SM", "CACHED", "CAX", "OTHERX", "NLH", "STOPX", "KSX", "KEPT",
            "KSH", "HALTK", "CRX", "PROXY", "PROXYG", "MEMXH"}
PoolInit == [i \in PoolIds |->
  CASE i = "FUT"    -> Err("Gen", <<CTX>>, <<>>, "user")          \* a failed Future's exception (F-270)
    [] i = "FUTX"   -> Err("Gen", <<X2>>, <<>>, "user")           \* the same, kept with another extend()'s note
    [] i = "FETCH"  -> Err("Fetch", <<CTX>>, <<>>, "user")        \* copy.copy cannot rebuild it (F-270-q4)
    [] i = "FETCHX" -> Err("Fetch", <<X2>>, <<>>, "user")         \* F-287
    [] i = "SM"     -> Err("Mem", <<>>, <<>>, "user")             \* F-264
    [] i = "CACHED" -> Err("Cached", <<>>, <<>>, "user")
    [] i = "CAX"    -> Err("Cached", <<X2>>, <<>>, "user")        \* F-273
    [] i = "OTHERX" -> Err("Other", <<X2>>, <<>>, "user")         \* F-270-q1
    [] i = "NLH"    -> Err("Drops", <<>>, <<>>, "user")           \* F-272, held
    [] i = "STOPX"  -> Err("CopyStopsF", <<X2>>, <<>>, "user")    \* F-274
    [] i = "KSX"    -> Err("CopyStopsK", <<X2>>, <<>>, "user")    \* F-275
    [] i = "KEPT"   -> Err("KI", <<X2>>, <<>>, "user")
    [] i = "KSH"    -> Err("CopyStopsH", <<X2>>, <<>>, "user")    \* F-275, a framework's stop
    [] i = "HALTK"  -> Err("Halt", <<X2>>, <<>>, "user")
    [] i = "CRX"    -> Err("CopyRaises", <<X2>>, <<>>, "user")    \* VF-DUR-O-4
    [] i = "PROXY"  -> Err("Proxy", <<X2>>, <<>>, "user")         \* F-288, F-294
    [] i = "PROXYG" -> Err("Group", <<CTX>>, <<Ref("PROXY")>>, "user")
    [] i = "MEMXH"  -> Err("Mem", <<X2>>, <<>>, "user")]          \* VF-DUR-O-4's MemoryError, held

\* What the code a call runs raises: input code, a hook, a warning. Fresh shapes are made in the raise.
AllShapes == {"gen", "mine", "bound", "nested", "nestedH", "busy", "group", "groupnote", "groupnote2", "groupok",
              "frozen", "tupled", "drops", "readonly", "queued", "memX", "ctrlc", "edge", "nomem"}
             \cup (PoolIds \ {"CACHED", "KEPT", "HALTK"})
InputOf(s) ==
  CASE s = "gen"       -> Fresh("Gen")
    [] s = "mine"      -> Err("Gen", <<CTX>>, <<>>, "no")         \* a note of the caller's, even "extend(): ..." (dur-e-5)
    [] s = "bound"     -> Err("Gen", <<CTX>>, <<>>, "user")       \* bound to a name before the raise (F-279)
    [] s = "nested"    -> Err("Gen", <<XN>>, <<>>, "no")          \* F-266
    [] s = "nestedH"   -> Err("Gen", <<XN>>, <<>>, "user")
    [] s = "busy"      -> Fresh("Busy")                           \* F-265
    [] s = "group"     -> Err("Group", <<CTX>>, <<Err("Gen", <<CTX>>, <<>>, "no"),
                                                  Err("Group", <<CTX>>, <<Fresh("Busy")>>, "no")>>, "no")   \* F-276
    [] s = "groupnote" -> Err("BGroup", <<>>, <<Err("Gen", <<XN, CTX>>, <<>>, "no")>>, "no")              \* F-281
    [] s = "groupnote2" -> Err("Group", <<>>, <<Err("Group", <<>>, <<Err("Gen", <<XN>>, <<>>, "no")>>, "no")>>, "no")  \* depth 2
    [] s = "groupok"   -> Err("Group", <<CTX>>, <<Err("Gen", <<CTX>>, <<>>, "no")>>, "no")
    [] s = "frozen"    -> Fresh("Frozen")                         \* F-272
    [] s = "tupled"    -> Err("Tupled", <<CTX>>, <<>>, "no")
    [] s = "drops"     -> Fresh("Drops")
    [] s = "readonly"  -> Err("ReadOnly", <<CTX>>, <<>>, "no")
    [] s = "queued"    -> Err("Tupled", <<CTX, X2>>, <<>>, "no")  \* F-287-raised
    [] s = "memX"      -> Err("Mem", <<X2>>, <<>>, "no")          \* VF-DUR-O-4's MemoryError, alone
    [] s \in PoolIds   -> Ref(s)

-----------------------------------------------------------------------------
(* A call's machine state m: the fault budget b, the pool, touched (a held error changed), the log of steps,   *)
(* and the call's id cid. Every operator below returns a set of [m, r].                                        *)

Ret(m, r) == {[m |-> m, r |-> r]}
Bind(S, F(_)) == UNION {F(x) : x \in S}
Step(m, l) == [m EXCEPT !.log = Append(@, l)]
Hit(m, p, f) == [m EXCEPT !.b = @ - 1, !.log = Append(@, p \o ": " \o f)]
\* A failure at point p of each kind in fs, while the budget lasts. A: an allocation, a fresh MemoryError from
\* CPython's free list; Ash: the same with the list empty, its shared MemoryError; S: the stack's end; K: a signal
\* handler's KeyboardInterrupt; Kx: an exception of the handler's own class; Kb: another write's TimelogBusyError
\* a signal handler raises; U: 3.14t at the stack's end; Asys: an allocation that makes CPython lose the error it
\* unwinds, so it raises SystemError: error return without exception set (F-277).
Faults(m, p, fs) == IF m.b > 0 THEN {[m |-> Hit(m, p, f), r |-> f] : f \in fs} ELSE {}
Raised(f) == CASE f = "A" -> Fresh("Mem")
               [] f = "Ash" -> Ref("SM")
               [] f = "S" -> Fresh("Rec")
               [] f = "K" -> Fresh("KI")
               [] f = "Kx" -> Fresh("SigGen")
               [] f = "Kb" -> Fresh("Busy")
               [] f = "Asys" -> Fresh("Sys")
SigKinds == IF HandlerBusy THEN {"K", "Kx", "Kb"} ELSE {"K", "Kx"}

\* pool holds only the pool errors a write changed; the rest are as PoolInit made them
Cur(pool, e) == IF e.ref = "" THEN e ELSE IF e.ref \in DOMAIN pool THEN pool[e.ref] ELSE PoolInit[e.ref]
UserHeld(e) == e.ref # "" \/ e.held = "user"
\* e's notes set to ns: a pool error's for every later reader
SetNotes(m, e, ns) ==
  IF e.ref # ""
  THEN [m |-> [m EXCEPT !.pool = (e.ref :> [Cur(m.pool, e) EXCEPT !.notes = ns]) @@ @,
                        !.touched = @ \/ ns # Cur(m.pool, e).notes], e |-> e]
  ELSE [m |-> [m EXCEPT !.touched = @ \/ (e.held = "user" /\ ns # e.notes)], e |-> [e EXCEPT !.notes = ns]]
\* PyException_SetCause or SetContext on e
Chain(m, e) == [m EXCEPT !.touched = @ \/ UserHeld(e)]

\* tl_py_unshared (py_timelog.c:525-535): Py_REFCNT == 1; 3.14t PyUnstable_Object_IsUniquelyReferenced, which can
\* answer no for a unique object at the stack's end (owner item 22); 3.13t: never.
Unshared(m, e) ==
  IF UserHeld(e) \/ e.held = "facade" \/ Build = "ft313" THEN Ret(m, FALSE)
  ELSE Ret(m, TRUE) \cup (IF Build = "ft314" THEN {[m |-> f.m, r |-> FALSE] : f \in Faults(m, "unique", {"U"})} ELSE {})

\* tl_py_copy (py_timelog.c:609-637): [c: copy.copy(exc) when it is a new object of exc's type that only this
\* code holds, else NULL; raised: what the copy raised]. The copy shares exc's notes list and members.
\* Since dur-s-1 (F-295) the code makes no copy on 3.13t (:611-614): c is NULL and nothing is raised. This action
\* still runs the class's copy code and the "copy" failures under Build = "ft313", so there the model allows more
\* than the code: what the copy raised, a stop's second pass and the "copy" failures. The write's outcome there
\* is still one of the model's: the same where the copy is fresh, cached, of another type or raises an Exception;
\* where the copy code raises a stop, the one after a "copy" failure that is no stop, which spends one of MaxFaults.
Copy(m, exc) ==
  LET x == Cur(m.pool, exc)
      ck == CopyKind(x.cls)
      cp == Err(x.cls, x.notes, x.mem, "no")
      none == [c |-> NULL, raised |-> NULL]
  IN (CASE ck = "fresh" -> Bind(Unshared(m, cp), LAMBDA u : Ret(u.m, IF u.r THEN [none EXCEPT !.c = cp] ELSE none))
        [] ck = "cached" -> Ret(m, IF Variant = "F273" THEN [none EXCEPT !.c = Ref("CACHED")] ELSE none)
        [] ck = "other" -> Ret(m, none)
        [] ck = "raisesExc" -> Ret(m, [none EXCEPT !.raised = Fresh("Gen")])
        [] ck = "raisesDrops" -> Ret(m, [none EXCEPT !.raised = Fresh("Drops")])
        [] ck = "stopFresh" -> Ret(m, [none EXCEPT !.raised = Fresh("KI")])
        [] ck = "stopKept" -> Ret(m, [none EXCEPT !.raised = Ref("KEPT")])
        [] ck = "stopKeptH" -> Ret(m, [none EXCEPT !.raised = Ref("HALTK")]))
     \cup {[m |-> f.m, r |-> [none EXCEPT !.raised = Raised(f.r)]]
           : f \in Faults(m, "copy", {"A", "Ash", "S"} \cup SigKinds)}

\* tl_py_noted (py_timelog.c:719-735): sets __notes__ to keep, or deletes it when keep is NULL, then reads it back.
\* [r: err when the change took, else NULL; v: err as the write left it]. F272: no read-back (before 2faae34).
Noted(m, err, keep) ==
  IF err = NULL THEN Ret(m, [r |-> NULL, v |-> NULL])
  ELSE LET x == Cur(m.pool, err)
           w == SetNotes(m, err, IF keep.ok THEN keep.ns ELSE <<>>)
           took == SetKind(x.cls) = "takes" \/ (~keep.ok /\ x.notes = <<>>)
           back(e) == IF Variant = "F272" THEN e ELSE NULL
       IN (IF took THEN {[m |-> w.m, r |-> [r |-> w.e, v |-> w.e]]}
           ELSE {[m |-> Step(m, "its class refuses the notes"), r |-> [r |-> back(err), v |-> err]]})
          \cup (IF SetKind(x.cls) = "takes"
                THEN {[m |-> f.m, r |-> [r |-> back(err), v |-> err]] : f \in Faults(m, "setattr", {"A"})}
                     \cup (IF keep.ok
                           THEN {[m |-> f.m, r |-> [r |-> back(w.e), v |-> w.e]] : f \in Faults(w.m, "read-back", {"A"})}
                           ELSE {})
                ELSE {})

\* A fresh error this code builds: TimelogError (PyObject_CallFunction, py_timelog.c:792, :865) or MemoryError
\* (PyObject_CallNoArgs, :840, which fails only with CPython's free list empty). [ok, v: it, or what its build raised]
Make(m, cls, p) ==
  {[m |-> m, r |-> [ok |-> TRUE, v |-> Fresh(cls)]]}
  \cup {[m |-> f.m, r |-> [ok |-> FALSE, v |-> Raised(f.r)]]
        : f \in Faults(m, p, IF cls = "Mem" THEN {"Ash", "S"} ELSE {"A", "Ash", "S"})}

\* tl_py_made (py_timelog.c:743-755): [err: the error that takes keep in exc's place, or NULL; exc: exc, or CPython's
\* shared MemoryError in its place]. Built here, it takes keep or comes with none (D6); else what its build raised.
Made(m, b, keep, exc) ==
  IF b.ok THEN Bind(Noted(Step(m, "the error built here takes the notes"), b.v, keep), LAMBDA n :
                 Ret(n.m, [err |-> n.r.v, exc |-> exc]))
  ELSE Bind(Unshared(m, b.v), LAMBDA u :
         IF ~u.r THEN Ret(Step(u.m, "what its build raised comes in exc's place"), [err |-> NULL, exc |-> b.v])
         ELSE Bind(Noted(Step(u.m, "what its build raised takes the notes"), b.v, keep), LAMBDA n :
                Ret(n.m, [err |-> n.r.v, exc |-> exc])))
\* FO-2's notes for what a failed TimelogError build raised (py_timelog.c:798-801): own alone, or none when own is NULL
\* or its list cannot be built. It starts empty and takes own by an append (F-295): the fault is either step's failure
OwnList(m, own) ==
  IF ~own.ok THEN Ret(m, [ok |-> FALSE, ns |-> <<>>])
  ELSE Ret(m, [ok |-> TRUE, ns |-> <<own.note>>])
       \cup {[m |-> f.m, r |-> [ok |-> FALSE, ns |-> <<>>]] : f \in Faults(m, "own note list", {"A"})}

\* The notes as the binding reads them: [listed, unread, ns]. The tip, tl_py_notes (py_timelog.c:645-660): unknown
\* unless an exact list in __dict__, and unknown when an allocation in the read fails.
TipNotes(m, e) ==
  LET x == Cur(m.pool, e)
      unknown == [listed |-> FALSE, unread |-> TRUE, ns |-> <<>>]
  IN IF ~TipKnown(x.cls) THEN Ret(m, unknown)
     ELSE {[m |-> m, r |-> [listed |-> TRUE, unread |-> FALSE, ns |-> x.notes]]}
          \cup {[m |-> f.m, r |-> unknown] : f \in Faults(m, "notes", {"A"})}
\* Before F-294 (2eea305): PyObject_GetAttrString runs a property's code, which near the stack's end or under memory
\* exhaustion can fail, answer [] or turn the failure into a LookupError. F288 (before 2ee2073): a failed read is
\* no notes. F294 (2ee2073 to 2eea305): one that failed with RecursionError or MemoryError is unknown.
OldNotes(m, e) ==
  LET x == Cur(m.pool, e)
      none == [listed |-> TRUE, unread |-> FALSE, ns |-> <<>>]
      failed == IF Variant = "F294" THEN [listed |-> FALSE, unread |-> TRUE, ns |-> <<>>] ELSE none
  IN {[m |-> m, r |-> [listed |-> Listed(x.cls), unread |-> FALSE, ns |-> x.notes]]}
     \cup {[m |-> f.m, r |-> failed] : f \in Faults(m, "notes", {"A"})}
     \cup (IF CodeRead(x.cls)
           THEN UNION {{[m |-> f.m, r |-> failed], [m |-> Step(f.m, "it answers []"), r |-> none],
                        [m |-> Step(f.m, "it raises LookupError"), r |-> none]}
                       : f \in Faults(m, "__notes__ code", {"A", "S"})}
           ELSE {})
ReadNotes(m, e) == IF Variant \in {"F288", "F294"} THEN OldNotes(m, e) ELSE TipNotes(m, e)

\* tl_py_has_extend_note (py_timelog.c:663-677)
HasExtNote(m, e) == Bind(ReadNotes(m, e), LAMBDA n : Ret(n.m, n.r.unread \/ \E nt \in Range(n.r.ns) : IsExt(nt)))

\* tl_py_foreign (py_timelog.c:690-716): another write's TimelogBusyError, or a group whose member, at any depth, is
\* one or has an extend() note or unknown notes; the recursion guard refused counts. The walk's depth and visit
\* bounds are not reached here.
RECURSIVE Foreign(_, _, _), Members(_, _, _)
Foreign(m, e, d) ==
  LET x == Cur(m.pool, e) IN
  IF x.cls = "Busy" /\ ~(Variant = "F265" /\ d = 0) /\ ~(Variant = "F276" /\ d > 0) THEN Ret(m, TRUE)
  ELSE Bind(IF d > 0 /\ Variant # "F281" THEN HasExtNote(m, e) ELSE Ret(m, FALSE), LAMBDA h :
         IF h.r THEN Ret(h.m, TRUE)
         ELSE IF x.cls \notin GroupCls THEN Ret(h.m, FALSE)
         ELSE {[m |-> f.m, r |-> TRUE] : f \in Faults(h.m, "recursion guard", {"S"})} \cup Members(h.m, x.mem, d + 1))
Members(m, ms, d) ==
  IF ms = <<>> THEN Ret(m, FALSE)
  ELSE Bind(Foreign(m, Head(ms), d), LAMBDA f : IF f.r THEN Ret(f.m, TRUE) ELSE Members(f.m, Tail(ms), d))

\* tl_py_renote's loop (py_timelog.c:822-832): another call's extend() note goes (F266: stays), any other is kept;
\* a failed append clears keep. acc: [ok, ns, dropped, failed]
RECURSIVE KeepLoop(_, _, _)
KeepLoop(m, acc, ns) ==
  IF ~acc.ok \/ ns = <<>> THEN Ret(m, acc)
  ELSE IF IsExt(Head(ns)) /\ Variant # "F266" THEN KeepLoop(m, [acc EXCEPT !.dropped = TRUE], Tail(ns))
  ELSE KeepLoop(m, [acc EXCEPT !.ns = Append(@, Head(ns))], Tail(ns))
       \cup {[m |-> f.m, r |-> [acc EXCEPT !.ok = FALSE, !.ns = <<>>, !.failed = TRUE]] : f \in Faults(m, "append", {"A"})}

Finish(m, err, same) == IF same THEN Ret(m, err) ELSE Ret(Chain(m, err), err)   \* SetCause(err, exc) (:875-878)

\* tl_py_renote (py_timelog.c:788-884): the error a write raises for exc, an error of code it called, with own,
\* extend()'s note of the rows stored. sig: the second pass (F-274). close: the facade's close path (F271).
RECURSIVE Renote(_, _, _, _, _), Body(_, _, _, _, _), Change(_, _, _, _, _, _, _), Fallback(_, _, _, _, _, _),
          TleFallback(_, _, _, _, _)
Renote(m, exc, own, sig, close) ==
  Bind(IF Variant = "F271" /\ close THEN Ret(m, FALSE) ELSE Foreign(m, exc, 0), LAMBDA w :
    IF ~w.r THEN Body(w.m, exc, own, sig, close)
    ELSE Bind(Make(Step(w.m, "another call's outcome"), "TLE", "TimelogError"), LAMBDA b :   \* :791-812
           IF b.r.ok THEN Body(b.m, b.r.v, own, sig, close)   \* TimelogError raised from exc
           ELSE Bind(OwnList(b.m, own), LAMBDA ol :           \* :796-809: what its build raised takes the call's note
                  Bind(Made(ol.m, b.r, ol.r, exc), LAMBDA md :   \* by tl_py_made, raised from exc (FO-2)
                    IF md.r.err # NULL THEN Finish(md.m, md.r.err, FALSE) ELSE Ret(md.m, md.r.exc)))))
\* :813-837: the notes read (:816), keep (:817), the loop (:822-832), own (:833-836), change (:821)
Body(m, exc, own, sig, close) ==
  Bind(ReadNotes(m, exc), LAMBDA nr :
  Bind({[m |-> nr.m, r |-> TRUE]} \cup {[m |-> f.m, r |-> FALSE] : f \in Faults(nr.m, "keep list", {"A"})}, LAMBDA kl :
  Bind(KeepLoop(kl.m, [ok |-> kl.r, ns |-> <<>>, dropped |-> FALSE, failed |-> FALSE], nr.r.ns), LAMBDA kp :
  Bind(IF own.ok /\ kp.r.ok
       THEN {[m |-> kp.m, r |-> [ns |-> Append(kp.r.ns, own.note), added |-> TRUE]]}
            \cup {[m |-> f.m, r |-> [ns |-> kp.r.ns, added |-> FALSE]] : f \in Faults(kp.m, "own note append", {"A"})}
       ELSE Ret(kp.m, [ns |-> kp.r.ns, added |-> FALSE]), LAMBDA ko :
  LET keep == [ok |-> kp.r.ok, ns |-> ko.r.ns]
      change == nr.r.unread \/ (nr.r.ns # <<>> /\ nr.r.listed /\ ~kl.r) \/ kp.r.dropped \/ kp.r.failed \/ ko.r.added
  IN IF ~change THEN Ret(Step(ko.m, "no note comes or goes"), exc)
     ELSE Change(ko.m, exc, own, sig, close, nr.r, keep)))))
Change(m, exc, own, sig, close, nr, keep) ==
  LET x == Cur(m.pool, exc)
      known == nr.listed /\ ~nr.unread
  IN IF x.cls = "Mem"                                                                          \* :839-840, F-264
     THEN CASE Variant = "F264" -> Bind(Noted(m, exc, keep), LAMBDA n : Ret(n.m, n.r.v))   \* before 7b5f9a7: on exc
            [] Variant \in {"F287", "VFDURO4"} ->                                            \* before vf-dur-o-4.patch
                 Bind(Make(m, "Mem", "MemoryError"), LAMBDA b :
                   IF ~b.r.ok THEN Ret(b.m, exc)
                   ELSE Bind(Noted(b.m, b.r.v, keep), LAMBDA n :
                          IF n.r.r # NULL THEN Finish(n.m, n.r.r, FALSE) ELSE Ret(n.m, exc)))
            [] OTHER -> Bind(Make(m, "Mem", "MemoryError"), LAMBDA b : Bind(Made(b.m, b.r, keep, exc), LAMBDA md :
                          IF md.r.err # NULL THEN Finish(md.m, md.r.err, FALSE) ELSE Ret(md.m, md.r.exc)))
     ELSE Bind(IF known THEN Unshared(m, exc) ELSE Ret(m, FALSE), LAMBDA u :
            IF known /\ (u.r \/ Variant = "F270")                                               \* :842-843: in place
            THEN Fallback(Step(u.m, "in place"), exc, sig, keep, exc, NULL)
            ELSE IF known /\ ~(Variant = "F275" /\ sig)
            THEN Bind(Copy(Step(u.m, "copy"), exc), LAMBDA cp :                                 \* :844-846
                   IF cp.r.raised # NULL /\ ~sig /\ Cur(cp.m.pool, cp.r.raised).cls \in StopCls  \* :848-863, F-274
                   THEN Bind(Unshared(cp.m, cp.r.raised), LAMBDA u2 :   \* :851-853: SetContext on it only when unshared
                          Renote(Step(u2.m, "second pass"), cp.r.raised, own, TRUE, close))
                   ELSE Fallback(cp.m, exc, sig, keep, cp.r.c, cp.r.raised))
            ELSE Fallback(u.m, exc, sig, keep, NULL, NULL))
\* :864-872: err (exc in place, a copy, or NULL) takes keep, else TimelogError does
Fallback(m, exc, sig, keep, err, raised) ==
  Bind(Noted(m, err, keep), LAMBDA n :
    IF n.r.r # NULL THEN Finish(n.m, n.r.r, err = exc)
    ELSE IF Variant = "F275" /\ sig THEN Ret(n.m, exc)   \* before 2b25039: no TimelogError in the second pass
    ELSE Bind(Make(Step(n.m, "TimelogError's turn"), "TLE", "TimelogError"), LAMBDA b :
           TleFallback(b.m, b.r, keep, exc, raised)))
TleFallback(m, b, keep, exc, raised) ==
  CASE Variant = "F287" ->   \* before 823941c: TimelogError takes keep, else exc as it is
         IF ~b.ok THEN Ret(m, exc)
         ELSE Bind(Noted(m, b.v, keep), LAMBDA n : IF n.r.r # NULL THEN Finish(n.m, n.r.r, FALSE) ELSE Ret(n.m, exc))
    [] Variant = "VFDURO4" ->   \* 823941c: what the build raised, else what the copy raised, when unshared
         Bind(IF b.ok THEN Noted(m, b.v, keep) ELSE Ret(m, [r |-> NULL, v |-> NULL]), LAMBDA n :
           IF n.r.r # NULL THEN Finish(n.m, n.r.r, FALSE)
           ELSE LET why == IF ~b.ok THEN b.v ELSE raised IN
                IF why = NULL THEN Ret(n.m, exc)
                ELSE Bind(Unshared(n.m, why), LAMBDA u :
                       IF ~u.r THEN Ret(u.m, exc)
                       ELSE Bind(Noted(u.m, why, keep), LAMBDA n2 :
                              IF n2.r.r # NULL THEN Finish(n2.m, n2.r.r, FALSE) ELSE Ret(n2.m, exc))))
    [] OTHER -> Bind(Made(m, b, keep, exc), LAMBDA md :   \* tl_py_made (:865-867)
                  IF md.r.err # NULL
                  THEN Finish(IF raised # NULL THEN Chain(md.m, md.r.err) ELSE md.m, md.r.err, FALSE)  \* :868-870
                  ELSE Ret(md.m, md.r.exc))

NoOwn == [ok |-> FALSE, note |-> Ext(0, 0)]
\* tl_py_not_own (py_timelog.c:888-901): the note of the rows committed; its PyUnicode_FromFormat can fail (D6)
NotOwn(m, exc, committed) ==
  Renote(m, exc, [ok |-> committed > 0, note |-> Ext(m.cid, committed)], FALSE, FALSE)
  \cup (IF committed > 0 THEN Bind(Faults(m, "own note", {"A"}), LAMBDA f : Renote(f.m, exc, NoOwn, FALSE, FALSE))
        ELSE {})

\* _renote (py_timelog.c:3563-3596) as the facade calls it (__init__.py:502, :514, :767; _api.py:133): own is the last
\* extend() note on noted, read by tl_py_notes; x is held by the facade's except clause, so it never changes in
\* place. The call itself can meet the stack's end: RecursionError in x's place.
OwnOf(m, noted) ==
  IF noted = NULL THEN Ret(m, NoOwn)
  ELSE Bind(ReadNotes(m, noted), LAMBDA n :
         LET exts == SelectSeq(n.r.ns, IsExt) IN
         Ret(n.m, IF n.r.unread \/ exts = <<>> THEN NoOwn ELSE [ok |-> TRUE, note |-> exts[Len(exts)]]))
FacadeRenote(m, x, noted, close) ==
  LET pinned == IF x.ref = "" /\ x.held = "no" THEN [x EXCEPT !.held = "facade"] ELSE x
      unpin(r) == IF r = pinned THEN x ELSE r
  IN {[m |-> f.m, r |-> Fresh("Rec")] : f \in Faults(m, "_renote call", {"S"})}
     \cup Bind(OwnOf(m, noted), LAMBDA o : Bind(Renote(o.m, pinned, o.r, FALSE, close), LAMBDA r : Ret(r.m, unpin(r.r))))

\* The facade's deletes (_api.py:131-136, __init__.py:765-768). F283, before 790a94e: the busy test only.
FacadeDelete(m, x) ==
  IF Variant = "F283"
  THEN Bind(Foreign(m, x, 0), LAMBDA f :
         IF f.r THEN Bind(Make(f.m, "TLE", "TimelogError"), LAMBDA b : Ret(b.m, b.r.v)) ELSE Ret(f.m, x))
  ELSE FacadeRenote(m, x, NULL, FALSE)

-----------------------------------------------------------------------------
(* The calls. Each result: [out: the error raised, or OK; stored: chunks, or 1 for a whole write].            *)

InputErr(m, s) ==
  CASE s = "ctrlc" -> {[m |-> f.m, r |-> Raised(f.r)] : f \in Faults(m, "input", {"K"})}       \* its bytecode takes a Ctrl-C
    [] s = "edge"  -> {[m |-> f.m, r |-> Raised(f.r)] : f \in Faults(m, "input", {"S"})}       \* it meets the stack's end
    [] s = "nomem" -> {[m |-> f.m, r |-> Raised(f.r)] : f \in Faults(m, "input", {"A", "Ash"})} \* an allocation of it fails
    [] OTHER -> Ret(m, InputOf(s))   \* or CPython, unwinding it through the input's frames, puts a MemoryError or
                                     \* SystemError in its place (docs, "Memory exhaustion, CPython")
                \cup {[m |-> f.m, r |-> Raised(f.r)] : f \in Faults(m, "CPython unwinds the input's error", {"A", "Ash", "Asys"})}

Done(m, out, stored) == Ret(m, [out |-> out, stored |-> stored])
\* tl_py_raise_busy (py_timelog.c:499-510): its own TimelogBusyError, or, when that cannot be built, a return (F-263)
OwnBusy(m, stored) ==
  Done(Step(m, "own backpressure"), Fresh("Busy"), stored)
  \cup {[m |-> f.m, r |-> [out |-> OK, stored |-> stored]]
        : f \in Faults(Step(m, "own backpressure"), "busy error", {"A", "Ash", "S"})}

\* A whole write with no error of its code: append (:2527-2549), bulk_append (:3183-3214), delete_range or
\* delete_before (:3271, :3297, :3233-3252); TL_ENOMEM stores nothing; a signal in the backpressure wait
\* (tl_py_unlock_after_write :1279) or as the call returns comes with the write stored.
Write1(m) ==
  Done(m, OK, 1) \cup OwnBusy(m, 1)
  \cup {[m |-> f.m, r |-> [out |-> Raised(f.r), stored |-> 0]] : f \in Faults(m, "engine", {"A", "Ash"})}
  \cup {[m |-> f.m, r |-> [out |-> Raised(f.r), stored |-> 1]]
        : f \in Faults(m, "signal after the store", SigKinds)}

StreamErr(m, e, j) == Bind(NotOwn(m, e, j), LAMBDA o : Done(o.m, o.r, j))
\* extend()'s C stream (PyTimelog_extend :2654-2883, its loop :2775-2883) over an input whose code raises at chunk k (shape) or that ends
\* after NChunks chunks (none). Chunk i's batch can fail with TL_ENOMEM and store nothing (:2814, :2818). A signal
\* can come after chunk i is stored: in its backpressure wait (:1279, tl_py_finish_batch_insert :2599-2604, the chunk
\* counted at :2823), or at :2833 when the input is not a generator, as the iterator over a sized input's checked list is.
Stream(m, shape, k) ==
  LET last == IF shape = "none" THEN NChunks ELSE k
      early == UNION {Bind(Faults(m, "chunk " \o ToString(i), {"A", "Ash"}),
                           LAMBDA f : StreamErr(f.m, Raised(f.r), i - 1))
                      \cup Bind(Faults(m, "signal after chunk " \o ToString(i), SigKinds),
                              LAMBDA f : StreamErr(f.m, Raised(f.r), i))
                      : i \in 1..last}
      input == IF shape = "none" THEN {} ELSE Bind(InputErr(m, shape), LAMBDA i : StreamErr(i.m, i.r, k))
      ends == IF shape # "none" THEN {}
              ELSE Bind(Faults(m, "signal at the end", SigKinds),   \* :2779
                        LAMBDA f : StreamErr(f.m, Raised(f.r), NChunks))
                   \cup Done(m, OK, NChunks) \cup OwnBusy(m, NChunks)   \* :2865
                   \cup {[m |-> f.m, r |-> [out |-> Raised(f.r), stored |-> NChunks]]
                        : f \in Faults(m, "signal after the call", SigKinds)}
  IN early \cup input \cup ends

\* extend()'s close path (__init__.py:504-516) under insert_on_error=True with a row skipped: the C stream's own
\* error at chunk k, the unit warning raised as an error (py_timelog.c:2797), noted; then stream.close() runs the skip
\* warning (__init__.py:430-435), which as an error, or its showwarning hook's error, replaces it (F-269, F-271).
Close(m, shape, k) ==
  Bind(StreamErr(m, Fresh("Gen"), k), LAMBDA s :
  Bind(IF shape = "none" THEN Ret(s.m, Fresh("Gen")) ELSE InputErr(s.m, shape), LAMBDA c :
    IF Variant = "F269" THEN Done(c.m, c.r, k)
    ELSE Bind(FacadeRenote(c.m, c.r, s.r.out, TRUE), LAMBDA o : Done(o.m, o.r, k))))

RunCall(m, kind, shape, k) ==
  CASE kind \in {"append", "bulk", "delC"} ->   \* append py_timelog.c:2465, :2480, :2511; bulk_append :4259; deletes :3263, :3289
         IF shape = "none" THEN Write1(m)
         ELSE Bind(InputErr(m, shape), LAMBDA i : Bind(NotOwn(i.m, i.r, 0), LAMBDA o : Done(o.m, o.r, 0)))
    [] kind = "delF" ->
         IF shape = "none" THEN Write1(m)
         ELSE Bind(InputErr(m, shape), LAMBDA i : Bind(FacadeDelete(i.m, i.r), LAMBDA o : Done(o.m, o.r, 0)))
    [] kind = "extStream" -> Stream(m, shape, k)   \* the input's error through the facade's generator, or the unit
                                                    \* warning's hook in the C stream (py_timelog.c:2797); extend()'s
                                                    \* except clause re-raises it (__init__.py:504-516)
    [] kind = "extSized" ->   \* a sized input, checked whole before a row is stored (__init__.py:499-503, :558-562)
         Bind(InputErr(m, shape), LAMBDA i : Bind(FacadeRenote(i.m, i.r, NULL, FALSE), LAMBDA o : Done(o.m, o.r, 0)))
    [] kind = "extClose" -> Close(m, shape, k)

\* A signal in the facade's own frame (__init__.py:453-516, :737-779; _api.py:95-136), where its bytecode checks for
\* one: as it starts, before anything is stored, or in an except clause after the C part raised, between the calls
\* there, before its raise. The handler's exception replaces the error; the rows stay as the C part stored them.
FrameSig(m, kind, res) ==
  IF kind \notin ExtendKinds \cup {"delF"} THEN res
  ELSE res
       \cup {[m |-> f.m, r |-> [out |-> Raised(f.r), stored |-> 0]] : f \in Faults(m, "signal as the facade starts", SigKinds)}
       \cup UNION {{[m |-> f.m, r |-> [out |-> Raised(f.r), stored |-> x.r.stored]]
                    : f \in Faults(x.m, "signal in the facade's except clause", SigKinds)} : x \in {y \in res : y.r.out # OK}}
\* CPython's own unwinding under memory exhaustion (docs, "Memory exhaustion, CPython"; F-263, F-277): as the outcome
\* passes the facade's frame or the caller's, a failed allocation puts a MemoryError, CPython's shared one or a
\* SystemError in its place, without its note; the rows stay as stored.
Unwind(res) ==
  res \cup UNION {{[m |-> f.m, r |-> [out |-> Raised(f.r), stored |-> x.r.stored]]
                   : f \in Faults(x.m, "CPython unwinds the outcome", {"A", "Ash", "Asys"})} : x \in {y \in res : y.r.out # OK}}
Run(m, kind, shape, k) == Unwind(FrameSig(m, kind, RunCall(m, kind, shape, k)))

Valid(kind, shape, k) ==
  CASE kind \in {"append", "bulk", "delC", "delF"} -> k = 0
    [] kind = "extSized" -> k = 0 /\ shape # "none"
    [] kind = "extStream" -> shape = "none" => k = NChunks
    [] kind = "extClose" -> TRUE

\* Rows of the call's input in chunks: an input that fails had more than it stored
Rows(kind, shape) == CASE kind = "extClose" -> NChunks + 1
                          [] kind \in ExtendKinds -> IF shape = "none" THEN NChunks ELSE NChunks + 1
                          [] OTHER -> 1

-----------------------------------------------------------------------------
(* The loader, docs/errors-and-retry-semantics.md: "Retry by Call" (:83-97), memory exhaustion, the stack's  *)
(* end and Ctrl-C (:145-184), and the recipe (:186-215).                                                     *)

RECURSIVE AllExt(_, _), MemExt(_, _), HasBusy(_, _)
\* the extend() notes on e and on every member, as an except* loader reads them, the error's own first
AllExt(pool, e) == LET x == Cur(pool, e) IN SelectSeq(x.notes, IsExt) \o MemExt(pool, x.mem)
MemExt(pool, ms) == IF ms = <<>> THEN <<>> ELSE AllExt(pool, Head(ms)) \o MemExt(pool, Tail(ms))
HasBusy(pool, e) == LET x == Cur(pool, e) IN x.cls = "Busy" \/ \E i \in DOMAIN x.mem : HasBusy(pool, x.mem[i])

\* The docs' observable rule (:145-184): with no extend() note, count the window after a MemoryError or
\* SystemError from any write (RelaxEdge, :151-158), a RecursionError (RelaxStack, :169-173), a KeyboardInterrupt or
\* a signal handler's own exception (RelaxSig, :177-181), and after any other error of extend() (RelaxD6, :145-150,
\* :157-158 and :169-173). Each switch is one clause, split by class, so an outcome needs exactly one. A busy policy
\* other than "raise" only drops the write's own TimelogBusyError, so no clause names one (COORD-31).
Back(p, x) == \/ RelaxEdge /\ x.cls \in {"Mem", "Sys"}
              \/ RelaxStack /\ x.cls = "Rec"
              \/ RelaxSig /\ x.cls \in {"KI", "SigGen"}
              \/ RelaxD6 /\ p.kind \in ExtendKinds /\ x.cls \notin {"Mem", "Sys", "Rec", "KI", "SigGen"}
Believe(p, pool) ==
  LET x == Cur(pool, p.out)
      notes == AllExt(pool, p.out)
      back == notes = <<>> /\ Back(p, x)
  IN CASE p.out = OK -> p.n
       [] HasBusy(pool, p.out) -> p.n                    \* catch TimelogBusyError first: every row is stored
       [] p.kind \in ExtendKinds /\ notes # <<>> -> notes[1].n
       [] back -> p.stored                               \* count the window before and after the call
       [] OTHER -> 0

\* For traces: an error as a string, its pool name first, then its class, notes and members
NoteS(nt) == IF IsExt(nt) THEN "extend() note of " \o (IF nt.c = 0 THEN "another call" ELSE "call " \o ToString(nt.c))
                               \o ": " \o ToString(nt.n) \o " chunks"
             ELSE "a note of the caller's"
RECURSIVE NotesS(_), ErrS(_, _), MemS(_, _)
NotesS(ns) == IF ns = <<>> THEN "" ELSE NoteS(Head(ns)) \o (IF Tail(ns) = <<>> THEN "" ELSE "; " \o NotesS(Tail(ns)))
ErrS(p, e) == LET x == Cur(p, e) IN
  IF e = OK THEN "returned" ELSE
  (IF e.ref # "" THEN e.ref \o " " ELSE "") \o x.cls \o (IF x.held = "user" THEN " (held)" ELSE "")
  \o " [" \o NotesS(x.notes) \o "]" \o (IF x.mem = <<>> THEN "" ELSE " {" \o MemS(p, x.mem) \o "}")
MemS(p, ms) == IF ms = <<>> THEN "" ELSE ErrS(p, Head(ms)) \o (IF Tail(ms) = <<>> THEN "" ELSE ", " \o MemS(p, Tail(ms)))

VARIABLES calls, stored, believed, pending, pool, touched, badNote, last
vars == <<calls, stored, believed, pending, pool, touched, badNote, last>>

Init == /\ calls = 0
        /\ stored = [c \in 1..MaxCalls |-> 0]
        /\ believed = [c \in 1..MaxCalls |-> -1]
        /\ pending = {}
        /\ pool = <<>>
        /\ touched = FALSE
        /\ badNote = FALSE
        /\ last = <<>>

Call ==
  /\ calls < MaxCalls
  /\ \E kind \in Kinds, shape \in Shapes \cup {"none"}, k \in 0..NChunks :
       /\ Valid(kind, shape, k)
       /\ \E res \in Run([b |-> MaxFaults, pool |-> pool, touched |-> FALSE, log |-> <<>>, cid |-> calls + 1],
                          kind, shape, k) :
            LET c == calls + 1
                out == res.r.out
            IN /\ calls' = c
               /\ stored' = [stored EXCEPT ![c] = res.r.stored]
               /\ pool' = res.m.pool
               /\ touched' = (touched \/ res.m.touched)
               /\ badNote' = (badNote \/ \E nt \in Range(AllExt(res.m.pool, out)) : nt.c # c)
               /\ pending' = pending \cup {[c |-> c, kind |-> kind, n |-> Rows(kind, shape), out |-> out,
                                            stored |-> res.r.stored]}
               /\ last' = [call |-> c, kind |-> kind, input |-> shape, at |-> k, steps |-> res.m.log,
                           raised |-> ErrS(res.m.pool, out), stored |-> res.r.stored]
  /\ UNCHANGED believed

Load ==
  /\ \E p \in pending :
       /\ believed' = [believed EXCEPT ![p.c] = Believe(p, pool)]
       /\ pending' = pending \ {p}
  /\ UNCHANGED <<calls, stored, pool, touched, badNote, last>>

Next == Call \/ Load
Spec == Init /\ [][Next]_vars
View == <<calls, stored, believed, pending, pool, touched, badNote>>

LoaderExact == \A c \in 1..MaxCalls : believed[c] # -1 => believed[c] = stored[c]
NoForeignNote == ~badNote
HeldUnchanged == ~touched
=============================================================================
