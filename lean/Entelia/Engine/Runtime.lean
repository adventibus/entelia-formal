/-
  Entelia Engine — the Engine program and the Runtime system
  Source: `spec/engine.md` E2.1, §4 (E4.1–E4.5), E5.3, §6, E7.3.

  The Engine is a machine of §1 whose program is given exactly:
  - its local state `EState` holds its incarnation, a sequence counter for fresh identifiers
    and request tags, pending Store requests with their purpose, an inbox and an outbox;
  - receiving appends to the inbox; sending removes one outbox entry;
  - a local step either handles one inbox entry (`handle`) or makes a scheduling choice
    (`act`). Both are functions: the Engine's only nondeterminism is which entry to handle,
    which choice to make, and which outbox entry to send.
  Every handler issues at most one Store request and a bounded number of messages.

  The Engine checks Kernel premises through its *Indexer* (`Conf`): read plans (`Query`)
  over its cache in the Store, which return an attempt draft, a commit plan or a restore
  target. The Engine itself builds every transaction, with its conditions: head as read,
  attempt still active, of its Worker and for the plan's job (or connection still open), staged
  objects still staged for the origin, reference counts as read, fresh version and fresh cache
  nodes absent. The Indexer's obligations are stated in
  `Engine/Obligations.lean`.

  The Runtime (`runtime`) is the system with one Engine, Workers and Users, where only the
  Engine may submit transactions (`allowed i T ↔ i = engine`).
-/

import Entelia.Engine.Representation

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable (Sid Auth WId UId : Type)

local notation "St" => Store Sid Auth WId UId
local notation "VV" => Val Sid Auth WId UId

/-! ## The Indexer interface -/

/-- A read plan: the next keys to read given the reads so far, or `none` when done; then the
    answer. Each read is one bounded read-only transaction. -/
structure Query (A : Type) where
  next : List (Store Sid Auth WId UId) → Option (List Key)
  answer : List (Store Sid Auth WId UId) → A

/-- A dispatch draft: job, context, objects the context names (E4.1). -/
structure Draft where
  job : CreRef × Id
  ctx : Ctx Sid Auth
  objs : List Id

/-- A commit plan (E4.3–E4.4) for a fresh version `v'` the Engine allocated before validating:
    the head it was validated against, the physical record, the job it commits (none for a
    User origin), the objects the record names with their reference counts as read, the staged
    objects it publishes, and the Indexer's cache root and new nodes `(v', i)`. -/
structure Plan where
  base : Id
  gen : Nat
  depth : Nat
  record : PRec Sid Auth
  job : Option (CreRef × Id)
  rcs : List (Id × Nat)
  staged : List Id
  idx : Option NodeId
  idxW : List (Nat × Node Sid Auth)

/-- Where a result comes from: an attempt of a Worker, or a User connection (input or
    acknowledgement), with the association read. -/
inductive Origin where
  | worker (x : Id) (k : WId)
  | user (l : UId) (κ : Id) (A : AssocRec UId) (seq : Nat) (input : Bool)

/-- The staging mark an origin's objects carry. -/
def Origin.mark : Origin WId UId → Mark
  | .worker x _ => .att x
  | .user _ κ _ _ _ => .conn κ

/-- The Engine's configuration: the Indexer's read plans and boundary functions, the
    association policy, and the initial cache. `valQ o r ev v'` validates for version `v'`. -/
structure Conf where
  ctxQ : CreRef → Query Sid Auth WId UId (Option (Draft Sid Auth))
  valQ : Origin WId UId → PRes Sid Auth → Ev → Id →
    Query Sid Auth WId UId (Option (Plan Sid Auth))
  restoreQ : Nat → Query Sid Auth WId UId (Option (Id × Nat × Id))
  outQ : AssocRec UId → Query Sid Auth WId UId (List (Nat × Blob))
  omegaIn : AssocRec UId → Nat → Id → PRes Sid Auth
  omegaAck : AssocRec UId → Nat → PRes Sid Auth
  admit : UId → Blob → Option (Ref Id × EventRef × Bool)
  idx0 : Option NodeId
  cache0 : List (Nat × Node Sid Auth)

/-! ## Engine state -/

/-- What a pending Store request is for, with the data needed to continue. -/
inductive Purpose where
  | ctx (a : CreRef) (k : WId) (reads : List (Store Sid Auth WId UId))
  | pin (x : Id) (A : AttRec Sid Auth WId)
  | create (x : Id) (A : AttRec Sid Auth WId)
  | resend (x : Id)
  | fetch (x o : Id) (k : WId)
  | stage (x : Id) (l : Nat) (o : Id) (k : WId)
  | val (o : Origin WId UId) (r : PRes Sid Auth) (ev : Ev) (v' : Id)
      (reads : List (Store Sid Auth WId UId))
  | commit (o : Origin WId UId) (r : PRes Sid Auth) (ev : Ev) (v' : Id) (P : Plan Sid Auth)
  | probe (o : Origin WId UId) (r : PRes Sid Auth) (ev : Ev) (v' : Id) (P : Plan Sid Auth)
  | failRd (x : Id) (k : Option WId)
  | failTx (x : Id) (k : WId)
  | uopen (κ : Id) (l : UId)
  | ustage (l : UId) (κ : Id) (A : AssocRec UId) (seq : Nat) (o : Id)
  | umsg (l : UId) (m : Msg Sid Auth)
  | restoreQ (i : Nat) (κ : Id) (l : UId) (reads : List (Store Sid Auth WId UId))
  | restoreTx
  | outA (κ : Id)
  | out (κ : Id) (A : AssocRec UId) (reads : List (Store Sid Auth WId UId))
  | close
  | eclose (κ : Id)
  | ecloseTx (κ : Id) (l : UId)
  | colObj1 (o : Id)
  | colObj2 (o : Id) (m : Mark)
  | colVer1 (v : Id)
  | colVer2 (v hv : Id) (η : Nat) (r : VerRec Sid Auth)
  | colAtt1 (x : Id)
  | colAtt2 (x : Id) (A : AttRec Sid Auth WId) (st : Status)
  | colTx

/-- E4.5: the Engine's local state. Nothing in it is authoritative. -/
structure EState where
  ι : Nat
  seq : Nat
  pend : List (Nat × Purpose Sid Auth WId UId)
  inbox : List (Addr (Mid WId UId) × RContent Sid Auth WId UId)
  out : List (Addr (Mid WId UId) × RContent Sid Auth WId UId)

/-- The Engine's scheduling choices (E4.5): dispatch, resend, timeout, delivery, closing a
    connection, recovering a request whose response may be lost, collection. -/
inductive Choice where
  | dispatch (a : CreRef) (k : WId)
  | resend (x : Id)
  | close (κ : Id)
  | recover (t : Nat)
  | timeout (x : Id)
  | deliver (κ : Id)
  | colObj (o : Id)
  | colVer (v : Id)
  | colAtt (x : Id)

variable {Sid Auth WId UId}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-- Initial state at incarnation `ι`. Sequence numbers start at 1; `(0, 0)` is genesis. -/
def EState.init (ι : Nat) : EState Sid Auth WId UId := ⟨ι, 1, [], [], []⟩

namespace EState

/-- Issue a Store request with a fresh tag. -/
def req (x : EState Sid Auth WId UId) (π : Purpose Sid Auth WId UId)
    (T : Txn Key (Val Sid Auth WId UId)) : EState Sid Auth WId UId :=
  { x with pend := (x.seq, π) :: x.pend, out := (.store, .req (x.ι, x.seq) T) :: x.out,
           seq := x.seq + 1 }

/-- Send a message to a machine. -/
def say (x : EState Sid Auth WId UId) (j : Mid WId UId) (m : Msg Sid Auth) :
    EState Sid Auth WId UId :=
  { x with out := (.mach j, .msg m) :: x.out }

/-- A fresh identifier `(ι, seq)`. -/
def fresh (x : EState Sid Auth WId UId) : Id × EState Sid Auth WId UId :=
  ((x.ι, x.seq), { x with seq := x.seq + 1 })

end EState

/-! ## Transactions the Engine builds

Every transaction re-checks in its condition what the Engine read before building it. Pinning
an object (attempt creation, commit) requires its reference count, as read, to be at least 1
unless the transaction publishes it from staging; collecting an object requires its count to
be 0. Both read the count, so they conflict and a pinned object is never collected. -/

/-- A read-only transaction. -/
def readTx (ks : List Key) : Txn Key (Val Sid Auth WId UId) := ⟨ks, fun _ => true, []⟩

/-- Reference counts are as read. -/
def rcsAsRead (ρ : Store Sid Auth WId UId) (rcs : List (Id × Nat)) : Bool :=
  rcs.all fun (o, c) => decide (cnt (ρ (.rc o)) = c)

/-- Attempt `x` exists, is of Worker `k`, and has status `st`. -/
def attIs (ρ : Store Sid Auth WId UId) (x : Id) (k : WId) (st : Status) : Bool :=
  (match attOf (ρ (.att x)) with | some B => decide (B.worker = k) | none => false) &&
  decide (statusOf (ρ (.ast x)) = some st)

/-- Connection `κ` exists and belongs to User `l`. -/
def assocIs (ρ : Store Sid Auth WId UId) (κ : Id) (l : UId) : Bool :=
  decide ((assocOf (ρ (.assoc κ))).map (·.user) = some l)

/-- E4.5 Dispatch: create attempt `x`, pinning its objects. The attempt identifier is unused
    (no record and no status) and every object is referenced. -/
def txCreate (x : Id) (A : AttRec Sid Auth WId) (rcs : List (Id × Nat)) :
    Txn Key (Val Sid Auth WId UId) :=
  ⟨[.att x, .ast x] ++ rcs.map (fun oc => .rc oc.1),
   fun ρ => (ρ (.att x)).isNone && (ρ (.ast x)).isNone && decide (rcs.map Prod.fst = A.objs) &&
     rcsAsRead ρ rcs && rcs.all (fun oc => decide (1 ≤ oc.2)),
   [(.att x, some (.att A)), (.ast x, some (.status .active))] ++
   rcs.map fun (o, c) => (.rc o, some (.count (c + 1)))⟩

/-- E5.3: stage object `o` with content `b` for active attempt `x` of Worker `k`. -/
def txStage (x : Id) (k : WId) (o : Id) (b : Blob) : Txn Key (Val Sid Auth WId UId) :=
  ⟨[.att x, .ast x, .obj o, .stage o, .rc o],
   fun ρ => attIs ρ x k .active && (blobOf (ρ (.obj o))).isNone &&
     (markOf (ρ (.stage o))).isNone && decide (cnt (ρ (.rc o)) = 0),
   [(.obj o, some (.blob b)), (.stage o, some (.ptr x))]⟩

/-- E6.2: stage a User's input `b` as object `o` for connection `κ` of User `l`. -/
def txStageU (κ : Id) (l : UId) (o : Id) (b : Blob) : Txn Key (Val Sid Auth WId UId) :=
  ⟨[.assoc κ, .obj o, .stage o, .rc o],
   fun ρ => assocIs ρ κ l && (blobOf (ρ (.obj o))).isNone &&
     (markOf (ρ (.stage o))).isNone && decide (cnt (ρ (.rc o)) = 0),
   [(.obj o, some (.blob b)), (.stage o, some (.conn κ))]⟩

/-- The keys an origin's commit reads. -/
def originKeys : Origin WId UId → List Key
  | .worker x _ => [.att x, .ast x]
  | .user _ κ _ _ _ => [.assoc κ]

/-- The origin is still entitled to commit: the attempt is active, of its Worker, for the
    plan's job; or the connection is open and of its User. -/
def originOK (ρ : Store Sid Auth WId UId) (o : Origin WId UId) (j : Option (CreRef × Id)) : Bool :=
  match o with
  | .worker x k =>
    attIs ρ x k .active &&
    (match attOf (ρ (.att x)) with | some B => decide (some B.job = j) | none => false)
  | .user l κ _ _ _ => assocIs ρ κ l && j.isNone

/-- The origin's writes: a committed attempt. -/
def originW : Origin WId UId → List (Key × Option (Val Sid Auth WId UId))
  | .worker x _ => [(.ast x, some (.status .committed))]
  | .user .. => []

/-- E4.4: the commit transaction for plan `P`, creating version `v'`. The cache writes are the
    nodes `(v', i)`, which must be absent. -/
def txCommit (o : Origin WId UId) (v' : Id) (P : Plan Sid Auth) :
    Txn Key (Val Sid Auth WId UId) :=
  ⟨[.head, .ver v'] ++ originKeys o ++ P.staged.map .stage ++ P.rcs.map (fun oc => .rc oc.1) ++
    P.idxW.map (fun e => .node (v', e.1)),
   fun ρ =>
     decide (headOf (ρ .head) = some (P.base, P.gen)) && (verOf (ρ (.ver v'))).isNone &&
     originOK ρ o P.job &&
     P.staged.all (fun so => decide (markOf (ρ (.stage so)) = some o.mark)) &&
     rcsAsRead ρ P.rcs &&
     P.rcs.all (fun oc => decide (1 ≤ oc.2) || P.staged.contains oc.1) &&
     P.idxW.all (fun e => (ρ (.node (v', e.1))).isNone),
   [(.ver v', some (.ver ⟨some P.base, P.depth + 1, some P.record, P.idx, P.rcs.map Prod.fst,
      (match o with | .worker x _ => some x | .user .. => none), P.job⟩)),
    (.pos (P.depth + 1), some (.ptr v')),
    (.head, some (.head v' P.gen))] ++
   originW o ++
   P.staged.map (fun so => (.stage so, none)) ++
   P.rcs.map (fun (so, c) => (.rc so, some (.count (c + 1)))) ++
   P.idxW.map (fun (i, n) => (.node (v', i), some (.node n)))⟩

/-- E4.5 Fail: fail active attempt `x` of Worker `k`. -/
def txFail (x : Id) (k : WId) : Txn Key (Val Sid Auth WId UId) :=
  ⟨[.att x, .ast x], fun ρ => attIs ρ x k .active, [(.ast x, some (.status .failed))]⟩

/-- E6.1: open connection `κ`; the key must never have been used. -/
def txAssoc (κ : Id) (A : AssocRec UId) : Txn Key (Val Sid Auth WId UId) :=
  ⟨[.assoc κ], fun ρ => (ρ (.assoc κ)).isNone, [(.assoc κ, some (.assoc A))]⟩

/-- Close connection `κ` of User `l`. The association is replaced by a tombstone, never
    deleted, so a duplicated open cannot bring it back. -/
def txClose (κ : Id) (l : UId) : Txn Key (Val Sid Auth WId UId) :=
  ⟨[.assoc κ], fun ρ => assocIs ρ κ l, [(.assoc κ, some .closed)]⟩

/-- E7.3: restore the prefix of length `i` for operator connection `κ` of User `l`: move the
    head to `pos i` and advance the generation. -/
def txRestore (v : Id) (η : Nat) (t : Id) (i : Nat) (κ : Id) (l : UId) :
    Txn Key (Val Sid Auth WId UId) :=
  ⟨[.head, .pos i, .ver t, .assoc κ],
   fun ρ => decide (headOf (ρ .head) = some (v, η)) && decide (ptrOf (ρ (.pos i)) = some t) &&
     (verOf (ρ (.ver t))).isSome &&
     decide ((assocOf (ρ (.assoc κ))).map (fun A => (A.user, A.operator)) = some (l, true)),
   [(.head, some (.head t (η + 1)))]⟩

/-- The keys and condition that make a staging mark stale: the attempt finished, or the
    connection closed. -/
def markKeys : Mark → List Key
  | .att x => [.ast x]
  | .conn κ => [.assoc κ]

def markStale (ρ : Store Sid Auth WId UId) : Mark → Bool
  | .att x => match statusOf (ρ (.ast x)) with
    | some .active => false
    | _ => true
  | .conn κ => (assocOf (ρ (.assoc κ))).isNone

/-- E5.3: collect object `o`, with no reference: staged with a stale mark `m`, or unstaged
    (`m = none`). -/
def txColObj (o : Id) (m : Option Mark) : Txn Key (Val Sid Auth WId UId) :=
  ⟨[.rc o, .stage o, .obj o] ++ (m.map markKeys).getD [],
   fun ρ => decide (cnt (ρ (.rc o)) = 0) && (blobOf (ρ (.obj o))).isSome &&
     decide (markOf (ρ (.stage o)) = m) &&
     (match m with | some mk => markStale ρ mk | none => true),
   [(.obj o, none), (.stage o, none), (.rc o, none)]⟩

/-- E5.3: collect version `v`, read as `r`, which is not an ancestor of head `(hv, η)`: deeper
    than the head, or not at its depth in `pos`. The condition checks all of it against the
    stored version (its depth and objects), and that the counts unpinned are those of its
    objects. -/
def txColVer (v hv : Id) (η : Nat) (r : VerRec Sid Auth) (p : Option Id)
    (rcs : List (Id × Nat)) : Txn Key (Val Sid Auth WId UId) :=
  ⟨[.head, .ver v, .pos r.depth, .ver hv] ++ rcs.map (fun oc => .rc oc.1),
   fun ρ => decide (headOf (ρ .head) = some (hv, η)) && decide ((verOf (ρ (.ver v))).map (fun r' => (r'.depth, r'.objs)) = some (r.depth, r.objs)) &&
     decide (ptrOf (ρ (.pos r.depth)) = p) &&
     (((verOf (ρ (.ver hv))).map (·.depth)).any (· < r.depth) || decide (p ≠ some v)) &&
     decide (rcs.map Prod.fst = r.objs) && rcsAsRead ρ rcs,
   (.ver v, none) :: rcs.map fun (o, c) => (.rc o, some (.count (c - 1)))⟩

/-- E5.3: release a finished attempt, unpinning its objects. The attempt record stays, so its
    identifier is never used again. -/
def txColAtt (x : Id) (st : Status) (rcs : List (Id × Nat)) : Txn Key (Val Sid Auth WId UId) :=
  ⟨[.att x, .ast x] ++ rcs.map (fun oc => .rc oc.1),
   fun ρ => decide (statusOf (ρ (.ast x)) = some st) && decide (st = .committed ∨ st = .failed) &&
     decide ((attOf (ρ (.att x))).map (·.objs) = some (rcs.map Prod.fst)) && rcsAsRead ρ rcs,
   (.ast x, some (.status .released)) :: rcs.map fun (o, c) => (.rc o, some (.count (c - 1)))⟩

/-! ## The Engine program -/

section Program
variable (C : Conf Sid Auth WId UId)

/-- Run a read plan: read the next keys, or finish with the answer. -/
def loop {A : Type} (x : EState Sid Auth WId UId) (q : Query Sid Auth WId UId A)
    (rs : List (Store Sid Auth WId UId)) (mk : List (Store Sid Auth WId UId) → Purpose Sid Auth WId UId)
    (fin : EState Sid Auth WId UId → A → EState Sid Auth WId UId) : EState Sid Auth WId UId :=
  match q.next rs with
  | some ks => x.req (mk rs) (readTx ks)
  | none => fin x (q.answer rs)

/-- After a dispatch draft: allocate the attempt and read the reference counts to pin. -/
def finCtx (k : WId) (x : EState Sid Auth WId UId) : Option (Draft Sid Auth) → EState Sid Auth WId UId
  | some D =>
    let (xid, x1) := x.fresh
    x1.req (.pin xid ⟨D.job, k, D.ctx, D.objs⟩) (readTx (D.objs.map .rc))
  | none => x

/-- After validation for version `v'`: commit the plan, or fail a Worker's attempt. -/
def finVal (o : Origin WId UId) (r : PRes Sid Auth) (ev : Ev) (v' : Id)
    (x : EState Sid Auth WId UId) : Option (Plan Sid Auth) → EState Sid Auth WId UId
  | some P => x.req (.commit o r ev v' P) (txCommit o v' P)
  | none =>
    match o with
    | .worker xid k => x.req (.failRd xid (some k)) (readTx [.att xid, .ast xid])
    | .user .. => x

/-- Start validating a result (E4.3): allocate the version identifier, then run the plan. -/
def startVal (x : EState Sid Auth WId UId) (o : Origin WId UId) (r : PRes Sid Auth) (ev : Ev) :
    EState Sid Auth WId UId :=
  let (v', x1) := x.fresh
  loop x1 (C.valQ o r ev v') [] (.val o r ev v') (finVal o r ev v')

/-- After a restore plan. -/
def finRestore (i : Nat) (κ : Id) (l : UId) (x : EState Sid Auth WId UId) :
    Option (Id × Nat × Id) → EState Sid Auth WId UId
  | some (v, η, t) => x.req .restoreTx (txRestore v η t i κ l)
  | none => x

/-- After an outbox plan: deliver each entry. -/
def finOut (κ : Id) (A : AssocRec UId) (x : EState Sid Auth WId UId) (es : List (Nat × Blob)) :
    EState Sid Auth WId UId :=
  es.foldl (fun x e => x.say (.user A.user) (.deliver κ e.1 e.2)) x

/-- Outcome reported for a status. A released attempt has finished; its outcome is no longer
    kept. -/
def outcomeOf : Status → Outcome
  | .active => .unknown
  | .committed => .committed
  | .failed => .failed
  | .released => .unknown

/-- After a commit request: `applied` and the values read at application (or by a probe).
    Applied now, or by an earlier copy (`ver v'` present): committed. Otherwise revalidate only
    while the origin may still commit; else start a fail read, which reports the outcome. -/
def afterCommit (x : EState Sid Auth WId UId) (applied : Bool) (ρ : Store Sid Auth WId UId)
    (o : Origin WId UId) (r : PRes Sid Auth) (ev : Ev) (v' : Id) (P : Plan Sid Auth) :
    EState Sid Auth WId UId :=
  if applied ∨ (verOf (ρ (.ver v'))).isSome then
    match o with
    | .worker xid k => x.say (.worker k) (.outcome xid .committed)
    | .user l κ _ seq input => if input then x.say (.user l) (.accepted κ seq) else x
  else if originOK ρ o P.job then startVal C x o r ev
  else
    match o with
    | .worker xid k => x.req (.failRd xid (some k)) (readTx [.att xid, .ast xid])
    | .user .. => x

/-- Continue purpose `π` with the values read `ρ` and whether the writes were `applied`. -/
def respond (x : EState Sid Auth WId UId) (π : Purpose Sid Auth WId UId) (ρ : Store Sid Auth WId UId)
    (applied : Bool) : EState Sid Auth WId UId :=
  match π with
  | .ctx a k rs => loop x (C.ctxQ a) (rs ++ [ρ]) (.ctx a k) (finCtx k)
  | .pin xid A =>
    let rcs := A.objs.map fun o => (o, cnt (ρ (.rc o)))
    x.req (.create xid A) (txCreate xid A rcs)
  | .create xid A =>
    -- Created: read the attempt back and send `Execute` from the stored record.
    if applied then x.req (.resend xid) (readTx [.att xid, .ast xid]) else x
  | .resend xid =>
    match attOf (ρ (.att xid)), statusOf (ρ (.ast xid)) with
    | some A, some .active => x.say (.worker A.worker) (.execute xid A.ctx)
    | _, _ => x
  | .fetch xid o k =>
    match attOf (ρ (.att xid)), statusOf (ρ (.ast xid)), blobOf (ρ (.obj o)) with
    | some A, some .active, some b =>
      if A.worker = k ∧ o ∈ A.objs then x.say (.worker k) (.object xid o b) else x
    | _, _, _ => x
  | .stage xid l o k => if applied then x.say (.worker k) (.staged xid l o) else x
  | .val o r ev v' rs => loop x (C.valQ o r ev v') (rs ++ [ρ]) (.val o r ev v') (finVal o r ev v')
  | .commit o r ev v' P => afterCommit C x applied ρ o r ev v' P
  | .probe o r ev v' P => afterCommit C x false ρ o r ev v' P
  | .failRd xid k? =>
    match attOf (ρ (.att xid)), statusOf (ρ (.ast xid)) with
    | some A, some st =>
      if st = .active ∧ (k? = none ∨ k? = some A.worker) then
        x.req (.failTx xid A.worker) (txFail xid A.worker)
      else
        match k? with
        | some k =>
          x.say (.worker k) (.outcome xid (if A.worker = k then outcomeOf st else .unknown))
        | none => x
    | _, _ =>
      match k? with
      | some k => x.say (.worker k) (.outcome xid .unknown)
      | none => x
  | .failTx xid k =>
    if applied then (x.say (.worker k) (.cancel xid)).say (.worker k) (.outcome xid .failed) else x
  | .uopen κ l => if applied then x.say (.user l) (.opened κ) else x
  | .ustage l κ A seq o =>
    if applied then startVal C x (.user l κ A seq true) (C.omegaIn A seq o) ⟨[], []⟩ else x
  | .umsg l m =>
    let κ? : Option Id := match m with
      | .usend κ _ _ | .ack κ _ | .uclose κ | .restore κ _ => some κ
      | _ => none
    match κ? with
    | none => x
    | some κ =>
      match assocOf (ρ (.assoc κ)) with
      | some A =>
        if A.user = l then
          match m with
          | .usend _ seq b =>
            let (o, x1) := x.fresh
            x1.req (.ustage l κ A seq o) (txStageU κ l o b)
          | .ack _ seq => startVal C x (.user l κ A seq false) (C.omegaAck A seq) ⟨[], []⟩
          | .uclose _ => x.req .close (txClose κ l)
          | .restore _ i =>
            if A.operator then loop x (C.restoreQ i) [] (.restoreQ i κ l) (finRestore i κ l)
            else x
          | _ => x
        else x
      | none => x
  | .restoreQ i κ l rs => loop x (C.restoreQ i) (rs ++ [ρ]) (.restoreQ i κ l) (finRestore i κ l)
  | .restoreTx => x
  | .outA κ =>
    match assocOf (ρ (.assoc κ)) with
    | some A => loop x (C.outQ A) [] (.out κ A) (finOut κ A)
    | none => x
  | .out κ A rs => loop x (C.outQ A) (rs ++ [ρ]) (.out κ A) (finOut κ A)
  | .close => x
  | .eclose κ =>
    match assocOf (ρ (.assoc κ)) with
    | some A => x.req (.ecloseTx κ A.user) (txClose κ A.user)
    | none => x
  | .ecloseTx κ l => if applied then x.say (.user l) (.uclose κ) else x
  | .colObj1 o =>
    if cnt (ρ (.rc o)) = 0 ∧ (blobOf (ρ (.obj o))).isSome then
      match markOf (ρ (.stage o)) with
      | some m => x.req (.colObj2 o m) (readTx (markKeys m))
      | none => x.req .colTx (txColObj o none)
    else x
  | .colObj2 o m => if markStale ρ m then x.req .colTx (txColObj o (some m)) else x
  | .colVer1 v =>
    match headOf (ρ .head), verOf (ρ (.ver v)) with
    | some (hv, η), some r => x.req (.colVer2 v hv η r) (readTx ([.pos r.depth, .ver hv] ++ r.objs.map .rc))
    | _, _ => x
  | .colVer2 v hv η r =>
    let hd := ((verOf (ρ (.ver hv))).map (·.depth)).getD 0
    let p := ptrOf (ρ (.pos r.depth))
    if hd < r.depth ∨ p ≠ some v then
      x.req .colTx (txColVer v hv η r p (r.objs.map fun o => (o, cnt (ρ (.rc o)))))
    else x
  | .colAtt1 xid =>
    match attOf (ρ (.att xid)), statusOf (ρ (.ast xid)) with
    | some A, some st =>
      if st = .committed ∨ st = .failed then x.req (.colAtt2 xid A st) (readTx (A.objs.map .rc))
      else x
    | _, _ => x
  | .colAtt2 xid A st => x.req .colTx (txColAtt xid st (A.objs.map fun o => (o, cnt (ρ (.rc o)))))
  | .colTx => x

/-- Handle a Store response for purpose `π`; a denial reads nothing and applies nothing. -/
def onResp (x : EState Sid Auth WId UId) (π : Purpose Sid Auth WId UId)
    (res : Resp Key (Val Sid Auth WId UId)) : EState Sid Auth WId UId :=
  match res with
  | .ok ρ applied => respond C x π ρ applied
  | .denied => respond C x π (fun _ => none) false

/-- Find and remove the pending purpose of tag `t`. -/
def takePend (x : EState Sid Auth WId UId) (t : RTag) :
    Option (Purpose Sid Auth WId UId × EState Sid Auth WId UId) :=
  if t.1 = x.ι then
    match x.pend.find? (fun e => decide (e.1 = t.2)) with
    | some e => some (e.2, { x with pend := x.pend.filter fun e' => decide (e'.1 ≠ t.2) })
    | none => none
  else none

/-- E4.5: handle one inbox entry. A response of another incarnation, or with no pending
    purpose, is discarded. -/
def handle (x : EState Sid Auth WId UId) :
    Addr (Mid WId UId) × RContent Sid Auth WId UId → EState Sid Auth WId UId
  | (.store, .resp t res) =>
    match takePend x t with
    | some (π, x1) => onResp C x1 π res
    | none => x
  | (.mach (.worker k), .msg m) =>
    match m with
    | .register _ => x.say (.worker k) .registered
    | .result xid r ev => startVal C x (.worker xid k) r ev
    | .fail xid | .busy xid => x.req (.failRd xid (some k)) (readTx [.att xid, .ast xid])
    | .fetch xid o => x.req (.fetch xid o k) (readTx [.att xid, .ast xid, .obj o])
    | .put xid l b => let (o, x1) := x.fresh; x1.req (.stage xid l o k) (txStage xid k o b)
    | _ => x
  | (.mach (.user l), .msg m) =>
    match m with
    | .uopen cred =>
      match C.admit l cred with
      | some (p, χ, op) => let (κ, x1) := x.fresh; x1.req (.uopen κ l) (txAssoc κ ⟨l, p, χ, op⟩)
      | none => x
    | .usend κ _ _ | .ack κ _ | .uclose κ | .restore κ _ => x.req (.umsg l m) (readTx [.assoc κ])
    | _ => x
  | _ => x

/-- E4.5: a scheduling choice. -/
def act (x : EState Sid Auth WId UId) : Choice WId → EState Sid Auth WId UId
  | .dispatch a k => loop x (C.ctxQ a) [] (.ctx a k) (finCtx k)
  | .resend xid => x.req (.resend xid) (readTx [.att xid, .ast xid])
  | .close κ => x.req (.eclose κ) (readTx [.assoc κ])
  | .recover t =>
    -- A request whose response may be lost: drop its pending entry (a late response is then
    -- discarded). A commit is probed: its version and origin are read, and the outcome is
    -- handled as for a commit that did not apply now.
    match x.pend.find? (fun e => decide (e.1 = t)) with
    | some (_, π) =>
      let x1 := { x with pend := x.pend.filter fun e => decide (e.1 ≠ t) }
      match π with
      | .commit o r ev v' P => x1.req (.probe o r ev v' P) (readTx (.ver v' :: originKeys o))
      | _ => x1
    | none => x
  | .timeout xid => x.req (.failRd xid none) (readTx [.att xid, .ast xid])
  | .deliver κ => x.req (.outA κ) (readTx [.assoc κ])
  | .colObj o => x.req (.colObj1 o) (readTx [.rc o, .stage o, .obj o])
  | .colVer v => x.req (.colVer1 v) (readTx [.head, .ver v])
  | .colAtt xid => x.req (.colAtt1 xid) (readTx [.att xid, .ast xid])

/-- E4.5: the Engine machine `P_E`. -/
def engineMachine : RMachine Sid Auth WId UId where
  X := EState Sid Auth WId UId
  init := EState.init
  tau x x' :=
    (∃ i₁ e i₂, x.inbox = i₁ ++ e :: i₂ ∧ x' = handle C { x with inbox := i₁ ++ i₂ } e) ∨
    (∃ ch, x' = act C x ch)
  snd x a c x' := ∃ o₁ o₂, x.out = o₁ ++ (a, c) :: o₂ ∧ x' = { x with out := o₁ ++ o₂ }
  rcv x a c x' := x' = { x with inbox := x.inbox ++ [(a, c)] }

end Program

/-! ## The Runtime system (E2.1) -/

/-- The machines of the Runtime: the Engine, Workers `W k`, Users `U l`. -/
def machines (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
    (U : UId → RMachine Sid Auth WId UId) : Mid WId UId → RMachine Sid Auth WId UId
  | .engine => engineMachine C
  | .worker k => W k
  | .user l => U l

/-- E2.1: the Entelia Runtime. Only the Engine may submit transactions. -/
def runtime (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
    (U : UId → RMachine Sid Auth WId UId) :
    System (Mid WId UId) (Msg Sid Auth) RTag Key (Val Sid Auth WId UId) where
  P := machines C W U
  allowed i _ := i = .engine
  s0 := genesisStore C.idx0 C.cache0

end Entelia.Engine
