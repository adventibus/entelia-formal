/-
  Entelia Engine — abstract semantics: the Engine program and the Runtime
  Source: `spec/engine.md` E10.3, E10.4.

  The Engine's checks are functions on Kernel states (`Conf`):
  - `ctx k a`: the job and context of executor `a` in `k` (a dispatch draft);
  - `chk k A r ev`: the Engine's validation of a proposal, giving the next Kernel state. `A` is
    the stored attempt (`none` for the Engine's own commits of `ω`);
  - `restore k i`: the state after restoring the prefix of length `i`;
  - `outbox k p`: the outbox entries of a boundary endpoint;
  - `omegaIn`, `omegaAck`, `admit`: the boundary's proposals and the association policy;
  - `allocOK k p χ`: endpoint `p`'s channel still has allocation `χ` in `k` (E6.1: a connection
    is valid only while the allocation its association recorded is current).
  Their contracts are in `Semantics/Contracts.lean`. The Store does not check Kernel legality.

  The Engine program keeps the form of E4.5: incarnation, fresh identifiers, pending requests,
  inbox and outbox; handlers and choices are functions and each issues at most one Store
  request. Three operations:
  - **Start** (`dispatch a k`): read `kst` and `head`, compute the draft, create the attempt
    with a fresh identifier, read it back and send `Execute` from the stored record;
  - **Commit** (on `Result(x, r, ev)`): read `kst`, `head` and the attempt; if `chk` gives `k'`,
    request `commit`, conditional on the head as read and the attempt still active and of the
    sender. This is one *validation round*;
  - **Failure**: if the commit did not apply and the origin may still commit, start another
    validation round on the new state (the computation is not repeated); otherwise fail the
    attempt. If `chk` rejects, fail the attempt.
  Commits of `ω` (User input and acknowledgement) and restores follow the same read, check,
  submit pattern.

  Every step does a bounded amount of control work, apart from the checks themselves (whose
  cost is the `Cost` contract): pending requests are a finite map from tags to purposes, read
  and updated by one map operation each; which inbox entry is handled and which outbox entry is
  sent are nondeterministic choices, not searches; a delivery sends at most `outB` entries of
  the outbox, and later entries are delivered by later choices, after acknowledged entries
  leave the outbox.
-/

import Entelia.Engine.Semantics.Store

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable (Sid Auth WId UId : Type)

/-- A dispatch draft: the job and the context. -/
structure Draft where
  job : CreRef × Stamp
  ctx : LCtx Sid Auth

/-- E10.4: the Engine's checks and the boundary policy. `k₀` is the genesis Kernel state. -/
structure Conf where
  ctx : KSt Sid Auth → CreRef → Option (Draft Sid Auth)
  chk : KSt Sid Auth → Option (LAtt Sid Auth WId) → LRes Sid Auth → Ev → Option (KSt Sid Auth)
  restore : KSt Sid Auth → Nat → Option (KSt Sid Auth)
  outbox : KSt Sid Auth → Ref Id → List (Nat × Blob)
  omegaIn : LAssoc UId → Nat → Blob → LRes Sid Auth
  omegaAck : LAssoc UId → Nat → LRes Sid Auth
  admit : UId → Blob → Option (Ref Id × EventRef × Bool)
  allocOK : KSt Sid Auth → Ref Id → EventRef → Bool
  outB : Nat
  k₀ : KSt Sid Auth

/-- Where a result comes from: an attempt of a Worker, or a User connection (input or
    acknowledgement) with the association read. -/
inductive Origin where
  | worker (x : Id) (k : WId)
  | user (l : UId) (κ : Id) (A : LAssoc UId) (seq : Nat) (input : Bool)

/-- What a pending Store request is for. -/
inductive Purpose where
  | start (a : CreRef) (k : WId)
  | create (x : Id) (A : LAtt Sid Auth WId)
  | resend (x : Id)
  | val (o : Origin WId UId) (r : LRes Sid Auth) (ev : Ev)
  | commit (o : Origin WId UId) (r : LRes Sid Auth) (ev : Ev)
  | failRd (x : Id) (k : Option WId)
  | failTx (x : Id) (k : WId)
  | uopen (κ : Id) (l : UId)
  | umsg (l : UId) (m : Msg Sid Auth)
  | restoreRd (i : Nat) (κ : Id) (l : UId)
  | restoreTx
  | out (κ : Id)
  | close
  | eclose (κ : Id)
  | ecloseTx (κ : Id) (l : UId)

/-- The Engine's local state. Nothing in it is authoritative. Pending requests are a finite
    map from sequence numbers to purposes (finitely many are ever defined: one per request). -/
structure EState where
  ι : Nat
  seq : Nat
  pend : Nat → Option (Purpose Sid Auth WId UId)
  inbox : List (Addr (Mid WId UId) × RContent Sid Auth WId UId)
  out : List (Addr (Mid WId UId) × RContent Sid Auth WId UId)

/-- Scheduling choices. There is no collection at this level. -/
inductive Choice where
  | dispatch (a : CreRef) (k : WId)
  | resend (x : Id)
  | timeout (x : Id)
  | deliver (κ : Id)
  | close (κ : Id)
  | recover (t : Nat)

variable {Sid Auth WId UId}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "TX" => Txn Key (Val Sid Auth WId UId)
local notation "St" => AStore Sid Auth WId UId
local notation "ES" => EState Sid Auth WId UId

def EState.init (ι : Nat) : EState Sid Auth WId UId := ⟨ι, 1, fun _ => none, [], []⟩

namespace EState

/-- Issue a Store request with a fresh tag. -/
def req (x : ES) (π : Purpose Sid Auth WId UId) (T : TX) : ES :=
  { x with pend := fun n => if n = x.seq then some π else x.pend n, out := (.store, .req (x.ι, x.seq) T) :: x.out,
           seq := x.seq + 1 }

/-- Send a message to a machine. -/
def say (x : ES) (j : Mid WId UId) (m : Msg Sid Auth) : ES :=
  { x with out := (.mach j, .msg m) :: x.out }

/-- A fresh identifier `(ι, seq)`. -/
def fresh (x : ES) : Id × ES := ((x.ι, x.seq), { x with seq := x.seq + 1 })

/-- Remove the pending entry of sequence number `n`. -/
def drop (x : ES) (n : Nat) : ES := { x with pend := fun m => if m = n then none else x.pend m }

end EState

/-! ## Transactions (E10.3) -/

/-- A read-only transaction. -/
def readTx (ks : List Key) : TX := ⟨ks, fun _ => true, []⟩

/-- The head holds token `τ`. -/
def headIs (ρ : St) (τ : Nat × Nat) : Bool := decide (tokOf (ρ .head) = some τ)

/-- Attempt `x` is of Worker `k` with status `st`. -/
def attIs (ρ : St) (x : Id) (k : WId) (st : Status) : Bool :=
  decide ((attOf (ρ (.att x))).map (·.worker) = some k) && decide (statusOf (ρ (.ast x)) = some st)

/-- Connection `κ` is open and of User `l`. -/
def assocIs (ρ : St) (κ : Id) (l : UId) : Bool :=
  decide ((assocOf (ρ (.assoc κ))).map (·.user) = some l)

/-- Create attempt `x`: its keys are absent. -/
def txCreate (x : Id) (A : LAtt Sid Auth WId) : TX :=
  ⟨[.att x, .ast x],
   fun ρ => decide (ρ (.att x) = none) && decide (ρ (.ast x) = none),
   [(.att x, some (.att A)), (.ast x, some (.status .active))]⟩

/-- The keys an origin's condition reads. -/
def originKeys : Origin WId UId → List Key
  | .worker x _ => [.att x, .ast x]
  | .user _ κ _ _ _ => [.assoc κ]

/-- The origin may still commit: the attempt is active and of its Worker, or the connection is
    open and of its User. -/
def originOK (ρ : St) : Origin WId UId → Bool
  | .worker x k => attIs ρ x k .active
  | .user l κ _ _ _ => assocIs ρ κ l

/-- The origin's writes: a Worker's attempt becomes committed. -/
def originW : Origin WId UId → List (Key × Option (Val Sid Auth WId UId))
  | .worker x _ => [(.ast x, some (.status .committed))]
  | .user .. => []

/-- Commit `k'` from origin `o`, conditional on the head as read and the origin. One write of
    the Kernel state, the token and the attempt's status. -/
def txCommit (o : Origin WId UId) (τ : Nat × Nat) (k' : KSt Sid Auth) : TX :=
  ⟨[.kst, .head] ++ originKeys o,
   fun ρ => headIs ρ τ && originOK ρ o,
   [(.kst, some (.kst k')), (.head, some (tokVal (tok k')))] ++ originW o⟩

/-- Fail attempt `x` of Worker `k` while active. -/
def txFail (x : Id) (k : WId) : TX :=
  ⟨[.att x, .ast x], fun ρ => attIs ρ x k .active, [(.ast x, some (.status .failed))]⟩

/-- Open connection `κ`: its key is absent. -/
def txAssoc (κ : Id) (A : LAssoc UId) : TX :=
  ⟨[.assoc κ], fun ρ => decide (ρ (.assoc κ) = none), [(.assoc κ, some (.assoc A))]⟩

/-- Close connection `κ` of User `l`: a tombstone, never deleted. -/
def txClose (κ : Id) (l : UId) : TX :=
  ⟨[.assoc κ], fun ρ => assocIs ρ κ l, [(.assoc κ, some .closed)]⟩

/-- Restore to `k'`, conditional on the head as read and an operator connection of `l`. -/
def txRestore (τ : Nat × Nat) (k' : KSt Sid Auth) (κ : Id) (l : UId) : TX :=
  ⟨[.kst, .head, .assoc κ],
   fun ρ => headIs ρ τ && assocIs ρ κ l &&
     decide ((assocOf (ρ (.assoc κ))).map (·.operator) = some true),
   [(.kst, some (.kst k')), (.head, some (tokVal (tok k')))]⟩

/-! ## The Engine program (E10.4) -/

section Program
variable (C : Conf Sid Auth WId UId)

/-- Start a validation round: read the Kernel state, the head and the origin's keys. -/
def startVal (x : ES) (o : Origin WId UId) (r : LRes Sid Auth) (ev : Ev) : ES :=
  x.req (.val o r ev) (readTx ([.kst, .head] ++ originKeys o))

/-- Fail a Worker's attempt after reading it; nothing for a User origin. -/
def failOrigin (x : ES) : Origin WId UId → ES
  | .worker xid k => x.req (.failRd xid (some k)) (readTx [.att xid, .ast xid])
  | .user .. => x

/-- Report success to the origin. -/
def okOrigin (x : ES) : Origin WId UId → ES
  | .worker xid k => x.say (.worker k) (.outcome xid .committed)
  | .user l κ _ seq input => if input then x.say (.user l) (.accepted κ seq) else x

/-- The stored attempt an origin's check uses. -/
def originAtt (ρ : St) : Origin WId UId → Option (LAtt Sid Auth WId)
  | .worker x _ => attOf (ρ (.att x))
  | .user .. => none

/-- A connection's association still has its allocation in `k`; nothing for an attempt (its
    context's allocations are checked by `chk`, through coverage). -/
def allocCur (k : KSt Sid Auth) : Origin WId UId → Bool
  | .worker .. => true
  | .user _ _ A _ _ => C.allocOK k A.p A.χ

/-- Validation (one round): with the state, token and origin read, check and request the
    commit; if the origin may no longer commit, or a connection's allocation is gone, or the
    check rejects, fail the origin. -/
def onVal (x : ES) (ρ : St) (o : Origin WId UId) (r : LRes Sid Auth) (ev : Ev) : ES :=
  match kstOf (ρ .kst), tokOf (ρ .head) with
  | some k, some τ =>
    if originOK ρ o && allocCur C k o then
      match C.chk k (originAtt ρ o) r ev with
      | some k' => x.req (.commit o r ev) (txCommit o τ k')
      | none => failOrigin x o
    else failOrigin x o
  | _, _ => x

/-- After a commit request. Applied now, or by an earlier copy (the attempt is committed):
    report success. Otherwise, while the origin may still commit, start another round on the
    new state; else fail. -/
def afterCommit (x : ES) (applied : Bool) (ρ : St) (o : Origin WId UId) (r : LRes Sid Auth)
    (ev : Ev) : ES :=
  let done : Bool := match o with
    | .worker xid k => attIs ρ xid k .committed
    | .user .. => false
  if applied || done then okOrigin x o
  else if originOK ρ o then startVal x o r ev
  else failOrigin x o

/-- Continue purpose `π` with the values read `ρ` and whether the writes were `applied`. -/
def respond (x : ES) (π : Purpose Sid Auth WId UId) (ρ : St) (applied : Bool) : ES :=
  match π with
  | .start a k =>
    match kstOf (ρ .kst) with
    | some kk =>
      match C.ctx kk a with
      | some D => let (xid, x1) := x.fresh; x1.req (.create xid ⟨D.job, k, D.ctx⟩) (txCreate xid ⟨D.job, k, D.ctx⟩)
      | none => x
    | none => x
  | .create xid _ => if applied then x.req (.resend xid) (readTx [.att xid, .ast xid]) else x
  | .resend xid =>
    match attOf (ρ (.att xid)), statusOf (ρ (.ast xid)) with
    | some A, some .active => x.say (.worker A.worker) (.execute xid A.ctx)
    | _, _ => x
  | .val o r ev => onVal C x ρ o r ev
  | .commit o r ev => afterCommit x applied ρ o r ev
  | .failRd xid k? =>
    match attOf (ρ (.att xid)), statusOf (ρ (.ast xid)) with
    | some A, some st =>
      if st = .active ∧ (k? = none ∨ k? = some A.worker) then
        x.req (.failTx xid A.worker) (txFail xid A.worker)
      else
        match k? with
        | some k => x.say (.worker k) (.outcome xid
            (if A.worker = k then (match st with
              | .committed => .committed | .failed => .failed | .active => .unknown) else .unknown))
        | none => x
    | _, _ =>
      match k? with
      | some k => x.say (.worker k) (.outcome xid .unknown)
      | none => x
  | .failTx xid k => if applied then x.say (.worker k) (.outcome xid .failed) else x
  | .uopen κ l => if applied then x.say (.user l) (.opened κ) else x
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
          | .usend _ seq b => startVal x (.user l κ A seq true) (C.omegaIn A seq b) ⟨[], []⟩
          | .ack _ seq => startVal x (.user l κ A seq false) (C.omegaAck A seq) ⟨[], []⟩
          | .uclose _ => x.req .close (txClose κ l)
          | .restore _ i =>
            if A.operator then x.req (.restoreRd i κ l) (readTx [.kst, .head, .assoc κ]) else x
          | _ => x
        else x
      | none => x
  | .restoreRd i κ l =>
    match kstOf (ρ .kst), tokOf (ρ .head) with
    | some kk, some τ =>
      match C.restore kk i with
      | some k' => x.req .restoreTx (txRestore τ k' κ l)
      | none => x
    | _, _ => x
  | .restoreTx => x
  | .out κ =>
    match assocOf (ρ (.assoc κ)), kstOf (ρ .kst) with
    | some A, some kk =>
      if C.allocOK kk A.p A.χ then
        ((C.outbox kk A.p).take C.outB).foldl (fun x e => x.say (.user A.user) (.deliver κ e.1 e.2)) x
      else x
    | _, _ => x
  | .close => x
  | .eclose κ =>
    match assocOf (ρ (.assoc κ)) with
    | some A => x.req (.ecloseTx κ A.user) (txClose κ A.user)
    | none => x
  | .ecloseTx κ l => if applied then x.say (.user l) (.uclose κ) else x

/-- Handle a Store response; a denial reads nothing and applies nothing. -/
def onResp (x : ES) (π : Purpose Sid Auth WId UId) (res : Resp Key (Val Sid Auth WId UId)) : ES :=
  match res with
  | .ok ρ applied => respond C x π ρ applied
  | .denied => respond C x π (fun _ => none) false

/-- Find and remove the pending purpose of tag `t`. -/
def takePend (x : ES) (t : RTag) : Option (Purpose Sid Auth WId UId × ES) :=
  if t.1 = x.ι then
    match x.pend t.2 with
    | some π => some (π, x.drop t.2)
    | none => none
  else none

/-- Handle one inbox entry. -/
def handle (x : ES) : Addr (Mid WId UId) × RContent Sid Auth WId UId → ES
  | (.store, .resp t res) =>
    match takePend x t with
    | some (π, x1) => onResp C x1 π res
    | none => x
  | (.mach (.worker k), .msg m) =>
    match m with
    | .result xid r ev => startVal x (.worker xid k) r ev
    | .fail xid | .busy xid => x.req (.failRd xid (some k)) (readTx [.att xid, .ast xid])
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

/-- A scheduling choice. -/
def act (x : ES) : Choice WId → ES
  | .dispatch a k => x.req (.start a k) (readTx [.kst, .head])
  | .resend xid => x.req (.resend xid) (readTx [.att xid, .ast xid])
  | .timeout xid => x.req (.failRd xid none) (readTx [.att xid, .ast xid])
  | .deliver κ => x.req (.out κ) (readTx [.assoc κ, .kst])
  | .close κ => x.req (.eclose κ) (readTx [.assoc κ])
  | .recover t =>
    -- A request whose response may be lost: drop its pending entry. A commit is probed by a
    -- new validation round, whose own outcome decides.
    match x.pend t with
    | some π =>
      let x1 := x.drop t
      match π with
      | .commit o r ev => startVal x1 o r ev
      | _ => x1
    | none => x

/-- The abstract Engine machine. -/
def engineMachine : RMachine Sid Auth WId UId where
  X := ES
  init := EState.init
  tau x x' :=
    (∃ i₁ e i₂, x.inbox = i₁ ++ e :: i₂ ∧ x' = handle C { x with inbox := i₁ ++ i₂ } e) ∨
    (∃ ch, x' = act x ch)
  snd x a c x' := ∃ o₁ o₂, x.out = o₁ ++ (a, c) :: o₂ ∧ x' = { x with out := o₁ ++ o₂ }
  rcv x a c x' := x' = { x with inbox := x.inbox ++ [(a, c)] }

end Program

/-! ## The abstract Runtime -/

/-- The machines: the Engine, Workers `W k`, Users `U l`. -/
def machines (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
    (U : UId → RMachine Sid Auth WId UId) : Mid WId UId → RMachine Sid Auth WId UId
  | .engine => engineMachine C
  | .worker k => W k
  | .user l => U l

/-- The abstract Runtime. Only the Engine may submit transactions; the Store starts at the
    genesis Kernel state. -/
def runtime (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
    (U : UId → RMachine Sid Auth WId UId) :
    System (Mid WId UId) (Msg Sid Auth) RTag Key (Val Sid Auth WId UId) where
  P := machines C W U
  allowed i _ := i = .engine
  s0 := genesis C.k₀

/-- The projection to the Kernel: the Kernel state the Store holds. -/
def proj {C : Conf Sid Auth WId UId} {W : WId → RMachine Sid Auth WId UId}
    {U : UId → RMachine Sid Auth WId UId} (d : SysState (runtime C W U)) : Option (KSt Sid Auth) :=
  kstOf (d.s .kst)

end Entelia.Engine.Semantics
