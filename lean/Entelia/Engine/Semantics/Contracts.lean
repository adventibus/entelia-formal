/-
  Entelia Engine — abstract semantics: the Engine's contracts
  Source: `spec/engine.md` E10.5.

  The Engine's checks are functions on Kernel states, so their contracts are stated in Kernel
  terms directly, with no reads, histories or agreement:
  - `ChkSound`: a check that gives `k'` is one Kernel commit of the proposal from `k`, in a mode
    admitting it; for an attempt it also commits the attempt's job, with a stamp current in `k`,
    within the attempt's context: every endpoint named, the kind's included, is a context
    endpoint whose channel keeps its recorded allocation in `k` (former `ValSound`,
    `ValFaithful`, `ValStamp`, `ValWindow`);
  - `ChkComplete`: an admissible Kernel commit with a bounded proposal, covered by the context,
    with a current stamp and acceptable evidence, is found by the check;
  - `CtxSpec`: a draft is committed data of the executor in `k`; `CtxComplete`: a live executor
    has a draft;
  - `RestoreSound`, `RestoreComplete`: a restore is the Kernel restore to the requested prefix,
    and every authorized restore is found;
  - `BoundarySafe`, `OutSound`: the boundary's proposals act as `ω` on the connection's endpoint,
    endpoints are not shared by Users, and delivered entries are outbox entries;
  - `GenesisOK`: the Store starts at the Kernel's initial state;
  - `CostBounded`: the work of each check is bounded by a function of the size bound `B` of
    contexts, proposals and evidence alone: it does not depend on the Kernel state (the length
    of the journal) or on any Worker. An assumption of this level, discharged by the
    implementation refinement (E10.7).
  The trivial configuration, whose checks never answer, keeps every soundness contract
  (`trivial_contracts`); the witnesses of stage S7 must also keep the completeness contracts.
-/

import Entelia.Engine.Semantics.Runtime

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "KM" => KernelModel Id Id (Bag Sid Auth) Sid Auth Nat
local notation "Cf" => Conf Sid Auth WId UId

/-! ## Stamps (E3.3) -/

/-- The stamp of journal position `i`: the position and the generation of its record (`0` for
    genesis, position `0`). -/
def stampAt (J : List (LRec Sid Auth)) (i : Nat) : Stamp :=
  (i, match i with
      | 0 => 0
      | j + 1 => ((J[j]?).map (·.gen)).getD 0)

/-- Two raw states give executor `cre` the same envelopes. -/
def EnvSame (K : KM) (M M' : RawState4 Id Id (Bag Sid Auth)) (cre : CreRef) : Prop :=
  ∀ a d, d.cre = cre → (EnvAt K M a d ↔ EnvAt K M' a d)

/-- Position `i` of journal `J` changes executor `cre`: genesis, a record `cre` initiated, or a
    change of `cre`'s envelope. -/
def ChangesAt (K : KM) (J : List (LRec Sid Auth)) (cre : CreRef) (i : Nat) : Prop :=
  i ≤ J.length ∧
  (i = 0 ∨ (∃ j rec, i = j + 1 ∧ J[j]? = some rec ∧ rec.r.cre = cre) ∨
   (∃ j, i = j + 1 ∧ ¬ EnvSame K (replay K (J.take j)) (replay K (J.take (j + 1))) cre))

/-- `ν` is the stamp of `cre` in `k`: the stamp of the last position of the journal that
    changes `cre`. A job `(cre, ν)` is current while that position is still the last one. -/
def StampAt (K : KM) (k : KSt Sid Auth) (cre : CreRef) (ν : Stamp) : Prop :=
  ∃ i, ν = stampAt k.J i ∧ ChangesAt K k.J cre i ∧ ∀ j, i < j → ¬ ChangesAt K k.J cre j

/-! ## Contexts and coverage -/

/-- `u ≤ v` pointwise on bags. -/
def BagLe (u v : Bag Sid Auth) : Prop := ∀ a, u a ≤ v a

/-- Endpoints the kind names: a request's channel, a move's endpoints. -/
def kindRefs : Kind Id Sid Auth Nat (Bag Sid Auth) → List (Ref Id)
  | .ord (some d) => d.via.toList
  | .move (.dup q _) => [q]
  | .move (.xfer p q) => [p, q]
  | _ => []

/-- Channels the kind names: the channel a close ends. -/
def kindChans : Kind Id Sid Auth Nat (Bag Sid Auth) → List Id
  | .close e => [e]
  | _ => []

/-- Every endpoint proposal `r` names: its inputs, its outputs and those of its kind. -/
def resRefs (r : LRes Sid Auth) : List (Ref Id) := (r.V ++ r.W).map Prod.fst ++ kindRefs r.kind

/-- The context of attempt `A` covers proposal `r` in state `k` (E4.3 checks 3–4): every endpoint
    `r` names, those of its kind included, is one of the context's, and its channel still has
    the allocation the context recorded in `k`; every channel the kind closes is the channel of
    such an endpoint; every selected input is within the window of its endpoint. -/
def Covers (K : KM) (k : KSt Sid Auth) (A : LAtt Sid Auth WId) (r : LRes Sid Auth) : Prop :=
  (∀ p ∈ resRefs r, ∃ χ, (p, χ) ∈ A.ctx.eps ∧ ChanAlloc k.J χ p.chan) ∧
  (∀ e ∈ kindChans r.kind, ∃ p χ, (p, χ) ∈ A.ctx.eps ∧ p.chan = e ∧ ChanAlloc k.J χ e) ∧
  ∀ pv ∈ r.V, ∃ w, (pv.1, w) ∈ A.ctx.win ∧ BagLe pv.2 w

/-- Draft `D` is committed data of executor `a` in `k`: the job is `a`'s with its current stamp,
    the envelope is `a`'s, the endpoints are `a`'s with their allocations, and the window is
    present on each endpoint; the context names the state's token. -/
def CtxData (K : KM) (k : KSt Sid Auth) (a : CreRef) (D : Draft Sid Auth) : Prop :=
  D.job.1 = a ∧ StampAt K k a D.job.2 ∧ D.ctx.tok = tok k ∧
  ∃ u, EnvAt K k.M u D.ctx.env ∧ D.ctx.env.cre = a ∧
    (∀ pc ∈ D.ctx.eps, Owns k.M u pc.1 ∧ ChanAlloc k.J pc.2 pc.1.chan) ∧
    (∀ pw ∈ D.ctx.win, (∃ χ, (pw.1, χ) ∈ D.ctx.eps) ∧ Present k.M pw.1 pw.2)

/-- At most `B` selected inputs and outputs. -/
def BoundedL (B : Nat) (r : LRes Sid Auth) : Prop := r.V.length + r.W.length ≤ B

/-! ## The contracts (E10.5) -/

/-- Checks are sound: a check that gives `k'` is one Kernel commit of the proposal from `k`,
    when the mode admits the result for the attempt's context; for an attempt it commits the
    attempt's job, with a stamp current in `k`, within the context. -/
def ChkSound (K : KM) (C : Cf) (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop) : Prop :=
  ∀ k oA r ev k', C.chk k oA r ev = some k' → (∀ A, oA = some A → adm A.ctx r ev) →
    CommitOf K k r k' ∧
    ∀ A, oA = some A → r.cre = A.job.1 ∧ StampAt K k A.job.1 A.job.2 ∧ Covers K k A r

/-- Checks are complete: an admissible Kernel commit of a bounded proposal for an attempt,
    covered by its context, with a current stamp and acceptable evidence, is found. -/
def ChkComplete (K : KM) (C : Cf) (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop)
    (evOK : KSt Sid Auth → LRes Sid Auth → Ev → Prop) (B : Nat) : Prop :=
  ∀ k (A : LAtt Sid Auth WId) r ev k', CommitOf K k r k' → adm A.ctx r ev → evOK k r ev →
    BoundedL B r → r.cre = A.job.1 → StampAt K k A.job.1 A.job.2 → Covers K k A r →
    ∃ k'', C.chk k (some A) r ev = some k''

/-- Drafts are committed data of their executor. -/
def CtxSpec (K : KM) (C : Cf) : Prop :=
  ∀ k a D, C.ctx k a = some D → CtxData K k a D

/-- A live executor other than the boundary has a draft. `ω` is never dispatched to a Worker:
    `BoundarySafe` requires `ctx k ω = none`, so completeness excludes it. -/
def CtxComplete (K : KM) (C : Cf) : Prop :=
  ∀ (k : KSt Sid Auth) a u, a ≠ .omega → Live K k.M a u → ∃ D, C.ctx k a = some D

/-- Restores are Kernel restores to the requested prefix, which exists: `i` is at most the
    journal's length (`List.take` would otherwise silently keep the whole journal). -/
def RestoreSound (K : KM) (C : Cf) : Prop :=
  ∀ k i k', C.restore k i = some k' → Restore K k k' ∧ i ≤ k.J.length ∧ k'.J = k.J.take i

/-- Every authorized restore is found. -/
def RestoreComplete (K : KM) (C : Cf) : Prop :=
  ∀ (k : KSt Sid Auth) i, i ≤ k.J.length → K.recoveryAuthorized k.J i →
    ∃ k', C.restore k i = some k'

/-- A proposal of `ω` for association `A` (E6.1, E6.2): of `ω`; every endpoint it names, its
    kind's included, is the association's endpoint, and every channel its kind closes is that
    endpoint's; and unless the association may carry operator decisions, it is a plain
    ordinary commit (no request, no authority operation). -/
def ForAssoc (A : LAssoc UId) (r : LRes Sid Auth) : Prop :=
  r.cre = .omega ∧ (∀ p ∈ resRefs r, p = A.p) ∧ (∀ e ∈ kindChans r.kind, e = A.p.chan) ∧
  (A.operator = false → r.kind = .ord none)

/-- The boundary policy (E6.1, E6.2): proposals for a connection are for its association,
    distinct Users never get the same endpoint, and `ω` is never dispatched to a Worker (its
    computations run inside the Engine). -/
def BoundarySafe (C : Cf) : Prop :=
  (∀ (A : LAssoc UId) seq b, ForAssoc A (C.omegaIn A seq b)) ∧
  (∀ (A : LAssoc UId) seq, ForAssoc A (C.omegaAck A seq)) ∧
  (∀ l l' cred cred' p p' χ χ' op op', C.admit l cred = some (p, χ, op) →
    C.admit l' cred' = some (p', χ', op') → p = p' → l = l') ∧
  ∀ k, C.ctx k .omega = none

/-- The allocation check is sound: it accepts only a current allocation. -/
def AllocSound (C : Cf) : Prop :=
  ∀ k p χ, C.allocOK k p χ = true → ChanAlloc k.J χ p.chan

/-- The allocation check is complete: it accepts every current allocation. -/
def AllocComplete (C : Cf) : Prop :=
  ∀ (k : KSt Sid Auth) p χ, ChanAlloc k.J χ p.chan → C.allocOK k p χ = true

/-- Delivered entries are entries of the endpoint's outbox, for the boundary's outbox view. -/
def OutSound (C : Cf) (view : KSt Sid Auth → Ref Id → List (Nat × Blob)) : Prop :=
  ∀ k p e, e ∈ C.outbox k p → e ∈ view k p

/-- The Store starts at the Kernel's initial state. -/
def GenesisOK (K : KM) (C : Cf) : Prop := C.k₀ = K.init

/-- Results the mode admits for an origin in Store `s`: User results always; Worker results
    when the stored attempt's context admits them. -/
def AdmitIn (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop) (s : AStore Sid Auth WId UId) :
    Origin WId UId → LRes Sid Auth → Ev → Prop
  | .worker x _, r, ev => ∀ A, attOf (s (.att x)) = some A → adm A.ctx r ev
  | .user .., _, _ => True

/-- The soundness contracts needed for safety, in a mode admitting `adm`. -/
structure Contracts (K : KM) (C : Cf) (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop) : Prop where
  chk : ChkSound K C adm
  ctx : CtxSpec K C
  restore : RestoreSound K C
  boundary : BoundarySafe C
  alloc : AllocSound C
  genesis : GenesisOK K C

/-- The completeness contracts needed for recovery (E10.5, A-T8, A-T9). -/
structure Complete (K : KM) (C : Cf) (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop)
    (evOK : KSt Sid Auth → LRes Sid Auth → Ev → Prop) (B : Nat) : Prop where
  chk : ChkComplete K C adm evOK B
  ctx : CtxComplete K C
  restore : RestoreComplete K C
  alloc : AllocComplete C

/-! ## Cost (an assumption of this level) -/

/-- A cost model for the Engine's checks: the work of one `ctx`, one `chk`, one `restore` and
    one outbox read, Store reads and writes included. -/
structure Cost (Sid Auth WId : Type) where
  ctx : KSt Sid Auth → CreRef → Nat
  chk : KSt Sid Auth → Option (LAtt Sid Auth WId) → LRes Sid Auth → Ev → Nat
  restore : KSt Sid Auth → Nat → Nat
  out : KSt Sid Auth → Ref Id → Nat

/-- The size of evidence. -/
def Ev.size (ev : Ev) : Nat := ev.grants.length + ev.cert.length

/-- `Cost`: every check on inputs of size at most `B` costs at most `f B`, whatever the Kernel
    state and whatever any Worker did. Contexts are bounded by the drafts the Engine builds,
    so only proposals and evidence are measured here. -/
def CostBounded (c : Cost Sid Auth WId) (B : Nat) (f : Nat → Nat) : Prop :=
  (∀ k a, c.ctx k a ≤ f B) ∧
  (∀ k oA r ev, BoundedL B r → ev.size ≤ B → c.chk k oA r ev ≤ f B) ∧
  (∀ k i, c.restore k i ≤ f B) ∧ (∀ k p, c.out k p ≤ f B)

/-! ## The trivial configuration keeps every soundness contract -/

/-- A proposal of `ω` with no inputs or outputs. -/
def emptyRes : LRes Sid Auth := ⟨.omega, [], 0, [], .ord none⟩

/-- Checks that never answer, at the Kernel's initial state. -/
def trivialConf (K : KM) : Cf where
  ctx _ _ := none
  chk _ _ _ _ := none
  restore _ _ := none
  outbox _ _ := []
  omegaIn _ _ _ := emptyRes
  omegaAck _ _ := emptyRes
  admit _ _ := none
  allocOK _ _ _ := false
  outB := 0
  k₀ := K.init

theorem trivial_contracts (K : KM) (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop) :
    Contracts K (trivialConf (WId := WId) (UId := UId) K) adm where
  chk := by intro _ _ _ _ _ h; cases h
  ctx := by intro _ _ _ h; cases h
  restore := by intro _ _ _ h; cases h
  boundary := ⟨fun _ _ _ => ⟨rfl, by simp [trivialConf, emptyRes, resRefs, kindRefs],
      by simp [trivialConf, emptyRes, kindChans], fun _ => rfl⟩,
    fun _ _ => ⟨rfl, by simp [trivialConf, emptyRes, resRefs, kindRefs],
      by simp [trivialConf, emptyRes, kindChans], fun _ => rfl⟩,
    ⟨(by intro _ _ _ _ _ _ _ _ _ _ h; cases h), fun _ => rfl⟩⟩
  alloc := by intro _ _ _ h; cases h
  genesis := rfl

theorem trivial_outSound (K : KM) (view : KSt Sid Auth → Ref Id → List (Nat × Blob)) :
    OutSound (trivialConf (WId := WId) (UId := UId) K) view := by
  intro _ _ _ h; cases h

end Entelia.Engine.Semantics
