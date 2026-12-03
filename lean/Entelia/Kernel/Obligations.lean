/-
  Entelia Kernel — proof obligations (statements)
  Source: `spec/kernel.md` K8.2.

  The 13 obligations are stated here as propositions over a Kernel model `K`. Model existence
  (K-A1) and composition (K-B5) are obligations to supply one concrete model satisfying the
  statement (`Model.lean`, `Run.lean`). Two obligations that follow directly from the
  definitions are proved here: `k_A2` (Foundation simulation) and `commit_appends` (K6.3).
  K-B1 is proved for every model in `Realize.lean`, K-B2–K-B4 in `RealizeKinds.lean`.
-/

import Entelia.Kernel.Invariant

namespace Entelia.Kernel

open Entelia.Foundation

variable {U E C Sid Auth Name : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

local notation "Rec" => Record U E Sid Auth Name C
local notation "KSt" => KState U E C Sid Auth Name
local notation "KM" => KernelModel U E C Sid Auth Name
local notation "Kd" => Kind E Sid Auth Name C

/-! ## Model contracts and helpers -/

/-- Contracts of a model used by the obligations: injective envelope encoding. -/
def ModelContracts (K : KM) : Prop := Function.Injective K.enc

/-- The Kernel's `ℓ` admits every computation; `Adm` is what restricts (K-A1 model choice). -/
def EllTotal (K : KM) : Prop := ∀ x y, K.ℓ x y

def Kind.isProv : Kd → Prop | .prov _ _ _ => True | _ => False
def Kind.isRoot : Kd → Prop | .publish _ | .unpublish _ | .endorse _ | .bind _ => True | _ => False
def Kind.isExec : Kd → Prop
  | .ord _ | .move _ | .close _ | .issue _ _ | .revoke _ => True | _ => False
def Kind.isLifecycle : Kd → Prop | .rej _ _ | .term => True | _ => False
def Kind.isBind : Kd → Prop | .bind _ => True | _ => False
def Kind.isOrd : Kd → Prop | .ord _ => True | _ => False
def Kind.isClose : Kd → Prop | .close _ => True | _ => False
def Kind.isTerm : Kd → Prop | .term => True | _ => False

def TStep.isSpawn : TStep U E C → Prop | .spawn .. => True | _ => False

/-- Channel names a witness mentions. -/
def TStep.chans : TStep U E C → List E
  | .write p _ _ | .read p _ _ => [p.chan]
  | .spawn _ _ _ e _ | .redc e => [e]
  | .dup _ _ q f _ => [q.chan, f]
  | .xfer p q _ => [p.chan, q.chan]
  | _ => []

/-- Realizability of every admissible proposal of a class of kinds, from a valid state, for a
    model whose contracts hold and whose `ℓ` is total. -/
def RealizableFor [Infinite U] [Infinite E] (K : KM) (P : Kd → Prop) : Prop :=
  ModelContracts K → EllTotal K → ∀ k rp a d, Valid K k →
    GenAdm K k (inst K k rp) a d → AdmKind K k (inst K k rp) a d → P (inst K k rp).kind →
    ∃ k', CommitOf K k rp k'

/-- A finite run: consecutive Kernel steps. -/
def Chain (K : KM) : List KSt → Prop
  | [] => True
  | [_] => True
  | k :: k' :: rest => KStep K k k' ∧ Chain K (k' :: rest)

/-- Step `i` of the run commits record `rec` at journal index `idx`. -/
def Appends (K : KM) (tr : List KSt) (i : Nat) (rec : Rec) (idx : Nat) : Prop :=
  ∃ k k', tr[i]? = some k ∧ tr[i + 1]? = some k' ∧ Commit K k k' ∧
    k'.J = k.J ++ [rec] ∧ idx = k.J.length + 1

def CommitsKind (K : KM) (tr : List KSt) (P : Kd → Prop) : Prop :=
  ∃ i rec idx, Appends K tr i rec idx ∧ P rec.r.kind

def RestoresIn (K : KM) (tr : List KSt) : Prop :=
  ∃ (i : Nat) (k k' : KSt), tr[i]? = some k ∧ tr[i + 1]? = some k' ∧ Restore K k k'

/-! ## A. Model construction -/

/-- K4.1 genesis: exactly the boundary peer and Root, linked only by the boundary channel with
    empty payloads; Root is provider and root but not issuer, `ω` an issuer and trusted; the
    registry is empty. -/
def GenesisOK (K : KM) : Prop :=
  ∃ ω ρ dω dρ σ, ω ≠ ρ ∧
    EnvAt K K.M0 ω dω ∧ dω.cre = .omega ∧ EnvAt K K.M0 ρ dρ ∧ dρ.cre = .rho ∧
    (∀ x, x ∈ K.M0.2.dom ↔ x = ω ∨ x = ρ) ∧
    (∀ e, e ∈ K.M0.1.L ↔ e = K.boundary) ∧
    Owns K.M0 ω ⟨K.boundary, σ⟩ ∧ Owns K.M0 ρ ⟨K.boundary, σ.flip⟩ ∧
    Payload K.M0 ⟨K.boundary, .pos⟩ 0 ∧ Payload K.M0 ⟨K.boundary, .neg⟩ 0 ∧
    (K.spec dω.s).roles .issuer ∧ ¬ (K.spec dω.s).roles .root ∧
    (K.spec dρ.s).roles .provider ∧ (K.spec dρ.s).roles .root ∧ ¬ (K.spec dρ.s).roles .issuer ∧
    (∀ n, K.registry dρ.b n = none) ∧ CreRef.omega ∈ K.trusted0

/-- K-A1: the model's contracts hold, genesis has the K4.1 shape, and the initial state is valid. -/
def K_A1 (K : KM) : Prop := ModelContracts K ∧ GenesisOK K ∧ Valid K K.init

/-- K-A2: every forward commit is a finite `M5` path. -/
def K_A2 (K : KM) : Prop :=
  ∀ k k', Commit K k k' → (rawMachine5 K.ℓ).Steps k.proj k'.proj

/-! ## B. Functional realizability -/

/-- K-B1: provision (all six cases of K3.3, including RegisterNew). -/
def K_B1 [Infinite U] [Infinite E] (K : KM) : Prop := RealizableFor K Kind.isProv

/-- K-B2: publication, unpublication, endorsement, binding. -/
def K_B2 [Infinite U] [Infinite E] (K : KM) : Prop := RealizableFor K Kind.isRoot

/-- K-B3: ordinary execution, endpoint moves, closing, issuance, revocation. -/
def K_B3 [Infinite U] [Infinite E] (K : KM) : Prop := RealizableFor K Kind.isExec

/-- K-B4: rejection and termination. -/
def K_B4 [Infinite U] [Infinite E] (K : KM) : Prop := RealizableFor K Kind.isLifecycle

/-- K-B5: a concrete run from `k₀` that provides, binds, executes, closes, terminates, restores. -/
def K_B5 (K : KM) : Prop :=
  ∃ tr, tr.head? = some K.init ∧ Chain K tr ∧
    CommitsKind K tr Kind.isProv ∧ CommitsKind K tr Kind.isBind ∧ CommitsKind K tr Kind.isOrd ∧
    CommitsKind K tr Kind.isClose ∧ CommitsKind K tr Kind.isTerm ∧ RestoresIn K tr

/-! ## C. Semantic soundness -/

/-- K-C1: only provisions spawn, each met the provision contract at its commit, and every live
    executor is genesis or provisioned (K3.6). -/
def K_C1 (K : KM) : Prop :=
  ∀ k, Reach K k →
    (∀ rec ∈ k.J, (∃ t ∈ rec.w, TStep.isSpawn t) → Kind.isProv rec.r.kind) ∧
    (∀ i rec, k.J[i]? = some rec → Kind.isProv rec.r.kind →
      ∃ a d, GenAdm K ⟨replay K (k.J.take i), k.J.take i, rec.gen⟩ rec.r a d ∧
        AdmKind K ⟨replay K (k.J.take i), k.J.take i, rec.gen⟩ rec.r a d) ∧
    (∀ a d, EnvAt K k.M a d →
      d.cre = .omega ∨ d.cre = .rho ∨
      ∃ i rec rq g b0, k.J[i]? = some rec ∧ rec.r.kind = .prov rq g b0 ∧
        d.cre = .event ⟨rec.gen, i + 1, .creation⟩)

/-- K-C2: authority is grounded, and every record met its kind's premises (authorization,
    recorded request content and parties) at its commit. -/
def K_C2 (K : KM) : Prop :=
  ∀ k, Reach K k → AuthorityOK K k ∧
    ∀ i rec, k.J[i]? = some rec →
      ∃ a d, AdmKind K ⟨replay K (k.J.take i), k.J.take i, rec.gen⟩ rec.r a d

/-- K-C3: preservation by commit and restore, and the frame of a commit, for a model whose
    contracts hold and whose genesis is valid (a restore returns to an earlier state, whose
    validity the current state does not record). -/
def K_C3 (K : KM) : Prop :=
  ModelContracts K → Valid K K.init →
  (∀ k k', Valid K k → KStep K k k' → Valid K k') ∧
  (∀ k rp k', Valid K k → CommitOf K k rp k' →
    ∃ rec a, k'.J = k.J ++ [rec] ∧ Live K k.M rec.r.cre a ∧
      -- private data of existing executors change only for the initiator (and Root in termination)
      (∀ x, k.M.2.lookup x ≠ none → k'.M.2.lookup x ≠ k.M.2.lookup x →
        x = a ∨ (Kind.isTerm rec.r.kind ∧ Live K k.M .rho x)) ∧
      -- channels the witness does not mention keep their owners and payloads
      (∀ p (h : p.chan ∈ k.M.1.L), (∀ t ∈ rec.w, p.chan ∉ TStep.chans t) →
        ∃ h' : p.chan ∈ k'.M.1.L, k'.M.1.o ⟨p, h'⟩ = k.M.1.o ⟨p, h⟩ ∧
          k'.M.1.h ⟨p, h'⟩ = k.M.1.h ⟨p, h⟩))

/-- Safety: every reachable state is valid (from K-A1 and K-C3). -/
def Safety (K : KM) : Prop := ∀ k, Reach K k → Valid K k

/-! ## D. History and recovery -/

/-- K-D1: history legality and replay correctness. -/
def K_D1 (K : KM) : Prop :=
  ∀ k, Reach K k → LegalHistory K k.J ∧ replay K k.J = k.M

/-- K-D2: a restore yields a valid state, a journal prefix and the state committed there. -/
def K_D2 (K : KM) : Prop :=
  ∀ k k', Valid K k → Restore K k k' →
    Valid K k' ∧ k'.J <+: k.J ∧ k'.M = replay K k'.J ∧ k'.gen = k.gen + 1

/-- K-D3: references resolve correctly. Along one run no two commits allocate the same
    `(generation, index)`; a channel name is allocated again only after a record removed it; and
    a live executor's creation reference names the record that spawned it. -/
def K_D3 (K : KM) : Prop :=
  (∀ tr, tr.head? = some K.init → Chain K tr →
    ∀ i j reci recj idxi idxj, i < j → Appends K tr i reci idxi → Appends K tr j recj idxj →
      (reci.gen, idxi) ≠ (recj.gen, idxj)) ∧
  (∀ k, Reach K k →
    (∀ (i j : Nat) reci recj τ τ' e, i < j → k.J[i]? = some reci → k.J[j]? = some recj →
      (τ, e) ∈ reci.γ.chans → (τ', e) ∈ recj.γ.chans →
      ∃ (l : Nat) (recl : Rec), i < l ∧ l ≤ j ∧ k.J[l]? = some recl ∧ TStep.redc e ∈ recl.w) ∧
    (∀ a d r, EnvAt K k.M a d → d.cre = .event r →
      ∃ (i : Nat) (rec : Rec) (c : U) (v : C) (e : E) (σ : Sign), k.J[i]? = some rec ∧ r = ⟨rec.gen, i + 1, .creation⟩ ∧
        TStep.spawn c a v e σ ∈ rec.w))

/-! ## Checks on the definitions -/

/-- K6.3: a commit appends exactly one record. -/
theorem commit_appends {K : KM} {k k' : KSt} (h : Commit K k k') :
    ∃ rec, k'.J = k.J ++ [rec] := by
  obtain ⟨_, h⟩ := h
  cases h
  exact ⟨_, rfl⟩

/-- K-A2 holds for every model: a commit's witness is a legal `M5` path. -/
theorem k_A2 (K : KM) : K_A2 K := by
  intro k k' h
  obtain ⟨_, h⟩ := h
  cases h with
  | mk _ _ _ hpath _ => exact legalPath_steps hpath

end Entelia.Kernel
