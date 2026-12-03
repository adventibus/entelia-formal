/-
  Entelia Kernel — invariant `Valid_K`
  Source: `spec/kernel.md` K8.1.

  `Valid_K` is the conjunction of the named clauses below; K-C3 proves it is preserved by
  commit and restore. Each clause is a separate definition so that preservation can be proved
  clause by clause.
-/

import Entelia.Kernel.Commit

namespace Entelia.Kernel

open Entelia.Foundation

variable {U E C Sid Auth Name : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

local notation "KSt" => KState U E C Sid Auth Name
local notation "KM" => KernelModel U E C Sid Auth Name

/-- (2) Every live executor holds exactly its encoded envelope, with `b ∈ B_s`. -/
def EnvelopesOK (K : KM) (k : KSt) : Prop :=
  ∀ a, a ∈ k.M.2.dom → ∃ d, EnvAt K k.M a d ∧ (K.spec d.s).B d.b

/-- (3) Creation references are unique among live executors and have an origin. -/
def CreationOK (K : KM) (k : KSt) : Prop :=
  (∀ a a' d d', EnvAt K k.M a d → EnvAt K k.M a' d' → d.cre = d'.cre → a = a') ∧
  (∀ a d, EnvAt K k.M a d →
    d.cre = .omega ∨ d.cre = .rho ∨
    ∃ i rec rq g b0, k.J[i]? = some rec ∧ rec.r.kind = .prov rq g b0 ∧
      d.cre = .event ⟨rec.gen, i + 1, .creation⟩)

/-- (4) History is legal, replays to the current state, and no record is from a later generation. -/
def HistoryOK (K : KM) (k : KSt) : Prop :=
  LegalHistory K k.J ∧ replay K k.J = k.M ∧ ∀ rec ∈ k.J, rec.gen ≤ k.gen

/-- (5) Root and the boundary peer are live, linked by the boundary channel; only `ρ` is `root`. -/
def RootOK (K : KM) (k : KSt) : Prop :=
  (∃ ω ρ, Live K k.M .omega ω ∧ Live K k.M .rho ρ ∧ ∃ σ, Owns k.M ω ⟨K.boundary, σ⟩ ∧
    Owns k.M ρ ⟨K.boundary, σ.flip⟩) ∧
  ∀ a d, EnvAt K k.M a d → (K.spec d.s).roles .root → d.cre = .rho

/-- (6) Every managed live executor has its control link to Root (K4.2). -/
def ControlLinksOK (K : KM) (k : KSt) : Prop :=
  ∀ a d, EnvAt K k.M a d → d.cre ≠ .omega → d.cre ≠ .rho →
    ∃ e σ ρ, CtlChan k d.cre e ∧ Live K k.M .rho ρ ∧
      Owns k.M a ⟨e, σ⟩ ∧ Owns k.M ρ ⟨e, σ.flip⟩

/-- (7) Every registry entry names a live managed executor and the registration that bound it. -/
def RegistryOK (K : KM) (k : KSt) : Prop :=
  ∀ ρ dρ, EnvAt K k.M ρ dρ → dρ.cre = .rho →
    ∀ n cre reg, K.registry dρ.b n = some (cre, reg) →
      cre ≠ .omega ∧ cre ≠ .rho ∧ (∃ x, Live K k.M cre x) ∧
      Registered k.J reg n cre

/-- (8) Authority is grounded: envelope `α` is the creation grant; issuances are attributed once. -/
def AuthorityOK (K : KM) (k : KSt) : Prop :=
  (∀ a d, EnvAt K k.M a d →
    (∃ (j i : Nat), d.cre = .genesis j ∧ K.grants0[i]? = some (d.α, d.cre)) ∨
    (∃ c g, d.cre = .event c ∧ Attributed k.J g d.cre ∧ ∃ rq s', Issued k.J g (.request rq s') d.α)) ∧
  (∀ g c₁ c₂, Attributed k.J g c₁ → Attributed k.J g c₂ → c₁ = c₂)

/-- (9) At most one terminal outcome per request. -/
def OutcomesOK (k : KSt) : Prop :=
  ∀ rq (i j : Nat) reci recj, k.J[i]? = some reci → k.J[j]? = some recj →
    reci.r.kind.resolves rq → recj.r.kind.resolves rq → i = j

/-- (10) Channel allocations: a channel allocated by a record and not removed since is live,
    a live channel was allocated by one event only, and no record allocated the boundary
    channel. Control links are therefore distinct, and the boundary is not a control link. -/
def ChannelsOK (K : KM) (k : KSt) : Prop :=
  (∀ r e, ChanAlloc k.J r e → e ∈ k.M.1.L) ∧
  (∀ r r' e, ChanAlloc k.J r e → ChanAlloc k.J r' e → r = r') ∧
  ∀ r, ¬ ChanAlloc k.J r K.boundary

/-- K8.1: `Valid_K(M, J, η)`. -/
def Valid (K : KM) (k : KSt) : Prop :=
  Valid4 k.M ∧ EnvelopesOK K k ∧ CreationOK K k ∧ HistoryOK K k ∧ RootOK K k ∧
  ControlLinksOK K k ∧ RegistryOK K k ∧ AuthorityOK K k ∧ OutcomesOK k ∧ ChannelsOK K k

end Entelia.Kernel
