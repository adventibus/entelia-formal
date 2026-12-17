/-
  Entelia-Core — Contracts: environments (`spec/core.md`: roles and environments to environment statements)

  A program's environment is a representation in its own data, `RegistryRef = Self |
  Endpoint(e) | Pending(h)`, read through the program's interpretation
  `EnvironmentInterpretation`. It is not a machine relation. This file gives:

  * the environment clause of standard provisioning (the four environment cases), on the child's initial data;
  * the child's side for `Pending`: acceptance of `env(d)`, judged on the committed result of
    each commit. Data inside a commit is free (Typed Program Model keeps the type only at commit boundaries);
    keeping the environment afterwards is a composition hypothesis, not a contract;
  * the requester's a requester's choice of environment delivery commit (inheritance, Self, framing,
    substitution);
  * persistent access, a statement about a state.
-/

import Entelia.Core.Contract.Request

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {Msg : Type} [DecidableEq Msg]

/-- Roles and environments: `RegistryRef`. -/
inductive RegistryRef (E : Type) where
  | self
  | endpoint (e : Endpoint E)
  | pending (h : Endpoint E)
  deriving DecidableEq

/-- Roles and environments, the initial environment contract: how a family of programs represents its
    environment in data: `registryRef d` is the RegistryRef of data `d` (`none`: the type uses no registry,
    and the clause is void for it); `isReg`, `entry` and `RegistryState.reserved` say whether `d` is
    registry data, its entries and its reserved endpoints (all false for a non-registry). -/
structure EnvironmentInterpretation (E C : Type) where
  registryRef : C → Option (RegistryRef E)
  isRegistry : C → Prop
  entry : C → Endpoint E → Prop
  reserved : C → Endpoint E → Prop

/-! ## The environment clause (the initial environment contract) -/

/-- The initial environment contract, provider provisioning: a self environment (`Self`, a registry type), a
    provider's environment (`Endpoint(f_k)` for one of the child's access ends `fs`), or a requester's
    choice of environment (`Pending(h)` with `h` the child's handover end, channel requests only). -/
def ProvisioningEnvironment (ρ : EnvironmentInterpretation E C) (v : C) (_eb : Endpoint E) (fs : List (Endpoint E)) (h : Option (Endpoint E)) :
    Prop :=
  ρ.registryRef v = none ∨ (ρ.registryRef v = some .self ∧ ρ.isRegistry v) ∨
    (∃ f ∈ fs, ρ.registryRef v = some (.endpoint f)) ∨ (∃ hh, h = some hh ∧ ρ.registryRef v = some (.pending hh))

/-- The initial environment contract, registry Create: a self environment (an independent registry) or the
    creator's environment (`Endpoint(ē)`, the child's spawn end, whose other end the creating registry keeps
    and registers). -/
def CreationEnvironment (ρ : EnvironmentInterpretation E C) (v : C) (eb : Endpoint E) (_fs : List (Endpoint E)) (_h : Option (Endpoint E)) :
    Prop :=
  ρ.registryRef v = none ∨ (ρ.registryRef v = some .self ∧ ρ.isRegistry v) ∨ ρ.registryRef v = some (.endpoint eb)

/-- An environment clause, applied to the child's data `v`, its spawn end `ē`, its access
    ends and its handover end (if any). -/
abbrev EnvironmentClause (E C : Type) := C → Endpoint E → List (Endpoint E) → Option (Endpoint E) → Prop

/-! ## The child's side of `Pending` (the initial environment contract) -/

/-- An occurrence of an environment message `env(d)` in the payload `v`. -/
def CarriesEnvironmentMessage (π : Protocol E Msg) (v : MessageMultiset Msg) (d : Endpoint E) : Prop :=
  ∃ μ, π.env μ = some d ∧ 0 < MessageMultiset.count μ v

/-- `v` carries some environment message. -/
def CarriesAnyEnvironmentMessage (π : Protocol E Msg) (v : MessageMultiset Msg) : Prop := ∃ d, CarriesEnvironmentMessage π v d

/-- The initial environment contract, acceptance, on the committed result of one local execution from `Λ` to
    `Λ'` (a commit that ends the executor is unconstrained):
    * from `Pending(h)`, the commit ends in `Pending(h)`, or in `Endpoint(d)` where it read an
      occurrence of `env(d)` through `h`, and at its end `d` is owned and not an entry, and a
      registry has `d` reserved;
    * from `Endpoint(d)`, a commit that reads an `env` message ends in `Endpoint(d)`.
    Intermediate data is not constrained. -/
def AcceptsEnvironment (π : Protocol E Msg) (ρ : EnvironmentInterpretation E (MessageMultiset Msg)) (Λ : LocalView E (MessageMultiset Msg))
    (lw : List (LocalStep E (MessageMultiset Msg))) : Prop :=
  ∀ Λ', viewAfterSteps Λ lw = some Λ' →
    (∀ h, ρ.registryRef Λ.data = some (.pending h) →
      ρ.registryRef Λ'.data = some (.pending h) ∨
      ∃ d, ρ.registryRef Λ'.data = some (.endpoint d) ∧ Λ'.owned d ∧ ¬ ρ.entry Λ'.data d ∧
        (ρ.isRegistry Λ'.data → ρ.reserved Λ'.data d) ∧
        ∃ (i : Nat), ∃ u v, lw[i]? = some (LocalStep.read h u v) ∧ CarriesEnvironmentMessage π v d) ∧
    (∀ d, ρ.registryRef Λ.data = some (.endpoint d) →
      (∃ (i : Nat), ∃ p u v, lw[i]? = some (LocalStep.read p u v) ∧ CarriesAnyEnvironmentMessage π v) →
      ρ.registryRef Λ'.data = some (.endpoint d))

/-- The child's clause (H3, conformance part) on its retained history. -/
def EnvironmentAcceptanceContract (π : Protocol E Msg) (ρ : EnvironmentInterpretation E (MessageMultiset Msg)) (h : List (CommittedExecution E (MessageMultiset Msg))) :
    Prop :=
  ∀ c ∈ h, AcceptsEnvironment π ρ c.view c.steps

/-! ## The requester's a requester's choice of environment delivery (the initial environment contract) -/

/-- No `env` message occurrence is written through `g` in `lw` (H2 for other commits). -/
def NoEnvironmentMessageOn (π : Protocol E Msg) (g : Endpoint E) (lw : List (LocalStep E (MessageMultiset Msg))) : Prop :=
  ∀ (j : Nat), ∀ u v, lw[j]? = some (LocalStep.write g u v) → ¬ CarriesAnyEnvironmentMessage π v

/-- Exactly one `env` message occurrence is written through `g` in `lw`: copy 0 of `μ`, with
    `env(μ) = d`, in the write at `i`. -/
def OneEnvironmentMessageOn (π : Protocol E Msg) (g : Endpoint E) (d : Endpoint E) (lw : List (LocalStep E (MessageMultiset Msg))) :
    Prop :=
  ∃ (i : Nat), ∃ u v μ, lw[i]? = some (LocalStep.write g u v) ∧ π.env μ = some d ∧
    MessageMultiset.count μ v = 1 ∧
    ∀ (j : Nat), ∀ u' v' μ', lw[j]? = some (LocalStep.write g u' v') → π.env μ' ≠ none →
      0 < MessageMultiset.count μ' v' → j = i ∧ μ' = μ

/-- The initial environment contract, a requester's choice of environment delivery: one commit of the
    requester holding the handover end `g` gives the child the endpoint `d` and writes exactly one `env(d)`
    occurrence on `g`:
    * inheritance or substitution: a dup across `r` (`r_A` or `r'`), whose new end `d` is
      transferred over `g`; the other new end goes to the owner of `r̄`;
    * Self or framing: a dup across `g`, which gives the child `d` directly; the requester
      keeps `d̄`.
    `r = none` is the second case. -/
def EnvironmentDelivery (π : Protocol E Msg) (g : Endpoint E) (r : Option (Endpoint E)) (d : Endpoint E)
    (lw : List (LocalStep E (MessageMultiset Msg))) : Prop :=
  OneEnvironmentMessageOn π g d lw ∧
  match r with
  | some r => ∃ (i j : Nat), ∃ f σ, lw[i]? = some (LocalStep.duplicate r f σ) ∧ d = ⟨f, σ⟩ ∧
      lw[j]? = some (LocalStep.transfer d g)
  | none => ∃ (i : Nat), ∃ f σ, lw[i]? = some (LocalStep.duplicate g f σ) ∧ d = ⟨f, σ.flip⟩

/-! ## Persistent access (environment statements environment retention) -/

/-- Environment statements: persistent access of `creB` to registry `creR` through `d`, in state `s` (actual
    names): `B`'s RegistryRef is `Endpoint(d)`, `d ∈ O_B`, and `o(d̄) = R`. -/
def PersistentAccess (M0 : RawState4 U E C) (ρ : EnvironmentInterpretation E C) {W X : Type}
    (s : DEMState W X U E C) (creB creR : ExecutorIdentity U) (d : Endpoint E) : Prop :=
  ∃ b dB, (identities M0 s.k.J).executor b = some creB ∧ s.k.M.2.lookup b = some dB ∧
    ρ.registryRef dB = some (.endpoint d) ∧ ownerOf s.k.M d = some b ∧ OwnerIs M0 s creR d.dual

end Entelia.Core
