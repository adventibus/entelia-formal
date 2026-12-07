/-
  Entelia-Core — Contracts: environments (`spec/core.md` C6.0–C6.2)

  A program's environment is a representation in its own data, `RegistryRef = Self |
  Endpoint(e) | Pending(h)`, read through the program's interpretation `EnvRep`. It is not a
  machine relation. This file gives:

  * the environment clause of standard provisioning (E0–E3), on the child's initial data;
  * the child's side for `Pending`: acceptance of `env(d)`, judged at every step, so no
    temporary change of the representation inside a commit can leave `Pending(h)` except by
    acceptance. While pending the executor has no environment endpoint, so it can do no
    environment-dependent work; every other legal step is free;
  * the requester's E3 delivery commit (inheritance, Self, framing, substitution);
  * persistent access, a statement about a state.
-/

import Entelia.Core.Contract.Request

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {Msg : Type} [DecidableEq Msg]

/-- C6.0: `RegistryRef`. -/
inductive RegRef (E : Type) where
  | self
  | endpoint (e : Ref E)
  | pending (h : Ref E)
  deriving DecidableEq

/-- C6.0, C6.1: how a family of programs represents its environment in data: `ref d` is the
    RegistryRef of data `d` (`none`: the type uses no registry, and the clause is void for
    it); `isReg`, `entry` and `res` say whether `d` is registry data, its entries and its
    reserved endpoints (all false for a non-registry). -/
structure EnvRep (E C : Type) where
  ref : C → Option (RegRef E)
  isReg : C → Prop
  entry : C → Ref E → Prop
  res : C → Ref E → Prop

/-! ## The environment clause (C6.1) -/

/-- C6.1, provider provisioning: E0 (`Self`, a registry type), E2 (`Endpoint(f_k)` for one
    of the child's access ends `fs`), or E3 (`Pending(h)` with `h` the child's handover end,
    channel requests only). -/
def EnvProv (ρ : EnvRep E C) (v : C) (_eb : Ref E) (fs : List (Ref E)) (h : Option (Ref E)) :
    Prop :=
  ρ.ref v = none ∨ (ρ.ref v = some .self ∧ ρ.isReg v) ∨
    (∃ f ∈ fs, ρ.ref v = some (.endpoint f)) ∨ (∃ hh, h = some hh ∧ ρ.ref v = some (.pending hh))

/-- C6.1, registry Create: E0 (an independent registry) or E1 (`Endpoint(ē)`, the child's
    spawn end, whose other end the creating registry keeps and registers). -/
def EnvCreate (ρ : EnvRep E C) (v : C) (eb : Ref E) (_fs : List (Ref E)) (_h : Option (Ref E)) :
    Prop :=
  ρ.ref v = none ∨ (ρ.ref v = some .self ∧ ρ.isReg v) ∨ ρ.ref v = some (.endpoint eb)

/-- An environment clause, applied to the child's data `v`, its spawn end `ē`, its access
    ends and its handover end (if any). -/
abbrev EnvClause (E C : Type) := C → Ref E → List (Ref E) → Option (Ref E) → Prop

/-! ## The child's side of `Pending` (C6.1) -/

/-- An occurrence of an environment message `env(d)` in the payload `v`. -/
def EnvIn (π : Protocol E Msg) (v : Msgs Msg) (d : Ref E) : Prop :=
  ∃ μ, π.env μ = some d ∧ 0 < Msgs.count μ v

/-- `v` carries some environment message. -/
def AnyEnvIn (π : Protocol E Msg) (v : Msgs Msg) : Prop := ∃ d, EnvIn π v d

/-- C6.1, acceptance, at step `i` of a local execution, from the view `Λi` before it to the
    view `Λi'` after it:
    * from `Pending(h)`, the step keeps `Pending(h)` or sets `Endpoint(d)`, where `env(d)` was
      read through `h` by a step at or before `i` in this execution, `d` is owned and not an
      entry after the step, and a registry has `d` reserved;
    * from `Endpoint(d)`, a step that reads an `env` message keeps `Endpoint(d)`.
    Other changes of the representation are the program's own. -/
def AcceptStep (π : Protocol E Msg) (ρ : EnvRep E (Msgs Msg)) (lw : List (LStep E (Msgs Msg)))
    (i : Nat) (t : LStep E (Msgs Msg)) (Λi Λi' : LView E (Msgs Msg)) : Prop :=
  (∀ h, ρ.ref Λi.priv = some (.pending h) →
    ρ.ref Λi'.priv = some (.pending h) ∨
    ∃ d, ρ.ref Λi'.priv = some (.endpoint d) ∧ Λi'.owned d ∧ ¬ ρ.entry Λi'.priv d ∧
      (ρ.isReg Λi'.priv → ρ.res Λi'.priv d) ∧
      ∃ (i' : Nat), ∃ u v, i' ≤ i ∧ lw[i']? = some (LStep.read h u v) ∧ EnvIn π v d) ∧
  (∀ d, ρ.ref Λi.priv = some (.endpoint d) → (∃ p u v, t = .read p u v ∧ AnyEnvIn π v) →
    ρ.ref Λi'.priv = some (.endpoint d))

/-- C6.1, acceptance on one local execution: every step satisfies `AcceptStep`. A step that
    ends the executor has no view after it and is unconstrained. -/
def Accepts (π : Protocol E Msg) (ρ : EnvRep E (Msgs Msg)) (Λ : LView E (Msgs Msg))
    (lw : List (LStep E (Msgs Msg))) : Prop :=
  ∀ (i : Nat), ∀ t Λi Λi', lw[i]? = some t → lviewAfter Λ (lw.take i) = some Λi →
    lapply Λi t = some Λi' → AcceptStep π ρ lw i t Λi Λi'

/-- The child's clause (H3, conformance part) on its retained history. -/
def ChildOK (π : Protocol E Msg) (ρ : EnvRep E (Msgs Msg)) (h : List (LCommit E (Msgs Msg))) :
    Prop :=
  ∀ c ∈ h, Accepts π ρ c.view c.steps

/-! ## The requester's E3 delivery (C6.1) -/

/-- No `env` message occurrence is written through `g` in `lw` (H2 for other commits). -/
def NoEnvOn (π : Protocol E Msg) (g : Ref E) (lw : List (LStep E (Msgs Msg))) : Prop :=
  ∀ (j : Nat), ∀ u v, lw[j]? = some (LStep.write g u v) → ¬ AnyEnvIn π v

/-- Exactly one `env` message occurrence is written through `g` in `lw`: copy 0 of `μ`, with
    `env(μ) = d`, in the write at `i`. -/
def OneEnvOn (π : Protocol E Msg) (g : Ref E) (d : Ref E) (lw : List (LStep E (Msgs Msg))) :
    Prop :=
  ∃ (i : Nat), ∃ u v μ, lw[i]? = some (LStep.write g u v) ∧ π.env μ = some d ∧
    Msgs.count μ v = 1 ∧
    ∀ (j : Nat), ∀ u' v' μ', lw[j]? = some (LStep.write g u' v') → π.env μ' ≠ none →
      0 < Msgs.count μ' v' → j = i ∧ μ' = μ

/-- C6.1, E3 delivery: one commit of the requester holding the handover end `g` gives the
    child the endpoint `d` and writes exactly one `env(d)` occurrence on `g`:
    * inheritance or substitution: a dup across `r` (`r_A` or `r'`), whose new end `d` is
      transferred over `g`; the other new end goes to the owner of `r̄`;
    * Self or framing: a dup across `g`, which gives the child `d` directly; the requester
      keeps `d̄`.
    `r = none` is the second case. -/
def Delivery (π : Protocol E Msg) (g : Ref E) (r : Option (Ref E)) (d : Ref E)
    (lw : List (LStep E (Msgs Msg))) : Prop :=
  OneEnvOn π g d lw ∧
  match r with
  | some r => ∃ (i j : Nat), ∃ f σ, lw[i]? = some (LStep.dup r f σ) ∧ d = ⟨f, σ⟩ ∧
      lw[j]? = some (LStep.xfer d g)
  | none => ∃ (i : Nat), ∃ f σ, lw[i]? = some (LStep.dup g f σ) ∧ d = ⟨f, σ.flip⟩

/-! ## Persistent access (C6.2 X4.2) -/

/-- C6.2: persistent access of `creB` to registry `creR` through `d`, in state `s` (actual
    names): `B`'s RegistryRef is `Endpoint(d)`, `d ∈ O_B`, and `o(d̄) = R`. -/
def PersistentAccess (M0 : RawState4 U E C) (ρ : EnvRep E C) {W X : Type}
    (s : DState W X U E C) (creB creR : Cre U) (d : Ref E) : Prop :=
  ∃ b dB, (ids M0 s.k.J).exec b = some creB ∧ s.k.M.2.lookup b = some dB ∧
    ρ.ref dB = some (.endpoint d) ∧ ownerOf s.k.M d = some b ∧ OwnerIs M0 s creR d.dual

end Entelia.Core
