/-
  Entelia-Core — Contracts: environments (`spec/core.md` C6.0–C6.2)

  A program's environment is a representation in its own data, `RegistryRef = Self |
  Endpoint(e) | Pending(h)`, read through the program's interpretation `EnvRep`. It is not a
  machine relation. This file gives:

  * the environment clause of standard provisioning (E0–E3), on the child's initial data;
  * the child's side for `Pending`: acceptance of `env(d)` and no environment-dependent work
    before readiness;
  * the requester's E3 delivery commit (inheritance, Self, framing, substitution);
  * persistent access, a statement about a state.
-/

import Entelia.Core.Contract.Request

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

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

/-- C6.1, acceptance, on one local execution: from `Pending(h)`, the execution ends the
    executor, stays pending, or becomes `Endpoint(d)` after reading `env(d)` through `h` with
    `d` owned and not an entry at that read; a registry adds `d` to its reserved endpoints.
    Once set, the environment is not changed by a commit that reads an `env` message. -/
def Accepts (π : Protocol E C) (ρ : EnvRep E C) (Λ : LView E C) (lw : List (LStep E C)) :
    Prop :=
  (∀ h, ρ.ref Λ.priv = some (.pending h) → ∀ Λ', lviewAfter Λ lw = some Λ' →
    ρ.ref Λ'.priv = some (.pending h) ∨
    ∃ d, ρ.ref Λ'.priv = some (.endpoint d) ∧ (ρ.isReg Λ'.priv → ρ.res Λ'.priv d) ∧
      ∃ (i : Nat), ∃ u m Λi, lw[i]? = some (LStep.read h u m) ∧ π.env m = some d ∧
        lviewAfter Λ (lw.take i) = some Λi ∧ Λi.owned d ∧ ¬ ρ.entry Λi.priv d) ∧
  (∀ d, ρ.ref Λ.priv = some (.endpoint d) →
    (∃ (i : Nat), ∃ p u m, lw[i]? = some (LStep.read p u m) ∧ π.env m ≠ none) →
    ∀ Λ', lviewAfter Λ lw = some Λ' → ρ.ref Λ'.priv = some (.endpoint d))

/-- C6.1, Pending is committed program state: a step taken while the view is still pending
    is a read (the acceptance, or deferral of other input) or a computation (recording
    work), unless the execution ends the executor. So no environment-dependent work happens
    before readiness. -/
def PendingOK (ρ : EnvRep E C) (Λ : LView E C) (lw : List (LStep E C)) : Prop :=
  LStep.term ∉ lw → ∀ (i : Nat), ∀ t Λi h, lw[i]? = some t → lviewAfter Λ (lw.take i) = some Λi →
    ρ.ref Λi.priv = some (.pending h) → (∃ p u v, t = .read p u v) ∨ (∃ d, t = .comp d)

/-- The child's clause (H3, conformance part) on its retained history. -/
def ChildOK (π : Protocol E C) (ρ : EnvRep E C) (h : List (LCommit E C)) : Prop :=
  ∀ c ∈ h, Accepts π ρ c.view c.steps ∧ PendingOK ρ c.view c.steps

/-! ## The requester's E3 delivery (C6.1) -/

/-- The number of `env` messages written through `g` in `lw`. -/
def envWrites (π : Protocol E C) (g : Ref E) (lw : List (LStep E C)) : Nat :=
  (lw.filter fun t => match t with
    | .write p _ v => decide (p = g) && (π.env v).isSome
    | _ => false).length

/-- C6.1, E3 delivery: one commit of the requester holding the handover end `g` gives the
    child the endpoint `d` and writes exactly one `env(d)` on `g`:
    * inheritance or substitution: a dup across `r` (`r_A` or `r'`), whose new end `d` is
      transferred over `g`; the other new end goes to the owner of `r̄`;
    * Self or framing: a dup across `g`, which gives the child `d` directly; the requester
      keeps `d̄`.
    `r = none` is the second case. -/
def Delivery (π : Protocol E C) (g : Ref E) (r : Option (Ref E)) (d : Ref E)
    (lw : List (LStep E C)) : Prop :=
  envWrites π g lw = 1 ∧ (∃ (i : Nat), ∃ u v, lw[i]? = some (LStep.write g u v) ∧ π.env v = some d) ∧
  match r with
  | some r => ∃ (i j : Nat), ∃ f σ, lw[i]? = some (LStep.dup r f σ) ∧ d = ⟨f, σ⟩ ∧ lw[j]? = some (LStep.xfer d g)
  | none => ∃ (i : Nat), ∃ f σ, lw[i]? = some (LStep.dup g f σ) ∧ d = ⟨f, σ.flip⟩

/-! ## Persistent access (C6.2 X4.2) -/

/-- C6.2: persistent access of `creB` to registry `creR` through `d`, in state `s` (actual
    names): `B`'s RegistryRef is `Endpoint(d)`, `d ∈ O_B`, and `o(d̄) = R`. -/
def PersistentAccess (M0 : RawState4 U E C) (ρ : EnvRep E C) {W X : Type}
    (s : DState W X U E C) (creB creR : Cre U) (d : Ref E) : Prop :=
  ∃ b dB, (ids M0 s.k.J).exec b = some creB ∧ s.k.M.2.lookup b = some dB ∧
    ρ.ref dB = some (.endpoint d) ∧ ownerOf s.k.M d = some b ∧ OwnerIs M0 s creR d.dual

end Entelia.Core
