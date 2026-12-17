/-
  Entelia-SEL — Configured provisioning (`spec/sel.md`: configured provisioning)

  One policy shape for the Generic Provider, not a provider kind per executor:
    `Prov_cfg[𝒯, init, Ok](Λ, ρ, m, v, G) ⟺ ∃ τ ∈ 𝒯, def, N.
       m = prov(τ, def) ∧ Ok(Λ, τ, def, G) ∧ v = init_τ(def, N)`.
  `N = (ē, f⃗, h)` are the child's own initial ends: its spawn end, its access ends (one per
  `k ∈ G`, in order) and its handover end if any, the arguments Core's `EnvironmentClause`
  receives. `Prov` sees the view at the spawn, not the names allocated later in the commit, so
  it can only require some `N`. The effect obligation `InitLinked` (like the Session
  Provider's `TableGranted`) requires `N` to be the child's actual ends, so that, for example,
  a Workspace service's initial scope is on the handover end the requester receives.
-/

import Entelia.SEL.Call
import Entelia.Specialized.Instance

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- Configured provisioning: a configured provider's parameters: its provisioning requests `prov(τ, def)`, the
    allowed types `𝒯`, the typed initial states `init_τ(def, N)`, the admission `Ok`, its
    acceptance policy for channel requests, and the environment interpretation of the child's
    data. -/
structure ConfiguredProvider (E Msg Ty Def : Type) where
  request : Msg → Option (Ty × Def)
  types : Ty → Prop
  init : Ty → Def → Endpoint E → List (Endpoint E) → Option (Endpoint E) → MessageMultiset Msg
  ok : LocalView E (MessageMultiset Msg) → Ty → Def → List (Endpoint E) → Prop
  accepts : AcceptancePolicy E Msg
  ρE : EnvironmentInterpretation E (MessageMultiset Msg)

namespace ConfiguredProvider

variable {Ty Def : Type} (P : ConfiguredProvider E Msg Ty Def)

/-- Configured provisioning `Prov_cfg(Λ, ρ, m, v, G)`: `m = prov(τ, def)` with `τ ∈ 𝒯`, `Ok(Λ, τ, def, G)`,
    and `v = init_τ(def, N)` for some initial ends `N`. -/
def prov (Λ : LocalView E C) (_ρ : Option (Endpoint E)) (m : Msg) (v : C) (G : List (Endpoint E)) : Prop :=
  ∃ τ d, P.request m = some (τ, d) ∧ P.types τ ∧ P.ok Λ τ d G ∧
    ∃ eb fs hh, v = P.init τ d eb fs hh

/-- Configured provisioning, "`init_τ(def, N)` is a typed initial state of `τ`": each allowed type `τ` names
    a Typed Program Model type `sem τ` of the instance `I`, and for every admitted configuration (`Ok` holds
    in some view for some granted endpoints) the initial state `init` gives decodes to `sem τ` with an
    `Init` state. Definitions `Ok` never admits are unconstrained. A condition on the provider's
    parameters, linking the requested type to the Typed Program Model type of the data it creates; the Engine
    checks nothing. -/
def InitTyped (I : Entelia.Specialized.Instance E C) (sem : Ty → I.T) : Prop :=
  ∀ Λ τ d G, P.types τ → P.ok Λ τ d G → ∀ eb fs hh,
    ∃ s, I.dec (P.init τ d eb fs hh) = some ⟨sem τ, s⟩ ∧ I.Init (sem τ) s

/-- Configured provisioning: the configured provider's role. -/
def role : Provider.Role E Msg where
  isRequest m := ∃ p, P.request m = some p
  accepts := P.accepts
  prov := P.prov

/-- Configured provisioning `InitLinked`, on the commit: the child's data is `init_τ(def, N)` for its actual
    initial ends: the spawn end `q̄`, the child's ends of the access grants, and the child's
    handover end. -/
def InitLinked (m : Msg) (v : C) (q : Endpoint E) (acc : List (Provider.AccessGrant E))
    (hand : Option (Provider.Handover E)) : Prop :=
  ∀ τ d, P.request m = some (τ, d) →
    v = P.init τ d q.dual (acc.map (·.childEnd)) (hand.map (·.childEnd))

/-- Configured provisioning, the effect obligation of a commit with view `Λ` and steps `lw` that spawns a
    child at index `i` (spawn end `q`, data `v`, access grants `acc`, handover `hand`) for the request
    `m` through `ρ`: the provisioning effect of the provider contract with `Prov_cfg` and `InitLinked`. -/
def ProvisioningEffect (m : Msg) (ρ : Option (Endpoint E)) (N : List (Endpoint E)) (Λ : LocalView E C)
    (lw : List (LocalStep E C)) (S : List Nat) (i : Nat) (q : Endpoint E) (v : C)
    (acc : List (Provider.AccessGrant E)) (hand : Option (Provider.Handover E)) : Prop :=
  Provider.ProvisioningEffect (ProvisioningEnvironment P.ρE) P.role m ρ N Λ lw S i q v acc hand ∧
    P.InitLinked m v q acc hand

end ConfiguredProvider

end Entelia.SEL
