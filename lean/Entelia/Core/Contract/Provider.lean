/-
  Entelia-Core — Contracts: the Provider contract P (`spec/core.md`: the provider contract)

  `ResultOf(req, ρ, {g}, S)`: `S` is the spawn of a child with initial data allowed by `Prov`
  and the environment clause, the provider keeping the spawn end `q`; for the `G` that `Prov`
  chose, a dup across each `k ∈ G` with its new end transferred over `q`; and, for a channel
  request (`ρ ≠ ext`), a dup across `q` whose new end `g` is transferred over `ρ`. In that
  commit, the endpoints given to the child (transferred over `q`, or allocated across `q`)
  are exactly those of `S`. Other spawns (a provider's own helpers) are unconstrained.

  "Given to the child" is read semantically, whatever steps do it: the child holds, in that
  commit, the endpoints its spawn and later steps give it, and a step gives it one exactly
  when it transfers over, or dups across, an endpoint whose dual the child already holds
  (Rules 5.5, 5.6). `Provider.childHeld` computes this set on the local steps, with no list of
  permitted paths; exactness says it ends equal to `{q̄} ∪ {f_k} ∪ {h}`. The provider contract's parenthetical
  names only `q`, which misses `g` before its transfer and far access ends the provider holds
  itself.
-/

import Entelia.Core.Contract.Environment

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C]
variable {Msg : Type} [DecidableEq Msg]

namespace Provider

/-- The Generic Provider contract: provider role: its provisioning requests, its acceptance policy at the
    read, and `Prov(Λ, ρ, req, v, G)`: on the view at the spawn, for a request `req` received
    through `ρ` (`none`: external), child data `v` and access endpoints `G`. -/
structure Role (E Msg : Type) where
  isRequest : Msg → Prop
  accepts : AcceptancePolicy E Msg
  prov : LocalView E (MessageMultiset Msg) → Option (Endpoint E) → Msg → MessageMultiset Msg → List (Endpoint E) → Prop

/-- One access endpoint `k ∈ G`: the dup across `k` at index `d` allocating `f` with sign
    `σ`, and the transfer of the provider's new end `⟨f, σ⟩` over `q` at index `x`. -/
structure AccessGrant (E : Type) where
  k : Endpoint E
  dupIndex : Nat
  transferIndex : Nat
  f : E
  σ : Sign

/-- The handover of a channel request: the dup across `q` at `j1` allocating `f` with sign
    `σ`, and the transfer of the provider's new end `g = ⟨f, σ⟩` over `ρ` at `j2`. The child's
    end is `h = ⟨f, σ.flip⟩`. -/
structure Handover (E : Type) where
  dupIndex : Nat
  transferIndex : Nat
  f : E
  σ : Sign

/-- The child's handover end `h`. -/
def Handover.childEnd (hd : Handover E) : Endpoint E := ⟨hd.f, hd.σ.flip⟩

/-- The requester's handover end `g`. -/
def Handover.requesterEnd (hd : Handover E) : Endpoint E := ⟨hd.f, hd.σ⟩

/-- The child's access end for `k`. -/
def AccessGrant.childEnd (a : AccessGrant E) : Endpoint E := ⟨a.f, a.σ⟩

/-- The endpoints the child holds after step `t`, from `Ch` before it: a transfer over, or a
    dup across, an endpoint whose dual the child holds gives the child the moved or the far
    new endpoint (Rules 5.5, 5.6). The child takes no step and nobody else acts in this
    commit, so it loses nothing. -/
def childStep (Ch : List (Endpoint E)) : LocalStep E C → List (Endpoint E)
  | .transfer p r => if r.dual ∈ Ch then p :: Ch else Ch
  | .duplicate r f σ => if r.dual ∈ Ch then ⟨f, σ.flip⟩ :: Ch else Ch
  | _ => Ch

/-- The endpoints held by the child of the spawn at index `i` (spawn end `q`) after the
    steps from index `j` on, from `Ch`: the spawn gives it `q̄`; before it, it does not exist. -/
def childFold (q : Endpoint E) (i : Nat) : Nat → List (Endpoint E) → List (LocalStep E C) → List (Endpoint E)
  | _, Ch, [] => Ch
  | j, Ch, t :: w => childFold q i (j + 1) (if j = i then [q.dual] else childStep Ch t) w

/-- The endpoints the child of the spawn at `i` holds at the end of the local execution. -/
def childHeld (q : Endpoint E) (i : Nat) (lw : List (LocalStep E C)) : List (Endpoint E) :=
  childFold q i 0 [] lw

/-- The provider-side ends of the child's channels made by `S`: `q`, the far ends of its
    access ends, and `g`. Used to state the no-later-move condition of counterparts and handover. -/
def providerEnds (q : Endpoint E) (acc : List (AccessGrant E)) (hand : Option (Handover E)) :
    List (Endpoint E) :=
  q :: acc.map (fun a => a.childEnd.dual) ++ (hand.map (·.requesterEnd)).toList

/-- The provider contract: `ResultOf(req, ρ, N, S)` in a commit with view `Λ` and steps `lw`, with the spawn
    of data `v` at index `i` and spawn end `q`, the access steps `acc` (for `G = acc.map k`) and
    the handover `hand`. `env` is the environment clause (the initial environment contract) that applies. -/
def ProvisioningEffect (env : EnvironmentClause E (MessageMultiset Msg)) (P : Role E Msg) (m : Msg)
    (ρ : Option (Endpoint E)) (N : List (Endpoint E)) (Λ : LocalView E (MessageMultiset Msg))
    (lw : List (LocalStep E (MessageMultiset Msg))) (S : List Nat) (i : Nat) (q : Endpoint E) (v : MessageMultiset Msg)
    (acc : List (AccessGrant E)) (hand : Option (Handover E)) : Prop :=
  lw[i]? = some (LocalStep.spawn v q.channel q.sign) ∧
  (∃ Λi, viewAfterSteps Λ (lw.take i) = some Λi ∧ P.prov Λi ρ m v (acc.map (·.k))) ∧
  (∀ a ∈ acc, lw[a.dupIndex]? = some (LocalStep.duplicate a.k a.f a.σ) ∧ lw[a.transferIndex]? = some (LocalStep.transfer a.childEnd q)) ∧
  (match ρ, hand with
   | none, none => N = []
   | some cb, some hd =>
     lw[hd.dupIndex]? = some (LocalStep.duplicate q hd.f hd.σ) ∧ lw[hd.transferIndex]? = some (LocalStep.transfer hd.requesterEnd cb) ∧
       N = [hd.requesterEnd]
   | _, _ => False) ∧
  env v q.dual (acc.map (·.childEnd)) (hand.map (·.childEnd)) ∧
  (∀ j, j ∈ S ↔ j = i ∨ (∃ a ∈ acc, j = a.dupIndex ∨ j = a.transferIndex) ∨
    (∃ hd, hand = some hd ∧ (j = hd.dupIndex ∨ j = hd.transferIndex))) ∧
  (∀ r, r ∈ childHeld q i lw ↔
    r = q.dual ∨ (∃ a ∈ acc, r = a.childEnd) ∨ (∃ hd, hand = some hd ∧ r = hd.childEnd))

/-- The provider contract: `ResultOf` with the spawn at index `i` and spawn end `q`. -/
def ProvisioningEffectAt (env : EnvironmentClause E (MessageMultiset Msg)) (P : Role E Msg) (m : Msg)
    (ρ : Option (Endpoint E)) (N : List (Endpoint E)) (Λ : LocalView E (MessageMultiset Msg))
    (lw : List (LocalStep E (MessageMultiset Msg))) (S : List Nat) (i : Nat) (q : Endpoint E) : Prop :=
  ∃ v acc hand, ProvisioningEffect env P m ρ N Λ lw S i q v acc hand

/-- The provider contract: `ResultOf` of the provider role, for policy-conforming answers: some spawn and
spawn end. -/
def ProvisioningResult (env : EnvironmentClause E (MessageMultiset Msg)) (P : Role E Msg) (m : Msg) (ρ : Option (Endpoint E))
    (N : List (Endpoint E)) (Λ : LocalView E (MessageMultiset Msg)) (lw : List (LocalStep E (MessageMultiset Msg))) (S : List Nat) :
    Prop :=
  ∃ i q, ProvisioningEffectAt env P m ρ N Λ lw S i q

/-- The provider contract (contract P) on the provider's retained history: policy-conforming answers for its
    own requests, with its acceptance policy and its effects (provisioning allowed by `Prov`, environment
    clause: a self environment, a provider's environment, a requester's choice of environment), and the stop
    contract for its requests. A refusal needs nothing. Provisioning the provider does for its own purposes
    or from external input writes no ok-answer and is unconstrained. -/
def Contract (π : Protocol E Msg) (ρE : EnvironmentInterpretation E (MessageMultiset Msg)) (P : Role E Msg)
    (h : List (CommittedExecution E (MessageMultiset Msg))) : Prop :=
  AnswersGrounded π P.isRequest P.accepts
    (fun m cb N Λ lw S => ProvisioningResult (ProvisioningEnvironment ρE) P m (some cb) N Λ lw S) h ∧
  StopReserved π P.isRequest

end Provider

end Entelia.Core
