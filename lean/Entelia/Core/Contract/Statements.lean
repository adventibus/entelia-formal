/-
  Entelia-Core — Contracts: theorem statements (`spec/core.md`: theorem structure)

  The statements Core proves, as propositions, each for every program satisfying the named
  contract (justified uncertainty) under its stated composition conditions. None changes the execution
  semantics: every hypothesis is on the run, on a conforming executor's history, or a
  composition condition. A statement whose hypothesis fails is inapplicable; the run stays
  legal.

  Proved here, because they are projections of the contracts or combinations of their
  hypotheses: accepted additions (`additions_accepted`), persistent access (`persistent_access_of_retention`);
  the accepted additions shape of policy-conforming answers for lookup and provisioning is `answer_accepted`
  (`Request.lean`). Provisioned child/V-2 (`ProvisioningCorrectness`, with Typed Program Model typed
  initialization) is proved in `Contract/Proofs/Provisioning.lean`, counterparts and handover
  (`ChildCounterparts`) in `Contract/Proofs/Counterparts.lean`, discovery by lookup/R-5′
  (`DiscoveryCorrectness`) in `Contract/Proofs/Discovery.lean`, environment delivery
  (`EnvironmentDeliveryCorrectness`) in `Contract/Proofs/EnvironmentDelivery.lean`, observed ownership
  (`ObservedOwnership`) in `Contract/Proofs/ObservedOwnership.lean`, registry ownership consistency
  (`RegistrationConsistency`) in `Contract/Proofs/Registration.lean`, the composition unit steps 2–5
  (`CompositionUnit`) in `Contract/Proofs/CompositionUnit.lean`, and the composition unit steps 1–5
  (`SystemComposition`) in `Contract/Proofs/SystemComposition.lean`.

  Policy-conforming answers is policy conformance only: the composition theorem
  finds the registry's and the provider's effect commits from their own ok-answers in their
  own retained histories, not from what the requester reads, and needs no request-answer
  association, message origin or authentication. The general message provenance result
  (`Contract/Proofs/Origin.lean`) is a consequence of the Concrete Execution Model, kept apart and outside
  Core's import graph; Core does not use it. Inherited and not restated: result introduction
  (`commit_applicable`, `prescribed_name_realizability`), executor lifecycle for Stop
  (`terminate_refused_open_view`, `ClosedObservedViewExact`), local naming registry local invariant (names
  are distinct because `entry` is a partial map), refusal (a refused request needs nothing).
-/

import Entelia.Core.Contract.Registry

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
  [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-! ## Common notions -/

/-- `cre` commits the local execution `lw` on view `Λ` at trace index `j`. -/
def CommitsAt (tr : List (TraceStep W X U E C)) (j : Nat) (cre : ExecutorIdentity U) (Λ : LocalView E C)
    (lw : List (LocalStep E C)) : Prop :=
  ∃ st w x n r, tr[j]? = some st ∧ st.label = .commit cre w x n lw ∧ st.pre.right cre = some r ∧
    r.view = Λ

/-- A history contract holds of the retained history of `cre` at every prefix of the run:
    conformance from creation on, restores included. -/
def SatisfiedThroughout (P : List (CommittedExecution E C) → Prop) (cre : ExecutorIdentity U) (tr : List (TraceStep W X U E C)) :
    Prop :=
  ∀ j ≤ tr.length, P (retainedHistory cre (tr.take j))

/-- An endpoint is moved by a step: transferred, or its channel closed. -/
def Moves (r : Endpoint E) : LocalStep E C → Prop
  | .transfer p _ => p = r
  | .close e => e = r.channel
  | _ => False

/-- No step of `lw` outside `S` moves an endpoint of `rs` (the no-later-move condition). -/
def NoOtherMove (lw : List (LocalStep E C)) (S : List Nat) (rs : List (Endpoint E)) : Prop :=
  ∀ (j : Nat), ∀ t, lw[j]? = some t → j ∉ S → ∀ r ∈ rs, ¬ Moves r t

/-- The no-later-move condition of a delivery commit: nothing moves `d̄`, `g` or `r̄`, and `d`
    moves only by its transfer over `g`. -/
def DeliveryUndisturbed (lw : List (LocalStep E C)) (g : Endpoint E) (r : Option (Endpoint E)) (d : Endpoint E) : Prop :=
  ∀ t ∈ lw, ¬ Moves d.dual t ∧ ¬ Moves g t ∧ (Moves d t → t = .transfer d g) ∧
    ∀ r0, r = some r0 → ¬ Moves r0.dual t

/-- `B`'s RegistryRef does not change from `j0 + 1` to `j`. -/
def RegistryRefKept (M0 : RawState4 U E C) (ρE : EnvironmentInterpretation E C) (tr : List (TraceStep W X U E C))
    (creB : ExecutorIdentity U) (j0 j : Nat) : Prop :=
  ∀ j', j0 < j' → j' ≤ j → ∀ b dB b' dB',
    (identities M0 (stateAt M0 tr j').k.J).executor b = some creB →
    (stateAt M0 tr j').k.M.2.lookup b = some dB →
    (identities M0 (stateAt M0 tr (j0 + 1)).k.J).executor b' = some creB →
    (stateAt M0 tr (j0 + 1)).k.M.2.lookup b' = some dB' → ρE.registryRef dB = ρE.registryRef dB'

/-- The run hypotheses shared by every statement: a Core run from a valid initial state with
    empty payloads. -/
def RunHypotheses (ℓ : C → C → Prop) (M0 : RawState4 U E C) (tr : List (TraceStep W X U E C)) : Prop :=
  CoreRun ℓ M0 tr ∧ Valid4 M0 ∧ ∀ p, payloadAt M0 p = 0

/-- No step of `lw` after index `j` moves an endpoint of `rs`, whether or not it is an effect
    step. -/
def NoMoveAfter (lw : List (LocalStep E C)) (j : Nat) (rs : List (Endpoint E)) : Prop :=
  ∀ (j' : Nat), ∀ t, j < j' → lw[j']? = some t → ∀ r ∈ rs, ¬ Moves r t

/-! ## Registry (the registry contract) -/

/-- The registry contract, registry ownership consistency over the whole lifecycle, for a registry created
    at run time or in `M0`. With canonical names for its commits and consistency in each, if the data it has
    before any retained commit (its initial data) designates only endpoints it owns (the hypothesis on
    the creating commit), then in every state every designated endpoint (entries and `Res`)
    is the registry's. -/
def RegistrationConsistency {N K : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C) (R : Registry.Role N K E Msg) :
    Prop :=
  ∀ (tr : List (TraceStep W X U E C)) creR, RunHypotheses ℓ M0 tr → CanonicalNamesFor creR tr →
    SatisfiedThroughout (fun h => ∀ c ∈ h, Registry.Consistent R ℓ c.view c.steps) creR tr →
    (∀ j ≤ tr.length, (retainedHistory creR (tr.take j) : List (CommittedExecution E C)) = [] →
      ∀ b d, (identities M0 (stateAt M0 tr j).k.J).executor b = some creR →
        (stateAt M0 tr j).k.M.2.lookup b = some d →
        ∀ p, Registry.Designates R d p → ownerOf (stateAt M0 tr j).k.M p = some b) →
    ∀ j ≤ tr.length, ∀ b d, (identities M0 (stateAt M0 tr j).k.J).executor b = some creR →
      (stateAt M0 tr j).k.M.2.lookup b = some d →
      ∀ p, Registry.Designates R d p → ownerOf (stateAt M0 tr j).k.M p = some b

/-- The registry contract, accepted additions (additions only): on a history satisfying contract R, every
    entry a commit adds comes from a read occurrence of `create` or `register` of that name, in that commit
    or an earlier one, accepted by `Allow` at its read. Removals are free, so nothing is said of
    them. -/
theorem additions_accepted {N K : Type} {π : Protocol E Msg} {ρE : EnvironmentInterpretation E C} {ℓ : C → C → Prop}
    {R : Registry.Role N K E Msg} {h : List (CommittedExecution E C)} (hc : Registry.Contract R π ρE ℓ h) :
    ∀ k c n p, h[k]? = some c → Registry.Adds R c n p →
      ∃ (mo : MessageOccurrence Msg), ∃ cb Λ, ReadOccurrence h mo cb ∧ mo.step.1 ≤ k ∧ viewAt h mo.step = some Λ ∧
        R.allow Λ cb mo.message ∧
        ((∃ κ, R.request mo.message = some (.create n κ)) ∨ R.request mo.message = some (.register n p)) := by
  obtain ⟨_, ⟨a⟩, _, _⟩ := hc
  intro k c n p hk hadd
  obtain ⟨cb, hr, hle, ⟨Λ, hv, hal⟩, hkind⟩ := a.grounded k c n p hk hadd
  refine ⟨a.request k n, cb, Λ, hr, hle, hv, hal, ?_⟩
  rcases hkind with ⟨κ, hq, _⟩ | ⟨hq, _⟩
  · exact .inl ⟨κ, hq⟩
  · exact .inr hq

/-- The registry contract, discovery by lookup and discovery of a retained peer. A commit of the registry at
    `j`, with canonical names, executes a lookup with effect steps `S`: a dup across the entry `q` and the
    transfer of the new end `g` over `cb`. If nothing else in the commit moves `q̄`, `cb̄`, `g` or `ḡ`, then
    after the commit the owner of `cb̄` at the commit holds `g`, and the owner of `q̄` at the commit holds
    `ḡ`: the requester is connected to the actual counterpart of the entry by a channel
    allocated in that commit. Discovery of a retained peer: if the service owns `q̄` at the commit
    (PeerRetained), the requester is connected to it. -/
def DiscoveryCorrectness {N K : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C) (R : Registry.Role N K E Msg) :
    Prop :=
  ∀ (tr : List (TraceStep W X U E C)) creR j Λ lw m cb g S n i i' q f σ creA creP,
    RunHypotheses ℓ M0 tr → CanonicalNamesFor creR tr → CommitsAt tr j creR Λ lw →
    R.request m = some (.lookup n) → Registry.LookupEffect R m cb [g] Λ lw S →
    lw[i]? = some (LocalStep.duplicate q f σ) → lw[i']? = some (LocalStep.transfer g cb) → i ∈ S → i' ∈ S →
    NoOtherMove lw S [q.dual, cb.dual, g, g.dual] →
    OwnerIs M0 (stateAt M0 tr j) creA cb.dual → OwnerIs M0 (stateAt M0 tr j) creP q.dual →
    OwnerIs M0 (stateAt M0 tr (j + 1)) creA g ∧ OwnerIs M0 (stateAt M0 tr (j + 1)) creP g.dual ∧
      g.channel ∉ (stateAt M0 tr j).k.M.1.L

/-! ## Provider (the provider contract) -/

/-- The provider contract, provisioned child and initial capabilities of a child. A commit of the provider
    at `j`, with canonical names, has effect steps `S` for a request: the spawn of data `v` with spawn end
    `q`. After the commit the child `b` (the owner of `q̄`) is new, has data `v`, and owns exactly `q̄`, its
    access ends and `h`. Two facts about `v` are kept apart: `Prov` allowed it (the policy, from contract P),
    and it is a typed initial state of the Typed Program Model instance `I` (`TypedInitialData`, typed
    creation), which comes from the provider's commit conforming with a type of `T` whose children are typed
    (Typed Program Model clause 4, `ChildrenTypedFor`), not from P. -/
def ProvisioningCorrectness (I : Instance E C) (T : I.T → Prop) (M0 : RawState4 U E C) (env : EnvironmentClause E C)
    (P : Provider.Role E Msg) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) creP j Λ lw m ρ Ns S i q v acc hand,
    RunHypotheses I.ℓ M0 tr → CanonicalNamesFor creP tr → CommitsAt tr j creP Λ lw →
    Provider.ProvisioningEffect env P m ρ Ns Λ lw S i q v acc hand →
    ChildrenTypedFor I T → ConformingCommitIn I T (stateAt M0 tr j) creP lw →
    (∃ Λi, viewAfterSteps Λ (lw.take i) = some Λi ∧ P.prov Λi ρ m v (acc.map (·.k))) ∧
    TypedInitialData I v ∧
    ∃ b, ownerOf (stateAt M0 tr (j + 1)).k.M q.dual = some b ∧
      b ∉ (stateAt M0 tr j).k.M.2.dom ∧ (stateAt M0 tr (j + 1)).k.M.2.lookup b = some v ∧
      ∀ r, ownerOf (stateAt M0 tr (j + 1)).k.M r = some b ↔
        r = q.dual ∨ (∃ a ∈ acc, r = a.childEnd) ∨ (∃ hd, hand = some hd ∧ r = hd.childEnd)

/-- The provider contract, counterparts and handover. Under the no-later-move condition on `q`, `g` and the
    far access ends, the counterparts of the child's endpoints at the end of the creating commit are: of
    `q̄`, the provider; of `h`, the owner of `ρ̄` at the commit; of the access end for `k`, the owner of
    `k̄` at the commit. The condition also keeps `k̄` and `ρ̄` in place within the commit (they
    move only if the provider holds them).

    For `h`, the transfer of `g` over `ρ` gives `g` to the owner of `ρ̄` at that step; it is
    still theirs after the commit only if no later step moves `g`, in `S` or not: in a self-request the
    provider receives `g` and an access step of `S` with `k = q` may transfer it on to the child
    (`NoMoveAfter`). -/
def ChildCounterparts (ℓ : C → C → Prop) (M0 : RawState4 U E C) (env : EnvironmentClause E C) (P : Provider.Role E Msg) :
    Prop :=
  ∀ (tr : List (TraceStep W X U E C)) creP j Λ lw m ρ Ns S i q v acc hand,
    RunHypotheses ℓ M0 tr → CanonicalNamesFor creP tr → CommitsAt tr j creP Λ lw →
    Provider.ProvisioningEffect env P m ρ Ns Λ lw S i q v acc hand →
    NoOtherMove lw S (Provider.providerEnds q acc hand ++ acc.map (fun a => a.k.dual) ++
      (match ρ with | some cb => [cb.dual] | none => [])) →
    let s := stateAt M0 tr j
    let s' := stateAt M0 tr (j + 1)
    OwnerIs M0 s' creP q ∧
    (∀ a ∈ acc, ∀ cre, OwnerIs M0 s cre a.k.dual → OwnerIs M0 s' cre a.childEnd.dual) ∧
    (∀ hd cb, hand = some hd → ρ = some cb → NoMoveAfter lw hd.transferIndex [hd.requesterEnd] →
      ∀ cre, OwnerIs M0 s cre cb.dual → OwnerIs M0 s' cre hd.requesterEnd)

/-! ## Environments (the initial environment contract, environment statements) -/

/-- Environment statements environment delivery, historical delivery correctness. A delivery commit of `A`
    at `j` with canonical names gives the child `d` over `g`. For inheritance or substitution through `r`,
    if `R` owns `r̄` at the commit; for Self or framing (`r = none`), with `R = A`. If nothing else in
    the commit moves `d`, `d̄` or `g`, then right after it `R` owns `d̄` and the owner of `ḡ`
    at the commit owns `d`.

    The second fact needs `ḡ` to stay in place in that commit:
    if `A` itself holds `ḡ`, it may transfer `ḡ` away before it transfers `d` over `g`, and
    `d` then goes to the new owner. If `B ≠ A`, `A` cannot move `ḡ`; in general it is the
    part of H3 (`B` keeps `h = ḡ`) this commit needs. Environment statements claims only the first fact. -/
def EnvironmentDeliveryCorrectness (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E Msg) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) creA creR creB j Λ lw g r d,
    RunHypotheses ℓ M0 tr → CanonicalNamesFor creA tr → CommitsAt tr j creA Λ lw → EnvironmentDelivery π g r d lw →
    DeliveryUndisturbed lw g r d →
    (match r with
     | some r0 => OwnerIs M0 (stateAt M0 tr j) creR r0.dual
     | none => creR = creA) →
    OwnerIs M0 (stateAt M0 tr j) creB g.dual →
    OwnerIs M0 (stateAt M0 tr (j + 1)) creR d.dual ∧
      ((∀ t ∈ lw, ¬ Moves g.dual t) → OwnerIs M0 (stateAt M0 tr (j + 1)) creB d)

/-- Environment statements environment retention, persistent access at `j`: from the delivery (after `jd`)
    `R` keeps `d̄` and `B` holds `d`, and from `B`'s acceptance (after `ja`) its RegistryRef is
    `Endpoint(d)`. These are hypotheses, not contracts. -/
theorem persistent_access_of_retention {M0 : RawState4 U E C} {ρE : EnvironmentInterpretation E C}
    {tr : List (TraceStep W X U E C)} {creB creR : ExecutorIdentity U} {d : Endpoint E} {jd ja j : Nat}
    (hR : HoldsDuring M0 tr creR d.dual (jd + 1) j) (hB : HoldsDuring M0 tr creB d (jd + 1) j)
    (href : ∀ j', ja < j' → j' ≤ j → ∀ b dB,
      (identities M0 (stateAt M0 tr j').k.J).executor b = some creB →
      (stateAt M0 tr j').k.M.2.lookup b = some dB → ρE.registryRef dB = some (.endpoint d))
    (hd : jd < j) (ha : ja < j) (hdata : ∀ b, (identities M0 (stateAt M0 tr j).k.J).executor b = some creB →
      ∃ dB, (stateAt M0 tr j).k.M.2.lookup b = some dB) :
    PersistentAccess M0 ρE (stateAt M0 tr j) creB creR d := by
  obtain ⟨b, hb, ho⟩ := hB j (by omega) (Nat.le_refl _)
  obtain ⟨dB, hdB⟩ := hdata b hb
  exact ⟨b, dB, hb, hdB, href j ha (Nat.le_refl _) b dB hb hdB, ho,
    hR j (by omega) (Nat.le_refl _)⟩

/-- Environment statements observed ownership, observed return. If a view of `B` under a held right contains
    `d̄`, then `B` owns `d̄` in the actual state (with canonical names), so its persistent access to any
    other registry through `d` fails. The converse does not hold. -/
def ObservedOwnership (ℓ : C → C → Prop) (M0 : RawState4 U E C) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) creB j r (p : Endpoint E),
    RunHypotheses ℓ M0 tr → CanonicalNamesFor creB tr → (stateAt M0 tr j).right creB = some r →
    r.view.owned p → OwnerIs M0 (stateAt M0 tr j) creB p

/-! ## The composition unit -/

/-- The composition conditions of the composition unit after binding: `A` (holding `cb̄` at `j2`) requests `B`
    from `P`: at `j2` `P` provisions with `Pending(h)` and hands `g` to `A`; at `j4` `A`
    delivers `d` into `R` (inheritance through `r`, or framing with `R = A`); at `j5` `B`,
    still pending, becomes ready. H1: `A` keeps `g`; H2: no `env` occurrence on `g` from the
    allocation of the handover channel to acceptance other than `A`'s delivery: none in the
    provisioning commit (written by `P` before it transfers `g`), and none in `A`'s other
    commits up to `j5` in `A`'s history retained at `j5` (`A` holds `g` from `j2 + 1`, so no
    one else writes on it); H3: `B` conforms to the child's clause and keeps `h`; retention of `d`
    and `d̄`; `B` keeps its RegistryRef `Endpoint(d)`. -/
def CompositionHypotheses (M0 : RawState4 U E C) (π : Protocol E Msg) (ρE : EnvironmentInterpretation E C) (P : Provider.Role E Msg)
    (tr : List (TraceStep W X U E C)) (creA creP creB creR : ExecutorIdentity U) (j2 j4 j5 j : Nat)
    (cb : Endpoint E) (v : C) (hd : Provider.Handover E) (d : Endpoint E) : Prop :=
  j2 < j4 ∧ j4 < j5 ∧ j5 < j ∧
  -- provisioning (provisioned child, initial capabilities of a child) with a requester's choice of environment
  (∃ ΛP lwP m S i q acc, CommitsAt tr j2 creP ΛP lwP ∧
    Provider.ProvisioningEffect (ProvisioningEnvironment ρE) P m (some cb) [hd.requesterEnd] ΛP lwP S i q v acc (some hd) ∧
    ρE.registryRef v = some (.pending hd.childEnd) ∧ NoEnvironmentMessageOn π hd.requesterEnd lwP ∧
    NoOtherMove lwP S (Provider.providerEnds q acc (some hd) ++ [cb.dual]) ∧
    OwnerIs M0 (stateAt M0 tr (j2 + 1)) creB q.dual) ∧
  -- delivery (the initial environment contract a requester's choice of environment) with H1 and H2
  HoldsDuring M0 tr creA hd.requesterEnd (j2 + 1) j ∧
  (∃ ΛA lwA r, CommitsAt tr j4 creA ΛA lwA ∧ EnvironmentDelivery π hd.requesterEnd r d lwA ∧
    DeliveryUndisturbed lwA hd.requesterEnd r d ∧
    (match r with
     | some r0 => OwnerIs M0 (stateAt M0 tr j4) creR r0.dual
     | none => creR = creA)) ∧
  (∀ c ∈ retainedHistory creA (tr.take (j5 + 1)), c.traceIndex ≠ j4 → j2 < c.traceIndex → c.traceIndex ≤ j5 →
    NoEnvironmentMessageOn π hd.requesterEnd c.steps) ∧
  -- acceptance (H3)
  HoldsDuring M0 tr creB hd.childEnd (j2 + 1) j ∧ SatisfiedThroughout (EnvironmentAcceptanceContract π ρE) creB tr ∧
  (∃ ΛB lwB, CommitsAt tr j5 creB ΛB lwB ∧ ρE.registryRef ΛB.data = some (.pending hd.childEnd) ∧
    ∀ ΛB', viewAfterSteps ΛB lwB = some ΛB' → ∃ d', ρE.registryRef ΛB'.data = some (.endpoint d')) ∧
  -- retention
  HoldsDuring M0 tr creR d.dual (j4 + 1) j ∧ HoldsDuring M0 tr creB d (j4 + 1) j ∧
  RegistryRefKept M0 ρE tr creB j5 j

/-- The conclusion of the composition unit at `j`: `B` was created with the data `v` that `Prov` allowed, `A`
    holds `g` with `ḡ = h` held by `B`, and `B` has persistent access to `R` through the
    endpoint `A` delivered. -/
def CompositionConclusion (M0 : RawState4 U E C) (ρE : EnvironmentInterpretation E C) (tr : List (TraceStep W X U E C))
    (creA creB creR : ExecutorIdentity U) (j2 j : Nat) (v : C) (hd : Provider.Handover E) (d : Endpoint E) : Prop :=
  (∃ b, (identities M0 (stateAt M0 tr (j2 + 1)).k.J).executor b = some creB ∧
    (stateAt M0 tr (j2 + 1)).k.M.2.lookup b = some v) ∧
  OwnerIs M0 (stateAt M0 tr j) creA hd.requesterEnd ∧ OwnerIs M0 (stateAt M0 tr j) creB hd.childEnd ∧
  PersistentAccess M0 ρE (stateAt M0 tr j) creB creR d

/-- The composition unit, steps 2–5 as one theorem (provisioning, handover, delivery, acceptance): with `A`
    holding `cb̄` at `j2`, the composition conditions give the conclusion. -/
def CompositionUnit (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E Msg)
    (ρE : EnvironmentInterpretation E C) (P : Provider.Role E Msg) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) creA creP creB creR j2 j4 j5 j cb v hd d,
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr → OwnerIs M0 (stateAt M0 tr j2) creA cb.dual →
    CompositionHypotheses M0 π ρE P tr creA creP creB creR j2 j4 j5 j cb v hd d →
    CompositionConclusion M0 ρE tr creA creB creR j2 j v hd d

/-! ### Hypotheses of the system composition theorem

  Each is a hypothesis on one party's behaviour, stated without presupposing the ownership it
  is used for: retention says "once held, kept", and the registry and provider conditions
  quantify over the commits of their histories that execute the request in question; the
  theorem finds those commits from the roles' own ok-answers (policy-conforming answers). -/

/-- Retention: whenever `cre` owns `p` at some state up to `j2`, it owns it from then to
    `j2`. It does not say that `cre` ever owns `p`. -/
def Keeps (M0 : RawState4 U E C) (tr : List (TraceStep W X U E C)) (cre : ExecutorIdentity U) (p : Endpoint E)
    (j2 : Nat) : Prop :=
  ∀ j j', j ≤ j' → j' ≤ j2 → OwnerIs M0 (stateAt M0 tr j) cre p →
    OwnerIs M0 (stateAt M0 tr j') cre p

/-- Retention by whoever holds `p`: every executor that owns `p` at a state up to `j2` keeps
    it to `j2` (H3 for the handover end, whoever the child is). -/
def KeptByHolder (M0 : RawState4 U E C) (tr : List (TraceStep W X U E C)) (p : Endpoint E) (j2 : Nat) :
    Prop :=
  ∀ cre, Keeps M0 tr cre p j2

/-- The composition conditions on every commit of the registry's history `h` that executes
    the lookup `m` received through `cb` with result `[gL]`: the requester `A` holds `c = cb̄`
    at the commit's start; the service `P` holds the far end of every entry of the looked-up
    name in the commit's tables (discovery of a retained peer, PeerRetained); and nothing outside the lookup's
    effect steps moves `q̄`, `cb̄`, `gL` or `ḡL` (the no-later-move condition of discovery by lookup).
    Excluded: lookups executed while the requester does not hold its end, or while the
    service does not hold its entry. -/
def LookupConditions {N K : Type} (M0 : RawState4 U E C) (Rg : Registry.Role N K E Msg)
    (tr : List (TraceStep W X U E C)) (creA creP : ExecutorIdentity U) (m : Msg) (cb gL : Endpoint E)
    (h : List (CommittedExecution E C)) : Prop :=
  ∀ c ∈ h, ∀ S, Registry.LookupEffect Rg m cb [gL] c.view c.steps S →
    OwnerIs M0 (stateAt M0 tr c.traceIndex) creA cb.dual ∧
    (∀ n q, Rg.request m = some (.lookup n) →
      (Rg.entry c.view.data n = some q ∨ ∃ Λ', viewAfterSteps c.view c.steps = some Λ' ∧ Rg.entry Λ'.data n = some q) →
      OwnerIs M0 (stateAt M0 tr c.traceIndex) creP q.dual) ∧
    ∀ (i : Nat), ∀ q f σ, c.steps[i]? = some (LocalStep.duplicate q f σ) → i ∈ S →
      NoOtherMove c.steps S [q.dual, cb.dual, gL, gL.dual]

/-- The composition conditions on every commit of the provider's history `h` that provisions
    for `m` received through `cb` with result `[g]`: it comes at or after `jL`, the point at
    which discovery is observed (temporal order); the provider's choices: environment a requester's choice
    of environment (`Pending(h)`), no `env` occurrence on `g` (H2 in the provisioning commit), and the
    no-later-move conditions of counterparts and handover. Excluded: provisioning through the bound channel
    before discovery is observed, in particular in the lookup commit itself (a registry that is also
    the provider may transfer `g` over `ḡL` before handing `gL` to the requester, and `g` then
    does not reach the requester). -/
def ProvisioningConditions (π : Protocol E Msg) (ρE : EnvironmentInterpretation E C)
    (P : Provider.Role E Msg) (jL : Nat) (m : Msg) (cb g : Endpoint E)
    (h : List (CommittedExecution E C)) : Prop :=
  ∀ c ∈ h, ∀ S i q v acc hd,
    Provider.ProvisioningEffect (ProvisioningEnvironment ρE) P m (some cb) [g] c.view c.steps S i q v acc (some hd) →
    jL ≤ c.traceIndex ∧
    ρE.registryRef v = some (.pending hd.childEnd) ∧ NoEnvironmentMessageOn π hd.requesterEnd c.steps ∧
    NoOtherMove c.steps S (Provider.providerEnds q acc (some hd) ++ acc.map (fun a => a.k.dual) ++ [cb.dual]) ∧
    NoMoveAfter c.steps hd.transferIndex [hd.requesterEnd]

/-- The composition unit, steps 1–5 as one theorem (discovery, provisioning, environment), from the roles'
    contracts at the observation points and the proved role theorems:
    1. discovery: the registry's history retained at `jL` has an ok-answer `[gL]` to
       `lookup(nL)` through `cb0`; policy-conforming answers gives the accepted read (`Allow`) and a commit
       executing the lookup, and discovery by lookup with discovery of a retained peer give `gL` to `A` and
       `ḡL` to `P`, allocated there;
    2. provisioning: the provider's history retained at `jP` has an ok-answer `[g]` to `mP`
       through `ḡL`; policy-conforming answers gives the accepted read (`P.accepts`) and a provisioning
       commit at `j2 < jP` with handover `g`, and provisioned child, initial capabilities of a child,
       counterparts and handover give the child, its data `v` (allowed by `Prov`, typed by the Typed Program
       Model), `A` holding `g` and the child holding `ḡ = h`;
    3. environment: `A` delivers `d` over `g` at `j4 ≥ jP`, the executor `B` holding `h` at
       `j5` accepts, and with the retention hypotheses `CompositionUnit` applies.
    Discovery feeds provisioning: the provisioning commit comes at or after `jL`
    (`ProvisioningConditions`), so after the lookup commit `jR < jL`; `A` received `gL` there
    (discovery by lookup) and keeps it to `jP` (retention), so it holds `gL` when `P` executes, which is what
    counterparts and handover needs to give `g` to `A`. No ownership that a step derives is assumed again, and
    nothing is said of who wrote a request or reads an answer. -/
def SystemComposition {N K : Type} (I : Instance E C) (T : I.T → Prop) (M0 : RawState4 U E C)
    (π : Protocol E Msg) (ρE : EnvironmentInterpretation E C) (Rg : Registry.Role N K E Msg) (P : Provider.Role E Msg) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) creA creReg creP creB creR cb0 jL mL nL gL jP mP g j4 j5 j d,
    RunHypotheses I.ℓ M0 tr → CanonicalNamesAll tr →
    -- 1. discovery: the registry's answer, in its history retained at `jL`
    Registry.Contract Rg π ρE I.ℓ (retainedHistory creReg (tr.take jL)) →
    Rg.request mL = some (.lookup nL) →
    (∃ mo, AnswerOccurrence π (retainedHistory creReg (tr.take jL)) mo cb0 mL (.ok [gL])) →
    LookupConditions M0 Rg tr creA creP mL cb0 gL (retainedHistory creReg (tr.take jL)) →
    -- 2. provisioning: the provider's answer through `ḡL`, in its history retained at `jP`
    Provider.Contract π ρE P (retainedHistory creP (tr.take jP)) → P.isRequest mP →
    (∃ mo, AnswerOccurrence π (retainedHistory creP (tr.take jP)) mo gL.dual mP (.ok [g])) →
    ProvisioningConditions π ρE P jL mP gL.dual g (retainedHistory creP (tr.take jP)) →
    -- retention of the access discovery gave: `A` keeps `gL` up to `jP`
    Keeps M0 tr creA gL jP →
    ChildrenTypedFor I T →
    (∀ j' Λ lw, CommitsAt tr j' creP Λ lw → ConformingCommitIn I T (stateAt M0 tr j') creP lw) →
    -- 3. delivery (H1, H2), acceptance (H3), retention
    jP ≤ j4 → j4 < j5 → j5 < j →
    Keeps M0 tr creA g j →
    (∃ ΛA lwA r, CommitsAt tr j4 creA ΛA lwA ∧ EnvironmentDelivery π g r d lwA ∧
      DeliveryUndisturbed lwA g r d ∧
      (match r with
       | some r0 => OwnerIs M0 (stateAt M0 tr j4) creR r0.dual
       | none => creR = creA)) →
    (∀ c ∈ retainedHistory creA (tr.take (j5 + 1)), c.traceIndex ≠ j4 → c.traceIndex ≤ j5 →
      NoEnvironmentMessageOn π g c.steps) →
    KeptByHolder M0 tr g.dual j → OwnerIs M0 (stateAt M0 tr j5) creB g.dual →
    SatisfiedThroughout (EnvironmentAcceptanceContract π ρE) creB tr →
    (∃ ΛB lwB, CommitsAt tr j5 creB ΛB lwB ∧ ρE.registryRef ΛB.data = some (.pending g.dual) ∧
      ∀ ΛB', viewAfterSteps ΛB lwB = some ΛB' → ∃ d', ρE.registryRef ΛB'.data = some (.endpoint d')) →
    Keeps M0 tr creR d.dual j → Keeps M0 tr creB d j → RegistryRefKept M0 ρE tr creB j5 j →
    -- conclusion: an accepted lookup executed at `jR < jL` connects `A` and `P` by `gL`; an
    -- accepted request through `ḡL`, executed at `j2` with `jR < j2 < jP` while `A` still
    -- holds `gL`, creates `B` with data allowed by `Prov` and typed; `A` and `B` are connected
    -- by `g`, and `B` has persistent access to `R`
    ∃ jR j2 v, jR < jL ∧ jL ≤ j2 ∧ j2 < jP ∧
      (∃ (ro : MessageOccurrence Msg), ∃ Λ, ReadOccurrence (retainedHistory creReg (tr.take jL)) ro cb0 ∧
        ro.message = mL ∧ viewAt (retainedHistory creReg (tr.take jL)) ro.step = some Λ ∧ Rg.allow Λ cb0 mL) ∧
      OwnerIs M0 (stateAt M0 tr (jR + 1)) creA gL ∧ OwnerIs M0 (stateAt M0 tr (jR + 1)) creP gL.dual ∧
      gL.channel ∉ (stateAt M0 tr jR).k.M.1.L ∧
      OwnerIs M0 (stateAt M0 tr j2) creA gL ∧
      (∃ (ro : MessageOccurrence Msg), ∃ Λ, ReadOccurrence (retainedHistory creP (tr.take jP)) ro gL.dual ∧
        ro.message = mP ∧ viewAt (retainedHistory creP (tr.take jP)) ro.step = some Λ ∧ P.accepts Λ gL.dual mP) ∧
      (∃ Λi G, P.prov Λi (some gL.dual) mP v G) ∧ TypedInitialData I v ∧
      (∃ b, (identities M0 (stateAt M0 tr (j2 + 1)).k.J).executor b = some creB ∧
        b ∉ (stateAt M0 tr j2).k.M.2.dom ∧ (stateAt M0 tr (j2 + 1)).k.M.2.lookup b = some v) ∧
      OwnerIs M0 (stateAt M0 tr j) creA g ∧ OwnerIs M0 (stateAt M0 tr j) creB g.dual ∧
      PersistentAccess M0 ρE (stateAt M0 tr j) creB creR d

end Entelia.Core
