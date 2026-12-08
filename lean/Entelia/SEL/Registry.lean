/-
  Entelia-SEL — The standard registry (`reports/2026-12-08-sel-revision-5-draft.md` D3,
  revision 5 L1; definitions only)

  One registry program: Core's Generic Registry role (`Registry.Role`: table, reserved
  endpoints, `Allow`, provider part) with SEL's parameters. Listing is SEL6 (`Describing`)
  with `TableAgrees` for the role's table; it is not repeated here.

  * Admin ends (D3.2): `admin d e`, the registry's own ends. `grantAdmin` read through an admin
    end dups across it: the registry's new end `⟨f, σ⟩` becomes an admin end, its dual goes to
    the requester (Rule 5.5). `AdminAdded` is the effect obligation for `Mgmt`.
  * Resolution (D3.3): `resolve(n, k)` is a call of SEL3 with result `Resolution`; answers are
    keyed replies. `ResolveResult` is the result relation (Pv2 for an upstream registry, used
    with `KeyedGrounded` and SEL-4); `ForwardRule` is step 2 with non-branching forwarding.
    The key discipline on the environment channel is SEL3's caller discipline, a hypothesis
    over the journal, as in SEL-4.
  * Member record (D3.4): `MemberRecord` (additions by a notice through the recorded end or by
    an Attach; removals by the enumerated maintenance effects); `MemberNotices`, the member
    side.
  * Member migration (D3.5): `OfferRule`, `ConsentRule`, `DetachTransfer`, `MovedOnTransfer`.

  Environment relations are Core's: `RegistryRef` read by the environment interpretation `ρE`.
-/

import Entelia.SEL.Discovery

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-! ## Messages read and written by one commit -/

/-- A commit reads a payload containing `μ` through `p`. -/
def ReadsMessage (cm : CommittedExecution E C) (p : Endpoint E) (μ : Msg) : Prop :=
  ∃ (i : Nat), ∃ u v, cm.steps[i]? = some (LocalStep.read p u v) ∧ 0 < MessageMultiset.count μ v

/-- A commit writes a payload containing `μ` through `p`. -/
def WritesMessage (cm : CommittedExecution E C) (p : Endpoint E) (μ : Msg) : Prop :=
  ∃ (i : Nat), ∃ d v, cm.steps[i]? = some (LocalStep.write p d v) ∧ 0 < MessageMultiset.count μ v

/-- D3.3: what an answer to `resolve` carries: a binding (the endpoint transferred with the
    answer), a refusal, or not found. -/
inductive Resolution (E : Type) where
  | bound (g : Endpoint E)
  | refused
  | notFound

namespace StandardRegistry

/-- D3.2: management requests besides Core's register, unregister and Create. -/
inductive Management (E : Type) where
  | grantAdmin
  | members
  | migrateOut (e : Endpoint E)

/-- D3.4: member notices. -/
inductive Notice where
  | member
  | leave

/-- D3.5: migration messages between registries, with migration ids `Mig`. -/
inductive Migration (Mig E : Type) where
  | offer (μ : Mig) (e : Endpoint E)
  | consent (μ : Mig) (e : Endpoint E)
  | moved (μ : Mig) (e : Endpoint E)

end StandardRegistry

/-- D3.2: the standard registry: Core's registry role, the resolve calls (SEL3) with their
    requests `resolve(n, k)` and acceptance, the management, notice and migration messages, the
    state read from data (admin ends, member records, outstanding forwards `F`, offers and
    consents), the forwarding policy `Fwd(Λ, ρ, n)`, the migration policy `MigAllow(Λ, q)`, and
    the environment interpretation. -/
structure StandardRegistry (N K E Msg Key Req Mig : Type) where
  core : Registry.Role N K E Msg
  protocol : Call.Protocol Msg Key Req (Resolution E)
  resolve : Req → Option (N × Nat)
  resolveAccepts : Call.AcceptancePolicy E Msg Req
  management : Msg → Option (StandardRegistry.Management E)
  notice : Msg → Option StandardRegistry.Notice
  migration : Msg → Option (StandardRegistry.Migration Mig E)
  admin : MessageMultiset Msg → Endpoint E → Prop
  members : MessageMultiset Msg → Endpoint E → Prop
  forward : MessageMultiset Msg → Key → Option (Endpoint E × Key)
  offered : MessageMultiset Msg → Mig → Option (Endpoint E × Endpoint E)
  consented : MessageMultiset Msg → Mig → Option (Endpoint E × Endpoint E)
  fwd : LocalView E (MessageMultiset Msg) → Endpoint E → N → Prop
  migAllow : LocalView E (MessageMultiset Msg) → Endpoint E → Prop
  ρE : EnvironmentInterpretation E (MessageMultiset Msg)

namespace StandardRegistry

variable {N K Key Req Mig : Type} (R : StandardRegistry N K E Msg Key Req Mig)

/-! ## Admin ends (D3.2, SEL-14) -/

/-- D3.2 `grantAdmin` in commit `cm` for the new admin end `e`: `cm` reads `grantAdmin` through
    an end `ρ` that is an admin end in its view, and dups across `ρ`, allocating `e` (the
    registry's end; its dual goes to `o(ρ̄)`, the requester, by Rule 5.5). -/
def GrantsAdmin (cm : CommittedExecution E C) (e : Endpoint E) : Prop :=
  ∃ ρ, R.admin cm.view.data ρ ∧ (∃ μ, R.management μ = some .grantAdmin ∧ ReadsMessage cm ρ μ) ∧
    ∃ (j : Nat), ∃ f σ, cm.steps[j]? = some (LocalStep.duplicate ρ f σ) ∧ e = ⟨f, σ⟩

/-- D3.2, the effect obligation for `Mgmt`: an end that is an admin end at the end of a commit
    and not in its view was added by `grantAdmin` in that commit. Removals are maintenance
    (m1, m3) and are not constrained here. -/
def AdminAdded (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ' e, commitFinalView cm = some Λ' → R.admin Λ'.data e → ¬ R.admin cm.view.data e →
    R.GrantsAdmin cm e

/-! ## Resolution (D3.3, SEL-11) -/

/-- D3.3 step 4 in commit `cm`: an upstream answer `reply(κ', ok(bound g₀))` read through the
    registry's environment endpoint `d`, for a forward `F(κ') = (c̄, κ)` recorded in its view. -/
def ReadsUpstreamBinding (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) (g₀ : Endpoint E) : Prop :=
  ∃ d κ' μ, R.ρE.registryRef cm.view.data = some (.endpoint d) ∧ R.forward cm.view.data κ' = some (cb, κ) ∧
    R.protocol.reply μ = some (κ', .ok (.bound g₀)) ∧ ReadsMessage cm d μ

/-- D3.3, the result relation `RS_res(κ, q, r, cm)` for the service end `c̄` (Pv2 when the
    registry is the upstream one): for `q = resolve(n, k)`,
    * a binding `g` is transferred over `c̄` in `cm`, and is either a fresh binding by the local
      table (a dup across the entry of `n` in a committed table of `cm`, allocating `g`, as
      Core's `LookupEffect`) or passed on from the upstream answer to the forward recorded for
      `(c̄, κ)` (the answered endpoint itself, or the new end of a dup across it);
    * `notFound` only if `n` has no entry in the view;
    * a refusal is unconstrained. -/
def ResolveResult (cb : Endpoint E) : Call.ResultRelation E Msg Key Req (Resolution E) :=
  fun κ q r cm => ∃ n k, R.resolve q = some (n, k) ∧
    match r with
    | .bound g =>
      (∃ (j : Nat), cm.steps[j]? = some (LocalStep.transfer g cb)) ∧
      ((∃ (i : Nat), ∃ e f σ, cm.steps[i]? = some (LocalStep.duplicate e f σ) ∧ g = ⟨f, σ⟩ ∧
          (R.core.entry cm.view.data n = some e ∨
            ∃ Λ', commitFinalView cm = some Λ' ∧ R.core.entry Λ'.data n = some e)) ∨
        ∃ g₀, R.ReadsUpstreamBinding cm cb κ g₀ ∧
          (g = g₀ ∨ ∃ (i : Nat), ∃ f σ, cm.steps[i]? = some (LocalStep.duplicate g₀ f σ) ∧ g = ⟨f, σ⟩))
    | .notFound => R.core.entry cm.view.data n = none
    | .refused => True

/-- D3.3, Pv2 and the answers of the registry itself: keyed grounding of every service end
    with `RS_res` and the resolve acceptance. -/
def ResolveGrounded (h : List (CommittedExecution E C)) : Prop :=
  ∀ cb, KeyedGrounded R.protocol cb R.resolveAccepts (R.ResolveResult cb) h

/-- A forward written in commit `cm`: `call(κ', resolve(n, k'))` through the environment
    endpoint `d` (RegistryRef `Endpoint(d)` in the view), as a write occurrence `(j, μ)`. -/
def ForwardWrite (cm : CommittedExecution E C) (d : Endpoint E) (j : Nat) (μ : Msg) (κ' : Key) (n : N) (k' : Nat) : Prop :=
  R.ρE.registryRef cm.view.data = some (.endpoint d) ∧
    (∃ dd v, cm.steps[j]? = some (LocalStep.write d dd v) ∧ 0 < MessageMultiset.count μ v) ∧
    ∃ q', R.protocol.call μ = some (κ', q') ∧ R.resolve q' = some (n, k')

/-- A resolve request read in commit `cm` through `ρ`, as a read occurrence `(i, μ)`. -/
def ResolveRead (cm : CommittedExecution E C) (ρ : Endpoint E) (i : Nat) (μ : Msg) (κ : Key) (n : N) (k : Nat) : Prop :=
  (∃ u v, cm.steps[i]? = some (LocalStep.read ρ u v) ∧ 0 < MessageMultiset.count μ v) ∧
    ∃ q, R.protocol.call μ = some (κ, q) ∧ R.resolve q = some (n, k)

/-- D3.3 step 2, on one commit: every forward written through the environment endpoint is for
    a resolve request read in the same commit, for a name with no entry in the view, with budget
    `k' + 1`, admitted by `Fwd`, and recorded in the final `F(κ') = (ρ, κ)`; and forwarding does
    not branch: distinct forward write occurrences are for distinct read occurrences. -/
def ForwardRuleIn (cm : CommittedExecution E C) : Prop :=
  ∃ src : Nat × Msg → Nat × Msg,
    (∀ d (j : Nat) μ κ' n k', R.ForwardWrite cm d j μ κ' n k' →
      ∃ ρ κ, R.ResolveRead cm ρ (src (j, μ)).1 (src (j, μ)).2 κ n (k' + 1) ∧
        R.core.entry cm.view.data n = none ∧ R.fwd cm.view ρ n ∧
        ∀ Λ', commitFinalView cm = some Λ' → R.forward Λ'.data κ' = some (ρ, κ)) ∧
    (∀ d d' (j j' : Nat) μ μ' κ₁ κ₂ n₁ n₂ k₁ k₂, R.ForwardWrite cm d j μ κ₁ n₁ k₁ →
      R.ForwardWrite cm d' j' μ' κ₂ n₂ k₂ → src (j, μ) = src (j', μ') → (j, μ) = (j', μ'))

/-- D3.3 step 2 on a history. -/
def ForwardRule (h : List (CommittedExecution E C)) : Prop := ∀ cm ∈ h, R.ForwardRuleIn cm

/-! ## Member record (D3.4, SEL-12) -/

/-- D3.5 Attach of `e` in commit `cm`: a consent `(μ, e, q̄)` recorded in its view, a read of
    `moved(μ, e)` through `q̄`, and `e` owned at its end. -/
def Attaches (cm : CommittedExecution E C) (e : Endpoint E) : Prop :=
  ∃ μ qb, R.consented cm.view.data μ = some (e, qb) ∧
    (∃ μm, R.migration μm = some (.moved μ e) ∧ ReadsMessage cm qb μm) ∧
    ∀ Λ', commitFinalView cm = some Λ' → Λ'.owned e

/-- D3.4, the registry side: an end added to the member records in a commit was added (i) on a
    `member` notice read through it in that commit, or (ii) by an Attach; an end removed was
    not owned at the end of the commit (m1), or a `leave` notice was read through it (m2), or
    the commit transfers it (Detach, m3). -/
def MemberRecord (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ' e, commitFinalView cm = some Λ' →
    (R.members Λ'.data e → ¬ R.members cm.view.data e →
      (∃ μ, R.notice μ = some .member ∧ ReadsMessage cm e μ) ∨ R.Attaches cm e) ∧
    (R.members cm.view.data e → ¬ R.members Λ'.data e →
      ¬ Λ'.owned e ∨ (∃ μ, R.notice μ = some .leave ∧ ReadsMessage cm e μ) ∨
        ∃ (j : Nat), ∃ q, cm.steps[j]? = some (LocalStep.transfer e q))

/-- D3.4, the member side, for a program whose RegistryRef is read by `ρE` with notice decoder
    `notice`: a `member` notice is written only through the environment endpoint of the
    commit's view (RegistryRef `Endpoint(d)`, `d` owned). -/
def MemberNotices (ρE : EnvironmentInterpretation E C) (notice : Msg → Option Notice)
    (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ p μ, notice μ = some .member → WritesMessage cm p μ →
    ρE.registryRef cm.view.data = some (.endpoint p) ∧ cm.view.owned p

/-! ## Member migration (D3.5, SEL-13) -/

/-- D3.5 Offer: `offer(μ, e)` is written through `q` only with `MigAllow(Λ, q)`, after an admin
    `migrateOut(e)` read through an admin end (in this commit or an earlier one of the history),
    for a member end `e`, recording `(e, q)` as offered under `μ`. -/
def OfferRule (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat), ∀ cm, h[k]? = some cm → ∀ q μ e μo, R.migration μo = some (.offer μ e) → WritesMessage cm q μo →
    R.migAllow cm.view q ∧ R.members cm.view.data e ∧
    (∃ (k' : Nat), ∃ cm' ρ μr, k' ≤ k ∧ h[k']? = some cm' ∧ R.admin cm'.view.data ρ ∧
      R.management μr = some (.migrateOut e) ∧ ReadsMessage cm' ρ μr) ∧
    ∀ Λ', commitFinalView cm = some Λ' → R.offered Λ'.data μ = some (e, q)

/-- D3.5 Consent: `consent(μ, e)` is written through `q̄` only with `MigAllow(Λ, q̄)`, after
    reading `offer(μ, e)` through `q̄` in this commit or an earlier one, recording the consent
    `(e, q̄)` under `μ`. -/
def ConsentRule (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat), ∀ cm, h[k]? = some cm → ∀ qb μ e μc, R.migration μc = some (.consent μ e) → WritesMessage cm qb μc →
    R.migAllow cm.view qb ∧
    (∃ ro, ReadOccurrence h ro qb ∧ R.migration ro.message = some (.offer μ e) ∧ ro.step.1 ≤ k) ∧
    ∀ Λ', commitFinalView cm = some Λ' → R.consented Λ'.data μ = some (e, qb)

/-- D3.5 Detach + Transfer: a commit that transfers a member end `e` over `q` has an offer
    `(e, q)` under some `μ` in its view, a consent `consent(μ, e)` read through `q` in this
    commit or an earlier one, writes `moved(μ, e)` through `q`, and at its end no alias, member
    record, admin end or outstanding forward of the registry contains `e`. -/
def DetachTransfer (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat), ∀ cm, h[k]? = some cm → ∀ (j : Nat) e q, cm.steps[j]? = some (LocalStep.transfer e q) →
    R.members cm.view.data e →
    ∃ μ, R.offered cm.view.data μ = some (e, q) ∧
      (∃ ro, ReadOccurrence h ro q ∧ R.migration ro.message = some (.consent μ e) ∧ ro.step.1 ≤ k) ∧
      (∃ μm, R.migration μm = some (.moved μ e) ∧ WritesMessage cm q μm) ∧
      ∀ Λ', commitFinalView cm = some Λ' →
        (∀ n, R.core.entry Λ'.data n ≠ some e) ∧ ¬ R.members Λ'.data e ∧ ¬ R.admin Λ'.data e ∧
          ∀ κ' κ, R.forward Λ'.data κ' ≠ some (e, κ)

/-- D3.5: `moved(μ, e)` is written through `q` only in a commit that transfers `e` over `q`. -/
def MovedOnTransfer (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ q μm μ e, R.migration μm = some (.moved μ e) → WritesMessage cm q μm →
    ∃ (j : Nat), cm.steps[j]? = some (LocalStep.transfer e q)

/-- D3.2–D3.5: the standard registry contract on a retained history: Core's registry
    contract is assumed separately where used; SEL adds admin attenuation, resolution
    (grounded answers and the forward rule), the member record and migration. -/
structure Contract (h : List (CommittedExecution E C)) : Prop where
  admin : R.AdminAdded h
  resolve : R.ResolveGrounded h
  forward : R.ForwardRule h
  members : R.MemberRecord h
  offer : R.OfferRule h
  consent : R.ConsentRule h
  detach : R.DetachTransfer h
  moved : R.MovedOnTransfer h

end StandardRegistry

end Entelia.SEL
