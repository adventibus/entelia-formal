/-
  Entelia-SEL — The standard registry (`spec/sel.md`: the standard environment; definitions only)

  One registry program: Core's Generic Registry role (`Registry.Role`: table, reserved
  endpoints, `Allow`, provider part) with SEL's parameters. Listing is discovery by descriptions and listing
  (`Describing`) with `TableAgrees` for the role's table; it is not repeated here.

  * Admin ends (the standard registry): `admin d e`, the registry's own ends. `grantAdmin` read through an
    admin end dups across it: the registry's new end `⟨f, σ⟩` becomes an admin end, its dual goes to
    the requester (Rule 5.5). `AdminAdded` is the effect obligation for `Mgmt`.
  * Resolution (hierarchical resolution): `resolve(n, k)` is a call of the call protocol with result
    `Resolution`; answers are keyed replies. `ResolveResult` is the result relation (Pv2 for an upstream
    registry, used with `KeyedGrounded` and call correspondence). `ForwardRule` is step 2: every forward is
    for a resolve read in the same commit, non-branching over message occurrences (Core's
    `MessageOccurrence`, multiplicity included), with a key never used before in the history
    (the call protocol's caller discipline, as a program rule), and recorded in `F`. `ForwardRecord`
    grounds every entry of `F` in its forward, keeps it unchanged until it is consumed by a
    reply to the requester (or the requester end is gone), and never replaces it; the
    creation data has no entry (`ForwardEmpty`). The original requester's keys follow the call protocol's
    caller discipline as call correspondence's hypothesis (common executor contracts) on its channel, as the
    forwards' do on `d_r` (`ForwardKeysFresh`).
  * Member record: `MemberRecord` (additions by a notice through the recorded end or by
    an Attach; removals by the enumerated maintenance effects); `MemberNotices`, the member
    side.
  * Member migration: migration ids are channel names allocated by the offer
    (`OfferRule`, fresh by freshness of prescribed names under CanonicalNames); members recorded as
    registries are not offered; `ConsentRule`; `DetachTransfer` (aliases, descriptions, records, admin ends,
    outstanding forwards and accepted work of the end removed); `MovedInDetach` (`moved` only in
    the Detach + Transfer of the offered and consented migration).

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

/-- A message occurrence of commit `cm` (Core's `MessageOccurrence`, copy index included) written
    through `p`. -/
def WriteIn (cm : CommittedExecution E C) (mo : MessageOccurrence Msg) (p : Endpoint E) : Prop :=
  mo.step.1 = 0 ∧ WriteOccurrence [cm] mo p

/-- A message occurrence of commit `cm` read through `p`. -/
def ReadIn (cm : CommittedExecution E C) (mo : MessageOccurrence Msg) (p : Endpoint E) : Prop :=
  mo.step.1 = 0 ∧ ReadOccurrence [cm] mo p

/-- Hierarchical resolution: what an answer to `resolve` carries: a binding (the endpoint transferred with the
    answer), a refusal, or not found. -/
inductive Resolution (E : Type) where
  | bound (g : Endpoint E)
  | refused
  | notFound

namespace StandardRegistry

/-- The standard registry: management requests besides Core's register, unregister and Create (`members` is a
    keyed call, `MembersListed`). -/
inductive Management (E : Type) where
  | grantAdmin
  | migrateOut (e : Endpoint E)

/-- The member record: member notices. -/
inductive Notice where
  | member
  | leave

/-- Member migration: migration messages between registries, with migration ids `Mig` (channel names in the
    standard registry). -/
inductive Migration (Mig E : Type) where
  | offer (μ : Mig) (e : Endpoint E)
  | consent (μ : Mig) (e : Endpoint E)
  | moved (μ : Mig) (e : Endpoint E)

end StandardRegistry

/-- The standard registry: Core's registry role, the resolve calls (the call protocol) with their
    requests `resolve(n, k)` and acceptance, the management, notice and migration messages
    (migration ids are channel names), the state read from data (admin ends, member records,
    outstanding forwards `F`, offers and consents, members recorded as registries, ends with
    accepted but unanswered requests, names with a description), the forwarding policy
    `Fwd(Λ, ρ, n)`, the migration policy `MigAllow(Λ, q)`, and the environment
    interpretation. -/
structure StandardRegistry (N K E Msg Key Req : Type) where
  core : Registry.Role N K E Msg
  protocol : Call.Protocol Msg Key Req (Resolution E)
  resolve : Req → Option (N × Nat)
  resolveAccepts : Call.AcceptancePolicy E Msg Req
  management : Msg → Option (StandardRegistry.Management E)
  notice : Msg → Option StandardRegistry.Notice
  migration : Msg → Option (StandardRegistry.Migration E E)
  admin : MessageMultiset Msg → Endpoint E → Prop
  members : MessageMultiset Msg → Endpoint E → Prop
  forward : MessageMultiset Msg → Key → Option (Endpoint E × Key)
  offered : MessageMultiset Msg → E → Option (Endpoint E × Endpoint E)
  consented : MessageMultiset Msg → E → Option (Endpoint E × Endpoint E)
  registryMember : MessageMultiset Msg → Endpoint E → Prop
  pendingFrom : MessageMultiset Msg → Endpoint E → Prop
  described : MessageMultiset Msg → N → Prop
  fwd : LocalView E (MessageMultiset Msg) → Endpoint E → N → Prop
  migAllow : LocalView E (MessageMultiset Msg) → Endpoint E → Prop
  ρE : EnvironmentInterpretation E (MessageMultiset Msg)

namespace StandardRegistry

variable {N K Key Req : Type} (R : StandardRegistry N K E Msg Key Req)

/-! ## Admin ends (the standard registry, admin authority provenance) -/

/-- The standard registry `grantAdmin` in commit `cm` for the new admin end `e`: `cm` reads `grantAdmin`
    through an end `ρ` that is an admin end in its view, and dups across `ρ`, allocating `e` (the
    registry's end; its dual goes to `o(ρ̄)`, the requester, by Rule 5.5). -/
def GrantsAdmin (cm : CommittedExecution E C) (e : Endpoint E) : Prop :=
  ∃ ρ, R.admin cm.view.data ρ ∧ (∃ μ, R.management μ = some .grantAdmin ∧ ReadsMessage cm ρ μ) ∧
    ∃ (j : Nat), ∃ f σ, cm.steps[j]? = some (LocalStep.duplicate ρ f σ) ∧ e = ⟨f, σ⟩

/-- The standard registry, the effect obligation for `Mgmt`: an end that is an admin end at the end of a
    commit was one in its view or was added by `grantAdmin` in that commit. Removals are maintenance
    (m1, m3) and are not constrained here. -/
def AdminAdded (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ' e, commitFinalView cm = some Λ' → R.admin Λ'.data e →
    R.admin cm.view.data e ∨ R.GrantsAdmin cm e

/-! ## Resolution (hierarchical resolution, resolution correctness) -/

/-- Hierarchical resolution step 4 in commit `cm`: an upstream answer `reply(κ', ok(bound g₀))` read through
    the registry's environment endpoint `d`, for a forward `F(κ') = (c̄, κ)` recorded in its view; the
    forward is consumed (no entry for `κ'` at the end of the commit). -/
def ReadsUpstreamBinding (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) (g₀ : Endpoint E) : Prop :=
  ∃ d κ' μ, R.ρE.registryRef cm.view.data = some (.endpoint d) ∧ R.forward cm.view.data κ' = some (cb, κ) ∧
    R.protocol.reply μ = some (κ', .ok (.bound g₀)) ∧ ReadsMessage cm d μ ∧
    ∀ Λ', commitFinalView cm = some Λ' → R.forward Λ'.data κ' = none

/-- Hierarchical resolution, the result relation `RS_res(κ, q, r, cm)` for the service end `c̄` (Pv2 when the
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

/-- Hierarchical resolution, Pv2 and the answers of the registry itself: keyed grounding of every service end
    with `RS_res` and the resolve acceptance. -/
def ResolveGrounded (h : List (CommittedExecution E C)) : Prop :=
  ∀ cb, KeyedGrounded R.protocol cb R.resolveAccepts (R.ResolveResult cb) h

/-- A forward written in commit `cm`: the occurrence `mo` of `call(κ', resolve(n, k'))` through
    the environment endpoint `d` (RegistryRef `Endpoint(d)` in the view). -/
def ForwardWrite (cm : CommittedExecution E C) (d : Endpoint E) (mo : MessageOccurrence Msg) (κ' : Key) (n : N)
    (k' : Nat) : Prop :=
  R.ρE.registryRef cm.view.data = some (.endpoint d) ∧ WriteIn cm mo d ∧
    ∃ q', R.protocol.call mo.message = some (κ', q') ∧ R.resolve q' = some (n, k')

/-- A resolve request read in commit `cm` through `ρ`: the occurrence `mo` of
    `call(κ, resolve(n, k))`. -/
def ResolveRead (cm : CommittedExecution E C) (ρ : Endpoint E) (mo : MessageOccurrence Msg) (κ : Key) (n : N)
    (k : Nat) : Prop :=
  ReadIn cm mo ρ ∧ ∃ q, R.protocol.call mo.message = some (κ, q) ∧ R.resolve q = some (n, k)

/-- Hierarchical resolution step 2, on one commit: every forward occurrence is for a resolve occurrence read
    in the same commit, for a name with no entry in the view, with budget `k' + 1`, admitted by `Fwd`;
    its key has no entry of `F` in the view and is recorded in the final `F(κ') = (ρ, κ)`.
    Forwarding does not branch: distinct forward occurrences (multiplicity included) are for
    distinct read occurrences, and carry distinct keys. -/
def ForwardRuleIn (cm : CommittedExecution E C) : Prop :=
  ∃ src : MessageOccurrence Msg → MessageOccurrence Msg,
    (∀ d mo κ' n k', R.ForwardWrite cm d mo κ' n k' →
      ∃ ρ κ, R.ResolveRead cm ρ (src mo) κ n (k' + 1) ∧
        R.core.entry cm.view.data n = none ∧ R.fwd cm.view ρ n ∧ R.forward cm.view.data κ' = none ∧
        ∀ Λ', commitFinalView cm = some Λ' → R.forward Λ'.data κ' = some (ρ, κ)) ∧
    (∀ d d' mo mo' κ₁ κ₂ n₁ n₂ k₁ k₂, R.ForwardWrite cm d mo κ₁ n₁ k₁ → R.ForwardWrite cm d' mo' κ₂ n₂ k₂ →
      (src mo = src mo' ∨ κ₁ = κ₂) → mo = mo')

/-- Hierarchical resolution, keys: the call protocol's caller discipline as a rule of the registry's own
    history: forwards in distinct commits carry distinct keys, so an answer to a consumed forward can never
    be taken for a later one. -/
def ForwardKeysFresh (h : List (CommittedExecution E C)) : Prop :=
  ∀ (i j : Nat), ∀ cmi cmj d d' moi moj κ' ni nj ki kj, h[i]? = some cmi → h[j]? = some cmj →
    R.ForwardWrite cmi d moi κ' ni ki → R.ForwardWrite cmj d' moj κ' nj kj → i = j

/-- Hierarchical resolution, the outstanding forwards `F`, on one commit:
    * an entry is added only with a forward of that key in the commit (whose source it records,
      by `ForwardRuleIn`);
    * an entry is never replaced: it is kept, or removed when the commit writes a reply with the
      requester's key through the requester end, or when the requester end is not owned at its
      end (maintenance m1, Detach). -/
def ForwardRecordIn (cm : CommittedExecution E C) : Prop :=
  ∀ Λ', commitFinalView cm = some Λ' → ∀ κ',
    (∀ x, R.forward Λ'.data κ' = some x → R.forward cm.view.data κ' ≠ some x →
      ∃ d mo n k', R.ForwardWrite cm d mo κ' n k') ∧
    ∀ ρ κ, R.forward cm.view.data κ' = some (ρ, κ) →
      R.forward Λ'.data κ' = some (ρ, κ) ∨
        (R.forward Λ'.data κ' = none ∧
          ((∃ μ out, R.protocol.reply μ = some (κ, out) ∧ WritesMessage cm ρ μ) ∨ ¬ Λ'.owned ρ))

/-- Hierarchical resolution: no outstanding forward in data `v` (`F_init = ∅`); with `ForwardRecordIn` on a
    history linked from `v`, every entry of `F` is grounded in a forward of that history. -/
def ForwardEmpty (v : C) : Prop := ∀ κ', R.forward v κ' = none

/-- Hierarchical resolution step 2 and the record `F` on a history. -/
def ForwardRule (h : List (CommittedExecution E C)) : Prop :=
  (∀ cm ∈ h, R.ForwardRuleIn cm ∧ R.ForwardRecordIn cm) ∧ R.ForwardKeysFresh h

/-! ## Member record (the member record soundness) -/

/-- Member migration Attach of `e` in commit `cm`: a consent `(μ, e, q̄)` recorded in its view, a read of
    `moved(μ, e)` through `q̄`, and `e` owned at its end. -/
def Attaches (cm : CommittedExecution E C) (e : Endpoint E) : Prop :=
  ∃ μ qb, R.consented cm.view.data μ = some (e, qb) ∧
    (∃ μm, R.migration μm = some (.moved μ e) ∧ ReadsMessage cm qb μm) ∧
    ∀ Λ', commitFinalView cm = some Λ' → Λ'.owned e

/-- The member record, the registry side: an end in the member records at the end of a commit was in them in
    its view, or was added (i) on a `member` notice read through it in that commit, or (ii) by
    an Attach; an end removed was not owned at the end of the commit (m1), or a `leave` notice
    was read through it (m2), or the commit transfers it (Detach, m3). -/
def MemberRecord (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ' e, commitFinalView cm = some Λ' →
    (R.members Λ'.data e → R.members cm.view.data e ∨
      (∃ μ, R.notice μ = some .member ∧ ReadsMessage cm e μ) ∨ R.Attaches cm e) ∧
    (R.members cm.view.data e → ¬ R.members Λ'.data e →
      ¬ Λ'.owned e ∨ (∃ μ, R.notice μ = some .leave ∧ ReadsMessage cm e μ) ∨
        ∃ (j : Nat), ∃ q, cm.steps[j]? = some (LocalStep.transfer e q))

/-- The member record, the member side, for a program whose RegistryRef is read by `ρE` with notice decoder
    `notice`: a `member` notice is written only through the environment endpoint of the
    commit's view (RegistryRef `Endpoint(d)`, `d` owned). -/
def MemberNotices (ρE : EnvironmentInterpretation E C) (notice : Msg → Option Notice)
    (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ p μ, notice μ = some .member → WritesMessage cm p μ →
    ρE.registryRef cm.view.data = some (.endpoint p) ∧ cm.view.owned p

/-! ## Member migration (migration correctness) -/

/-- Member migration Offer: `offer(μ, e)` is written through `q` only with `MigAllow(Λ, q)`, after an admin
    `migrateOut(e)` read through an admin end (in this commit or an earlier one of the history),
    for a member end `e` not recorded as a registry's (registry migration is deferred); the id
    `μ` is a channel name allocated in this commit by a spawn or dup step, not offered before
    in the view, and `(e, q)` is recorded as offered under `μ`. -/
def OfferRule (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat), ∀ cm, h[k]? = some cm → ∀ q μ e μo, R.migration μo = some (.offer μ e) → WritesMessage cm q μo →
    R.migAllow cm.view q ∧ R.members cm.view.data e ∧ ¬ R.registryMember cm.view.data e ∧
    R.offered cm.view.data μ = none ∧
    (∃ (j : Nat), (∃ p σ, cm.steps[j]? = some (LocalStep.duplicate p μ σ)) ∨
      ∃ v σ, cm.steps[j]? = some (LocalStep.spawn v μ σ)) ∧
    (∃ (k' : Nat), ∃ cm' ρ μr, k' ≤ k ∧ h[k']? = some cm' ∧ R.admin cm'.view.data ρ ∧
      R.management μr = some (.migrateOut e) ∧ ReadsMessage cm' ρ μr) ∧
    ∀ Λ', commitFinalView cm = some Λ' → R.offered Λ'.data μ = some (e, q)

/-- Member migration Consent: `consent(μ, e)` is written through `q̄` only with `MigAllow(Λ, q̄)`, after
    reading `offer(μ, e)` through `q̄` in this commit or an earlier one, recording the consent
    `(e, q̄)` under `μ`. -/
def ConsentRule (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat), ∀ cm, h[k]? = some cm → ∀ qb μ e μc, R.migration μc = some (.consent μ e) → WritesMessage cm qb μc →
    R.migAllow cm.view qb ∧
    (∃ ro, ReadOccurrence h ro qb ∧ R.migration ro.message = some (.offer μ e) ∧ ro.step.1 ≤ k) ∧
    ∀ Λ', commitFinalView cm = some Λ' → R.consented Λ'.data μ = some (e, qb)

/-- Member migration Detach + Transfer: a commit that transfers a member end `e` over `q` has an offer
    `(e, q)` under some `μ` in its view, a consent `consent(μ, e)` read through `q` in this
    commit or an earlier one, writes `moved(μ, e)` through `q`, and at its end no alias, member
    record, admin end, outstanding forward or accepted-but-unanswered request of the registry
    has `e`, and no name that was an alias of `e` in the view keeps a description. -/
def DetachTransfer (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat), ∀ cm, h[k]? = some cm → ∀ (j : Nat) e q, cm.steps[j]? = some (LocalStep.transfer e q) →
    R.members cm.view.data e →
    ∃ μ, R.offered cm.view.data μ = some (e, q) ∧
      (∃ ro, ReadOccurrence h ro q ∧ R.migration ro.message = some (.consent μ e) ∧ ro.step.1 ≤ k) ∧
      (∃ μm, R.migration μm = some (.moved μ e) ∧ WritesMessage cm q μm) ∧
      ∀ Λ', commitFinalView cm = some Λ' →
        (∀ n, R.core.entry Λ'.data n ≠ some e) ∧ ¬ R.members Λ'.data e ∧ ¬ R.admin Λ'.data e ∧
          (∀ κ' κ, R.forward Λ'.data κ' ≠ some (e, κ)) ∧ ¬ R.pendingFrom Λ'.data e ∧
          ∀ n, R.core.entry cm.view.data n = some e → ¬ R.described Λ'.data n

/-- Member migration: `moved(μ, e)` is written through `q` only in the Detach + Transfer of that migration:
    a commit that transfers `e` over `q`, with `(e, q)` offered under `μ` in its view and
    `consent(μ, e)` read through `q` in it or an earlier commit of the history. -/
def MovedInDetach (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat), ∀ cm, h[k]? = some cm → ∀ q μm μ e, R.migration μm = some (.moved μ e) → WritesMessage cm q μm →
    (∃ (j : Nat), cm.steps[j]? = some (LocalStep.transfer e q)) ∧ R.offered cm.view.data μ = some (e, q) ∧
    ∃ ro, ReadOccurrence h ro q ∧ R.migration ro.message = some (.consent μ e) ∧ ro.step.1 ≤ k

/-! ## Member listing (the standard registry `members`) -/

/-- The standard registry `members`, the result relation for the service end `c̄`: an answer is written in a
    commit whose view has `c̄` as an admin end, and lists exactly the member records `M_r` of that
    view. It reports the registry's records, not the environment relation of parent and membership. -/
def MembersResult (cb : Endpoint E) : Call.ResultRelation E Msg Key Unit (List (Endpoint E)) :=
  fun _ _ L cm => R.admin cm.view.data cb ∧ ∀ e, e ∈ L ↔ R.members cm.view.data e

/-- The standard registry `members` on a retained history: keyed grounding of every service end with
    `MembersResult`, for the members call protocol `P`. -/
def MembersListed (P : Call.Protocol Msg Key Unit (List (Endpoint E))) (h : List (CommittedExecution E C)) : Prop :=
  ∀ cb, KeyedGrounded P cb (fun _ _ _ => True) (R.MembersResult cb) h

/-- The standard registry to member migration: standard registry contract on a retained history: Core's
    registry contract is assumed separately where used; SEL adds admin authority provenance, resolution
    (grounded answers and the forward rule), the member record and migration. -/
structure Contract (h : List (CommittedExecution E C)) : Prop where
  admin : R.AdminAdded h
  resolve : R.ResolveGrounded h
  forward : R.ForwardRule h
  members : R.MemberRecord h
  offer : R.OfferRule h
  consent : R.ConsentRule h
  detach : R.DetachTransfer h
  moved : R.MovedInDetach h

end StandardRegistry

end Entelia.SEL
