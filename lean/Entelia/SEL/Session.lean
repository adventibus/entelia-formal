/-
  Entelia-SEL — Session Provider, principal binding and the User executor
  (`spec/sel.md`: Session and User executor)

  A Session is the configuration `(R, U, 𝒫)`: a standard registry `R` (`StandardRegistry`), a
  User executor `U` and the authorization policy. There is no Session program.

  * the Session Provider: provider of standard registries. A session request carries a
    credential `k` and the decision `createSession`; it arrives as external input or as a
    channel request (for example from a User executor that found the provider by `resolve` in
    any registry). For `Auth(k) = (u, c)` and
    a view `Λ`, the allowed names are
      `A(u, c, Λ) = {n ∈ dom D_SP : Allow(u, c, access(n)) ∧ D_SP(n) ∈ O^Λ}`;
    the grants are `{D_SP(n) : n ∈ A}` without repetition, the child's data decodes to the
    registry's initial table with exactly the names of `A` and descriptions `Δ_SP|_A`, and its
    environment is a self environment, a provider's environment or a requester's choice for a channel
    request (an external request has no requester to deliver a requester's choice of environment; Core's
    `ProvisioningEnvironment` allows `Pending` only with a handover). The obligation on the commit: the
    table is linked to the grants (`TableGranted`) and the child's initial admin ends are exactly its spawn
    end (`AdminInitial`, `Mgmt₀ = {ē}`; the provider keeps `e⁺` and later moves it to `U`). The rest of the
    initialization (the Session Provider steps 2–5) is the provider's program, shown by a witness.
  * the User Executor contract principal binding: `BoundAuthorized` adds to external authorization's
    `Authorized` that the verified user is the executor's principal or holds a covering delegation.
  * the User Executor contract the User executor's ingress record (`Ingress`): per key, `accepted(m)` then
    `dispatched(m, receipt)`, the ingress record clauses. Acceptance and dispatch may be different commits. A
    dispatch is exactly one message occurrence, carrying the input's action, written through
    the route the executor recorded for the input's target; `dispatched` is introduced only
    with it.
  * the User Executor contract's stable principal and delegations clause: the principal never changes
    (`PrincipalStable`), a delegation is added only by an admitted input deciding `delegate(u, q)`
    (`DelegationsGranted`), and a route is added only from a binding answer to an outstanding binding call
    for that target (`RoutesFromBindings`); that the route still reaches the target's executor is a
    composition consequence under retention (limitations), not a contract clause.
  * the User Interaction contract (delegated path): `ResponsesAuthorized`, a User executor writes a User
    Interaction response `(ι, u, r)` only for a recorded input that submitted `(ι, r)`, decides `respond ι`,
    and whose credential verifies to `u`, allowed that decision.
-/

import Entelia.SEL.Registry
import Entelia.Specialized.Instance

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-! ## Session Provider -/

/-- The Session Provider: the parameters of a Session Provider: the external relations, the decisions
    `createSession` and `access(n)`, the name map `D_SP` (a finite list read as a partial map),
    the credential of a session request (`none`: not a session request), the decoder of the
    child registry's initial user, claims and table, its initial descriptions, its initial admin
    ends, the descriptions `Δ_SP`, and the environment interpretation of the child's data. -/
structure SessionProvider (E Msg K Usr Cl Q Nm Dsc : Type) where
  authorization : ExternalAuthorization K Usr Cl Q
  createSession : Q
  access : Nm → Q
  names : List (Nm × Endpoint E)
  sessionRequest : Msg → Option K
  sessionInit : MessageMultiset Msg → Option (Usr × Cl × List (Nm × Endpoint E))
  descriptions : List (Nm × Dsc)
  sessionDescriptions : MessageMultiset Msg → Option (List (Nm × Dsc))
  sessionAdmin : MessageMultiset Msg → Option (List (Endpoint E))
  ρE : EnvironmentInterpretation E (MessageMultiset Msg)

namespace SessionProvider

variable {K Usr Cl Q Nm Dsc : Type} [DecidableEq Nm] (SP : SessionProvider E Msg K Usr Cl Q Nm Dsc)

/-- The Session Provider: `n ∈ A(u, c, Λ)`: `n` has an endpoint in `D_SP`,
    `Allow(u, c, access(n))`, and that endpoint is owned in the view. -/
def AllowedName (u : Usr) (c : Cl) (Λ : LocalView E C) (n : Nm) : Prop :=
  ∃ g, SP.names.lookup n = some g ∧ SP.authorization.allow u c (SP.access n) ∧ Λ.owned g

/-- The Session Provider `Prov_Session(Λ, ρ, m, v, G)`: a session request `m` (external, `ρ = none`, or a
    channel request through `ρ`) with credential `k` and `Auth(k) = (u, c)` with
    1. `Allow(u, c, createSession)`;
    2. `G = {D_SP(n) : n ∈ A(u, c, Λ)}`, without repetition;
    3. `v` decodes to an initial table with exactly the names of `A(u, c, Λ)`, each once, and
       descriptions `Δ_SP|_A`;
    4. the child is registry data with RegistryRef `Self` (a self environment), an endpoint (a provider's
       environment) or `Pending` (a requester's choice of environment, channel requests only); which
       endpoint is allowed is the environment clause, `ProvisioningEnvironment`. -/
def prov (Λ : LocalView E C) (_ρ : Option (Endpoint E)) (m : Msg) (v : C) (G : List (Endpoint E)) : Prop :=
  ∃ k u c, SP.sessionRequest m = some k ∧ SP.authorization.auth k = some (u, c) ∧
    SP.authorization.allow u c SP.createSession ∧
    G.Nodup ∧ (∀ g, g ∈ G ↔ ∃ n, SP.AllowedName u c Λ n ∧ SP.names.lookup n = some g) ∧
    (∃ T, SP.sessionInit v = some (u, c, T) ∧ (T.map Prod.fst).Nodup ∧
      ∀ n, n ∈ T.map Prod.fst ↔ SP.AllowedName u c Λ n) ∧
    (∃ Δ, SP.sessionDescriptions v = some Δ ∧
      ∀ n δ, Δ.lookup n = some δ ↔ SP.AllowedName u c Λ n ∧ SP.descriptions.lookup n = some δ) ∧
    SP.ρE.isRegistry v ∧ (SP.ρE.registryRef v = some .self ∨ (∃ f, SP.ρE.registryRef v = some (.endpoint f)) ∨
      ∃ hh, SP.ρE.registryRef v = some (.pending hh))

/-- The Session Provider (authorized Session provisioning item 2): every datum that decodes to a session
    registry's initial state decodes, in the Typed Program Model instance `I`, to the standard registry type
    `tR` with an `Init` state. -/
def RegistryTyped (I : Entelia.Specialized.Instance E C) (tR : I.T) : Prop :=
  ∀ v u c T, SP.sessionInit v = some (u, c, T) → ∃ s, I.dec v = some ⟨tR, s⟩ ∧ I.Init tR s

/-- The Session Provider. Channel requests are accepted at intake when they are
    session requests; the credential and `createSession` are checked by `Prov_Session` at the
    spawn. -/
def role : Provider.Role E Msg where
  isRequest m := ∃ k, SP.sessionRequest m = some k
  accepts _ _ m := ∃ k, SP.sessionRequest m = some k
  prov := SP.prov

/-- The Session Provider clause 3, on the commit: each table entry `(n, f)` is the
    child's end `f_{D_SP(n)}` of the access grant across `D_SP(n)`. -/
def TableGranted (v : C) (acc : List (Provider.AccessGrant E)) : Prop :=
  ∀ u c T, SP.sessionInit v = some (u, c, T) → ∀ n f, (n, f) ∈ T →
    ∃ a ∈ acc, SP.names.lookup n = some a.k ∧ f = a.childEnd

/-- The Session Provider, the first admin authority, on the commit: the child's initial admin ends are exactly
    its spawn end `q̄` (`Mgmt₀ = {e⁻}`); the provider holds `q = e⁺`. -/
def AdminInitial (v : C) (q : Endpoint E) : Prop := SP.sessionAdmin v = some [q.dual]

/-- The Session Provider, the effect obligation of a commit with view `Λ` and steps `lw` that spawns a child
    at index `i` (spawn end `q`, data `v`, access grants `acc`, handover `hand`) for the request `m`
    through `ρ` (`none`: external): the provisioning effect of the provider contract with `Prov_Session`, the
    table linked to the grants, and the first admin end. -/
def ProvisioningEffect (m : Msg) (ρ : Option (Endpoint E)) (N : List (Endpoint E)) (Λ : LocalView E C)
    (lw : List (LocalStep E C)) (S : List Nat) (i : Nat) (q : Endpoint E) (v : C)
    (acc : List (Provider.AccessGrant E)) (hand : Option (Provider.Handover E)) : Prop :=
  Provider.ProvisioningEffect (ProvisioningEnvironment SP.ρE) SP.role m ρ N Λ lw S i q v acc hand ∧
    SP.TableGranted v acc ∧ SP.AdminInitial v q

end SessionProvider

/-! ## Principal binding (the User Executor contract) -/

variable {K Usr Cl Q M : Type}

/-- The User Executor contract: input `m` is authorized **for principal `u₀`** with delegations `del`
    (`del u q`: `u` may act for `u₀` on decision `q`): its credential verifies to `(u, c)`, `Allow(u, c, q)`,
    and `u = u₀` or `u` holds a delegation covering `q`. -/
def BoundAuthorized (A : ExternalAuthorization K Usr Cl Q) (cred : M → K) (dec : M → Q) (u₀ : Usr)
    (del : Usr → Q → Prop) (m : M) : Prop :=
  ∃ u c, A.auth (cred m) = some (u, c) ∧ A.allow u c (dec m) ∧ (u = u₀ ∨ del u (dec m))

/-- Principal binding strengthens external authorization's authorization. -/
theorem authorized_of_boundAuthorized {A : ExternalAuthorization K Usr Cl Q} {cred : M → K} {dec : M → Q}
    {u₀ : Usr} {del : Usr → Q → Prop} {m : M} (h : BoundAuthorized A cred dec u₀ del m) :
    Authorized A cred dec m := by
  obtain ⟨u, c, hu, ha, -⟩ := h
  exact ⟨u, c, hu, ha⟩

/-! ## The User executor's ingress record (the User Executor contract, ingress record correctness) -/

namespace Ingress

/-- The User Executor contract: an ingress record entry: an accepted input, or its dispatch with a receipt. -/
inductive Entry (Inp Rcpt : Type) where
  | accepted (m : Inp)
  | dispatched (m : Inp) (r : Rcpt)

/-- The input of an entry. -/
def Entry.input {Inp Rcpt : Type} : Entry Inp Rcpt → Inp
  | .accepted m => m
  | .dispatched m _ => m

end Ingress

/-- The User Executor contract: a User executor: the external relations, the credential, decision, action
    and target of an input, its principal and delegations read from data, the decision `delegate(u, q)` of
    an input that grants `u` a delegation covering `q`, its ingress record read from data, the
    keys it has retired (their entries may be removed, and they take no new input), the
    acknowledgement inputs recorded in its data and the keys an input acknowledges, the endpoint it recorded
    for a target (its route), its outstanding binding calls (`lookups κ = some t`: the `lookup`/`resolve`
    call with key `κ` was made for target `t`, keyed lookups), the binding answers
    (`binding μ = some (κ, g)`: `μ` answers the call `κ` with the endpoint `g`), and the dispatch messages
    with their key and action. -/
structure UserExecutor (E Msg K Usr Cl Q Key Inp Rcpt Act Tgt : Type) where
  authorization : ExternalAuthorization K Usr Cl Q
  cred : Inp → K
  dec : Inp → Q
  action : Inp → Act
  target : Inp → Tgt
  principal : MessageMultiset Msg → Option Usr
  delegations : MessageMultiset Msg → Usr → Q → Prop
  delegate : Usr → Q → Q
  record : MessageMultiset Msg → Key → Option (Ingress.Entry Inp Rcpt)
  retired : MessageMultiset Msg → Key → Prop
  acknowledged : MessageMultiset Msg → Inp → Prop
  acknowledges : Inp → Key → Prop
  route : MessageMultiset Msg → Tgt → Endpoint E → Prop
  lookups : MessageMultiset Msg → Key → Option Tgt
  binding : Msg → Option (Key × Endpoint E)
  dispatch : Msg → Option (Key × Act)

namespace UserExecutor

variable {Key Inp Rcpt Act Tgt : Type} (U : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt)

/-- The record is empty. -/
def RecordEmpty (d : C) : Prop := ∀ κ, U.record d κ = none

/-- A dispatch for key `κ` with action `a` in commit `cm`: a message occurrence written through
    `p` (Core's `MessageOccurrence`, copy index included). -/
def DispatchIn (cm : CommittedExecution E C) (κ : Key) (mo : MessageOccurrence Msg) (p : Endpoint E) (a : Act) : Prop :=
  WriteIn cm mo p ∧ U.dispatch mo.message = some (κ, a)

/-- The User Executor contract's key retention clause (record retention, admitted inputs, acknowledged
    retirement): in every commit that does not end the executor,
    * a `dispatched` entry is kept, or removed with its key retired at the end of the commit;
    * an `accepted(m)` entry is kept, becomes `dispatched(m, ·)` with its key not retired at the
      end, or is removed with its key retired (the principal cancelled it): a retired key is
      never dispatched;
    * a new entry is for a key not retired at the end, and its input is authorized for the
      principal of the view, with its delegations;
    * a retired key stays retired;
    * a key newly retired at the end of the commit is acknowledged by an acknowledgement input
      recorded at the end and not in the view (one the commit records), authorized for the
      principal of the view, like every admitted input. A commit may record several. -/
def RecordMonotone (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' → ∀ κ,
    (∀ m r, U.record cm.view.data κ = some (.dispatched m r) →
      U.record Λ'.data κ = some (.dispatched m r) ∨ (U.record Λ'.data κ = none ∧ U.retired Λ'.data κ)) ∧
    (∀ m, U.record cm.view.data κ = some (.accepted m) →
      U.record Λ'.data κ = some (.accepted m) ∨
      (∃ r, U.record Λ'.data κ = some (.dispatched m r) ∧ ¬ U.retired Λ'.data κ) ∨
      (U.record Λ'.data κ = none ∧ U.retired Λ'.data κ)) ∧
    (U.record cm.view.data κ = none → ∀ e, U.record Λ'.data κ = some e →
      ¬ U.retired Λ'.data κ ∧ ∃ u₀, U.principal cm.view.data = some u₀ ∧
        BoundAuthorized U.authorization U.cred U.dec u₀ (U.delegations cm.view.data) e.input) ∧
    (U.retired cm.view.data κ → U.retired Λ'.data κ) ∧
    (U.retired Λ'.data κ → ¬ U.retired cm.view.data κ →
      ∃ m, U.acknowledged Λ'.data m ∧ ¬ U.acknowledged cm.view.data m ∧
        U.acknowledges m κ ∧ ∃ u₀, U.principal cm.view.data = some u₀ ∧
          BoundAuthorized U.authorization U.cred U.dec u₀ (U.delegations cm.view.data) m)

/-- The User Executor contract's dispatch from acceptance clause to retries (dispatch from acceptance,
effect correspondence):
    * a dispatch occurrence for `κ` in a commit is for the input `m` that the view has accepted
      for `κ` (or that the commit admits, with no entry in the view); it carries `m`'s action, is
      written through the route the view records for `m`'s target, the commit ends (it does not
      end the executor) with `dispatched(m, ·)`, and it is the commit's only dispatch occurrence
      for `κ`;
    * a commit that ends with `dispatched(m, r)` not in its view writes a dispatch for `κ`.
    Retries of a dispatched or conflicting key therefore write no dispatch. -/
def DispatchFromAcceptance (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ κ,
    (∀ mo p a, U.DispatchIn cm κ mo p a →
      ∃ m, (U.record cm.view.data κ = some (.accepted m) ∨ U.record cm.view.data κ = none) ∧
        a = U.action m ∧ U.route cm.view.data (U.target m) p ∧
        (∃ Λ', commitFinalView cm = some Λ' ∧ ∃ r, U.record Λ'.data κ = some (.dispatched m r)) ∧
        ∀ mo' p' a', U.DispatchIn cm κ mo' p' a' → mo' = mo) ∧
    ∀ Λ' m r, commitFinalView cm = some Λ' → U.record Λ'.data κ = some (.dispatched m r) →
      U.record cm.view.data κ ≠ some (.dispatched m r) → ∃ mo p a, U.DispatchIn cm κ mo p a

/-- The User Executor contract's stable principal and delegations clause (principal stability): no commit
    changes the principal recorded in the view. The principal is set by the creating commit (`InitLinked`)
    and never by an input, so the executor cannot start accepting another user's inputs as its principal's. -/
def PrincipalStable (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' → U.principal Λ'.data = U.principal cm.view.data

/-- The User Executor contract's stable principal and delegations clause (legitimate delegation changes): a
    delegation `(u, q)` at the end of a commit and not in its view is granted by an input admitted in that
    commit (a new record entry, hence `BoundAuthorized` for the principal by key retention) whose decision
    is `delegate(u, q)`. Revocation (removal) is unconstrained. -/
def DelegationsGranted (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' → ∀ u q, U.delegations Λ'.data u q →
    ¬ U.delegations cm.view.data u q →
    ∃ κ e, U.record cm.view.data κ = none ∧ U.record Λ'.data κ = some e ∧ U.dec e.input = U.delegate u q

/-- The User Executor contract's keyed lookups clause to stable principal and delegations (routes from
    bindings): a route `(t, p)` at the end of a commit and not in its view is the endpoint answered, in a
    message read in that commit, to an outstanding binding call of the view made for `t`. Routes in the
    creation data are the provider's (`InitLinked`). With keyed lookups (the call is keyed under the call
    protocol's caller discipline) and call correspondence, the answer is the replier's (`ResolveResult` for
    a standard registry: a fresh binding by discovery by lookup, or one passed down a forwarding chain,
    resolution correctness (c)); that the far end still belongs to the target's executor later is retention
    (environment statements), a composition hypothesis (limitations). -/
def RoutesFromBindings (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' → ∀ t p, U.route Λ'.data t p → ¬ U.route cm.view.data t p →
    ∃ κ ρ μ, U.lookups cm.view.data κ = some t ∧ U.binding μ = some (κ, p) ∧ ReadsMessage cm ρ μ

/-- The User Executor contract: the User executor's contract on a retained history: the ingress record the
    ingress record clauses, the principal and delegation rules and the routes (stable principal and
    delegations). Ingress record correctness uses the ingress record clauses only. -/
structure Contract (h : List (CommittedExecution E C)) : Prop where
  monotone : U.RecordMonotone h
  dispatch : U.DispatchFromAcceptance h
  principal : U.PrincipalStable h
  delegation : U.DelegationsGranted h
  routes : U.RoutesFromBindings h

/-- The User Executor contract task results, kept apart from the ingress record's receipts: the result
    recorded for a key, read from data, and the task replies (`reply μ = some (κ, r)`: `μ` replies to the
    dispatch with key `κ` with result `r`). -/
structure TaskResults (Msg Key Res : Type) where
  result : MessageMultiset Msg → Key → Option Res
  reply : Msg → Option (Key × Res)

/-- The User Executor contract: a recorded task result is kept, or removed with its key retired at the end
    of the commit, as its record entry is (key retention); and a result new at the end of commit `k` is for
    a key not retired there and is grounded in a reply for its key read in that commit through the endpoint a
    dispatch for that key was written through in an earlier commit: the original dispatch, not
    the route recorded now (routes may have changed since). -/
def ResultsGrounded {Res : Type} (R : TaskResults Msg Key Res) (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat) cm, h[k]? = some cm → ∀ Λ', commitFinalView cm = some Λ' → ∀ κ r,
    (R.result cm.view.data κ = some r →
      R.result Λ'.data κ = some r ∨ (R.result Λ'.data κ = none ∧ U.retired Λ'.data κ)) ∧
    (R.result Λ'.data κ = some r → R.result cm.view.data κ ≠ some r →
      ¬ U.retired Λ'.data κ ∧ ∃ p μ, ReadsMessage cm p μ ∧ R.reply μ = some (κ, r) ∧
        ∃ j < k, ∃ cm' mo a, h[j]? = some cm' ∧ U.DispatchIn cm' κ mo p a)

/-- What an observer may see of a User executor: the status of a key (its ingress record entry)
    or its recorded task result. -/
inductive Item (Key Inp Rcpt Res : Type) where
  | status (κ : Key) (e : Ingress.Entry Inp Rcpt)
  | result (κ : Key) (r : Res)

/-- The User Executor contract egress: `Visible(u, d, item)`, an interface relation over an
    authenticated principal `u`, committed data `d` and an item. An item is visible only if it is
    recorded in `d` (the status of a key, or a recorded task result), and only to the
    executor's principal or to an observer the observer policy admits for that key's input
    (`policy u₀ u m`: principal `u₀` lets `u` observe input `m`). Delegation to submit an action
    does not by itself let a delegate observe; authentication and claims stay with `Auth` and
    `Allow`. Reading committed data through the External API is not a commit (the execution and external
    interfaces). -/
def Visible {Res : Type} (R : TaskResults Msg Key Res) (policy : Usr → Usr → Inp → Prop) (u : Usr) (d : C) :
    Item Key Inp Rcpt Res → Prop
  | .status κ e => U.record d κ = some e ∧ ∃ u₀, U.principal d = some u₀ ∧ (u = u₀ ∨ policy u₀ u e.input)
  | .result κ r => R.result d κ = some r ∧
      ∃ e u₀, U.record d κ = some e ∧ U.principal d = some u₀ ∧ (u = u₀ ∨ policy u₀ u e.input)

/-- A visible task result at the end of a commit of a history with grounded results, not
    already recorded in the commit's view, was read in that commit as a reply for its key
    through the endpoint of an earlier dispatch for that key. -/
theorem visible_result_grounded {Res : Type} {R : TaskResults Msg Key Res} {policy : Usr → Usr → Inp → Prop}
    {h : List (CommittedExecution E C)} (hR : U.ResultsGrounded R h) {k : Nat} {cm : CommittedExecution E C}
    (hk : h[k]? = some cm) {Λ' : LocalView E C} (hv : commitFinalView cm = some Λ') {u : Usr} {κ : Key} {r : Res}
    (hvis : U.Visible R policy u Λ'.data (.result κ r)) (hnew : R.result cm.view.data κ ≠ some r) :
    ∃ p μ, ReadsMessage cm p μ ∧ R.reply μ = some (κ, r) ∧
      ∃ j < k, ∃ cm' mo a, h[j]? = some cm' ∧ U.DispatchIn cm' κ mo p a :=
  ((hR k cm hk Λ' hv κ r).2 hvis.1 hnew).2

/-- The User Interaction contract, delegated responses: the User executor writes a User Interaction response
    `(ι, u, r)` (`response`) only for an input `m` of its record, in the view or at the end of the commit,
    that submitted `(ι, r)` (`responseOf`), whose decision is responding to `ι` (`respond ι`,
    the User Interaction service's decision, not any other allowed decision) and whose
    credential verifies to `u`, allowed that decision. -/
def ResponsesAuthorized {Id Ans : Type} (response : Msg → Option (Id × Usr × Ans)) (responseOf : Inp → Option (Id × Ans))
    (respond : Id → Q) (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ p μ ι u r, response μ = some (ι, u, r) → WritesMessage cm p μ →
    ∃ κ e, (U.record cm.view.data κ = some e ∨ ∃ Λ', commitFinalView cm = some Λ' ∧ U.record Λ'.data κ = some e) ∧
      responseOf e.input = some (ι, r) ∧ U.dec e.input = respond ι ∧
      ∃ c, U.authorization.auth (U.cred e.input) = some (u, c) ∧ U.authorization.allow u c (respond ι)

end UserExecutor

end Entelia.SEL
