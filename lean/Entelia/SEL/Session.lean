/-
  Entelia-SEL — Session Provider, principal binding and the User executor
  (`reports/2026-12-08-sel-revision-5-draft.md` D4, revision 5 L1; replaces revision 4's
  SEL2.1 policy and SEL2.2 Session program)

  A Session is the configuration `(R, U, 𝒫)`: a standard registry `R` (`StandardRegistry`), a
  User executor `U` and the authorization policy. There is no Session program.

  * D4.2 the Session Provider: a provider of standard registries. A session request is
    external input with credential `k` and decision `createSession`. For `Auth(k) = (u, c)` and
    a view `Λ`, the allowed names are
      `A(u, c, Λ) = {n ∈ dom D_SP : Allow(u, c, access(n)) ∧ D_SP(n) ∈ O^Λ}`;
    the grants are `{D_SP(n) : n ∈ A}` without repetition, the child's data decodes to the
    registry's initial table with exactly the names of `A` and descriptions `Δ_SP|_A`, and its
    environment is E0 or E2 (an external request has no requester to deliver E3). The
    obligation on the commit: the table is linked to the grants (`TableGranted`, carried over)
    and the child's initial admin ends are exactly its spawn end (`AdminInitial`, `Mgmt₀ = {ē}`;
    the provider keeps `e⁺` and later moves it to `U`). The rest of the initialization (D4.2
    steps 2–6) is the provider's program, shown by a witness (L3).
  * D4.3 principal binding: `BoundAuthorized` adds to SEL1's `Authorized` that the verified user
    is the executor's principal or holds a covering delegation.
  * D4.3 the User executor's ingress record (`Ingress`): per key, `accepted(m)` then
    `dispatched(m, receipt)`, I0–I2. Acceptance and dispatch may be different commits.
-/

import Entelia.SEL.Registry
import Entelia.Specialized.Instance

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-! ## Session Provider (D4.2) -/

/-- D4.2: the parameters of a Session Provider: the external relations, the decisions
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

/-- D4.2 (SEL2.1 carried over): `n ∈ A(u, c, Λ)`: `n` has an endpoint in `D_SP`,
    `Allow(u, c, access(n))`, and that endpoint is owned in the view. -/
def AllowedName (u : Usr) (c : Cl) (Λ : LocalView E C) (n : Nm) : Prop :=
  ∃ g, SP.names.lookup n = some g ∧ SP.authorization.allow u c (SP.access n) ∧ Λ.owned g

/-- D4.2 `Prov_Session(Λ, ρ, m, v, G)`: an external session request `m` with credential `k` and
    `Auth(k) = (u, c)` with
    1. `Allow(u, c, createSession)`;
    2. `G = {D_SP(n) : n ∈ A(u, c, Λ)}`, without repetition;
    3. `v` decodes to an initial table with exactly the names of `A(u, c, Λ)`, each once, and
       descriptions `Δ_SP|_A`;
    4. the child is registry data with RegistryRef `Self` (E0) or an endpoint (E2; that it is
       one of the child's access ends is the environment clause, `ProvisioningEnvironment`). -/
def prov (Λ : LocalView E C) (ρ : Option (Endpoint E)) (m : Msg) (v : C) (G : List (Endpoint E)) : Prop :=
  ρ = none ∧ ∃ k u c, SP.sessionRequest m = some k ∧ SP.authorization.auth k = some (u, c) ∧
    SP.authorization.allow u c SP.createSession ∧
    G.Nodup ∧ (∀ g, g ∈ G ↔ ∃ n, SP.AllowedName u c Λ n ∧ SP.names.lookup n = some g) ∧
    (∃ T, SP.sessionInit v = some (u, c, T) ∧ (T.map Prod.fst).Nodup ∧
      ∀ n, n ∈ T.map Prod.fst ↔ SP.AllowedName u c Λ n) ∧
    (∃ Δ, SP.sessionDescriptions v = some Δ ∧
      ∀ n δ, Δ.lookup n = some δ ↔ SP.AllowedName u c Λ n ∧ SP.descriptions.lookup n = some δ) ∧
    SP.ρE.isRegistry v ∧ (SP.ρE.registryRef v = some .self ∨ ∃ f, SP.ρE.registryRef v = some (.endpoint f))

/-- D4.2 (SEL-1 item 2): every datum that decodes to a session registry's initial state
    decodes, in the SEM instance `I`, to the standard registry type `tR` with an `Init` state. -/
def RegistryTyped (I : Entelia.Specialized.Instance E C) (tR : I.T) : Prop :=
  ∀ v u c T, SP.sessionInit v = some (u, c, T) → ∃ s, I.dec v = some ⟨tR, s⟩ ∧ I.Init tR s

/-- D4.2: the Session Provider's role. Its requests arrive as external input; no channel
    request is accepted. -/
def role : Provider.Role E Msg where
  isRequest m := ∃ k, SP.sessionRequest m = some k
  accepts _ _ _ := False
  prov := SP.prov

/-- D4.2 clause 3, on the commit (SEL2.1 carried over): each table entry `(n, f)` is the
    child's end `f_{D_SP(n)}` of the access grant across `D_SP(n)`. -/
def TableGranted (v : C) (acc : List (Provider.AccessGrant E)) : Prop :=
  ∀ u c T, SP.sessionInit v = some (u, c, T) → ∀ n f, (n, f) ∈ T →
    ∃ a ∈ acc, SP.names.lookup n = some a.k ∧ f = a.childEnd

/-- D4.2, the first admin authority, on the commit: the child's initial admin ends are exactly
    its spawn end `q̄` (`Mgmt₀ = {e⁻}`); the provider holds `q = e⁺`. -/
def AdminInitial (v : C) (q : Endpoint E) : Prop := SP.sessionAdmin v = some [q.dual]

/-- D4.2, the effect obligation of a commit with view `Λ` and steps `lw` that spawns a child at
    index `i` (spawn end `q`, data `v`, access grants `acc`) for the external request `m`: the
    external provisioning effect of C4.2 with `Prov_Session`, no handover and `N = []`, the
    table linked to the grants, and the first admin end. -/
def ProvisioningEffect (m : Msg) (Λ : LocalView E C) (lw : List (LocalStep E C)) (S : List Nat) (i : Nat)
    (q : Endpoint E) (v : C) (acc : List (Provider.AccessGrant E)) : Prop :=
  Provider.ProvisioningEffect (ProvisioningEnvironment SP.ρE) SP.role m none [] Λ lw S i q v acc none ∧
    SP.TableGranted v acc ∧ SP.AdminInitial v q

end SessionProvider

/-! ## Principal binding (D4.3) -/

variable {K Usr Cl Q M : Type}

/-- D4.3: input `m` is authorized **for principal `u₀`** with delegations `del` (`del u q`: `u`
    may act for `u₀` on decision `q`): its credential verifies to `(u, c)`, `Allow(u, c, q)`,
    and `u = u₀` or `u` holds a delegation covering `q`. -/
def BoundAuthorized (A : ExternalAuthorization K Usr Cl Q) (cred : M → K) (dec : M → Q) (u₀ : Usr)
    (del : Usr → Q → Prop) (m : M) : Prop :=
  ∃ u c, A.auth (cred m) = some (u, c) ∧ A.allow u c (dec m) ∧ (u = u₀ ∨ del u (dec m))

/-- Principal binding strengthens SEL1's authorization. -/
theorem authorized_of_boundAuthorized {A : ExternalAuthorization K Usr Cl Q} {cred : M → K} {dec : M → Q}
    {u₀ : Usr} {del : Usr → Q → Prop} {m : M} (h : BoundAuthorized A cred dec u₀ del m) :
    Authorized A cred dec m := by
  obtain ⟨u, c, hu, ha, -⟩ := h
  exact ⟨u, c, hu, ha⟩

/-! ## The User executor's ingress record (D4.3, SEL-16) -/

namespace Ingress

/-- D4.3: an ingress record entry: an accepted input, or its dispatch with a receipt. -/
inductive Entry (Inp Rcpt : Type) where
  | accepted (m : Inp)
  | dispatched (m : Inp) (r : Rcpt)

/-- The input of an entry. -/
def Entry.input {Inp Rcpt : Type} : Entry Inp Rcpt → Inp
  | .accepted m => m
  | .dispatched m _ => m

end Ingress

/-- D4.3: a User executor: the external relations, the credential and decision of an input,
    its principal and delegations read from data, its ingress record read from data, and the
    dispatch messages with their keys. -/
structure UserExecutor (E Msg K Usr Cl Q Key Inp Rcpt : Type) where
  authorization : ExternalAuthorization K Usr Cl Q
  cred : Inp → K
  dec : Inp → Q
  principal : MessageMultiset Msg → Option Usr
  delegations : MessageMultiset Msg → Usr → Q → Prop
  record : MessageMultiset Msg → Key → Option (Ingress.Entry Inp Rcpt)
  dispatchKey : Msg → Option Key

namespace UserExecutor

variable {Key Inp Rcpt : Type} (U : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt)

/-- The record is empty. -/
def RecordEmpty (d : C) : Prop := ∀ κ, U.record d κ = none

/-- D4.3 I0 (monotone record, admitted inputs): in every commit that does not end the executor,
    a `dispatched` entry is kept; an `accepted(m)` entry is kept or becomes `dispatched(m, ·)`;
    and a new entry's input is authorized for the principal of the view, with its delegations. -/
def RecordMonotone (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' → ∀ κ,
    (∀ m r, U.record cm.view.data κ = some (.dispatched m r) → U.record Λ'.data κ = some (.dispatched m r)) ∧
    (∀ m, U.record cm.view.data κ = some (.accepted m) →
      U.record Λ'.data κ = some (.accepted m) ∨ ∃ r, U.record Λ'.data κ = some (.dispatched m r)) ∧
    (U.record cm.view.data κ = none → ∀ e, U.record Λ'.data κ = some e →
      ∃ u₀, U.principal cm.view.data = some u₀ ∧
        BoundAuthorized U.authorization U.cred U.dec u₀ (U.delegations cm.view.data) e.input)

/-- D4.3 I1–I2 (dispatch from acceptance): a commit writes a dispatch for `κ` only if its view
    has `accepted(m)` for `κ` and its end has `dispatched(m, r)`. Retries of a dispatched or
    conflicting key therefore write no dispatch. -/
def DispatchFromAcceptance (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ p μ κ, U.dispatchKey μ = some κ → WritesMessage cm p μ →
    ∃ m, U.record cm.view.data κ = some (.accepted m) ∧
      ∀ Λ', commitFinalView cm = some Λ' → ∃ r, U.record Λ'.data κ = some (.dispatched m r)

/-- D4.3: the User executor's ingress contract I0–I2 on a retained history. -/
structure Contract (h : List (CommittedExecution E C)) : Prop where
  monotone : U.RecordMonotone h
  dispatch : U.DispatchFromAcceptance h

end UserExecutor

end Entelia.SEL
