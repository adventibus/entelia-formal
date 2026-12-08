/-
  Entelia-SEL — Session Provider and Session (`spec/sel.md` SEL2)

  Policies on Core programs, no new contract kind.

  * SEL2.1 the Session Provider: a Generic Provider whose role has the policy `Prov_Session`
    with a name map `D_SP : Name ⇀ Endpoint`, fixed at its creation. A session request is
    external input with credential `k` and decision `createSession`. For `Auth(k) = (u, c)` and
    a view `Λ`, the allowed names are
      `A(u, c, Λ) = {n ∈ dom D_SP : Allow(u, c, access(n)) ∧ D_SP(n) ∈ O^Λ}`;
    the grants are `{D_SP(n) : n ∈ A}` without repetition, the child's data decodes to the
    Session state `init(u, c, T, Δ_T)` with the table built per name and the descriptions
    `Δ_T = Δ_SP|_A` (revision 4, SEL6), and the environment clause is E0 (`Self`).
  * The effect obligation (authorized effects): every commit of the Session Provider that
    spawns a child for an external request has the external provisioning effect of C4.2 with
    `Prov_Session` on the view at the spawn (`Provider.ProvisioningEffect`, no handover,
    `N = []`), and the table maps each name to the child's end of the grant across its
    endpoint (`TableGranted`).
  * SEL2.2 the Session: one Standard Program with a registry part (a Generic Registry,
    RegistryRef `Self`, initial table `T`) whose policy `Session.allow` accepts lookups through
    endpoints the Session holds that are not table entries and refuses register and Create;
    and its listing acceptance `Session.listAccepts` (revision 4, SEL2.2), with the same
    endpoint condition, for the listing contract D1 (`Describing.ListingContract`). The two
    policies are separate; neither extends the other.

  Placement of `T(n) = f_{D_SP(n)}` (SEL2.1 clause 3, formalization finding of L1, reported
  for review). Core's `Prov(Λ, ρ, m, v, G)` sees the view at the spawn, the child's data and
  the access endpoints `G`, but not the names allocated for the child's ends later in the same
  commit, so it cannot state that `T(n)` is the child's end of the grant across `D_SP(n)`. The
  policy states the rest of clause 3 (the table's names are exactly `A`); the link of each
  entry to its grant is stated on the commit, with the effect, by `TableGranted`, part of the
  SEL2.1 effect obligation. The meaning of clause 3 is unchanged.

  `D_SP` is a parameter of the policy: the policy of one Session Provider, whose name map is
  fixed at its creation.
-/

import Entelia.SEL.Call
import Entelia.Specialized.Instance

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- SEL2.1: the parameters of a Session Provider: the external relations, the decisions
    `createSession` and `access(n)`, the name map `D_SP` (a finite list; `List.lookup` reads it
    as a partial map, so a name has at most one endpoint, and distinct names may share one), the
    credential of a session request (`none`: not a session request), the decoder of a Session's
    initial state `init(u, c, T)`, the descriptions `Δ_SP` (a finite list read as a partial
    map) with the decoder of a Session's initial descriptions `Δ_T` (revision 4, SEL6), and
    the environment interpretation of the child's data. -/
structure SessionProvider (E Msg K Usr Cl Q Nm Dsc : Type) where
  authorization : ExternalAuthorization K Usr Cl Q
  createSession : Q
  access : Nm → Q
  names : List (Nm × Endpoint E)
  sessionRequest : Msg → Option K
  sessionInit : MessageMultiset Msg → Option (Usr × Cl × List (Nm × Endpoint E))
  descriptions : List (Nm × Dsc)
  sessionDescriptions : MessageMultiset Msg → Option (List (Nm × Dsc))
  ρE : EnvironmentInterpretation E (MessageMultiset Msg)

namespace SessionProvider

variable {K Usr Cl Q Nm Dsc : Type} [DecidableEq Nm] (SP : SessionProvider E Msg K Usr Cl Q Nm Dsc)

/-- SEL2.1: `n ∈ A(u, c, Λ)`: `n` has an endpoint in `D_SP`, `Allow(u, c, access(n))`, and that
    endpoint is owned in the view. -/
def AllowedName (u : Usr) (c : Cl) (Λ : LocalView E C) (n : Nm) : Prop :=
  ∃ g, SP.names.lookup n = some g ∧ SP.authorization.allow u c (SP.access n) ∧ Λ.owned g

/-- SEL2.1: `Prov_Session(Λ, ρ, m, v, G)`: an external session request `m` with credential `k`
    and `Auth(k) = (u, c)` with
    1. `Allow(u, c, createSession)`;
    2. `G = {D_SP(n) : n ∈ A(u, c, Λ)}`, without repetition;
    3. `v` decodes to `init(u, c, T)` whose table has exactly the names of `A(u, c, Λ)`, each
       once (the link of each entry to its grant is `TableGranted`, on the commit), and its
       descriptions `Δ_T` are those of `Δ_SP` for the allowed names, nothing for others;
    4. the environment clause is E0: the Session is an independent registry (`Self`). -/
def prov (Λ : LocalView E C) (ρ : Option (Endpoint E)) (m : Msg) (v : C) (G : List (Endpoint E)) : Prop :=
  ρ = none ∧ ∃ k u c, SP.sessionRequest m = some k ∧ SP.authorization.auth k = some (u, c) ∧
    SP.authorization.allow u c SP.createSession ∧
    G.Nodup ∧ (∀ g, g ∈ G ↔ ∃ n, SP.AllowedName u c Λ n ∧ SP.names.lookup n = some g) ∧
    (∃ T, SP.sessionInit v = some (u, c, T) ∧ (T.map Prod.fst).Nodup ∧
      ∀ n, n ∈ T.map Prod.fst ↔ SP.AllowedName u c Λ n) ∧
    (∃ Δ, SP.sessionDescriptions v = some Δ ∧
      ∀ n δ, Δ.lookup n = some δ ↔ SP.AllowedName u c Λ n ∧ SP.descriptions.lookup n = some δ) ∧
    SP.ρE.registryRef v = some .self ∧ SP.ρE.isRegistry v

/-- SEL2.1 (SEL-1 item 2, "decodes to ⟨Session, init(u, c, T)⟩"): every datum that decodes to a
    Session initial state decodes, in the SEM instance `I`, to the Session type `tS` with an
    `Init` state. A condition on the parameters linking `sessionInit` to the SEM type. -/
def SessionTyped (I : Entelia.Specialized.Instance E C) (tS : I.T) : Prop :=
  ∀ v u c T, SP.sessionInit v = some (u, c, T) → ∃ s, I.dec v = some ⟨tS, s⟩ ∧ I.Init tS s

/-- SEL2.1: the Session Provider's role. Its requests are session requests; they arrive as
    external input, so no channel request is accepted (contract P constrains only answered
    channel requests, and the Session Provider answers none). -/
def role : Provider.Role E Msg where
  isRequest m := ∃ k, SP.sessionRequest m = some k
  accepts _ _ _ := False
  prov := SP.prov

/-- SEL2.1 clause 3, on the commit: each table entry `(n, f)` of the child's initial state is
    the child's end `f_{D_SP(n)}` of the access grant across `D_SP(n)`. -/
def TableGranted (v : C) (acc : List (Provider.AccessGrant E)) : Prop :=
  ∀ u c T, SP.sessionInit v = some (u, c, T) → ∀ n f, (n, f) ∈ T →
    ∃ a ∈ acc, SP.names.lookup n = some a.k ∧ f = a.childEnd

/-- SEL2.1, the effect obligation (authorized effects) of a commit with view `Λ` and steps
    `lw` that spawns a child at index `i` (spawn end `q`, data `v`, access grants `acc`) for the
    external request `m`: the external provisioning effect of C4.2 with `Prov_Session` on the
    view at the spawn, no handover and `N = []`, and the table linked to the grants. The
    Session Provider's Workers ensure it (VerifiedAuth); contract P does not give it. -/
def ProvisioningEffect (m : Msg) (Λ : LocalView E C) (lw : List (LocalStep E C)) (S : List Nat) (i : Nat)
    (q : Endpoint E) (v : C) (acc : List (Provider.AccessGrant E)) : Prop :=
  Provider.ProvisioningEffect (ProvisioningEnvironment SP.ρE) SP.role m none [] Λ lw S i q v acc none ∧
    SP.TableGranted v acc

end SessionProvider

namespace Session

variable {N K : Type}

/-- SEL2.2: the Session's registry policy `Allow_Session`, for a registry with request
    decoder `request` and table `entry`: a lookup is accepted when it is read through an
    endpoint the Session holds that is not a table entry; register and Create are refused. -/
def allow (request : Msg → Option (Registry.Request N K E)) (entry : C → N → Option (Endpoint E)) :
    AcceptancePolicy E Msg :=
  fun Λ cb m => (∃ n, request m = some (.lookup n)) ∧ Λ.owned cb ∧ ∀ n, entry Λ.data n ≠ some cb

/-- SEL2.2 (revision 4): the Session's listing acceptance `Acc^list_Session(Λ, c̄, q)`: `q` is a
    listing request, read through an endpoint the Session holds that is not a table entry (the
    endpoint condition of `allow`). A call policy (SEL3), separate from the registry policy. -/
def listAccepts {Req Flt : Type} (listRequest : Req → Option Flt) (entry : C → N → Option (Endpoint E)) :
    Call.AcceptancePolicy E Msg Req :=
  fun Λ cb q => (∃ φ, listRequest q = some φ) ∧ Λ.owned cb ∧ ∀ n, entry Λ.data n ≠ some cb

end Session

end Entelia.SEL
