/-
  Entelia-SEL — Auth Service (`spec/sel.md`: the Auth Service; definitions only)

  An Auth Service is a Tool (the Tool contract) whose external function is an identity provider, policy
  engine or credential manager. External authorization's relations are unchanged; the service's results are
  constrained by them through its external semantics `𝓕_T`: every result `r` the Tool can
  introduce for a request `q` (`(s, q, s', r) ∈ 𝓕_T`) is related to `q` by `AuthRelation`. With
  grounded replies (`RepliesGrounded`) and call correspondence, an ok-reply received from a conforming Auth
  Service corresponds to the relation of its request kind, for exactly that call's arguments
  (Auth answer soundness, derived).

  Answers are evidence of relations, not of identity: linking an answer to the credential carried
  in the request a consumer serves is the consumer's discipline, and `H_auth`, `H_cred` (no
  secret material in committed data, journal payloads included; credentials in `𝒦` are opaque
  references or deployment-accepted tokens) are hypotheses with no definition here.
-/

import Entelia.SEL.Tool

namespace Entelia.SEL

namespace Auth

/-- The Auth Service: Auth requests, with credentials `K`, users `Usr`, claims `Cl`, decisions `Q`, delegation
    contexts `Ctx`, external resources `Rs`, scopes `Sc`, credential references `Ref` and
    external authorization flows `Flow`. `acquireCredential` presents a credential (or a
    delegation context) and asks for access to `r` within `σ`; it may answer with a credential
    reference or with a pending external flow (for example an OAuth consent), which
    `resolveAuthorization` completes; `refreshCredential` renews a reference. -/
inductive Request (K Usr Cl Q Ctx Rs Sc Ref Flow : Type) where
  | authenticate (k : K)
  | authorize (u : Usr) (c : Cl) (q : Q)
  | validateDelegation (ctx : Ctx) (q : Q)
  | acquireCredential (k : K) (r : Rs) (σ : Sc)
  | acquireCredentialFor (ctx : Ctx) (r : Rs) (σ : Sc)
  | resolveAuthorization (f : Flow)
  | refreshCredential (ι : Ref)

/-- The Auth Service: Auth results, with credential references `Ref` and flows `Flow`. -/
inductive Result (Usr Cl Ref Flow : Type) where
  | identity (u : Usr) (c : Cl)
  | allowed
  | valid
  | credential (ι : Ref)
  | pending (f : Flow)

/-- The Auth Service: the external relations an Auth Service answers by: external authorization's `Auth` and
    `Allow`, the access decision `access(r, σ)`, the delegation relation (`delegates ctx u c q`: context `ctx`
    is a delegation from user `u` with claims `c` covering `q`), `CredentialFor(ι, u, r, σ)`,
    the flow started for `(u, r, σ)` (`flowFor`), and its external completion (`completed`;
    outside the model, like `Auth`). -/
structure Relations (K Usr Cl Q Ctx Rs Sc Ref Flow : Type) where
  authorization : ExternalAuthorization K Usr Cl Q
  access : Rs → Sc → Q
  delegates : Ctx → Usr → Cl → Q → Prop
  credentialFor : Ref → Usr → Rs → Sc → Prop
  flowFor : Flow → Usr → Rs → Sc → Prop
  completed : Flow → Prop

variable {K Usr Cl Q Ctx Rs Sc Ref Flow : Type}

/-- The Auth Service: the user and claims a credential request establishes: `Auth(k)` for a presented
    credential, a covering delegation for a context; and `Allow(u, c, access(r, σ))` in both
    cases. -/
def Entitled (Rel : Relations K Usr Cl Q Ctx Rs Sc Ref Flow) (u : Usr) (r : Rs) (σ : Sc) :
    Request K Usr Cl Q Ctx Rs Sc Ref Flow → Prop
  | .acquireCredential k r' σ' => r' = r ∧ σ' = σ ∧ ∃ c, Rel.authorization.auth k = some (u, c) ∧
      Rel.authorization.allow u c (Rel.access r σ)
  | .acquireCredentialFor ctx r' σ' => r' = r ∧ σ' = σ ∧ ∃ c, Rel.delegates ctx u c (Rel.access r σ) ∧
      Rel.authorization.allow u c (Rel.access r σ)
  | _ => False

/-- The Auth Service: the relation between an Auth request and a result. A credential (or a pending flow) for
    `(r, σ)` requires authentication or a covering delegation **and**
    `Allow(u, c, access(r, σ))`; completing a flow gives a credential for the flow's
    `(u, r, σ)` once the flow is completed; a refresh keeps `(u, r, σ)`. -/
def AuthRelation (Rel : Relations K Usr Cl Q Ctx Rs Sc Ref Flow) :
    Request K Usr Cl Q Ctx Rs Sc Ref Flow → Result Usr Cl Ref Flow → Prop
  | .authenticate k, .identity u c => Rel.authorization.auth k = some (u, c)
  | .authorize u c q, .allowed => Rel.authorization.allow u c q
  | .validateDelegation ctx q, .valid => ∃ u c, Rel.delegates ctx u c q
  | q@(.acquireCredential _ r σ), .credential ι => ∃ u, Entitled Rel u r σ q ∧ Rel.credentialFor ι u r σ
  | q@(.acquireCredentialFor _ r σ), .credential ι => ∃ u, Entitled Rel u r σ q ∧ Rel.credentialFor ι u r σ
  | q@(.acquireCredential _ r σ), .pending f => ∃ u, Entitled Rel u r σ q ∧ Rel.flowFor f u r σ
  | q@(.acquireCredentialFor _ r σ), .pending f => ∃ u, Entitled Rel u r σ q ∧ Rel.flowFor f u r σ
  | .resolveAuthorization f, .credential ι => Rel.completed f ∧ ∃ u r σ, Rel.flowFor f u r σ ∧ Rel.credentialFor ι u r σ
  | .refreshCredential ι, .credential ι' => ∃ u r σ, Rel.credentialFor ι u r σ ∧ Rel.credentialFor ι' u r σ
  | _, _ => False

/-- The Auth Service: a Tool whose external semantics introduces only results related to
    their requests by `AuthRelation`. -/
def Sound {E Msg S Key : Type} (Rel : Relations K Usr Cl Q Ctx Rs Sc Ref Flow)
    (T : Tool E Msg S Key (Request K Usr Cl Q Ctx Rs Sc Ref Flow) (Result Usr Cl Ref Flow)) : Prop :=
  ∀ s q s' r, T.F s q s' r → AuthRelation Rel q r

end Auth

end Entelia.SEL
