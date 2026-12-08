/-
  Entelia-SEL — Auth Service (`reports/2026-12-08-sel-revision-5-draft.md` D5, revision 5 L1;
  definitions only)

  An Auth Service is a Tool (T0–T3) whose external function is an identity provider, policy
  engine or credential manager. SEL1's relations are unchanged; the service's results are
  constrained by them through its external semantics `𝓕_T`: every result `r` the Tool can
  introduce for a request `q` (`(s, q, s', r) ∈ 𝓕_T`) is related to `q` by `AuthRelation`. With
  T1 (`RepliesGrounded`) and SEL-4, an ok-reply received from a conforming Auth Service
  corresponds to the relation of its request kind, for exactly that call's arguments
  (SEL-17, derived).

  Answers are evidence of relations, not of identity: linking an answer to the credential carried
  in the request a consumer serves is the consumer's discipline, and `H_auth`, `H_cred` (no
  secret material in committed data, journal payloads included; credentials in `𝒦` are opaque
  references or deployment-accepted tokens) are hypotheses with no definition here.
-/

import Entelia.SEL.Tool

namespace Entelia.SEL

namespace Auth

/-- D5: Auth requests, with credentials `K`, users `Usr`, claims `Cl`, decisions `Q`, delegation
    contexts `Ctx`, external resources `Rs` and scopes `Sc`. `acquireCredential` presents a
    credential (or a delegation context) and asks for access to `r` within `σ`. -/
inductive Request (K Usr Cl Q Ctx Rs Sc : Type) where
  | authenticate (k : K)
  | authorize (u : Usr) (c : Cl) (q : Q)
  | validateDelegation (ctx : Ctx) (q : Q)
  | acquireCredential (k : K) (r : Rs) (σ : Sc)
  | acquireCredentialFor (ctx : Ctx) (r : Rs) (σ : Sc)

/-- D5: Auth results, with credential references `Ref`. -/
inductive Result (Usr Cl Ref : Type) where
  | identity (u : Usr) (c : Cl)
  | allowed
  | valid
  | credential (ι : Ref)

/-- D5: the external relations an Auth Service answers by: SEL1's `Auth` and `Allow`, the
    access decision `access(r, σ)`, the delegation relation (`delegates ctx u q`: context `ctx`
    is a delegation from `u` covering `q`), and `CredentialFor(ι, u, r, σ)`. -/
structure Relations (K Usr Cl Q Ctx Rs Sc Ref : Type) where
  authorization : ExternalAuthorization K Usr Cl Q
  access : Rs → Sc → Q
  delegates : Ctx → Usr → Q → Prop
  credentialFor : Ref → Usr → Rs → Sc → Prop

variable {K Usr Cl Q Ctx Rs Sc Ref : Type}

/-- D5: the relation between an Auth request and a result. `acquireCredential` requires both
    authentication (or a covering delegation) and `Allow(u, c, access(r, σ))`. -/
def AuthRelation (Rel : Relations K Usr Cl Q Ctx Rs Sc Ref) :
    Request K Usr Cl Q Ctx Rs Sc → Result Usr Cl Ref → Prop
  | .authenticate k, .identity u c => Rel.authorization.auth k = some (u, c)
  | .authorize u c q, .allowed => Rel.authorization.allow u c q
  | .validateDelegation ctx q, .valid => ∃ u, Rel.delegates ctx u q
  | .acquireCredential k r σ, .credential ι => ∃ u c, Rel.authorization.auth k = some (u, c) ∧
      Rel.authorization.allow u c (Rel.access r σ) ∧ Rel.credentialFor ι u r σ
  | .acquireCredentialFor ctx r σ, .credential ι => ∃ u, Rel.delegates ctx u (Rel.access r σ) ∧
      Rel.credentialFor ι u r σ
  | _, _ => False

/-- D5: an Auth Service: a Tool whose external semantics introduces only results related to
    their requests by `AuthRelation`. -/
def Sound {E Msg S Key : Type} (Rel : Relations K Usr Cl Q Ctx Rs Sc Ref)
    (T : Tool E Msg S Key (Request K Usr Cl Q Ctx Rs Sc) (Result Usr Cl Ref)) : Prop :=
  ∀ s q s' r, T.F s q s' r → AuthRelation Rel q r

end Auth

end Entelia.SEL
