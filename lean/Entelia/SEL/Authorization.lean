/-
  Entelia-SEL — External authorization (`spec/sel.md`: external authorization)

  The external relations `Auth : 𝒦 ⇀ 𝒰 × 𝒞` (credentials to verified users and claims) and
  `Allow ⊆ 𝒰 × 𝒞 × 𝒬` (decisions), parameters of every statement and fixed for a run; SEL
  fixes no structure for them. `Authorized(m)` for a request class with a credential
  projection `cred` and a decision projection `dec`.

  Three things are kept apart (the table of external authorization): `Authorized` used as an
  acceptance policy claims nothing by itself; authorized answers are Core's policy-conforming
  answers (`AnswersGrounded`) or keyed grounding (`KeyedGrounded`, `Call.lean`) with `Authorized` as
  the policy (authorized answers); authorized effects are program obligations (the Session
  Provider's, `Session.lean`).

  VerifiedAuth is the conformance hypothesis of a Worker whose program uses these relations;
  it is never a consequence of the model, so it has no definition here.
-/

import Entelia.Core.Contract.Registry

namespace Entelia.SEL

/-- External authorization: the external relations. `auth k` is the verified user and claims of
    credential `k` (`none`: an invalid credential); `allow u c q` says that user `u` with claims `c`
    is allowed decision `q`. -/
structure ExternalAuthorization (K Usr Cl Q : Type) where
  auth : K → Option (Usr × Cl)
  allow : Usr → Cl → Q → Prop

variable {K Usr Cl Q M : Type}

/-- External authorization: request `m` of a class with credential `cred m` and decision `dec m` is
    authorized: its credential verifies, and the verified user and claims are allowed the decision. -/
def Authorized (A : ExternalAuthorization K Usr Cl Q) (cred : M → K) (dec : M → Q) (m : M) : Prop :=
  ∃ u c, A.auth (cred m) = some (u, c) ∧ A.allow u c (dec m)

/-- External authorization: an invalid credential makes a request unauthorized. -/
theorem not_authorized_of_invalid {A : ExternalAuthorization K Usr Cl Q} {cred : M → K} {dec : M → Q}
    {m : M} (h : A.auth (cred m) = none) : ¬ Authorized A cred dec m := by
  rintro ⟨u, c, hu, -⟩
  rw [h] at hu
  cases hu

end Entelia.SEL
