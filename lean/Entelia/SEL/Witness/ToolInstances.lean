/-
  Entelia-SEL — Witness: Tool instances (`spec/sel.md`: the Auth Service, external functionality)

  The Auth Service and the functional services (Model, native Tool, MCP adapter, Sandbox) are
  instances of the generic Tool witness (`Witness/Tool.lean`), not kinds: each is a
  `ToolWitness` whose external semantics `𝓕_T` and acceptance policy are narrowed, so the Tool contract
  are the generic witness's `satisfies_contract`, with no proof repeated.

  * `ToolWitness.authorized Rel W`: `𝓕_T` narrowed to `AuthRelation Rel`, so the instance is an
    Auth Service (`Auth.Sound`, the Auth Service). Which callers may complete a flow (`resolveAuthorization`)
    or refresh a reference is the acceptance policy's and the external authorization's, not a
    bearer reading of references: the instance keeps `W`'s acceptance policy, and a pending
    result is completed by a separate call with its own key, never by overwriting it (record retention).
  * `ToolWitness.described O W`: acceptance narrowed to declared operations satisfying their
    input contracts and `𝓕_T` to results satisfying their result contracts, so the instance's
    description is sound (`Operations.Sound`, external functionality). Whether an implementation's results are
    those of `𝓕_T` (`H_𝓕T`, `H_MCP` for an MCP server, the sandbox's isolation) is an external
    hypothesis, kept apart from description soundness, which speaks of `𝓕_T` only.
-/

import Entelia.SEL.Witness.Tool
import Entelia.SEL.Auth
import Entelia.SEL.Operations

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg S Key Req Res : Type} [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

namespace ToolWitness

section Auth

variable {K Usr Cl Q Ctx Rs Sc Ref Flow : Type}

/-- The Auth Service: its external semantics restricted to
    results related to their requests by `AuthRelation`. -/
def authorized (Rel : Auth.Relations K Usr Cl Q Ctx Rs Sc Ref Flow)
    (W : ToolWitness E Msg S Key (Auth.Request K Usr Cl Q Ctx Rs Sc Ref Flow) (Auth.Result Usr Cl Ref Flow)) :
    ToolWitness E Msg S Key (Auth.Request K Usr Cl Q Ctx Rs Sc Ref Flow) (Auth.Result Usr Cl Ref Flow) :=
  { W with F := fun s q s' r => W.F s q s' r ∧ Auth.AuthRelation Rel q r }

/-- The Auth Service for the instance: it is an Auth Service. -/
theorem authorized_sound (Rel : Auth.Relations K Usr Cl Q Ctx Rs Sc Ref Flow)
    (W : ToolWitness E Msg S Key (Auth.Request K Usr Cl Q Ctx Rs Sc Ref Flow) (Auth.Result Usr Cl Ref Flow)) :
    Auth.Sound Rel (W.authorized Rel).tool :=
  fun _ _ _ _ h => h.2

end Auth

section Described

variable {Op : Type}

/-- External functionality: the described instance of a Tool witness: calls accepted only for declared
    operations satisfying their input contracts, results only for declared operations satisfying their
    result contracts. -/
def described (O : Operations Req Res Op) (W : ToolWitness E Msg S Key Req Res) : ToolWitness E Msg S Key Req Res :=
  { W with
    accepts := fun Λ cb q => W.accepts Λ cb q ∧ ∃ o, O.op q = some o ∧ O.declared o ∧ O.input o q
    F := fun s q s' r => W.F s q s' r ∧ ∃ o, O.op q = some o ∧ O.declared o ∧ O.output o q r }

/-- External functionality for the instance: its description is sound. -/
theorem described_sound (O : Operations Req Res Op) (W : ToolWitness E Msg S Key Req Res) :
    O.Sound (W.described O).tool :=
  ⟨fun _ _ _ h => h.2, fun _ _ _ _ h => h.2⟩

/-- The described instance's acceptance policy is observable when `W`'s is. -/
theorem described_observable (O : Operations Req Res Op) {W : ToolWitness E Msg S Key Req Res}
    (h : W.Observable) : (W.described O).Observable :=
  fun Λ1 Λ2 hA p q hq => ⟨h Λ1 Λ2 hA p q hq.1, hq.2⟩

end Described

end ToolWitness

end Witness

end Entelia.SEL
