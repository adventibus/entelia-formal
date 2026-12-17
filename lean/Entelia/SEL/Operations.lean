/-
  Entelia-SEL — Operation descriptions (`spec/sel.md`: external functionality; definitions only)

  A description may declare operations `o` with an input contract `In_o` and a result contract
  `Out_o`. Description soundness of a Tool: (i) every call it accepts is of a declared operation
  and satisfies its input contract; (ii) every result its external semantics can introduce for a
  call of `o` satisfies `Out_o` for that input. That the Tool's Worker performs no undeclared
  operation is the external hypothesis `H_ops` (a Worker property, not visible in committed
  executions), with no definition here; within the model, (ii) already gives results only to calls
  of declared operations. Satisfying `In_o` does not
  oblige the Tool to accept, and no completion is claimed. Description soundness (ok-results received by a
  caller satisfy `Out_o`) is derived from call correspondence with grounded replies.

  The MCP adapter is a witness, not a kind; `H_ops`, `H_MCP` and the Workspace file interface's
  storage hypothesis `H_W^file` are external and have no definition here.
-/

import Entelia.SEL.Tool

namespace Entelia.SEL

/-- External functionality: declared operations: the operation of a request, the declared ones, and their
    input and result contracts. -/
structure Operations (Req Res Op : Type) where
  op : Req → Option Op
  declared : Op → Prop
  input : Op → Req → Prop
  output : Op → Req → Res → Prop

namespace Operations

variable {E Msg S Key Req Res Op : Type} (O : Operations Req Res Op)

/-- External functionality, description soundness of the Tool `T`: accepted calls are of declared operations
    and satisfy their input contracts; results are only for declared operations and satisfy their
    result contracts. -/
def Sound (T : Tool E Msg S Key Req Res) : Prop :=
  (∀ Λ cb q, T.accepts Λ cb q → ∃ o, O.op q = some o ∧ O.declared o ∧ O.input o q) ∧
    ∀ s q s' r, T.F s q s' r → ∃ o, O.op q = some o ∧ O.declared o ∧ O.output o q r

end Operations

end Entelia.SEL
