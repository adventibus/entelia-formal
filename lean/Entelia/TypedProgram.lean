/-
  Entelia Typed Program Model (`spec/typed-program.md`): typed executors over the Distributed Execution Model,
  with no new state or transition. Instance (instance, types, dispatch, conformance) → Statements (type
  stability, typed creation, preservation of other executors) → Proofs (ExecutionPaths: lemmas; Guarantees:
  type stability with an invariant over journal prefixes, typed creation, preservation of other executors) →
  Run (a concrete run).
-/

import Entelia.TypedProgram.Instance
import Entelia.TypedProgram.Statements
import Entelia.TypedProgram.Proofs.ExecutionPaths
import Entelia.TypedProgram.Proofs.Guarantees
import Entelia.TypedProgram.Run
