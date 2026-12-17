/-
  Entelia Typed Program Model (`spec/specialized.md`): typed executors over the Distributed Execution Model,
  with no new state or transition. Instance (typed executors, conformance: instance, types, dispatch,
  conformance) → Statements (type stability, typed creation, preservation of other executors) → Proofs
  (ExecutionPaths: lemmas; Guarantees: type stability with an invariant over journal prefixes, typed
  creation, preservation of other executors) → Run (concrete run).
-/

import Entelia.Specialized.Instance
import Entelia.Specialized.Statements
import Entelia.Specialized.Proofs.ExecutionPaths
import Entelia.Specialized.Proofs.Guarantees
import Entelia.Specialized.Run
