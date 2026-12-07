/-
  Entelia SEM (`spec/specialized.md`): typed executors over the DEM, with no new state or
  transition. Instance (S2, S3: instance, types, dispatch, conformance) → Statements (S-1,
  S-2, S-3) → Proofs (ExecutionPaths: lemmas; Guarantees: S-1 with an invariant over journal
  prefixes, S-2, S-3) → Run (S-L3, a concrete run).
-/

import Entelia.Specialized.Instance
import Entelia.Specialized.Statements
import Entelia.Specialized.Proofs.ExecutionPaths
import Entelia.Specialized.Proofs.Guarantees
import Entelia.Specialized.Run
