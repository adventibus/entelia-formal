/-
  Entelia Atomic Execution Model (`spec/execution.md`):
  `EM = M5 + AtomicExecution + History + WorkerSemantics` (WorkerSemantics is `Worker`). GlobalStep (global
  steps) → Execution (actor, execution) → History (state, identities, replay) → Commit (commit, restore,
  `Valid_E`) → Statements (the theorems, stated) → Worker (Worker semantics: `Executable`, `Basis`, its
  theorems stated) → Proofs (one step and one execution: StateUpdate, Step, Execution, Commit; the theorems:
  Reachability, Invariant, Provenance; Worker semantics: Worker) → Run (a concrete run).
-/

import Entelia.Execution.GlobalStep
import Entelia.Execution.Execution
import Entelia.Execution.History
import Entelia.Execution.Commit
import Entelia.Execution.Statements
import Entelia.Execution.Proofs.StateUpdate
import Entelia.Execution.Proofs.Step
import Entelia.Execution.Proofs.Execution
import Entelia.Execution.Proofs.Commit
import Entelia.Execution.Proofs.Reachability
import Entelia.Execution.Proofs.Invariant
import Entelia.Execution.Proofs.Provenance
import Entelia.Execution.Worker
import Entelia.Execution.Proofs.Worker
import Entelia.Execution.Summary
import Entelia.Execution.Proofs.Summary
import Entelia.Execution.Locality
import Entelia.Execution.Proofs.Locality
import Entelia.Execution.Proofs.Commutation
import Entelia.Execution.Shift
import Entelia.Execution.Proofs.Shift
import Entelia.Execution.Proofs.WriteCommutation
import Entelia.Execution.Proofs.IdentityOccurrence
import Entelia.Execution.Run
