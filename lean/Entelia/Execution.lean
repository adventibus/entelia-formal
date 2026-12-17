/-
  Entelia Atomic Execution Model (`spec/execution.md`):
  `EM = M5 + AtomicExecution + History + WorkerSemantics` (WorkerSemantics: `Worker`, `spec/execution.md`
  Worker semantics). GlobalStep (global steps, the interface to the Foundations) → Execution (actor,
  executions) → History (state, identities, replay, state and commit to replay and history legality) →
  Commit (commit, restore, `Valid_E`, state and commit, restore, the invariant) → Statements (the theorems
  of the theorems on atomic execution, stated) → Worker (Worker semantics: `Executable`, `Basis`, its
  theorems stated) → Proofs (step lemmas: StateUpdate, Step, Execution, Commit; theorem proofs:
  Reachability, Invariant, Provenance; Worker semantics: Worker) → Run (concrete run).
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
