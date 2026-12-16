/-
  Entelia EM (`spec/execution.md`): `EM = M5 + AtomicExecution + History + WorkerSemantics` (WorkerSemantics: `Worker`, `spec/execution.md` E12).
  GlobalStep (global steps, E1) → Execution (actor, E2) → History (state, identities,
  replay, E3–E5) → Commit (commit, restore, `Valid_E`, E3, E6, E7)
  → Statements (the theorems of E8, stated) → Worker (E12: `Executable`, `Basis`, its theorems stated) → Proofs (E-L3: StateUpdate, Step, Execution, Commit; E-L4: Reachability, Invariant, Provenance; E12: Worker) → Run (E-L5, a concrete run).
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
