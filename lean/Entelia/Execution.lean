/-
  Entelia EM (`spec/execution.md`): `EM = M5 + AtomicExecution + History + WorkerSemantics` (WorkerSemantics: `Worker`, `spec/execution.md` E12).
  Witness (concrete steps, E1) → Execution (actor, E2) → History (state, references,
  identity, replay, E3–E5) → Commit (commit, restore, `Valid_K`, E3, E6, E7)
  → Statements (the theorems of E8, stated) → Worker (E12: `Executable`, `Basis`, its theorems stated) → Proofs (E-L3: Basic, Step, Exec, Commit; E-L4: Easy, Valid, Prov) → Run (E-L5, a concrete run).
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
import Entelia.Execution.Run
