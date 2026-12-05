/-
  Entelia Kernel (`spec/kernel.md`): `Kernel = M5 + AtomicCommit + History`.
  Witness (concrete steps, K1) → Execution (actor, K2) → History (state, references,
  identity, replay, K3–K5) → Commit (commit, restore, `Valid_K`, K3, K6, K7)
  → Statements (the theorems of K8, stated) → Proofs (K-L3: Basic, Step, Exec, Commit; K-L4: Easy, Valid, Prov) → Run (K-L5, a concrete run).
-/

import Entelia.Kernel.Witness
import Entelia.Kernel.Execution
import Entelia.Kernel.History
import Entelia.Kernel.Commit
import Entelia.Kernel.Statements
import Entelia.Kernel.Proofs.Basic
import Entelia.Kernel.Proofs.Step
import Entelia.Kernel.Proofs.Exec
import Entelia.Kernel.Proofs.Commit
import Entelia.Kernel.Proofs.Easy
import Entelia.Kernel.Proofs.Valid
import Entelia.Kernel.Proofs.Prov
import Entelia.Kernel.Run
