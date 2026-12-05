/-
  Entelia Kernel (`spec/kernel.md`): `Kernel = M5 + AtomicCommit + History`.
  Witness (concrete steps, K1) → Execution (actor, K2) → History (state, references,
  identity, replay, K3–K5) → Commit (commit, restore, `Valid_K`, K3, K6, K7)
  → Statements (the theorems of K8, stated; proofs are stage K-L3).
-/

import Entelia.Kernel.Witness
import Entelia.Kernel.Execution
import Entelia.Kernel.History
import Entelia.Kernel.Commit
import Entelia.Kernel.Statements
