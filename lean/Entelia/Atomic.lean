/-
  Entelia AEM (`spec/atomic.md`): `AEM = M5 + AtomicCommit + History`.
  Witness (concrete steps, A1) → Execution (actor, A2) → History (state, references,
  identity, replay, A3–A5) → Commit (commit, restore, `Valid_K`, A3, A6, A7)
  → Statements (the theorems of A8, stated) → Proofs (A-L3: Basic, Step, Exec, Commit; A-L4: Easy, Valid, Prov) → Run (A-L5, a concrete run).
-/

import Entelia.Atomic.Witness
import Entelia.Atomic.Execution
import Entelia.Atomic.History
import Entelia.Atomic.Commit
import Entelia.Atomic.Statements
import Entelia.Atomic.Proofs.Basic
import Entelia.Atomic.Proofs.Step
import Entelia.Atomic.Proofs.Exec
import Entelia.Atomic.Proofs.Commit
import Entelia.Atomic.Proofs.Easy
import Entelia.Atomic.Proofs.Valid
import Entelia.Atomic.Proofs.Prov
import Entelia.Atomic.Run
