/-
  Entelia JEM (`spec/journaled.md`): `JEM = M5 + AtomicCommit + History`.
  Witness (concrete steps, J1) → Execution (actor, J2) → History (state, references,
  identity, replay, J3–J5) → Commit (commit, restore, `Valid_K`, J3, J6, J7)
  → Statements (the theorems of J8, stated) → Proofs (J-L3: Basic, Step, Exec, Commit; J-L4: Easy, Valid, Prov) → Run (J-L5, a concrete run).
-/

import Entelia.Journaled.Witness
import Entelia.Journaled.Execution
import Entelia.Journaled.History
import Entelia.Journaled.Commit
import Entelia.Journaled.Statements
import Entelia.Journaled.Proofs.Basic
import Entelia.Journaled.Proofs.Step
import Entelia.Journaled.Proofs.Exec
import Entelia.Journaled.Proofs.Commit
import Entelia.Journaled.Proofs.Easy
import Entelia.Journaled.Proofs.Valid
import Entelia.Journaled.Proofs.Prov
import Entelia.Journaled.Run
