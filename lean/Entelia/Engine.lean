/-
  Entelia Engine (`spec/engine.md`): the Kernel with execution rights, activations with a
  local view, realization of local executions, and the Store as the Engine state.
  View (E2, E3) → Realize (E4, E5) → Machine (E1, E6, E7) → Statements (E-V1, E-V2, E-T,
  E-T exactness, E-T at the Engine, E-O, E-1–E-5) → Proofs (Rights: E-1, E-2, E-3, E-5; Observe: E-O;
  External: E-V1 and Acquire; Own: E-V2; Sim: E-4; Exact: E-T exactness; Transport: E-T and
  the applicable commit) → Run (E-L5, a concrete run).
-/

import Entelia.Engine.View
import Entelia.Engine.Realize
import Entelia.Engine.Machine
import Entelia.Engine.Statements
import Entelia.Engine.Proofs.Rights
import Entelia.Engine.Proofs.Observe
import Entelia.Engine.Proofs.External
import Entelia.Engine.Proofs.Own
import Entelia.Engine.Proofs.Sim
import Entelia.Engine.Proofs.Exact
import Entelia.Engine.Proofs.Transport
import Entelia.Engine.Run
