/-
  Entelia DEM (`spec/distributed.md`): the EM with execution rights, activations with a
  local view, realization of local executions, and the Store as the DEM state.
  View (D2, D3) → Realize (D4, D5) → Machine (D1, D6, D7) → Statements (D-V1, D-V2, D-T,
  D-T exactness, D-T at the DEM, D-O, D-1–D-5) → Proofs (Rights: D-1, D-2, D-3, D-5; Observe: D-O;
  External: D-V1 and Acquire; Own: D-V2; Sim: D-4; Exact: D-T exactness; Transport: D-T and
  the applicable commit) → Run (D-L5, a concrete run).
-/

import Entelia.Distributed.View
import Entelia.Distributed.Realize
import Entelia.Distributed.Machine
import Entelia.Distributed.Statements
import Entelia.Distributed.Proofs.Rights
import Entelia.Distributed.Proofs.Observe
import Entelia.Distributed.Proofs.External
import Entelia.Distributed.Proofs.Own
import Entelia.Distributed.Proofs.Sim
import Entelia.Distributed.Proofs.Exact
import Entelia.Distributed.Proofs.Closed
import Entelia.Distributed.Proofs.Transport
import Entelia.Distributed.Proofs.Empty
import Entelia.Distributed.Run
