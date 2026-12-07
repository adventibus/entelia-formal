/-
  Entelia Formal Specification — Root Module
  Exports the 6-level Machine Foundation (`spec/foundations.md`: `M5 ≼ M4 ≼ M3 ≼ M2 ≼ M1 ≼ M0`)
  the EM definitions (`spec/execution.md`), the DEM specification (`spec/distributed.md`) and the
  SEM (`spec/specialized.md`), the CEM (`spec/cem.md`) and Entelia-Core (`spec/core.md`).
-/

import Entelia.Foundation.Preliminaries
import Entelia.Foundation.M0_StateMachine
import Entelia.Foundation.M1_ExecutorMachine
import Entelia.Foundation.M2_ConcurrentMachine
import Entelia.Foundation.M3_PrivateMachine
import Entelia.Foundation.M4_ChannelMachine
import Entelia.Foundation.M5_CapabilityMachine
import Entelia.Foundation.Hierarchy
import Entelia.Execution
import Entelia.Distributed
import Entelia.Specialized

import Entelia.CEM
import Entelia.Core

-- General message provenance over a run: a consequence of the CEM, stated over Core's run
-- vocabulary; no Core theorem depends on it.
import Entelia.Core.Contract.Proofs.Origin
