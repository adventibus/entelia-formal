/-
  Entelia Formal Specification — Root Module
  Exports the 6-level Machine Foundation (`spec/foundations.md`: `M5 ≼ M4 ≼ M3 ≼ M2 ≼ M1 ≼ M0`)
  the JEM definitions (`spec/journaled.md`) and the DEM specification (`spec/distributed.md`).
-/

import Entelia.Foundation.Preliminaries
import Entelia.Foundation.M0_StateMachine
import Entelia.Foundation.M1_ExecutorMachine
import Entelia.Foundation.M2_ConcurrentMachine
import Entelia.Foundation.M3_PrivateMachine
import Entelia.Foundation.M4_ChannelMachine
import Entelia.Foundation.M5_CapabilityMachine
import Entelia.Foundation.Hierarchy
import Entelia.Journaled
import Entelia.Distributed

