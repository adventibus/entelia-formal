/-
  Entelia Formal Specification — Root Module Exports the 6-level Machine Foundation
  (`spec/foundations.md`: `M5 ≼ M4 ≼ M3 ≼ M2 ≼ M1 ≼ M0`) the Atomic Execution Model definitions
  (`spec/execution.md`), the Distributed Execution Model specification (`spec/distributed.md`) and
  the Typed Program Model (`spec/typed-program.md`), the Concrete Execution Model (`spec/cem.md`),
  Entelia-Core (`spec/core.md`) and Entelia-SEL (`spec/sel.md`).
-/

import Entelia.Foundation.Preliminaries
import Entelia.Foundation.StateMachine
import Entelia.Foundation.ExecutorMachine
import Entelia.Foundation.ConcurrentMachine
import Entelia.Foundation.PrivateMachine
import Entelia.Foundation.ChannelMachine
import Entelia.Foundation.CapabilityMachine
import Entelia.Foundation.Hierarchy
import Entelia.Execution
import Entelia.Distributed
import Entelia.TypedProgram

import Entelia.CEM
import Entelia.Core
import Entelia.SEL

-- General message provenance over a run: a consequence of the Concrete Execution Model, stated over
-- Core's run vocabulary; no Core theorem depends on it.
import Entelia.Core.Contract.Proofs.Origin
