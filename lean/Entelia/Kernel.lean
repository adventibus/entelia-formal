/-
  Entelia Kernel (`spec/kernel.md`)
  Definitions: Witness (K6.1) → Basic (K1, K2.1–K2.2) → Journal (K2.3–K2.5, K4.2, K6.4–K6.5)
  → Commit (K1.6, §3–§5, K7.2) → Invariant (K8.1) → Obligations (K8.2).
  Proofs: Realize (K-B1 for every model) → RealizeKinds (K-B2–K-B4 for every model)
  → Frame, Effect (what a commit changes) → Preserve (K-C3 and safety for every model)
  → Model (a concrete model: K-A1) → Run (K-B5).
-/

import Entelia.Kernel.Witness
import Entelia.Kernel.Basic
import Entelia.Kernel.Journal
import Entelia.Kernel.Commit
import Entelia.Kernel.Invariant
import Entelia.Kernel.Obligations
import Entelia.Kernel.Realize
import Entelia.Kernel.RealizeKinds
import Entelia.Kernel.Frame
import Entelia.Kernel.Effect
import Entelia.Kernel.Preserve
import Entelia.Kernel.Model
import Entelia.Kernel.Run
