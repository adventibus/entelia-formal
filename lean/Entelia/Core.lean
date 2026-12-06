/-
  Entelia-Core (`spec/core.md`): the SEM instantiated as the common execution environment.
  Names (C3.1, C3.2: allocation names from rights, canonical names) → Machine (Core runs:
  DEM runs whose commits are realized with those names) → Instance (C2: multisets of
  messages, unrestricted computation, open types) → Proofs (Fresh: G3; Transport: G2;
  Preserve: G4; Stability: G6).
-/

import Entelia.Core.Names
import Entelia.Core.Machine
import Entelia.Core.Instance
import Entelia.Core.Proofs.Fresh
import Entelia.Core.Proofs.Transport
import Entelia.Core.Proofs.Preserve
import Entelia.Core.Proofs.Stability
import Entelia.Core.Proofs.Provenance
import Entelia.Core.Proofs.Registry
import Entelia.Core.Proofs.Compose
import Entelia.Core.Programs
import Entelia.Core.Run
