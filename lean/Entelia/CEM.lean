/-
  CEM (`spec/cem.md`): the SEM instantiated as the common execution environment.
  Names (K3.1, K3.2: allocation names from rights, canonical names) → Machine (CEM runs:
  DEM runs whose commits are realized with those names) → Instance (K2: multisets of
  messages, unrestricted computation, open types) → Proofs (Fresh: G3; Transport: G2;
  Preserve: G4; Stability: G6).
-/

import Entelia.CEM.ChannelNames
import Entelia.CEM.Machine
import Entelia.CEM.Instance
import Entelia.CEM.Proofs.Freshness
import Entelia.CEM.Proofs.Realizability
import Entelia.CEM.Proofs.NamePreservation
import Entelia.CEM.Proofs.Stability
import Entelia.CEM.Proofs.Provenance
import Entelia.CEM.Proofs.RegistrationConsistency
import Entelia.CEM.Proofs.Composition
import Entelia.CEM.WitnessPrograms
import Entelia.CEM.Run
