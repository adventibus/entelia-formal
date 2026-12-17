/-
  Concrete Execution Model (`spec/cem.md`): The Typed Program Model instantiated as the common execution
  environment. ChannelNames (allocation names from rights, canonical names: allocation names from rights,
  canonical names) → Machine (Concrete Execution Model runs: the Distributed Execution Model runs whose
  commits are realized with those names) → Instance (the concrete instance: multisets of messages,
  unrestricted computation, open types) → WitnessPrograms (concrete programs) → Proofs (Freshness: freshness
  of prescribed names; Realizability: realizability of prescribed names; NamePreservation: name
  preservation; Provenance: message provenance; Stability: stability and preservation of types;
  RegistrationConsistency and Composition: the concrete programs composition guarantees; Segment:
  distributed segments are the Concrete Execution Model runs) → Run (concrete run, audit).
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
import Entelia.CEM.Proofs.Segment
import Entelia.CEM.WitnessPrograms
import Entelia.CEM.Run
