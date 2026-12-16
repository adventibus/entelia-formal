/-
  Entelia DEM (`spec/distributed.md`): the EM with execution rights, activations with a
  local view, realization of local executions, and the Store as the DEM state.
  LocalExecution (D2, D3) → Realization (D4, D5) → Machine (D1, D6, D7) → Statements (D-V1, D-V2,
  D-T, D-T exactness, D-T at the DEM, D-O, D-1–D-5) → Proofs (Rights: D-1, D-2, D-3, D-5;
  Observation: D-O; OtherCommits: D-V1 and Acquire; OwnCommits: D-V2; Simulation: D-4;
  TerminationCondition: D-T exactness; ClosedViews: D-I; Transport: D-T and the applicable commit;
  EmptyCommit: D-W; Arrivals: accumulated arrivals; Restorable: D-R0, D-R1, D-R3) →
  Representation (D13: the Store's representation; D-R2 completeness, soundness and
  sufficiency) → ViewOrigin, Locality (D-R2 on views: arrivals only at held views) → Retention (D-R5–D-R7:
  the horizon policy, the horizon representation, sequential right identities) → Run (D-L5, a concrete run) → RestorableRun (restorable points and the
  representation, bounded history, on that run) → DistributedExecution (D15: events of parties,
  their knowledge, coherent and valid segments) → EventStep, RunJournal, RunPair, RunIdentities,
  Rerealize, Frame (the locality of a DEM transition), Refinement (D15: a valid segment is a
  DEM run, by that locality along a run) → SegmentRepresentation (D15: the
  steps of a segment decided by representations of each event's information) → SegmentRun
  (D15, a concrete distributed segment).
-/

import Entelia.Distributed.LocalExecution
import Entelia.Distributed.Realization
import Entelia.Distributed.Machine
import Entelia.Distributed.Statements
import Entelia.Distributed.Proofs.Rights
import Entelia.Distributed.Proofs.Observation
import Entelia.Distributed.Proofs.OtherCommits
import Entelia.Distributed.Proofs.OwnCommits
import Entelia.Distributed.Proofs.Simulation
import Entelia.Distributed.Proofs.TerminationCondition
import Entelia.Distributed.Proofs.ClosedViews
import Entelia.Distributed.Proofs.Transport
import Entelia.Distributed.Proofs.EmptyCommit
import Entelia.Distributed.Arrivals
import Entelia.Distributed.Proofs.Arrivals
import Entelia.Distributed.Proofs.Restorable
import Entelia.Distributed.Representation
import Entelia.Distributed.Proofs.Representation
import Entelia.Distributed.Proofs.ViewOrigin
import Entelia.Distributed.Proofs.Locality
import Entelia.Distributed.Proofs.Additivity
import Entelia.Distributed.Proofs.ShiftedRealization
import Entelia.Distributed.Proofs.CommitCommutation
import Entelia.Distributed.Proofs.Retention
import Entelia.Distributed.Run
import Entelia.Distributed.CommitCommutationRun
import Entelia.Distributed.RestorableRun
import Entelia.Distributed.DistributedExecution
import Entelia.Distributed.Proofs.Frame
import Entelia.Distributed.Proofs.Refinement
import Entelia.Distributed.Proofs.SegmentRepresentation
import Entelia.Distributed.SegmentRun
