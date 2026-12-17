/-
  Entelia Distributed Execution Model (`spec/distributed.md`): The Atomic Execution Model with execution
  rights, activations with a local view, realization of local executions, and the Store as the Distributed
  Execution Model state. LocalExecution (local view, local execution) → Realization (the view relation,
  realization) → Machine (distributed state, machine transitions, durability) → Statements (view
  preservation by other commits, view advancement by own commits, realizability of local executions,
  necessity of the termination condition, realizability under a held right, sufficiency of the observation,
  the guarantees of distributed execution) → Proofs (Rights: soundness of transitions, exclusive rights,
  at-most-once commit, end of rights at restore; Observation: sufficiency of the observation; OtherCommits:
  view preservation by other commits and Acquire; OwnCommits: view advancement by own commits; Simulation:
  validity of held views; TerminationCondition: necessity of the termination condition; ClosedViews:
  completeness of closed views; Transport: realizability of local executions and the applicable commit;
  EmptyCommit: no lost wakeup; Arrivals: accumulated arrivals; Restorable: evolution of restorable points,
  neutrality of forget, full history without forget) → Representation (restorable points and the Store's
  representation: the Store's representation; exactness of the representation completeness, soundness and
  sufficiency) → ViewOrigin, Locality (exactness of the representation on views: arrivals only at held
  views) → Retention (the results on the horizon: the horizon policy, the horizon representation, sequential
  right identities) → Run (concrete run) → RestorableRun (restorable points and the representation, bounded
  history, on that run) → DistributedExecution (locality of transitions and distributed executions: events
  of parties, their knowledge, coherent and valid segments) → EventStep, RunJournal, RunPair, RunIdentities,
  Rerealize, Frame (the locality of a Distributed Execution Model transition), Refinement (locality of
  transitions and distributed executions: a valid segment is a Distributed Execution Model run, by that
  locality along a run) → SegmentRepresentation (locality of transitions and distributed executions: the
  steps of a segment decided by representations of each event's information) → SegmentRun (locality of
  transitions and distributed executions, a concrete distributed segment).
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
