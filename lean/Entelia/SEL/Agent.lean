/-
  Entelia-SEL — Agent (`spec/sel.md`: the Agent contract)

  An executor that carries out tasks with an arbitrary external Agent implementation (any
  harness), with external semantics `𝓕_A ⊆ H_A × I_A × H_A × O_A`. Its state is `(h, x)`: the
  durable work state `h ∈ H_A` and program data `x` that is not the harness's. SEL defines no
  algorithm.

  Inputs and outputs, as the Agent contract's advance or stutter clause states them: an advancing commit's
  input `ι` consists of the messages the commit reads and of committed pending inputs (in `x` at its view),
  and its output `o` is exactly what it writes through its endpoints. So `I_A` is a pair of the
  commit's reads (endpoint, payload) and a list of pending inputs, and `O_A` the commit's writes
  (endpoint, payload). External input reaches the harness only once committed in `x`.

  The contract:
  * advance or stutter (`AdvanceOrStutter`): each commit is advancing (one `𝓕_A` step from the view's work
    state to the final one) or stuttering (the work state is unchanged), or both, when an
    `𝓕_A` step leaves the work state unchanged; the two are not exclusive. A commit that ends the
    executor leaves no work state and is not constrained, as Core's environment acceptance;
  * grounded task replies (`TaskRepliesGrounded`): keyed grounding of every service end with `RS_A`: the
    replying commit is advancing, and its `𝓕_A` step outputs the reply.
  Caller discipline (calls by the caller discipline) is the key-uniqueness hypothesis of call
  correspondence, stated with it over the journal.
-/

import Entelia.SEL.Call

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- The messages a local execution reads: each read step's endpoint and payload, in order. -/
def readsOf : List (LocalStep E C) → List (Endpoint E × C)
  | [] => []
  | .read p _ v :: w => (p, v) :: readsOf w
  | _ :: w => readsOf w

/-- The messages a local execution writes: each write step's endpoint and payload, in order. -/
def writesOf : List (LocalStep E C) → List (Endpoint E × C)
  | [] => []
  | .write p _ v :: w => (p, v) :: writesOf w
  | _ :: w => writesOf w

/-- The Agent contract: an Agent: its external semantics `𝓕_A` (inputs: reads and pending inputs; outputs:
    writes), the decoder of its state `(h, x)`, the pending inputs committed in `x`, the call
    protocol of its tasks and its acceptance policy. -/
structure Agent (E Msg Hw Xd Pend Key Req Res : Type) where
  F : Hw → List (Endpoint E × MessageMultiset Msg) × List Pend → Hw → List (Endpoint E × MessageMultiset Msg) → Prop
  decode : MessageMultiset Msg → Option (Hw × Xd)
  pending : Xd → List Pend
  protocol : Call.Protocol Msg Key Req Res
  accepts : Call.AcceptancePolicy E Msg Req

namespace Agent

variable {Hw Xd Pend Key Req Res : Type} (A : Agent E Msg Hw Xd Pend Key Req Res)

/-- The Agent contract's advance or stutter clause, advancing: one `𝓕_A` step `(h, ι, h', o)`, `h` the
    view's work state, `h'` the final one, `ι` the commit's reads with a selection of the pending inputs
    committed in the view's `x` (a sub-multiset: `pend ++ rest` is a permutation of the pending inputs, so
    each is selected at most as often as it is pending), and `o`
    exactly the commit's writes. -/
def Advancing (cm : CommittedExecution E C) : Prop :=
  ∃ hw x Λ' hw' x', A.decode cm.view.data = some (hw, x) ∧ commitFinalView cm = some Λ' ∧
    A.decode Λ'.data = some (hw', x') ∧
    ∃ pend rest, (pend ++ rest).Perm (A.pending x) ∧ A.F hw (readsOf cm.steps, pend) hw' (writesOf cm.steps)

/-- The Agent contract's advance or stutter clause, stuttering: the work state is unchanged. -/
def Stuttering (cm : CommittedExecution E C) : Prop :=
  ∃ hw x Λ' x', A.decode cm.view.data = some (hw, x) ∧ commitFinalView cm = some Λ' ∧
    A.decode Λ'.data = some (hw, x')

/-- The Agent contract's advance or stutter clause on a retained history: every commit is advancing or
    stuttering, or ends the executor from a decoded state. -/
def AdvanceOrStutter (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, A.Advancing cm ∨ A.Stuttering cm ∨
    (commitFinalView cm = none ∧ ∃ st, A.decode cm.view.data = some st)

/-- The Agent contract `RS_A(κ, q, r, cm)` for the service end `c̄`: `cm` is advancing and its `𝓕_A` step
    outputs `reply(κ, ok(r))` through `c̄`. The relation of `r` to `q` goes through the work
    state and is the harness's. -/
def TaskReply (cb : Endpoint E) : Call.ResultRelation E Msg Key Req Res :=
  fun κ _ r cm => A.Advancing cm ∧
    ∃ μ v, (cb, v) ∈ writesOf cm.steps ∧ A.protocol.reply μ = some (κ, .ok r) ∧
      0 < MessageMultiset.count μ v

/-- The Agent contract's grounded task replies clause: every service end's ok-replies are grounded in a read
    task and are outputs of an advancing commit. -/
def TaskRepliesGrounded (h : List (CommittedExecution E C)) : Prop :=
  ∀ cb, KeyedGrounded A.protocol cb A.accepts (A.TaskReply cb) h

/-- The Agent contract. -/
structure Contract (h : List (CommittedExecution E C)) : Prop where
  advance : A.AdvanceOrStutter h
  grounded : A.TaskRepliesGrounded h

end Agent

end Entelia.SEL
