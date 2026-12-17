/-
  Entelia-Core — Contracts: runs and executor histories (`spec/core.md`: theorem structure Core runs on the
  concrete model, formalization of the contracts steps 1–2)

  Core adds no state, transition or check: a Core run is a Concrete Execution Model run (Core runs on the
  concrete model). Contracts are predicates on an executor's local executions and on its committed history,
  so this file gives the run as a trace of Concrete Execution Model transitions and, for each executor, its
  *retained* history: the local executions it committed, each with the view of the right it committed under,
  minus those a restore removed. Steps of a history are in local names; under
  CanonicalNames they are the actual names (`rpath_id_of_canonical`, canonical names).
-/

import Entelia.Core.StandardProgram

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]
variable {E : Type} [DecidableEq E]

/-! ## Runs -/

/-- One transition of a run: its source, label and target. -/
structure TraceStep (W X U E C : Type) where
  pre : DEMState W X U E C
  label : Label W X U E C
  post : DEMState W X U E C

/-- A trace from `s`: consecutive Concrete Execution Model transitions. -/
def TraceFrom (ℓ : C → C → Prop) (M0 : RawState4 U (ChannelName E0 X) C) :
    DEMState W X U (ChannelName E0 X) C → List (TraceStep W X U (ChannelName E0 X) C) → Prop
  | _, [] => True
  | s, st :: tr => st.pre = s ∧ CEMStep ℓ M0 st.pre st.label st.post ∧ TraceFrom ℓ M0 st.post tr

/-- Core runs on the concrete model: a Core run is a Concrete Execution Model run from the initial state. No
    transition is added or restricted: a contract that fails makes a theorem inapplicable, never a step
    illegal. -/
def CoreRun (ℓ : C → C → Prop) (M0 : RawState4 U (ChannelName E0 X) C)
    (tr : List (TraceStep W X U (ChannelName E0 X) C)) : Prop :=
  TraceFrom ℓ M0 (distributedInit M0) tr

/-- The state after the first `j` transitions of a trace from `s`. -/
def stateFrom (s : DEMState W X U E C) : List (TraceStep W X U E C) → Nat → DEMState W X U E C
  | [], _ => s
  | _, 0 => s
  | st :: tr, j + 1 => stateFrom st.post tr j

/-- The state after the first `j` transitions of a run (`j = 0`: the initial state). -/
def stateAt (M0 : RawState4 U E C) (tr : List (TraceStep W X U E C)) (j : Nat) :
    DEMState W X U E C :=
  stateFrom (distributedInit M0) tr j

theorem traceFrom_steps {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C} :
    ∀ {s : DEMState W X U (ChannelName E0 X) C} {tr : List (TraceStep W X U (ChannelName E0 X) C)},
      TraceFrom ℓ M0 s tr → ∀ j, (cem ℓ M0).Steps s (stateFrom s tr j)
  | _, [], _, _ => .refl _
  | _, _ :: _, _, 0 => .refl _
  | _, _ :: _, ⟨hs, hst, htr⟩, j + 1 => by
    subst hs
    exact .step ⟨_, hst⟩ (traceFrom_steps htr j)

/-- Core runs on the concrete model: every state of a Core run is reached by a Concrete Execution Model run,
    hence by a Distributed Execution Model run: every the Concrete Execution Model and Distributed Execution
    Model theorem applies to it whatever the contracts say. -/
theorem coreRun_reachable {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}
    {tr : List (TraceStep W X U (ChannelName E0 X) C)} (h : CoreRun ℓ M0 tr) (j : Nat) :
    CEMReachable ℓ M0 (stateAt M0 tr j) :=
  traceFrom_steps h j

theorem coreRun_reachable_distributed {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}
    {tr : List (TraceStep W X U (ChannelName E0 X) C)} (h : CoreRun ℓ M0 tr) (j : Nat) :
    DEMReachable ℓ M0 (stateAt M0 tr j) :=
  (coreRun_reachable h j).toDistributed

/-! ## Executor histories -/

/-- A committed local execution: its trace index, its journal position (`|J|` before the
    commit), the view of the right it was committed under, and its steps. -/
structure CommittedExecution (E C : Type) where
  traceIndex : Nat
  journalPosition : Nat
  view : LocalView E C
  steps : List (LocalStep E C)

/-- The history of executor `cre`, updated by one transition at trace index `j`: a commit of
    `cre` appends its local execution; a restore to `i` keeps the commits at journal
    positions below `i` (the retained prefix, `Restore`). -/
def historyStep (cre : ExecutorIdentity U) (j : Nat) (h : List (CommittedExecution E C)) (st : TraceStep W X U E C) :
    List (CommittedExecution E C) :=
  match st.label with
  | .commit c _ _ _ lw =>
    if c = cre then
      match st.pre.right cre with
      | some r => h ++ [⟨j, st.pre.k.J.length, r.view, lw⟩]
      | none => h
    else h
  | .restore i => h.filter (fun c => decide (c.journalPosition < i))
  | _ => h

/-- The retained history of `cre` along a trace, from trace index `j`. -/
def historyFrom (cre : ExecutorIdentity U) : Nat → List (CommittedExecution E C) → List (TraceStep W X U E C) →
    List (CommittedExecution E C)
  | _, h, [] => h
  | j, h, st :: tr => historyFrom cre (j + 1) (historyStep cre j h st) tr

/-- The retained history of executor `cre` in run `tr`: the committed local executions the
    journal still contains, in commit order. An executor created at run time has its
    creation identity `cre = alloc …`; nothing restricts it to `M0`. -/
def retainedHistory (cre : ExecutorIdentity U) (tr : List (TraceStep W X U E C)) : List (CommittedExecution E C) :=
  historyFrom cre 0 [] tr

/-! ## Positions in a history -/

/-- The view after the steps `w`, if none ends the executor. -/
def viewAfterSteps : LocalView E C → List (LocalStep E C) → Option (LocalView E C)
  | Λ, [] => some Λ
  | Λ, t :: w => (applyLocalStep Λ t).bind fun Λ' => viewAfterSteps Λ' w

/-- A step occurrence `(k, i)`: step `i` of commit `k`, both from 0. -/
abbrev StepOccurrence := Nat × Nat

/-- The step at an occurrence. -/
def stepAt (h : List (CommittedExecution E C)) (o : StepOccurrence) : Option (LocalStep E C) :=
  (h[o.1]?).bind fun c => c.steps[o.2]?

/-- The view just before the step at an occurrence. -/
def viewAt (h : List (CommittedExecution E C)) (o : StepOccurrence) : Option (LocalView E C) :=
  (h[o.1]?).bind fun c => viewAfterSteps c.view (c.steps.take o.2)

/-- The step at index `i` of a commit, and the view just before it. -/
def commitStep (c : CommittedExecution E C) (i : Nat) : Option (LocalStep E C) := c.steps[i]?

def commitView (c : CommittedExecution E C) (i : Nat) : Option (LocalView E C) := viewAfterSteps c.view (c.steps.take i)

/-- The view at the end of a commit, if it does not end the executor. -/
def commitFinalView (c : CommittedExecution E C) : Option (LocalView E C) := viewAfterSteps c.view c.steps

/-! ## Ownership along a run -/

/-- In state `s`, executor `cre` owns endpoint `p` (actual names). -/
def OwnerIs (M0 : RawState4 U E C) (s : DEMState W X U E C) (cre : ExecutorIdentity U) (p : Endpoint E) : Prop :=
  ∃ a, (identities M0 s.k.J).executor a = some cre ∧ ownerOf s.k.M p = some a

/-- `cre` owns `p` in every state from trace index `j1` to `j2`. -/
def HoldsDuring (M0 : RawState4 U E C) (tr : List (TraceStep W X U E C)) (cre : ExecutorIdentity U) (p : Endpoint E)
    (j1 j2 : Nat) : Prop :=
  ∀ j, j1 ≤ j → j ≤ j2 → OwnerIs M0 (stateAt M0 tr j) cre p

/-- CanonicalNames (`spec/cem.md`: canonical names) for the commits of `cre` in `tr`: each allocates
    `(x, n, i)` in its local names. A hypothesis of the theorems that read names from data,
    never a conformance condition. -/
def CanonicalNamesFor (cre : ExecutorIdentity U) (tr : List (TraceStep W X U (ChannelName E0 X) C)) : Prop :=
  ∀ st ∈ tr, ∀ w x n lw, st.label = .commit cre w x n lw → ∀ r, st.pre.right cre = some r →
    CanonicalNames r.id r.count 1 lw

/-- CanonicalNames for every commit of `tr`. -/
def CanonicalNamesAll (tr : List (TraceStep W X U (ChannelName E0 X) C)) : Prop := ∀ cre, CanonicalNamesFor cre tr

end Entelia.Core
