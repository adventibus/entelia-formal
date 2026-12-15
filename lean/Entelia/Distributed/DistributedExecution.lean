/-
  Entelia DEM — Distributed executions (`spec/distributed.md` D15)

  Events applied by several parties, each acting on what it has received. An event is a DEM
  transition with the choices its party made; it carries no record of the global history. The
  events are given in one selected order, a list, with a relation `knows` on its positions:
  `knows i j` when the party of event `j` has received event `i`. Neither is DEM state.

  `runOn S n` applies the events at the positions `< n` that `S` selects, in list order, from
  `s₀`. Each event's effect is the DEM transition's: an acquire observes the run's state, a commit
  is realized from the run's arrivals with its party's allocation choices, and the right follows
  `NextRight`. It is a total function; no legality is assumed. The information of event `j` is
  the run of the events it knows (`info`): what its party has received, not what it keeps.

  A segment is valid (`ValidSegment`) when every event is a DEM transition on its information,
  and the events it does not know are compatible with it. The conditions are sufficient, not
  necessary.
-/

import Entelia.Distributed.Machine
import Entelia.Execution.Shift

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

/-- An event of a distributed execution: a DEM transition with its party's choices. A commit
    carries its actor, its local execution, its party's realized record (used for its
    allocation choices only) and the view after the commit (`none` when the
    executor ends). An empty commit carries its actor and the context it declares done. -/
inductive Event (W X U E C : Type) where
  | acquire (cre : ExecutorIdentity U) (w : W) (x : X) (a : U)
  | release (cre : ExecutorIdentity U) (w : W) (x : X)
  | revoke (cre : ExecutorIdentity U)
  | commit (cre : ExecutorIdentity U) (w : W) (x : X) (n : Nat) (a : U) (lw : List (LocalStep E C))
      (t : List (GlobalStep U E C)) (next : Option (LocalView E C))
  | commitEmpty (cre : ExecutorIdentity U) (w : W) (x : X) (n : Nat) (a : U) (V : Context E C)
  | forget (i : Nat)

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- A step with a read's remainder forgotten. -/
def eraseRemainder : GlobalStep U E C → GlobalStep U E C
  | .read q _ v => .read q 0 v
  | t => t

/-- The record of a local execution realized from the arrivals `α`, with the allocation choices
    of the record `t`: `t` with each read's remainder recomputed from `α`, reset at each local
    allocation as in the realization walk. -/
def rerealize (α : Endpoint E → C) : List (LocalStep E C) → List (GlobalStep U E C) → List (GlobalStep U E C)
  | .read p u _ :: lw, .read q _ v :: w => .read q (u + α p) v :: rerealize α lw w
  | .spawn _ e _ :: lw, t :: w => eraseRemainder t :: rerealize (zeroAt α e) lw w
  | .duplicate _ f _ :: lw, t :: w => eraseRemainder t :: rerealize (zeroAt α f) lw w
  | _ :: lw, t :: w => eraseRemainder t :: rerealize α lw w
  | _, _ => []

namespace Event

/-- The DEM label of the event. -/
def label : Event W X U E C → Label W X U E C
  | .acquire cre w x _ => .acquire cre w x
  | .release cre w x => .release cre w x
  | .revoke cre => .revoke cre
  | .commit cre w x n _ lw _ _ => .commit cre w x n lw
  | .commitEmpty cre w x n _ _ => .commit cre w x n []
  | .forget i => .forget i

/-- The right identity the event acts on. -/
def rightOf : Event W X U E C → Option (ExecutorIdentity U)
  | .acquire cre _ _ _ => some cre
  | .release cre _ _ => some cre
  | .revoke cre => some cre
  | .commit cre _ _ _ _ _ _ _ => some cre
  | .commitEmpty cre _ _ _ _ _ => some cre
  | .forget _ => none

/-- The executor the event acts for. -/
def actor : Event W X U E C → Option U
  | .acquire _ _ _ a => some a
  | .commit _ _ _ _ a _ _ _ => some a
  | .commitEmpty _ _ _ _ a _ => some a
  | _ => none

/-- The steps of the event's record, up to the remainders of reads: a commit's local execution
    with its party's allocation choices. -/
def steps : Event W X U E C → List (GlobalStep U E C)
  | .commit _ _ _ _ _ lw t _ => rerealize (fun _ => 0) lw t
  | _ => []

/-- The event appends a record to the journal. -/
def IsCommit : Event W X U E C → Prop
  | .commit .. => True
  | .commitEmpty .. => True
  | _ => False

instance (e : Event W X U E C) : Decidable e.IsCommit := by
  cases e <;> unfold IsCommit <;> infer_instance

/-- The identity issued by an acquire. -/
def issue : Event W X U E C → Option X
  | .acquire _ _ x _ => some x
  | _ => none

end Event

/-- The observation position of the right held for `cre`, or `0`. -/
def observedPosition (s : DEMState W X U E C) (cre : ExecutorIdentity U) : Nat :=
  ((s.right cre).map Right.observedAt).getD 0

/-- The record an event's commit appends at the state `s`: its local execution realized from the
    arrivals of `s`, with its party's allocation choices. -/
def recordAt (M0 : RawState4 U E C) (s : DEMState W X U E C) (cre : ExecutorIdentity U)
    (lw : List (LocalStep E C)) (t : List (GlobalStep U E C)) : List (GlobalStep U E C) :=
  rerealize (arrivals s.k.J (observedPosition s cre) cre (identities M0 s.k.J).channel) lw t

/-- The effect of an event on a DEM state: the state the DEM transition with the event's label
    and its party's choices reaches. -/
def applyEvent (M0 : RawState4 U E C) (s : DEMState W X U E C) : Event W X U E C → DEMState W X U E C
  | .acquire cre w x a =>
    { s with right := setAt s.right cre (some ⟨w, x, 0, observe s.k a, s.k.J.length⟩),
             issued := fun y => s.issued y ∨ y = x }
  | .release cre _ _ => { s with right := setAt s.right cre none }
  | .revoke cre => { s with right := setAt s.right cre none }
  | .commit cre w x n _ lw t next =>
    let t' := recordAt M0 s cre lw t
    { s with k := ⟨applyPath s.k.M t', s.k.J ++ [⟨s.k.η, cre, t', none⟩], s.k.η⟩,
             right := setAt s.right cre (next.map fun Λ'' => ⟨w, x, n + 1, Λ'', observedPosition s cre⟩) }
  | .commitEmpty cre w x n _ V =>
    { s with k := ⟨s.k.M, s.k.J ++ [⟨s.k.η, cre, [], some V⟩], s.k.η⟩,
             right := setAt s.right cre ((s.right cre).map fun r => ⟨w, x, n + 1, r.view, r.observedAt⟩) }
  | .forget i => { s with forgotten := fun f => s.forgotten f ∨ f = i }

/-- The run of the events at the positions `< n` selected by `S`, in list order, from `s₀`. -/
def runOn (M0 : RawState4 U E C) (s0 : DEMState W X U E C) (es : List (Event W X U E C)) (S : Nat → Bool) :
    Nat → DEMState W X U E C
  | 0 => s0
  | n + 1 =>
    match es[n]? with
    | some e => if S n then applyEvent M0 (runOn M0 s0 es S n) e else runOn M0 s0 es S n
    | none => runOn M0 s0 es S n

/-- The information of event `j`: the run of the events it knows. -/
def info (M0 : RawState4 U E C) (s0 : DEMState W X U E C) (es : List (Event W X U E C))
    (knows : Nat → Nat → Bool) (j : Nat) : DEMState W X U E C :=
  runOn M0 s0 es (fun i => knows i j) j

/-- The number of commits at the positions `< n`. -/
def commitsBefore (es : List (Event W X U E C)) : Nat → Nat
  | 0 => 0
  | n + 1 => commitsBefore es n + (match es[n]? with
      | some e => if e.IsCommit then 1 else 0
      | none => 0)

/-- The channels a step names, other than by ending its actor: `terminate` changes no owner
    or payload, and what it requires of the channels, that its actor owns none, is in the
    channels its actor owns. -/
def StepChannel (t : GlobalStep U E C) (c : E) : Prop :=
  match t with
  | .terminate _ => False
  | t => Touches t c

instance (t : GlobalStep U E C) (c : E) : Decidable (StepChannel t c) := by
  cases t <;> unfold StepChannel <;> infer_instance

/-- The channels an event's steps name. -/
def StepsTouch (e : Event W X U E C) (c : E) : Prop :=
  ∃ t ∈ e.steps, StepChannel t c

/-- The channels an event depends on at its information `s`: those its steps name, and those
    with an endpoint its executor owns there (its view's, for a held right). -/
def TouchesAt (s : DEMState W X U E C) (e : Event W X U E C) (c : E) : Prop :=
  StepsTouch e c ∨ ∃ a σ, e.actor = some a ∧ ownerOf s.k.M ⟨c, σ⟩ = some a

/-- The event reads and writes, and does nothing else, at the channel `c`. -/
def OnlyReadsOrWrites (e : Event W X U E C) (c : E) : Prop :=
  ∀ t ∈ e.steps, StepChannel t c → ReadsOrWrites t

/-- The executors an event acts for or creates or ends. -/
def ExecutorOf (e : Event W X U E C) (y : U) : Prop :=
  e.actor = some y ∨ ∃ t ∈ e.steps, CreatesOrEnds t y

/-- Compatibility of an earlier event `i` that `j` does not know with `j`, at `j`'s
    information `s`: different rights, executors and issued identities, and only reads and
    writes on the channels `i` changes and `j` depends on. -/
structure Compatible (s : DEMState W X U E C) (ei ej : Event W X U E C) : Prop where
  right : ∀ c, ei.rightOf = some c → ej.rightOf ≠ some c
  executors : ∀ y, ExecutorOf ei y → ¬ ExecutorOf ej y
  issue : ∀ x, ei.issue = some x → ej.issue ≠ some x
  channels : ∀ c, StepsTouch ei c → TouchesAt s ej c → OnlyReadsOrWrites ei c ∧ OnlyReadsOrWrites ej c

/-- The conditions between the events of a restore-free segment from `s₀`, in the selected
    order `es`, with the knowledge relation `knows`: what each event may not know of the others. -/
structure CoherentSegment (M0 : RawState4 U E C) (s0 : DEMState W X U E C)
    (es : List (Event W X U E C)) (knows : Nat → Nat → Bool) : Prop where
  /-- Knowledge is of earlier events, and transitive. -/
  forward : ∀ i j, knows i j → i < j
  trans : ∀ i j k, knows i j → knows j k → knows i k
  /-- An earlier event `j` does not know is compatible with it; in particular, two events on
      the same right are related by knowledge. -/
  compatible : ∀ i j ei ej, i < j → es[i]? = some ei → es[j]? = some ej → ¬ knows i j →
    Compatible (info M0 s0 es knows j) ei ej
  /-- An acquire's observation absorbs what each earlier event it does not know writes to it. -/
  neutral : ∀ j cre w x a, es[j]? = some (.acquire cre w x a) → ∀ i ei, i < j → es[i]? = some ei → ¬ knows i j →
    ∀ p, (observe (info M0 s0 es knows j).k a).owned p →
      (observe (info M0 s0 es knows j).k a).incoming p + writesTo p.dual ei.steps =
        (observe (info M0 s0 es knows j).k a).incoming p
  /-- The identity of an event's executor is the one in the selected history: every commit
      before a known commit that creates or ends it is known. -/
  identity : ∀ i j ei ej y, es[i]? = some ei → es[j]? = some ej → knows i j → ej.actor = some y →
    (∃ t ∈ ei.steps, CreatesOrEnds t y) → ∀ k ek, k < i → es[k]? = some ek → ek.IsCommit → knows k j
  /-- A forgotten point is a position of the selected history: the commits whose records are
      within it, after the initial journal, are known. -/
  point : ∀ j i, es[j]? = some (.forget i) → ∀ k ek, k < j → es[k]? = some ek → ek.IsCommit →
    s0.k.J.length + commitsBefore es k < i → knows k j

/-- A valid restore-free segment from `s₀`, in the selected order `es`, with the knowledge
    relation `knows`: a coherent segment whose every event is a DEM transition on its
    information. -/
structure ValidSegment (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s0 : DEMState W X U E C)
    (es : List (Event W X U E C)) (knows : Nat → Nat → Bool) : Prop extends CoherentSegment M0 s0 es knows where
  /-- Every event is a DEM transition on its information, for its executor. -/
  local_step : ∀ j e, es[j]? = some e →
    DEMStep ℓ M0 (info M0 s0 es knows j) e.label (applyEvent M0 (info M0 s0 es knows j) e)
  actor_identity : ∀ j e cre a, es[j]? = some e → e.rightOf = some cre → e.actor = some a →
    (identities M0 (info M0 s0 es knows j).k.J).executor a = some cre

end Entelia.Distributed
