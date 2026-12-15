/-
  Entelia DEM — valid distributed executions (`spec/distributed.md` D14)

  A distributed execution is a list of events, numbered in the order they are generated, with a
  knowledge relation: event `j` knows event `i` when it has received what `i` changed. Each event
  is a transition of the representation its party holds before it. Validity refers to no global
  run: each event is legal on its own partial state, it reads each item from the last known event
  that changed it (or from the initial representation), events that conflict on an item know one
  another, and the events that read positions are ordered with every commit and see the positions
  that the commits they know produce. Restore is a global point (D-5) and is not an event of a
  distributed execution.
-/

import Entelia.Distributed.Parts

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- D14: an event: a transition with its appended record, and the partial representations
    before and after it, as its party holds them. -/
structure Event (W X U E C : Type) where
  label : Label W X U E C
  record : Option (Record U E C)
  pre : Representation W X U E C
  post : Representation W X U E C

namespace Event

/-- The event reads the item. -/
def Reads (ev : Event W X U E C) (ι : PartItem U E X) : Prop := (transitionReads ev.pre ev.label ev.record).Holds ι

/-- The event changes the item. -/
def Changes (ev : Event W X U E C) (ι : PartItem U E X) : Prop := (transitionChanges ev.pre ev.label ev.record).Holds ι

/-- The event is a commit (its record is appended to the journal). -/
def IsCommit (ev : Event W X U E C) : Prop := ∃ cre w x n lw, ev.label = .commit cre w x n lw

/-- The event reads positions: a commit whose execution allocates (allocated identities carry
    the record's position), or a forget (it names a position). -/
def ReadsPositions (ev : Event W X U E C) : Prop :=
  (∃ rec, ev.record = some rec ∧ PathAllocates rec.steps) ∨ ∃ i, ev.label = .forget i

end Event

/-- D14: `ValidExecution ℓ r₀ evs knows`: the events `evs`, numbered in the order they are
    generated, with `knows i j` (event `j` has received what event `i` changed), form a valid
    distributed execution from the representation `r₀`. -/
structure ValidExecution (ℓ : C → C → Prop) (r0 : Representation W X U E C) (evs : List (Event W X U E C))
    (knows : Nat → Nat → Prop) : Prop where
  /-- An event knows only events generated before it, and what it knows it passes on. -/
  earlier : ∀ (i j : Nat), knows i j → i < j
  transitive : ∀ (i j k : Nat), knows i j → knows j k → knows i k
  /-- No restore: a restore is a global point (D-5), between distributed executions. -/
  noRestore : ∀ (j : Nat) (ej : Event W X U E C), evs[j]? = some ej → ∀ i, ej.label ≠ .restore i
  /-- Each event is a transition of its party's partial representation. -/
  legal : ∀ (j : Nat) (ej : Event W X U E C), evs[j]? = some ej → RepStep ℓ ej.pre ej.label ej.record ej.post ∧ ej.pre.WellPositioned
  /-- Each item an event reads comes from the last known event that changed it, or, if no known
      event changed it, from the initial representation. -/
  sources : ∀ (j : Nat) (ej : Event W X U E C) ι, evs[j]? = some ej → ej.Reads ι →
    ((∀ (i : Nat) (ei : Event W X U E C), evs[i]? = some ei → knows i j → ¬ ei.Changes ι) ∧ ej.pre.AgreeOn (Part.single ι) r0) ∨
    ∃ (i : Nat), ∃ ei : Event W X U E C, evs[i]? = some ei ∧ knows i j ∧ ei.Changes ι ∧ ej.pre.AgreeOn (Part.single ι) ei.post ∧
      ∀ (i' : Nat) (ei' : Event W X U E C), evs[i']? = some ei' → knows i' j → ei'.Changes ι → i' = i ∨ knows i' i
  /-- Events that conflict on an item (one changes what the other reads or changes) are known in
      the order they were generated. -/
  conflicts : ∀ (i j : Nat) (ei ej : Event W X U E C), i < j → evs[i]? = some ei → evs[j]? = some ej →
    (∃ ι, (ei.Changes ι ∧ (ej.Reads ι ∨ ej.Changes ι)) ∨ (ej.Changes ι ∧ ei.Reads ι)) → knows i j
  /-- An event that reads positions is ordered with every commit and every other such event. -/
  ordered : ∀ (i j : Nat) (ei ej : Event W X U E C), i ≠ j → evs[i]? = some ei → evs[j]? = some ej → ej.ReadsPositions →
    (ei.IsCommit ∨ ei.ReadsPositions) → knows i j ∨ knows j i
  /-- It sees the positions of the commits it knows: the initial length plus their number. -/
  positions : ∀ (j : Nat) (ej : Event W X U E C), evs[j]? = some ej → ej.ReadsPositions →
    ∃ L : List Nat, L.Nodup ∧ (∀ (i : Nat), i ∈ L ↔ knows i j ∧ ∃ ei : Event W X U E C, evs[i]? = some ei ∧ ei.IsCommit) ∧
      ej.pre.current.length = r0.current.length + L.length
  /-- Every commit carries the generation of the initial representation. -/
  generation : ∀ (j : Nat) (ej : Event W X U E C), evs[j]? = some ej → ej.pre.generation = r0.generation

end Entelia.Distributed
