/-
  Entelia Distributed Execution Model — the Store's representation (`spec/distributed.md`: durability,
  restorable points and the Store's representation)

  What a Store keeps instead of the journal: the summary of the history (journal summaries), the
  generation, a summary at each restorable point, the rights, the issued identities, and the
  accumulated arrivals of each held right. `RepStep` is the Distributed Execution Model read on this
  representation: none of its premises or effects reads a journal. `Represents M₀ r s` says that `r` is the
  representation of the Distributed Execution Model state `s`.
-/

import Entelia.Distributed.Arrivals
import Entelia.Distributed.Machine
import Entelia.Execution.Summary

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

/-- Restorable points and the Store's representation: the representation of a Distributed Execution Model
    state. `saved i` is the summary at the restorable point `i`, and `none` at a point that is not
    restorable. `arrivals cre p` is the accumulated arrivals of the right held by `cre` at the endpoint `p`.
    -/
structure Representation (W X U E C : Type) where
  current : Summary U E C
  generation : Nat
  saved : Nat → Option (Summary U E C)
  right : ExecutorIdentity U → Option (Right W X E C)
  issued : X → Prop
  arrivals : ExecutorIdentity U → Endpoint E → C

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Restorable points and the Store's representation: the representation of the initial state. -/
def representationInit (M0 : RawState4 U E C) : Representation W X U E C where
  current := summarize M0 []
  generation := 0
  saved i := if i = 0 then some (summarize M0 []) else none
  right _ := none
  issued _ := False
  arrivals _ _ := 0

/-- Restorable points and the Store's representation: the representation after a record `rec` is appended,
    with the rights `right'`. Each held right's arrivals are extended by `rec` (`arrivalsStep`), and the new
    position is restorable. -/
def representationAppend (r : Representation W X U E C) (rec : Record U E C)
    (right' : ExecutorIdentity U → Option (Right W X E C)) : Representation W X U E C :=
  let current' := summaryStep r.current rec
  { current := current'
    generation := r.generation
    saved := setAt r.saved (r.current.length + 1) (some current')
    right := right'
    issued := r.issued
    arrivals := fun c p =>
      match r.right c with
      | some rt => arrivalsStep (r.arrivals c) rt.observedAt r.current.length c current'.identities.channel rec p
      | none => r.arrivals c p }

/-- Restorable points and the Store's representation: The Distributed Execution Model transitions on the
    representation. The observable result of a commit is the record it appends (`some rec`); the other
    transitions append none. -/
inductive RepStep (ℓ : C → C → Prop) :
    Representation W X U E C → Label W X U E C → Option (Record U E C) → Representation W X U E C → Prop where
  | acquire {r : Representation W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {a : U} :
      r.right cre = none →
      r.current.identities.executor a = some cre →
      SummaryExecutable r.current a →
      ¬ r.issued x →
      RepStep ℓ r (.acquire cre w x) none
        { r with right := setAt r.right cre (some ⟨w, x, 0, observe ⟨r.current.M, [], r.generation⟩ a, r.current.length⟩),
                 issued := fun y => r.issued y ∨ y = x,
                 arrivals := setAt r.arrivals cre (fun _ => 0) }
  | release {r : Representation W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LocalView E C} :
      r.right cre = some ⟨w, x, n, Λ, obs⟩ →
      RepStep ℓ r (.release cre w x) none { r with right := setAt r.right cre none }
  | revoke {r : Representation W X U E C} {cre : ExecutorIdentity U} :
      RepStep ℓ r (.revoke cre) none { r with right := setAt r.right cre none }
  | commit {r : Representation W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LocalView E C} {lw : List (LocalStep E C)} {a : U} {ρ : E → E}
      {t : List (GlobalStep U E C)} {rv : Option (LocalView E C)} {rec : Record U E C}
      {r' : Option (Right W X E C)} :
      r.right cre = some ⟨w, x, n, Λ, obs⟩ →
      r.current.identities.executor a = some cre →
      LocalExecutionAtCount ℓ n Λ lw rv →
      RealizeWith ℓ r.current.M (r.arrivals cre) a lw t ρ →
      SummaryCommit ℓ r.current r.generation a t rec →
      NextRight w x n obs ρ rv r' →
      RepStep ℓ r (.commit cre w x n lw) (some rec) (representationAppend r rec (setAt r.right cre r'))
  | commitEmpty {r : Representation W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
      {Λ : LocalView E C} {a : U} {V : Context E C} {rec : Record U E C} :
      r.right cre = some ⟨w, x, n, Λ, obs⟩ →
      r.current.identities.executor a = some cre →
      Λ.AsContext V →
      SummaryEmptyCommit r.current r.generation a V rec →
      RepStep ℓ r (.commit cre w x n []) (some rec)
        (representationAppend r rec (setAt r.right cre (some ⟨w, x, n + 1, Λ, obs⟩)))
  | restore {r : Representation W X U E C} {i : Nat} {σ : Summary U E C} :
      r.saved i = some σ →
      RepStep ℓ r (.restore i) none
        { current := σ, generation := r.generation + 1,
          saved := fun j => if j ≤ i then r.saved j else none,
          right := fun _ => none, issued := r.issued, arrivals := r.arrivals }
  | forget {r : Representation W X U E C} {i : Nat} :
      i ≤ r.current.length →
      RepStep ℓ r (.forget i) none { r with saved := setAt r.saved i none }

/-- Restorable points and the Store's representation: `r` represents the Distributed Execution Model state
    `s`: the summary of its history, its generation, the summary of each restorable point and nothing at the
    others, its rights and issued identities, and the arrivals of each held right at every endpoint of a
    live channel. -/
structure Represents (M0 : RawState4 U E C) (r : Representation W X U E C) (s : DEMState W X U E C) : Prop where
  current : r.current = summarize M0 s.k.J
  generation : r.generation = s.k.η
  saved : ∀ i, (i ≤ s.k.J.length ∧ ¬ s.forgotten i → r.saved i = some (summarize M0 (s.k.J.take i))) ∧
    (¬ (i ≤ s.k.J.length ∧ ¬ s.forgotten i) → r.saved i = none)
  right : r.right = s.right
  issued : r.issued = s.issued
  arrivals : ∀ cre rt, s.right cre = some rt → ∀ p, ((identities M0 s.k.J).channel p.channel).isSome →
    r.arrivals cre p = arrivals s.k.J rt.observedAt cre (identities M0 s.k.J).channel p

/-- Restorable points and the Store's representation: two representations agree on views: they are equal but
    for arrivals, which agree at the endpoints of each held right's view. Arrivals elsewhere, and those of
    an executor identity with no right, are not compared. -/
structure Representation.AgreeOnViews (r1 r2 : Representation W X U E C) : Prop where
  current : r1.current = r2.current
  generation : r1.generation = r2.generation
  saved : r1.saved = r2.saved
  right : r1.right = r2.right
  issued : r1.issued = r2.issued
  arrivals : ∀ cre rt, r1.right cre = some rt → ∀ p, rt.view.owned p → r1.arrivals cre p = r2.arrivals cre p

/-- Restorable points and the Store's representation: `r` represents `s` on views: as `Represents`, with the
    arrivals of each held right required only at the endpoints of its view, and none for an executor
    identity with no right. -/
structure RepresentsOnViews (M0 : RawState4 U E C) (r : Representation W X U E C) (s : DEMState W X U E C) :
    Prop where
  current : r.current = summarize M0 s.k.J
  generation : r.generation = s.k.η
  saved : ∀ i, (i ≤ s.k.J.length ∧ ¬ s.forgotten i → r.saved i = some (summarize M0 (s.k.J.take i))) ∧
    (¬ (i ≤ s.k.J.length ∧ ¬ s.forgotten i) → r.saved i = none)
  right : r.right = s.right
  issued : r.issued = s.issued
  arrivals : ∀ cre rt, s.right cre = some rt → ∀ p, rt.view.owned p →
    r.arrivals cre p = arrivals s.k.J rt.observedAt cre (identities M0 s.k.J).channel p

end Entelia.Distributed
