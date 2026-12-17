/-
  Entelia Atomic Execution Model — the summary of a history (`spec/execution.md`: journal summaries)

  Auxiliary definitions: they name values the Atomic Execution Model already computes from the journal and
  add no semantics. `summarize M₀ J` is what every forward transition reads of `J`: the replayed state,
  the identities, the declared contexts of the live executors and the journal length.
  `summaryStep` extends a summary by one record without the journal.
-/

import Entelia.Execution.Worker

namespace Entelia.Execution

open Entelia.Foundation

/-- Journal summaries: the summary of a history. `declarations a` is the context declared by the last record
    of `a`'s current identity, if that record is empty; `none` for a name that is not live. -/
structure Summary (U E C : Type) where
  M : RawState4 U E C
  identities : Identities U E
  declarations : U → Option (Context E C)
  length : Nat

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Journal summaries: `Σ(M₀, J)`. -/
def summarize (M0 : RawState4 U E C) (J : List (Record U E C)) : Summary U E C where
  M := replay M0 J
  identities := identities M0 J
  declarations a := ((identities M0 J).executor a).bind fun cre => lastDeclaredContext cre J
  length := J.length

/-- Journal summaries: the summary extended by the record `r`, numbered `s.length + 1`, without the journal.
    A name keeps its declaration only while it keeps its identity and does not act; the actor
    takes its record's declaration; a new identity has none. -/
def summaryStep (s : Summary U E C) (r : Record U E C) : Summary U E C :=
  let ι' := identitiesPath r.generation (s.length + 1) 1 s.identities r.steps
  { M := applyPath s.M r.steps
    identities := ι'
    declarations := fun a =>
      match ι'.executor a with
      | none => none
      | some cre =>
        if cre = r.actorIdentity then r.declaredContext
        else if s.identities.executor a = some cre then s.declarations a
        else none
    length := s.length + 1 }

/-- Journal summaries: a commit read from a summary: the record a commit of `w` by `a` appends at
    generation `η`. -/
def SummaryCommit (ℓ : C → C → Prop) (s : Summary U E C) (η : Nat) (a : U) (w : List (GlobalStep U E C))
    (r : Record U E C) : Prop :=
  ∃ cre, Execution ℓ s.M a w (applyPath s.M w) ∧ s.identities.executor a = some cre ∧ r = ⟨η, cre, w, none⟩

/-- Journal summaries: an empty commit read from a summary. -/
def SummaryEmptyCommit (s : Summary U E C) (η : Nat) (a : U) (V : Context E C) (r : Record U E C) : Prop :=
  ∃ cre, a ∈ s.M.2.dom ∧ s.identities.executor a = some cre ∧ r = ⟨η, cre, [], some V⟩

/-- Journal summaries: `Executable` read from a summary. -/
def SummaryExecutable (s : Summary U E C) (a : U) : Prop :=
  ∃ cre, a ∈ s.M.2.dom ∧ s.identities.executor a = some cre ∧
    ∀ V, s.declarations a = some V → context s.M a ≠ some V

end Entelia.Execution
