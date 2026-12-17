/-
  Entelia Atomic Execution Model — State, identities, replay (`spec/execution.md`: state and commit,
  identities, replay and history legality)

  Identities are positions in the history. Executor and channel identities are partial maps
  computed by replay along the journal; nothing is stored in private data.
-/

import Entelia.Execution.Execution

namespace Entelia.Execution

open Entelia.Foundation

/-- Executor identities, `gen(a) | at(η, i, n)`. -/
inductive ExecutorIdentity (U : Type) where
  | initial (a : U)
  | allocated (g i n : Nat)
  deriving DecidableEq

/-- Channel identities, `gen(e) | at(η, i, n)`. -/
inductive ChannelIdentity (E : Type) where
  | initial (e : E)
  | allocated (g i n : Nat)
  deriving DecidableEq

/-- A record `(η_j, cre_j, ε_j)`. An empty record (`steps = []`) carries the context its Worker processed,
    `declaredContext = some V̄`; a non-empty record carries `none`. -/
structure Record (U E C : Type) where
  generation : Nat
  actorIdentity : ExecutorIdentity U
  steps : List (GlobalStep U E C)
  declaredContext : Option (Context E C)

/-- The Atomic Execution Model state `k = (M, J, η)`. -/
structure EMState (U E C : Type) where
  M : RawState4 U E C
  J : List (Record U E C)
  η : Nat

/-- The two identity maps `Id` and `CId`. -/
structure Identities (U E : Type) where
  executor : U → Option (ExecutorIdentity U)
  channel : E → Option (ChannelIdentity E)

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Point update of a partial map. -/
def updateAt {α β : Type} [DecidableEq α] (f : α → Option β) (x : α) (v : Option β) : α → Option β :=
  fun y => if y = x then v else f y

/-- The identity change of step `n` of record `i`, of generation `g`. -/
def identitiesStep (g i n : Nat) (ι : Identities U E) : GlobalStep U E C → Identities U E
  | .spawn _ c _ e _ => ⟨updateAt ι.executor c (some (.allocated g i n)), updateAt ι.channel e (some (.allocated g i n))⟩
  | .duplicate _ _ _ f _ => ⟨ι.executor, updateAt ι.channel f (some (.allocated g i n))⟩
  | .close e => ⟨ι.executor, updateAt ι.channel e none⟩
  | .terminate a => ⟨updateAt ι.executor a none, ι.channel⟩
  | _ => ι

/-- Identity changes along the steps of record `i`, from step `n`. -/
def identitiesPath (g i : Nat) : Nat → Identities U E → List (GlobalStep U E C) → Identities U E
  | _, ι, [] => ι
  | n, ι, t :: w => identitiesPath g i (n + 1) (identitiesStep g i n ι t) w

/-- Identities at genesis. -/
def initialIdentities (M0 : RawState4 U E C) : Identities U E :=
  ⟨fun a => if a ∈ M0.2.dom then some (.initial a) else none,
   fun e => if e ∈ M0.1.L then some (.initial e) else none⟩

/-- Identities along records numbered from `i`. -/
def identitiesFrom (i : Nat) (ι : Identities U E) : List (Record U E C) → Identities U E
  | [] => ι
  | j :: J => identitiesFrom (i + 1) (identitiesPath j.generation i 1 ι j.steps) J

/-- The identity maps `Id_J` and `CId_J`. Records are numbered from 1, steps from 1. -/
def identities (M0 : RawState4 U E C) (J : List (Record U E C)) : Identities U E :=
  identitiesFrom 1 (initialIdentities M0) J

/-- Replay from a state. -/
def replayFrom : RawState4 U E C → List (Record U E C) → RawState4 U E C
  | M, [] => M
  | M, j :: J => replayFrom (applyPath M j.steps) J

/-- Replay from the initial state: `Replay(M₀, J)`. -/
def replay (M0 : RawState4 U E C) (J : List (Record U E C)) : RawState4 U E C :=
  replayFrom M0 J

/-- Legality of records numbered from `i`, from state `M` with identities `ι`, after generation `g`. Each
    record is a legal sequence of `n ≥ 0` steps of one live actor; for `n = 0` (the empty execution) the
    actor is live. A record carries a declared context exactly when it is empty. -/
def LegalFrom (ℓ : C → C → Prop) :
    RawState4 U E C → Identities U E → Nat → Nat → List (Record U E C) → Prop
  | _, _, _, _, [] => True
  | M, ι, i, g, j :: J =>
      g ≤ j.generation ∧ j.declaredContext.isSome = j.steps.isEmpty ∧
      (∃ a, (j.steps ≠ [] ∨ a ∈ M.2.dom) ∧ ExecutionPath ℓ a M j.steps ∧ ι.executor a = some j.actorIdentity) ∧
      LegalFrom ℓ (applyPath M j.steps) (identitiesPath j.generation i 1 ι j.steps) (i + 1) j.generation J

/-- A legal history: `LegalHistory(J)`. -/
def LegalHistory (ℓ : C → C → Prop) (M0 : RawState4 U E C) (J : List (Record U E C)) : Prop :=
  LegalFrom ℓ M0 (initialIdentities M0) 1 0 J

end Entelia.Execution
