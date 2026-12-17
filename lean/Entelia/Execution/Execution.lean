/-
  Entelia Atomic Execution Model — Actor and execution (`spec/execution.md`: the interface to the
  Foundations, executions)

  The actor of a global step is read from the state before it; it is not new state.
  An execution of `a` is a nonempty global path whose every step is legal in turn and
  has actor `a`. Nothing else is required.
-/

import Entelia.Execution.GlobalStep

namespace Entelia.Execution

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- `o(p)`, if the channel of `p` is live. -/
def ownerOf (M : RawState4 U E C) (p : Endpoint E) : Option U :=
  if hp : p.channel ∈ M.1.L then some (M.1.o ⟨p, hp⟩) else none

/-- `h(p)`, if the channel of `p` is live. -/
def payloadOf (M : RawState4 U E C) (p : Endpoint E) : Option C :=
  if hp : p.channel ∈ M.1.L then some (M.1.h ⟨p, hp⟩) else none

/-- The interface to the Foundations: the actor of a step, read from the state before it.
    `read p u v` reads resource `p` into the owner of `p̄`. -/
def actor (M : RawState4 U E C) : GlobalStep U E C → Option U
  | .compute a _ => some a
  | .write p _ _ => ownerOf M p
  | .read p _ _ => ownerOf M p.dual
  | .spawn a _ _ _ _ => some a
  | .duplicate a _ _ _ _ => some a
  | .transfer p _ _ => ownerOf M p
  | .close e => ownerOf M ⟨e, .pos⟩
  | .terminate a => some a

/-- Executions: every step legal in the state before it, every actor `a`. -/
def ExecutionPath (ℓ : C → C → Prop) (a : U) : RawState4 U E C → List (GlobalStep U E C) → Prop
  | _, [] => True
  | M, t :: w => LegalStep ℓ M t ∧ actor M t = some a ∧ ExecutionPath ℓ a (apply M t) w

/-- Executions (execution): `Exec(M, a, ε, M')`. -/
def Execution (ℓ : C → C → Prop) (M : RawState4 U E C) (a : U) (w : List (GlobalStep U E C))
    (M' : RawState4 U E C) : Prop :=
  w ≠ [] ∧ ExecutionPath ℓ a M w ∧ M' = applyPath M w

end Entelia.Execution
