/-
  Entelia EM — Actor and execution (`spec/execution.md` E1, E2)

  The actor of a concrete step is read from the state before it; it is not new state.
  An execution of `a` is a nonempty concrete path whose every step is legal in turn and
  has actor `a`. Nothing else is required.
-/

import Entelia.Execution.Witness

namespace Entelia.Execution

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- `o(p)`, if the channel of `p` is live. -/
def ownerOf (M : RawState4 U E C) (p : Endpoint E) : Option U :=
  if hp : p.channel ∈ M.1.L then some (M.1.o ⟨p, hp⟩) else none

/-- `h(p)`, if the channel of `p` is live. -/
def payloadOf (M : RawState4 U E C) (p : Endpoint E) : Option C :=
  if hp : p.channel ∈ M.1.L then some (M.1.h ⟨p, hp⟩) else none

/-- E1: the actor of a step, read from the state before it.
    `read p u v` reads resource `p` into the owner of `p̄`. -/
def actor (M : RawState4 U E C) : TStep U E C → Option U
  | .comp a _ => some a
  | .write p _ _ => ownerOf M p
  | .read p _ _ => ownerOf M p.dual
  | .spawn a _ _ _ _ => some a
  | .dup a _ _ _ _ => some a
  | .xfer p _ _ => ownerOf M p
  | .redc e => ownerOf M ⟨e, .pos⟩
  | .rede a => some a

/-- E2: every step legal in the state before it, every actor `a`. -/
def ExecPath (ℓ : C → C → Prop) (a : U) : RawState4 U E C → List (TStep U E C) → Prop
  | _, [] => True
  | M, t :: w => LegalStep ℓ M t ∧ actor M t = some a ∧ ExecPath ℓ a (apply M t) w

/-- E2 (execution): `Exec(M, a, ε, M')`. -/
def Exec (ℓ : C → C → Prop) (M : RawState4 U E C) (a : U) (w : List (TStep U E C))
    (M' : RawState4 U E C) : Prop :=
  w ≠ [] ∧ ExecPath ℓ a M w ∧ M' = applyPath M w

end Entelia.Execution
