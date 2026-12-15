/-
  Entelia EM — Executions under shifted payloads: definitions (`spec/execution.md` E14)

  What an execution writes to an endpoint (`writesTo`); an execution whose reads keep more as
  remainder (`shiftReads`); the steps that tolerate such a shift (`KeepsShift`); states shifted
  on a domain (`ShiftedOn`); and the state-free classification of steps used by the commutation
  of writers and readers (`Touches`, `IsWrite`, `ReadsOrWrites`, `CreatesOrEnds`).
-/

import Entelia.Execution.Locality

namespace Entelia.Execution

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- The values written to resource `q` by the steps of an execution. -/
def writesTo (q : Endpoint E) : List (GlobalStep U E C) → C
  | [] => 0
  | .write q' _ v :: w => (if q' = q then v else 0) + writesTo q w
  | _ :: w => writesTo q w

/-- A step with each read keeping `Δ p` more as remainder at its resource `p`. -/
def shiftStep (Δ : Endpoint E → C) : GlobalStep U E C → GlobalStep U E C
  | .read p u v => .read p (u + Δ p) v
  | t => t

/-- An execution with each read keeping `Δ` more as remainder. -/
def shiftReads (Δ : Endpoint E → C) (w : List (GlobalStep U E C)) : List (GlobalStep U E C) :=
  w.map (shiftStep Δ)

/-- A step tolerates the shift `Δ`: it closes, spawns or duplicates no channel with a shifted
    endpoint. -/
def KeepsShift (Δ : Endpoint E → C) : GlobalStep U E C → Prop
  | .spawn _ _ _ e _ => Δ ⟨e, .pos⟩ = 0 ∧ Δ ⟨e, .neg⟩ = 0
  | .duplicate _ _ _ f _ => Δ ⟨f, .pos⟩ = 0 ∧ Δ ⟨f, .neg⟩ = 0
  | .close e => Δ ⟨e, .pos⟩ = 0 ∧ Δ ⟨e, .neg⟩ = 0
  | _ => True

/-- On the domain `D`, `M'` is `M` with every payload `p` increased by `Δ p`: the same owners
    and payloads up to `Δ` at the endpoints of its channels, the same data at its executors. -/
structure ShiftedOn (D : Domain U E) (Δ : Endpoint E → C) (M M' : RawState4 U E C) : Prop where
  owner : ∀ p, D.channels p.channel → ownerOf M' p = ownerOf M p
  payload : ∀ p, D.channels p.channel → payloadOf M' p = (payloadOf M p).map (· + Δ p)
  data : ∀ a, D.executors a → M'.2.lookup a = M.2.lookup a

/-- On the domain `D`, `M'` is `M` with the payload of every endpoint `p` in `R` increased by
    `Δ p`: the same owners at the endpoints of its channels, the same data at its executors, and
    payloads related at the endpoints of `R` only. `ShiftedOn` is the case where `R` is every
    endpoint. -/
structure ShiftedAt (D : Domain U E) (R : Endpoint E → Prop) (Δ : Endpoint E → C) (M M' : RawState4 U E C) :
    Prop where
  owner : ∀ p, D.channels p.channel → ownerOf M' p = ownerOf M p
  payload : ∀ p, D.channels p.channel → R p → payloadOf M' p = (payloadOf M p).map (· + Δ p)
  data : ∀ a, D.executors a → M'.2.lookup a = M.2.lookup a

/-- A step reads payloads only at the endpoints `R`: its reads are at `R`, and a close is of a
    channel with both endpoints in `R`. -/
def ReadsAt (R : Endpoint E → Prop) : GlobalStep U E C → Prop
  | .read p _ _ => R p
  | .close e => R ⟨e, .pos⟩ ∧ R ⟨e, .neg⟩
  | _ => True

/-- The channels a step's footprint names; they do not depend on the state. -/
def Touches : GlobalStep U E C → E → Prop
  | .compute _ _, _ => False
  | .write p _ _, c => c = p.channel
  | .read p _ _, c => c = p.channel
  | .spawn _ _ _ e _, c => c = e
  | .duplicate _ _ q f _, c => c = q.channel ∨ c = f
  | .transfer p q _, c => c = p.channel ∨ c = q.channel
  | .close e, c => c = e
  | .terminate _, _ => True

/-- The step is a write. -/
def IsWrite : GlobalStep U E C → Prop
  | .write _ _ _ => True
  | _ => False

/-- The step is a read or a write. -/
def ReadsOrWrites : GlobalStep U E C → Prop
  | .write _ _ _ => True
  | .read _ _ _ => True
  | _ => False

instance (t : GlobalStep U E C) (c : E) : Decidable (Touches t c) := by
  cases t <;> unfold Touches <;> infer_instance

instance (t : GlobalStep U E C) : Decidable (ReadsOrWrites t) := by
  cases t <;> unfold ReadsOrWrites <;> infer_instance

/-- The step creates the executor `x` (a spawn's child) or ends it. -/
def CreatesOrEnds : GlobalStep U E C → U → Prop
  | .spawn _ c _ _ _, x => x = c
  | .terminate a, x => x = a
  | _, _ => False

instance (t : GlobalStep U E C) (x : U) : Decidable (CreatesOrEnds t x) := by
  cases t <;> unfold CreatesOrEnds <;> infer_instance

/-- The domain `D` without the channels `S`. -/
def withoutChannels (D : Domain U E) (S : E → Prop) : Domain U E :=
  ⟨fun e => D.channels e ∧ ¬ S e, D.executors⟩

end Entelia.Execution
