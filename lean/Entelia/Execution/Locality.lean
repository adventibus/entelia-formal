/-
  Entelia Atomic Execution Model — Locality (`spec/execution.md`: locality of steps)

  A domain names channels and executors; two states agree on it when they have the same owners
  and payloads at the endpoints of its channels and the same private data at its executors. A
  step's footprint is what its legality, actor and effect read; its changes are what it may
  change. Neither is state: both are read from the state before the step.
-/

import Entelia.Execution.Execution

namespace Entelia.Execution

open Entelia.Foundation

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Locality of steps: a domain, a set of channel names and a set of executor names. -/
structure Domain (U E : Type) where
  channels : E → Prop
  executors : U → Prop

namespace Domain

/-- `D ⊆ D'`. -/
def Subset (D D' : Domain U E) : Prop :=
  (∀ e, D.channels e → D'.channels e) ∧ ∀ a, D.executors a → D'.executors a

/-- `D` and `D'` share no name. -/
def Disjoint (D D' : Domain U E) : Prop :=
  (∀ e, D.channels e → ¬ D'.channels e) ∧ ∀ a, D.executors a → ¬ D'.executors a

end Domain

/-- Locality of steps: `M ≈_D M'`: the same owner and payload at every endpoint of a channel of `D`, and the
    same private data at every executor of `D` (live in neither counts as the same). -/
def AgreeOn (D : Domain U E) (M M' : RawState4 U E C) : Prop :=
  (∀ p : Endpoint E, D.channels p.channel → ownerOf M p = ownerOf M' p ∧ payloadOf M p = payloadOf M' p) ∧
  ∀ a, D.executors a → M.2.lookup a = M'.2.lookup a

/-- Locality of steps: `φ(M, t)`, the names the legality, actor and effect of `t` read. `rede(a)` reads that
    `a` owns no endpoint, which concerns every channel. -/
def footprint (M : RawState4 U E C) : GlobalStep U E C → Domain U E
  | .compute a _ => ⟨fun _ => False, fun x => x = a⟩
  | .write p _ _ => ⟨fun x => x = p.channel, fun x => ownerOf M p = some x⟩
  | .read p _ _ => ⟨fun x => x = p.channel, fun x => ownerOf M p.dual = some x⟩
  | .spawn a b _ e _ => ⟨fun x => x = e, fun x => x = a ∨ x = b⟩
  | .duplicate _ _ q f _ => ⟨fun x => x = q.channel ∨ x = f, fun _ => False⟩
  | .transfer p q _ => ⟨fun x => x = p.channel ∨ x = q.channel, fun _ => False⟩
  | .close e => ⟨fun x => x = e, fun _ => False⟩
  | .terminate a => ⟨fun _ => True, fun x => x = a⟩

/-- Locality of steps: `δ(M, t) ⊆ φ(M, t)`, the names `t` may change. -/
def changes (M : RawState4 U E C) : GlobalStep U E C → Domain U E
  | .compute a _ => ⟨fun _ => False, fun x => x = a⟩
  | .write p _ _ => ⟨fun x => x = p.channel, fun x => ownerOf M p = some x⟩
  | .read p _ _ => ⟨fun x => x = p.channel, fun x => ownerOf M p.dual = some x⟩
  | .spawn _ b _ e _ => ⟨fun x => x = e, fun x => x = b⟩
  | .duplicate _ _ _ f _ => ⟨fun x => x = f, fun _ => False⟩
  | .transfer p _ _ => ⟨fun x => x = p.channel, fun _ => False⟩
  | .close e => ⟨fun x => x = e, fun _ => False⟩
  | .terminate a => ⟨fun _ => False, fun x => x = a⟩

end Entelia.Execution
