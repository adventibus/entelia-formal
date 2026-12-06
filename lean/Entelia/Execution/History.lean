/-
  Entelia EM — State, references, identity, replay (`spec/execution.md` E3–E5)

  References are positions in the history. Executor and channel identity are partial maps
  computed by replay along the journal; nothing is stored in private data.
-/

import Entelia.Execution.Execution

namespace Entelia.Execution

open Entelia.Foundation

/-- E4.1: executor references, `gen(a) | at(η, i, n)`. -/
inductive Cre (U : Type) where
  | gen (a : U)
  | alloc (g i n : Nat)
  deriving DecidableEq

/-- E4.1: channel references, `gen(e) | at(η, i, n)`. -/
inductive CRef (E : Type) where
  | gen (e : E)
  | alloc (g i n : Nat)
  deriving DecidableEq

/-- E3: a record `(η_j, cre_j, ε_j)`. E12.3: an empty record (`steps = []`) carries the
    context its Worker processed, `decl = some V̄`; a non-empty record carries `none`. -/
structure Record (U E C : Type) where
  gen : Nat
  cre : Cre U
  steps : List (TStep U E C)
  decl : Option (LocalView E C)

/-- E3: the EM state `k = (M, J, η)`. -/
structure EState (U E C : Type) where
  M : RawState4 U E C
  J : List (Record U E C)
  η : Nat

/-- E4.2: the two identity maps `Id` and `CId`. -/
structure Ids (U E : Type) where
  exec : U → Option (Cre U)
  chan : E → Option (CRef E)

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Point update of a partial map. -/
def upd {α β : Type} [DecidableEq α] (f : α → Option β) (x : α) (v : Option β) : α → Option β :=
  fun y => if y = x then v else f y

/-- E4.2: the identity change of step `n` of record `i`, of generation `g`. -/
def idStep (g i n : Nat) (ι : Ids U E) : TStep U E C → Ids U E
  | .spawn _ c _ e _ => ⟨upd ι.exec c (some (.alloc g i n)), upd ι.chan e (some (.alloc g i n))⟩
  | .dup _ _ _ f _ => ⟨ι.exec, upd ι.chan f (some (.alloc g i n))⟩
  | .redc e => ⟨ι.exec, upd ι.chan e none⟩
  | .rede a => ⟨upd ι.exec a none, ι.chan⟩
  | _ => ι

/-- E4.2: identity changes along the steps of record `i`, from step `n`. -/
def idPath (g i : Nat) : Nat → Ids U E → List (TStep U E C) → Ids U E
  | _, ι, [] => ι
  | n, ι, t :: w => idPath g i (n + 1) (idStep g i n ι t) w

/-- E4.2: identities at genesis. -/
def ids0 (M0 : RawState4 U E C) : Ids U E :=
  ⟨fun a => if a ∈ M0.2.dom then some (.gen a) else none,
   fun e => if e ∈ M0.1.L then some (.gen e) else none⟩

/-- E4.2: identities along records numbered from `i`. -/
def idsFrom (i : Nat) (ι : Ids U E) : List (Record U E C) → Ids U E
  | [] => ι
  | j :: J => idsFrom (i + 1) (idPath j.gen i 1 ι j.steps) J

/-- E4.2: `Id_J` and `CId_J`. Records are numbered from 1, steps from 1. -/
def ids (M0 : RawState4 U E C) (J : List (Record U E C)) : Ids U E :=
  idsFrom 1 (ids0 M0) J

/-- E5: replay from a state. -/
def replayFrom : RawState4 U E C → List (Record U E C) → RawState4 U E C
  | M, [] => M
  | M, j :: J => replayFrom (applyPath M j.steps) J

/-- E5: `Replay(M₀, J)`. -/
def replay (M0 : RawState4 U E C) (J : List (Record U E C)) : RawState4 U E C :=
  replayFrom M0 J

/-- E5: legality of records numbered from `i`, from state `M` with identities `ι`, after
    generation `g`. E12.4: each record is a legal sequence of `n ≥ 0` steps of one live
    actor; for `n = 0` (the empty execution) the actor is live. A record carries a declared
    context exactly when it is empty (E12.3). -/
def LegalFrom (ℓ : C → C → Prop) :
    RawState4 U E C → Ids U E → Nat → Nat → List (Record U E C) → Prop
  | _, _, _, _, [] => True
  | M, ι, i, g, j :: J =>
      g ≤ j.gen ∧ j.decl.isSome = j.steps.isEmpty ∧
      (∃ a, (j.steps ≠ [] ∨ a ∈ M.2.dom) ∧ ExecPath ℓ a M j.steps ∧ ι.exec a = some j.cre) ∧
      LegalFrom ℓ (applyPath M j.steps) (idPath j.gen i 1 ι j.steps) (i + 1) j.gen J

/-- E5: `LegalHistory(J)`. -/
def LegalHistory (ℓ : C → C → Prop) (M0 : RawState4 U E C) (J : List (Record U E C)) : Prop :=
  LegalFrom ℓ M0 (ids0 M0) 1 0 J

end Entelia.Execution
