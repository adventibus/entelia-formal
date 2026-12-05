/-
  Entelia Kernel — State, references, identity, replay (`spec/kernel.md` K3–K5)

  References are positions in the history. Executor and channel identity are partial maps
  computed by replay along the journal; nothing is stored in private data.
-/

import Entelia.Kernel.Execution

namespace Entelia.Kernel

open Entelia.Foundation

/-- K4.1: executor references, `gen(a) | at(η, i, n)`. -/
inductive Cre (U : Type) where
  | gen (a : U)
  | alloc (g i n : Nat)
  deriving DecidableEq

/-- K4.1: channel references, `gen(e) | at(η, i, n)`. -/
inductive CRef (E : Type) where
  | gen (e : E)
  | alloc (g i n : Nat)
  deriving DecidableEq

/-- K3: a record `(η_j, cre_j, ε_j)`. -/
structure Record (U E C : Type) where
  gen : Nat
  cre : Cre U
  steps : List (TStep U E C)

/-- K3: the Kernel state `k = (M, J, η)`. -/
structure KState (U E C : Type) where
  M : RawState4 U E C
  J : List (Record U E C)
  η : Nat

/-- K4.2: the two identity maps `Id` and `CId`. -/
structure Ids (U E : Type) where
  exec : U → Option (Cre U)
  chan : E → Option (CRef E)

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Point update of a partial map. -/
def upd {α β : Type} [DecidableEq α] (f : α → Option β) (x : α) (v : Option β) : α → Option β :=
  fun y => if y = x then v else f y

/-- K4.2: the identity change of step `n` of record `i`, of generation `g`. -/
def idStep (g i n : Nat) (ι : Ids U E) : TStep U E C → Ids U E
  | .spawn _ c _ e _ => ⟨upd ι.exec c (some (.alloc g i n)), upd ι.chan e (some (.alloc g i n))⟩
  | .dup _ _ _ f _ => ⟨ι.exec, upd ι.chan f (some (.alloc g i n))⟩
  | .redc e => ⟨ι.exec, upd ι.chan e none⟩
  | .rede a => ⟨upd ι.exec a none, ι.chan⟩
  | _ => ι

/-- K4.2: identity changes along the steps of record `i`, from step `n`. -/
def idPath (g i : Nat) : Nat → Ids U E → List (TStep U E C) → Ids U E
  | _, ι, [] => ι
  | n, ι, t :: w => idPath g i (n + 1) (idStep g i n ι t) w

/-- K4.2: identities at genesis. -/
def ids0 (M0 : RawState4 U E C) : Ids U E :=
  ⟨fun a => if a ∈ M0.2.dom then some (.gen a) else none,
   fun e => if e ∈ M0.1.L then some (.gen e) else none⟩

/-- K4.2: identities along records numbered from `i`. -/
def idsFrom (i : Nat) (ι : Ids U E) : List (Record U E C) → Ids U E
  | [] => ι
  | j :: J => idsFrom (i + 1) (idPath j.gen i 1 ι j.steps) J

/-- K4.2: `Id_J` and `CId_J`. Records are numbered from 1, steps from 1. -/
def ids (M0 : RawState4 U E C) (J : List (Record U E C)) : Ids U E :=
  idsFrom 1 (ids0 M0) J

/-- K4.2: `Live(k, cre) = a`. -/
def Live (M0 : RawState4 U E C) (k : KState U E C) (cre : Cre U) (a : U) : Prop :=
  (ids M0 k.J).exec a = some cre

/-- K4.2: `Chan(k, r) = e`. -/
def Chan (M0 : RawState4 U E C) (k : KState U E C) (r : CRef E) (e : E) : Prop :=
  (ids M0 k.J).chan e = some r

/-- Whether reference `cre` was allocated by record `i`. -/
def allocatedBy : Cre U → Nat → Bool
  | .alloc _ i _, i' => i == i'
  | .gen _, _ => false

/-- K4.2: `H(J, cre)`, the indices of the records of `cre` or that allocated it. -/
def history (J : List (Record U E C)) (cre : Cre U) : List Nat :=
  ((List.range J.length).map (· + 1)).filter fun i =>
    match J[i - 1]? with
    | some j => decide (j.cre = cre) || allocatedBy cre i
    | none => false

/-- K5: replay from a state. -/
def replayFrom : RawState4 U E C → List (Record U E C) → RawState4 U E C
  | M, [] => M
  | M, j :: J => replayFrom (applyPath M j.steps) J

/-- K5: `Replay(M₀, J)`. -/
def replay (M0 : RawState4 U E C) (J : List (Record U E C)) : RawState4 U E C :=
  replayFrom M0 J

/-- K5: legality of records numbered from `i`, from state `M` with identities `ι`, after
    generation `g`. -/
def LegalFrom (ℓ : C → C → Prop) :
    RawState4 U E C → Ids U E → Nat → Nat → List (Record U E C) → Prop
  | _, _, _, _, [] => True
  | M, ι, i, g, j :: J =>
      g ≤ j.gen ∧
      (∃ a, Exec ℓ M a j.steps (applyPath M j.steps) ∧ ι.exec a = some j.cre) ∧
      LegalFrom ℓ (applyPath M j.steps) (idPath j.gen i 1 ι j.steps) (i + 1) j.gen J

/-- K5: `LegalHistory(J)`. -/
def LegalHistory (ℓ : C → C → Prop) (M0 : RawState4 U E C) (J : List (Record U E C)) : Prop :=
  LegalFrom ℓ M0 (ids0 M0) 1 0 J

end Entelia.Kernel
