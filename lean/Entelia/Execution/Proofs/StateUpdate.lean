/-
  Entelia Atomic Execution Model — Proofs: the effect of one global step (stage step lemmas)

  `ownerOf`, `payloadOf`, `L` and private data after each structural update.
-/

import Entelia.Execution.Execution

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

section Shared

variable (g : SharedState U E C) (m : FinMap U C)

theorem ownerOf_updatePayload (q : LiveEndpoint g.L) (c : C) (p : Endpoint E) :
    ownerOf (g.updatePayload q c, m) p = ownerOf (g, m) p := rfl

theorem payloadOf_updatePayload (q : LiveEndpoint g.L) (c : C) (p : Endpoint E) :
    payloadOf (g.updatePayload q c, m) p = if p = q.val then some c else payloadOf (g, m) p := by
  unfold payloadOf
  by_cases hp : p.channel ∈ g.L
  · simp only [SharedState.updatePayload, hp, ↓reduceDIte]
    by_cases h : p = q.val
    · subst h; simp
    · have : (⟨p, hp⟩ : LiveEndpoint g.L) ≠ q := fun h' => h (by rw [← h'])
      simp [h, this]
  · have : p ≠ q.val := fun h => hp (h ▸ q.property)
    simp only [SharedState.updatePayload, hp, ↓reduceDIte, this, ite_false]

theorem ownerOf_reassign (q : LiveEndpoint g.L) (b : U) (p : Endpoint E) :
    ownerOf (g.reassign q b, m) p = if p = q.val then some b else ownerOf (g, m) p := by
  unfold ownerOf
  by_cases hp : p.channel ∈ g.L
  · simp only [SharedState.reassign, hp, ↓reduceDIte]
    by_cases h : p = q.val
    · subst h; simp
    · have : (⟨p, hp⟩ : LiveEndpoint g.L) ≠ q := fun h' => h (by rw [← h'])
      simp [h, this]
  · have : p ≠ q.val := fun h => hp (h ▸ q.property)
    simp only [SharedState.reassign, hp, ↓reduceDIte, this, ite_false]

theorem payloadOf_reassign (q : LiveEndpoint g.L) (b : U) (p : Endpoint E) :
    payloadOf (g.reassign q b, m) p = payloadOf (g, m) p := rfl

/-- The owner of the sign `s` end of a new channel oriented by `σ` between `a` and `b`. -/
def newOwner (σ : Sign) (a b : U) (s : Sign) : U :=
  match σ, s with
  | .pos, .pos => a
  | .pos, .neg => b
  | .neg, .pos => b
  | .neg, .neg => a

theorem mem_addChannelOrient (σ : Sign) (e : E) (a b : U) (x : E) :
    x ∈ (g.addChannelOrient σ e a b).L ↔ x = e ∨ x ∈ g.L := by
  cases σ <;> simp [SharedState.addChannelOrient, SharedState.addChannel]

theorem ownerOf_addChannelOrient (σ : Sign) (e : E) (a b : U) (p : Endpoint E) :
    ownerOf ((g.addChannelOrient σ e a b : SharedState U E C), m) p =
      if p.channel ∈ g.L then ownerOf (g, m) p
      else if p.channel = e then some (newOwner σ a b p.sign) else none := by
  unfold ownerOf
  by_cases hp : p.channel ∈ g.L
  · have hp' : p.channel ∈ (g.addChannelOrient σ e a b).L :=
      (mem_addChannelOrient g σ e a b _).2 (Or.inr hp)
    cases σ <;> simp [SharedState.addChannelOrient, SharedState.addChannel, hp] at hp' ⊢
  · by_cases he : p.channel = e
    · have hp' : p.channel ∈ (g.addChannelOrient σ e a b).L :=
        (mem_addChannelOrient g σ e a b _).2 (Or.inl he)
      obtain ⟨c, s⟩ := p
      cases σ <;> cases s <;>
        simp [SharedState.addChannelOrient, SharedState.addChannel, hp, newOwner] at hp' ⊢
    · have hp' : p.channel ∉ (g.addChannelOrient σ e a b).L := fun h =>
        ((mem_addChannelOrient g σ e a b _).1 h).elim he hp
      simp [hp, he, hp']

theorem payloadOf_addChannelOrient (σ : Sign) (e : E) (a b : U) (p : Endpoint E) :
    payloadOf ((g.addChannelOrient σ e a b : SharedState U E C), m) p =
      if p.channel ∈ g.L then payloadOf (g, m) p
      else if p.channel = e then some 0 else none := by
  unfold payloadOf
  by_cases hp : p.channel ∈ g.L
  · have hp' : p.channel ∈ (g.addChannelOrient σ e a b).L :=
      (mem_addChannelOrient g σ e a b _).2 (Or.inr hp)
    cases σ <;> simp [SharedState.addChannelOrient, SharedState.addChannel, hp] at hp' ⊢
  · by_cases he : p.channel = e
    · have hp' : p.channel ∈ (g.addChannelOrient σ e a b).L :=
        (mem_addChannelOrient g σ e a b _).2 (Or.inl he)
      cases σ <;> simp [SharedState.addChannelOrient, SharedState.addChannel, hp] at hp' ⊢
    · have hp' : p.channel ∉ (g.addChannelOrient σ e a b).L := fun h =>
        ((mem_addChannelOrient g σ e a b _).1 h).elim he hp
      simp [hp, he, hp']

theorem ownerOf_removeChannel (e : E) (p : Endpoint E) :
    ownerOf ((g.removeChannel e : SharedState U E C), m) p =
      if p.channel = e then none else ownerOf (g, m) p := by
  unfold ownerOf
  by_cases he : p.channel = e
  · simp [SharedState.removeChannel, he]
  · by_cases hp : p.channel ∈ g.L
    · have hp' : p.channel ∈ (g.removeChannel e).L := by
        simp [SharedState.removeChannel, he, hp]
      simp [SharedState.removeChannel, he, hp]
    · simp [SharedState.removeChannel, he, hp]

theorem payloadOf_removeChannel (e : E) (p : Endpoint E) :
    payloadOf ((g.removeChannel e : SharedState U E C), m) p =
      if p.channel = e then none else payloadOf (g, m) p := by
  unfold payloadOf
  by_cases he : p.channel = e
  · simp [SharedState.removeChannel, he]
  · by_cases hp : p.channel ∈ g.L
    · simp [SharedState.removeChannel, he, hp]
    · simp [SharedState.removeChannel, he, hp]

theorem ownerOf_data (g : SharedState U E C) (m m' : FinMap U C) (p : Endpoint E) :
    ownerOf (g, m') p = ownerOf (g, m) p := rfl

theorem payloadOf_data (g : SharedState U E C) (m m' : FinMap U C) (p : Endpoint E) :
    payloadOf (g, m') p = payloadOf (g, m) p := rfl

end Shared

theorem ownerOf_isSome {M : RawState4 U E C} {p : Endpoint E} :
    (ownerOf M p).isSome = true ↔ p.channel ∈ M.1.L := by
  unfold ownerOf; by_cases h : p.channel ∈ M.1.L <;> simp [h]

theorem payloadOf_isSome {M : RawState4 U E C} {p : Endpoint E} :
    (payloadOf M p).isSome = true ↔ p.channel ∈ M.1.L := by
  unfold payloadOf; by_cases h : p.channel ∈ M.1.L <;> simp [h]

theorem ownerOf_eq_some {M : RawState4 U E C} {p : Endpoint E} {a : U} :
    ownerOf M p = some a ↔ ∃ hp : p.channel ∈ M.1.L, M.1.o ⟨p, hp⟩ = a := by
  unfold ownerOf; by_cases h : p.channel ∈ M.1.L <;> simp [h]

theorem payloadOf_eq_some {M : RawState4 U E C} {p : Endpoint E} {c : C} :
    payloadOf M p = some c ↔ ∃ hp : p.channel ∈ M.1.L, M.1.h ⟨p, hp⟩ = c := by
  unfold payloadOf; by_cases h : p.channel ∈ M.1.L <;> simp [h]

end Entelia.Execution
