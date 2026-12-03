/-
  Entelia Engine — input preservation (E-T11)
  Source: `spec/engine.md` E8.2; `spec/kernel.md` K1.7.

  A Kernel commit applies its witness path to the state. A channel live after the path was live
  before or is named by a step of the path (`mem_path_back`); an endpoint on a channel no step
  names keeps its payload (`frame_path`). So every commit the Runtime projects to leaves the
  payload of each endpoint its witness does not mention (`commit_payload`). On an endpoint the
  witness reads once, `read p u v`, the Kernel's read rule takes `v` from the payload `u + v` at
  commit time and leaves `u` (`commit_read`): the commit removes exactly its selection, and rows
  that arrived while the computation ran stay (`e_T11`).
-/

import Entelia.Engine.Refine

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

section Kernel
variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- A channel live after one step was live before, or the step names it. -/
theorem mem_step_back {M : RawState4 U E C} {t : TStep U E C} {e : E} (he : e ∈ (apply M t).1.L) :
    e ∈ M.1.L ∨ e ∈ TStep.chans t := by
  cases t with
  | comp => exact .inl he
  | write p d v =>
    by_cases hp : p.chan ∈ M.1.L
    · rw [apply_write hp] at he; exact .inl he
    · simp only [apply, hp, ↓reduceDIte] at he; exact .inl he
  | read p u v =>
    by_cases hp : p.chan ∈ M.1.L
    · simp only [apply, hp, ↓reduceDIte] at he
      split at he
      · exact .inl he
      · exact .inl he
    · simp only [apply, hp, ↓reduceDIte] at he; exact .inl he
  | spawn a b v f σ =>
    change e ∈ (M.1.addChannelOrient σ f a b).L at he
    rw [addChannelOrient_L] at he
    rcases FinSet.mem_insert.mp he with rfl | h
    · exact .inr (by simp [TStep.chans])
    · exact .inl h
  | dup a b q f σ =>
    change e ∈ (M.1.addChannelOrient σ f a b).L at he
    rw [addChannelOrient_L] at he
    rcases FinSet.mem_insert.mp he with rfl | h
    · exact .inr (by simp [TStep.chans])
    · exact .inl h
  | xfer p q b =>
    by_cases hp : p.chan ∈ M.1.L
    · rw [apply_xfer hp] at he; exact .inl he
    · simp only [apply, hp, ↓reduceDIte] at he; exact .inl he
  | redc f => exact .inl (FinSet.mem_of_mem_erase he)
  | rede => exact .inl he

/-- A channel live after a path was live before, or a step of the path names it. -/
theorem mem_path_back {e : E} : ∀ (w : List (TStep U E C)) (M : RawState4 U E C),
    e ∈ (applyPath M w).1.L → e ∈ M.1.L ∨ e ∈ w.flatMap TStep.chans
  | [], _, he => .inl he
  | t :: w, M, he => by
    rcases mem_path_back w (apply M t) he with h | h
    · rcases mem_step_back h with h | h
      · exact .inl h
      · exact .inr (List.mem_flatMap.mpr ⟨t, List.mem_cons_self .., h⟩)
    · obtain ⟨t', ht', h⟩ := List.mem_flatMap.mp h
      exact .inr (List.mem_flatMap.mpr ⟨t', List.mem_cons_of_mem _ ht', h⟩)

end Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-- A Kernel commit leaves the payload of every endpoint its witness does not mention. -/
theorem commit_payload {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat}
    {k k' : KState Id Id (Bag Sid Auth) Sid Auth Nat} (hc : Commit K k k') :
    ∀ rec ∈ k'.J.drop k.J.length, ∀ (p : Ref Id) v,
      p.chan ∉ rec.w.flatMap TStep.chans → (Payload k.M p v ↔ Payload k'.M p v) := by
  obtain ⟨rp, hc⟩ := hc
  cases hc with
  | @mk a d w γ _ _ _ hL _ =>
    intro rec hrec p v hp
    simp only [List.drop_left', List.mem_singleton] at hrec
    subst hrec
    have hns : ∀ t ∈ w, p.chan ∉ TStep.chans t :=
      fun t ht hm => hp (List.mem_flatMap.mpr ⟨t, ht, hm⟩)
    have hr : ∀ t ∈ w, t ≠ .redc p.chan := fun t ht h => hns t ht (by subst h; simp [TStep.chans])
    have hx : ∀ q b, TStep.xfer p q b ∉ w := fun q b h => hns _ h (by simp [TStep.chans])
    have hwr : ∀ d v, TStep.write p d v ∉ w := fun d v h => hns _ h (by simp [TStep.chans])
    have hrd : ∀ u v, TStep.read p u v ∉ w := fun u v h => hns _ h (by simp [TStep.chans])
    constructor
    · intro ⟨h0, hv⟩
      obtain ⟨h0', -, hh⟩ := frame_path w k.M hL h0 hr hx
      exact ⟨h0', by rw [hh hwr hrd]; exact hv⟩
    · intro ⟨h0', hv⟩
      have h0 : p.chan ∈ k.M.1.L := by
        rcases mem_path_back w k.M h0' with h | h
        · exact h
        · exact absurd h hp
      obtain ⟨h1, -, hh⟩ := frame_path w k.M hL h0 hr hx
      exact ⟨h0, by rw [← hh hwr hrd]; exact hv⟩

/-- A Kernel commit that reads endpoint `p` once, `read p u v`, with no other step naming its
    channel, finds `u + v` there and leaves exactly `u`. -/
theorem commit_read {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat}
    {k k' : KState Id Id (Bag Sid Auth) Sid Auth Nat} (hc : Commit K k k') :
    ∀ rec ∈ k'.J.drop k.J.length, ∀ w₁ w₂ (p : Ref Id) u v, rec.w = w₁ ++ TStep.read p u v :: w₂ →
      p.chan ∉ (w₁ ++ w₂).flatMap TStep.chans → Payload k.M p (u + v) ∧ Payload k'.M p u := by
  obtain ⟨rp, hc⟩ := hc
  cases hc with
  | @mk a d w γ _ _ _ hL _ =>
    intro rec hrec w₁ w₂ p u v hw hp
    simp only [List.drop_left', List.mem_singleton] at hrec
    subst hrec
    simp only at hw
    subst hw
    have hns : ∀ t ∈ w₁ ++ w₂, p.chan ∉ TStep.chans t :=
      fun t ht hm => hp (List.mem_flatMap.mpr ⟨t, ht, hm⟩)
    have h₁ : ∀ t ∈ w₁, p.chan ∉ TStep.chans t := fun t ht => hns t (List.mem_append_left _ ht)
    have h₂ : ∀ t ∈ w₂, p.chan ∉ TStep.chans t := fun t ht => hns t (List.mem_append_right _ ht)
    have hr : ∀ w' : List (TStep Id Id (Bag Sid Auth)), (∀ t ∈ w', p.chan ∉ TStep.chans t) →
        ∀ t ∈ w', t ≠ .redc p.chan := fun w' h t ht he => h t ht (by subst he; simp [TStep.chans])
    have hx : ∀ w' : List (TStep Id Id (Bag Sid Auth)), (∀ t ∈ w', p.chan ∉ TStep.chans t) →
        ∀ q b, TStep.xfer p q b ∉ w' := fun w' h q b hm => h _ hm (by simp [TStep.chans])
    have hwr : ∀ w' : List (TStep Id Id (Bag Sid Auth)), (∀ t ∈ w', p.chan ∉ TStep.chans t) →
        ∀ d v, TStep.write p d v ∉ w' := fun w' h d v hm => h _ hm (by simp [TStep.chans])
    have hrd : ∀ w' : List (TStep Id Id (Bag Sid Auth)), (∀ t ∈ w', p.chan ∉ TStep.chans t) →
        ∀ u v, TStep.read p u v ∉ w' := fun w' h u v hm => h _ hm (by simp [TStep.chans])
    obtain ⟨hL₁, hL₂⟩ := legalPath_split hL
    obtain ⟨⟨hp1, hh1, d₀, hd₀⟩, hL₃⟩ := hL₂
    -- before: the payload at commit time is `u + v`
    have hp0 : p.chan ∈ k.M.1.L := by
      rcases mem_path_back w₁ k.M hp1 with h | h
      · exact h
      · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp h; exact absurd hm (h₁ t ht)
    obtain ⟨hpa, -, hha⟩ := frame_path w₁ k.M hL₁ hp0 (hr _ h₁) (hx _ h₁)
    refine ⟨⟨hp0, ?_⟩, ?_⟩
    · rw [← hha (hwr _ h₁) (hrd _ h₁)]; exact hh1
    -- after: the read leaves `u`, and nothing after it touches `p`
    show Payload (applyPath k.M (w₁ ++ TStep.read p u v :: w₂)) p u
    rw [applyPath_append]
    show Payload (applyPath (apply (applyPath k.M w₁) (TStep.read p u v)) w₂) p u
    have hM₂ : (apply (applyPath k.M w₁) (TStep.read p u v)).1 =
        (applyPath k.M w₁).1.updatePayload ⟨p, hp1⟩ u := by
      simp only [apply, hp1, ↓reduceDIte, hd₀]
    have hp2 : p.chan ∈ (apply (applyPath k.M w₁) (TStep.read p u v)).1.L := by
      rw [hM₂]; exact hp1
    have hh2 : (apply (applyPath k.M w₁) (TStep.read p u v)).1.h ⟨p, hp2⟩ = u := by
      have : ∀ (g : SharedState Id Id (Bag Sid Auth)) (hg : p.chan ∈ g.L) (hq : p.chan ∈ (g.updatePayload ⟨p, hg⟩ u).L),
          (g.updatePayload ⟨p, hg⟩ u).h ⟨p, hq⟩ = u := by
        intro g hg hq; simp [SharedState.updatePayload]
      revert hp2; rw [hM₂]; intro hp2; exact this _ hp1 hp2
    obtain ⟨hp3, -, hh3⟩ := frame_path w₂ _ hL₃ hp2 (hr _ h₂) (hx _ h₂)
    exact ⟨hp3, by rw [hh3 (hwr _ h₂) (hrd _ h₂)]; exact hh2⟩

/-- E-T11: input preservation. -/
theorem e_T11 (KP : KParams Sid Auth) (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
    (U : UId → RMachine Sid Auth WId UId) (cacheOK : Store Sid Auth WId UId → Prop)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : E_T11 KP C W U cacheOK adm := by
  intro _ _ d d' k k' _ _ _ _ hc rec hrec
  exact ⟨commit_payload hc rec hrec, commit_read hc rec hrec⟩

end Entelia.Engine
