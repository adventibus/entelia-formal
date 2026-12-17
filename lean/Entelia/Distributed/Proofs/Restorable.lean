/-
  Entelia Distributed Execution Model — Proofs: restorable points (`spec/distributed.md`: machine
  transitions, restorable points and the Store's representation: evolution of restorable points, neutrality
  of forget, full history without forget)
-/

import Entelia.Distributed.Proofs.Rights

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-- Restorable points and the Store's representation: `i` is a restorable point of `s`: a position of the
journal that is not forgotten. -/
def Restorable (s : DEMState W X U E C) (i : Nat) : Prop := i ≤ s.k.J.length ∧ ¬ s.forgotten i

/-! ## Neutrality of forget: forget is not an Atomic Execution Model transition -/

/-- Neutrality of forget: `forget` changes neither the Atomic Execution Model state, nor the rights, nor the
issued identities. -/
theorem forget_keeps {s s' : DEMState W X U E C} {i : Nat} (h : DEMStep ℓ M0 s (.forget i) s') :
    s'.k = s.k ∧ s'.right = s.right ∧ s'.issued = s.issued := by
  cases h; exact ⟨rfl, rfl, rfl⟩

/-- Neutrality of forget: `forget` keeps the basis `(η, |J|)`: it is a stutter of the Atomic Execution
Model. -/
theorem forget_keeps_basis {s s' : DEMState W X U E C} {i : Nat} (h : DEMStep ℓ M0 s (.forget i) s') :
    Basis s'.k = Basis s.k := by
  rw [(forget_keeps h).1]

/-! ## Evolution of restorable points: restorable points -/

/-- Forgotten points lie within the journal. -/
def ForgottenWithin (s : DEMState W X U E C) : Prop := ∀ f, s.forgotten f → f ≤ s.k.J.length

theorem commit_length {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {lw : List (LocalStep E C)} (h : DEMStep ℓ M0 s (.commit cre w x n lw) s') :
    s'.k.J.length = s.k.J.length + 1 ∧ s'.forgotten = s.forgotten := by
  cases h with
  | commit _ _ _ _ hc _ => obtain ⟨_, _, _, hJ, _⟩ := hc; rw [hJ]; simp
  | commitEmpty _ _ _ hce => obtain ⟨_, _, _, _, hJ, _⟩ := hce; rw [hJ]; simp

theorem forgottenWithin_step {s s' : DEMState W X U E C} {l : Label W X U E C}
    (h : DEMStep ℓ M0 s l s') (hF : ForgottenWithin s) : ForgottenWithin s' := by
  cases l with
  | commit cre w x n lw =>
    obtain ⟨hlen, hfor⟩ := commit_length h
    intro f hf; rw [hfor] at hf; rw [hlen]; exact Nat.le_succ_of_le (hF f hf)
  | restore i =>
    cases h with
    | restore hr _ =>
      obtain ⟨_, rfl⟩ := hr
      intro f ⟨_, hfi⟩
      show f ≤ (s.k.J.take i).length
      rw [List.length_take]; exact Nat.le_min.2 ⟨Nat.le_of_lt hfi, Nat.le_trans (Nat.le_of_lt hfi) ‹_›⟩
  | forget i =>
    cases h with
    | forget hi => intro f hf; rcases hf with hf | rfl; exact hF f hf; exact hi
  | acquire => cases h; exact hF
  | release => cases h; exact hF
  | revoke => cases h; exact hF

theorem forgottenWithin_of_reachable {s : DEMState W X U E C} (h : DEMReachable ℓ M0 s) : ForgottenWithin s := by
  unfold DEMReachable at h
  suffices hs : ∀ s1 s2 : DEMState W X U E C, (distributed ℓ M0).Steps s1 s2 → ForgottenWithin s1 →
      ForgottenWithin s2 from hs _ _ h (fun _ hf => hf.elim)
  intro s1 s2 hs
  induction hs with
  | refl => exact id
  | step hst _ ih => obtain ⟨_, hst⟩ := hst; exact fun hF => ih (forgottenWithin_step hst hF)

/-- Evolution of restorable points, initial state: only `0` is restorable. -/
theorem restorable_init (i : Nat) : Restorable (distributedInit (W := W) (X := X) M0) i ↔ i = 0 := by
  simp [Restorable, distributedInit, init]

/-- Evolution of restorable points, commit and empty commit: the new position becomes restorable. -/
theorem restorable_commit {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {lw : List (LocalStep E C)} (hF : ForgottenWithin s) (h : DEMStep ℓ M0 s (.commit cre w x n lw) s') (j : Nat) :
    Restorable s' j ↔ Restorable s j ∨ j = s.k.J.length + 1 := by
  obtain ⟨hlen, hfor⟩ := commit_length h
  simp only [Restorable, hlen, hfor]
  constructor
  · rintro ⟨hj, hn⟩
    rcases Nat.lt_or_ge j (s.k.J.length + 1) with hlt | hge
    · exact Or.inl ⟨Nat.le_of_lt_succ hlt, hn⟩
    · exact Or.inr (by omega)
  · rintro (⟨hj, hn⟩ | rfl)
    · exact ⟨Nat.le_succ_of_le hj, hn⟩
    · exact ⟨Nat.le_refl _, fun hf => absurd (hF _ hf) (by omega)⟩

/-- Evolution of restorable points, forget: exactly `i` stops being restorable. -/
theorem restorable_forget {s s' : DEMState W X U E C} {i : Nat} (h : DEMStep ℓ M0 s (.forget i) s') (j : Nat) :
    Restorable s' j ↔ Restorable s j ∧ j ≠ i := by
  cases h
  simp only [Restorable, not_or]
  constructor
  · rintro ⟨hj, hn, hne⟩; exact ⟨⟨hj, hn⟩, hne⟩
  · rintro ⟨⟨hj, hn⟩, hne⟩; exact ⟨hj, hn, hne⟩

/-- Evolution of restorable points, restore: the points up to `i` stay as they were; none above it remains. -/
theorem restorable_restore {s s' : DEMState W X U E C} {i : Nat} (h : DEMStep ℓ M0 s (.restore i) s') (j : Nat) :
    Restorable s' j ↔ Restorable s j ∧ j ≤ i := by
  cases h with
  | restore hr hi0 =>
    obtain ⟨hi, rfl⟩ := hr
    simp only [Restorable, List.length_take, Nat.le_min, not_and]
    constructor
    · rintro ⟨⟨hji, hjJ⟩, hn⟩
      refine ⟨⟨hjJ, fun hf => ?_⟩, hji⟩
      rcases Nat.lt_or_ge j i with hlt | hge
      · exact hn hf hlt
      · have hij : j = i := by omega
        exact hi0 (hij ▸ hf)
    · rintro ⟨⟨hjJ, hn⟩, hji⟩; exact ⟨⟨hji, hjJ⟩, fun hf => absurd hf hn⟩

/-- Evolution of restorable points: restore is enabled only at a restorable point. -/
theorem restore_restorable {s s' : DEMState W X U E C} {i : Nat} (h : DEMStep ℓ M0 s (.restore i) s') :
    Restorable s i := by
  cases h with
  | restore hr hn => exact ⟨hr.1, hn⟩

/-- Evolution of restorable points, acquire, release, revoke: the restorable points are unchanged. -/
theorem restorable_rights {s s' : DEMState W X U E C} {l : Label W X U E C} (h : DEMStep ℓ M0 s l s')
    (hl : (∃ cre w x, l = .acquire cre w x) ∨ (∃ cre w x, l = .release cre w x) ∨ ∃ cre, l = .revoke cre)
    (j : Nat) : Restorable s' j ↔ Restorable s j := by
  rcases hl with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases h <;> exact Iff.rfl

/-! ## Full history without forget: full history is the instance without forget -/

/-- Full history without forget: a transition other than `forget` forgets nothing new. -/
theorem forgotten_step_sub {s s' : DEMState W X U E C} {l : Label W X U E C} (h : DEMStep ℓ M0 s l s')
    (hl : ∀ i, l ≠ .forget i) (f : Nat) (hf : s'.forgotten f) : s.forgotten f := by
  cases h with
  | forget => exact absurd rfl (hl _)
  | restore => exact hf.1
  | acquire => exact hf
  | release => exact hf
  | revoke => exact hf
  | commit => exact hf
  | commitEmpty => exact hf

/-- Full history without forget: along transitions other than `forget` from a state with nothing forgotten,
    nothing is forgotten, so every restore premise of the Distributed Execution Model without forgotten
    points holds. -/
theorem nothing_forgotten_without_forget {s s' : DEMState W X U E C} {l : Label W X U E C}
    (h : DEMStep ℓ M0 s l s') (hl : ∀ i, l ≠ .forget i) (h0 : ∀ f, ¬ s.forgotten f) : ∀ f, ¬ s'.forgotten f :=
  fun f hf => h0 f (forgotten_step_sub h hl f hf)

end Entelia.Distributed
