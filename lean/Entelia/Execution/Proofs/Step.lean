/-
  Entelia Atomic Execution Model — Proofs: one legal step of actor `a` (stage step lemmas)
-/

import Entelia.Execution.Proofs.StateUpdate

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Private data of every executor other than the actor are unchanged. -/
theorem step_lookup_other {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {a c : U}
    (hl : LegalStep ℓ M t) (ha : actor M t = some a) (hc : c ≠ a) (hcd : c ∈ M.2.dom) :
    (apply M t).2.lookup c = M.2.lookup c := by
  obtain ⟨g, m⟩ := M
  cases t with
  | compute b d' =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    simp [apply, hc]
  | write p d v =>
    obtain ⟨hp, _⟩ := hl
    obtain ⟨_, ho⟩ := ownerOf_eq_some.1 ha
    simp only [apply, hp, ↓reduceDIte, FinMap.lookup_insert]
    simp at ho; rw [ho]; simp [hc]
  | read p u v =>
    obtain ⟨hp, _, d, hd⟩ := hl
    obtain ⟨_, ho⟩ := ownerOf_eq_some.1 ha
    have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint g.L))) = some d := hd
    simp only [apply, hp, ↓reduceDIte, hd', FinMap.lookup_insert]
    have : g.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint g.L)) = a := ho
    rw [this]; simp [hc]
  | spawn b b' v e σ =>
    obtain ⟨_, _, hb', _⟩ := hl
    have : c ≠ b' := fun h => hb' (h ▸ hcd)
    simp [apply, this]
  | duplicate => rfl
  | transfer p q b =>
    simp only [apply]; split <;> rfl
  | close e => rfl
  | terminate b =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    simp [apply, hc]

/-- An executor that appears was spawned by the step. -/
theorem step_dom_new {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {a c : U}
    (hl : LegalStep ℓ M t) (ha : actor M t = some a)
    (h' : c ∈ (apply M t).2.dom) (h : c ∉ M.2.dom) : ∃ v e σ, t = .spawn a c v e σ := by
  rw [FinMap.mem_dom] at h'
  rw [FinMap.mem_dom, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨g, m⟩ := M
  cases t with
  | compute b d' =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    obtain ⟨d, hd, _⟩ := hl
    have : c ≠ b := fun hcb => by subst hcb; simp_all
    simp_all [apply]
  | write p d v =>
    obtain ⟨hp, hd⟩ := hl
    have : c ≠ g.o ⟨p, hp⟩ := fun hcb => by subst hcb; simp_all
    simp_all [apply]
  | read p u v =>
    obtain ⟨hp, _, d, hd⟩ := hl
    have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint g.L))) = some d := hd
    have : c ≠ g.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint g.L)) := fun hcb => by
      rw [← hcb] at hd'; simp_all
    simp only [apply, hp, ↓reduceDIte, hd', FinMap.lookup_insert, this, ite_false] at h'
    simp_all
  | spawn b b' v e σ =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    by_cases hcb : c = b'
    · subst hcb; exact ⟨v, e, σ, rfl⟩
    · simp_all [apply]
  | duplicate => simp_all [apply]
  | transfer p q b =>
    simp only [apply] at h'; split at h' <;> simp_all
  | close e => simp_all [apply]
  | terminate b => simp_all [apply]

/-- Only the actor is removed, by `terminate`. -/
theorem step_dom_removed {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {a c : U}
    (hl : LegalStep ℓ M t) (ha : actor M t = some a)
    (h : c ∈ M.2.dom) (h' : c ∉ (apply M t).2.dom) : t = .terminate a ∧ c = a := by
  rw [FinMap.mem_dom] at h
  rw [FinMap.mem_dom, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h'
  obtain ⟨g, m⟩ := M
  cases t with
  | compute b d' => simp_all [apply]; split at h' <;> simp_all
  | write p d v =>
    obtain ⟨hp, _⟩ := hl
    simp only [apply, hp, ↓reduceDIte, FinMap.lookup_insert] at h'
    split at h' <;> simp_all
  | read p u v =>
    obtain ⟨hp, _, d, hd⟩ := hl
    have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint g.L))) = some d := hd
    simp only [apply, hp, ↓reduceDIte, hd', FinMap.lookup_insert] at h'
    split at h' <;> simp_all
  | spawn => simp only [apply, FinMap.lookup_insert] at h'; split at h' <;> simp_all
  | duplicate => simp_all [apply]
  | transfer p q b =>
    simp only [apply] at h'; split at h' <;> simp_all
  | close e => simp_all [apply]
  | terminate b =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    simp only [apply, FinMap.lookup_erase] at h'
    split at h'
    · exact ⟨rfl, by assumption⟩
    · simp_all

/-- Live channels after a step. -/
theorem mem_L_apply (M : RawState4 U E C) (t : GlobalStep U E C) (x : E) :
    x ∈ (apply M t).1.L ↔
      match t with
      | .spawn _ _ _ e _ => x = e ∨ x ∈ M.1.L
      | .duplicate _ _ _ f _ => x = f ∨ x ∈ M.1.L
      | .close e => x ≠ e ∧ x ∈ M.1.L
      | _ => x ∈ M.1.L := by
  obtain ⟨g, m⟩ := M
  cases t with
  | compute => rfl
  | write p d v => simp only [apply]; split <;> rfl
  | read p u v =>
    simp only [apply]; split
    · split <;> rfl
    · rfl
  | spawn => exact mem_addChannelOrient g _ _ _ _ x
  | duplicate => exact mem_addChannelOrient g _ _ _ _ x
  | transfer => simp only [apply]; split <;> rfl
  | close e => simp [apply, SharedState.removeChannel]
  | terminate => rfl

/-- A channel that disappears was closed by the step, and the actor owned both its ends. -/
theorem step_L_removed {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {a : U}
    {e : E} (hl : LegalStep ℓ M t) (ha : actor M t = some a)
    (h : e ∈ M.1.L) (h' : e ∉ (apply M t).1.L) :
    t = .close e ∧ ownerOf M ⟨e, .pos⟩ = some a ∧ ownerOf M ⟨e, .neg⟩ = some a := by
  have hm := mem_L_apply M t e
  cases t with
  | close e' =>
    have hee : e = e' := Decidable.byContradiction fun hne => h' (hm.2 ⟨hne, h⟩)
    subst hee
    obtain ⟨he, ho, _, _⟩ := hl
    refine ⟨rfl, ha, ?_⟩
    simp only [actor] at ha
    rw [ownerOf_eq_some] at ha ⊢
    obtain ⟨_, ha⟩ := ha
    exact ⟨he, ho ▸ ha⟩
  | spawn => exact absurd (hm.2 (Or.inr h)) h'
  | duplicate => exact absurd (hm.2 (Or.inr h)) h'
  | compute => exact absurd (hm.2 h) h'
  | write => exact absurd (hm.2 h) h'
  | read => exact absurd (hm.2 h) h'
  | transfer => exact absurd (hm.2 h) h'
  | terminate => exact absurd (hm.2 h) h'

/-- A channel that appears was allocated by the step. -/
theorem step_L_added {M : RawState4 U E C} {t : GlobalStep U E C} {e : E}
    (h : e ∉ M.1.L) (h' : e ∈ (apply M t).1.L) :
    (∃ a c v σ, t = .spawn a c v e σ) ∨ (∃ a c q σ, t = .duplicate a c q e σ) := by
  have hm := (mem_L_apply M t e).1 h'
  cases t with
  | spawn a c v e' σ =>
    rcases hm with hm | hm
    · subst hm; exact Or.inl ⟨a, c, v, σ, rfl⟩
    · exact absurd hm h
  | duplicate a c q f σ =>
    rcases hm with hm | hm
    · subst hm; exact Or.inr ⟨a, c, q, σ, rfl⟩
    · exact absurd hm h
  | close => exact absurd hm.2 h
  | compute => exact absurd hm h
  | write => exact absurd hm h
  | read => exact absurd hm h
  | transfer => exact absurd hm h
  | terminate => exact absurd hm h

theorem newOwner_cases (σ : Sign) (a b : U) (s : Sign) : newOwner σ a b s = a ∨ newOwner σ a b s = b := by
  cases σ <;> cases s <;> simp [newOwner]

/-- The two ends of a closable channel have the actor as owner. -/
theorem close_owner {ℓ : C → C → Prop} {M : RawState4 U E C} {e : E} {a : U}
    (hl : LegalStep ℓ M (.close e)) (ha : actor M (.close e) = some a) (p : Endpoint E) (hp : p.channel = e) :
    ownerOf M p = some a := by
  obtain ⟨he, ho, _, _⟩ := hl
  simp only [actor] at ha
  obtain ⟨c, s⟩ := p
  simp only at hp; subst hp
  rw [ownerOf_eq_some] at ha ⊢
  obtain ⟨_, ha⟩ := ha
  cases s
  · exact ⟨he, ha⟩
  · exact ⟨he, ho ▸ ha⟩

/-- An endpoint of another executor stays with it. -/
theorem step_owner_keep {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {a c : U}
    {p : Endpoint E} (hl : LegalStep ℓ M t) (ha : actor M t = some a) (hc : c ≠ a)
    (hp : ownerOf M p = some c) : ownerOf (apply M t) p = some c := by
  have hL : p.channel ∈ M.1.L := ownerOf_isSome.1 (by rw [hp]; rfl)
  obtain ⟨g, m⟩ := M
  cases t with
  | compute => exact hp
  | write p' d v =>
    obtain ⟨hp', _⟩ := hl
    simp only [apply, hp', ↓reduceDIte]; exact hp
  | read p' u v =>
    obtain ⟨hp', _, d, hd⟩ := hl
    have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨p', hp'⟩ : LiveEndpoint g.L))) = some d := hd
    simp only [apply, hp', ↓reduceDIte, hd']; exact hp
  | spawn =>
    simp only [apply]; rw [ownerOf_addChannelOrient]; simp only at hL; simp [hL]; exact hp
  | duplicate =>
    simp only [apply]; rw [ownerOf_addChannelOrient]; simp only at hL; simp [hL]; exact hp
  | transfer p' q b =>
    obtain ⟨hp', _, _⟩ := hl
    simp only [apply, hp', ↓reduceDIte]; rw [ownerOf_reassign]
    have : p ≠ p' := fun h => by subst h; simp only [actor] at ha; rw [ha] at hp; simp at hp; exact hc hp.symm
    simp [this]; exact hp
  | close e =>
    simp only [apply]; rw [ownerOf_removeChannel]
    have : p.channel ≠ e := fun h => by
      rw [close_owner hl ha p h] at hp; simp at hp; exact hc hp.symm
    simp [this]; exact hp
  | terminate => exact hp

/-- Another executor gains an endpoint only from a new channel with it, or by a transfer. -/
theorem step_owner_gain {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {a c : U}
    {p : Endpoint E} (hl : LegalStep ℓ M t) (ha : actor M t = some a) (hc : c ≠ a)
    (h' : ownerOf (apply M t) p = some c) (h : ownerOf M p ≠ some c) :
    (∃ v σ, t = .spawn a c v p.channel σ) ∨ (∃ q σ, t = .duplicate a c q p.channel σ) ∨
      (∃ q, t = .transfer p q c) := by
  obtain ⟨g, m⟩ := M
  cases t with
  | compute => exact absurd h' h
  | write p' d v =>
    obtain ⟨hp', _⟩ := hl
    simp only [apply, hp', ↓reduceDIte] at h'; exact absurd h' h
  | read p' u v =>
    obtain ⟨hp', _, d, hd⟩ := hl
    have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨p', hp'⟩ : LiveEndpoint g.L))) = some d := hd
    simp only [apply, hp', ↓reduceDIte, hd'] at h'; exact absurd h' h
  | spawn a' b v e σ =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    simp only [apply] at h'; rw [ownerOf_addChannelOrient] at h'
    split at h'
    · exact absurd h' h
    · split at h'
      · next he =>
        simp only [Option.some.injEq] at h'
        rcases newOwner_cases σ a' b p.sign with ho | ho
        · rw [ho] at h'; exact absurd h'.symm hc
        · rw [ho] at h'; subst h'; subst he; exact Or.inl ⟨v, σ, rfl⟩
      · simp at h'
  | duplicate a' b q f σ =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    simp only [apply] at h'; rw [ownerOf_addChannelOrient] at h'
    split at h'
    · exact absurd h' h
    · split at h'
      · next he =>
        simp only [Option.some.injEq] at h'
        rcases newOwner_cases σ a' b p.sign with ho | ho
        · rw [ho] at h'; exact absurd h'.symm hc
        · rw [ho] at h'; subst h'; subst he; exact Or.inr (Or.inl ⟨q, σ, rfl⟩)
      · simp at h'
  | transfer p' q b =>
    obtain ⟨hp', _, _⟩ := hl
    simp only [apply, hp', ↓reduceDIte] at h'; rw [ownerOf_reassign] at h'
    split at h'
    · next he => simp only [Option.some.injEq] at h'; subst h'; subst he; exact Or.inr (Or.inr ⟨q, rfl⟩)
    · exact absurd h' h
  | close e =>
    simp only [apply] at h'; rw [ownerOf_removeChannel] at h'
    split at h'
    · simp at h'
    · exact absurd h' h
  | terminate => exact absurd h' h

/-- The incoming payload of another executor's endpoint only grows. -/
theorem step_payload_grow {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {a c : U}
    {p : Endpoint E} {u : C} (hl : LegalStep ℓ M t) (ha : actor M t = some a) (hc : c ≠ a)
    (hp : ownerOf M p = some c) (hu : payloadOf M p.dual = some u) :
    ∃ x, payloadOf (apply M t) p.dual = some (u + x) := by
  have hL : p.channel ∈ M.1.L := ownerOf_isSome.1 (by rw [hp]; rfl)
  obtain ⟨g, m⟩ := M
  cases t with
  | compute => exact ⟨0, by simp [apply]; exact hu⟩
  | write p' d v =>
    obtain ⟨hp', _⟩ := hl
    simp only [apply, hp', ↓reduceDIte]; rw [payloadOf_updatePayload]
    split
    · next he =>
      refine ⟨v, ?_⟩
      have : payloadOf (g, m) p' = some (g.h ⟨p', hp'⟩) := by simp [payloadOf, hp']
      rw [he] at hu; rw [hu] at this; simp at this; rw [this]
    · exact ⟨0, by simp; exact (payloadOf_data g m _ _).trans hu⟩
  | read p' u' v =>
    obtain ⟨hp', _, d, hd⟩ := hl
    have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨p', hp'⟩ : LiveEndpoint g.L))) = some d := hd
    simp only [apply, hp', ↓reduceDIte, hd']; rw [payloadOf_updatePayload]
    split
    · next he =>
      exfalso
      have hpe : p = p'.dual := by rw [← Endpoint.dual_dual p]; exact congrArg Endpoint.dual he
      subst hpe
      simp only [actor] at ha; rw [ha] at hp; simp at hp; exact hc hp.symm
    · exact ⟨0, by simp; exact (payloadOf_data g m _ _).trans hu⟩
  | spawn =>
    refine ⟨0, ?_⟩
    simp only [apply]; rw [payloadOf_addChannelOrient]; simp only at hL; simp [hL]
    exact hu
  | duplicate =>
    refine ⟨0, ?_⟩
    simp only [apply]; rw [payloadOf_addChannelOrient]; simp only at hL; simp [hL]
    exact hu
  | transfer p' q b =>
    refine ⟨0, ?_⟩
    simp only [apply]; split
    · rw [payloadOf_reassign]; simp; exact hu
    · simp; exact hu
  | close e =>
    refine ⟨0, ?_⟩
    simp only [apply]; rw [payloadOf_removeChannel]
    have : p.channel ≠ e := fun h => by
      rw [close_owner hl ha p h] at hp; simp at hp; exact hc hp.symm
    simp [this]; exact hu
  | terminate => exact ⟨0, by simp [apply]; exact hu⟩

/-- A channel another executor owns at both ends is untouched. -/
theorem step_payload_both {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {a c : U}
    {p : Endpoint E} (hl : LegalStep ℓ M t) (ha : actor M t = some a) (hc : c ≠ a)
    (hp : ownerOf M p = some c) (hpd : ownerOf M p.dual = some c) :
    payloadOf (apply M t) p.dual = payloadOf M p.dual := by
  have hL : p.channel ∈ M.1.L := ownerOf_isSome.1 (by rw [hp]; rfl)
  obtain ⟨g, m⟩ := M
  cases t with
  | compute => rfl
  | write p' d v =>
    obtain ⟨hp', _⟩ := hl
    simp only [apply, hp', ↓reduceDIte]; rw [payloadOf_updatePayload]
    split
    · next he => exfalso; simp only [actor] at ha; rw [he, ha] at hpd; simp at hpd; exact hc hpd.symm
    · exact payloadOf_data g m _ _
  | read p' u' v =>
    obtain ⟨hp', _, d, hd⟩ := hl
    have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨p', hp'⟩ : LiveEndpoint g.L))) = some d := hd
    simp only [apply, hp', ↓reduceDIte, hd']; rw [payloadOf_updatePayload]
    split
    · next he =>
      exfalso
      have hpe : p = p'.dual := by rw [← Endpoint.dual_dual p]; exact congrArg Endpoint.dual he
      subst hpe
      simp only [actor] at ha; rw [ha] at hp; simp at hp; exact hc hp.symm
    · exact payloadOf_data g m _ _
  | spawn =>
    simp only [apply]; rw [payloadOf_addChannelOrient]; simp only at hL; simp [hL]; rfl
  | duplicate =>
    simp only [apply]; rw [payloadOf_addChannelOrient]; simp only at hL; simp [hL]
  | transfer p' q b =>
    simp only [apply]; split
    · rfl
    · rfl
  | close e =>
    simp only [apply]; rw [payloadOf_removeChannel]
    have : p.channel ≠ e := fun h => by
      rw [close_owner hl ha p h] at hp; simp at hp; exact hc hp.symm
    simp [this]
  | terminate => rfl

end Entelia.Execution
