/-
  Entelia Atomic Execution Model — Proofs: locality (`spec/execution.md`: locality of steps, locality of a
  step to composition of state parts)

  Each step is treated by cases. Legality, actor and effect are rewritten in terms of `ownerOf`,
  `payloadOf` and `lookup` at the names of the footprint, which agreeing states share; names
  outside the changes keep their owner, payload and data (the update lemmas of `StateUpdate`).
  Executions follow by induction.
-/

import Entelia.Execution.Locality
import Entelia.Execution.Proofs.StateUpdate

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-! ## Agreement -/

theorem agreeOn_refl (D : Domain U E) (M : RawState4 U E C) : AgreeOn D M M :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem AgreeOn.symm {D : Domain U E} {M M' : RawState4 U E C} (h : AgreeOn D M M') : AgreeOn D M' M :=
  ⟨fun p hp => ⟨(h.1 p hp).1.symm, (h.1 p hp).2.symm⟩, fun a ha => (h.2 a ha).symm⟩

theorem AgreeOn.trans {D : Domain U E} {M M' M'' : RawState4 U E C} (h : AgreeOn D M M') (h' : AgreeOn D M' M'') :
    AgreeOn D M M'' :=
  ⟨fun p hp => ⟨(h.1 p hp).1.trans (h'.1 p hp).1, (h.1 p hp).2.trans (h'.1 p hp).2⟩,
    fun a ha => (h.2 a ha).trans (h'.2 a ha)⟩

theorem AgreeOn.mono {D D' : Domain U E} {M M' : RawState4 U E C} (h : AgreeOn D' M M') (hs : D.Subset D') :
    AgreeOn D M M' :=
  ⟨fun p hp => h.1 p (hs.1 _ hp), fun a ha => h.2 a (hs.2 _ ha)⟩

theorem owner_of_live {M : RawState4 U E C} {p : Endpoint E} (hp : p.channel ∈ M.1.L) :
    ownerOf M p = some (M.1.o ⟨p, hp⟩) :=
  ownerOf_eq_some.2 ⟨hp, rfl⟩

theorem payload_of_live {M : RawState4 U E C} {p : Endpoint E} (hp : p.channel ∈ M.1.L) :
    payloadOf M p = some (M.1.h ⟨p, hp⟩) :=
  payloadOf_eq_some.2 ⟨hp, rfl⟩

theorem live_of_agree {D : Domain U E} {M M' : RawState4 U E C} (h : AgreeOn D M M') {p : Endpoint E}
    (hD : D.channels p.channel) (hp : p.channel ∈ M.1.L) : p.channel ∈ M'.1.L := by
  rw [← ownerOf_isSome, ← (h.1 p hD).1, ownerOf_isSome]
  exact hp

theorem ite_live_owner (M : RawState4 U E C) (p : Endpoint E) :
    (if p.channel ∈ M.1.L then ownerOf M p else none) = ownerOf M p := by
  by_cases hp : p.channel ∈ M.1.L
  · simp [hp]
  · simp only [hp, ite_false]; unfold ownerOf; simp [hp]

theorem ite_live_payload (M : RawState4 U E C) (p : Endpoint E) :
    (if p.channel ∈ M.1.L then payloadOf M p else none) = payloadOf M p := by
  by_cases hp : p.channel ∈ M.1.L
  · simp [hp]
  · simp only [hp, ite_false]; unfold payloadOf; simp [hp]

/-- After adding channel `e`, every endpoint of another channel keeps its owner. -/
theorem ownerOf_addChannelOrient_ne (M : RawState4 U E C) (m : FinMap U C) (σ : Sign) {e : E} (a b : U)
    {p : Endpoint E} (hpe : p.channel ≠ e) :
    ownerOf ((M.1.addChannelOrient σ e a b : SharedState U E C), m) p = ownerOf M p := by
  rw [ownerOf_addChannelOrient]
  simp only [hpe, ite_false]
  exact ite_live_owner M p

theorem payloadOf_addChannelOrient_ne (M : RawState4 U E C) (m : FinMap U C) (σ : Sign) {e : E} (a b : U)
    {p : Endpoint E} (hpe : p.channel ≠ e) :
    payloadOf ((M.1.addChannelOrient σ e a b : SharedState U E C), m) p = payloadOf M p := by
  rw [payloadOf_addChannelOrient]
  simp only [hpe, ite_false]
  exact ite_live_payload M p

/-- After adding a fresh channel `e`, its endpoints have the new owners and empty payloads. -/
theorem ownerOf_addChannelOrient_new (M : RawState4 U E C) (m : FinMap U C) (σ : Sign) {e : E} (a b : U)
    (he : e ∉ M.1.L) {p : Endpoint E} (hpe : p.channel = e) :
    ownerOf ((M.1.addChannelOrient σ e a b : SharedState U E C), m) p = some (newOwner σ a b p.sign) := by
  rw [ownerOf_addChannelOrient]
  simp [he, hpe]

theorem payloadOf_addChannelOrient_new (M : RawState4 U E C) (m : FinMap U C) (σ : Sign) {e : E} (a b : U)
    (he : e ∉ M.1.L) {p : Endpoint E} (hpe : p.channel = e) :
    payloadOf ((M.1.addChannelOrient σ e a b : SharedState U E C), m) p = some 0 := by
  rw [payloadOf_addChannelOrient]
  simp [he, hpe]

/-! ## Footprints and changes of agreeing states -/

theorem changes_subset (M : RawState4 U E C) (t : GlobalStep U E C) : (changes M t).Subset (footprint M t) := by
  cases t <;> refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp only [changes, footprint] at hx ⊢ <;> first | exact hx | exact .inr hx | exact .inl hx | trivial

/-- Locality of a step: agreeing states give a step the same footprint. -/
theorem footprint_agree {D : Domain U E} {M M' : RawState4 U E C} {t : GlobalStep U E C} (h : AgreeOn D M M')
    (hs : (footprint M t).Subset D) :
    (∀ e, (footprint M' t).channels e ↔ (footprint M t).channels e) ∧
      ∀ a, (footprint M' t).executors a ↔ (footprint M t).executors a := by
  cases t with
  | write p d v =>
    refine ⟨fun _ => Iff.rfl, fun x => ?_⟩
    show ownerOf M' p = some x ↔ ownerOf M p = some x
    rw [(h.1 p (hs.1 _ rfl)).1]
  | read p u v =>
    refine ⟨fun _ => Iff.rfl, fun x => ?_⟩
    show ownerOf M' p.dual = some x ↔ ownerOf M p.dual = some x
    rw [(h.1 p.dual (hs.1 _ rfl)).1]
  | _ => exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Agreeing states give a step the same changes. -/
theorem changes_agree {D : Domain U E} {M M' : RawState4 U E C} {t : GlobalStep U E C} (h : AgreeOn D M M')
    (hs : (footprint M t).Subset D) :
    (∀ e, (changes M' t).channels e ↔ (changes M t).channels e) ∧
      ∀ a, (changes M' t).executors a ↔ (changes M t).executors a := by
  cases t with
  | write p d v =>
    refine ⟨fun _ => Iff.rfl, fun x => ?_⟩
    show ownerOf M' p = some x ↔ ownerOf M p = some x
    rw [(h.1 p (hs.1 _ rfl)).1]
  | read p u v =>
    refine ⟨fun _ => Iff.rfl, fun x => ?_⟩
    show ownerOf M' p.dual = some x ↔ ownerOf M p.dual = some x
    rw [(h.1 p.dual (hs.1 _ rfl)).1]
  | _ => exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem footprint_subset_of_agree {D : Domain U E} {M M' : RawState4 U E C} {t : GlobalStep U E C}
    (h : AgreeOn D M M') (hs : (footprint M t).Subset D) : (footprint M' t).Subset D := by
  obtain ⟨h1, h2⟩ := footprint_agree h hs
  exact ⟨fun e he => hs.1 e ((h1 e).1 he), fun a ha => hs.2 a ((h2 a).1 ha)⟩

/-! ## Locality of a step: legality and actor -/

/-- Locality of a step: a step legal in `M` is legal in every state agreeing with `M` on its footprint. -/
theorem legalStep_local {ℓ : C → C → Prop} {D : Domain U E} {M M' : RawState4 U E C} {t : GlobalStep U E C}
    (h : AgreeOn D M M') (hs : (footprint M t).Subset D) (hl : LegalStep ℓ M t) : LegalStep ℓ M' t := by
  cases t with
  | compute a d' =>
    obtain ⟨d, hd, hld⟩ := hl
    exact ⟨d, by rw [← h.2 a (hs.2 a rfl)]; exact hd, hld⟩
  | write p d v =>
    obtain ⟨hp, hd⟩ := hl
    have ho := (h.1 p (hs.1 _ rfl)).1
    rw [owner_of_live hp] at ho
    obtain ⟨hp', ho'⟩ := ownerOf_eq_some.1 ho.symm
    refine ⟨hp', ?_⟩
    rw [ho', ← h.2 _ (hs.2 _ (owner_of_live hp))]
    exact hd
  | read p u v =>
    obtain ⟨hp, hh, d, hd⟩ := hl
    have hc : D.channels p.channel := hs.1 _ rfl
    have hpay := (h.1 p hc).2
    rw [payload_of_live hp, hh] at hpay
    obtain ⟨hp', hh'⟩ := payloadOf_eq_some.1 hpay.symm
    have hdual : ownerOf M p.dual = some (M.1.o (LiveEndpoint.dual ⟨p, hp⟩)) := owner_of_live (p := p.dual) hp
    have ho := (h.1 p.dual hc).1
    rw [hdual] at ho
    obtain ⟨hq', ho'⟩ := ownerOf_eq_some.1 ho.symm
    refine ⟨hp', hh', d, ?_⟩
    show M'.2.lookup (M'.1.o ⟨p.dual, hq'⟩) = some d
    rw [ho', ← h.2 _ (hs.2 _ hdual)]
    exact hd
  | spawn a b v e σ =>
    obtain ⟨d, hd, hb, he⟩ := hl
    refine ⟨d, by rw [← h.2 a (hs.2 a (.inl rfl))]; exact hd, ?_, ?_⟩
    · rw [FinMap.not_mem_dom_iff] at hb ⊢
      rw [← h.2 b (hs.2 b (.inr rfl))]
      exact hb
    · intro he'
      exact he (live_of_agree h.symm (p := ⟨e, .pos⟩) (hs.1 e rfl) he')
  | duplicate a b q f σ =>
    obtain ⟨hq, ha, hb, hf⟩ := hl
    have hc : D.channels q.channel := hs.1 _ (.inl rfl)
    have h1 := (h.1 q hc).1
    rw [owner_of_live hq, ha] at h1
    obtain ⟨hq', ha'⟩ := ownerOf_eq_some.1 h1.symm
    have h2 := (h.1 q.dual hc).1
    rw [owner_of_live (p := q.dual) hq, show M.1.o ⟨q.dual, hq⟩ = b from hb] at h2
    obtain ⟨hq2, hb'⟩ := ownerOf_eq_some.1 h2.symm
    exact ⟨hq', ha', hb', fun hf' => hf (live_of_agree h.symm (p := ⟨f, .pos⟩) (hs.1 f (.inr rfl)) hf')⟩
  | transfer p q b =>
    obtain ⟨hp, hq, h1, h2⟩ := hl
    have ep := (h.1 p (hs.1 _ (.inl rfl))).1
    rw [owner_of_live hp] at ep
    obtain ⟨hp', ep'⟩ := ownerOf_eq_some.1 ep.symm
    have eq := (h.1 q (hs.1 _ (.inr rfl))).1
    rw [owner_of_live hq] at eq
    obtain ⟨hq', eq'⟩ := ownerOf_eq_some.1 eq.symm
    have ed := (h.1 q.dual (hs.1 _ (.inr rfl))).1
    rw [owner_of_live (p := q.dual) hq] at ed
    obtain ⟨hd', ed'⟩ := ownerOf_eq_some.1 ed.symm
    refine ⟨hp', hq', ?_, ?_⟩
    · rw [eq', ep']; exact h1
    · show M'.1.o ⟨q.dual, hd'⟩ = b
      rw [ed']; exact h2
  | close e =>
    obtain ⟨he, h1, h2, h3⟩ := hl
    have hc : D.channels e := hs.1 _ rfl
    have o1 := (h.1 ⟨e, .pos⟩ hc).1
    rw [owner_of_live (p := ⟨e, .pos⟩) he] at o1
    obtain ⟨he1, o1'⟩ := ownerOf_eq_some.1 o1.symm
    have o2 := (h.1 ⟨e, .neg⟩ hc).1
    rw [owner_of_live (p := ⟨e, .neg⟩) he] at o2
    obtain ⟨he2, o2'⟩ := ownerOf_eq_some.1 o2.symm
    have p1 := (h.1 ⟨e, .pos⟩ hc).2
    rw [payload_of_live (p := ⟨e, .pos⟩) he, h2] at p1
    obtain ⟨he3, p1'⟩ := payloadOf_eq_some.1 p1.symm
    have p2 := (h.1 ⟨e, .neg⟩ hc).2
    rw [payload_of_live (p := ⟨e, .neg⟩) he, h3] at p2
    obtain ⟨he4, p2'⟩ := payloadOf_eq_some.1 p2.symm
    refine ⟨he1, ?_, p1', p2'⟩
    rw [o1', show M'.1.o ⟨⟨e, .neg⟩, he1⟩ = M.1.o ⟨⟨e, .neg⟩, he⟩ from o2']
    exact h1
  | terminate a =>
    obtain ⟨ha, ho⟩ := hl
    refine ⟨?_, ?_⟩
    · rw [FinMap.mem_dom] at ha ⊢
      rw [← h.2 a (hs.2 a rfl)]
      exact ha
    · ext p
      refine ⟨fun hp => ?_, fun hp => absurd hp (FinSet.not_mem_empty _)⟩
      obtain ⟨hp, hpa⟩ := SharedState.mem_ownedEndpoints_iff.1 hp
      have hM' : ownerOf M' p = some a := ownerOf_eq_some.2 ⟨hp, hpa⟩
      rw [← (h.1 p (hs.1 _ trivial)).1] at hM'
      obtain ⟨hq, hqa⟩ := ownerOf_eq_some.1 hM'
      have hmem : p ∈ M.1.ownedEndpoints a := SharedState.mem_ownedEndpoints_iff.2 ⟨hq, hqa⟩
      rw [ho] at hmem
      exact absurd hmem (FinSet.not_mem_empty _)

/-- Locality of a step: agreeing states give a step the same actor. -/
theorem actor_local {D : Domain U E} {M M' : RawState4 U E C} {t : GlobalStep U E C} (h : AgreeOn D M M')
    (hs : (footprint M t).Subset D) : actor M t = actor M' t := by
  cases t with
  | write p d v => exact (h.1 p (hs.1 _ rfl)).1
  | read p u v => exact (h.1 p.dual (hs.1 _ rfl)).1
  | transfer p q b => exact (h.1 p (hs.1 _ (.inl rfl))).1
  | close e => exact (h.1 ⟨e, .pos⟩ (hs.1 _ rfl)).1
  | compute => rfl
  | spawn => rfl
  | duplicate => rfl
  | terminate => rfl

/-! ## Locality of a step: the effect; frame of a step: the frame -/

theorem apply_write {M : RawState4 U E C} {p : Endpoint E} {d v : C} (hp : p.channel ∈ M.1.L) :
    apply M (.write p d v) = (M.1.updatePayload ⟨p, hp⟩ (M.1.h ⟨p, hp⟩ + v), M.2.insert (M.1.o ⟨p, hp⟩) d) := by
  simp [apply, hp]

theorem apply_read {M : RawState4 U E C} {p : Endpoint E} {u v d : C} (hp : p.channel ∈ M.1.L)
    (hd : M.2.lookup (M.1.o (LiveEndpoint.dual ⟨p, hp⟩)) = some d) :
    apply M (.read p u v) =
      (M.1.updatePayload ⟨p, hp⟩ u, M.2.insert (M.1.o (LiveEndpoint.dual ⟨p, hp⟩)) (d + v)) := by
  simp [apply, hp, hd]

theorem apply_transfer {M : RawState4 U E C} {p q : Endpoint E} {b : U} (hp : p.channel ∈ M.1.L) :
    apply M (.transfer p q b) = (M.1.reassign ⟨p, hp⟩ b, M.2) := by
  simp [apply, hp]

/-- Locality of a step: a legal step has the same effect, on a domain containing its footprint, in every state
    agreeing with `M` there. -/
theorem apply_local {ℓ : C → C → Prop} {D : Domain U E} {M M' : RawState4 U E C} {t : GlobalStep U E C}
    (h : AgreeOn D M M') (hs : (footprint M t).Subset D) (hl : LegalStep ℓ M t) :
    AgreeOn D (apply M t) (apply M' t) := by
  have hl' := legalStep_local h hs hl
  cases t with
  | compute a d' =>
    refine ⟨fun q hq => h.1 q hq, fun x hx => ?_⟩
    show (M.2.insert a d').lookup x = (M'.2.insert a d').lookup x
    rw [FinMap.lookup_insert, FinMap.lookup_insert]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ite_false]; exact h.2 x hx
  | write p d v =>
    obtain ⟨hp, -⟩ := hl
    obtain ⟨hp', -⟩ := hl'
    have hc : D.channels p.channel := hs.1 _ rfl
    have ho : M.1.o ⟨p, hp⟩ = M'.1.o ⟨p, hp'⟩ := by
      have := (h.1 p hc).1
      rw [owner_of_live hp, owner_of_live hp'] at this
      exact Option.some.inj this
    have hh : M.1.h ⟨p, hp⟩ = M'.1.h ⟨p, hp'⟩ := by
      have := (h.1 p hc).2
      rw [payload_of_live hp, payload_of_live hp'] at this
      exact Option.some.inj this
    rw [apply_write hp, apply_write hp']
    refine ⟨fun q hq => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · rw [ownerOf_updatePayload, ownerOf_updatePayload]; exact (h.1 q hq).1
    · rw [payloadOf_updatePayload, payloadOf_updatePayload]
      by_cases hqp : q = p
      · subst hqp; simp [hh]
      · simp only [hqp, ite_false]; exact (h.1 q hq).2
    · show (M.2.insert _ d).lookup x = (M'.2.insert _ d).lookup x
      rw [FinMap.lookup_insert, FinMap.lookup_insert, ho]
      by_cases hxa : x = M'.1.o ⟨p, hp'⟩
      · simp [hxa]
      · simp only [hxa, ite_false]; exact h.2 x hx
  | read p u v =>
    obtain ⟨hp, -, d, hd⟩ := hl
    obtain ⟨hp', -, d', hd'⟩ := hl'
    have hc : D.channels p.channel := hs.1 _ rfl
    have hdual : ownerOf M p.dual = some (M.1.o (LiveEndpoint.dual ⟨p, hp⟩)) := owner_of_live (p := p.dual) hp
    have ho : M.1.o (LiveEndpoint.dual ⟨p, hp⟩) = M'.1.o (LiveEndpoint.dual ⟨p, hp'⟩) := by
      have := (h.1 p.dual hc).1
      rw [hdual, owner_of_live (p := p.dual) hp'] at this
      exact Option.some.inj this
    have hdd : d = d' := by
      have := h.2 _ (hs.2 _ hdual)
      rw [hd, ho, hd'] at this
      exact Option.some.inj this
    subst hdd
    rw [apply_read hp hd, apply_read hp' hd']
    refine ⟨fun q hq => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · rw [ownerOf_updatePayload, ownerOf_updatePayload]; exact (h.1 q hq).1
    · rw [payloadOf_updatePayload, payloadOf_updatePayload]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp only [hqp, ite_false]; exact (h.1 q hq).2
    · show (M.2.insert _ (d + v)).lookup x = (M'.2.insert _ (d + v)).lookup x
      rw [FinMap.lookup_insert, FinMap.lookup_insert, ho]
      by_cases hxa : x = M'.1.o (LiveEndpoint.dual ⟨p, hp'⟩)
      · simp [hxa]
      · simp only [hxa, ite_false]; exact h.2 x hx
  | spawn a b v e σ =>
    obtain ⟨-, -, -, he⟩ := hl
    obtain ⟨-, -, -, he'⟩ := hl'
    refine ⟨fun q hq => ?_, fun x hx => ?_⟩
    · show ownerOf ((M.1.addChannelOrient σ e a b : SharedState U E C), M.2.insert b v) q =
          ownerOf ((M'.1.addChannelOrient σ e a b : SharedState U E C), M'.2.insert b v) q ∧
        payloadOf ((M.1.addChannelOrient σ e a b : SharedState U E C), M.2.insert b v) q =
          payloadOf ((M'.1.addChannelOrient σ e a b : SharedState U E C), M'.2.insert b v) q
      by_cases hqe : q.channel = e
      · rw [ownerOf_addChannelOrient_new M _ σ a b he hqe, ownerOf_addChannelOrient_new M' _ σ a b he' hqe,
          payloadOf_addChannelOrient_new M _ σ a b he hqe, payloadOf_addChannelOrient_new M' _ σ a b he' hqe]
        exact ⟨rfl, rfl⟩
      · rw [ownerOf_addChannelOrient_ne M _ σ a b hqe, ownerOf_addChannelOrient_ne M' _ σ a b hqe,
          payloadOf_addChannelOrient_ne M _ σ a b hqe, payloadOf_addChannelOrient_ne M' _ σ a b hqe]
        exact h.1 q hq
    · show (M.2.insert b v).lookup x = (M'.2.insert b v).lookup x
      rw [FinMap.lookup_insert, FinMap.lookup_insert]
      by_cases hxb : x = b
      · simp [hxb]
      · simp only [hxb, ite_false]; exact h.2 x hx
  | duplicate a b q f σ =>
    obtain ⟨-, -, -, hf⟩ := hl
    obtain ⟨-, -, -, hf'⟩ := hl'
    refine ⟨fun r hr => ?_, fun x hx => h.2 x hx⟩
    show ownerOf ((M.1.addChannelOrient σ f a b : SharedState U E C), M.2) r =
        ownerOf ((M'.1.addChannelOrient σ f a b : SharedState U E C), M'.2) r ∧
      payloadOf ((M.1.addChannelOrient σ f a b : SharedState U E C), M.2) r =
        payloadOf ((M'.1.addChannelOrient σ f a b : SharedState U E C), M'.2) r
    by_cases hrf : r.channel = f
    · rw [ownerOf_addChannelOrient_new M _ σ a b hf hrf, ownerOf_addChannelOrient_new M' _ σ a b hf' hrf,
        payloadOf_addChannelOrient_new M _ σ a b hf hrf, payloadOf_addChannelOrient_new M' _ σ a b hf' hrf]
      exact ⟨rfl, rfl⟩
    · rw [ownerOf_addChannelOrient_ne M _ σ a b hrf, ownerOf_addChannelOrient_ne M' _ σ a b hrf,
        payloadOf_addChannelOrient_ne M _ σ a b hrf, payloadOf_addChannelOrient_ne M' _ σ a b hrf]
      exact h.1 r hr
  | transfer p q b =>
    obtain ⟨hp, -⟩ := hl
    obtain ⟨hp', -⟩ := hl'
    rw [apply_transfer hp, apply_transfer hp']
    refine ⟨fun r hr => ⟨?_, ?_⟩, fun x hx => h.2 x hx⟩
    · rw [ownerOf_reassign, ownerOf_reassign]
      by_cases hrp : r = p
      · subst hrp; simp
      · simp only [hrp, ite_false]; exact (h.1 r hr).1
    · rw [payloadOf_reassign, payloadOf_reassign]; exact (h.1 r hr).2
  | close e =>
    refine ⟨fun r hr => ⟨?_, ?_⟩, fun x hx => h.2 x hx⟩
    · show ownerOf ((M.1.removeChannel e : SharedState U E C), M.2) r =
        ownerOf ((M'.1.removeChannel e : SharedState U E C), M'.2) r
      rw [ownerOf_removeChannel, ownerOf_removeChannel]
      by_cases hre : r.channel = e
      · simp [hre]
      · simp only [hre, ite_false]; exact (h.1 r hr).1
    · show payloadOf ((M.1.removeChannel e : SharedState U E C), M.2) r =
        payloadOf ((M'.1.removeChannel e : SharedState U E C), M'.2) r
      rw [payloadOf_removeChannel, payloadOf_removeChannel]
      by_cases hre : r.channel = e
      · simp [hre]
      · simp only [hre, ite_false]; exact (h.1 r hr).2
  | terminate a =>
    refine ⟨fun q hq => h.1 q hq, fun x hx => ?_⟩
    show (M.2.erase a).lookup x = (M'.2.erase a).lookup x
    rw [FinMap.lookup_erase, FinMap.lookup_erase]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ite_false]; exact h.2 x hx

/-- Frame of a step: a legal step changes nothing outside its changes. -/
theorem apply_frame {ℓ : C → C → Prop} {D : Domain U E} {M : RawState4 U E C} {t : GlobalStep U E C}
    (hl : LegalStep ℓ M t) (hd : D.Disjoint (changes M t)) : AgreeOn D M (apply M t) := by
  cases t with
  | compute a d' =>
    refine ⟨fun q _ => ⟨rfl, rfl⟩, fun x hx => ?_⟩
    have hxa : x ≠ a := fun e => hd.2 x hx e
    show M.2.lookup x = (M.2.insert a d').lookup x
    rw [FinMap.lookup_insert]; simp [hxa]
  | write p d v =>
    obtain ⟨hp, -⟩ := hl
    rw [apply_write hp]
    refine ⟨fun q hq => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · rw [ownerOf_updatePayload]; rfl
    · rw [payloadOf_updatePayload]
      have hqp : q ≠ p := fun e => hd.1 _ hq (by rw [e]; rfl)
      simp only [hqp, ite_false]; rfl
    · have hxo : x ≠ M.1.o ⟨p, hp⟩ := fun e => hd.2 x hx (by rw [e]; exact owner_of_live hp)
      show M.2.lookup x = (M.2.insert _ d).lookup x
      rw [FinMap.lookup_insert]; simp [hxo]
  | read p u v =>
    obtain ⟨hp, -, d, hd'⟩ := hl
    rw [apply_read hp hd']
    refine ⟨fun q hq => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · rw [ownerOf_updatePayload]; rfl
    · rw [payloadOf_updatePayload]
      have hqp : q ≠ p := fun e => hd.1 _ hq (by rw [e]; rfl)
      simp only [hqp, ite_false]; rfl
    · have hxo : x ≠ M.1.o (LiveEndpoint.dual ⟨p, hp⟩) := fun e =>
        hd.2 x hx (by rw [e]; exact owner_of_live (p := p.dual) hp)
      show M.2.lookup x = (M.2.insert _ (d + v)).lookup x
      rw [FinMap.lookup_insert]; simp [hxo]
  | spawn a b v e σ =>
    refine ⟨fun q hq => ?_, fun x hx => ?_⟩
    · have hqe : q.channel ≠ e := fun h => hd.1 _ hq h
      exact ⟨(ownerOf_addChannelOrient_ne M _ σ a b hqe).symm, (payloadOf_addChannelOrient_ne M _ σ a b hqe).symm⟩
    · have hxb : x ≠ b := fun h => hd.2 x hx h
      show M.2.lookup x = (M.2.insert b v).lookup x
      rw [FinMap.lookup_insert]; simp [hxb]
  | duplicate a b q f σ =>
    refine ⟨fun r hr => ?_, fun x _ => rfl⟩
    have hrf : r.channel ≠ f := fun h => hd.1 _ hr h
    exact ⟨(ownerOf_addChannelOrient_ne M _ σ a b hrf).symm, (payloadOf_addChannelOrient_ne M _ σ a b hrf).symm⟩
  | transfer p q b =>
    obtain ⟨hp, -⟩ := hl
    rw [apply_transfer hp]
    refine ⟨fun r hr => ⟨?_, ?_⟩, fun x _ => rfl⟩
    · rw [ownerOf_reassign]
      have hrp : r ≠ p := fun e => hd.1 _ hr (by rw [e]; rfl)
      simp only [hrp, ite_false]
    · rw [payloadOf_reassign]
  | close e =>
    refine ⟨fun r hr => ⟨?_, ?_⟩, fun x _ => rfl⟩
    · have hre : r.channel ≠ e := fun h => hd.1 _ hr h
      show ownerOf M r = ownerOf ((M.1.removeChannel e : SharedState U E C), M.2) r
      rw [ownerOf_removeChannel]; simp only [hre, ite_false]
    · have hre : r.channel ≠ e := fun h => hd.1 _ hr h
      show payloadOf M r = payloadOf ((M.1.removeChannel e : SharedState U E C), M.2) r
      rw [payloadOf_removeChannel]; simp only [hre, ite_false]
  | terminate a =>
    refine ⟨fun q _ => ⟨rfl, rfl⟩, fun x hx => ?_⟩
    have hxa : x ≠ a := fun e => hd.2 x hx e
    show M.2.lookup x = (M.2.erase a).lookup x
    rw [FinMap.lookup_erase]; simp [hxa]

/-! ## Frame of an execution: executions; composition of state parts: parts -/

/-- Frame of an execution: an execution whose every step's footprint lies in `D` is an execution of the same
    actor from every state agreeing with its source on `D`, with results agreeing on `D`. -/
theorem executionPath_local {ℓ : C → C → Prop} {a : U} {D : Domain U E} :
    ∀ {M M' : RawState4 U E C} {w : List (GlobalStep U E C)}, AgreeOn D M M' →
      (∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D) →
      ExecutionPath ℓ a M w → ExecutionPath ℓ a M' w ∧ AgreeOn D (applyPath M w) (applyPath M' w)
  | _, _, [], h, _, _ => ⟨trivial, h⟩
  | M, M', t :: w, h, hs, ⟨hl, ha, hw⟩ => by
    have hs0 : (footprint M t).Subset D := hs 0 t rfl
    have hl' := legalStep_local h hs0 hl
    have hs' : ∀ (k : Nat) t', w[k]? = some t' → (footprint (applyPath (apply M t) (w.take k)) t').Subset D :=
      fun k t' hk => by
        have := hs (k + 1) t' (by simpa using hk)
        rwa [List.take_succ_cons] at this
    obtain ⟨hw', hag⟩ := executionPath_local (apply_local h hs0 hl) hs' hw
    exact ⟨⟨hl', by rw [← actor_local h hs0]; exact ha, hw'⟩, hag⟩

/-- Frame of an execution: an execution none of whose steps changes a name of `D` leaves `D` unchanged. -/
theorem applyPath_frame {ℓ : C → C → Prop} {a : U} {D : Domain U E} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, ExecutionPath ℓ a M w →
      (∀ (k : Nat) t, w[k]? = some t → D.Disjoint (changes (applyPath M (w.take k)) t)) →
      AgreeOn D M (applyPath M w)
  | M, [], _, _ => agreeOn_refl _ M
  | M, t :: w, ⟨hl, _, hw⟩, hd => by
    have hd' : ∀ (k : Nat) t', w[k]? = some t' → D.Disjoint (changes (applyPath (apply M t) (w.take k)) t') :=
      fun k t' hk => by
        have := hd (k + 1) t' (by simpa using hk)
        rwa [List.take_succ_cons] at this
    exact (apply_frame hl (hd 0 t rfl)).trans (applyPath_frame hw hd')

/-- Composition of state parts (parts): if `M` agrees with `M₁` on `D₁` and with `M₂` on `D₂`, an execution
    from `M₁` with every step's footprint in `D₁` and changes disjoint from `D₂` is an execution from `M`,
    whose result agrees with `M₁`'s on `D₁` and still with `M₂` on `D₂`. -/
theorem execution_parts {ℓ : C → C → Prop} {a : U} {D1 D2 : Domain U E} {M2 : RawState4 U E C} :
    ∀ {M M1 : RawState4 U E C} {w : List (GlobalStep U E C)}, AgreeOn D1 M M1 → AgreeOn D2 M M2 →
      ExecutionPath ℓ a M1 w →
      (∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M1 (w.take k)) t).Subset D1) →
      (∀ (k : Nat) t, w[k]? = some t → D2.Disjoint (changes (applyPath M1 (w.take k)) t)) →
      ExecutionPath ℓ a M w ∧ AgreeOn D1 (applyPath M w) (applyPath M1 w) ∧ AgreeOn D2 (applyPath M w) M2
  | _, _, [], h1, h2, _, _, _ => ⟨trivial, h1, h2⟩
  | M, M1, t :: w, h1, h2, ⟨hl, ha, hw⟩, hs, hd => by
    have hs0 : (footprint M1 t).Subset D1 := hs 0 t rfl
    have hl' : LegalStep ℓ M t := legalStep_local h1.symm hs0 hl
    have hag : AgreeOn D1 (apply M1 t) (apply M t) := apply_local h1.symm hs0 hl
    have hch : D2.Disjoint (changes M t) := by
      obtain ⟨c1, c2⟩ := changes_agree h1.symm hs0
      have hd0 := hd 0 t rfl
      exact ⟨fun e he hc => hd0.1 e he ((c1 e).1 hc), fun x hx hc => hd0.2 x hx ((c2 x).1 hc)⟩
    have h2' : AgreeOn D2 (apply M t) M2 := (apply_frame hl' hch).symm.trans h2
    have hs' : ∀ (k : Nat) t', w[k]? = some t' → (footprint (applyPath (apply M1 t) (w.take k)) t').Subset D1 :=
      fun k t' hk => by
        have := hs (k + 1) t' (by simpa using hk)
        rwa [List.take_succ_cons] at this
    have hd' : ∀ (k : Nat) t', w[k]? = some t' → D2.Disjoint (changes (applyPath (apply M1 t) (w.take k)) t') :=
      fun k t' hk => by
        have := hd (k + 1) t' (by simpa using hk)
        rwa [List.take_succ_cons] at this
    obtain ⟨hw', e1, e2⟩ := execution_parts hag.symm h2' hw hs' hd'
    exact ⟨⟨hl', by rw [← actor_local h1.symm hs0]; exact ha, hw'⟩, e1, e2⟩

end Entelia.Execution
