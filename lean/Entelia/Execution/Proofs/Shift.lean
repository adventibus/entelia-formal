/-
  Entelia EM — Proofs: executions under shifted payloads (`spec/execution.md` E14, E-F6)

  Two states are *shifted by* `Δ` on a domain when they have the same owners and private data
  there and the payload of every endpoint `p` of the second is that of the first plus `Δ p`. An
  execution legal in the first is legal in the second once each of its reads keeps `Δ p` more as
  remainder (`shiftReads`), and the results are again shifted by `Δ` (`shift_path`). The only
  steps that do not tolerate a shift are those that need a payload to be zero or create one:
  closing, spawning or duplicating a channel whose endpoints are shifted (`KeepsShift`).
-/

import Entelia.Execution.Shift
import Entelia.Execution.Proofs.Locality

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

theorem writesTo_cons (q : Endpoint E) (t : GlobalStep U E C) (w : List (GlobalStep U E C)) :
    writesTo q (t :: w) = writesTo q [t] + writesTo q w := by
  cases t <;> simp [writesTo]

/-- States that agree on `D` are shifted on `D` by zero. -/
theorem shiftedOn_zero {D : Domain U E} {M M' : RawState4 U E C} (h : AgreeOn D M M') :
    ShiftedOn D (fun _ => 0) M M' :=
  ⟨fun p hp => (h.1 p hp).1.symm, fun p hp => by rw [(h.1 p hp).2]; cases payloadOf M' p <;> simp,
    fun a ha => (h.2 a ha).symm⟩

namespace ShiftedOn

variable {D : Domain U E} {Δ : Endpoint E → C} {M M' : RawState4 U E C}

theorem live_iff (h : ShiftedOn D Δ M M') {p : Endpoint E} (hD : D.channels p.channel) :
    p.channel ∈ M'.1.L ↔ p.channel ∈ M.1.L := by
  rw [← ownerOf_isSome, ← ownerOf_isSome (M := M), h.owner p hD]

theorem owner_live (h : ShiftedOn D Δ M M') {p : Endpoint E} (hD : D.channels p.channel) (hp : p.channel ∈ M.1.L) :
    ∃ hp' : p.channel ∈ M'.1.L, M'.1.o ⟨p, hp'⟩ = M.1.o ⟨p, hp⟩ :=
  ownerOf_eq_some.1 (by rw [h.owner p hD, owner_of_live hp])

theorem payload_live (h : ShiftedOn D Δ M M') {p : Endpoint E} (hD : D.channels p.channel) (hp : p.channel ∈ M.1.L) :
    ∃ hp' : p.channel ∈ M'.1.L, M'.1.h ⟨p, hp'⟩ = M.1.h ⟨p, hp⟩ + Δ p :=
  payloadOf_eq_some.1 (by rw [h.payload p hD, payload_of_live hp]; rfl)

theorem mono {D' : Domain U E} (h : ShiftedOn D Δ M M') (hs : D'.Subset D) : ShiftedOn D' Δ M M' :=
  ⟨fun p hp => h.owner p (hs.1 _ hp), fun p hp => h.payload p (hs.1 _ hp), fun a ha => h.data a (hs.2 _ ha)⟩

end ShiftedOn

theorem add_right_comm' (a b c : C) : a + b + c = a + c + b := by
  rw [CommMonoid.add_assoc, CommMonoid.add_comm b c, ← CommMonoid.add_assoc]

namespace ShiftedAt

variable {D : Domain U E} {R : Endpoint E → Prop} {Δ : Endpoint E → C} {M M' : RawState4 U E C}

theorem live_iff (h : ShiftedAt D R Δ M M') {p : Endpoint E} (hD : D.channels p.channel) :
    p.channel ∈ M'.1.L ↔ p.channel ∈ M.1.L := by
  rw [← ownerOf_isSome, ← ownerOf_isSome (M := M), h.owner p hD]

theorem owner_live (h : ShiftedAt D R Δ M M') {p : Endpoint E} (hD : D.channels p.channel) (hp : p.channel ∈ M.1.L) :
    ∃ hp' : p.channel ∈ M'.1.L, M'.1.o ⟨p, hp'⟩ = M.1.o ⟨p, hp⟩ :=
  ownerOf_eq_some.1 (by rw [h.owner p hD, owner_of_live hp])

theorem payload_live (h : ShiftedAt D R Δ M M') {p : Endpoint E} (hD : D.channels p.channel) (hR : R p)
    (hp : p.channel ∈ M.1.L) :
    ∃ hp' : p.channel ∈ M'.1.L, M'.1.h ⟨p, hp'⟩ = M.1.h ⟨p, hp⟩ + Δ p := by
  obtain ⟨hp', -⟩ := h.owner_live hD hp
  have := h.payload p hD hR
  rw [payload_of_live hp, payload_of_live hp'] at this
  exact ⟨hp', by simpa using this⟩

end ShiftedAt

theorem shiftedOn_iff {D : Domain U E} {Δ : Endpoint E → C} {M M' : RawState4 U E C} :
    ShiftedOn D Δ M M' ↔ ShiftedAt D (fun _ => True) Δ M M' :=
  ⟨fun h => ⟨h.owner, fun p hp _ => h.payload p hp, h.data⟩, fun h => ⟨h.owner, fun p hp => h.payload p hp trivial, h.data⟩⟩

/-- One step under a shift at the endpoints `R` it reads, on a domain containing its footprint:
    legal, with the same actor, and its results shifted alike. -/
theorem shift_step_at {ℓ : C → C → Prop} {D : Domain U E} {R : Endpoint E → Prop} {Δ : Endpoint E → C}
    {M M' : RawState4 U E C}
    {t : GlobalStep U E C} (h : ShiftedAt D R Δ M M') (hs : (footprint M t).Subset D) (hl : LegalStep ℓ M t)
    (hk : KeepsShift Δ t) (hr : ReadsAt R t) :
    LegalStep ℓ M' (shiftStep Δ t) ∧ actor M' (shiftStep Δ t) = actor M t ∧
      ShiftedAt D R Δ (apply M t) (apply M' (shiftStep Δ t)) := by
  cases t with
  | compute a d' =>
    obtain ⟨d, hd, hld⟩ := hl
    have hD : D.executors a := hs.2 a rfl
    refine ⟨⟨d, by rw [h.data a hD]; exact hd, hld⟩, rfl, h.owner, h.payload, fun x hx => ?_⟩
    show (M'.2.insert a d').lookup x = (M.2.insert a d').lookup x
    rw [FinMap.lookup_insert, FinMap.lookup_insert, h.data x hx]
  | write p d v =>
    obtain ⟨hp, hd⟩ := hl
    have hc : D.channels p.channel := hs.1 _ rfl
    obtain ⟨hp', ho⟩ := h.owner_live hc hp
    have hx : D.executors (M.1.o ⟨p, hp⟩) := hs.2 _ (owner_of_live hp)
    refine ⟨⟨hp', by rw [ho, h.data _ hx]; exact hd⟩, h.owner p hc, ?_⟩
    show ShiftedAt D R Δ (apply M (.write p d v)) (apply M' (.write p d v))
    rw [apply_write hp, apply_write hp']
    refine ⟨fun q hq => ?_, fun q hq hRq => ?_, fun x hx' => ?_⟩
    · rw [ownerOf_updatePayload, ownerOf_updatePayload]; exact h.owner q hq
    · rw [payloadOf_updatePayload, payloadOf_updatePayload]
      by_cases hqp : q = p
      · subst hqp
        obtain ⟨_, hh⟩ := h.payload_live hc hRq hp
        simp only [ite_true]
        show some (M'.1.h ⟨q, hp'⟩ + v) = some (M.1.h ⟨q, hp⟩ + v + Δ q)
        rw [show M'.1.h ⟨q, hp'⟩ = M.1.h ⟨q, hp⟩ + Δ q from hh, add_right_comm']
      · simp only [hqp, ite_false]; exact h.payload q hq hRq
    · show (M'.2.insert _ d).lookup x = (M.2.insert _ d).lookup x
      rw [FinMap.lookup_insert, FinMap.lookup_insert, ho, h.data x hx']
  | read p u v =>
    obtain ⟨hp, hh, d, hd⟩ := hl
    have hc : D.channels p.channel := hs.1 _ rfl
    obtain ⟨hp', hh'⟩ := h.payload_live hc hr hp
    have hdual : ownerOf M p.dual = some (M.1.o (LiveEndpoint.dual ⟨p, hp⟩)) := owner_of_live (p := p.dual) hp
    have hx : D.executors (M.1.o (LiveEndpoint.dual ⟨p, hp⟩)) := hs.2 _ hdual
    obtain ⟨hq', ho⟩ : ∃ hq' : p.dual.channel ∈ M'.1.L, M'.1.o ⟨p.dual, hq'⟩ = M.1.o (LiveEndpoint.dual ⟨p, hp⟩) :=
      ownerOf_eq_some.1 (by rw [h.owner p.dual hc, hdual])
    have ho' : M'.1.o (LiveEndpoint.dual ⟨p, hp'⟩) = M.1.o (LiveEndpoint.dual ⟨p, hp⟩) := ho
    have hd' : M'.2.lookup (M'.1.o (LiveEndpoint.dual ⟨p, hp'⟩)) = some d := by rw [ho', h.data _ hx]; exact hd
    refine ⟨⟨hp', by rw [hh', hh]; exact add_right_comm' _ _ _, d, hd'⟩, by
      show ownerOf M' p.dual = ownerOf M p.dual; exact h.owner p.dual hc, ?_⟩
    show ShiftedAt D R Δ (apply M (.read p u v)) (apply M' (.read p (u + Δ p) v))
    rw [apply_read hp hd, apply_read hp' hd']
    refine ⟨fun q hq => ?_, fun q hq hRq => ?_, fun x hx' => ?_⟩
    · rw [ownerOf_updatePayload, ownerOf_updatePayload]; exact h.owner q hq
    · rw [payloadOf_updatePayload, payloadOf_updatePayload]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp only [hqp, ite_false]; exact h.payload q hq hRq
    · show (M'.2.insert _ (d + v)).lookup x = (M.2.insert _ (d + v)).lookup x
      rw [FinMap.lookup_insert, FinMap.lookup_insert, ho', h.data x hx']
  | spawn a b v e σ =>
    obtain ⟨d, hd, hb, he⟩ := hl
    have hc : D.channels e := hs.1 e rfl
    have he' : e ∉ M'.1.L := fun h' => he ((h.live_iff (p := ⟨e, .pos⟩) hc).1 h')
    refine ⟨⟨d, by rw [h.data a (hs.2 a (.inl rfl))]; exact hd,
      by rw [FinMap.not_mem_dom_iff] at hb ⊢; rw [h.data b (hs.2 b (.inr rfl))]; exact hb, he'⟩,
      rfl, fun q hq => ?_, fun q hq hRq => ?_, fun x hx => ?_⟩
    · show ownerOf ((M'.1.addChannelOrient σ e a b : SharedState U E C), M'.2.insert b v) q =
        ownerOf ((M.1.addChannelOrient σ e a b : SharedState U E C), M.2.insert b v) q
      by_cases hqe : q.channel = e
      · rw [ownerOf_addChannelOrient_new M' _ σ a b he' hqe, ownerOf_addChannelOrient_new M _ σ a b he hqe]
      · rw [ownerOf_addChannelOrient_ne M' _ σ a b hqe, ownerOf_addChannelOrient_ne M _ σ a b hqe]
        exact h.owner q hq
    · show payloadOf ((M'.1.addChannelOrient σ e a b : SharedState U E C), M'.2.insert b v) q =
        (payloadOf ((M.1.addChannelOrient σ e a b : SharedState U E C), M.2.insert b v) q).map (· + Δ q)
      by_cases hqe : q.channel = e
      · rw [payloadOf_addChannelOrient_new M' _ σ a b he' hqe, payloadOf_addChannelOrient_new M _ σ a b he hqe]
        obtain ⟨q, s⟩ := q
        simp only at hqe; subst hqe
        cases s
        · simp [hk.1]
        · simp [hk.2]
      · rw [payloadOf_addChannelOrient_ne M' _ σ a b hqe, payloadOf_addChannelOrient_ne M _ σ a b hqe]
        exact h.payload q hq hRq
    · show (M'.2.insert b v).lookup x = (M.2.insert b v).lookup x
      rw [FinMap.lookup_insert, FinMap.lookup_insert, h.data x hx]
  | duplicate a b q f σ =>
    obtain ⟨hq, ha, hb, hf⟩ := hl
    have hc : D.channels q.channel := hs.1 _ (.inl rfl)
    have hcf : D.channels f := hs.1 _ (.inr rfl)
    obtain ⟨hq', ha'⟩ := h.owner_live hc hq
    obtain ⟨hq2, hb'⟩ : ∃ hq2 : q.dual.channel ∈ M'.1.L, M'.1.o ⟨q.dual, hq2⟩ = b :=
      ownerOf_eq_some.1 (by rw [h.owner q.dual hc, owner_of_live (p := q.dual) hq]; exact congrArg some hb)
    have hf' : f ∉ M'.1.L := fun h' => hf ((h.live_iff (p := ⟨f, .pos⟩) hcf).1 h')
    refine ⟨⟨hq', by rw [ha', ha], hb', hf'⟩, rfl, fun r hr => ?_, fun r hr hRr => ?_, h.data⟩
    · show ownerOf ((M'.1.addChannelOrient σ f a b : SharedState U E C), M'.2) r =
        ownerOf ((M.1.addChannelOrient σ f a b : SharedState U E C), M.2) r
      by_cases hrf : r.channel = f
      · rw [ownerOf_addChannelOrient_new M' _ σ a b hf' hrf, ownerOf_addChannelOrient_new M _ σ a b hf hrf]
      · rw [ownerOf_addChannelOrient_ne M' _ σ a b hrf, ownerOf_addChannelOrient_ne M _ σ a b hrf]
        exact h.owner r hr
    · show payloadOf ((M'.1.addChannelOrient σ f a b : SharedState U E C), M'.2) r =
        (payloadOf ((M.1.addChannelOrient σ f a b : SharedState U E C), M.2) r).map (· + Δ r)
      by_cases hrf : r.channel = f
      · rw [payloadOf_addChannelOrient_new M' _ σ a b hf' hrf, payloadOf_addChannelOrient_new M _ σ a b hf hrf]
        obtain ⟨r, s⟩ := r
        simp only at hrf; subst hrf
        cases s
        · simp [hk.1]
        · simp [hk.2]
      · rw [payloadOf_addChannelOrient_ne M' _ σ a b hrf, payloadOf_addChannelOrient_ne M _ σ a b hrf]
        exact h.payload r hr hRr
  | transfer p q b =>
    obtain ⟨hp, hq, h1, h2⟩ := hl
    have hcp : D.channels p.channel := hs.1 _ (.inl rfl)
    have hcq : D.channels q.channel := hs.1 _ (.inr rfl)
    obtain ⟨hp', ep⟩ := h.owner_live hcp hp
    obtain ⟨hq', eq⟩ := h.owner_live hcq hq
    obtain ⟨hd', ed⟩ : ∃ hd' : q.dual.channel ∈ M'.1.L, M'.1.o ⟨q.dual, hd'⟩ = b :=
      ownerOf_eq_some.1 (by rw [h.owner q.dual hcq, owner_of_live (p := q.dual) hq]; exact congrArg some h2)
    refine ⟨⟨hp', hq', by rw [eq, ep]; exact h1, ed⟩, h.owner p hcp, ?_⟩
    show ShiftedAt D R Δ (apply M (.transfer p q b)) (apply M' (.transfer p q b))
    rw [apply_transfer hp, apply_transfer hp']
    refine ⟨fun r hr => ?_, fun r hr hRr => ?_, h.data⟩
    · rw [ownerOf_reassign, ownerOf_reassign]
      by_cases hrp : r = p
      · subst hrp; simp
      · simp only [hrp, ite_false]; exact h.owner r hr
    · rw [payloadOf_reassign, payloadOf_reassign]; exact h.payload r hr hRr
  | close e =>
    obtain ⟨he, h1, h2, h3⟩ := hl
    have hc : D.channels e := hs.1 e rfl
    obtain ⟨he1, o1⟩ := h.owner_live (p := ⟨e, .pos⟩) hc he
    obtain ⟨he2, o2⟩ := h.owner_live (p := ⟨e, .neg⟩) hc he
    obtain ⟨_, p1⟩ := h.payload_live (p := ⟨e, .pos⟩) hc hr.1 he
    obtain ⟨_, p2⟩ := h.payload_live (p := ⟨e, .neg⟩) hc hr.2 he
    refine ⟨⟨he1, ?_, ?_, ?_⟩, by
      show ownerOf M' ⟨e, .pos⟩ = ownerOf M ⟨e, .pos⟩; exact h.owner _ hc, fun r hr => ?_, fun r hr hRr => ?_, h.data⟩
    · rw [o1, show M'.1.o ⟨⟨e, .neg⟩, he1⟩ = M.1.o ⟨⟨e, .neg⟩, he⟩ from o2]; exact h1
    · rw [show M'.1.h ⟨⟨e, .pos⟩, he1⟩ = M.1.h ⟨⟨e, .pos⟩, he⟩ + Δ ⟨e, .pos⟩ from p1, h2, hk.1]; simp
    · rw [show M'.1.h ⟨⟨e, .neg⟩, he1⟩ = M.1.h ⟨⟨e, .neg⟩, he⟩ + Δ ⟨e, .neg⟩ from p2, h3, hk.2]; simp
    · show ownerOf ((M'.1.removeChannel e : SharedState U E C), M'.2) r =
        ownerOf ((M.1.removeChannel e : SharedState U E C), M.2) r
      rw [ownerOf_removeChannel, ownerOf_removeChannel]
      by_cases hre : r.channel = e
      · simp [hre]
      · simp only [hre, ite_false]; exact h.owner r hr
    · show payloadOf ((M'.1.removeChannel e : SharedState U E C), M'.2) r =
        (payloadOf ((M.1.removeChannel e : SharedState U E C), M.2) r).map (· + Δ r)
      rw [payloadOf_removeChannel, payloadOf_removeChannel]
      by_cases hre : r.channel = e
      · simp [hre]
      · simp only [hre, ite_false]; exact h.payload r hr hRr
  | terminate a =>
    obtain ⟨ha, ho⟩ := hl
    have hD : D.executors a := hs.2 a rfl
    refine ⟨⟨?_, ?_⟩, rfl, h.owner, h.payload, fun x hx => ?_⟩
    · rw [FinMap.mem_dom] at ha ⊢; rw [h.data a hD]; exact ha
    · ext p
      refine ⟨fun hp => ?_, fun hp => absurd hp (FinSet.not_mem_empty _)⟩
      obtain ⟨hp, hpa⟩ := SharedState.mem_ownedEndpoints_iff.1 hp
      have hM' : ownerOf M' p = some a := ownerOf_eq_some.2 ⟨hp, hpa⟩
      rw [h.owner p (hs.1 _ trivial)] at hM'
      obtain ⟨hq, hqa⟩ := ownerOf_eq_some.1 hM'
      have hmem : p ∈ M.1.ownedEndpoints a := SharedState.mem_ownedEndpoints_iff.2 ⟨hq, hqa⟩
      rw [ho] at hmem
      exact absurd hmem (FinSet.not_mem_empty _)
    · show (M'.2.erase a).lookup x = (M.2.erase a).lookup x
      rw [FinMap.lookup_erase, FinMap.lookup_erase, h.data x hx]

/-- An execution under a shift at the endpoints it reads: on a domain containing every step's
    footprint, with each read keeping `Δ` more as remainder, an execution of `a` from `M` is one
    from `M'`, and the results are shifted alike. Payloads at endpoints outside `R`, which the
    execution only writes, may be unrelated. -/
theorem shift_path_at {ℓ : C → C → Prop} {a : U} {D : Domain U E} {R : Endpoint E → Prop} {Δ : Endpoint E → C} :
    ∀ {M M' : RawState4 U E C} {w : List (GlobalStep U E C)}, ShiftedAt D R Δ M M' →
      (∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D) →
      (∀ t ∈ w, KeepsShift Δ t) → (∀ t ∈ w, ReadsAt R t) → ExecutionPath ℓ a M w →
      ExecutionPath ℓ a M' (shiftReads Δ w) ∧ ShiftedAt D R Δ (applyPath M w) (applyPath M' (shiftReads Δ w))
  | _, _, [], h, _, _, _, _ => ⟨trivial, h⟩
  | M, _, t :: w, h, hs, hk, hr, ⟨hl, ha, hw⟩ => by
    obtain ⟨hl', ha', h'⟩ := shift_step_at h (hs 0 t rfl) hl (hk t (List.mem_cons_self ..))
      (hr t (List.mem_cons_self ..))
    have hs' : ∀ (k : Nat) t', w[k]? = some t' → (footprint (applyPath (apply M t) (w.take k)) t').Subset D :=
      fun k t' hk' => by
        have := hs (k + 1) t' (by simpa using hk')
        rwa [List.take_succ_cons] at this
    obtain ⟨hw', h''⟩ := shift_path_at h' hs' (fun t' ht' => hk t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => hr t' (List.mem_cons_of_mem _ ht')) hw
    exact ⟨⟨hl', ha'.trans ha, hw'⟩, h''⟩

/-- One step under a shift on a domain containing its footprint: legal, with the same actor,
    and its results shifted alike on the domain. -/
theorem shift_step {ℓ : C → C → Prop} {D : Domain U E} {Δ : Endpoint E → C} {M M' : RawState4 U E C}
    {t : GlobalStep U E C} (h : ShiftedOn D Δ M M') (hs : (footprint M t).Subset D) (hl : LegalStep ℓ M t)
    (hk : KeepsShift Δ t) :
    LegalStep ℓ M' (shiftStep Δ t) ∧ actor M' (shiftStep Δ t) = actor M t ∧
      ShiftedOn D Δ (apply M t) (apply M' (shiftStep Δ t)) := by
  obtain ⟨h1, h2, h3⟩ := shift_step_at (shiftedOn_iff.1 h) hs hl hk (by cases t <;> trivial)
  exact ⟨h1, h2, shiftedOn_iff.2 h3⟩

/-- An execution under a shift: on a domain containing every step's footprint, with each read
    keeping `Δ` more as remainder, an execution of `a` from `M` is one from `M'`, and the results
    are shifted alike on the domain. -/
theorem shift_path {ℓ : C → C → Prop} {a : U} {D : Domain U E} {Δ : Endpoint E → C} {M M' : RawState4 U E C}
    {w : List (GlobalStep U E C)} (h : ShiftedOn D Δ M M')
    (hs : ∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D)
    (hk : ∀ t ∈ w, KeepsShift Δ t) (hw : ExecutionPath ℓ a M w) :
    ExecutionPath ℓ a M' (shiftReads Δ w) ∧ ShiftedOn D Δ (applyPath M w) (applyPath M' (shiftReads Δ w)) := by
  obtain ⟨h1, h2⟩ := shift_path_at (shiftedOn_iff.1 h) hs hk (fun t _ => by cases t <;> trivial) hw
  exact ⟨h1, shiftedOn_iff.2 h2⟩

end Entelia.Execution
