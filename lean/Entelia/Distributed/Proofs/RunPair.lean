/-
  Entelia Distributed Execution Model — Proofs: the resource states of two runs (`spec/distributed.md`:
  locality of transitions and distributed executions)

  The run on all the events of a segment and the run on the events a target event knows. On the
  names the target and the known events depend on, the two resource states have the same owners
  and data; the endpoints of the target's executor are the same in both, and their incoming
  payloads differ by what the events it does not know wrote. A step of an event it does not know
  keeps this, and so does a known commit, whose two records differ only in their reads'
  remainders.
-/

import Entelia.Distributed.DistributedExecution
import Entelia.Execution.Proofs.Shift
import Entelia.Execution.Proofs.StateUpdate
import Entelia.Execution.Proofs.WriteCommutation

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-! ## One step on one state -/

theorem stepChannel_iff_touches {t : GlobalStep U E C} {c : E} (h : ∀ a, t ≠ .terminate a) :
    StepChannel t c ↔ Touches t c := by
  cases t with
  | terminate a => exact absurd rfl (h a)
  | _ => exact Iff.rfl

theorem touches_of_stepChannel {t : GlobalStep U E C} {c : E} (h : StepChannel t c) : Touches t c := by
  cases t with
  | terminate => exact h.elim
  | _ => exact h

/-- A step changes owners only on the channels it names, and a read or a write none. -/
theorem ownerOf_apply_of_not {M : RawState4 U E C} {t : GlobalStep U E C} {p : Endpoint E}
    (h : StepChannel t p.channel → ReadsOrWrites t) : ownerOf (apply M t) p = ownerOf M p := by
  obtain ⟨g, m⟩ := M
  cases t with
  | compute a d' => exact ownerOf_data g m _ p
  | write p' d v =>
    by_cases hp : p'.channel ∈ g.L
    · simp only [apply, hp, ↓reduceDIte]
      exact (ownerOf_data _ m _ p).trans (ownerOf_updatePayload g m _ _ p)
    · simp only [apply, hp, ↓reduceDIte]
  | read p' u v =>
    by_cases hp : p'.channel ∈ g.L
    · simp only [apply, hp, ↓reduceDIte]
      split
      · exact (ownerOf_data _ m _ p).trans (ownerOf_updatePayload g m _ _ p)
      · rfl
    · simp only [apply, hp, ↓reduceDIte]
  | spawn a b v e σ =>
    have hne : p.channel ≠ e := fun he => (h he).elim
    show ownerOf (g.addChannelOrient σ e a b, m.insert b v) p = _
    rw [ownerOf_data _ m, ownerOf_addChannelOrient]
    by_cases hp : p.channel ∈ g.L
    · simp [hp]
    · simp only [hp, if_false, hne]; unfold ownerOf; simp [hp]
  | duplicate a b q f σ =>
    have hne : p.channel ≠ f := fun he => (h (.inr he)).elim
    show ownerOf (g.addChannelOrient σ f a b, m) p = _
    rw [ownerOf_addChannelOrient]
    by_cases hp : p.channel ∈ g.L
    · simp [hp]
    · simp only [hp, if_false, hne]; unfold ownerOf; simp [hp]
  | transfer p' q b =>
    have hne : p ≠ p' := fun he => (h (.inl (by rw [he]))).elim
    by_cases hp : p'.channel ∈ g.L
    · simp only [apply, hp, ↓reduceDIte]
      rw [ownerOf_reassign]; simp [hne]
    · simp only [apply, hp, ↓reduceDIte]
  | close e =>
    have hne : p.channel ≠ e := fun he => (h he).elim
    show ownerOf (g.removeChannel e, m) p = _
    rw [ownerOf_removeChannel]; simp [hne]
  | terminate a => exact ownerOf_data g m _ p

/-- A step changes payloads only on the channels it names. -/
theorem payloadOf_apply_of_not {M : RawState4 U E C} {t : GlobalStep U E C} {p : Endpoint E}
    (h : ¬ StepChannel t p.channel) : payloadOf (apply M t) p = payloadOf M p := by
  obtain ⟨g, m⟩ := M
  cases t with
  | compute a d' => exact payloadOf_data g m _ p
  | write p' d v =>
    have hne : p ≠ p' := fun he => h (by rw [he]; rfl)
    by_cases hp : p'.channel ∈ g.L
    · simp only [apply, hp, ↓reduceDIte]
      rw [payloadOf_data _ m, payloadOf_updatePayload]; simp [hne]
    · simp only [apply, hp, ↓reduceDIte]
  | read p' u v =>
    have hne : p ≠ p' := fun he => h (by rw [he]; rfl)
    by_cases hp : p'.channel ∈ g.L
    · simp only [apply, hp, ↓reduceDIte]
      split
      · rw [payloadOf_data _ m, payloadOf_updatePayload]; simp [hne]
      · rfl
    · simp only [apply, hp, ↓reduceDIte]
  | spawn a b v e σ =>
    have hne : p.channel ≠ e := fun he => h he
    show payloadOf (g.addChannelOrient σ e a b, m.insert b v) p = _
    rw [payloadOf_data _ m, payloadOf_addChannelOrient]
    by_cases hp : p.channel ∈ g.L
    · simp [hp]
    · simp only [hp, if_false, hne]; unfold payloadOf; simp [hp]
  | duplicate a b q f σ =>
    have hne : p.channel ≠ f := fun he => h (.inr he)
    show payloadOf (g.addChannelOrient σ f a b, m) p = _
    rw [payloadOf_addChannelOrient]
    by_cases hp : p.channel ∈ g.L
    · simp [hp]
    · simp only [hp, if_false, hne]; unfold payloadOf; simp [hp]
  | transfer p' q b =>
    by_cases hp : p'.channel ∈ g.L
    · simp only [apply, hp, ↓reduceDIte]
      exact payloadOf_reassign g m _ _ p
    · simp only [apply, hp, ↓reduceDIte]
  | close e =>
    have hne : p.channel ≠ e := fun he => h he
    show payloadOf (g.removeChannel e, m) p = _
    rw [payloadOf_removeChannel]; simp [hne]
  | terminate a => exact payloadOf_data g m _ p

/-- A step changes data only at the executors of its footprint. -/
instance footprintExecutors_decidable (M : RawState4 U E C) (t : GlobalStep U E C) (y : U) :
    Decidable ((footprint M t).executors y) := by
  cases t <;> dsimp only [footprint] <;> infer_instance

theorem lookup_apply_of_not {M : RawState4 U E C} {t : GlobalStep U E C} {y : U}
    (h : ¬ (footprint M t).executors y) : (apply M t).2.lookup y = M.2.lookup y := by
  obtain ⟨g, m⟩ := M
  cases t with
  | compute a d' =>
    have hne : y ≠ a := h
    show (m.insert a d').lookup y = _; simp [hne]
  | write p d v =>
    by_cases hp : p.channel ∈ g.L
    · simp only [apply, hp, ↓reduceDIte]
      have hne : y ≠ g.o ⟨p, hp⟩ := fun he => h (by
        show ownerOf (g, m) p = some y
        unfold ownerOf; simp [hp, he])
      show (m.insert _ d).lookup y = _; simp [hne]
    · simp only [apply, hp, ↓reduceDIte]
  | read p u v =>
    by_cases hp : p.channel ∈ g.L
    · simp only [apply, hp, ↓reduceDIte]
      split
      · have hne : y ≠ g.o (LiveEndpoint.dual ⟨p, hp⟩) := fun he => h (by
          show ownerOf (g, m) p.dual = some y
          unfold ownerOf
          have hpd : p.dual.channel ∈ g.L := hp
          simp only [hpd, ↓reduceDIte, Option.some.injEq]
          rw [he]; rfl)
        show (m.insert _ _).lookup y = _; simp [hne]
      · rfl
    · simp only [apply, hp, ↓reduceDIte]
  | spawn a b v e σ =>
    have hne : y ≠ b := fun he => h (.inr he)
    show (m.insert b v).lookup y = _; simp [hne]
  | duplicate => rfl
  | transfer p q b =>
    by_cases hp : p.channel ∈ g.L <;> simp only [apply, hp, ↓reduceDIte]
  | close => rfl
  | terminate a =>
    have hne : y ≠ a := h
    show (m.erase a).lookup y = _; simp [hne]

/-- A step changes data only at its actor and the executors it creates or ends. -/
theorem lookup_apply_of_ne {M : RawState4 U E C} {t : GlobalStep U E C} {y : U}
    (ha : actor M t ≠ some y) (hc : ¬ CreatesOrEnds t y) : (apply M t).2.lookup y = M.2.lookup y := by
  apply lookup_apply_of_not
  cases t with
  | compute a d' => exact fun h => ha (by rw [h]; rfl)
  | write p d v => exact fun h => ha h
  | read p u v => exact fun h => ha h
  | spawn a b v e σ =>
    rintro (h | h)
    · exact ha (by rw [h]; rfl)
    · exact hc h
  | duplicate => exact id
  | transfer => exact id
  | close => exact id
  | terminate a => exact fun h => hc h

/-- A write adds to the payload it writes, whether or not its channel is live. -/
theorem payloadOf_apply_write {M : RawState4 U E C} {p' : Endpoint E} {d v : C} (p : Endpoint E) :
    payloadOf (apply M (.write p' d v)) p = if p = p' then (payloadOf M p).map (· + v) else payloadOf M p := by
  obtain ⟨g, m⟩ := M
  by_cases hp : p'.channel ∈ g.L
  · simp only [apply, hp, ↓reduceDIte]
    rw [payloadOf_data _ m, payloadOf_updatePayload]
    by_cases he : p = p'
    · subst he; simp [payloadOf, hp]
    · simp [he]
  · simp only [apply, hp, ↓reduceDIte]
    by_cases he : p = p'
    · subst he; simp [payloadOf, hp]
    · simp [he]

/-- A read leaves its remainder in the payload it reads. -/
theorem payloadOf_apply_read {ℓ : C → C → Prop} {M : RawState4 U E C} {p' : Endpoint E} {u v : C}
    (hl : LegalStep ℓ M (.read p' u v)) (p : Endpoint E) :
    payloadOf (apply M (.read p' u v)) p = if p = p' then some u else payloadOf M p := by
  obtain ⟨g, m⟩ := M
  obtain ⟨hp, _, d, hd⟩ := hl
  simp only [apply, hp, ↓reduceDIte]
  split
  · show payloadOf (g.updatePayload ⟨p', hp⟩ u, _) p = _
    rw [payloadOf_data _ m, payloadOf_updatePayload]
  · rename_i hn
    rw [hd] at hn
    cases hn

theorem payloadOf_apply_new {M : RawState4 U E C} {t : GlobalStep U E C} {p : Endpoint E}
    (hn : p.channel ∉ M.1.L) (hl : (apply M t).1.L = M.1.L ∨ ¬ StepChannel t p.channel ∨
      ∃ a b v σ, t = .spawn a b v p.channel σ ∨ ∃ q, t = .duplicate a b q p.channel σ) :
    payloadOf (apply M t) p = none ∨ payloadOf (apply M t) p = some 0 := by
  rcases hl with hl | hl | ⟨a, b, v, σ, rfl | ⟨q, rfl⟩⟩
  · left; unfold payloadOf; simp [hl, hn]
  · left; rw [payloadOf_apply_of_not hl]; unfold payloadOf; simp [hn]
  · right
    obtain ⟨g, m⟩ := M
    show payloadOf (g.addChannelOrient σ p.channel a b, m.insert b v) p = _
    rw [payloadOf_data _ m, payloadOf_addChannelOrient]; simp [hn]
  · right
    obtain ⟨g, m⟩ := M
    show payloadOf (g.addChannelOrient σ p.channel a b, m) p = _
    rw [payloadOf_addChannelOrient]; simp [hn]

/-- An owner before a step is the owner after it, unless the step names the channel otherwise
    than by a read or a write. -/
theorem ownerOf_apply_kept {M : RawState4 U E C} {t : GlobalStep U E C} {p : Endpoint E} {x : U}
    (h : ownerOf M p = some x) :
    ownerOf (apply M t) p = some x ∨ (StepChannel t p.channel ∧ ¬ ReadsOrWrites t) := by
  by_cases hr : ReadsOrWrites t
  · exact .inl ((ownerOf_apply_of_not fun _ => hr).trans h)
  · by_cases hs : StepChannel t p.channel
    · exact .inr ⟨hs, hr⟩
    · exact .inl ((ownerOf_apply_of_not fun h' => absurd h' hs).trans h)

/-- An owner after a legal step owned the endpoint before, or is the step's actor, an executor it
    creates, or the owner of the peer of an endpoint the step names otherwise than by a read or a
    write (the target of a transfer or a duplication). -/
theorem ownerOf_apply_new {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {p : Endpoint E}
    {x b : U} (hl : LegalStep ℓ M t) (ha : actor M t = some b) (h : ownerOf (apply M t) p = some x) :
    ownerOf M p = some x ∨ x = b ∨ CreatesOrEnds t x ∨
      ∃ q : Endpoint E, StepChannel t q.channel ∧ ¬ ReadsOrWrites t ∧ ownerOf M q.dual = some x := by
  obtain ⟨g, m⟩ := M
  cases t with
  | compute a' d' =>
    rw [ownerOf_apply_of_not (t := .compute a' d') (fun h' => absurd h' (by simp [StepChannel, Touches]))] at h
    exact .inl h
  | write p' d v => rw [ownerOf_apply_of_not (t := .write p' d v) (fun _ => trivial)] at h; exact .inl h
  | read p' u v => rw [ownerOf_apply_of_not (t := .read p' u v) (fun _ => trivial)] at h; exact .inl h
  | terminate a' =>
    rw [ownerOf_apply_of_not (t := .terminate a') (fun h' => absurd h' (by simp [StepChannel]))] at h
    exact .inl h
  | spawn a c v e σ =>
    have hab : a = b := Option.some.inj ha
    change ownerOf (g.addChannelOrient σ e a c, m.insert c v) p = some x at h
    rw [ownerOf_data _ m, ownerOf_addChannelOrient] at h
    by_cases hp : p.channel ∈ g.L
    · simp only [hp, if_true] at h; exact .inl h
    · by_cases he : p.channel = e
      · rw [if_neg hp, if_pos he, Option.some.injEq] at h
        obtain ⟨_, s⟩ := p
        cases σ <;> cases s <;> simp only [newOwner] at h <;> subst h <;>
          first | exact .inr (.inl hab) | exact .inr (.inr (.inl rfl))
      · simp [hp, he] at h
  | duplicate a c q f σ =>
    obtain ⟨hq, _, hqc, _⟩ := hl
    have hab : a = b := Option.some.inj ha
    change ownerOf (g.addChannelOrient σ f a c, m) p = some x at h
    rw [ownerOf_addChannelOrient] at h
    by_cases hp : p.channel ∈ g.L
    · simp only [hp, if_true] at h; exact .inl h
    · by_cases he : p.channel = f
      · rw [if_neg hp, if_pos he, Option.some.injEq] at h
        have hqd : ownerOf (g, m) q.dual = some c := by
          unfold ownerOf
          have : q.dual.channel ∈ g.L := hq
          simp only [this, ↓reduceDIte, Option.some.injEq]; exact hqc
        obtain ⟨_, s⟩ := p
        cases σ <;> cases s <;> simp only [newOwner] at h <;> subst h <;>
          first | exact .inr (.inl hab) | exact .inr (.inr (.inr ⟨q, .inl rfl, id, hqd⟩))
      · simp [hp, he] at h
  | transfer p' q c =>
    obtain ⟨hp', hq, _, hqc⟩ := hl
    simp only [apply, hp', ↓reduceDIte] at h
    rw [ownerOf_reassign] at h
    by_cases he : p = p'
    · simp only [he, if_true, Option.some.injEq] at h
      subst h
      have hqd : ownerOf (g, m) q.dual = some c := by
        unfold ownerOf
        have : q.dual.channel ∈ g.L := hq
        simp only [this, ↓reduceDIte, Option.some.injEq]; exact hqc
      exact .inr (.inr (.inr ⟨q, .inr rfl, id, hqd⟩))
    · simp only [show (p = (⟨p', hp'⟩ : LiveEndpoint g.L).val) ↔ False from ⟨fun h' => he h', False.elim⟩,
        if_false] at h
      exact .inl h
  | close e =>
    change ownerOf (g.removeChannel e, m) p = some x at h
    rw [ownerOf_removeChannel] at h
    by_cases he : p.channel = e
    · simp [he] at h
    · simp only [he, if_false] at h; exact .inl h

theorem writesTo_cons_write (q p : Endpoint E) (d v : C) (w : List (GlobalStep U E C)) :
    writesTo q (.write p d v :: w) = (if p = q then v else 0) + writesTo q w := rfl

theorem writesTo_cons_of_not_write (q : Endpoint E) {t : GlobalStep U E C} (ht : ¬ IsWrite t)
    (w : List (GlobalStep U E C)) : writesTo q (t :: w) = writesTo q w := by
  cases t with
  | write => exact absurd trivial ht
  | _ => rfl

/-! ## The relation -/

/-- What the run on all the events (`M'`) shares with the run on the events the target knows
    (`M`): owners on the channels `Ch`, data at the executors `Y`, the endpoints of the target's
    executor `a₀`, and their incoming payloads up to an amount of `Z`. -/
structure PairRel (Ch : E → Prop) (Y : U → Prop) (a0 : Option U) (Z : Endpoint E → C → Prop)
    (M M' : RawState4 U E C) : Prop where
  owner : ∀ p, Ch p.channel → ownerOf M' p = ownerOf M p
  data : ∀ y, Y y → M'.2.lookup y = M.2.lookup y
  owned : ∀ a, a0 = some a → ∀ p, ownerOf M' p = some a ↔ ownerOf M p = some a
  payload : ∀ a, a0 = some a → ∀ p, ownerOf M p = some a →
    ∃ z, Z p.dual z ∧ payloadOf M' p.dual = (payloadOf M p.dual).map (· + z)

theorem PairRel.mono {Ch Ch' : E → Prop} {Y Y' : U → Prop} {a0 : Option U} {Z Z' : Endpoint E → C → Prop}
    {M M' : RawState4 U E C} (h : PairRel Ch Y a0 Z M M') (hc : ∀ c, Ch' c → Ch c) (hy : ∀ y, Y' y → Y y)
    (hZ : ∀ q z, Z q z → Z' q z) : PairRel Ch' Y' a0 Z' M M' :=
  ⟨fun p hp => h.owner p (hc _ hp), fun y hy' => h.data y (hy y hy'), h.owned,
   fun a ha p hp => let ⟨z, hz, he⟩ := h.payload a ha p hp; ⟨z, hZ _ _ hz, he⟩⟩

/-- A step of an event the target does not know, applied in the run on all the events only,
    keeps the relation. `Z` is reached after the rest `rest` of its record. -/
theorem pairRel_dropped_step {ℓ : C → C → Prop} {Ch : E → Prop} {Y : U → Prop} {a0 : Option U}
    {Z : Endpoint E → C → Prop} {M M' : RawState4 U E C} {t : GlobalStep U E C} {rest : List (GlobalStep U E C)}
    {b : U} (h : PairRel Ch Y a0 (fun q z => Z q (z + writesTo q (t :: rest))) M M')
    (hl : LegalStep ℓ M' t) (ha : actor M' t = some b) (hb : ¬ Y b) (hc : ∀ y, CreatesOrEnds t y → ¬ Y y)
    (hrw : ∀ c, Ch c → StepChannel t c → ReadsOrWrites t)
    (hown : ∀ a p, a0 = some a → ownerOf M p = some a → Ch p.channel) (hY : ∀ a, a0 = some a → Y a) :
    PairRel Ch Y a0 (fun q z => Z q (z + writesTo q rest)) M (apply M' t) := by
  refine ⟨fun p hp => (ownerOf_apply_of_not (hrw _ hp)).trans (h.owner p hp),
    fun y hy => (lookup_apply_of_ne (fun e => hb (by rw [ha] at e; cases e; exact hy))
      (fun hcy => hc y hcy hy)).trans (h.data y hy), fun a ha0 p => ⟨fun ho => ?_, fun ho => ?_⟩, ?_⟩
  · rcases ownerOf_apply_new hl ha ho with ho' | rfl | hcr | ⟨q, hq, hnrw, hqo⟩
    · exact (h.owned a ha0 p).1 ho'
    · exact absurd (hY _ ha0) hb
    · exact absurd (hY _ ha0) (hc _ hcr)
    · exact absurd (hrw _ (hown a q.dual ha0 ((h.owned a ha0 q.dual).1 hqo)) hq) hnrw
  · rcases ownerOf_apply_kept (t := t) ((h.owned a ha0 p).2 ho) with ho' | ⟨hs, hnrw⟩
    · exact ho'
    · exact absurd (hrw _ (hown a p ha0 ho) hs) hnrw
  · intro a ha0 p hp
    obtain ⟨z, hz, hpz⟩ := h.payload a ha0 p hp
    have hch : Ch p.dual.channel := hown a p ha0 hp
    cases t with
    | write p' d v =>
      rw [payloadOf_apply_write]
      by_cases he : p.dual = p'
      · refine ⟨z + v, ?_, by rw [if_pos he, hpz]; cases payloadOf M p.dual <;> simp [CommMonoid.add_assoc]⟩
        rw [writesTo_cons_write, if_pos he.symm] at hz
        simpa only [CommMonoid.add_assoc] using hz
      · refine ⟨z, ?_, by rw [if_neg he, hpz]⟩
        rw [writesTo_cons_write, if_neg (Ne.symm he), CommMonoid.zero_add] at hz
        exact hz
    | read p' u v =>
      by_cases he : p.dual = p'
      · subst he
        have : actor M' (.read p.dual u v) = some a := by
          show ownerOf M' p.dual.dual = some a
          rw [Endpoint.dual_dual]; exact (h.owned a ha0 p).2 hp
        rw [ha] at this; cases this
        exact absurd (hY _ ha0) hb
      · rw [payloadOf_apply_read hl, if_neg he]
        exact ⟨z, by rwa [writesTo_cons_of_not_write _ (by simp [IsWrite])] at hz, hpz⟩
    | _ =>
      refine ⟨z, by rwa [writesTo_cons_of_not_write _ (by simp [IsWrite])] at hz, ?_⟩
      rw [payloadOf_apply_of_not (fun hs => absurd (hrw _ hch hs) (by simp [ReadsOrWrites])), hpz]

/-- The steps of an event the target does not know keep the relation. -/
theorem pairRel_dropped_path {ℓ : C → C → Prop} {Ch : E → Prop} {Y : U → Prop} {a0 : Option U}
    {Z : Endpoint E → C → Prop} {M : RawState4 U E C} {b : U} (hb : ¬ Y b)
    (hown : ∀ a p, a0 = some a → ownerOf M p = some a → Ch p.channel) (hY : ∀ a, a0 = some a → Y a) :
    ∀ {M' : RawState4 U E C} {w : List (GlobalStep U E C)},
      PairRel Ch Y a0 (fun q z => Z q (z + writesTo q w)) M M' → ExecutionPath ℓ b M' w →
      (∀ t ∈ w, ∀ y, CreatesOrEnds t y → ¬ Y y) → (∀ t ∈ w, ∀ c, Ch c → StepChannel t c → ReadsOrWrites t) →
      PairRel Ch Y a0 Z M (applyPath M' w)
  | _, [], h, _, _, _ => h.mono (fun _ h' => h') (fun _ h' => h') (fun q z hz => by
      simpa only [writesTo, CommMonoid.add_zero] using hz)
  | M', t :: w, h, ⟨hl, ha, hw⟩, hc, hrw =>
    pairRel_dropped_path (M' := apply M' t) (w := w) hb hown hY
      (pairRel_dropped_step h hl ha hb (hc t (List.mem_cons_self ..)) (fun c hc' => hrw t (List.mem_cons_self ..) c hc')
        hown hY)
      hw (fun t' ht' => hc t' (List.mem_cons_of_mem _ ht')) (fun t' ht' => hrw t' (List.mem_cons_of_mem _ ht'))

/-! ## A step of a known commit, in both runs -/

/-- A transfer gives away an endpoint of `R`'s peers. -/
def TransfersAt (R : Endpoint E → Prop) : GlobalStep U E C → Prop
  | .transfer p _ _ => R p.dual
  | _ => True

theorem stepChannel_shiftStep (Δ : Endpoint E → C) (t : GlobalStep U E C) (c : E) :
    StepChannel (shiftStep Δ t) c ↔ StepChannel t c := by
  cases t <;> exact Iff.rfl

theorem footprint_executors_shiftStep {D : Domain U E} {R : Endpoint E → Prop} {Δ : Endpoint E → C}
    {M M' : RawState4 U E C} {t : GlobalStep U E C} {y : U} (hS : ShiftedAt D R Δ M M')
    (hs : (footprint M t).Subset D) (h : (footprint M' (shiftStep Δ t)).executors y) :
    (footprint M t).executors y := by
  cases t with
  | write p d v =>
    show ownerOf M p = some y
    rw [← hS.owner p (hs.1 _ rfl)]; exact h
  | read p u v =>
    show ownerOf M p.dual = some y
    rw [← hS.owner p.dual (hs.1 _ rfl)]; exact h
  | _ => exact h

theorem ownerOf_apply_transfer_ne {M : RawState4 U E C} {p p' q : Endpoint E} {c : U} (he : p ≠ p') :
    ownerOf (apply M (.transfer p' q c)) p = ownerOf M p := by
  obtain ⟨g, m⟩ := M
  by_cases hp : p'.channel ∈ g.L
  · simp only [apply, hp, ↓reduceDIte]; rw [ownerOf_reassign]; simp [he]
  · simp only [apply, hp, ↓reduceDIte]

theorem payloadOf_apply_transfer {M : RawState4 U E C} {p' q : Endpoint E} {c : U} (p : Endpoint E) :
    payloadOf (apply M (.transfer p' q c)) p = payloadOf M p := by
  obtain ⟨g, m⟩ := M
  by_cases hp : p'.channel ∈ g.L
  · simp only [apply, hp, ↓reduceDIte]; exact payloadOf_reassign g m _ _ p
  · simp only [apply, hp, ↓reduceDIte]

theorem apply_duplicate_ne {M : RawState4 U E C} {a b : U} {q : Endpoint E} {f : E} {σ : Sign} {p : Endpoint E}
    (he : p.channel ≠ f) :
    ownerOf (apply M (.duplicate a b q f σ)) p = ownerOf M p ∧ payloadOf (apply M (.duplicate a b q f σ)) p = payloadOf M p := by
  obtain ⟨g, m⟩ := M
  refine ⟨?_, ?_⟩
  · show ownerOf (g.addChannelOrient σ f a b, m) p = _
    rw [ownerOf_addChannelOrient]
    by_cases hp : p.channel ∈ g.L
    · simp [hp]
    · simp only [hp, if_false, he]; unfold ownerOf; simp [hp]
  · show payloadOf (g.addChannelOrient σ f a b, m) p = _
    rw [payloadOf_addChannelOrient]
    by_cases hp : p.channel ∈ g.L
    · simp [hp]
    · simp only [hp, if_false, he]; unfold payloadOf; simp [hp]

theorem payloadOf_apply_alloc {M : RawState4 U E C} {t : GlobalStep U E C} {p : Endpoint E}
    (hn : p.channel ∉ M.1.L)
    (ht : (∃ a b v σ, t = .spawn a b v p.channel σ) ∨ ∃ a b q σ, t = .duplicate a b q p.channel σ) :
    payloadOf (apply M t) p = some 0 := by
  obtain ⟨g, m⟩ := M
  rcases ht with ⟨a, b, v, σ, rfl⟩ | ⟨a, b, q, σ, rfl⟩
  · show payloadOf (g.addChannelOrient σ p.channel a b, m.insert b v) p = _
    rw [payloadOf_data _ m, payloadOf_addChannelOrient]; simp [hn]
  · show payloadOf (g.addChannelOrient σ p.channel a b, m) p = _
    rw [payloadOf_addChannelOrient]; simp [hn]

/-- A step of a known commit, taken in both runs, in the run on all the events with its read
    keeping `Δ` more: it is legal there and keeps both relations. -/
theorem pairRel_kept_step {ℓ : C → C → Prop} {D : Domain U E} {R : Endpoint E → Prop} {Δ : Endpoint E → C}
    {Ch : E → Prop} {Y : U → Prop} {a0 : Option U} {Z : Endpoint E → C → Prop} {M M' : RawState4 U E C}
    {t : GlobalStep U E C} (hS : ShiftedAt D R Δ M M') (h : PairRel Ch Y a0 Z M M')
    (hs : (footprint M t).Subset D) (hl : LegalStep ℓ M t) (hk : KeepsShift Δ t) (hr : ReadsAt R t)
    (htr : TransfersAt R t) (hZ : ∀ q, Z q (Δ q)) (hZ0 : ∀ q, Z q 0) :
    LegalStep ℓ M' (shiftStep Δ t) ∧ actor M' (shiftStep Δ t) = actor M t ∧
      ShiftedAt D R Δ (apply M t) (apply M' (shiftStep Δ t)) ∧
      PairRel Ch Y a0 Z (apply M t) (apply M' (shiftStep Δ t)) := by
  obtain ⟨hl', ha', hS'⟩ := shift_step_at hS hs hl hk hr
  have hD : ∀ c, StepChannel t c → D.channels c :=
    fun c hc => hs.1 _ ((footprint_channels_iff M t c).2 (touches_of_stepChannel hc))
  have hown' : ∀ p, ¬ StepChannel t p.channel →
      ownerOf (apply M t) p = ownerOf M p ∧ ownerOf (apply M' (shiftStep Δ t)) p = ownerOf M' p :=
    fun p hp => ⟨ownerOf_apply_of_not fun hc => absurd hc hp,
      ownerOf_apply_of_not fun hc => absurd ((stepChannel_shiftStep Δ t _).1 hc) hp⟩
  refine ⟨hl', ha', hS', fun p hp => ?_, fun y hy => ?_, fun a ha0 p => ?_, ?_⟩
  · by_cases hsc : StepChannel t p.channel
    · exact hS'.owner p (hD _ hsc)
    · rw [(hown' p hsc).1, (hown' p hsc).2]; exact h.owner p hp
  · by_cases hFy : (footprint M t).executors y
    · exact hS'.data y (hs.2 _ hFy)
    · rw [lookup_apply_of_not (fun hf => hFy (footprint_executors_shiftStep hS hs hf)),
        lookup_apply_of_not hFy]
      exact h.data y hy
  · by_cases hsc : StepChannel t p.channel
    · rw [hS'.owner p (hD _ hsc)]
    · rw [(hown' p hsc).1, (hown' p hsc).2]; exact h.owned a ha0 p
  · intro a ha0 p hp
    by_cases hsc : StepChannel t p.channel
    case neg =>
      have ho : ownerOf M p = some a := (ownerOf_apply_of_not (fun h' => absurd h' hsc)).symm.trans hp
      obtain ⟨z, hz, hpz⟩ := h.payload a ha0 p ho
      have hsc' : ¬ StepChannel (shiftStep Δ t) p.dual.channel := by
        rw [stepChannel_shiftStep]; exact hsc
      exact ⟨z, hz, by rw [payloadOf_apply_of_not hsc', payloadOf_apply_of_not (p := p.dual) hsc, hpz]⟩
    have hDp : D.channels p.channel := hD _ hsc
    cases t with
    | compute => exact hsc.elim
    | terminate => exact hsc.elim
    | write p' d v =>
      have ho : ownerOf M p = some a := (ownerOf_apply_of_not (t := .write p' d v) (fun _ => trivial)).symm.trans hp
      obtain ⟨z, hz, hpz⟩ := h.payload a ha0 p ho
      refine ⟨z, hz, ?_⟩
      show payloadOf (apply M' (.write p' d v)) p.dual = _
      rw [payloadOf_apply_write, payloadOf_apply_write, hpz]
      split
      · cases payloadOf M p.dual <;>
          simp only [Option.map_none, Option.map_some, CommMonoid.add_assoc, CommMonoid.add_comm z v]
      · rfl
    | read p' u v =>
      have ho : ownerOf M p = some a := (ownerOf_apply_of_not (t := .read p' u v) (fun _ => trivial)).symm.trans hp
      by_cases he : p.dual = p'
      · subst he
        exact ⟨Δ p.dual, hZ _, hS'.payload p.dual hDp hr⟩
      · obtain ⟨z, hz, hpz⟩ := h.payload a ha0 p ho
        refine ⟨z, hz, ?_⟩
        show payloadOf (apply M' (.read p' (u + Δ p') v)) p.dual = _
        rw [payloadOf_apply_read hl', payloadOf_apply_read hl, if_neg he, if_neg he, hpz]
    | spawn a' b' v e σ =>
      have hn : p.dual.channel ∉ M.1.L := by obtain ⟨_, _, _, he⟩ := hl; rw [show p.dual.channel = e from hsc]; exact he
      have hn' : p.dual.channel ∉ M'.1.L := by
        obtain ⟨_, _, _, he⟩ := hl'; rw [show p.dual.channel = e from hsc]; exact he
      refine ⟨0, hZ0 _, ?_⟩
      show payloadOf (apply M' (.spawn a' b' v e σ)) p.dual = _
      have hsc' : e = p.dual.channel := hsc.symm
      subst hsc'
      rw [payloadOf_apply_alloc hn' (.inl ⟨_, _, _, _, rfl⟩), payloadOf_apply_alloc hn (.inl ⟨_, _, _, _, rfl⟩)]
      simp [CommMonoid.add_zero]
    | duplicate a' b' q f σ =>
      by_cases hf : p.channel = f
      · have hn : p.dual.channel ∉ M.1.L := by obtain ⟨_, _, _, he⟩ := hl; rw [show p.dual.channel = f from hf]; exact he
        have hn' : p.dual.channel ∉ M'.1.L := by
          obtain ⟨_, _, _, he⟩ := hl'; rw [show p.dual.channel = f from hf]; exact he
        refine ⟨0, hZ0 _, ?_⟩
        show payloadOf (apply M' (.duplicate a' b' q f σ)) p.dual = _
        have hf' : f = p.dual.channel := hf.symm
        subst hf'
        rw [payloadOf_apply_alloc hn' (.inr ⟨_, _, _, _, rfl⟩), payloadOf_apply_alloc hn (.inr ⟨_, _, _, _, rfl⟩)]
        simp [CommMonoid.add_zero]
      · have ho : ownerOf M p = some a := (apply_duplicate_ne hf).1.symm.trans hp
        obtain ⟨z, hz, hpz⟩ := h.payload a ha0 p ho
        exact ⟨z, hz, by
          show payloadOf (apply M' (.duplicate a' b' q f σ)) p.dual = _
          rw [(apply_duplicate_ne (p := p.dual) hf).2, (apply_duplicate_ne (p := p.dual) hf).2, hpz]⟩
    | transfer p' q c =>
      by_cases he : p = p'
      · subst he
        exact ⟨Δ p.dual, hZ _, hS'.payload p.dual hDp htr⟩
      · have ho : ownerOf M p = some a := (ownerOf_apply_transfer_ne he).symm.trans hp
        obtain ⟨z, hz, hpz⟩ := h.payload a ha0 p ho
        exact ⟨z, hz, by
          show payloadOf (apply M' (.transfer p' q c)) p.dual = _
          rw [payloadOf_apply_transfer, payloadOf_apply_transfer, hpz]⟩
    | close e =>
      exfalso
      obtain ⟨g, m⟩ := M
      change ownerOf (g.removeChannel e, m) p = some a at hp
      rw [ownerOf_removeChannel, if_pos (show p.channel = e from hsc)] at hp
      cases hp

/-- `terminate`, applied in both runs, keeps both relations; it is legal in the run on all the
    events when the target's executor ends. -/
theorem pairRel_terminate {ℓ : C → C → Prop} {D : Domain U E} {R : Endpoint E → Prop} {Δ : Endpoint E → C}
    {Ch : E → Prop} {Y : U → Prop} {a0 : Option U} {Z : Endpoint E → C → Prop} {M M' : RawState4 U E C} {a : U}
    (hS : ShiftedAt D R Δ M M') (h : PairRel Ch Y a0 Z M M') (hl : LegalStep ℓ M (.terminate a)) (ha : D.executors a) :
    ShiftedAt D R Δ (apply M (.terminate a)) (apply M' (.terminate a)) ∧
      PairRel Ch Y a0 Z (apply M (.terminate a)) (apply M' (.terminate a)) ∧
      (a0 = some a → LegalStep ℓ M' (.terminate a)) := by
  obtain ⟨g, m⟩ := M
  obtain ⟨g', m'⟩ := M'
  refine ⟨⟨fun p hp => hS.owner p hp, fun p hp hr => hS.payload p hp hr, fun y hy => ?_⟩,
    ⟨fun p hp => h.owner p hp, fun y hy => ?_, fun b hb p => h.owned b hb p, fun b hb p hp => h.payload b hb p hp⟩,
    fun ha0 => ⟨?_, ?_⟩⟩
  · show (m'.erase a).lookup y = (m.erase a).lookup y
    simp only [FinMap.lookup_erase]; split
    · rfl
    · exact hS.data y hy
  · show (m'.erase a).lookup y = (m.erase a).lookup y
    simp only [FinMap.lookup_erase]; split
    · rfl
    · exact h.data y hy
  · obtain ⟨hd, _⟩ := hl
    rw [FinMap.mem_dom] at hd ⊢
    show (m'.lookup a).isSome = true
    rw [show m'.lookup a = m.lookup a from hS.data a ha]; exact hd
  · obtain ⟨_, ho⟩ := hl
    ext p
    refine ⟨fun hp => ?_, fun hp => absurd hp (FinSet.not_mem_empty _)⟩
    obtain ⟨hp, hpa⟩ := SharedState.mem_ownedEndpoints_iff.1 hp
    have h1 : ownerOf (g', m') p = some a := ownerOf_eq_some.2 ⟨hp, hpa⟩
    obtain ⟨hq, hqa⟩ := ownerOf_eq_some.1 ((h.owned a ha0 p).1 h1)
    have hmem : p ∈ g.ownedEndpoints a := SharedState.mem_ownedEndpoints_iff.2 ⟨hq, hqa⟩
    rw [show g.ownedEndpoints a = _ from ho] at hmem
    exact absurd hmem (FinSet.not_mem_empty _)

/-- The steps of a known commit, taken in both runs, in the run on all the events with its reads
    keeping `Δ` more: both relations are kept, and the shifted steps are an execution there when
    the only executor they end is the target's. -/
theorem pairRel_kept_path {ℓ : C → C → Prop} {D : Domain U E} {R : Endpoint E → Prop} {Δ : Endpoint E → C}
    {Ch : E → Prop} {Y : U → Prop} {a0 : Option U} {Z : Endpoint E → C → Prop} {a : U}
    (hZ : ∀ q, Z q (Δ q)) (hZ0 : ∀ q, Z q 0) (ha : D.executors a) :
    ∀ {M M' : RawState4 U E C} {w : List (GlobalStep U E C)},
      ShiftedAt D R Δ M M' → PairRel Ch Y a0 Z M M' → ExecutionPath ℓ a M w →
      (∀ (k : Nat) t, w[k]? = some t → (∀ x, t ≠ .terminate x) → (footprint (applyPath M (w.take k)) t).Subset D) →
      (∀ t ∈ w, KeepsShift Δ t) → (∀ t ∈ w, ReadsAt R t) → (∀ t ∈ w, TransfersAt R t) →
      ShiftedAt D R Δ (applyPath M w) (applyPath M' (shiftReads Δ w)) ∧
        PairRel Ch Y a0 Z (applyPath M w) (applyPath M' (shiftReads Δ w)) ∧
        ((∀ x, .terminate x ∈ w → a0 = some x) → ExecutionPath ℓ a M' (shiftReads Δ w))
  | _, _, [], hS, h, _, _, _, _, _ => ⟨hS, h, fun _ => trivial⟩
  | M, M', t :: w, hS, h, ⟨hl, hat, hw⟩, hs, hk, hr, htr => by
    have hs' : ∀ (k : Nat) t', w[k]? = some t' → (∀ x, t' ≠ .terminate x) →
        (footprint (applyPath (apply M t) (w.take k)) t').Subset D :=
      fun k t' hk' hn => by
        have := hs (k + 1) t' (by simpa using hk') hn
        rwa [List.take_succ_cons] at this
    have hk' := fun t' (ht' : t' ∈ w) => hk t' (List.mem_cons_of_mem _ ht')
    have hr' := fun t' (ht' : t' ∈ w) => hr t' (List.mem_cons_of_mem _ ht')
    have htr' := fun t' (ht' : t' ∈ w) => htr t' (List.mem_cons_of_mem _ ht')
    cases t with
    | terminate x =>
      have hxa : x = a := Option.some.inj hat
      subst hxa
      obtain ⟨hS1, h1, hleg⟩ := pairRel_terminate hS h hl ha
      obtain ⟨hS2, h2, hex⟩ := pairRel_kept_path hZ hZ0 ha (M := apply M (.terminate x)) (M' := apply M' (.terminate x))
        (w := w) hS1 h1 hw hs' hk' hr' htr'
      exact ⟨hS2, h2, fun hT => ⟨hleg (hT x (List.mem_cons_self ..)), rfl,
        hex fun y hy => hT y (List.mem_cons_of_mem _ hy)⟩⟩
    | _ =>
      obtain ⟨hl', ha', hS1, h1⟩ := pairRel_kept_step hS h (hs 0 _ rfl (fun _ h' => by cases h')) hl
        (hk _ (List.mem_cons_self ..)) (hr _ (List.mem_cons_self ..)) (htr _ (List.mem_cons_self ..)) hZ hZ0
      obtain ⟨hS2, h2, hex⟩ := pairRel_kept_path hZ hZ0 ha hS1 h1 hw hs' hk' hr' htr'
      exact ⟨hS2, h2, fun hT => ⟨hl', ha'.trans hat, hex fun y hy => hT y (List.mem_cons_of_mem _ hy)⟩⟩

end Entelia.Distributed
