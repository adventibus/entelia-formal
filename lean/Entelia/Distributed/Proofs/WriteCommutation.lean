/-
  Entelia DEM — Proofs: a writer commutes with any execution that only reads and writes on their
  shared channels (`spec/distributed.md` D4)

  Two executions from one state, with footprints in the domains `D₁` and `D₂` that share no
  executor. On the channels both touch, the first only writes, and the second only reads and
  writes. Then the second is an execution after the first once each of its reads keeps the
  first's writes as remainder (`shiftReads`), the first is an execution after the second
  unchanged, and both orders reach the same state (`writes_commute`). This is the EM fact behind
  the DEM's arrivals: a write into an endpoint another executor reads is an increment its reads
  carry, not an order between the two executions.
-/

import Entelia.Distributed.Proofs.Shift
import Entelia.Distributed.Arrivals
import Entelia.Distributed.Proofs.OtherCommits
import Entelia.Execution.Proofs.Commutation

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- The channels a step's footprint names; they do not depend on the state. -/
def Touches : GlobalStep U E C → E → Prop
  | .compute _ _, _ => False
  | .write p _ _, c => c = p.channel
  | .read p _ _, c => c = p.channel
  | .spawn _ _ _ e _, c => c = e
  | .duplicate _ _ q f _, c => c = q.channel ∨ c = f
  | .transfer p q _, c => c = p.channel ∨ c = q.channel
  | .close e, c => c = e
  | .terminate _, _ => True

/-- The step is a write. -/
def IsWrite : GlobalStep U E C → Prop
  | .write _ _ _ => True
  | _ => False

/-- The step is a read or a write. -/
def ReadsOrWrites : GlobalStep U E C → Prop
  | .write _ _ _ => True
  | .read _ _ _ => True
  | _ => False

instance (t : GlobalStep U E C) (c : E) : Decidable (Touches t c) := by
  cases t <;> unfold Touches <;> infer_instance

theorem footprint_channels_iff (M : RawState4 U E C) (t : GlobalStep U E C) (c : E) :
    (footprint M t).channels c ↔ Touches t c := by
  cases t <;> exact Iff.rfl

theorem touches_shiftStep (Δ : Endpoint E → C) (t : GlobalStep U E C) (c : E) :
    Touches (shiftStep Δ t) c ↔ Touches t c := by
  cases t <;> exact Iff.rfl

theorem footprint_shiftStep (Δ : Endpoint E → C) (M : RawState4 U E C) (t : GlobalStep U E C) :
    footprint M (shiftStep Δ t) = footprint M t := by
  cases t <;> rfl

/-- A step that does not touch `c` changes nothing at `c`. -/
theorem step_frame_channel {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {c : E}
    (hl : LegalStep ℓ M t) (ht : ¬ Touches t c) :
    AgreeOn ⟨fun e => e = c, fun _ => False⟩ M (apply M t) :=
  apply_frame hl ⟨fun e he hch => ht (he ▸ (footprint_channels_iff M t e).1 ((changes_subset M t).1 e hch)),
    fun _ h _ => h⟩

/-- A path that never touches `c` changes nothing at `c`. -/
theorem path_frame_channel {ℓ : C → C → Prop} {a : U} {c : E} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, ExecutionPath ℓ a M w → (∀ t ∈ w, ¬ Touches t c) →
      AgreeOn ⟨fun e => e = c, fun _ => False⟩ M (applyPath M w)
  | M, [], _, _ => agreeOn_refl _ M
  | _, t :: _, ⟨hl, _, hw⟩, hn =>
    (step_frame_channel hl (hn t (List.mem_cons_self ..))).trans
      (path_frame_channel hw (fun t' ht' => hn t' (List.mem_cons_of_mem _ ht')))

/-- A path whose footprints avoid the executor `x` leaves its data unchanged. -/
theorem path_frame_executor {ℓ : C → C → Prop} {a x : U} {D : Domain U E} {M : RawState4 U E C}
    {w : List (GlobalStep U E C)} (hx : ExecutionPath ℓ a M w)
    (hs : ∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D) (hxD : ¬ D.executors x) :
    M.2.lookup x = (applyPath M w).2.lookup x :=
  (applyPath_frame (D := ⟨fun _ => False, fun y => y = x⟩) hx (fun k t hk =>
    ⟨fun _ h _ => h, fun y hy hch => hxD (hy ▸ (hs k t hk).2 y ((changes_subset _ t).2 y hch))⟩)).2 x rfl

/-- A path whose footprints avoid the channel `c` changes nothing at `c`. -/
theorem path_frame_domain_channel {ℓ : C → C → Prop} {a : U} {c : E} {D : Domain U E} {M : RawState4 U E C}
    {w : List (GlobalStep U E C)} (hx : ExecutionPath ℓ a M w)
    (hs : ∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D) (hcD : ¬ D.channels c) :
    AgreeOn ⟨fun e => e = c, fun _ => False⟩ M (applyPath M w) :=
  applyPath_frame hx (fun k t hk =>
    ⟨fun e he hch => hcD (he ▸ (hs k t hk).1 e ((changes_subset _ t).1 e hch)), fun _ h _ => h⟩)

theorem writesTo_single_of_not_touches {t : GlobalStep U E C} {p : Endpoint E} (ht : ¬ Touches t p.channel) :
    writesTo p [t] = 0 := by
  cases t with
  | write q d v =>
    have hqp : q ≠ p := fun h => ht (h ▸ rfl)
    simp [writesTo, hqp]
  | _ => rfl

theorem writesTo_zero_of_not_touches :
    ∀ {w : List (GlobalStep U E C)} {p : Endpoint E}, (∀ t ∈ w, ¬ Touches t p.channel) → writesTo p w = 0
  | [], _, _ => rfl
  | t :: w, p, h => by
    rw [writesTo_cons, writesTo_single_of_not_touches (h t (List.mem_cons_self ..)),
      writesTo_zero_of_not_touches (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    simp

/-- A legal step that only writes at `c`, if it touches `c`, adds what it writes there. -/
theorem payload_step_writes {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {p : Endpoint E}
    (hl : LegalStep ℓ M t) (hw : Touches t p.channel → IsWrite t) :
    payloadOf (apply M t) p = (payloadOf M p).map (· + writesTo p [t]) := by
  by_cases ht : Touches t p.channel
  · have hiw := hw ht
    cases t with
    | write q d v =>
      obtain ⟨hq, -⟩ := hl
      rw [apply_write hq, payloadOf_updatePayload]
      by_cases hpq : p = q
      · subst hpq; simp [payload_of_live hq, writesTo]
      · have hqp : q ≠ p := fun h => hpq h.symm
        simp only [hpq, ite_false, writesTo, hqp]
        change payloadOf M p = _
        cases payloadOf M p <;> simp
    | _ => exact absurd hiw id
  · rw [writesTo_single_of_not_touches ht, ← (step_frame_channel hl ht).1 p rfl |>.2]
    cases payloadOf M p <;> simp

/-- A path that only writes at the channel of `p` adds at `p` what it writes there. -/
theorem payload_path_writes {ℓ : C → C → Prop} {a : U} {p : Endpoint E} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, ExecutionPath ℓ a M w →
      (∀ t ∈ w, Touches t p.channel → IsWrite t) →
      payloadOf (applyPath M w) p = (payloadOf M p).map (· + writesTo p w)
  | M, [], _, _ => by
    show payloadOf M p = (payloadOf M p).map (· + writesTo p [])
    cases payloadOf M p <;> simp [writesTo]
  | M, t :: w, ⟨hl, _, hw⟩, h => by
    show payloadOf (applyPath (apply M t) w) p = _
    rw [payload_path_writes hw (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
      payload_step_writes hl (h t (List.mem_cons_self ..)), writesTo_cons p t w, Option.map_map]
    cases payloadOf M p <;> simp [CommMonoid.add_assoc]

/-- A legal step that only reads or writes at `c`, if it touches `c`, keeps the owners there. -/
theorem owner_step_rw {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {p : Endpoint E}
    (hl : LegalStep ℓ M t) (hw : Touches t p.channel → ReadsOrWrites t) :
    ownerOf (apply M t) p = ownerOf M p := by
  by_cases ht : Touches t p.channel
  · have hrw := hw ht
    cases t with
    | write q d v =>
      obtain ⟨hq, -⟩ := hl
      rw [apply_write hq, ownerOf_updatePayload]; rfl
    | read q u v =>
      obtain ⟨hq, -, d, hd⟩ := hl
      rw [apply_read hq hd, ownerOf_updatePayload]; rfl
    | _ => exact absurd hrw id
  · exact ((step_frame_channel hl ht).1 p rfl).1.symm

/-- A path that only reads and writes at the channel of `p` keeps the owners there. -/
theorem owner_path_rw {ℓ : C → C → Prop} {a : U} {p : Endpoint E} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, ExecutionPath ℓ a M w →
      (∀ t ∈ w, Touches t p.channel → ReadsOrWrites t) → ownerOf (applyPath M w) p = ownerOf M p
  | _, [], _, _ => rfl
  | _, t :: _, ⟨hl, _, hw⟩, h =>
    (owner_path_rw hw (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))).trans
      (owner_step_rw hl (h t (List.mem_cons_self ..)))

/-- The domain `D` without the channels `S`. -/
def withoutChannels (D : Domain U E) (S : E → Prop) : Domain U E :=
  ⟨fun e => D.channels e ∧ ¬ S e, D.executors⟩

/-- A path that only writes on the channels `S`, from two states that agree on `D` outside `S`
    and have the same owners on `S`: legal from both, with footprints in `D`, and the results
    again agree on `D` outside `S` and have the same owners on `S`. Payloads on `S` play no
    part. -/
theorem writes_path {ℓ : C → C → Prop} {a : U} {D : Domain U E} {S : E → Prop} [DecidablePred S] :
    ∀ {M M' : RawState4 U E C} {w : List (GlobalStep U E C)}, AgreeOn (withoutChannels D S) M M' →
      (∀ p, S p.channel → ownerOf M' p = ownerOf M p) →
      (∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D) →
      (∀ t ∈ w, ∀ c, S c → Touches t c → IsWrite t) → ExecutionPath ℓ a M w →
      ExecutionPath ℓ a M' w ∧
        (∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M' (w.take k)) t).Subset D) ∧
        AgreeOn (withoutChannels D S) (applyPath M w) (applyPath M' w) ∧
        ∀ p, S p.channel → ownerOf (applyPath M' w) p = ownerOf (applyPath M w) p
  | _, _, [], hA, hO, _, _, _ => ⟨trivial, fun _ _ hk => by simp at hk, hA, hO⟩
  | M, M', t :: w, hA, hO, hs, hwr, ⟨hl, ha, hw⟩ => by
    have hs0 : (footprint M t).Subset D := hs 0 t rfl
    have hs' : ∀ (k : Nat) t', w[k]? = some t' → (footprint (applyPath (apply M t) (w.take k)) t').Subset D :=
      fun k t' hk => by
        have := hs (k + 1) t' (by simpa using hk)
        rwa [List.take_succ_cons] at this
    have hwr' : ∀ t' ∈ w, ∀ c, S c → Touches t' c → IsWrite t' :=
      fun t' ht' => hwr t' (List.mem_cons_of_mem _ ht')
    -- one step: legal from `M'`, footprint in `D`, and the relation kept
    have step : LegalStep ℓ M' t ∧ actor M' t = actor M t ∧ (footprint M' t).Subset D ∧
        AgreeOn (withoutChannels D S) (apply M t) (apply M' t) ∧
        ∀ p, S p.channel → ownerOf (apply M' t) p = ownerOf (apply M t) p := by
      have off : (∀ c, S c → ¬ Touches t c) → LegalStep ℓ M' t ∧ actor M' t = actor M t ∧
          (footprint M' t).Subset D ∧ AgreeOn (withoutChannels D S) (apply M t) (apply M' t) ∧
          ∀ p, S p.channel → ownerOf (apply M' t) p = ownerOf (apply M t) p := by
        intro hn
        have hsm : (footprint M t).Subset (withoutChannels D S) :=
          ⟨fun e he => ⟨hs0.1 e he, fun hSe => hn e hSe ((footprint_channels_iff M t e).1 he)⟩, hs0.2⟩
        have hl' := legalStep_local hA hsm hl
        have hsm' := footprint_subset_of_agree hA hsm
        refine ⟨hl', (actor_local hA hsm).symm, ⟨fun e he => (hsm'.1 e he).1, hsm'.2⟩,
          apply_local hA hsm hl, fun p hp => ?_⟩
        have h1 := ((step_frame_channel hl (hn _ hp)).1 p rfl).1
        have h2 := ((step_frame_channel hl' (hn _ hp)).1 p rfl).1
        rw [← h1, ← h2]; exact hO p hp
      have hnw : ¬ IsWrite t → ∀ c, S c → ¬ Touches t c :=
        fun hw c hc htc => hw (hwr t (List.mem_cons_self ..) c hc htc)
      cases t with
      | write q d v =>
        by_cases hSq : S q.channel
        · obtain ⟨hq, hd⟩ := hl
          obtain ⟨hq', ho⟩ : ∃ hq' : q.channel ∈ M'.1.L, M'.1.o ⟨q, hq'⟩ = M.1.o ⟨q, hq⟩ :=
            ownerOf_eq_some.1 (by rw [hO q hSq, owner_of_live hq])
          have hxD : D.executors (M.1.o ⟨q, hq⟩) := hs0.2 _ (owner_of_live hq)
          have hd' : M'.2.lookup (M'.1.o ⟨q, hq'⟩) = some (d + v) := by
            rw [ho, ← hA.2 _ hxD]; exact hd
          refine ⟨⟨hq', hd'⟩, hO q hSq, ⟨fun e he => hs0.1 e he, fun x hx => ?_⟩, ?_, fun p hp => ?_⟩
          · have hx' : ownerOf M' q = some x := hx
            rw [hO q hSq] at hx'; exact hs0.2 x hx'
          · rw [apply_write hq, apply_write hq']
            refine ⟨fun r hr => ⟨?_, ?_⟩, fun x hx => ?_⟩
            · rw [ownerOf_updatePayload, ownerOf_updatePayload]; exact (hA.1 r hr).1
            · rw [payloadOf_updatePayload, payloadOf_updatePayload]
              have hrq : r ≠ q := fun h => hr.2 (h ▸ hSq)
              simp only [hrq, ite_false]; exact (hA.1 r hr).2
            · show (M.2.insert _ d).lookup x = (M'.2.insert _ d).lookup x
              rw [FinMap.lookup_insert, FinMap.lookup_insert, ho, hA.2 x hx]
          · rw [apply_write hq, apply_write hq', ownerOf_updatePayload, ownerOf_updatePayload]
            exact hO p hp
        · exact off (fun c hc htc => hSq ((htc : c = q.channel) ▸ hc))
      | _ => exact off (hnw id)
    obtain ⟨hl', ha', hs0', hA', hO'⟩ := step
    obtain ⟨hw', hsw', hA'', hO''⟩ := writes_path hA' hO' hs' hwr' hw
    refine ⟨⟨hl', ha'.trans ha, hw'⟩, fun k t' hk => ?_, hA'', hO''⟩
    cases k with
    | zero => simp at hk; subst hk; exact hs0'
    | succ k =>
      rw [List.take_succ_cons]
      exact hsw' k t' (by simpa using hk)

/-- An execution's footprints, shifted: the footprints of the shifted execution from a shifted
    state are in the same domain. -/
theorem shift_footprints {ℓ : C → C → Prop} {a : U} {D : Domain U E} {Δ : Endpoint E → C} :
    ∀ {M M' : RawState4 U E C} {w : List (GlobalStep U E C)}, ShiftedOn D Δ M M' →
      (∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D) →
      (∀ t ∈ w, KeepsShift Δ t) → ExecutionPath ℓ a M w →
      ∀ (k : Nat) t, (shiftReads Δ w)[k]? = some t →
        (footprint (applyPath M' ((shiftReads Δ w).take k)) t).Subset D
  | _, _, [], _, _, _, _, _, _, hk => by simp [shiftReads] at hk
  | M, M', t :: w, h, hs, hks, ⟨hl, _, hw⟩, k, t', hk => by
    have hs0 : (footprint M t).Subset D := hs 0 t rfl
    obtain ⟨-, -, h'⟩ := shift_step h hs0 hl (hks t (List.mem_cons_self ..))
    cases k with
    | zero =>
      simp [shiftReads] at hk; subst hk
      rw [List.take_zero]
      show (footprint M' (shiftStep Δ t)).Subset D
      rw [footprint_shiftStep]
      cases t with
      | write q d v =>
        exact ⟨hs0.1, fun x hx => hs0.2 x (by
          have hx' : ownerOf M' q = some x := hx
          rwa [h.owner q (hs0.1 _ rfl)] at hx')⟩
      | read q u v =>
        exact ⟨hs0.1, fun x hx => hs0.2 x (by
          have hx' : ownerOf M' q.dual = some x := hx
          rwa [h.owner q.dual (hs0.1 _ rfl)] at hx')⟩
      | transfer => exact hs0
      | compute => exact hs0
      | spawn => exact hs0
      | duplicate => exact hs0
      | close => exact hs0
      | terminate => exact hs0
    | succ k =>
      have hs' : ∀ (k : Nat) t', w[k]? = some t' → (footprint (applyPath (apply M t) (w.take k)) t').Subset D :=
        fun k t' hk => by
          have := hs (k + 1) t' (by simpa using hk)
          rwa [List.take_succ_cons] at this
      have hk' : (shiftReads Δ w)[k]? = some t' := by simpa [shiftReads] using hk
      have := shift_footprints h' hs' (fun t'' ht'' => hks t'' (List.mem_cons_of_mem _ ht'')) hw k t' hk'
      show (footprint (applyPath M' ((shiftStep Δ t :: shiftReads Δ w).take (k + 1))) t').Subset D
      rw [List.take_succ_cons]
      exact this

theorem touches_of_mem {D : Domain U E} {M : RawState4 U E C}
    {w : List (GlobalStep U E C)} (hs : ∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D)
    {t : GlobalStep U E C} (ht : t ∈ w) {c : E} (htc : Touches t c) : D.channels c := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ht
  exact (hs k t hk).1 c ((footprint_channels_iff _ t c).2 htc)

/-- An execution within `D₂` that only reads and writes on the channels `D₁` shares keeps the
    shift by the writes of an execution within `D₁`: it creates or closes no channel those
    writes reach. -/
theorem keepsShift_writes {D1 D2 : Domain U E} {M : RawState4 U E C} {wA wB : List (GlobalStep U E C)}
    (hsA : ∀ (k : Nat) t, wA[k]? = some t → (footprint (applyPath M (wA.take k)) t).Subset D1)
    (hsB : ∀ (k : Nat) t, wB[k]? = some t → (footprint (applyPath M (wB.take k)) t).Subset D2)
    (hwB : ∀ t ∈ wB, ∀ c, D1.channels c → D2.channels c → Touches t c → ReadsOrWrites t) :
    ∀ t ∈ wB, KeepsShift (fun p => writesTo p wA) t := by
  have hΔ0 : ∀ p : Endpoint E, ¬ D1.channels p.channel → writesTo p wA = 0 := fun p hp =>
    writesTo_zero_of_not_touches (fun t ht htc => hp (touches_of_mem hsA ht htc))
  intro t ht
  have hz : ∀ e, Touches t e → ¬ ReadsOrWrites t → writesTo ⟨e, .pos⟩ wA = 0 ∧ writesTo ⟨e, .neg⟩ wA = 0 := by
    intro e hte hnrw
    have hD2 : D2.channels e := touches_of_mem hsB ht hte
    have hD1 : ¬ D1.channels e := fun hD1 => hnrw (hwB t ht e hD1 hD2 hte)
    exact ⟨hΔ0 ⟨e, .pos⟩ hD1, hΔ0 ⟨e, .neg⟩ hD1⟩
  cases t with
  | spawn _ _ _ e _ => exact hz e rfl id
  | duplicate _ _ _ f _ => exact hz f (.inr rfl) id
  | close e => exact hz e rfl id
  | _ => trivial

/-- **A writer commutes with a reader.** Two executions from `M`, of `a` within `D₁` and of `b`
    within `D₂`, the domains sharing no executor. On every channel both domains name, the first
    only writes and the second only reads and writes. Then the second, with each read keeping
    the first's writes as remainder, is an execution after the first; the first is an execution
    after the second; and both orders reach the same state. -/
theorem writes_commute {ℓ : C → C → Prop} {a b : U} {D1 D2 : Domain U E}
    [DecidablePred D1.channels] [DecidablePred D2.channels] [DecidablePred D1.executors] [DecidablePred D2.executors]
    {M : RawState4 U E C} {wA wB : List (GlobalStep U E C)}
    (hxA : ExecutionPath ℓ a M wA) (hxB : ExecutionPath ℓ b M wB)
    (hsA : ∀ (k : Nat) t, wA[k]? = some t → (footprint (applyPath M (wA.take k)) t).Subset D1)
    (hsB : ∀ (k : Nat) t, wB[k]? = some t → (footprint (applyPath M (wB.take k)) t).Subset D2)
    (hex : ∀ x, D1.executors x → ¬ D2.executors x)
    (hwA : ∀ t ∈ wA, ∀ c, D1.channels c → D2.channels c → Touches t c → IsWrite t)
    (hwB : ∀ t ∈ wB, ∀ c, D1.channels c → D2.channels c → Touches t c → ReadsOrWrites t) :
    ExecutionPath ℓ b (applyPath M wA) (shiftReads (fun p => writesTo p wA) wB) ∧
      ExecutionPath ℓ a (applyPath M wB) wA ∧
      applyPath (applyPath M wA) (shiftReads (fun p => writesTo p wA) wB) = applyPath (applyPath M wB) wA := by
  let Δ : Endpoint E → C := fun p => writesTo p wA
  let S : E → Prop := fun c => D1.channels c ∧ D2.channels c
  -- what the first writes outside `D₁` is nothing
  have hΔ0 : ∀ p : Endpoint E, ¬ D1.channels p.channel → Δ p = 0 := fun p hp =>
    writesTo_zero_of_not_touches (fun t ht htc => hp (touches_of_mem hsA ht htc))
  -- the second keeps the shift: it creates or closes no channel the first writes
  have hkB : ∀ t ∈ wB, KeepsShift Δ t := keepsShift_writes hsA hsB hwB
  -- (1) after the first, `D₂` is shifted by its writes
  have hMA : ShiftedOn D2 Δ M (applyPath M wA) := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun x hx => ?_⟩
    · by_cases h1 : D1.channels p.channel
      · exact owner_path_rw hxA (fun t ht htc => by
          have := hwA t ht p.channel h1 hp htc; cases t <;> first | trivial | exact absurd this id)
      · exact ((path_frame_domain_channel hxA hsA h1).1 p rfl).1.symm
    · by_cases h1 : D1.channels p.channel
      · exact payload_path_writes hxA (fun t ht htc => hwA t ht p.channel h1 hp htc)
      · rw [← ((path_frame_domain_channel hxA hsA h1).1 p rfl).2, hΔ0 p h1]
        cases payloadOf M p <;> simp
    · exact (path_frame_executor hxA hsA (fun h => hex x h hx)).symm
  -- (2) the second, shifted, after the first
  obtain ⟨hxB', hMB1⟩ := shift_path hMA hsB hkB hxB
  have hsB' := shift_footprints hMA hsB hkB hxB
  -- (3) the first after the second
  have hAgree : AgreeOn (withoutChannels D1 S) M (applyPath M wB) :=
    applyPath_frame hxB (fun k t hk =>
      ⟨fun e he hch => he.2 ⟨he.1, (hsB k t hk).1 e ((changes_subset _ t).1 e hch)⟩,
        fun x hx hch => hex x hx ((hsB k t hk).2 x ((changes_subset _ t).2 x hch))⟩)
  have hOwn : ∀ p, S p.channel → ownerOf (applyPath M wB) p = ownerOf M p := fun p hp =>
    owner_path_rw hxB (fun t ht htc => hwB t ht p.channel hp.1 hp.2 htc)
  obtain ⟨hxA', hsA', hA2, hO2⟩ := writes_path hAgree hOwn hsA (fun t ht c hc htc => hwA t ht c hc.1 hc.2 htc) hxA
  refine ⟨hxB', hxA', eq_of_agree (fun p => ?_) (fun x => ?_)⟩
  · by_cases h2 : D2.channels p.channel
    · -- both orders: the second's result, plus the first's writes
      refine ⟨(hMB1.owner p h2).trans ?_, (hMB1.payload p h2).trans ?_⟩
      · by_cases h1 : D1.channels p.channel
        · exact (owner_path_rw hxA' (fun t ht htc => by
            have := hwA t ht p.channel h1 h2 htc; cases t <;> first | trivial | exact absurd this id)).symm
        · exact ((path_frame_domain_channel hxA' hsA' h1).1 p rfl).1
      · by_cases h1 : D1.channels p.channel
        · exact (payload_path_writes hxA' (fun t ht htc => hwA t ht p.channel h1 h2 htc)).symm
        · rw [← ((path_frame_domain_channel hxA' hsA' h1).1 p rfl).2, hΔ0 p h1]
          cases payloadOf (applyPath M wB) p <;> simp
    · have hB' := (path_frame_domain_channel hxB' hsB' h2).1 p rfl
      by_cases h1 : D1.channels p.channel
      · -- only the first's: the second changes nothing there
        have hS : (withoutChannels D1 S).channels p.channel := ⟨h1, fun h => h2 h.2⟩
        exact ⟨hB'.1.symm.trans (hA2.1 p hS).1, hB'.2.symm.trans (hA2.1 p hS).2⟩
      · -- neither's
        have hA := (path_frame_domain_channel hxA hsA h1).1 p rfl
        have hB := (path_frame_domain_channel hxB hsB h2).1 p rfl
        have hA' := (path_frame_domain_channel hxA' hsA' h1).1 p rfl
        exact ⟨hB'.1.symm.trans (hA.1.symm.trans (hB.1.trans hA'.1)),
          hB'.2.symm.trans (hA.2.symm.trans (hB.2.trans hA'.2))⟩
  · by_cases h2 : D2.executors x
    · exact (hMB1.data x h2).trans (path_frame_executor hxA' hsA' (fun h => hex x h h2))
    · have hB' := path_frame_executor hxB' hsB' h2
      by_cases h1 : D1.executors x
      · exact hB'.symm.trans (hA2.2 x h1)
      · exact hB'.symm.trans ((path_frame_executor hxA hsA h1).symm.trans
          ((path_frame_executor hxB hsB h2).trans (path_frame_executor hxA' hsA' h1)))

/-! ## Realization under larger arrivals -/

/-- Arrivals `α` increased, at each local endpoint `p`, by the shift `Δ` at the resource its
    reads take from: the dual of `p` renamed by `ρ`. -/
def shiftedArrivals (α : Endpoint E → C) (Δ : Endpoint E → C) (ρ : E → E) : Endpoint E → C :=
  fun p => α p + Δ (renameEndpoint ρ p).dual

theorem zeroAt_shiftedArrivals {α Δ : Endpoint E → C} {ρ : E → E} {e e' : E}
    (h0 : Δ ⟨e', .pos⟩ = 0 ∧ Δ ⟨e', .neg⟩ = 0) :
    zeroAt (shiftedArrivals α Δ ρ) e = shiftedArrivals (zeroAt α e) Δ (setAt ρ e e') := by
  funext r
  simp only [zeroAt, shiftedArrivals, renameEndpoint, setAt]
  by_cases hr : r.channel = e
  · obtain ⟨c, s⟩ := r
    simp only at hr; subst hr
    cases s
    · simp [Endpoint.dual, Sign.flip, h0.2]
    · simp [Endpoint.dual, Sign.flip, h0.1]
  · simp [hr]

/-- **A realization under larger arrivals.** A realization walk with arrivals `α` is one with
    the arrivals increased by `Δ` at the resources it reads, with each read keeping `Δ` more as
    remainder, provided the walk allocates no channel `Δ` shifts. -/
theorem realizationWalk_shift {a : U} {Δ : Endpoint E → C} :
    ∀ {ρ : E → E} {α : Endpoint E → C} {lw : List (LocalStep E C)} {w : List (GlobalStep U E C)} {ρn : E → E},
      RealizationWalk a ρ α lw w ρn → (∀ t ∈ w, KeepsShift Δ t) →
      RealizationWalk a ρ (shiftedArrivals α Δ ρ) lw (shiftReads Δ w) ρn
  | _, _, [], [], _, h, _ => h
  | _, _, [], _ :: _, _, h, _ => h.elim
  | _, _, _ :: _, [], _, h, _ => by cases ‹LocalStep E C› <;> exact h.elim
  | ρ, α, s :: lw, t :: w, ρn, h, hk => by
    have hk' : ∀ t' ∈ w, KeepsShift Δ t' := fun t' ht' => hk t' (List.mem_cons_of_mem _ ht')
    show RealizationWalk a ρ (shiftedArrivals α Δ ρ) (s :: lw) (shiftStep Δ t :: shiftReads Δ w) ρn
    cases s with
    | compute d' =>
      obtain ⟨rfl, hw⟩ := h
      exact ⟨rfl, realizationWalk_shift hw hk'⟩
    | write p d v =>
      obtain ⟨rfl, hw⟩ := h
      exact ⟨rfl, realizationWalk_shift hw hk'⟩
    | read p u v =>
      obtain ⟨rfl, hw⟩ := h
      refine ⟨?_, realizationWalk_shift hw hk'⟩
      simp only [shiftStep, shiftedArrivals, CommMonoid.add_assoc]
    | spawn v e σ =>
      obtain ⟨c, e', rfl, hw⟩ := h
      have h0 : KeepsShift Δ (GlobalStep.spawn a c v e' σ : GlobalStep U E C) := hk _ (List.mem_cons_self ..)
      refine ⟨c, e', rfl, ?_⟩
      rw [zeroAt_shiftedArrivals h0]
      exact realizationWalk_shift hw hk'
    | duplicate q f σ =>
      obtain ⟨c, f', rfl, hw⟩ := h
      have h0 : KeepsShift Δ (GlobalStep.duplicate a c (renameEndpoint ρ q) f' σ : GlobalStep U E C) :=
        hk _ (List.mem_cons_self ..)
      refine ⟨c, f', rfl, ?_⟩
      rw [zeroAt_shiftedArrivals h0]
      exact realizationWalk_shift hw hk'
    | transfer p q =>
      obtain ⟨c, rfl, hw⟩ := h
      exact ⟨c, rfl, realizationWalk_shift hw hk'⟩
    | close e =>
      obtain ⟨rfl, hw⟩ := h
      exact ⟨rfl, realizationWalk_shift hw hk'⟩
    | terminate =>
      obtain ⟨rfl, hw⟩ := h
      exact ⟨rfl, realizationWalk_shift hw hk'⟩

/-- **A commit after a writer.** An execution `wB` of `b` realizing the local execution `lw`
    with arrivals `α`, and an execution `wA` of `a` that, on the channels both touch, only writes
    (while `wB` only reads and writes there), as in `writes_commute`. After `wA`, `lw` is realized
    with the arrivals increased by what `wA` writes to the dual of each endpoint, by `wB` with each
    read keeping those writes as remainder; and that state is the one `wA` reaches after `wB`. -/
theorem realizeWith_after_writes {ℓ : C → C → Prop} {a b : U} {D1 D2 : Domain U E}
    [DecidablePred D1.channels] [DecidablePred D2.channels] [DecidablePred D1.executors] [DecidablePred D2.executors]
    {M : RawState4 U E C} {wA wB : List (GlobalStep U E C)} {α : Endpoint E → C} {lw : List (LocalStep E C)}
    {ρ : E → E}
    (hxA : ExecutionPath ℓ a M wA) (hR : RealizeWith ℓ M α b lw wB ρ)
    (hsA : ∀ (k : Nat) t, wA[k]? = some t → (footprint (applyPath M (wA.take k)) t).Subset D1)
    (hsB : ∀ (k : Nat) t, wB[k]? = some t → (footprint (applyPath M (wB.take k)) t).Subset D2)
    (hex : ∀ x, D1.executors x → ¬ D2.executors x)
    (hwA : ∀ t ∈ wA, ∀ c, D1.channels c → D2.channels c → Touches t c → IsWrite t)
    (hwB : ∀ t ∈ wB, ∀ c, D1.channels c → D2.channels c → Touches t c → ReadsOrWrites t) :
    RealizeWith ℓ (applyPath M wA) (fun p => α p + writesTo p.dual wA) b lw
        (shiftReads (fun p => writesTo p wA) wB) ρ ∧
      ExecutionPath ℓ a (applyPath M wB) wA ∧
      applyPath (applyPath M wA) (shiftReads (fun p => writesTo p wA) wB) = applyPath (applyPath M wB) wA := by
  obtain ⟨hW, hne, hxB, -⟩ := hR
  obtain ⟨hxB', hxA', heq⟩ := writes_commute hxA hxB hsA hsB hex hwA hwB
  have hW' := realizationWalk_shift hW (keepsShift_writes hsA hsB hwB)
  have hα : shiftedArrivals α (fun p => writesTo p wA) id = fun p => α p + writesTo p.dual wA := by
    funext p; cases p; rfl
  rw [hα] at hW'
  refine ⟨⟨hW', ?_, hxB', rfl⟩, hxA', heq⟩
  intro h
  exact hne (List.map_eq_nil_iff.1 h)

end Entelia.Distributed
