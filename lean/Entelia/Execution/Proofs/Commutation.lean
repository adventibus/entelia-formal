/-
  Entelia Atomic Execution Model — Proofs: commutation of executions with disjoint footprints
  (`spec/execution.md`: locality of steps, commutation of disjoint executions)

  Two executions from one state, each with every step's footprint in its own domain, the two
  domains disjoint: each is an execution after the other, and both orders reach the same state.
  A name of the first domain is changed only by the first execution, and agrees with its result
  in both orders (locality of a step, frame of a step); a name outside it is changed at most by the second,
  and agrees with the second's result in both orders. Disjointness is sufficient, not necessary.

  `read_write_order` (the counterexample): a write and a recorded read on one payload, steps of
  two executors, are legal in one order only.
-/

import Entelia.Execution.Proofs.Locality

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- States that agree at every name are equal. -/
theorem eq_of_agree {M M' : RawState4 U E C}
    (hc : ∀ p : Endpoint E, ownerOf M p = ownerOf M' p ∧ payloadOf M p = payloadOf M' p)
    (hx : ∀ a, M.2.lookup a = M'.2.lookup a) : M = M' := by
  have hL : M.1.L = M'.1.L := FinSet.ext fun e => by
    have ho := (hc ⟨e, .pos⟩).1
    constructor
    · intro he
      have h1 := (ownerOf_isSome (M := M) (p := ⟨e, .pos⟩)).2 he
      rw [ho] at h1
      exact ownerOf_isSome.1 h1
    · intro he
      have h1 := (ownerOf_isSome (M := M') (p := ⟨e, .pos⟩)).2 he
      rw [← ho] at h1
      exact ownerOf_isSome.1 h1
  refine Prod.ext (SharedState.ext' hL (fun p h1 h2 => ?_) (fun p h1 h2 => ?_)) (FinMap.ext hx)
  · have := (hc p).1
    rw [owner_of_live h1, owner_of_live h2] at this
    exact Option.some.inj this
  · have := (hc p).2
    rw [payload_of_live h1, payload_of_live h2] at this
    exact Option.some.inj this

theorem Domain.Disjoint.symm {D D' : Domain U E} (h : D.Disjoint D') : D'.Disjoint D :=
  ⟨fun e h1 h2 => h.1 e h2 h1, fun a h1 h2 => h.2 a h2 h1⟩

/-- A step whose footprint lies in `D` changes nothing of a domain disjoint from `D`. -/
theorem disjoint_changes {M : RawState4 U E C} {t : GlobalStep U E C} {D D' : Domain U E}
    (hs : (footprint M t).Subset D) (hd : D'.Disjoint D) : D'.Disjoint (changes M t) := by
  have hc := changes_subset M t
  exact ⟨fun e h1 h2 => hd.1 e h1 (hs.1 e (hc.1 e h2)), fun a h1 h2 => hd.2 a h1 (hs.2 a (hc.2 a h2))⟩

/-- Along an execution within `D`, agreeing sources give agreeing states before every step. -/
theorem path_agree {ℓ : C → C → Prop} {a : U} {D : Domain U E} :
    ∀ {M M' : RawState4 U E C} {w : List (GlobalStep U E C)}, AgreeOn D M M' →
      (∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D) →
      ExecutionPath ℓ a M w →
      ∀ (k : Nat) t, w[k]? = some t → AgreeOn D (applyPath M (w.take k)) (applyPath M' (w.take k))
  | _, _, [], _, _, _, _, _, hk => by simp at hk
  | _, _, _ :: _, h, _, _, 0, _, _ => h
  | M, _, t0 :: w, h, hs, ⟨hl, _, hw⟩, k + 1, t, hk => by
    rw [List.take_succ_cons]
    have hs' : ∀ (k : Nat) t', w[k]? = some t' → (footprint (applyPath (apply M t0) (w.take k)) t').Subset D :=
      fun k t' hk => by
        have := hs (k + 1) t' (by simpa using hk)
        rwa [List.take_succ_cons] at this
    exact path_agree (apply_local h (hs 0 t0 rfl) hl) hs' hw k t (by simpa using hk)

/-- An execution within `D` from `M` is within `D` from every state agreeing with `M` on `D`,
    with the same changes. -/
theorem path_transfer {ℓ : C → C → Prop} {a : U} {D : Domain U E} {M M' : RawState4 U E C}
    {w : List (GlobalStep U E C)} (h : AgreeOn D M M')
    (hs : ∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D)
    (hx : ExecutionPath ℓ a M w) :
    (∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M' (w.take k)) t).Subset D) ∧
      ∀ D' : Domain U E, (∀ (k : Nat) t, w[k]? = some t → D'.Disjoint (changes (applyPath M (w.take k)) t)) →
        ∀ (k : Nat) t, w[k]? = some t → D'.Disjoint (changes (applyPath M' (w.take k)) t) := by
  refine ⟨fun k t hk => footprint_subset_of_agree (path_agree h hs hx k t hk) (hs k t hk), fun D' hd k t hk => ?_⟩
  obtain ⟨c1, c2⟩ := changes_agree (path_agree h hs hx k t hk) (hs k t hk)
  have hd0 := hd k t hk
  exact ⟨fun e h1 h2 => hd0.1 e h1 ((c1 e).1 h2), fun x h1 h2 => hd0.2 x h1 ((c2 x).1 h2)⟩

/-- Commutation of disjoint executions: two executions from `M`, each with every step's footprint in its own
    domain, the two domains disjoint, are executions in both orders, and both orders reach the same state. -/
theorem executions_commute {ℓ : C → C → Prop} {a1 a2 : U} {D1 D2 : Domain U E}
    [DecidablePred D1.channels] [DecidablePred D1.executors]
    {M : RawState4 U E C} {w1 w2 : List (GlobalStep U E C)}
    (hx1 : ExecutionPath ℓ a1 M w1) (hx2 : ExecutionPath ℓ a2 M w2)
    (hs1 : ∀ (k : Nat) t, w1[k]? = some t → (footprint (applyPath M (w1.take k)) t).Subset D1)
    (hs2 : ∀ (k : Nat) t, w2[k]? = some t → (footprint (applyPath M (w2.take k)) t).Subset D2)
    (hdis : D1.Disjoint D2) :
    ExecutionPath ℓ a2 (applyPath M w1) w2 ∧ ExecutionPath ℓ a1 (applyPath M w2) w1 ∧
      applyPath (applyPath M w1) w2 = applyPath (applyPath M w2) w1 := by
  -- each execution changes nothing of the other's domain
  have hc1 : ∀ D' : Domain U E, D'.Disjoint D1 →
      ∀ (k : Nat) t, w1[k]? = some t → D'.Disjoint (changes (applyPath M (w1.take k)) t) :=
    fun D' hd k t hk => disjoint_changes (hs1 k t hk) hd
  have hc2 : ∀ D' : Domain U E, D'.Disjoint D2 →
      ∀ (k : Nat) t, w2[k]? = some t → D'.Disjoint (changes (applyPath M (w2.take k)) t) :=
    fun D' hd k t hk => disjoint_changes (hs2 k t hk) hd
  have hM1 : AgreeOn D2 M (applyPath M w1) := applyPath_frame hx1 (hc1 D2 hdis.symm)
  have hM2 : AgreeOn D1 M (applyPath M w2) := applyPath_frame hx2 (hc2 D1 hdis)
  obtain ⟨hx2', hX2⟩ := executionPath_local hM1 hs2 hx2
  obtain ⟨hx1', hY1⟩ := executionPath_local hM2 hs1 hx1
  refine ⟨hx2', hx1', eq_of_agree (fun p => ?_) (fun x => ?_)⟩
  -- on `D₁`: both orders agree with `w₁`'s result
  · have hA : AgreeOn D1 (applyPath (applyPath M w1) w2) (applyPath (applyPath M w2) w1) := by
      have hf : AgreeOn D1 (applyPath M w1) (applyPath (applyPath M w1) w2) :=
        applyPath_frame hx2' ((path_transfer hM1 hs2 hx2).2 D1 (hc2 D1 hdis))
      exact hf.symm.trans hY1
    -- outside `D₁`: both orders agree with `w₂`'s result
    have hB : ∀ D0 : Domain U E, D0.Disjoint D1 →
        AgreeOn D0 (applyPath (applyPath M w1) w2) (applyPath (applyPath M w2) w1) := by
      intro D0 hd0
      let D' : Domain U E := ⟨fun e => D2.channels e ∨ D0.channels e, fun x => D2.executors x ∨ D0.executors x⟩
      have hd' : D'.Disjoint D1 :=
        ⟨fun e h1 h2 => h1.elim (fun h => hdis.1 e h2 h) (fun h => hd0.1 e h h2),
          fun x h1 h2 => h1.elim (fun h => hdis.2 x h2 h) (fun h => hd0.2 x h h2)⟩
      have hsub : D2.Subset D' := ⟨fun _ h => .inl h, fun _ h => .inl h⟩
      have hM1' : AgreeOn D' M (applyPath M w1) := applyPath_frame hx1 (hc1 D' hd')
      have hs2' : ∀ (k : Nat) t, w2[k]? = some t → (footprint (applyPath M (w2.take k)) t).Subset D' :=
        fun k t hk => ⟨fun e h => hsub.1 e ((hs2 k t hk).1 e h), fun x h => hsub.2 x ((hs2 k t hk).2 x h)⟩
      obtain ⟨-, hX⟩ := executionPath_local hM1' hs2' hx2
      have hX0 : AgreeOn D0 (applyPath (applyPath M w1) w2) (applyPath M w2) :=
        hX.symm.mono ⟨fun _ h => .inr h, fun _ h => .inr h⟩
      have hY0 : AgreeOn D0 (applyPath M w2) (applyPath (applyPath M w2) w1) :=
        applyPath_frame hx1' ((path_transfer hM2 hs1 hx1).2 D0 (hc1 D0 hd0))
      exact hX0.trans hY0
    by_cases hp : D1.channels p.channel
    · exact hA.1 p hp
    · exact (hB ⟨fun e => e = p.channel, fun _ => False⟩
        ⟨fun e h1 h2 => hp (h1 ▸ h2), fun _ h _ => h⟩).1 p rfl
  · have hA : AgreeOn D1 (applyPath (applyPath M w1) w2) (applyPath (applyPath M w2) w1) := by
      have hf : AgreeOn D1 (applyPath M w1) (applyPath (applyPath M w1) w2) :=
        applyPath_frame hx2' ((path_transfer hM1 hs2 hx2).2 D1 (hc2 D1 hdis))
      exact hf.symm.trans hY1
    by_cases hx : D1.executors x
    · exact hA.2 x hx
    · let D0 : Domain U E := ⟨fun _ => False, fun y => y = x⟩
      have hd0 : D0.Disjoint D1 := ⟨fun _ h _ => h, fun y h1 h2 => hx (h1 ▸ h2)⟩
      let D' : Domain U E := ⟨fun e => D2.channels e ∨ D0.channels e, fun y => D2.executors y ∨ D0.executors y⟩
      have hd' : D'.Disjoint D1 :=
        ⟨fun e h1 h2 => h1.elim (fun h => hdis.1 e h2 h) (fun h => hd0.1 e h h2),
          fun y h1 h2 => h1.elim (fun h => hdis.2 y h2 h) (fun h => hd0.2 y h h2)⟩
      have hM1' : AgreeOn D' M (applyPath M w1) := applyPath_frame hx1 (hc1 D' hd')
      have hs2' : ∀ (k : Nat) t, w2[k]? = some t → (footprint (applyPath M (w2.take k)) t).Subset D' :=
        fun k t hk => ⟨fun e h => .inl ((hs2 k t hk).1 e h), fun y h => .inl ((hs2 k t hk).2 y h)⟩
      obtain ⟨-, hX⟩ := executionPath_local hM1' hs2' hx2
      have hY0 : AgreeOn D0 (applyPath M w2) (applyPath (applyPath M w2) w1) :=
        applyPath_frame hx1' ((path_transfer hM2 hs1 hx1).2 D0 (hc1 D0 hd0))
      exact (hX.2 x (.inr rfl)).symm.trans (hY0.2 x rfl)

end Entelia.Execution

/-! ## The counterexample: a recorded read and a write on one payload -/

namespace Entelia.Execution.Commutation

open Entelia.Foundation Entelia.Execution

/-- `ℓ`: any computation (it plays no part). -/
def anyCompute (_ _ : Nat) : Prop := True

/-- Executor `0` with data `10`, no channel. -/
def g0 : SharedState Nat Nat Nat where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

/-- `0` spawns `1` on channel `0` (`0` owns `0⁺`, `1` owns `0⁻`) and writes `5` into `h(0⁺)`;
    then `0` has data `5`. -/
def M : RawState4 Nat Nat Nat :=
  applyPath (g0, FinMap.single 0 10) [.spawn 0 1 0 0 .pos, .write ⟨0, .pos⟩ 5 5]

/-- `0` writes `3` into `h(0⁺)`. -/
def tw : GlobalStep Nat Nat Nat := .write ⟨0, .pos⟩ 2 3

/-- `1` reads `h(0⁺) = 0 + 5`, recorded with remainder `0` and value `5`. -/
def tr : GlobalStep Nat Nat Nat := .read ⟨0, .pos⟩ 0 5

/-- **A recorded read and a write on one payload do not commute.** The read then the write is
    legal (each a one-step execution of its executor); the write then the read is not: after the
    write `h(0⁺) = 8`, not the recorded `0 + 5`. -/
theorem read_write_order :
    ExecutionPath anyCompute 1 M [tr] ∧ ExecutionPath anyCompute 0 (apply M tr) [tw] ∧
      ExecutionPath anyCompute 0 M [tw] ∧ ¬ LegalStep anyCompute (apply M tw) tr := by
  refine ⟨⟨⟨by decide, by decide, 0, rfl⟩, rfl, trivial⟩, ⟨⟨by decide, rfl⟩, rfl, trivial⟩,
    ⟨⟨by decide, rfl⟩, rfl, trivial⟩, ?_⟩
  rintro ⟨hp, hh, -⟩
  have h8 : payloadOf (apply M tw) ⟨0, .pos⟩ = some 8 := by decide
  rw [payload_of_live hp, hh] at h8
  exact absurd h8 (by decide)

end Entelia.Execution.Commutation
