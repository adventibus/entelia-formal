/-
  Entelia Kernel — frame of a concrete path
  Source: `spec/kernel.md` K1.7 (frame), K6.1 (witness).

  Generic facts about legal paths, independent of the commit kind:
  - an endpoint that no step transfers, on a channel that no step removes, keeps its owner,
    and its payload unless a step writes or reads it (`frame_path`);
  - a channel that no step removes stays live (`mem_path`);
  - in a path without removals, every allocated name is fresh, distinct and live at the end
    (`alloc_path`);
  - reads and writes of one executor change only its private coordinate (`reads_gamma`,
    `writes_gamma`).
-/

import Entelia.Kernel.RealizeKinds

namespace Entelia.Kernel

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C Sid Auth Name : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

local notation "Step" => TStep U E C
local notation "Kd" => Kind E Sid Auth Name C

section Frame

variable {ℓ : C → C → Prop}

theorem addChannel_o_old {g : SharedState U E C} {e : E} {x y : U} {p : Ref E}
    (hp : p.chan ∈ g.L) (hp' : p.chan ∈ (g.addChannel e x y).L) :
    (g.addChannel e x y).o ⟨p, hp'⟩ = g.o ⟨p, hp⟩ := by
  simp only [SharedState.addChannel, hp, ↓reduceDIte]

theorem addChannel_h_old {g : SharedState U E C} {e : E} {x y : U} {p : Ref E}
    (hp : p.chan ∈ g.L) (hp' : p.chan ∈ (g.addChannel e x y).L) :
    (g.addChannel e x y).h ⟨p, hp'⟩ = g.h ⟨p, hp⟩ := by
  simp only [SharedState.addChannel, hp, ↓reduceDIte]

theorem addChannelOrient_L {g : SharedState U E C} {σ : Sign} {e : E} {x y : U} :
    (g.addChannelOrient σ e x y).L = g.L.insert e := by
  cases σ <;> rfl

theorem addChannelOrient_o_old {g : SharedState U E C} {σ : Sign} {e : E} {x y : U}
    {p : Ref E} (hp : p.chan ∈ g.L) (hp' : p.chan ∈ (g.addChannelOrient σ e x y).L) :
    (g.addChannelOrient σ e x y).o ⟨p, hp'⟩ = g.o ⟨p, hp⟩ := by
  cases σ
  · exact addChannel_o_old hp hp'
  · exact addChannel_o_old hp hp'

theorem addChannelOrient_h_old {g : SharedState U E C} {σ : Sign} {e : E} {x y : U}
    {p : Ref E} (hp : p.chan ∈ g.L) (hp' : p.chan ∈ (g.addChannelOrient σ e x y).L) :
    (g.addChannelOrient σ e x y).h ⟨p, hp'⟩ = g.h ⟨p, hp⟩ := by
  cases σ
  · exact addChannel_h_old hp hp'
  · exact addChannel_h_old hp hp'

/-- Only Channel reduction removes a channel. -/
theorem mem_step {M : RawState4 U E C} {t : Step} {e : E} (he : e ∈ M.1.L)
    (ht : t ≠ .redc e) : e ∈ (apply M t).1.L := by
  cases t with
  | comp => exact he
  | write p d v =>
    by_cases hp : p.chan ∈ M.1.L
    · rw [apply_write hp]; exact he
    · simp only [apply, hp, ↓reduceDIte]; exact he
  | read p u v =>
    by_cases hp : p.chan ∈ M.1.L
    · simp only [apply, hp, ↓reduceDIte]
      split
      · exact he
      · exact he
    · simp only [apply, hp, ↓reduceDIte]; exact he
  | spawn a b v f σ =>
    show e ∈ (M.1.addChannelOrient σ f a b).L
    rw [addChannelOrient_L]; exact FinSet.mem_insert.mpr (Or.inr he)
  | dup a b q f σ =>
    show e ∈ (M.1.addChannelOrient σ f a b).L
    rw [addChannelOrient_L]; exact FinSet.mem_insert.mpr (Or.inr he)
  | xfer p q b =>
    by_cases hp : p.chan ∈ M.1.L
    · rw [apply_xfer hp]; exact he
    · simp only [apply, hp, ↓reduceDIte]; exact he
  | redc f =>
    have hfe : e ≠ f := fun h => ht (h ▸ rfl)
    exact FinSet.mem_erase.mpr ⟨hfe, he⟩
  | rede => exact he

theorem mem_path {e : E} : ∀ (w : List Step) (M : RawState4 U E C), e ∈ M.1.L →
    (∀ t ∈ w, t ≠ .redc e) → e ∈ (applyPath M w).1.L
  | [], _, he, _ => he
  | t :: w, M, he, hw =>
    mem_path w (apply M t) (mem_step he (hw t (List.mem_cons_self ..)))
      (fun t' ht' => hw t' (List.mem_cons_of_mem _ ht'))

/-- One legal step keeps the owner of an endpoint it does not transfer, on a channel it does
    not remove, and its payload unless it writes or reads that endpoint. -/
theorem frame_step {M : RawState4 U E C} {t : Step} (hl : LegalStep ℓ M t) {p : Ref E}
    (hp : p.chan ∈ M.1.L) (hr : t ≠ .redc p.chan) (hx : ∀ q b, t ≠ .xfer p q b) :
    ∃ hp' : p.chan ∈ (apply M t).1.L, (apply M t).1.o ⟨p, hp'⟩ = M.1.o ⟨p, hp⟩ ∧
      ((∀ d v, t ≠ .write p d v) → (∀ u v, t ≠ .read p u v) →
        (apply M t).1.h ⟨p, hp'⟩ = M.1.h ⟨p, hp⟩) := by
  cases t with
  | comp => exact ⟨hp, rfl, fun _ _ => rfl⟩
  | write p' d v =>
    obtain ⟨hp', -⟩ := hl
    rw [apply_write hp']
    refine ⟨hp, rfl, fun hw _ => ?_⟩
    have hne : (⟨p, hp⟩ : Endpoint M.1.L) ≠ ⟨p', hp'⟩ := fun h => by
      have := congrArg Subtype.val h; subst this; exact hw d v rfl
    show (if (⟨p, hp⟩ : Endpoint M.1.L) = ⟨p', hp'⟩ then _ else _) = _
    simp only [hne, ↓reduceIte]; rfl
  | read p' u v =>
    obtain ⟨hp', -, d, hd⟩ := hl
    rw [apply_read hp' hd]
    refine ⟨hp, rfl, fun _ hr' => ?_⟩
    have hne : (⟨p, hp⟩ : Endpoint M.1.L) ≠ ⟨p', hp'⟩ := fun h => by
      have := congrArg Subtype.val h; subst this; exact hr' u v rfl
    show (if (⟨p, hp⟩ : Endpoint M.1.L) = ⟨p', hp'⟩ then _ else _) = _
    simp only [hne, ↓reduceIte]; rfl
  | spawn a b v e σ =>
    have hp' : p.chan ∈ (M.1.addChannelOrient σ e a b).L := by
      rw [addChannelOrient_L]; exact FinSet.mem_insert.mpr (Or.inr hp)
    exact ⟨hp', addChannelOrient_o_old hp hp', fun _ _ => addChannelOrient_h_old hp hp'⟩
  | dup a b q f σ =>
    have hp' : p.chan ∈ (M.1.addChannelOrient σ f a b).L := by
      rw [addChannelOrient_L]; exact FinSet.mem_insert.mpr (Or.inr hp)
    exact ⟨hp', addChannelOrient_o_old hp hp', fun _ _ => addChannelOrient_h_old hp hp'⟩
  | xfer p' q b =>
    obtain ⟨hp', -, -⟩ := hl
    rw [apply_xfer hp']
    have hne : (⟨p, hp⟩ : Endpoint M.1.L) ≠ ⟨p', hp'⟩ := fun h => by
      have := congrArg Subtype.val h; subst this; exact hx q b rfl
    refine ⟨hp, ?_, fun _ _ => rfl⟩
    show (if (⟨p, hp⟩ : Endpoint M.1.L) = ⟨p', hp'⟩ then b else _) = _
    simp only [hne, ↓reduceIte]; rfl
  | redc e =>
    have hpe : p.chan ≠ e := fun h => hr (h ▸ rfl)
    exact ⟨FinSet.mem_erase.mpr ⟨hpe, hp⟩, rfl, fun _ _ => rfl⟩
  | rede => exact ⟨hp, rfl, fun _ _ => rfl⟩

theorem frame_path {p : Ref E} : ∀ (w : List Step) (M : RawState4 U E C), LegalPath ℓ M w →
    ∀ (hp : p.chan ∈ M.1.L), (∀ t ∈ w, t ≠ .redc p.chan) → (∀ q b, TStep.xfer p q b ∉ w) →
    ∃ hp' : p.chan ∈ (applyPath M w).1.L, (applyPath M w).1.o ⟨p, hp'⟩ = M.1.o ⟨p, hp⟩ ∧
      ((∀ d v, TStep.write p d v ∉ w) → (∀ u v, TStep.read p u v ∉ w) →
        (applyPath M w).1.h ⟨p, hp'⟩ = M.1.h ⟨p, hp⟩)
  | [], _, _, hp, _, _ => ⟨hp, rfl, fun _ _ => rfl⟩
  | t :: w, M, ⟨hl, hw⟩, hp, hr, hx => by
    obtain ⟨hp1, ho1, hh1⟩ := frame_step hl hp (hr t (List.mem_cons_self ..))
      (fun q b h => hx q b (h ▸ List.mem_cons_self ..))
    obtain ⟨hp2, ho2, hh2⟩ := frame_path w (apply M t) hw hp1
      (fun t' ht' => hr t' (List.mem_cons_of_mem _ ht'))
      (fun q b h => hx q b (List.mem_cons_of_mem _ h))
    refine ⟨hp2, ho2.trans ho1, fun hwr hrd => ?_⟩
    exact (hh2 (fun d v h => hwr d v (List.mem_cons_of_mem _ h))
      (fun u v h => hrd u v (List.mem_cons_of_mem _ h))).trans
      (hh1 (fun d v h => hwr d v (h ▸ List.mem_cons_self ..))
        (fun u v h => hrd u v (h ▸ List.mem_cons_self ..)))

/-- Ownership survives a path that neither transfers the endpoint nor removes its channel. -/
theorem owns_path {w : List Step} {M : RawState4 U E C} (hl : LegalPath ℓ M w) {b : U}
    {p : Ref E} (ho : Owns M b p) (hr : ∀ t ∈ w, t ≠ .redc p.chan)
    (hx : ∀ q c, TStep.xfer p q c ∉ w) : Owns (applyPath M w) b p := by
  obtain ⟨hp, hpo⟩ := ho
  obtain ⟨hp', ho', -⟩ := frame_path w M hl hp hr hx
  exact ⟨hp', ho'.trans hpo⟩

/-! ### Allocation -/

/-- The allocations of one step. -/
def allocOf (κ : Kd) : Step → Option (Tag × E)
  | .spawn _ _ _ e _ => some (.control, e)
  | .dup _ _ _ f _ =>
      some (match κ with | .prov _ _ _ => .service | .bind _ => .bind | _ => .chan, f)
  | _ => none

theorem allocChans_eq (κ : Kd) (w : List Step) : allocChans κ w = w.filterMap (allocOf κ) := by
  unfold allocChans allocOf; rfl

theorem allocChans_append (κ : Kd) (w₁ w₂ : List Step) :
    allocChans κ (w₁ ++ w₂) = allocChans κ w₁ ++ allocChans κ w₂ := by
  simp only [allocChans_eq, List.filterMap_append]

theorem allocChans_writes (κ : Kd) (base : C) : ∀ W : IO E C,
    allocChans κ (writesFrom (U := U) base W) = []
  | [] => rfl
  | (p, v) :: rest => by
    show allocChans κ (TStep.write p (base + outSum rest) v :: writesFrom base rest) = []
    rw [allocChans_eq, List.filterMap_cons]
    exact (allocChans_eq κ _).symm.trans (allocChans_writes κ base rest)

theorem allocChans_reads (κ : Kd) {V : IO E C} {reads : List Step} (h : ReadsFor V reads) :
    allocChans κ reads = [] := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    obtain ⟨u, rfl⟩ := hx
    rw [allocChans_eq, List.filterMap_cons]
    exact (allocChans_eq κ _).symm.trans ih

/-- In a legal path without removals, every allocated name is fresh at the start, live at the
    end, and allocated once. -/
theorem alloc_path (κ : Kd) : ∀ (w : List Step) (M : RawState4 U E C), LegalPath ℓ M w →
    (∀ e, TStep.redc e ∉ w) →
    (∀ x, x ∈ M.1.L → x ∈ (applyPath M w).1.L) ∧
    (∀ τ e, (τ, e) ∈ allocChans κ w → e ∉ M.1.L ∧ e ∈ (applyPath M w).1.L) ∧
    (∀ τ τ' e, (τ, e) ∈ allocChans κ w → (τ', e) ∈ allocChans κ w → τ = τ')
  | [], _, _, _ => ⟨fun _ h => h, by simp [allocChans], by simp [allocChans]⟩
  | t :: w, M, ⟨hl, hw⟩, hnr => by
    have hnr' : ∀ e, TStep.redc e ∉ w := fun e h => hnr e (List.mem_cons_of_mem _ h)
    obtain ⟨hsub, hnew, huniq⟩ := alloc_path κ w (apply M t) hw hnr'
    have hkeep : ∀ x, x ∈ M.1.L → x ∈ (apply M t).1.L := fun x hx =>
      mem_step hx (fun h => hnr x (h ▸ List.mem_cons_self ..))
    have hnone : allocOf κ t = none → allocChans κ (t :: w) = allocChans κ w := fun h => by
      simp only [allocChans_eq, List.filterMap_cons, h]
    have hsome : ∀ y, allocOf κ t = some y → allocChans κ (t :: w) = y :: allocChans κ w :=
      fun y h => by simp only [allocChans_eq, List.filterMap_cons, h]
    -- a step that allocates `f`: `f` is fresh, and the later names differ from it
    have fresh_case : ∀ y : Tag × E, allocOf κ t = some y → y.2 ∉ M.1.L ∧
        y.2 ∈ (apply M t).1.L ∧ ∀ x, x ∈ M.1.L → x ≠ y.2 := by
      intro y hy
      cases t with
      | spawn a b v f σ =>
        simp only [allocOf, Option.some.injEq] at hy; subst hy
        obtain ⟨-, -, -, hf⟩ := hl
        refine ⟨hf, ?_, fun x hx h => hf (by subst h; exact hx)⟩
        show f ∈ (M.1.addChannelOrient σ f a b).L
        rw [addChannelOrient_L]; exact FinSet.mem_insert.mpr (Or.inl rfl)
      | dup a b q f σ =>
        simp only [allocOf, Option.some.injEq] at hy; subst hy
        obtain ⟨-, -, hf⟩ := hl
        refine ⟨hf, ?_, fun x hx h => hf (by subst h; exact hx)⟩
        show f ∈ (M.1.addChannelOrient σ f a b).L
        rw [addChannelOrient_L]; exact FinSet.mem_insert.mpr (Or.inl rfl)
      | _ => simp [allocOf] at hy
    refine ⟨fun x hx => hsub x (hkeep x hx), ?_, ?_⟩
    · intro τ e he
      cases hat : allocOf κ t with
      | none =>
        rw [hnone hat] at he
        obtain ⟨h1, h2⟩ := hnew τ e he
        exact ⟨fun h' => h1 (hkeep e h'), h2⟩
      | some y =>
        rw [hsome y hat] at he
        rcases List.mem_cons.mp he with h | h
        · obtain ⟨h1, h2, -⟩ := fresh_case y hat
          rw [← h] at h1 h2
          exact ⟨h1, hsub _ h2⟩
        · obtain ⟨h1, h2⟩ := hnew τ e h
          exact ⟨fun h' => h1 (hkeep e h'), h2⟩
    · intro τ τ' e he he'
      cases hat : allocOf κ t with
      | none =>
        rw [hnone hat] at he he'
        exact huniq τ τ' e he he'
      | some y =>
        rw [hsome y hat] at he he'
        obtain ⟨-, hy2, -⟩ := fresh_case y hat
        -- names allocated later are not live after this step, unlike `y.2`
        have later : ∀ τ'', (τ'', e) ∈ allocChans κ w → e ≠ y.2 := fun τ'' h h' =>
          (hnew τ'' e h).1 (by rw [h']; exact hy2)
        rcases List.mem_cons.mp he with h | h <;> rcases List.mem_cons.mp he' with h' | h'
        · rw [← h] at h'; exact (Prod.mk.inj h').1.symm
        · exact absurd (congrArg Prod.snd h) (later τ' h')
        · exact absurd (congrArg Prod.snd h') (later τ h)
        · exact huniq τ τ' e h h'

/-! ### Private data under reads and writes -/

/-- Reads of a selection owned by `a` change only `a`'s private coordinate, and keep it live. -/
theorem reads_gamma {a : U} {V : IO E C} {reads : List Step} (hR : ReadsFor V reads) :
    ∀ (M : RawState4 U E C), LegalPath ℓ M reads → (∀ x ∈ V, Owns M a x.1) →
    (∀ y, y ≠ a → (applyPath M reads).2.lookup y = M.2.lookup y) ∧
    (a ∈ M.2.dom → a ∈ (applyPath M reads).2.dom) := by
  induction hR with
  | nil => exact fun _ _ _ => ⟨fun _ _ => rfl, id⟩
  | @cons x t V reads hx _ ih =>
    intro M hl hV
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨⟨hp, -, d, hd⟩, hl'⟩ := hl
    obtain ⟨hx1, hxo⟩ := hV x (List.mem_cons_self ..)
    have hown : M.1.o (Endpoint.dual (⟨x.1.dual, hp⟩ : Endpoint M.1.L)) = a := by
      rw [← hxo]; exact owner_congr (Ref.dual_dual x.1) _ _
    have hd' : M.2.lookup a = some d := by rw [← hown]; exact hd
    have hM : apply M (.read x.1.dual u x.2) =
        (M.1.updatePayload ⟨x.1.dual, hp⟩ u, M.2.insert a (d + x.2)) :=
      apply_read' hp hown hd'
    have hV' : ∀ z ∈ V, Owns (apply M (.read x.1.dual u x.2)) a z.1 := by
      intro z hz; rw [hM]; exact hV z (List.mem_cons_of_mem _ hz)
    obtain ⟨h1, h2⟩ := ih _ hl' hV'
    refine ⟨fun y hy => ?_, fun _ => ?_⟩
    · show (applyPath (apply M _) reads).2.lookup y = _
      rw [h1 y hy, hM]; simp [hy]
    · apply h2
      rw [hM]; exact FinMap.mem_dom_iff_exists.mpr ⟨d + x.2, by simp⟩

/-- Writes of outputs owned by `a`, from `base + Out(W)`, leave exactly `base` at `a`. -/
theorem writes_gamma {a : U} (base : C) : ∀ (W : IO E C) (M : RawState4 U E C),
    LegalPath ℓ M (writesFrom base W) → (∀ x ∈ W, Owns M a x.1) →
    M.2.lookup a = some (base + outSum W) →
    ∀ y, (applyPath M (writesFrom base W)).2.lookup y = (M.2.insert a base).lookup y
  | [], M, _, _, ha, y => by
    show M.2.lookup y = _
    by_cases hy : y = a
    · subst hy; rw [ha]; simp [outSum]
    · simp [hy]
  | (p, v) :: rest, M, ⟨⟨hp, _⟩, hl⟩, hW, ha, y => by
    obtain ⟨hp', ho⟩ := hW (p, v) (List.mem_cons_self ..)
    have hM : apply M (.write p (base + outSum rest) v) =
        (M.1.updatePayload ⟨p, hp⟩ (M.1.h ⟨p, hp⟩ + v), M.2.insert a (base + outSum rest)) := by
      rw [apply_write hp, show M.1.o ⟨p, hp⟩ = a from ho]
    have h := writes_gamma base rest _ hl
      (fun x hx => by rw [hM]; exact hW x (List.mem_cons_of_mem _ hx))
      (by rw [hM]; simp) y
    show (applyPath (apply M _) (writesFrom base rest)).2.lookup y = _
    rw [h, hM]
    by_cases hy : y = a
    · subst hy; simp
    · simp [hy]

end Frame

end Entelia.Kernel
