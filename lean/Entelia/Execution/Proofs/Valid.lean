/-
  Entelia EM — Proofs: identity invariants of a legal history (stage E-L4)

  A legal history from a valid `M0` replays to a valid state whose identities are defined
  exactly on the live executors and channels and are injective. `IdOK` and `Bound` are
  proof-internal predicates; they add nothing to the EM.
-/

import Entelia.Execution.Proofs.Easy

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-- The identity part of `Valid_K` for a state and identity maps. -/
def IdOK (M : RawState4 U E C) (ι : Ids U E) : Prop :=
  (∀ a, (ι.exec a).isSome = true ↔ a ∈ M.2.dom) ∧
  (∀ a b c, ι.exec a = some c → ι.exec b = some c → a = b) ∧
  (∀ e, (ι.chan e).isSome = true ↔ e ∈ M.1.L) ∧
  (∀ e f r, ι.chan e = some r → ι.chan f = some r → e = f)

/-- Every allocated reference in `ι` is before position `(i, n)`. -/
def Bound (i n : Nat) (ι : Ids U E) : Prop :=
  (∀ x g i' n', ι.exec x = some (.alloc g i' n') → i' < i ∨ (i' = i ∧ n' < n)) ∧
  (∀ x g i' n', ι.chan x = some (.alloc g i' n') → i' < i ∨ (i' = i ∧ n' < n))

theorem bound_ids0 : Bound 1 1 (ids0 M0) := by
  constructor <;> intro x g i' n' h <;> simp only [ids0] at h <;> split at h <;> simp at h

theorem bound_next {i n : Nat} {ι : Ids U E} (h : Bound i n ι) : Bound (i + 1) 1 ι := by
  constructor <;> intro x g i' n' hx
  · rcases h.1 x g i' n' hx with h | ⟨rfl, _⟩
    · exact Or.inl (Nat.lt_succ_of_lt h)
    · exact Or.inl (Nat.lt_succ_self _)
  · rcases h.2 x g i' n' hx with h | ⟨rfl, _⟩
    · exact Or.inl (Nat.lt_succ_of_lt h)
    · exact Or.inl (Nat.lt_succ_self _)

theorem bound_idStep {g i n : Nat} {ι : Ids U E} (t : TStep U E C) (h : Bound i n ι) :
    Bound i (n + 1) (idStep g i n ι t) := by
  have w1 : ∀ i' n', (i' < i ∨ (i' = i ∧ n' < n)) → i' < i ∨ (i' = i ∧ n' < n + 1) := by
    intro i' n' h
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Nat.lt_succ_of_lt h2⟩
  have wn : ∀ g' i' n', (Cre.alloc g i n : Cre U) = .alloc g' i' n' →
      i' < i ∨ (i' = i ∧ n' < n + 1) := by
    intro g' i' n' h; cases h; exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩
  have wc : ∀ g' i' n', (CRef.alloc g i n : CRef E) = .alloc g' i' n' →
      i' < i ∨ (i' = i ∧ n' < n + 1) := by
    intro g' i' n' h; cases h; exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩
  cases t with
  | spawn a c v e σ =>
    constructor <;> intro x g' i' n' hx <;> simp only [idStep, upd] at hx <;> split at hx
    · exact wn g' i' n' (Option.some.inj hx)
    · exact w1 i' n' (h.1 x g' i' n' hx)
    · exact wc g' i' n' (Option.some.inj hx)
    · exact w1 i' n' (h.2 x g' i' n' hx)
  | dup a c q f σ =>
    constructor <;> intro x g' i' n' hx <;> simp only [idStep, upd] at hx
    · exact w1 i' n' (h.1 x g' i' n' hx)
    · split at hx
      · exact wc g' i' n' (Option.some.inj hx)
      · exact w1 i' n' (h.2 x g' i' n' hx)
  | redc e =>
    constructor <;> intro x g' i' n' hx <;> simp only [idStep, upd] at hx
    · exact w1 i' n' (h.1 x g' i' n' hx)
    · split at hx
      · simp at hx
      · exact w1 i' n' (h.2 x g' i' n' hx)
  | rede a =>
    constructor <;> intro x g' i' n' hx <;> simp only [idStep, upd] at hx
    · split at hx
      · simp at hx
      · exact w1 i' n' (h.1 x g' i' n' hx)
    · exact w1 i' n' (h.2 x g' i' n' hx)
  | comp => exact ⟨fun x g' i' n' hx => w1 i' n' (h.1 x g' i' n' hx),
      fun x g' i' n' hx => w1 i' n' (h.2 x g' i' n' hx)⟩
  | write => exact ⟨fun x g' i' n' hx => w1 i' n' (h.1 x g' i' n' hx),
      fun x g' i' n' hx => w1 i' n' (h.2 x g' i' n' hx)⟩
  | read => exact ⟨fun x g' i' n' hx => w1 i' n' (h.1 x g' i' n' hx),
      fun x g' i' n' hx => w1 i' n' (h.2 x g' i' n' hx)⟩
  | xfer => exact ⟨fun x g' i' n' hx => w1 i' n' (h.1 x g' i' n' hx),
      fun x g' i' n' hx => w1 i' n' (h.2 x g' i' n' hx)⟩

theorem bound_idPath {g i : Nat} :
    ∀ {n : Nat} {ι : Ids U E} (w : List (TStep U E C)), Bound i n ι →
      Bound (i + 1) 1 (idPath g i n ι w)
  | _, _, [], h => bound_next h
  | _, _, t :: w, h => bound_idPath w (bound_idStep t h)

theorem mem_dom_insert_of_mem {m : FinMap U C} {a x : U} {v : C} (ha : a ∈ m.dom) :
    x ∈ (m.insert a v).dom ↔ x ∈ m.dom := by
  rw [FinMap.mem_dom, FinMap.mem_dom, FinMap.lookup_insert]
  by_cases h : x = a
  · subst h; simp; exact FinMap.mem_dom.1 ha
  · simp [h]

/-- Executors after a legal step. -/
theorem mem_dom_apply {M : RawState4 U E C} {t : TStep U E C} (hl : LegalStep ℓ M t) (x : U) :
    x ∈ (apply M t).2.dom ↔
      match t with
      | .spawn _ c _ _ _ => x = c ∨ x ∈ M.2.dom
      | .rede a => x ≠ a ∧ x ∈ M.2.dom
      | _ => x ∈ M.2.dom := by
  obtain ⟨g, m⟩ := M
  cases t with
  | comp a d' =>
    obtain ⟨d, hd, _⟩ := hl
    exact mem_dom_insert_of_mem (FinMap.mem_dom.2 (by simp only at hd; simp [hd]))
  | write p d v =>
    obtain ⟨hp, hd⟩ := hl
    simp only [apply, hp, ↓reduceDIte]
    exact mem_dom_insert_of_mem (FinMap.mem_dom.2 (by simp only at hd; simp [hd]))
  | read p u v =>
    obtain ⟨hp, _, d, hd⟩ := hl
    have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint g.L))) = some d := hd
    simp only [apply, hp, ↓reduceDIte, hd']
    exact mem_dom_insert_of_mem (FinMap.mem_dom.2 (by simp [hd']))
  | spawn a c v e σ => simp [apply, FinMap.mem_dom]
  | dup => rfl
  | xfer => simp only [apply]; split <;> rfl
  | redc => rfl
  | rede a => simp [apply, FinMap.mem_dom]

theorem idOK_step {M : RawState4 U E C} {t : TStep U E C} {ι : Ids U E} {g i n : Nat}
    (hl : LegalStep ℓ M t) (hok : IdOK M ι) (hb : Bound i n ι) :
    IdOK (apply M t) (idStep g i n ι t) := by
  obtain ⟨hdom, hinj, hL, hcinj⟩ := hok
  have hd := mem_dom_apply hl
  have hm := mem_L_apply M t
  cases t with
  | spawn a c v e σ =>
    obtain ⟨_, _, hc, he⟩ := hl
    refine ⟨fun x => ?_, fun x y r hx hy => ?_, fun x => ?_, fun x y r hx hy => ?_⟩
    · rw [hd]; simp only [idStep, upd]; split
      · simp_all
      · simp_all
    · simp only [idStep, upd] at hx hy
      split at hx <;> split at hy
      · simp_all
      · next hxc hyc =>
        obtain rfl := Option.some.inj hx; rcases hb.1 y g i n hy with h | ⟨_, h⟩ <;> omega
      · next hxc hyc =>
        obtain rfl := Option.some.inj hy; rcases hb.1 x g i n hx with h | ⟨_, h⟩ <;> omega
      · exact hinj x y r hx hy
    · rw [hm]; simp only [idStep, upd]; split
      · simp_all
      · simp_all
    · simp only [idStep, upd] at hx hy
      split at hx <;> split at hy
      · simp_all
      · obtain rfl := Option.some.inj hx; rcases hb.2 y g i n hy with h | ⟨_, h⟩ <;> omega
      · obtain rfl := Option.some.inj hy; rcases hb.2 x g i n hx with h | ⟨_, h⟩ <;> omega
      · exact hcinj x y r hx hy
  | dup a c q f σ =>
    refine ⟨fun x => ?_, hinj, fun x => ?_, fun x y r hx hy => ?_⟩
    · rw [hd]; exact hdom x
    · rw [hm]; simp only [idStep, upd]; split
      · simp_all
      · simp_all
    · simp only [idStep, upd] at hx hy
      split at hx <;> split at hy
      · simp_all
      · obtain rfl := Option.some.inj hx; rcases hb.2 y g i n hy with h | ⟨_, h⟩ <;> omega
      · obtain rfl := Option.some.inj hy; rcases hb.2 x g i n hx with h | ⟨_, h⟩ <;> omega
      · exact hcinj x y r hx hy
  | redc e =>
    refine ⟨fun x => ?_, hinj, fun x => ?_, fun x y r hx hy => ?_⟩
    · rw [hd]; exact hdom x
    · rw [hm]; simp only [idStep, upd]; split
      · simp_all
      · simp_all
    · simp only [idStep, upd] at hx hy
      split at hx <;> split at hy
      · simp at hx
      · simp at hx
      · simp at hy
      · exact hcinj x y r hx hy
  | rede a =>
    refine ⟨fun x => ?_, fun x y r hx hy => ?_, fun x => ?_, hcinj⟩
    · rw [hd]; simp only [idStep, upd]; split
      · simp_all
      · simp_all
    · simp only [idStep, upd] at hx hy
      split at hx <;> split at hy
      · simp at hx
      · simp at hx
      · simp at hy
      · exact hinj x y r hx hy
    · rw [hm]; exact hL x
  | comp => exact ⟨fun x => (hdom x).trans (hd x).symm, hinj, fun x => (hL x).trans (hm x).symm, hcinj⟩
  | write => exact ⟨fun x => (hdom x).trans (hd x).symm, hinj, fun x => (hL x).trans (hm x).symm, hcinj⟩
  | read => exact ⟨fun x => (hdom x).trans (hd x).symm, hinj, fun x => (hL x).trans (hm x).symm, hcinj⟩
  | xfer => exact ⟨fun x => (hdom x).trans (hd x).symm, hinj, fun x => (hL x).trans (hm x).symm, hcinj⟩

theorem idOK_path {g i : Nat} :
    ∀ {M : RawState4 U E C} {n : Nat} {ι : Ids U E} {w : List (TStep U E C)},
      LegalPath ℓ M w → IdOK M ι → Bound i n ι → IdOK (applyPath M w) (idPath g i n ι w)
  | _, _, _, [], _, hok, _ => hok
  | _, _, _, t :: _, ⟨hl, hw⟩, hok, hb => by
    simp only [applyPath, idPath]; exact idOK_path hw (idOK_step hl hok hb) (bound_idStep t hb)

theorem bound_idsFrom :
    ∀ {i : Nat} {ι : Ids U E} (J : List (Record U E C)), Bound i 1 ι →
      Bound (i + J.length) 1 (idsFrom i ι J)
  | _, _, [], h => by simpa [idsFrom] using h
  | i, _, j :: J, h => by
    have := bound_idsFrom J (bound_idPath (g := j.gen) (i := i) j.steps h)
    simp only [idsFrom, List.length_cons]
    rw [show i + (J.length + 1) = i + 1 + J.length by omega]; exact this

theorem legalFrom_valid :
    ∀ {M : RawState4 U E C} {ι : Ids U E} {i g : Nat} {J : List (Record U E C)},
      LegalFrom ℓ M ι i g J → Valid4 M → IdOK M ι → Bound i 1 ι →
      Valid4 (replayFrom M J) ∧ IdOK (replayFrom M J) (idsFrom i ι J)
  | _, _, _, _, [], _, hv, hok, _ => ⟨hv, hok⟩
  | M, ι, i, _, j :: J, ⟨_, _, ⟨a, _, hw, _⟩, hrest⟩, hv, hok, hb => by
    have hlp := execPath_legalPath hw
    simp only [replayFrom, idsFrom]
    exact legalFrom_valid hrest (legalPath_valid hv hlp) (idOK_path hlp hok hb)
      (bound_idPath j.steps hb)

theorem idOK_ids0 (hv : Valid4 M0) : IdOK M0 (ids0 M0) := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := e_A1 (ℓ := fun _ _ => True) hv
  exact ⟨h1, h2, h3, h4⟩

theorem valid_of_legal (hv : Valid4 M0) {J : List (Record U E C)} (hJ : LegalHistory ℓ M0 J) :
    Valid4 (replay M0 J) ∧ IdOK (replay M0 J) (ids M0 J) :=
  legalFrom_valid hJ hv (idOK_ids0 hv) bound_ids0

theorem replayFrom_append_single (r : Record U E C) :
    ∀ (M : RawState4 U E C) (J : List (Record U E C)),
      replayFrom M (J ++ [r]) = applyPath (replayFrom M J) r.steps
  | _, [] => rfl
  | M, j :: J => replayFrom_append_single r (applyPath M j.steps) J

/-- A non-empty commit's record carries no declared context. -/
theorem decl_commit {g : Nat} {cre : Cre U} {w : List (TStep U E C)} (h : w ≠ []) :
    (⟨g, cre, w, none⟩ : Record U E C).decl.isSome = (⟨g, cre, w, none⟩ : Record U E C).steps.isEmpty := by
  cases w with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem legalFrom_append_single (r : Record U E C) :
    ∀ {M : RawState4 U E C} {ι : Ids U E} {i g : Nat} {J : List (Record U E C)},
      LegalFrom ℓ M ι i g J → g ≤ r.gen → (∀ j ∈ J, j.gen ≤ r.gen) →
      r.decl.isSome = r.steps.isEmpty →
      (∃ a, (r.steps ≠ [] ∨ a ∈ (replayFrom M J).2.dom) ∧
        ExecPath ℓ a (replayFrom M J) r.steps ∧ (idsFrom i ι J).exec a = some r.cre) →
      LegalFrom ℓ M ι i g (J ++ [r])
  | _, _, _, _, [], _, hg, _, hd, hx => ⟨hg, hd, hx, trivial⟩
  | _, _, _, _, j :: _, ⟨hgj, hdj, hex, hrest⟩, _, hJ, hd, hx =>
    ⟨hgj, hdj, hex, legalFrom_append_single r hrest (hJ j List.mem_cons_self)
      (fun j' hj' => hJ j' (List.mem_cons_of_mem _ hj')) hd hx⟩

theorem legalFrom_take :
    ∀ {M : RawState4 U E C} {ι : Ids U E} {i g : Nat} {J : List (Record U E C)} (m : Nat),
      LegalFrom ℓ M ι i g J → LegalFrom ℓ M ι i g (J.take m)
  | _, _, _, _, [], m, _ => by simp; trivial
  | _, _, _, _, _ :: _, 0, _ => trivial
  | _, _, _, _, _ :: _, m + 1, ⟨hg, hd, hex, hrest⟩ => ⟨hg, hd, hex, legalFrom_take m hrest⟩

/-- `Valid_K` from a legal history, its replay and the generation bound. -/
theorem validE_of (hv : Valid4 M0) {k : EState U E C} (hJ : LegalHistory ℓ M0 k.J)
    (hr : replay M0 k.J = k.M) (hg : ∀ j ∈ k.J, j.gen ≤ k.η) : ValidE ℓ M0 k := by
  obtain ⟨hv', h1, h2, h3, h4⟩ := valid_of_legal hv hJ
  rw [hr] at hv' h1 h3
  exact ⟨hv', hJ, hr, hg, h1, h2, h3, h4⟩

/-- E-S1 (preservation). -/
theorem e_S1 : E_S1 ℓ M0 := by
  intro hv k k' ⟨_, hJ, hr, hg, _⟩ hst
  have hr' : replayFrom M0 k.J = k.M := hr
  rcases hst with ⟨a, w, cre, hex, hcre, hJ', hη⟩ | ⟨a, V, cre, ha, hcre, hM, hJ', hη⟩ | ⟨m, hm, rfl⟩
  · have hM : k'.M = applyPath k.M w := hex.2.2
    refine validE_of hv ?_ ?_ ?_
    · rw [hJ']
      refine legalFrom_append_single _ hJ (Nat.zero_le _) hg (decl_commit hex.1) ⟨a, ?_, ?_, hcre⟩
      · exact Or.inl hex.1
      · simp only [hr']; exact hex.2.1
    · rw [hJ', replay, replayFrom_append_single, ← replay, hr, hM]
    · rw [hJ', hη]; intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · exact hg j hj
      · simp at hj; rw [hj]; exact Nat.le_refl _
  · refine validE_of hv ?_ ?_ ?_
    · rw [hJ']
      refine legalFrom_append_single _ hJ (Nat.zero_le _) hg rfl ⟨a, ?_, trivial, hcre⟩
      exact Or.inr (by simp only [hr']; exact ha)
    · rw [hJ', replay, replayFrom_append_single, ← replay, hr, hM]; rfl
    · rw [hJ', hη]; intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · exact hg j hj
      · simp at hj; rw [hj]; exact Nat.le_refl _
  · exact validE_of hv (legalFrom_take m hJ) rfl
      (fun j hj => Nat.le_succ_of_le (hg j (List.mem_of_mem_take hj)))

/-- E-S2 (safety). -/
theorem e_S2 : E_S2 ℓ M0 := by
  intro hv k hk
  unfold Reach at hk
  suffices h : ∀ k1 k2 : EState U E C, (em ℓ M0).Steps k1 k2 → ValidE ℓ M0 k1 →
      ValidE ℓ M0 k2 from h _ _ hk (e_A1 hv)
  intro k1 k2 hs
  induction hs with
  | refl => exact id
  | step hst _ ih => exact fun h => ih (e_S1 hv _ _ h hst)

/-- E-D1 (replay). -/
theorem e_D1 : E_D1 ℓ M0 := by
  intro hv k hk
  obtain ⟨_, hJ, hr, _⟩ := e_S2 hv k hk
  exact ⟨hJ, hr⟩

/-- E-D2 (prefix recovery). -/
theorem e_D2 : E_D2 ℓ M0 := by
  intro hv k k' i hk hres
  refine ⟨e_S1 hv k k' hk (Or.inr (Or.inr ⟨i, hres⟩)), legalFrom_take i hk.2.1, ?_⟩
  rw [hres.2]

end Entelia.Execution
