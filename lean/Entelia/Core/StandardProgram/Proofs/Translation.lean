/-
  Entelia-Core — Proofs: the Standard Program Model (`spec/core.md`: the translation of a Standard Program,
  the program guarantees)

  program refinement: a well-formed Standard Program is a Typed Program Model program (clauses 1–4:
  `translation_agree_iff`, `translation_legal`, `translation_keeps_type`, `translation_spawns_typed`;
  `programs_of_wellFormed` for an instance all of whose types are Standard Programs;
  `keptFor_of_wellFormed`, `childrenFor_of` for Concrete Execution Model's per-type hypotheses).

  The expansion of a commit (`commit_expansion`): from the decoded state before to the state
  after, a path of handler and transition edges. Program transition integrity (`expansion_follows_graph`,
  `expansion_refines`) and program invariant preservation (`expansion_preserves_invariant`) follow on every
  expansion. Event handling, structural part (`translation_read_handled`): every read of a commit takes in
  an admitted, handled channel event.
-/

import Entelia.Core.StandardProgram

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C]
variable {I : Instance E C} {τ : I.T} {P : StandardProgram I τ}

/-! ## Local executions -/

/-- A local execution that does not end the executor contains no `terminate`. -/
theorem localExecutionPath_live_no_term {ℓ : C → C → Prop} :
    ∀ {Λ : LocalView E C} {w : List (LocalStep E C)} {Λ' : LocalView E C}, LocalExecutionPath ℓ Λ w (some Λ') →
      LocalStep.terminate ∉ w
  | _, [], _, _ => List.not_mem_nil
  | Λ, s :: w, Λ', ⟨_, h⟩ => by
    intro hm
    cases hs : applyLocalStep Λ s with
    | none => rw [hs] at h; cases h.2
    | some Λ1 =>
      rw [hs] at h
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [applyLocalStep] at hs
      · exact localExecutionPath_live_no_term h hm

/-- The data after a final Compute. -/
theorem lpriv_append_compute (c : C) :
    ∀ (d : C) (w : List (LocalStep E C)), CEM.dataAfterSteps d (w ++ [.compute c]) = c
  | _, [] => rfl
  | d, s :: w => by
    cases s <;> simp only [List.cons_append, CEM.dataAfterSteps] <;> exact lpriv_append_compute c _ w

/-! ## Program refinement: clause 1 (observation) -/

theorem StandardProgram.intake_agree (hV : P.WellFormed) :
    ∀ {Λ1 : LocalView E C} {x : P.X} {w : List (LocalStep E C)} {Λk : LocalView E C} {xk : P.X}
      {evs : List (InputEvent E C P.Input)}, P.Intake Λ1 x w Λk xk evs → ∀ {Λ2 : LocalView E C}, Λ1.Agree Λ2 →
      ∃ Λk2, P.Intake Λ2 x w Λk2 xk evs ∧ Λk.Agree Λk2
  | _, _, _, _, _, _, .nil Λ x, Λ2, h => ⟨Λ2, .nil Λ2 x, h⟩
  | Λ1, x, _, _, _, _, @StandardProgram.Intake.channel _ _ _ _ _ _ _ _ x1 p u m _ _ _ _ ha hh hi, Λ2, h => by
    obtain ⟨Λk2, hi2, hk⟩ := StandardProgram.intake_agree hV hi (agree_read h (P.enc x1) p u)
    exact ⟨Λk2, .channel (hV.admit_agree _ _ h _ _ ha) (hV.h_agree _ _ h _ _ _ hh) hi2, hk⟩
  | Λ1, x, _, _, _, _, @StandardProgram.Intake.external _ _ _ _ _ _ _ _ x1 i _ _ _ _ ha hh hi, Λ2, h => by
    obtain ⟨Λk2, hi2, hk⟩ := StandardProgram.intake_agree hV hi (agree_compute h (P.enc x1))
    exact ⟨Λk2, .external (hV.admit_agree _ _ h _ _ ha) (hV.h_agree _ _ h _ _ _ hh) hi2, hk⟩

theorem StandardProgram.translation_of_agree (hV : P.WellFormed) {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2)
    {w : List (LocalStep E C)} (hB : P.Translation Λ1 w) : P.Translation Λ2 w := by
  obtain ⟨x0, hx0, hc⟩ := hB
  refine ⟨x0, h.data ▸ hx0, ?_⟩
  rcases hc with ⟨hw, hr⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩
  · exact Or.inl ⟨hw, hV.rest_agree _ _ h _ hr⟩
  · obtain ⟨Λk2, hi2, hk⟩ := StandardProgram.intake_agree hV hi h
    obtain ⟨r2, hl2, _, _⟩ := observation_suffices (ℓ := I.ℓ) Λ1 Λ2 w r h hl
    refine Or.inr ⟨wi, Λk2, xk, evs, o, x', f, hi2, ?_, hf, hw, r2, hl2⟩
    rcases ht with h0 | ht
    · exact Or.inl h0
    · exact Or.inr (hV.t_agree _ _ hk _ _ _ ht)

/-- Clause 1. -/
theorem StandardProgram.translation_agree_iff (hV : P.WellFormed) {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) (w : List (LocalStep E C)) :
    P.Translation Λ1 w ↔ P.Translation Λ2 w :=
  ⟨StandardProgram.translation_of_agree hV h, StandardProgram.translation_of_agree hV h.symm⟩

/-! ## Program refinement: clauses 2–4 -/

/-- Clause 2. -/
theorem StandardProgram.translation_legal {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : P.Translation Λ w) (hw : w ≠ []) :
    ∃ r, LocalExecution I.ℓ Λ w r := by
  obtain ⟨_, _, ⟨h0, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, r, hl⟩⟩ := hB
  · exact absurd h0 hw
  · exact ⟨r, hl⟩

/-- Clause 3: the final Compute writes the typed state. -/
theorem StandardProgram.translation_keeps_type (hV : P.WellFormed) {Λ Λ' : LocalView E C} {w : List (LocalStep E C)} (hB : P.Translation Λ w)
    (hl : LocalExecution I.ℓ Λ w (some Λ')) : typeOf I Λ'.data = some τ := by
  obtain ⟨_, _, ⟨h0, _⟩ | ⟨wi, _, _, _, o, x', f, _, _, hf, hw, _⟩⟩ := hB
  · exact absurd h0 hl.1
  · rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', rfl⟩
    · rw [CEM.localExecution_data hl, hw, lpriv_append_compute]; exact hV.typed x'
    · exact absurd (by rw [hw]; simp) (localExecutionPath_live_no_term hl.2)

theorem StandardProgram.intake_no_spawn :
    ∀ {Λ : LocalView E C} {x : P.X} {w : List (LocalStep E C)} {Λk : LocalView E C} {xk : P.X}
      {evs : List (InputEvent E C P.Input)}, P.Intake Λ x w Λk xk evs → ∀ v e σ, LocalStep.spawn v e σ ∉ w
  | _, _, _, _, _, _, .nil _ _, _, _, _ => List.not_mem_nil
  | _, _, _, _, _, _, .channel _ _ hi, v, e, σ => by
    simp only [List.mem_cons, reduceCtorEq, false_or]; exact StandardProgram.intake_no_spawn hi v e σ
  | _, _, _, _, _, _, .external _ _ hi, v, e, σ => by
    simp only [List.mem_cons, reduceCtorEq, false_or]; exact StandardProgram.intake_no_spawn hi v e σ

/-- Every read of an intake takes in a channel event that is admitted and handled on the view
    reached so far. -/
theorem StandardProgram.intake_read :
    ∀ {Λ : LocalView E C} {x : P.X} {w : List (LocalStep E C)} {Λk : LocalView E C} {xk : P.X}
      {evs : List (InputEvent E C P.Input)}, P.Intake Λ x w Λk xk evs → ∀ {p u m},
      LocalStep.read p u m ∈ w →
      ∃ (Λ' : LocalView E C) (x x' : P.X), P.Admit Λ' x (.channel p m) ∧ P.H Λ' x (.channel p m) x'
  | _, _, _, _, _, _, .nil _ _, _, _, _, hr => absurd hr List.not_mem_nil
  | Λ, x, _, _, _, _, .channel (x1 := x1) ha hh hi, p, u, m, hr => by
    rcases List.mem_cons.1 hr with he | hr
    · injection he with h1 h2 h3; subst h1 h3; exact ⟨Λ, x, x1, ha, hh⟩
    · rcases List.mem_cons.1 hr with he | hr
      · cases he
      · exact StandardProgram.intake_read hi hr
  | _, _, _, _, _, _, .external _ _ hi, _, _, _, hr => by
    rcases List.mem_cons.1 hr with he | hr
    · cases he
    · exact StandardProgram.intake_read hi hr

/-- Event handling (structural part): input from channels is taken in only by handlers, only when
    admitted: every read of a commit of `B_τ[P]` reads a channel event that `Admit` admits and a
    handler handles, on the view reached so far. -/
theorem StandardProgram.translation_read_handled (hV : P.WellFormed) {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : P.Translation Λ w)
    {p : Endpoint E} {u m : C} (hr : LocalStep.read p u m ∈ w) :
    ∃ (Λ' : LocalView E C) (x x' : P.X), P.Admit Λ' x (.channel p m) ∧ P.H Λ' x (.channel p m) x' := by
  obtain ⟨_, _, ⟨rfl, _⟩ | ⟨wi, _, _, _, o, x', f, hi, ht, hf, rfl, _⟩⟩ := hB
  · exact absurd hr List.not_mem_nil
  · rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact StandardProgram.intake_read hi hr
      · rcases ht with ⟨rfl, _⟩ | ht
        · exact absurd hr List.not_mem_nil
        · exact absurd hr (hV.no_read _ _ _ _ p u m ht)
    · rcases hf with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp at hr
      · exact absurd hr List.not_mem_nil

/-- Clause 4: only the transition's fragment spawns, and its children are typed. -/
theorem StandardProgram.translation_spawns_typed (hV : P.WellFormed) {Λ : LocalView E C} {w : List (LocalStep E C)} {v : C} {e : E}
    {σ : Sign} (hB : P.Translation Λ w) (hs : LocalStep.spawn v e σ ∈ w) : TypedInitialData I v := by
  obtain ⟨_, _, ⟨rfl, _⟩ | ⟨wi, _, _, _, o, x', f, hi, ht, hf, rfl, _⟩⟩ := hB
  · exact absurd hs List.not_mem_nil
  · rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · exact absurd hs (StandardProgram.intake_no_spawn hi v e σ)
      · rcases ht with ⟨rfl, _⟩ | ht
        · exact absurd hs List.not_mem_nil
        · exact hV.spawns_typed _ _ _ _ _ _ _ ht hs
    · rcases hf with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp at hs
      · exact absurd hs List.not_mem_nil

/-- Program refinement: an instance all of whose types are well-formed Standard Programs satisfies clauses
1–4. -/
theorem StandardProgram.programs_of_wellFormed (Pf : ∀ τ, StandardProgram I τ) (hB : ∀ τ, I.program τ = (Pf τ).Translation) (hV : ∀ τ, (Pf τ).WellFormed) :
    I.WellFormed where
  observable τ Λ1 Λ2 w h := by rw [hB τ]; exact StandardProgram.translation_agree_iff (hV τ) h w
  legal τ Λ w h hw := by rw [hB τ] at h; exact StandardProgram.translation_legal h hw
  typeKept τ Λ Λ' w h hl := by rw [hB τ] at h; exact StandardProgram.translation_keeps_type (hV τ) h hl
  childrenTyped τ Λ w v e σ h hs := by rw [hB τ] at h; exact StandardProgram.translation_spawns_typed (hV τ) h hs

/-- Program refinement for Concrete Execution Model's per-type hypotheses (stability and preservation of
    types): clause 3 for the types that are valid Standard Programs. -/
theorem StandardProgram.keptFor_of_wellFormed {T : I.T → Prop} (Pf : ∀ τ, T τ → StandardProgram I τ)
    (hB : ∀ τ h, I.program τ = (Pf τ h).Translation) (hV : ∀ τ h, (Pf τ h).WellFormed) : CEM.TypeKeptFor I T := by
  intro τ h Λ Λ' w hb hl
  rw [hB τ h] at hb
  exact StandardProgram.translation_keeps_type (hV τ h) hb hl

/-! ## The expansion of a commit -/

theorem StandardProgram.Expansion.trans {x y z : P.X} (h1 : P.Expansion x y) (h2 : P.Expansion y z) : P.Expansion x z := by
  induction h1 with
  | refl => exact h2
  | handler Λ e hh _ ih => exact .handler Λ e hh (ih h2)
  | transition Λ o ht _ ih => exact .transition Λ o ht (ih h2)

theorem StandardProgram.expansion_of_intake :
    ∀ {Λ : LocalView E C} {x : P.X} {w : List (LocalStep E C)} {Λk : LocalView E C} {xk : P.X}
      {evs : List (InputEvent E C P.Input)}, P.Intake Λ x w Λk xk evs → P.Expansion x xk
  | _, _, _, _, _, _, .nil _ x => .refl x
  | Λ, _, _, _, _, _, .channel _ hh hi => .handler Λ _ hh (StandardProgram.expansion_of_intake hi)
  | Λ, _, _, _, _, _, .external _ hh hi => .handler Λ _ hh (StandardProgram.expansion_of_intake hi)

/-- The program guarantees: conforming commit that leaves the executor live goes from the decoded state of
    its view to the decoded state after it along its expansion: the handler edges of its
    intake, then at most one transition edge. -/
theorem StandardProgram.commit_expansion (hV : P.WellFormed) {Λ Λ' : LocalView E C} {w : List (LocalStep E C)}
    (hB : P.Translation Λ w) (hl : LocalExecution I.ℓ Λ w (some Λ')) :
    ∃ x0 x', P.dec Λ.data = some x0 ∧ P.dec Λ'.data = some x' ∧ P.Expansion x0 x' := by
  obtain ⟨x0, hx0, ⟨h0, _⟩ | ⟨wi, Λk, xk, _, o, x', f, hi, ht, hf, hw, _⟩⟩ := hB
  · exact absurd h0 hl.1
  · refine ⟨x0, x', hx0, ?_, ?_⟩
    · rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', rfl⟩
      · rw [CEM.localExecution_data hl, hw, lpriv_append_compute]; exact hV.dec_enc x'
      · exact absurd (by rw [hw]; simp) (localExecutionPath_live_no_term hl.2)
    · rcases ht with ⟨_, rfl, _⟩ | ht
      · exact StandardProgram.expansion_of_intake hi
      · exact StandardProgram.Expansion.trans (StandardProgram.expansion_of_intake hi) (.transition Λk o ht (.refl x'))

/-! ## Program transition integrity and program invariant preservation on expansions -/

theorem StandardProgram.intake_of_reindex {P : StandardProgram I τ} {I' : Instance E C} {τ' : I'.T} {Λ : LocalView E C}
    {x : (P.reindex I' τ').X} {w : List (LocalStep E C)} {Λk : LocalView E C} {xk : (P.reindex I' τ').X}
    {evs : List (InputEvent E C (P.reindex I' τ').Input)}
    (h : (P.reindex I' τ').Intake Λ x w Λk xk evs) : P.Intake Λ x w Λk xk evs := by
  induction h with
  | nil => exact .nil _ _
  | channel h1 h2 _ ih => exact .channel h1 h2 ih
  | external h1 h2 _ ih => exact .external h1 h2 ih

theorem StandardProgram.reindex_of_intake {P : StandardProgram I τ} {I' : Instance E C} {τ' : I'.T} {Λ : LocalView E C}
    {x : P.X} {w : List (LocalStep E C)} {Λk : LocalView E C} {xk : P.X} {evs : List (InputEvent E C P.Input)}
    (h : P.Intake Λ x w Λk xk evs) : (P.reindex I' τ').Intake Λ x w Λk xk evs := by
  induction h with
  | nil => exact .nil _ _
  | channel h1 h2 _ ih => exact .channel (P := P.reindex I' τ') h1 h2 ih
  | external h1 h2 _ ih => exact .external (P := P.reindex I' τ') h1 h2 ih

/-- The translation depends on the instance only through `ℓ`. -/
theorem StandardProgram.reindex_translation {P : StandardProgram I τ} {I' : Instance E C} {τ' : I'.T} (hℓ : I'.ℓ = I.ℓ) :
    (P.reindex I' τ').Translation = P.Translation := by
  funext Λ w
  apply propext
  unfold StandardProgram.Translation
  rw [hℓ]
  constructor
  · rintro ⟨x0, h0, h | ⟨wi, Λk, xk, evs, o, x', f, hi, ho, hf, hw, hl⟩⟩
    · exact ⟨x0, h0, Or.inl h⟩
    · exact ⟨x0, h0, Or.inr ⟨wi, Λk, xk, evs, o, x', f, StandardProgram.intake_of_reindex hi, ho, hf, hw, hl⟩⟩
  · rintro ⟨x0, h0, h | ⟨wi, Λk, xk, evs, o, x', f, hi, ho, hf, hw, hl⟩⟩
    · exact ⟨x0, h0, Or.inl h⟩
    · exact ⟨x0, h0, Or.inr ⟨wi, Λk, xk, evs, o, x', f, StandardProgram.reindex_of_intake hi, ho, hf, hw, hl⟩⟩

/-- Reflexive–transitive closure. -/
inductive ReflTransGen {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : ReflTransGen R a a
  | step {a b c : α} : R a b → ReflTransGen R b c → ReflTransGen R a c

/-- Program transition integrity (state transition integrity, `state_follows_graph` per edge): every
    expansion moves the control state along `R_h` and `R_t` edges, or keeps it. -/
theorem StandardProgram.expansion_follows_graph (hG : P.FollowsGraph) {x x' : P.X} (h : P.Expansion x x') :
    ReflTransGen (fun a b => P.Rh a b ∨ P.Rt a b) (P.control x) (P.control x') := by
  induction h with
  | refl => exact .refl _
  | handler Λ e hh _ ih =>
    rcases hG.h_graph _ _ _ _ hh with he | he
    · rw [← he]; exact ih
    · exact .step (Or.inl he) ih
  | transition Λ o ht _ ih =>
    rcases hG.t_graph _ _ _ _ ht with he | he
    · rw [← he]; exact ih
    · exact .step (Or.inr he) ih

/-- Program transition integrity (refinement): with a projection under which every handler and transition edge
    stutters or takes a base step, every expansion projects to a run of the base machine up
    to stuttering. -/
theorem StandardProgram.expansion_refines {Xb : Type} (π : P.X → Xb) (Rb : Xb → Xb → Prop)
    (hH : ∀ Λ x e x', P.H Λ x e x' → π x' = π x ∨ Rb (π x) (π x'))
    (hT : ∀ Λ x o x', P.T Λ x o x' → π x' = π x ∨ Rb (π x) (π x'))
    {x x' : P.X} (h : P.Expansion x x') : ReflTransGen Rb (π x) (π x') := by
  induction h with
  | refl => exact .refl _
  | handler Λ e hh _ ih =>
    rcases hH _ _ _ _ hh with he | he
    · rw [← he]; exact ih
    · exact .step he ih
  | transition Λ o ht _ ih =>
    rcases hT _ _ _ _ ht with he | he
    · rw [← he]; exact ih
    · exact .step he ih

/-- Program invariant preservation (invariant preservation) on an expansion. -/
theorem StandardProgram.expansion_preserves_invariant (Inv : P.X → Prop) (hH : ∀ Λ x e x', P.H Λ x e x' → Inv x → Inv x')
    (hT : ∀ Λ x o x', P.T Λ x o x' → Inv x → Inv x') {x x' : P.X} (h : P.Expansion x x')
    (hx : Inv x) : Inv x' := by
  induction h with
  | refl => exact hx
  | handler Λ e hh _ ih => exact ih (hH _ _ _ _ hh hx)
  | transition Λ o ht _ ih => exact ih (hT _ _ _ _ ht hx)

end Entelia.Core
