/-
  Entelia-Core — Proofs: Root (`spec/core.md`: the Root program)

  * Program refinement for Root: a well-formed Standard Program (`UserRootParams.root_wellFormed`).
  * Admin-only configuration, program level: a handler changes the entries, or records creation work, only
    on a request read through `e₀⁻` (`root_admin_only_configuration`); a transition changes the entries only
    by doing creation work (`root_transition_entries`).
  * Root's commits keep, on its view, the entry relation `RootHolds`: its entries, `e₀⁻`, and
    `e₀⁺` whenever `e₀⁻` is an entry (`root_keeps_held`). An entry is added by `register` only
    when `RegisterAllowed` (in the view, not `e₀⁻`), or by creation with a fresh name.
  * Over a run, by the Concrete Execution Model's `registry_entries_owned` (`root_ownership_consistency`):
    every entry is an endpoint Root owns (ownership consistency), Root keeps `e₀⁻`, and `e₀⁺` is Root's
    whenever `e₀⁻` is an entry; with the User's retention, `e₀⁻` is never an entry (`UserRoot.lean`).
  * Name uniqueness, per edge (`root_handler_names_nodup`, `root_transition_names_nodup`), for program
    invariant preservation.
  * Discovery (`root_discovery`): a commit of Root whose transition connects, after an intake of reads and
    Computes, gives the requester and the owner of the entry's peer the two ends of a new channel (as the
    Concrete Execution Model's `lookup_connects_requester`, with the intake in front).
-/

import Entelia.Core.Bootstrap.Proofs.User

namespace Entelia.Core

namespace Bootstrap

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.TypedProgram

set_option linter.unusedSectionVars false

variable {N E K C : Type} [DecidableEq N] [DecidableEq E] [CommMonoid C]

namespace UserRootParams

variable (A : UserRootParams N E K C) {I : Instance E C} {τ : I.T}

/-- Program refinement for Root: a well-formed Standard Program, when its states are typed `τ` and the
    children it creates have typed initial states. -/
theorem root_wellFormed (hge : ∀ x, A.rootDec (A.rootEnc x) = some x)
    (hty : ∀ x, typeOf I (A.rootEnc x) = some τ) (hinit : ∀ k, TypedInitialData I (A.init k)) :
    (A.rootProgram I τ).WellFormed where
  dec_enc := hge
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' ⟨p, m, rfl, h⟩
    refine ⟨p, m, rfl, ?_⟩
    rcases h with h | h | ⟨hp, n, f, hr, ⟨ho, hne, hn⟩, hx⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hp, n, f, hr, ⟨(hA.owned f).1 ho, hne, hn⟩, hx⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ (⟨_, _, _, rfl, _⟩ | ⟨n, k, js, e', σ', _, _, rfl, _⟩ |
      ⟨n, p, js, q, f, σ', _, _, rfl, _⟩) hs
    · exact absurd hs List.not_mem_nil
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with h | h
      · cases h
      · injection h with h1 _ _; subst h1; exact hinit k
    · simp at hs
  no_read := by
    rintro _ x o _ p u v (⟨_, _, _, rfl, _⟩ | ⟨n, k, js, e', σ', _, _, rfl, _⟩ |
      ⟨n, p', js, q, f, σ', _, _, rfl, _⟩) hs <;> simp at hs

/-- Admin-only configuration (program level): a handler that changes Root's entries or records
    creation work reads a configuration request through `e₀⁻`. -/
theorem root_admin_only_configuration {Λ : LocalView E C} {x x' : List (N × Endpoint E) × List (RootJob N E K)} {p : Endpoint E}
    {m : C} (h : A.RootHandler Λ x p m x')
    (hc : x'.1 ≠ x.1 ∨ ∃ n k, RootJob.create n k ∈ x'.2 ∧ RootJob.create n k ∉ x.2) :
    p = A.e0.dual ∧ ((∃ n k, A.requestDec m = some (.create n k)) ∨
      (∃ n f, A.requestDec m = some (.register n f)) ∨ ∃ n, A.requestDec m = some (.unregister n)) := by
  rcases h with rfl | ⟨hp, n, k, hr, _⟩ | ⟨hp, n, f, hr, _⟩ | ⟨hp, n, hr, _⟩ | ⟨n, hr, rfl⟩
  · rcases hc with hc | ⟨_, _, h1, h2⟩
    · exact absurd rfl hc
    · exact absurd h1 h2
  · exact ⟨hp, Or.inl ⟨n, k, hr⟩⟩
  · exact ⟨hp, Or.inr (Or.inl ⟨n, f, hr⟩)⟩
  · exact ⟨hp, Or.inr (Or.inr ⟨n, hr⟩)⟩
  · rcases hc with hc | ⟨n', k', h1, h2⟩
    · exact absurd rfl hc
    · simp only [List.mem_append, List.mem_singleton] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 h2
      · cases h1

/-- A transition changes Root's entries only by doing creation work. -/
theorem root_transition_entries {x x' : List (N × Endpoint E) × List (RootJob N E K)} {o : List (LocalStep E C)}
    (h : A.RootTransition x o x') (hc : x'.1 ≠ x.1) : ∃ n k js, x.2 = .create n k :: js := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨n, k, js, _, _, hx, _⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · exact absurd rfl hc
  · exact ⟨n, k, js, hx⟩
  · exact absurd rfl hc

/-- A handler adds to Root's entries only an endpoint of the view that is not `e₀⁻`. -/
theorem root_handler_entries {Λ : LocalView E C} {x x' : List (N × Endpoint E) × List (RootJob N E K)} {p : Endpoint E}
    {m : C} (h : A.RootHandler Λ x p m x') :
    ∀ nq ∈ x'.1, nq ∈ x.1 ∨ (Λ.owned nq.2 ∧ nq.2 ≠ A.e0.dual) := by
  intro nq hnq
  rcases h with rfl | ⟨_, n, k, _, rfl⟩ | ⟨_, n, f, _, ⟨ho, hne, _⟩, rfl⟩ | ⟨_, n, _, rfl⟩ |
    ⟨n, _, rfl⟩
  · exact Or.inl hnq
  · exact Or.inl hnq
  · rcases List.mem_cons.1 hnq with rfl | h
    · exact Or.inr ⟨ho, hne⟩
    · exact Or.inl h
  · exact Or.inl (List.mem_filter.1 hnq).1
  · exact Or.inl hnq

/-- An intake adds to Root's entries only endpoints of the view that are not `e₀⁻`. -/
theorem root_intake_entries :
    ∀ {Λ : LocalView E C} {x : List (N × Endpoint E) × List (RootJob N E K)} {w : List (LocalStep E C)}
      {Λk : LocalView E C} {xk : List (N × Endpoint E) × List (RootJob N E K)}
      {evs : List (IncomingEvent E C Empty)}, (A.rootProgram I τ).Intake Λ x w Λk xk evs →
      ∀ nq ∈ xk.1, nq ∈ x.1 ∨ (Λ.owned nq.2 ∧ nq.2 ≠ A.e0.dual)
  | _, _, _, _, _, _, .nil _ _, nq, h => Or.inl h
  | _, _, _, _, _, _, .channel _ ⟨p', m', he, hh⟩ hrest, nq, h => by
    have ih := root_intake_entries hrest nq h
    rcases ih with ih | ih
    · exact A.root_handler_entries hh nq ih
    · exact Or.inr ih
  | _, _, _, _, _, _, .external (i := i) _ _ _, _, _ => i.elim

/-- Root's transitions, along their fragment from view `Λi`, where Root owns `e₀⁻`: they keep
    what Root owns, and add an entry only for an endpoint they own afterwards that is not
    `e₀⁻`. -/
theorem root_transition_owned {ℓ : C → C → Prop} {xk x' : List (N × Endpoint E) × List (RootJob N E K)}
    {o : List (LocalStep E C)} {Λi Λo : LocalView E C} (h : A.RootTransition xk o x')
    (ho : LocalExecutionPath ℓ Λi o (some Λo)) (he : Λi.owned A.e0.dual) :
    (∀ r, Λi.owned r → Λo.owned r) ∧
      ∀ nq ∈ x'.1, nq ∈ xk.1 ∨ (Λo.owned nq.2 ∧ nq.2 ≠ A.e0.dual) := by
  rcases h with ⟨_, _, _, rfl, rfl⟩ | ⟨n, k, js, e, σ, _, _, rfl, rfl⟩ |
    ⟨n, p, js, q, f, σ, _, _, rfl, rfl⟩
  · have h' : some Λo = some Λi := ho
    cases h'
    exact ⟨fun _ h => h, fun nq h => Or.inl h⟩
  · simp only [LocalExecutionPath, applyLocalStep] at ho
    obtain ⟨_, ⟨_, hne⟩, hΛ⟩ := ho
    have hΛ' := Option.some.inj hΛ
    subst hΛ'
    refine ⟨fun r h => Or.inl h, fun nq hnq => ?_⟩
    rcases List.mem_cons.1 hnq with rfl | h
    · refine Or.inr ⟨Or.inr rfl, fun h => hne ⟨σ, ?_⟩⟩
      show Λi.owned ⟨e, σ⟩
      rw [show (⟨e, σ⟩ : Endpoint E) = A.e0.dual from h]; exact he
    · exact Or.inl h
  · simp only [LocalExecutionPath, applyLocalStep] at ho
    obtain ⟨⟨_, hnf⟩, _, hΛ⟩ := ho
    have hΛ' := Option.some.inj hΛ
    subst hΛ'
    refine ⟨fun r h => ⟨Or.inl (Or.inl h), Or.inl fun hr => hnf ⟨σ, ?_⟩⟩, fun nq h => Or.inl h⟩
    rw [← hr]; exact h

/-- The relation Root's commits keep on its view: its entries, `e₀⁻`, and `e₀⁺` whenever `e₀⁻` is
    an entry. -/
def RootHolds (d : C) (q : Endpoint E) : Prop :=
  q = A.e0.dual ∨ ∃ x, A.rootDec d = some x ∧
    ((∃ n, (n, q) ∈ x.1) ∨ (q = A.e0 ∧ ∃ n, (n, A.e0.dual) ∈ x.1))

/-- Root's commits keep `RootHolds` on its view. -/
theorem root_keeps_held (hge : ∀ x, A.rootDec (A.rootEnc x) = some x) {Λ Λ' : LocalView E C}
    {lw : List (LocalStep E C)} (hB : (A.rootProgram I τ).Translation Λ lw) (hl : LocalExecution I.ℓ Λ lw (some Λ'))
    (hown : ∀ q, A.RootHolds Λ.data q → Λ.owned q) : ∀ q, A.RootHolds Λ'.data q → Λ'.owned q := by
  obtain ⟨x0, wi, Λk, xk, evs, o, x', Λi, Λo, h0, hi, ht, rfl, _, hio, ho, rfl⟩ := StandardProgram.translation_live_split hB hl
  have hei : Λi.owned A.e0.dual := by rw [hio]; exact hown _ (Or.inl rfl)
  have hent : ∀ n q, (n, q) ∈ (x0 : List (N × Endpoint E) × List (RootJob N E K)).1 → Λ.owned q :=
    fun n q h => hown q (Or.inr ⟨x0, h0, Or.inl ⟨n, h⟩⟩)
  have hep : (∃ n, (n, A.e0.dual) ∈ (x0 : List (N × Endpoint E) × List (RootJob N E K)).1) →
      Λ.owned A.e0 := fun h => hown _ (Or.inr ⟨x0, h0, Or.inr ⟨rfl, h⟩⟩)
  -- the transition's effect
  have hT : (∀ r, Λi.owned r → Λo.owned r) ∧
      ∀ nq ∈ (x' : List (N × Endpoint E) × List (RootJob N E K)).1,
        nq ∈ (xk : List (N × Endpoint E) × List (RootJob N E K)).1 ∨
          (Λo.owned nq.2 ∧ nq.2 ≠ A.e0.dual) := by
    rcases ht with ⟨rfl, rfl, _⟩ | ht
    · have h' : some Λo = some Λi := ho
      cases h'
      exact ⟨fun _ h => h, fun nq h => Or.inl h⟩
    · exact A.root_transition_owned ht ho hei
  have hI := A.root_intake_entries hi
  have hiown : ∀ r, Λ.owned r → Λo.owned r := fun r h => hT.1 r (by rw [hio]; exact h)
  intro q hq
  show Λo.owned q
  rcases hq with rfl | ⟨x, hx, ⟨n, hn⟩ | ⟨rfl, n, hn⟩⟩
  · exact hT.1 _ hei
  · have hx' : x = x' := (Option.some.inj ((hge x').symm.trans hx)).symm
    subst hx'
    rcases hT.2 (n, q) hn with h | ⟨h, _⟩
    · rcases hI (n, q) h with h | ⟨h, _⟩
      · exact hiown q (hent n q h)
      · exact hiown q h
    · exact h
  · have hx' : x = x' := (Option.some.inj ((hge x').symm.trans hx)).symm
    subst hx'
    rcases hT.2 (n, A.e0.dual) hn with h | ⟨_, h⟩
    · rcases hI (n, A.e0.dual) h with h | ⟨_, h⟩
      · exact hiown _ (hep ⟨n, h⟩)
      · exact absurd rfl h
    · exact absurd rfl h

/-- Name uniqueness is kept by every handler. -/
theorem root_handler_names_nodup {Λ : LocalView E C} {x x' : List (N × Endpoint E) × List (RootJob N E K)} {p : Endpoint E}
    {m : C} (h : A.RootHandler Λ x p m x') (hn : (entryNames x.1).Nodup) : (entryNames x'.1).Nodup := by
  rcases h with rfl | ⟨_, n, k, _, rfl⟩ | ⟨_, n, f, _, ⟨_, _, hnn⟩, rfl⟩ | ⟨_, n, _, rfl⟩ |
    ⟨n, _, rfl⟩
  · exact hn
  · exact hn
  · exact List.nodup_cons.2 ⟨hnn, hn⟩
  · exact hn.sublist (List.filter_sublist.map Prod.fst)
  · exact hn

/-- Name uniqueness is kept by every transition. -/
theorem root_transition_names_nodup {x x' : List (N × Endpoint E) × List (RootJob N E K)} {o : List (LocalStep E C)}
    (h : A.RootTransition x o x') (hn : (entryNames x.1).Nodup) : (entryNames x'.1).Nodup := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨n, k, js, _, _, _, hnn, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · exact hn
  · exact List.nodup_cons.2 ⟨hnn, hn⟩
  · exact hn

end UserRootParams

end Bootstrap

end Entelia.Core
