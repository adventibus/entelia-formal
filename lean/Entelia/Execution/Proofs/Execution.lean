/-
  Entelia Atomic Execution Model — Proofs: executions (stage step lemmas)

  The per-step lemmas lifted along an execution: isolation of executions, creation by spawn, removal by the
  actor, capability gain, and the parts of identity across a commit and replay correctness about one
  execution.
-/

import Entelia.Execution.Proofs.Step
import Entelia.Execution.Statements

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop}

/-- After `terminate a`, the actor takes no step: it has no data and no endpoint. -/
theorem no_step_after_terminate {M : RawState4 U E C} {a : U} {t : GlobalStep U E C}
    (hl : LegalStep ℓ M (.terminate a)) (hl' : LegalStep ℓ (apply M (.terminate a)) t)
    (ha : actor (apply M (.terminate a)) t = some a) : False := by
  obtain ⟨g, m⟩ := M
  obtain ⟨_, ho⟩ := hl
  have hnone : (m.erase a).lookup a = none := by simp
  have hown : ∀ p, ownerOf ((g, m.erase a) : RawState4 U E C) p ≠ some a := by
    intro p hp
    obtain ⟨hp, hpa⟩ := ownerOf_eq_some.1 hp
    have : p ∈ g.ownedEndpoints a := SharedState.mem_ownedEndpoints_iff.2 ⟨hp, hpa⟩
    rw [ho] at this; exact FinSet.not_mem_empty _ this
  simp only [apply] at hl' ha
  cases t with
  | compute b d' =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    obtain ⟨d, hd, _⟩ := hl'; simp_all
  | write p d v => exact hown p ha
  | read p u v => exact hown p.dual ha
  | spawn b c v e σ =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    obtain ⟨d, hd, _⟩ := hl'; simp_all
  | duplicate b c q f σ =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    obtain ⟨hq, hqa, _, _⟩ := hl'
    exact hown q (ownerOf_eq_some.2 ⟨hq, hqa⟩)
  | transfer p q b => exact hown p ha
  | close e => exact hown _ ha
  | terminate b =>
    simp only [actor, Option.some.injEq] at ha; subst ha
    have := hl'.1; simp_all

theorem executionPath_terminate_last {M : RawState4 U E C} {a : U} {w : List (GlobalStep U E C)}
    (h : ExecutionPath ℓ a M (.terminate a :: w)) : w = [] := by
  obtain ⟨hl, _, hw⟩ := h
  cases w with
  | nil => rfl
  | cons t w => exact (no_step_after_terminate hl hw.1 hw.2.1).elim

/-! ## Isolation of executions, creation by spawn, removal by the actor, capability gain -/

theorem path_lookup_other {a c : U} :
    ∀ {M : RawState4 U E C} {w}, ExecutionPath ℓ a M w → c ≠ a → c ∈ M.2.dom →
      (applyPath M w).2.lookup c = M.2.lookup c
  | _, [], _, _, _ => rfl
  | M, t :: w, ⟨hl, ha, hw⟩, hc, hd => by
    have hd' : c ∈ (apply M t).2.dom := Decidable.byContradiction fun h' =>
      hc (step_dom_removed hl ha hd h').2
    simp only [applyPath]
    exact (path_lookup_other hw hc hd').trans (step_lookup_other hl ha hc hd)

theorem execution_isolation : ExecutionIsolation (U := U) (E := E) ℓ := by
  intro M M' a w ⟨_, hw, hM⟩ c hc hd
  subst hM; exact path_lookup_other hw hc hd

theorem path_dom_new {a c : U} :
    ∀ {M : RawState4 U E C} {w}, ExecutionPath ℓ a M w → c ∈ (applyPath M w).2.dom → c ∉ M.2.dom →
      ∃ v e σ, GlobalStep.spawn a c v e σ ∈ w
  | _, [], _, h', h => absurd h' h
  | M, t :: w, ⟨hl, ha, hw⟩, h', h => by
    simp only [applyPath] at h'
    by_cases hd : c ∈ (apply M t).2.dom
    · obtain ⟨v, e, σ, rfl⟩ := step_dom_new hl ha hd h
      exact ⟨v, e, σ, List.mem_cons_self⟩
    · obtain ⟨v, e, σ, hm⟩ := path_dom_new hw h' hd
      exact ⟨v, e, σ, List.mem_cons_of_mem _ hm⟩

theorem creation_by_spawn : CreationBySpawn (U := U) (E := E) ℓ := by
  intro M M' a w ⟨_, hw, hM⟩ c h' h
  subst hM; exact path_dom_new hw h' h

theorem path_dom_removed {a c : U} :
    ∀ {M : RawState4 U E C} {w}, ExecutionPath ℓ a M w → c ∈ M.2.dom → c ∉ (applyPath M w).2.dom →
      c = a
  | _, [], _, h, h' => absurd h h'
  | M, t :: w, ⟨hl, ha, hw⟩, h, h' => by
    simp only [applyPath] at h'
    by_cases hd : c ∈ (apply M t).2.dom
    · exact path_dom_removed hw hd h'
    · exact (step_dom_removed hl ha h hd).2

theorem path_owner_keep {a c : U} {p : Endpoint E} :
    ∀ {M : RawState4 U E C} {w}, ExecutionPath ℓ a M w → c ≠ a → ownerOf M p = some c →
      ownerOf (applyPath M w) p = some c
  | _, [], _, _, h => h
  | _, _ :: _, ⟨hl, ha, hw⟩, hc, h => by
    simp only [applyPath]; exact path_owner_keep hw hc (step_owner_keep hl ha hc h)

theorem path_L_removed {a : U} {e : E} :
    ∀ {M : RawState4 U E C} {w}, ExecutionPath ℓ a M w → e ∈ M.1.L → e ∉ (applyPath M w).1.L →
      ∀ s, ownerOf M ⟨e, s⟩ = some a
  | _, [], _, h, h' => absurd h h'
  | M, t :: w, ⟨hl, ha, hw⟩, h, h' => by
    simp only [applyPath] at h'
    intro s
    by_cases hL : e ∈ (apply M t).1.L
    · have ih := path_L_removed hw hL h' s
      obtain ⟨c, hc⟩ : ∃ c, ownerOf M ⟨e, s⟩ = some c :=
        Option.isSome_iff_exists.1 (ownerOf_isSome.2 h)
      by_cases hca : c = a
      · rw [hc, hca]
      · rw [step_owner_keep hl ha hca hc] at ih; simp at ih; exact absurd ih hca
    · obtain ⟨_, hpos, hneg⟩ := step_L_removed hl ha h hL
      cases s
      · exact hpos
      · exact hneg

theorem removal_by_actor : RemovalByActor (U := U) (E := E) (C := C) ℓ := by
  intro M M' a w ⟨_, hw, hM⟩
  subst hM
  exact ⟨fun c h h' => path_dom_removed hw h h',
    fun e h h' => ⟨path_L_removed hw h h' .pos, path_L_removed hw h h' .neg⟩⟩

theorem path_owner_gain {a c : U} {p : Endpoint E} (hc : c ≠ a) :
    ∀ {M : RawState4 U E C} {w}, ExecutionPath ℓ a M w → ownerOf (applyPath M w) p = some c →
      ownerOf M p ≠ some c →
      (∃ v σ, GlobalStep.spawn a c v p.channel σ ∈ w) ∨ (∃ q σ, GlobalStep.duplicate a c q p.channel σ ∈ w) ∨
        (∃ q, GlobalStep.transfer p q c ∈ w)
  | _, [], _, h', h => absurd h' h
  | M, t :: w, ⟨hl, ha, hw⟩, h', h => by
    simp only [applyPath] at h'
    by_cases ho : ownerOf (apply M t) p = some c
    · rcases step_owner_gain hl ha hc ho h with ⟨v, σ, rfl⟩ | ⟨q, σ, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨v, σ, List.mem_cons_self⟩
      · exact Or.inr (Or.inl ⟨q, σ, List.mem_cons_self⟩)
      · exact Or.inr (Or.inr ⟨q, List.mem_cons_self⟩)
    · rcases path_owner_gain hc hw h' ho with ⟨v, σ, hm⟩ | ⟨q, σ, hm⟩ | ⟨q, hm⟩
      · exact Or.inl ⟨v, σ, List.mem_cons_of_mem _ hm⟩
      · exact Or.inr (Or.inl ⟨q, σ, List.mem_cons_of_mem _ hm⟩)
      · exact Or.inr (Or.inr ⟨q, List.mem_cons_of_mem _ hm⟩)

theorem capability_gain : CapabilityGain (U := U) (E := E) (C := C) ℓ := by
  intro M M' a w ⟨_, hw, hM⟩ c p hc h' h
  subst hM; exact path_owner_gain hc hw h' h

/-! ## Payloads of other executors -/

theorem path_payload_grow {a c : U} {p : Endpoint E} (hc : c ≠ a) :
    ∀ {M : RawState4 U E C} {w} {u : C}, ExecutionPath ℓ a M w → ownerOf M p = some c →
      payloadOf M p.dual = some u → ∃ x, payloadOf (applyPath M w) p.dual = some (u + x)
  | _, [], u, _, _, hu => ⟨0, by simp; exact hu⟩
  | _, _ :: _, u, ⟨hl, ha, hw⟩, hp, hu => by
    obtain ⟨x, hx⟩ := step_payload_grow hl ha hc hp hu
    obtain ⟨y, hy⟩ := path_payload_grow hc hw (step_owner_keep hl ha hc hp) hx
    simp only [applyPath]
    exact ⟨x + y, by rw [hy, CommMonoid.add_assoc]⟩

theorem path_payload_both {a c : U} {p : Endpoint E} (hc : c ≠ a) :
    ∀ {M : RawState4 U E C} {w}, ExecutionPath ℓ a M w → ownerOf M p = some c →
      ownerOf M p.dual = some c → payloadOf (applyPath M w) p.dual = payloadOf M p.dual
  | _, [], _, _, _ => rfl
  | _, _ :: _, ⟨hl, ha, hw⟩, hp, hpd => by
    simp only [applyPath]
    exact (path_payload_both hc hw (step_owner_keep hl ha hc hp) (step_owner_keep hl ha hc hpd)).trans
      (step_payload_both hl ha hc hp hpd)

/-! ## Identity along one execution -/

theorem identitiesStep_executor_of_dom {M : RawState4 U E C} {t : GlobalStep U E C} {a b : U} {g i n : Nat}
    {ι : Identities U E} (hl : LegalStep ℓ M t) (ha : actor M t = some a)
    (hb : b ∈ M.2.dom) (hb' : b ∈ (apply M t).2.dom) :
    (identitiesStep (C := C) g i n ι t).executor b = ι.executor b := by
  cases t with
  | spawn a' c v e σ =>
    obtain ⟨_, _, hc, _⟩ := hl
    have : b ≠ c := fun h => hc (h ▸ hb)
    simp [identitiesStep, updateAt, this]
  | terminate a' =>
    have : b ≠ a' := fun h => by subst h; simp [apply] at hb'
    simp [identitiesStep, updateAt, this]
  | compute => rfl
  | write => rfl
  | read => rfl
  | duplicate => rfl
  | transfer => rfl
  | close => rfl

theorem path_identities_executor {a b : U} :
    ∀ {M : RawState4 U E C} {w} {g i n : Nat} {ι : Identities U E}, ExecutionPath ℓ a M w →
      b ∈ M.2.dom → b ∈ (applyPath M w).2.dom → (identitiesPath g i n ι w).executor b = ι.executor b
  | _, [], _, _, _, _, _, _, _ => rfl
  | M, t :: w, g, i, n, ι, hp, hb, hb' => by
    obtain ⟨hl, ha, hw⟩ := hp
    simp only [applyPath] at hb'
    have hd : b ∈ (apply M t).2.dom := Decidable.byContradiction fun hd => by
      obtain ⟨rfl, rfl⟩ := step_dom_removed hl ha hb hd
      rw [executionPath_terminate_last ⟨hl, ha, hw⟩] at hb'
      exact hd hb'
    simp only [identitiesPath]
    rw [path_identities_executor hw hd hb']
    exact identitiesStep_executor_of_dom hl ha hb hd

/-- `t` allocates channel name `e`. -/
def Allocates (e : E) : GlobalStep U E C → Prop
  | .spawn _ _ _ f _ => f = e
  | .duplicate _ _ _ f _ => f = e
  | _ => False

theorem path_not_L {e : E} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, e ∉ M.1.L →
      (∀ t ∈ w, ¬ Allocates e t) → e ∉ (applyPath M w).1.L
  | _, [], h, _ => h
  | M, t :: w, h, hw => by
    have h1 : e ∉ (apply M t).1.L := fun h' => by
      rcases step_L_added h h' with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        exact hw _ List.mem_cons_self rfl
    simp only [applyPath]
    exact path_not_L h1 fun t' ht' => hw t' (List.mem_cons_of_mem _ ht')

theorem path_identities_channel {a : U} {e : E} :
    ∀ {M : RawState4 U E C} {w} {g i n : Nat} {ι : Identities U E}, ExecutionPath ℓ a M w →
      e ∈ M.1.L → e ∈ (applyPath M w).1.L → (∀ t ∈ w, ¬ Allocates e t) →
      (identitiesPath g i n ι w).channel e = ι.channel e
  | _, [], _, _, _, _, _, _, _, _ => rfl
  | M, t :: w, g, i, n, ι, hp, he, he', hna => by
    obtain ⟨hl, ha, hw⟩ := hp
    simp only [applyPath] at he'
    have hrest : ∀ t' ∈ w, ¬ Allocates e t' := fun t' ht' => hna t' (List.mem_cons_of_mem _ ht')
    have hL : e ∈ (apply M t).1.L := Decidable.byContradiction fun hL =>
      path_not_L hL hrest he'
    have hstep : (identitiesStep (C := C) g i n ι t).channel e = ι.channel e := by
      have hnt := hna t List.mem_cons_self
      cases t with
      | spawn a' c v f σ =>
        have : e ≠ f := fun h => hnt h.symm
        simp [identitiesStep, updateAt, this]
      | duplicate a' c q f σ =>
        have : e ≠ f := fun h => hnt h.symm
        simp [identitiesStep, updateAt, this]
      | close f =>
        have : e ≠ f := fun h => by subst h; exact ((mem_L_apply M _ e).1 hL).1 rfl
        simp [identitiesStep, updateAt, this]
      | compute => rfl
      | write => rfl
      | read => rfl
      | transfer => rfl
      | terminate => rfl
    simp only [identitiesPath]
    rw [path_identities_channel hw hL he' hrest]
    exact hstep

/-- The channel of an endpoint another executor owns keeps its identity. -/
theorem path_identities_channel_other {a c : U} {p : Endpoint E} (hc : c ≠ a) :
    ∀ {M : RawState4 U E C} {w} {g i n : Nat} {ι : Identities U E}, ExecutionPath ℓ a M w →
      ownerOf M p = some c → (identitiesPath g i n ι w).channel p.channel = ι.channel p.channel
  | _, [], _, _, _, _, _, _ => rfl
  | M, t :: w, g, i, n, ι, ⟨hl, ha, hw⟩, hp => by
    have hL : p.channel ∈ M.1.L := ownerOf_isSome.1 (by rw [hp]; rfl)
    have hstep : (identitiesStep (C := C) g i n ι t).channel p.channel = ι.channel p.channel := by
      cases t with
      | spawn a' c' v f σ =>
        obtain ⟨_, _, _, hf⟩ := hl
        have : p.channel ≠ f := fun h => hf (h ▸ hL)
        simp [identitiesStep, updateAt, this]
      | duplicate a' c' q f σ =>
        obtain ⟨_, _, _, hf⟩ := hl
        have : p.channel ≠ f := fun h => hf (h ▸ hL)
        simp [identitiesStep, updateAt, this]
      | close f =>
        have : p.channel ≠ f := fun h => by
          rw [close_owner hl ha p h] at hp; simp at hp; exact hc hp.symm
        simp [identitiesStep, updateAt, this]
      | compute => rfl
      | write => rfl
      | read => rfl
      | transfer => rfl
      | terminate => rfl
    simp only [identitiesPath]
    rw [path_identities_channel_other hc hw (step_owner_keep hl ha hc hp)]
    exact hstep

end Entelia.Execution
