/-
  Entelia-Core — Contracts: the endpoints of a provisioned child (`spec/core.md`: the provider contract,
  initial capabilities of a child)

  `childHeld q i lw` computes, from the steps of one local execution, the endpoints the child of the spawn
  at index `i` holds at its end. This file proves that it is the child's actual ownership after the commit,
  under the Concrete Execution Model's legality and CanonicalNames (`spec/cem.md`: canonical names): the
  child owns exactly `childHeld q i lw`. The proof follows the realization step by step: the child takes no
  step in its creating commit, a spawn gives it `q̄`, and afterwards a transfer over, or a dup across, an
  endpoint whose dual it holds gives it one more endpoint (Rules 5.4–5.6); nothing removes one of its
  endpoints.
-/

import Entelia.Core.Contract.Provider
import Entelia.TypedProgram.Proofs.ExecutionPaths

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

namespace Provider

/-! ## Owners and executors after one step -/

section Steps

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C] {ℓ : C → C → Prop}

theorem ownerOf_write (M : RawState4 U E C) (p : Endpoint E) (d v : C) (r : Endpoint E) :
    ownerOf (apply M (.write p d v)) r = ownerOf M r := by
  simp only [apply]
  split
  · rfl
  · rfl

theorem ownerOf_rede (M : RawState4 U E C) (a : U) (r : Endpoint E) :
    ownerOf (apply M (.terminate a)) r = ownerOf M r := rfl

theorem ownerOf_redc (M : RawState4 U E C) (e : E) (r : Endpoint E) :
    ownerOf (apply M (.close e)) r = if r.channel = e then none else ownerOf M r := by
  obtain ⟨g, m⟩ := M
  exact ownerOf_removeChannel g m e r

theorem ownerOf_none {M : RawState4 U E C} {r : Endpoint E} (h : r.channel ∉ M.1.L) :
    ownerOf M r = none := by
  unfold ownerOf
  simp [h]

/-- An executor other than the actor stays in the domain through one step of the actor. -/
theorem mem_dom_of_ne_actor {M : RawState4 U E C} {t : GlobalStep U E C} {a b : U} (hab : b ≠ a)
    (hl : LegalStep ℓ M t) (ha : actor M t = some a) (h : b ∈ M.2.dom) :
    b ∈ (apply M t).2.dom := by
  rw [mem_dom_apply hl]
  cases t with
  | spawn => exact Or.inr h
  | terminate a' =>
    have : a' = a := by simpa [actor] using ha
    subst this
    exact ⟨hab, h⟩
  | compute => exact h
  | write => exact h
  | read => exact h
  | duplicate => exact h
  | transfer => exact h
  | close => exact h

/-- An executor in the domain is never the child of a later spawn of the same execution. -/
theorem no_spawn_of_mem {a b : U} (hab : b ≠ a) :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)} (j : Nat) {a' : U} {v : C} {e : E}
      {σ : Sign}, ExecutionPath ℓ a M w → b ∈ M.2.dom → w[j]? ≠ some (.spawn a' b v e σ)
  | _, [], _, _, _, _, _, _, _ => by simp
  | M, t :: w, 0, _, _, _, _, ⟨hl, _, _⟩, h => by
    intro ht
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
    subst ht
    obtain ⟨_, _, hb, _⟩ := hl
    exact hb h
  | M, t :: w, j + 1, _, _, _, _, ⟨hl, ha, hw⟩, h => by
    simpa using no_spawn_of_mem hab j hw (mem_dom_of_ne_actor hab hl ha h)

/-- The step at position `j` of an execution is legal in the state the steps before it
    reach. -/
theorem execPath_at {a : U} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)} (j : Nat) {t : GlobalStep U E C},
      ExecutionPath ℓ a M w → w[j]? = some t → LegalStep ℓ (applyPath M (w.take j)) t
  | _, [], _, _, _, h => by simp at h
  | M, t0 :: w, 0, t, ⟨hl, _, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact hl
  | M, t0 :: w, j + 1, t, ⟨_, _, hw⟩, h => by
    simpa [applyPath] using execPath_at j hw (by simpa using h)

end Steps

/-! ## The child's endpoints along the realization -/

section Realization

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]
variable {ℓ : C → C → Prop}

local notation "E" => ChannelName E0 X

theorem childStep_nil (t : LocalStep E C) : childStep ([] : List (Endpoint E)) t = [] := by
  cases t <;> simp [childStep]

/-- Under canonical names a realization from the identity renaming realizes a local spawn by
    a spawn of the same data, channel and orientation. -/
theorem rpath_spawn_at {a : U} {x : X} {n : Nat} {v : C} {e : E} {σ : Sign} :
    ∀ {k : Nat} {α : Endpoint E → C} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)}
      {ρn : E → E} (j : Nat), RealizationWalk a id α lw t ρn → CanonicalNames x n k lw → PrescribedNames x n k t →
      lw[j]? = some (.spawn v e σ) → ∃ c, t[j]? = some (.spawn a c v e σ)
  | _, _, [], _, _, _, _, _, _, h => by simp at h
  | _, _, _ :: _, [], _, _, hr, _, _, _ => by
    cases ‹LocalStep E C› <;> simp [RealizationWalk] at hr
  | k, α, s :: lw, t0 :: w, ρn, 0, hr, ⟨hc0, _⟩, ⟨hp0, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    obtain ⟨c, e', ht, _⟩ := hr
    have h1 : e = .allocated x n k := hc0 e rfl
    have h2 : e' = .allocated x n k := hp0 e' (by rw [ht]; rfl)
    exact ⟨c, by rw [ht, h1, h2]; rfl⟩
  | k, α, s :: lw, t0 :: w, ρn, j + 1, hr, ⟨hc0, hc⟩, ⟨hp0, hp⟩, h => by
    have h' : lw[j]? = some (.spawn v e σ) := by simpa using h
    simp only [List.getElem?_cons_succ]
    cases s with
    | spawn v' e1 σ' =>
      obtain ⟨c, e', ht, hr'⟩ := hr
      have h1 : e1 = .allocated x n k := hc0 e1 rfl
      have h2 : e' = .allocated x n k := hp0 e' (by rw [ht]; rfl)
      rw [h1, h2, setAt_id_self] at hr'
      exact rpath_spawn_at j hr' hc hp h'
    | duplicate q f σ' =>
      obtain ⟨c, f', ht, hr'⟩ := hr
      have h1 : f = .allocated x n k := hc0 f rfl
      have h2 : f' = .allocated x n k := hp0 f' (by rw [ht]; rfl)
      rw [h1, h2, setAt_id_self] at hr'
      exact rpath_spawn_at j hr' hc hp h'
    | transfer => obtain ⟨_, _, hr'⟩ := hr; exact rpath_spawn_at j hr' hc hp h'
    | compute => exact rpath_spawn_at j hr.2 hc hp h'
    | write => exact rpath_spawn_at j hr.2 hc hp h'
    | read => exact rpath_spawn_at j hr.2 hc hp h'
    | close => exact rpath_spawn_at j hr.2 hc hp h'
    | terminate => exact rpath_spawn_at j hr.2 hc hp h'

/-- The invariant of the walk: after the realized steps before index `k`, the child `b` owns
    exactly the endpoints `childFold` has computed; before the spawn at `i` it owns nothing. -/
theorem childFold_owner {a b : U} {x : X} {n : Nat} {q : Endpoint E} {i : Nat} {v0 : C}
    (hab : a ≠ b) :
    ∀ (lw : List (LocalStep E C)) (t : List (GlobalStep U E C)) (k : Nat) (α : Endpoint E → C)
      (ρn : E → E) (M : RawState4 U E C) (Ch : List (Endpoint E)),
      RealizationWalk a id α lw t ρn → CanonicalNames x n (k + 1) lw → PrescribedNames x n (k + 1) t →
      ExecutionPath ℓ a M t →
      (k ≤ i → lw[i - k]? = some (.spawn v0 q.channel q.sign) ∧
        t[i - k]? = some (.spawn a b v0 q.channel q.sign)) →
      (i < k → b ∈ M.2.dom) → (k ≤ i → Ch = []) →
      (∀ r, ownerOf M r = some b ↔ r ∈ Ch) →
      ∀ r, ownerOf (applyPath M t) r = some b ↔ r ∈ childFold q i k Ch lw
  | [], [], _, _, _, _, _, _, _, _, _, _, _, _, hown => hown
  | [], _ :: _, _, _, _, _, _, hr, _, _, _, _, _, _, _ => absurd hr id
  | s :: _, [], _, _, _, _, _, hr, _, _, _, _, _, _, _ => by
    cases s <;> simp [RealizationWalk] at hr
  | s :: lw, t0 :: w, k, α, ρn, M, Ch, hr, ⟨hc0, hc⟩, ⟨hp0, hp⟩, ⟨hl, ha, hw⟩, hi, hdom, hCh,
      hown => by
    have hba : b ≠ a := fun h => hab h.symm
    -- the spawn at `i`, seen from the remaining steps
    have hnext : k < i → w[i - (k + 1)]? = some (.spawn a b v0 q.channel q.sign) := by
      intro hlt
      have h := (hi (Nat.le_of_lt hlt)).2
      have : i - k = (i - (k + 1)) + 1 := by omega
      rw [this] at h
      simpa using h
    -- one step: the remaining realization and the owners after it
    have key : ∃ α', RealizationWalk a id α' lw w ρn ∧
        (∀ r, ownerOf (apply M t0) r = some b ↔
          r ∈ (if k = i then [q.dual] else childStep Ch s)) := by
      by_cases hki : k = i
      · subst hki
        obtain ⟨hs, ht⟩ := hi (Nat.le_refl _)
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hs ht
        subst hs
        subst ht
        obtain ⟨c, e', ht, hr'⟩ := hr
        simp only [GlobalStep.spawn.injEq, true_and] at ht
        obtain ⟨hcb, he', -⟩ := ht
        subst hcb
        subst he'
        rw [setAt_id_self] at hr'
        refine ⟨_, hr', fun r => ?_⟩
        rw [if_pos rfl, List.mem_singleton]
        obtain ⟨_, _, _, hqL⟩ := hl
        rw [ownerOf_apply_spawn]
        by_cases hrL : r.channel ∈ M.1.L
        · rw [if_pos hrL]
          have hne : r ≠ q.dual := fun h => hqL (by rw [← Endpoint.dual_channel q, ← h]; exact hrL)
          simp only [hne, iff_false]
          intro hb
          exact absurd ((hown r).1 hb) (by rw [hCh (Nat.le_refl _)]; exact List.not_mem_nil)
        · rw [if_neg hrL]
          by_cases hre : r.channel = q.channel
          · rw [if_pos hre]
            obtain ⟨rc, rs⟩ := r
            obtain ⟨qc, qs⟩ := q
            simp only at hre
            subst hre
            cases qs <;> cases rs <;> simp [newOwner, Endpoint.dual, Sign.flip, hab]
          · rw [if_neg hre]
            simp only [reduceCtorEq, false_iff]
            intro h
            exact hre (by rw [h]; rfl)
      · rw [if_neg hki]
        -- the child of a spawn other than the one at `i` is not `b`
        have hchild : ∀ c v e σ, t0 = .spawn a c v e σ → c ≠ b := by
          intro c v e σ ht hcb
          subst ht
          subst c
          rcases Nat.lt_or_gt_of_ne hki with hlt | hgt
          · have hb' : b ∈ (apply M (.spawn a b v e σ)).2.dom :=
              (mem_dom_apply hl b).2 (Or.inl rfl)
            exact no_spawn_of_mem hba _ hw hb' (hnext hlt)
          · obtain ⟨_, _, hb, _⟩ := hl
            exact hb (hdom hgt)
        cases s with
        | compute d' =>
          obtain ⟨ht, hr'⟩ := hr
          subst ht
          exact ⟨α, hr', fun r => by rw [ownerOf_apply_compute]; exact hown r⟩
        | write p d v =>
          obtain ⟨ht, hr'⟩ := hr
          subst ht
          exact ⟨α, hr', fun r => by rw [ownerOf_write]; exact hown r⟩
        | read p u v =>
          obtain ⟨ht, hr'⟩ := hr
          subst ht
          exact ⟨α, hr', fun r => by rw [ownerOf_apply_read]; exact hown r⟩
        | terminate =>
          obtain ⟨ht, hr'⟩ := hr
          subst ht
          exact ⟨α, hr', fun r => by rw [ownerOf_rede]; exact hown r⟩
        | spawn v e σ =>
          obtain ⟨c, e', ht, hr'⟩ := hr
          have h1 : e = .allocated x n (k + 1) := hc0 e rfl
          have h2 : e' = .allocated x n (k + 1) := hp0 e' (by rw [ht]; rfl)
          have hee : e' = e := by rw [h1, h2]
          subst hee
          rw [setAt_id_self] at hr'
          have hcb := hchild c v e' σ ht
          subst ht
          refine ⟨_, hr', fun r => ?_⟩
          simp only [childStep]
          rw [ownerOf_apply_spawn]
          by_cases hrL : r.channel ∈ M.1.L
          · rw [if_pos hrL]; exact hown r
          · rw [if_neg hrL, ← hown r, ownerOf_none hrL]
            split
            · simp only [reduceCtorEq, iff_false, Option.some.injEq]
              intro h
              obtain ⟨rc, rs⟩ := r
              cases σ <;> cases rs <;> simp only [newOwner] at h <;>
                first | exact hab h | exact hcb h
            · simp
        | duplicate q' f σ =>
          obtain ⟨c, f', ht, hr'⟩ := hr
          have h1 : f = .allocated x n (k + 1) := hc0 f rfl
          have h2 : f' = .allocated x n (k + 1) := hp0 f' (by rw [ht]; rfl)
          rw [h2, ← h1, setAt_id_self] at hr'
          rw [h2, ← h1] at ht
          subst ht
          refine ⟨_, hr', fun r => ?_⟩
          obtain ⟨_, hqa, hqc, hfL⟩ := duplicate_legal_owners hl
          rw [renameEndpoint_id] at hqa hqc
          simp only [childStep]
          rw [ownerOf_apply_duplicate]
          have hnot : ∀ r : Endpoint E, r.channel = f → r ∉ Ch := fun r hr hm => by
            have := (hown r).2 hm
            rw [ownerOf_none (by rw [hr]; exact hfL)] at this
            exact absurd this (by simp)
          by_cases hrL : r.channel ∈ M.1.L
          · rw [if_pos hrL]
            have hrf : r ≠ ⟨f, σ.flip⟩ := fun h => hfL (by subst h; exact hrL)
            split <;> simp [hrf, hown r]
          · rw [if_neg hrL]
            by_cases hre : r.channel = f
            · rw [if_pos hre]
              obtain ⟨rc, rs⟩ := r
              simp only at hre
              subst hre
              have hn := hnot ⟨rc, rs⟩ rfl
              have hcq : (c = b ↔ q'.dual ∈ Ch) := by
                rw [← hown q'.dual, hqc]; simp
              cases σ <;> cases rs <;> split <;>
                simp_all [newOwner, Sign.flip, Endpoint.mk.injEq]
            · rw [if_neg hre]
              have hrf : (⟨f, σ.flip⟩ : Endpoint E) ≠ r := fun h => hre (by rw [← h])
              have hrCh : r ∉ Ch := fun hm => by
                have := (hown r).2 hm
                rw [ownerOf_none hrL] at this
                exact absurd this (by simp)
              split <;> simp [hrCh, Ne.symm hrf]
        | transfer p r0 =>
          obtain ⟨c, ht, hr'⟩ := hr
          subst ht
          refine ⟨α, hr', fun r => ?_⟩
          obtain ⟨hp', hc'⟩ := transfer_legal_target hl
          have hpa : ownerOf M (renameEndpoint id p) = some a := ha
          rw [renameEndpoint_id] at hp' hc' hpa
          simp only [childStep]
          rw [renameEndpoint_id, renameEndpoint_id, ownerOf_apply_transfer hp']
          have hpCh : p ∉ Ch := fun hm => by
            have := (hown p).2 hm
            rw [hpa] at this
            exact hab (Option.some.inj this)
          have hcq : (c = b ↔ r0.dual ∈ Ch) := by
            rw [← hown r0.dual, hc']; simp
          by_cases hrp : r = p
          · subst hrp
            rw [if_pos rfl]
            by_cases hm : r0.dual ∈ Ch
            · rw [if_pos hm]; simp [hcq.2 hm]
            · rw [if_neg hm]
              simp only [Option.some.injEq]
              exact ⟨fun h => absurd (hcq.1 h) hm, fun h => absurd h hpCh⟩
          · rw [if_neg hrp]
            by_cases hm : r0.dual ∈ Ch
            · rw [if_pos hm, List.mem_cons]; simp [hrp, hown r]
            · rw [if_neg hm]; exact hown r
        | close e =>
          obtain ⟨ht, hr'⟩ := hr
          subst ht
          refine ⟨α, hr', fun r => ?_⟩
          simp only [childStep]
          rw [ownerOf_redc]
          obtain ⟨he, hoeq, _, _⟩ := hl
          have hpos : ownerOf M ⟨e, .pos⟩ = some a := ha
          have hneg : ownerOf M ⟨e, .neg⟩ = some a := by
            change e ∈ M.1.L at he
            change M.1.o ⟨⟨e, .pos⟩, he⟩ = M.1.o ⟨⟨e, .neg⟩, he⟩ at hoeq
            obtain ⟨_, hpos'⟩ := ownerOf_eq_some.1 hpos
            exact ownerOf_eq_some.2 ⟨he, by rw [← hoeq]; exact hpos'⟩
          by_cases hre : r.channel = id e
          · rw [if_pos hre]
            simp only [reduceCtorEq, false_iff]
            intro hm
            have := (hown r).2 hm
            obtain ⟨rc, rs⟩ := r
            simp only [id] at hre
            subst hre
            cases rs
            · rw [hpos] at this; exact hab (Option.some.inj this)
            · rw [hneg] at this; exact hab (Option.some.inj this)
          · rw [if_neg hre]; exact hown r
    obtain ⟨α', hrest, hstep⟩ := key
    have hi' : k + 1 ≤ i → lw[i - (k + 1)]? = some (.spawn v0 q.channel q.sign) ∧
        w[i - (k + 1)]? = some (.spawn a b v0 q.channel q.sign) := by
      intro hle
      have h := hi (by omega)
      have : i - k = (i - (k + 1)) + 1 := by omega
      rw [this] at h
      simpa using h
    have hdom' : i < k + 1 → b ∈ (apply M t0).2.dom := by
      intro hlt
      by_cases hki : k = i
      · subst hki
        obtain ⟨_, ht⟩ := hi (Nat.le_refl _)
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ht
        subst ht
        exact (mem_dom_apply hl b).2 (Or.inl rfl)
      · exact mem_dom_of_ne_actor hba hl ha (hdom (by omega))
    have hCh' : k + 1 ≤ i → (if k = i then [q.dual] else childStep Ch s) = [] := by
      intro hle
      rw [if_neg (by omega), hCh (by omega), childStep_nil]
    exact childFold_owner hab lw w (k + 1) α' ρn (apply M t0) _ hrest hc hp hw hi' hdom' hCh' hstep

/-- `q̄` is among the endpoints `childFold` computes once the spawn at `i` is passed. -/
theorem mem_childFold_keep {q : Endpoint E} {i : Nat} {r : Endpoint E} :
    ∀ (lw : List (LocalStep E C)) (k : Nat) (Ch : List (Endpoint E)), i < k → r ∈ Ch →
      r ∈ childFold q i k Ch lw
  | [], _, _, _, h => h
  | t :: lw, k, Ch, hlt, h => by
    simp only [childFold, if_neg (Nat.ne_of_gt hlt)]
    apply mem_childFold_keep lw (k + 1) _ (by omega)
    cases t <;> simp only [childStep] <;> (try split) <;> simp [h]

theorem mem_childFold_spawn {q : Endpoint E} {i : Nat} :
    ∀ (lw : List (LocalStep E C)) (k : Nat) (Ch : List (Endpoint E)), k ≤ i → i < k + lw.length →
      q.dual ∈ childFold q i k Ch lw
  | [], _, _, _, h => by simp at h; omega
  | t :: lw, k, Ch, hle, hlt => by
    simp only [childFold]
    by_cases hki : k = i
    · rw [if_pos hki]
      exact mem_childFold_keep lw (k + 1) _ (by omega) (List.mem_singleton_self _)
    · rw [if_neg hki]
      exact mem_childFold_spawn lw (k + 1) _ (by omega) (by simp at hlt; omega)

/-- The child of the spawn at local step `i` (spawn end `q`) of a Concrete Execution Model commit with
    canonical names: a new executor that owns `q̄`, owns exactly `childHeld q i lw` and has the spawned data
    `v` after the commit. -/
theorem spawned_child {M0 : RawState4 U E C} {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {lw : List (LocalStep E C)} {i : Nat} {v : C} {q : Endpoint E}
    (h : CEMStep ℓ M0 s (.commit cre w x n lw) s') (hc : CanonicalNames x n 1 lw)
    (hV : Valid4 s.k.M) (hi : lw[i]? = some (.spawn v q.channel q.sign)) :
    ∃ b, b ∉ s.k.M.2.dom ∧ ownerOf s'.k.M q.dual = some b ∧ s'.k.M.2.lookup b = some v ∧
      ∀ r, ownerOf s'.k.M r = some b ↔ r ∈ childHeld q i lw := by
  have hne : lw ≠ [] := fun h0 => by simp [h0] at hi
  obtain ⟨_, _, a, α, t, ρ, _, _, _, hr, hw, hM, hP, _⟩ := cemStep_commit_data h hne
  obtain ⟨b, hti⟩ := rpath_spawn_at i hr hc hP hi
  have hsp := execPath_at i hw hti
  have hab : a ≠ b := by
    intro hab
    subst hab
    obtain ⟨d, hd, hb, _⟩ := hsp
    exact hb (FinMap.mem_dom.2 (by rw [hd]; simp))
  have hba : b ≠ a := fun h => hab h.symm
  have hbM : b ∉ s.k.M.2.dom := fun hb => no_spawn_of_mem hba i hw hb hti
  have hown0 : ∀ r, ownerOf s.k.M r = some b ↔ r ∈ ([] : List (Endpoint E)) := by
    intro r
    simp only [List.not_mem_nil, iff_false]
    intro hr0
    obtain ⟨hrL, ho⟩ := ownerOf_eq_some.1 hr0
    exact hbM (ho ▸ hV ⟨r, hrL⟩)
  have hall := childFold_owner (ℓ := ℓ) (x := x) (n := n) (q := q) (i := i) (v0 := v) hab
    lw t 0 α ρ s.k.M [] hr hc hP hw
    (fun _ => by simpa using And.intro hi hti) (fun h0 => absurd h0 (Nat.not_lt_zero _))
    (fun _ => rfl) hown0
  have hlen : i < lw.length := by
    rcases Nat.lt_or_ge i lw.length with h1 | h1
    · exact h1
    · simp [List.getElem?_eq_none h1] at hi
  refine ⟨b, hbM, ?_, by rw [hM]; exact Entelia.TypedProgram.path_lookup_spawn hw hti, fun r => ?_⟩
  · rw [hM]
    exact (hall q.dual).2 (mem_childFold_spawn lw 0 [] (Nat.zero_le _) (by omega))
  · rw [hM]
    exact hall r

/-- Initial capabilities of a child, ownership part: in a Concrete Execution Model commit with canonical
    names whose local step `i` spawns with spawn end `q`, the child `b` is a new executor, owns `q̄`, and
    owns exactly the endpoints `childHeld q i lw` after the commit. Whatever steps give it endpoints, the
    set is computed from the commit's steps alone. -/
theorem childHeld_owner {M0 : RawState4 U E C} {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {lw : List (LocalStep E C)} {i : Nat} {v : C} {q : Endpoint E}
    (h : CEMStep ℓ M0 s (.commit cre w x n lw) s') (hc : CanonicalNames x n 1 lw)
    (hV : Valid4 s.k.M) (hi : lw[i]? = some (.spawn v q.channel q.sign)) :
    ∃ b, b ∉ s.k.M.2.dom ∧ ownerOf s'.k.M q.dual = some b ∧
      ∀ r, ownerOf s'.k.M r = some b ↔ r ∈ childHeld q i lw := by
  obtain ⟨b, h1, h2, -, h3⟩ := spawned_child h hc hV hi
  exact ⟨b, h1, h2, h3⟩

end Realization

end Provider

end Entelia.Core
