/-
  Entelia Engine — Indexer bottom layer: what reads say, and round-based read plans
  Source: `spec/engine.md` E4.3 (read plans), E2.5.

  A plan's reads are restrictions of Store states. `know rs` collects them: for each key, the
  first read that has a value for it. A round-based plan (`rounds R need ans`) takes exactly `R`
  reads; each round reads the keys `need` asks for given what is known so far, and the answer
  is computed from what is known after the last round. Every key count and every round count
  is fixed by the plan, so the plan is bounded (`rounds_bounded`).

  Two facts connect a plan to the Store:
  - Provenance (`know_from`): a known value is the value of some state of the history the reads
    came from.
  - Honest runs (`runQ_rounds`, `honest_sub`, `honest_has`): on a quiet Store `s` the reads are
    restrictions of `s`, every known value is `s`'s, and a key asked for in some round is known
    afterwards whenever `s` has it.
-/

import Entelia.Engine.Obligations

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Index

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => Store Sid Auth WId UId

/-! ## Knowledge from reads -/

/-- For each key, the value of the first read that has one. -/
def know : List St → St
  | [] => fun _ => none
  | ρ :: rs => fun k =>
    match ρ k with
    | some v => some v
    | none => know rs k

/-- `g` is a part of `s`: every value `g` has is `s`'s. -/
def Sub (g s : St) : Prop := ∀ k v, g k = some v → s k = some v

theorem know_append (rs : List St) (ρ : St) (k : Key) :
    know (rs ++ [ρ]) k = match know rs k with
      | some v => some v
      | none => ρ k := by
  induction rs with
  | nil => simp only [List.nil_append, know]; cases ρ k <;> rfl
  | cons ρ' rs ih =>
    simp only [List.cons_append, know]
    cases ρ' k with
    | some v => rfl
    | none => exact ih

theorem know_mono_append (rs : List St) (ρ : St) {k : Key} {v : Val Sid Auth WId UId}
    (h : know rs k = some v) : know (rs ++ [ρ]) k = some v := by
  rw [know_append, h]

/-- Provenance: a known value is the value of a state of the history the reads came from. -/
theorem know_from {S : St → Prop} : ∀ {rs : List St}, ReadFrom S rs →
    ∀ k v, know rs k = some v → ∃ s, S s ∧ s k = some v
  | [], _, k, v, h => by cases h
  | ρ :: rs, hr, k, v, h => by
    simp only [know] at h
    cases hρ : ρ k with
    | some w =>
      rw [hρ] at h; cases h
      obtain ⟨s, hs, hag⟩ := hr ρ (List.mem_cons_self ..)
      exact ⟨s, hs, by rw [← hag k (by rw [hρ]; exact fun h => by cases h), hρ]⟩
    | none =>
      rw [hρ] at h
      exact know_from (fun ρ' hρ' => hr ρ' (List.mem_cons_of_mem _ hρ')) k v h

/-- Two parts of one history agree on immutable keys they both have. -/
theorem know_agree {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {cacheOK : St → Prop}
    {S : St → Prop} (hS : Hist K cacheOK S) {rs : List St} (hr : ReadFrom S rs) {s : St}
    (hs : S s) {k : Key} (hk : k.imm = true) {v w : Val Sid Auth WId UId}
    (h1 : know rs k = some v) (h2 : s k = some w) : v = w := by
  obtain ⟨s₁, hs₁, h₁⟩ := know_from hr k v h1
  exact hS.2 s₁ s k v w hs₁ hs hk h₁ h2

/-! ## Round-based read plans -/

/-- A plan of exactly `R` reads: each round reads `need` of what is known so far; the answer
    is `ans` of what is known after the last round. -/
def rounds {A : Type} (R : Nat) (need : St → List Key) (ans : St → A) : Query Sid Auth WId UId A where
  next rs := if rs.length < R then some (need (know rs)) else none
  answer rs := ans (know rs)

/-- A round-based plan is bounded by its round count and the size of what it asks for. -/
theorem rounds_bounded {A : Type} (R L : Nat) (need : St → List Key) (ans : St → A)
    (hL : ∀ g, (need g).length ≤ L) : QueryBounded (rounds R need ans) R L := by
  intro rs
  refine ⟨fun h => ?_, fun ks hks => ?_⟩
  · simp only [rounds]; rw [if_neg (by omega)]
  · simp only [rounds] at hks
    split at hks
    · cases hks; exact hL _
    · cases hks

/-- The honest reads of a round-based plan on a quiet Store `s`. -/
def honest (s : St) (need : St → List Key) : Nat → List St
  | 0 => []
  | j + 1 => honest s need j ++ [restrict s (need (know (honest s need j)))]

theorem honest_length (s : St) (need : St → List Key) : ∀ j, (honest s need j).length = j
  | 0 => rfl
  | j + 1 => by simp [honest, honest_length s need j]

theorem runQ_honest {A : Type} (R : Nat) (need : St → List Key) (ans : St → A) (s : St) :
    ∀ n j, j ≤ R → runQ (rounds R need ans) s n (honest s need j) = honest s need (min (j + n) R)
  | 0, j, hj => by simp [runQ, Nat.min_eq_left hj]
  | n + 1, j, hj => by
    simp only [runQ, rounds, honest_length]
    by_cases hlt : j < R
    · rw [if_pos hlt]
      simp only
      have := runQ_honest R need ans s n (j + 1) hlt
      simp only [honest] at this ⊢
      rw [show j + (n + 1) = j + 1 + n by omega]; exact this
    · rw [if_neg hlt]
      have : j = R := by omega
      subst this; simp

/-- With fuel at least `R`, the honest run of a plan is its `R` honest reads. -/
theorem runQ_rounds {A : Type} (R : Nat) (need : St → List Key) (ans : St → A) (s : St)
    {n : Nat} (hn : R ≤ n) : runQ (rounds R need ans) s n [] = honest s need R := by
  have := runQ_honest R need ans s n 0 (Nat.zero_le _)
  simp only [honest, Nat.zero_add, Nat.min_eq_right hn] at this
  exact this

/-- A plan's honest run has finished, with the answer computed from its knowledge. -/
theorem answered_rounds {A : Type} (R : Nat) (need : St → List Key) (ans : St → A) (s : St) :
    Answered (rounds R need ans) (honest s need R) (ans (know (honest s need R))) := by
  refine ⟨?_, rfl⟩
  simp only [rounds, honest_length]; rw [if_neg (Nat.lt_irrefl _)]

/-- Honest knowledge is a part of the Store read. -/
theorem honest_sub (s : St) (need : St → List Key) : ∀ j, Sub (know (honest s need j)) s
  | 0 => fun k v h => by cases h
  | j + 1 => fun k v h => by
    simp only [honest] at h
    rw [know_append] at h
    cases hk : know (honest s need j) k with
    | some w => rw [hk] at h; cases h; exact honest_sub s need j k _ hk
    | none =>
      rw [hk] at h
      simp only [restrict] at h
      split at h
      · exact h
      · cases h

theorem honest_mono (s : St) (need : St → List Key) {k : Key} {v : Val Sid Auth WId UId} :
    ∀ {i j}, i ≤ j → know (honest s need i) k = some v → know (honest s need j) k = some v
  | i, 0, hij, h => by
    have : i = 0 := by omega
    subst this; exact h
  | i, j + 1, hij, h => by
    rcases Nat.lt_or_eq_of_le hij with hlt | heq
    · simp only [honest]
      exact know_mono_append _ _ (honest_mono s need (by omega) h)
    · rw [← heq]; exact h

/-- A key asked for in round `i` and present in `s` is known from round `i + 1` on, with `s`'s
    value. -/
theorem honest_has (s : St) (need : St → List Key) {i j : Nat} (hij : i < j) {k : Key}
    (hk : k ∈ need (know (honest s need i))) {v : Val Sid Auth WId UId} (hs : s k = some v) :
    know (honest s need j) k = some v := by
  have h1 : know (honest s need (i + 1)) k = some v := by
    simp only [honest]; rw [know_append]
    cases hki : know (honest s need i) k with
    | some w =>
      have := honest_sub s need i k w hki
      rw [hs] at this; cases this; rfl
    | none => simp only [restrict]; rw [if_pos hk, hs]
  exact honest_mono s need (by omega) h1

end Entelia.Engine.Index
