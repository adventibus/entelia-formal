/-
  Entelia Atomic Execution Model — Proofs: identities along a record, by allocation occurrence
  (`spec/execution.md`: identities)

  The identities a record assigns depend on its position only through the allocation
  occurrences it contains: steps that create, close or end no name keep its identity, and the
  same record at two positions assigns the same occurrences under the two positions.
-/

import Entelia.Execution.Proofs.WriteCommutation
import Entelia.Execution.Proofs.Provenance

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

theorem footprint_of_createsOrEnds (M : RawState4 U E C) {t : GlobalStep U E C} {x : U}
    (h : CreatesOrEnds t x) : (footprint M t).executors x := by
  cases t with
  | spawn => exact .inr h
  | terminate => exact h
  | _ => exact h.elim

/-! ## Identities along a record, by occurrence -/

theorem identitiesPath_channel_congr {g i : Nat} {f : E} :
    ∀ {n : Nat} {ι ι' : Identities U E} {w : List (GlobalStep U E C)},
      ι.channel f = ι'.channel f → (identitiesPath g i n ι w).channel f = (identitiesPath g i n ι' w).channel f
  | _, _, _, [], h => h
  | _, ι, ι', t :: _, h => by
    simp only [identitiesPath]
    apply identitiesPath_channel_congr
    cases t <;> simp [identitiesStep, updateAt, h]

theorem identitiesPath_executor_congr {g i : Nat} {x : U} :
    ∀ {n : Nat} {ι ι' : Identities U E} {w : List (GlobalStep U E C)},
      ι.executor x = ι'.executor x → (identitiesPath g i n ι w).executor x = (identitiesPath g i n ι' w).executor x
  | _, _, _, [], h => h
  | _, ι, ι', t :: _, h => by
    simp only [identitiesPath]
    apply identitiesPath_executor_congr
    cases t <;> simp [identitiesStep, updateAt, h]

/-- A record whose steps only read and write at the channel `f`, if they touch it, keeps its
    identity. -/
theorem identitiesPath_channel_untouched {g i : Nat} {f : E} :
    ∀ {n : Nat} {ι : Identities U E} {w : List (GlobalStep U E C)},
      (∀ t ∈ w, Touches t f → ReadsOrWrites t) → (identitiesPath g i n ι w).channel f = ι.channel f
  | _, _, [], _ => rfl
  | n, ι, t :: w, h => by
    simp only [identitiesPath]
    rw [identitiesPath_channel_untouched (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    have ht := h t (List.mem_cons_self ..)
    cases t with
    | spawn a c v e σ =>
      have hfe : f ≠ e := fun hfe => ht hfe
      simp [identitiesStep, updateAt, hfe]
    | duplicate a c q e σ =>
      have hfe : f ≠ e := fun hfe => ht (.inr hfe)
      simp [identitiesStep, updateAt, hfe]
    | close e =>
      have hfe : f ≠ e := fun hfe => ht hfe
      simp [identitiesStep, updateAt, hfe]
    | _ => rfl

/-- A record that neither creates nor ends the executor `x` keeps its identity. -/
theorem identitiesPath_executor_untouched {g i : Nat} {x : U} :
    ∀ {n : Nat} {ι : Identities U E} {w : List (GlobalStep U E C)},
      (∀ t ∈ w, ¬ CreatesOrEnds t x) → (identitiesPath g i n ι w).executor x = ι.executor x
  | _, _, [], _ => rfl
  | n, ι, t :: w, h => by
    simp only [identitiesPath]
    rw [identitiesPath_executor_untouched (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    have ht := h t (List.mem_cons_self ..)
    cases t with
    | spawn a c v e σ =>
      have hxc : x ≠ c := fun hxc => ht hxc
      simp [identitiesStep, updateAt, hxc]
    | terminate a =>
      have hxa : x ≠ a := fun hxa => ht hxa
      simp [identitiesStep, updateAt, hxa]
    | _ => rfl

/-- The same steps as record `i` and as record `i'`: at the channel `f` the identities are equal,
    and the starting one `z` or none, or they are the same allocation occurrence, numbered `i`
    and `i'`. -/
theorem identitiesPath_channel_reindex {g i i' : Nat} {f : E} {z : Option (ChannelIdentity E)} :
    ∀ {n : Nat} {ι ι' : Identities U E} {w : List (GlobalStep U E C)},
      ((ι.channel f = ι'.channel f ∧ (ι.channel f = z ∨ ι.channel f = none)) ∨
        ∃ m, ι.channel f = some (.allocated g i m) ∧ ι'.channel f = some (.allocated g i' m)) →
      (((identitiesPath g i n ι w).channel f = (identitiesPath g i' n ι' w).channel f ∧
          ((identitiesPath g i n ι w).channel f = z ∨ (identitiesPath g i n ι w).channel f = none)) ∨
        ∃ m, (identitiesPath g i n ι w).channel f = some (.allocated g i m) ∧
          (identitiesPath g i' n ι' w).channel f = some (.allocated g i' m))
  | _, _, _, [], h => h
  | n, ι, ι', t :: _, h => by
    simp only [identitiesPath]
    apply identitiesPath_channel_reindex
    cases t with
    | spawn a c v e σ =>
      by_cases hfe : f = e
      · exact .inr ⟨n, by simp [identitiesStep, updateAt, hfe], by simp [identitiesStep, updateAt, hfe]⟩
      · simpa [identitiesStep, updateAt, hfe] using h
    | duplicate a c q e σ =>
      by_cases hfe : f = e
      · exact .inr ⟨n, by simp [identitiesStep, updateAt, hfe], by simp [identitiesStep, updateAt, hfe]⟩
      · simpa [identitiesStep, updateAt, hfe] using h
    | close e =>
      by_cases hfe : f = e
      · exact .inl ⟨by simp [identitiesStep, updateAt, hfe], .inr (by simp [identitiesStep, updateAt, hfe])⟩
      · simpa [identitiesStep, updateAt, hfe] using h
    | compute => exact h
    | write => exact h
    | read => exact h
    | transfer => exact h
    | terminate => exact h

/-- The executor counterpart of `identitiesPath_channel_reindex`. -/
theorem identitiesPath_executor_reindex {g i i' : Nat} {x : U} :
    ∀ {n : Nat} {ι ι' : Identities U E} {w : List (GlobalStep U E C)},
      (ι.executor x = ι'.executor x ∨
        ∃ m, ι.executor x = some (.allocated g i m) ∧ ι'.executor x = some (.allocated g i' m)) →
      ((identitiesPath g i n ι w).executor x = (identitiesPath g i' n ι' w).executor x ∨
        ∃ m, (identitiesPath g i n ι w).executor x = some (.allocated g i m) ∧
          (identitiesPath g i' n ι' w).executor x = some (.allocated g i' m))
  | _, _, _, [], h => h
  | n, ι, ι', t :: _, h => by
    simp only [identitiesPath]
    apply identitiesPath_executor_reindex
    cases t with
    | spawn a c v e σ =>
      by_cases hxc : x = c
      · exact .inr ⟨n, by simp [identitiesStep, updateAt, hxc], by simp [identitiesStep, updateAt, hxc]⟩
      · simpa [identitiesStep, updateAt, hxc] using h
    | terminate a =>
      by_cases hxa : x = a
      · exact .inl (by simp [identitiesStep, updateAt, hxa])
      · simpa [identitiesStep, updateAt, hxa] using h
    | compute => exact h
    | write => exact h
    | read => exact h
    | duplicate => exact h
    | transfer => exact h
    | close => exact h

theorem identitiesStep_shiftStep (Δ : Endpoint E → C) (g i n : Nat) (ι : Identities U E) (t : GlobalStep U E C) :
    identitiesStep g i n ι (shiftStep Δ t) = identitiesStep g i n ι t := by
  cases t <;> rfl

/-- Shifting reads changes no identity. -/
theorem identitiesPath_shiftReads (Δ : Endpoint E → C) (g i : Nat) :
    ∀ (n : Nat) (ι : Identities U E) (w : List (GlobalStep U E C)),
      identitiesPath g i n ι (shiftReads Δ w) = identitiesPath g i n ι w
  | _, _, [] => rfl
  | n, ι, t :: w => by
    show identitiesPath g i (n + 1) (identitiesStep g i n ι (shiftStep Δ t)) (shiftReads Δ w) = _
    rw [identitiesStep_shiftStep, identitiesPath_shiftReads]
    rfl

/-- Shifting reads changes no write. -/
theorem writesTo_shiftReads (Δ : Endpoint E → C) (q : Endpoint E) :
    ∀ w : List (GlobalStep U E C), writesTo q (shiftReads Δ w) = writesTo q w
  | [] => rfl
  | t :: w => by
    show writesTo q (shiftStep Δ t :: shiftReads Δ w) = writesTo q (t :: w)
    rw [writesTo_cons, writesTo_cons q t w, writesTo_shiftReads Δ q w]
    cases t <;> rfl

/-- A shift that is zero at every resource the execution reads changes nothing. -/
theorem shiftReads_eq_self {Δ : Endpoint E → C} :
    ∀ {w : List (GlobalStep U E C)}, (∀ t ∈ w, ∀ q u v, t = .read q u v → Δ q = 0) → shiftReads Δ w = w
  | [], _ => rfl
  | t :: w, h => by
    show shiftStep Δ t :: shiftReads Δ w = t :: w
    rw [shiftReads_eq_self (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    cases t with
    | read q u v => rw [show shiftStep Δ (.read q u v) = .read q (u + Δ q) v from rfl,
        h _ (List.mem_cons_self ..) q u v rfl, CommMonoid.add_zero]
    | _ => rfl

theorem readsOrWrites_of_isWrite {t : GlobalStep U E C} (h : IsWrite t) : ReadsOrWrites t := by
  cases t <;> first | trivial | exact h.elim

theorem domain_of_createsOrEnds {D : Domain U E} {M : RawState4 U E C} {w : List (GlobalStep U E C)}
    (hs : ∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D)
    {t : GlobalStep U E C} (ht : t ∈ w) {x : U} (hc : CreatesOrEnds t x) : D.executors x := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ht
  exact (hs k t hk).2 x (footprint_of_createsOrEnds _ hc)

end Entelia.Execution
