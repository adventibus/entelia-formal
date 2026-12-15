/-
  Entelia DEM — Proofs: two commits in either order (`spec/distributed.md` D4, D6, D13)

  Two held rights commit local executions realized at the same reachable state. On the channels
  both executions touch, the first only writes and the second only reads and writes
  (`writes_commute`). Then both orders are DEM runs with the same local executions, and they
  reach states with the same resources, rights, issued identities and generation, and the same
  arrivals for every held right (`commits_commute`). The two histories stay different: each
  keeps its own records, saved summaries and restorable points. The identities the two commits
  allocate correspond per allocation occurrence, numbered by the record's position in each
  history.
-/

import Entelia.Distributed.Proofs.WriteCommutation
import Entelia.Distributed.Proofs.Additivity
import Entelia.Distributed.Proofs.Arrivals

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

instance (t : GlobalStep U E C) : Decidable (ReadsOrWrites t) := by
  cases t <;> unfold ReadsOrWrites <;> infer_instance

/-- The step creates the executor `x` (a spawn's child) or ends it. -/
def CreatesOrEnds : GlobalStep U E C → U → Prop
  | .spawn _ c _ _ _, x => x = c
  | .terminate a, x => x = a
  | _, _ => False

instance (t : GlobalStep U E C) (x : U) : Decidable (CreatesOrEnds t x) := by
  cases t <;> unfold CreatesOrEnds <;> infer_instance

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

/-! ## The identities after both commits, in either order -/

theorem readsOrWrites_of_isWrite {t : GlobalStep U E C} (h : IsWrite t) : ReadsOrWrites t := by
  cases t <;> first | trivial | exact h.elim

theorem domain_of_createsOrEnds {D : Domain U E} {M : RawState4 U E C} {w : List (GlobalStep U E C)}
    (hs : ∀ (k : Nat) t, w[k]? = some t → (footprint (applyPath M (w.take k)) t).Subset D)
    {t : GlobalStep U E C} (ht : t ∈ w) {x : U} (hc : CreatesOrEnds t x) : D.executors x := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ht
  exact (hs k t hk).2 x (footprint_of_createsOrEnds _ hc)

/-- The identity of a channel after the records of `tA` and `tB` (numbered `len + 1` and
    `len + 2`) and after `tB` and `tA`: equal and known before both, or allocated by `tA` (and
    untouched by `tB`), or allocated by `tB` (and untouched by `tA`), with the occurrence
    numbered by its record's position. -/
theorem swap_channel {g len : Nat} {κ : Identities U E} {D1 D2 : Domain U E} {M : RawState4 U E C}
    {tA tB : List (GlobalStep U E C)} (hκ : ∀ e, allocIndex (κ.channel e) ≤ len)
    (hsA : ∀ (k : Nat) t, tA[k]? = some t → (footprint (applyPath M (tA.take k)) t).Subset D1)
    (hsB : ∀ (k : Nat) t, tB[k]? = some t → (footprint (applyPath M (tB.take k)) t).Subset D2)
    (hwA : ∀ t ∈ tA, ∀ c, D1.channels c → D2.channels c → Touches t c → IsWrite t)
    (hwB : ∀ t ∈ tB, ∀ c, D1.channels c → D2.channels c → Touches t c → ReadsOrWrites t) (f : E) :
    ((identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tA) tB).channel f =
        (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tB) tA).channel f ∧
      allocIndex ((identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tA) tB).channel f) ≤ len) ∨
    ((∃ m, (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tA) tB).channel f =
          some (.allocated g (len + 1) m) ∧
        (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tB) tA).channel f =
          some (.allocated g (len + 2) m)) ∧ ∀ t ∈ tB, ¬ Touches t f) ∨
    ((∃ m, (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tA) tB).channel f =
          some (.allocated g (len + 2) m) ∧
        (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tB) tA).channel f =
          some (.allocated g (len + 1) m)) ∧ ∀ t ∈ tA, ¬ Touches t f) := by
  have origin : ∀ z : Option (ChannelIdentity E), (z = κ.channel f ∨ z = none) → allocIndex z ≤ len := by
    rintro z (rfl | rfl)
    · exact hκ f
    · exact Nat.zero_le _
  by_cases hAn : ∃ t ∈ tA, Touches t f ∧ ¬ ReadsOrWrites t
  · obtain ⟨t0, ht0, htf, hnrw⟩ := hAn
    have hBn : ∀ t ∈ tB, ¬ Touches t f := fun t ht htf' =>
      hnrw (readsOrWrites_of_isWrite (hwA t0 ht0 f (touches_of_mem hsA ht0 htf) (touches_of_mem hsB ht htf') htf))
    have hx : (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tA) tB).channel f =
        (identitiesPath g (len + 1) 1 κ tA).channel f :=
      identitiesPath_channel_untouched (fun t ht htf' => absurd htf' (hBn t ht))
    have hy : (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tB) tA).channel f =
        (identitiesPath g (len + 2) 1 κ tA).channel f :=
      identitiesPath_channel_congr (identitiesPath_channel_untouched (fun t ht htf' => absurd htf' (hBn t ht)))
    rw [hx, hy]
    rcases identitiesPath_channel_reindex (g := g) (i := len + 1) (i' := len + 2) (f := f) (z := κ.channel f)
        (n := 1) (ι := κ) (ι' := κ) (w := tA) (.inl ⟨rfl, .inl rfl⟩) with ⟨he, ho⟩ | ⟨m, h1, h2⟩
    · exact .inl ⟨he, origin _ (ho.imp id id)⟩
    · exact .inr (.inl ⟨⟨m, h1, h2⟩, hBn⟩)
  · have hAall : ∀ t ∈ tA, Touches t f → ReadsOrWrites t := fun t ht htf =>
      Decidable.byContradiction (fun hn => hAn ⟨t, ht, htf, hn⟩)
    have hx : (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tA) tB).channel f =
        (identitiesPath g (len + 2) 1 κ tB).channel f :=
      identitiesPath_channel_congr (identitiesPath_channel_untouched hAall)
    have hy : (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tB) tA).channel f =
        (identitiesPath g (len + 1) 1 κ tB).channel f :=
      identitiesPath_channel_untouched hAall
    rw [hx, hy]
    rcases identitiesPath_channel_reindex (g := g) (i := len + 2) (i' := len + 1) (f := f) (z := κ.channel f)
        (n := 1) (ι := κ) (ι' := κ) (w := tB) (.inl ⟨rfl, .inl rfl⟩) with ⟨he, ho⟩ | ⟨m, h1, h2⟩
    · exact .inl ⟨he, origin _ (ho.imp id id)⟩
    · refine .inr (.inr ⟨⟨m, h1, h2⟩, fun t ht htf => ?_⟩)
      -- `tB` allocates `f`, so `tA` cannot touch it
      rcases identitiesPath_channel_allocated h1 with h0 | ⟨_, _, _, hst⟩
      · have := hκ f; rw [h0] at this; simp [allocIndex] at this; omega
      · rcases hst with ⟨a', c', v', σ', hk⟩ | ⟨a', c', q', σ', hk⟩
        · have hmem := List.mem_iff_getElem?.2 ⟨_, hk⟩
          exact absurd (hwB _ hmem f (touches_of_mem hsA ht htf) (touches_of_mem hsB hmem rfl) rfl) id
        · have hmem := List.mem_iff_getElem?.2 ⟨_, hk⟩
          exact absurd (hwB _ hmem f (touches_of_mem hsA ht htf) (touches_of_mem hsB hmem (.inr rfl)) (.inr rfl)) id

/-- The identity of an executor after both records, in either order: equal, or the same
    allocation occurrence numbered by its record's position. -/
theorem swap_executor {g len : Nat} {κ : Identities U E} {D1 D2 : Domain U E} {M : RawState4 U E C}
    {tA tB : List (GlobalStep U E C)}
    (hsA : ∀ (k : Nat) t, tA[k]? = some t → (footprint (applyPath M (tA.take k)) t).Subset D1)
    (hsB : ∀ (k : Nat) t, tB[k]? = some t → (footprint (applyPath M (tB.take k)) t).Subset D2)
    (hex : ∀ x, D1.executors x → ¬ D2.executors x) (y : U) :
    (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tA) tB).executor y =
        (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tB) tA).executor y ∨
    (∃ m, (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tA) tB).executor y =
          some (.allocated g (len + 1) m) ∧
        (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tB) tA).executor y =
          some (.allocated g (len + 2) m)) ∨
    (∃ m, (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tA) tB).executor y =
          some (.allocated g (len + 2) m) ∧
        (identitiesPath g (len + 2) 1 (identitiesPath g (len + 1) 1 κ tB) tA).executor y =
          some (.allocated g (len + 1) m)) := by
  by_cases hA : ∃ t ∈ tA, CreatesOrEnds t y
  · obtain ⟨t0, ht0, hc0⟩ := hA
    have hBn : ∀ t ∈ tB, ¬ CreatesOrEnds t y := fun t ht hc =>
      hex y (domain_of_createsOrEnds hsA ht0 hc0) (domain_of_createsOrEnds hsB ht hc)
    rw [identitiesPath_executor_untouched hBn,
      identitiesPath_executor_congr (identitiesPath_executor_untouched hBn)]
    rcases identitiesPath_executor_reindex (g := g) (i := len + 1) (i' := len + 2) (x := y)
        (n := 1) (ι := κ) (ι' := κ) (w := tA) (.inl rfl) with he | h
    · exact .inl he
    · exact .inr (.inl h)
  · have hAn : ∀ t ∈ tA, ¬ CreatesOrEnds t y := fun t ht hc => hA ⟨t, ht, hc⟩
    rw [identitiesPath_executor_congr (identitiesPath_executor_untouched hAn),
      identitiesPath_executor_untouched hAn]
    rcases identitiesPath_executor_reindex (g := g) (i := len + 2) (i' := len + 1) (x := y)
        (n := 1) (ι := κ) (ι' := κ) (w := tB) (.inl rfl) with he | h
    · exact .inl he
    · exact .inr (.inr h)

/-! ## Arrivals after two records -/

theorem arrivals_two_old {J : List (Record U E C)} {x y : Record U E C} {obs : Nat} {cre : ExecutorIdentity U}
    {κ : E → Option (ChannelIdentity E)} {p : Endpoint E} (hb : max obs (allocIndex (κ p.channel)) ≤ J.length) :
    arrivals ((J ++ [x]) ++ [y]) obs cre κ p = arrivals J obs cre κ p + increment x cre p + increment y cre p := by
  rw [arrivals_snoc _ _ _ _ _ _ (by simp; omega), arrivals_snoc _ _ _ _ _ _ hb]
  rfl

theorem arrivals_two_mid {J : List (Record U E C)} {x y : Record U E C} {obs : Nat} {cre : ExecutorIdentity U}
    {κ : E → Option (ChannelIdentity E)} {p : Endpoint E} (hb : max obs (allocIndex (κ p.channel)) = J.length + 1) :
    arrivals ((J ++ [x]) ++ [y]) obs cre κ p = increment y cre p := by
  unfold arrivals
  rw [hb, show J.length + 1 = (J ++ [x]).length by simp, List.drop_left]
  simp [increment]

theorem arrivals_two_new {J : List (Record U E C)} {x y : Record U E C} {obs : Nat} {cre : ExecutorIdentity U}
    {κ : E → Option (ChannelIdentity E)} {p : Endpoint E} (hb : J.length + 2 ≤ max obs (allocIndex (κ p.channel))) :
    arrivals ((J ++ [x]) ++ [y]) obs cre κ p = 0 := by
  unfold arrivals
  rw [List.drop_eq_nil_of_le (by simp; omega)]
  rfl

theorem nextRight_observedAt {w : W} {x : X} {n obs : Nat} {ρ : E → E} {r : Option (LocalView E C)}
    {r' : Option (Right W X E C)} {rt : Right W X E C} (h : NextRight w x n obs ρ r r') (h' : r' = some rt) :
    rt.observedAt = obs := by
  cases r with
  | none => rw [h'] at h; cases h
  | some Λ' =>
    obtain ⟨Λ'', -, hr⟩ := h
    rw [hr] at h'; cases h'; rfl

theorem setAt_swap {α β : Type} [DecidableEq α] (f : α → β) {x y : α} (hxy : x ≠ y) (u v : β) :
    setAt (setAt f x u) y v = setAt (setAt f y v) x u := by
  funext z
  simp only [setAt]
  by_cases hy : z = y
  · subst hy; simp [Ne.symm hxy]
  · by_cases hx : z = x
    · subst hx; simp [hy]
    · simp [hx, hy]

/-- **Two commits in either order.** At a reachable state, two rights `creA ≠ creB` commit local
    executions `lwA` and `lwB`, realized at that state by `tA` and `tB`. The executions have
    footprints in the domains `D₁` and `D₂`, which share no executor and contain their actors and
    their views' channels; on the channels both domains name, `tA` only writes and `tB` only
    reads and writes. Then:
    - both orders are DEM runs of the same local executions: `A` then `B`, with `B` realized by
      `tB` keeping `tA`'s writes as read remainder, and `B` then `A`, with `A` realized by `tA`;
    - they reach the same resources, rights, issued identities, forgotten points and generation;
    - every held right has the same arrivals at every endpoint in both histories;
    - every identity is the same in both histories, or the same allocation occurrence, numbered
      by its record's position in each.
    The histories themselves differ, and each keeps its own saved summaries. -/
theorem commits_commute (hv : Valid4 M0) {s : DEMState W X U E C} (hs : DEMReachable ℓ M0 s)
    {creA creB : ExecutorIdentity U} (hne : creA ≠ creB)
    {wa : W} {xa : X} {na obsA : Nat} {ΛA : LocalView E C} {a : U} {lwA : List (LocalStep E C)}
    {rA : Option (LocalView E C)} {tA : List (GlobalStep U E C)} {ρA : E → E} {rA' : Option (Right W X E C)}
    (hA : s.right creA = some ⟨wa, xa, na, ΛA, obsA⟩) (haI : (identities M0 s.k.J).executor a = some creA)
    (hlA : LocalExecutionAtCount ℓ na ΛA lwA rA) (hRA : Realize ℓ M0 s.k a creA obsA lwA tA ρA)
    (hNA : NextRight wa xa na obsA ρA rA rA')
    {wb : W} {xb : X} {nb obsB : Nat} {ΛB : LocalView E C} {b : U} {lwB : List (LocalStep E C)}
    {rB : Option (LocalView E C)} {tB : List (GlobalStep U E C)} {ρB : E → E} {rB' : Option (Right W X E C)}
    (hB : s.right creB = some ⟨wb, xb, nb, ΛB, obsB⟩) (hbI : (identities M0 s.k.J).executor b = some creB)
    (hlB : LocalExecutionAtCount ℓ nb ΛB lwB rB) (hRB : Realize ℓ M0 s.k b creB obsB lwB tB ρB)
    (hNB : NextRight wb xb nb obsB ρB rB rB')
    {D1 D2 : Domain U E} [DecidablePred D1.channels] [DecidablePred D2.channels]
    [DecidablePred D1.executors] [DecidablePred D2.executors]
    (hsA : ∀ (k : Nat) t, tA[k]? = some t → (footprint (applyPath s.k.M (tA.take k)) t).Subset D1)
    (hsB : ∀ (k : Nat) t, tB[k]? = some t → (footprint (applyPath s.k.M (tB.take k)) t).Subset D2)
    (hex : ∀ x, D1.executors x → ¬ D2.executors x)
    (hwA : ∀ t ∈ tA, ∀ c, D1.channels c → D2.channels c → Touches t c → IsWrite t)
    (hwB : ∀ t ∈ tB, ∀ c, D1.channels c → D2.channels c → Touches t c → ReadsOrWrites t)
    (ha : D1.executors a) (hb : D2.executors b)
    (hvA : ∀ p, ΛA.owned p → D1.channels p.channel) (hvB : ∀ p, ΛB.owned p → D2.channels p.channel) :
    let tB' := shiftReads (fun p => writesTo p tA) tB
    let s1 : DEMState W X U E C :=
      { s with k := ⟨applyPath s.k.M tA, s.k.J ++ [⟨s.k.η, creA, tA, none⟩], s.k.η⟩,
               right := setAt s.right creA rA' }
    let s12 : DEMState W X U E C :=
      { s1 with k := ⟨applyPath s1.k.M tB', s1.k.J ++ [⟨s.k.η, creB, tB', none⟩], s.k.η⟩,
                right := setAt s1.right creB rB' }
    let s2 : DEMState W X U E C :=
      { s with k := ⟨applyPath s.k.M tB, s.k.J ++ [⟨s.k.η, creB, tB, none⟩], s.k.η⟩,
               right := setAt s.right creB rB' }
    let s21 : DEMState W X U E C :=
      { s2 with k := ⟨applyPath s2.k.M tA, s2.k.J ++ [⟨s.k.η, creA, tA, none⟩], s.k.η⟩,
                right := setAt s2.right creA rA' }
    DEMStep ℓ M0 s (.commit creA wa xa na lwA) s1 ∧ DEMStep ℓ M0 s1 (.commit creB wb xb nb lwB) s12 ∧
      DEMStep ℓ M0 s (.commit creB wb xb nb lwB) s2 ∧ DEMStep ℓ M0 s2 (.commit creA wa xa na lwA) s21 ∧
      s12.k.M = s21.k.M ∧ s12.right = s21.right ∧ s12.issued = s21.issued ∧
      s12.forgotten = s21.forgotten ∧ s12.k.η = s21.k.η ∧
      (∀ cre rt, s12.right cre = some rt → ∀ p,
        arrivals s12.k.J rt.observedAt cre (identities M0 s12.k.J).channel p =
          arrivals s21.k.J rt.observedAt cre (identities M0 s21.k.J).channel p) ∧
      (∀ f, (identities M0 s12.k.J).channel f = (identities M0 s21.k.J).channel f ∨
        (∃ m, (identities M0 s12.k.J).channel f = some (.allocated s.k.η (s.k.J.length + 1) m) ∧
          (identities M0 s21.k.J).channel f = some (.allocated s.k.η (s.k.J.length + 2) m)) ∨
        (∃ m, (identities M0 s12.k.J).channel f = some (.allocated s.k.η (s.k.J.length + 2) m) ∧
          (identities M0 s21.k.J).channel f = some (.allocated s.k.η (s.k.J.length + 1) m))) ∧
      (∀ y, (identities M0 s12.k.J).executor y = (identities M0 s21.k.J).executor y ∨
        (∃ m, (identities M0 s12.k.J).executor y = some (.allocated s.k.η (s.k.J.length + 1) m) ∧
          (identities M0 s21.k.J).executor y = some (.allocated s.k.η (s.k.J.length + 2) m)) ∨
        (∃ m, (identities M0 s12.k.J).executor y = some (.allocated s.k.η (s.k.J.length + 2) m) ∧
          (identities M0 s21.k.J).executor y = some (.allocated s.k.η (s.k.J.length + 1) m))) := by
  intro tB' s1 s12 s2 s21
  have hRF := reachableFacts hv hs
  have hobsA : obsA ≤ s.k.J.length := (hRF.related.2 creA _ hA).1
  have hobsB : obsB ≤ s.k.J.length := (hRF.related.2 creB _ hB).1
  have hκ : ∀ e, allocIndex ((identities M0 s.k.J).channel e) ≤ s.k.J.length := fun _ => allocIndex_le
  obtain ⟨hxB', hxA', heq⟩ := writes_commute hRA.2.2.1 hRB.2.2.1 hsA hsB hex hwA hwB
  -- identities after one and after both records
  have hI1 : identities M0 s1.k.J = identitiesPath s.k.η (s.k.J.length + 1) 1 (identities M0 s.k.J) tA :=
    identities_append_single _ _
  have hI2 : identities M0 s2.k.J = identitiesPath s.k.η (s.k.J.length + 1) 1 (identities M0 s.k.J) tB :=
    identities_append_single _ _
  have hI12 : identities M0 s12.k.J = identitiesPath s.k.η (s.k.J.length + 2) 1
      (identitiesPath s.k.η (s.k.J.length + 1) 1 (identities M0 s.k.J) tA) tB := by
    show identities M0 (s1.k.J ++ [⟨s.k.η, creB, tB', none⟩]) = _
    rw [identities_append_single, hI1, identitiesPath_shiftReads]
    show identitiesPath s.k.η ((s.k.J ++ [(⟨s.k.η, creA, tA, none⟩ : Record U E C)]).length + 1) 1 _ tB = _
    simp only [List.length_append, List.length_singleton]
  have hI21 : identities M0 s21.k.J = identitiesPath s.k.η (s.k.J.length + 2) 1
      (identitiesPath s.k.η (s.k.J.length + 1) 1 (identities M0 s.k.J) tB) tA := by
    show identities M0 (s2.k.J ++ [⟨s.k.η, creA, tA, none⟩]) = _
    rw [identities_append_single, hI2]
    show identitiesPath s.k.η ((s.k.J ++ [(⟨s.k.η, creB, tB, none⟩ : Record U E C)]).length + 1) 1 _ tA = _
    simp only [List.length_append, List.length_singleton]
  -- the actors keep their identities across the other's record
  have hbI1 : (identities M0 s1.k.J).executor b = some creB := by
    rw [hI1, identitiesPath_executor_untouched (fun t ht hc => hex b (domain_of_createsOrEnds hsA ht hc) hb)]
    exact hbI
  have haI2 : (identities M0 s2.k.J).executor a = some creA := by
    rw [hI2, identitiesPath_executor_untouched (fun t ht hc => hex a ha (domain_of_createsOrEnds hsB ht hc))]
    exact haI
  -- A's arrivals before, and B's arrivals after the other's record, on their views
  have hArrB : ∀ p, ΛB.owned p →
      arrivals s.k.J obsB creB (identities M0 s.k.J).channel p + writesTo p.dual tA =
        arrivals s1.k.J obsB creB (identities M0 s1.k.J).channel p := by
    intro p hp
    have hpc : (identities M0 s1.k.J).channel p.channel = (identities M0 s.k.J).channel p.channel := by
      rw [hI1]
      exact identitiesPath_channel_untouched (fun t ht htf =>
        readsOrWrites_of_isWrite (hwA t ht _ (touches_of_mem hsA ht htf) (hvB p hp) htf))
    show _ = arrivals (s.k.J ++ [⟨s.k.η, creA, tA, none⟩]) obsB creB (identities M0 s1.k.J).channel p
    rw [arrivals_snoc _ _ _ _ _ _ (by rw [hpc]; exact Nat.max_le.2 ⟨hobsB, hκ _⟩), arrivals_congr hpc]
    simp [hne]
  have hArrA : ∀ p, ΛA.owned p →
      arrivals s.k.J obsA creA (identities M0 s.k.J).channel p + writesTo p.dual tB =
        arrivals s2.k.J obsA creA (identities M0 s2.k.J).channel p := by
    intro p hp
    have hpc : (identities M0 s2.k.J).channel p.channel = (identities M0 s.k.J).channel p.channel := by
      rw [hI2]
      exact identitiesPath_channel_untouched (fun t ht htf =>
        hwB t ht _ (hvA p hp) (touches_of_mem hsB ht htf) htf)
    show _ = arrivals (s.k.J ++ [⟨s.k.η, creB, tB, none⟩]) obsA creA (identities M0 s2.k.J).channel p
    rw [arrivals_snoc _ _ _ _ _ _ (by rw [hpc]; exact Nat.max_le.2 ⟨hobsA, hκ _⟩), arrivals_congr hpc]
    simp [Ne.symm hne]
  -- (1) A at `s`
  have step1 : DEMStep ℓ M0 s (.commit creA wa xa na lwA) s1 :=
    DEMStep.commit hA haI hlA hRA ⟨creA, hRA.2, haI, rfl, rfl⟩ hNA
  -- (2) B after A: its reads keep A's writes as remainder
  have step12 : DEMStep ℓ M0 s1 (.commit creB wb xb nb lwB) s12 := by
    have hB1 : s1.right creB = some ⟨wb, xb, nb, ΛB, obsB⟩ := by
      show setAt s.right creA rA' creB = _
      simp [setAt, Ne.symm hne, hB]
    obtain ⟨hW, -, -⟩ := realizeWith_after_writes (α := arrivals s.k.J obsB creB (identities M0 s.k.J).channel)
      hRA.2.2.1 ⟨hRB.1, hRB.2⟩ hsA hsB hex hwA hwB
    have hReal : Realize ℓ M0 s1.k b creB obsB lwB tB' ρB :=
      (realize_iff_with (k := s1.k) hlB.1.2 (fun p hp => hArrB p hp)).2 hW
    exact DEMStep.commit hB1 hbI1 hlB hReal ⟨creB, hW.2, hbI1, rfl, rfl⟩ hNB
  -- (3) B at `s`
  have step2 : DEMStep ℓ M0 s (.commit creB wb xb nb lwB) s2 :=
    DEMStep.commit hB hbI hlB hRB ⟨creB, hRB.2, hbI, rfl, rfl⟩ hNB
  -- (4) A after B: unchanged, since A reads nothing B writes
  have step21 : DEMStep ℓ M0 s2 (.commit creA wa xa na lwA) s21 := by
    have hA2 : s2.right creA = some ⟨wa, xa, na, ΛA, obsA⟩ := by
      show setAt s.right creB rB' creA = _
      simp [setAt, hne, hA]
    have hkA : ∀ t ∈ tA, KeepsShift (fun p => writesTo p tB) t :=
      keepsShift_writes (D1 := D2) (D2 := D1) hsB hsA
        (fun t ht c hc2 hc1 htc => readsOrWrites_of_isWrite (hwA t ht c hc1 hc2 htc))
    have hfix : shiftReads (fun p => writesTo p tB) tA = tA :=
      shiftReads_eq_self (fun t ht q u v hq => writesTo_zero_of_not_touches (fun t' ht' htq => by
        subst hq
        exact hwA _ ht q.channel (touches_of_mem hsA ht rfl) (touches_of_mem hsB ht' htq) rfl))
    have hWalk := realizationWalk_shift hRA.1 hkA
    rw [hfix] at hWalk
    have hWalk' : RealizationWalk a id (arrivals s2.k.J obsA creA (identities M0 s2.k.J).channel) lwA tA ρA :=
      realizationWalk_congr hlA.1.2 (fun p hp => by
        rw [← hArrA p hp]
        show _ + writesTo (renameEndpoint id p).dual tB = _
        cases p; rfl) hWalk
    have hEx : Execution ℓ s2.k.M a tA (applyPath s2.k.M tA) := ⟨hRA.2.1, hxA', rfl⟩
    exact DEMStep.commit hA2 haI2 hlA ⟨hWalk', hEx⟩ ⟨creA, hEx, haI2, rfl, rfl⟩ hNA
  refine ⟨step1, step12, step2, step21, heq, setAt_swap _ hne _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · -- arrivals
    intro cre rt hrt p
    have hobs : rt.observedAt ≤ s.k.J.length := by
      have hrt' : setAt (setAt s.right creA rA') creB rB' cre = some rt := hrt
      simp only [setAt] at hrt'
      by_cases h1 : cre = creB
      · rw [if_pos h1] at hrt'; rw [nextRight_observedAt hNB hrt']; exact hobsB
      · rw [if_neg h1] at hrt'
        by_cases h2 : cre = creA
        · rw [if_pos h2] at hrt'; rw [nextRight_observedAt hNA hrt']; exact hobsA
        · rw [if_neg h2] at hrt'; exact (hRF.related.2 cre rt hrt').1
    show arrivals ((s.k.J ++ [⟨s.k.η, creA, tA, none⟩]) ++ [⟨s.k.η, creB, tB', none⟩]) rt.observedAt cre
        (identities M0 s12.k.J).channel p =
      arrivals ((s.k.J ++ [⟨s.k.η, creB, tB, none⟩]) ++ [⟨s.k.η, creA, tA, none⟩]) rt.observedAt cre
        (identities M0 s21.k.J).channel p
    rw [hI12, hI21]
    have hincB : increment (⟨s.k.η, creB, tB', none⟩ : Record U E C) cre p =
        increment (⟨s.k.η, creB, tB, none⟩ : Record U E C) cre p := by
      simp only [increment]; rw [writesTo_shiftReads]
    rcases swap_channel (g := s.k.η) hκ hsA hsB hwA hwB p.channel with ⟨he, hle⟩ | ⟨⟨m, h1, h2⟩, hBn⟩ |
        ⟨⟨m, h1, h2⟩, hAn⟩
    · rw [arrivals_two_old (Nat.max_le.2 ⟨hobs, hle⟩), arrivals_two_old (by rw [← he]; exact Nat.max_le.2 ⟨hobs, hle⟩),
        arrivals_congr he, hincB, add_right_comm']
    · rw [arrivals_two_mid (by rw [h1]; exact Nat.max_eq_right (by simp [allocIndex]; omega)),
        arrivals_two_new (by rw [h2]; exact Nat.le_max_right _ _)]
      simp only [increment]
      split
      · rfl
      · rw [writesTo_shiftReads]; exact writesTo_zero_of_not_touches (fun t ht => hBn t ht)
    · rw [arrivals_two_new (by rw [h1]; exact Nat.le_max_right _ _),
        arrivals_two_mid (by rw [h2]; exact Nat.max_eq_right (by simp [allocIndex]; omega))]
      simp only [increment]
      split
      · rfl
      · exact (writesTo_zero_of_not_touches (p := p.dual) (fun t ht => hAn t ht)).symm
  · intro f
    rw [hI12, hI21]
    rcases swap_channel (g := s.k.η) hκ hsA hsB hwA hwB f with ⟨he, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl he
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · intro y
    rw [hI12, hI21]
    exact swap_executor hsA hsB hex y

end Entelia.Distributed
