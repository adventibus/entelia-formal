/-
  Entelia Engine — Indexer bottom layer: cache lookups at the head
  Source: `spec/engine.md` E2.5, E4.3.

  A plan looks up codes in the cache of the head version: it reads `head`, then `ver(b)` for the
  head `b`, then the trie paths from `b`'s cache root. The lookups of one plan describe one
  version, because the head is read once (`know` keeps the first value):
  - Snapshot (`lk_snapshot`): there is a state `s₁` of the history whose head is the head read,
    and every successful lookup is `BI` of `s₁`'s journal (the cache invariant at `s₁`).
  - Application (`lk_at`): if the state where a transaction applies has the head read (the
    commit's guard checks it), every successful lookup is `BI` of that state's journal.
  - Honest runs (`lk_honest`): on a quiet valid Store, `D + 3` rounds asking for the head, the
    head version and the paths give every lookup.
  Each lookup reads `D + 1` nodes; a plan of `n` lookups asks for at most `2 + n (D + 1)` keys
  per round.
-/

import Entelia.Engine.Index.Cache

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Index

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => Store Sid Auth WId UId
local notation "KM" => KernelModel Id Id (Bag Sid Auth) Sid Auth Nat

section Lookup
variable (F D : Nat)

/-- The head as known, its version record and cache root. -/
def headRoot (g : St) : Option (Id × Nat × VerRec Sid Auth × NodeId) :=
  match headOf (g .head) with
  | none => none
  | some (b, η) =>
    match verOf (g (.ver b)) with
    | none => none
    | some r =>
      match r.idx with
      | none => none
      | some z => some (b, η, r, z)

/-- Lookup of code `c` in the head version's cache, as known. -/
def lk (g : St) (c : Nat) : Option (Option (List Nat)) :=
  match headRoot g with
  | none => none
  | some (_, _, _, z) => tget F (nget g) D z c

/-- The keys the lookups of codes `cs` need, as known so far. -/
def lkNeed (cs : List Nat) (g : St) : List Key :=
  .head :: (match headOf (g .head) with
    | none => []
    | some (b, _) => [.ver b]) ++
  (match headRoot g with
    | none => []
    | some (_, _, _, z) => cs.flatMap fun c => (tpath F (nget g) D z c).map .node)

theorem tpath_length : ∀ (g : NG Sid Auth) n z c, (tpath F g n z c).length ≤ n + 1
  | g, 0, z, c => by simp [tpath]
  | g, n + 1, z, c => by
    simp only [tpath, List.length_cons]
    split
    · split
      · rename_i z' _
        have := tpath_length g n z' (c / F); omega
      · simp
    · simp

/-- The lookups of `n` codes ask for at most `2 + n (D + 1)` keys. -/
theorem lkNeed_length (cs : List Nat) (g : St) : (lkNeed F D cs g).length ≤ 2 + cs.length * (D + 1) := by
  simp only [lkNeed, List.cons_append, List.length_cons, List.length_append]
  have h1 : (match headOf (g .head) with
      | none => ([] : List Key)
      | some (b, _) => [.ver b]).length ≤ 1 := by split <;> simp
  have h2 : (match headRoot g with
      | none => ([] : List Key)
      | some (_, _, _, z) => cs.flatMap fun c => (tpath F (nget g) D z c).map .node).length ≤
        cs.length * (D + 1) := by
    split
    · simp
    · rename_i z _
      clear h1
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          Nat.succ_mul]
        have := tpath_length F (nget g) D z c
        omega
  omega

/-! ## Snapshot and application -/

section Sound
variable (BI : List (PRec Sid Auth) → Nat → Option (List Nat))

theorem headRoot_some {g : St} {b : Id} {η : Nat} {r : VerRec Sid Auth} {z : NodeId}
    (h : headRoot g = some (b, η, r, z)) :
    headOf (g .head) = some (b, η) ∧ verOf (g (.ver b)) = some r ∧ r.idx = some z := by
  unfold headRoot at h
  split at h
  · cases h
  · rename_i b' η' hb
    split at h
    · cases h
    · rename_i r' hr
      split at h
      · cases h
      · rename_i z' hz
        cases h
        exact ⟨hb, hr, hz⟩

theorem headOf_some {v : Option (Val Sid Auth WId UId)} {b : Id} {η : Nat} (h : headOf v = some (b, η)) :
    v = some (.head b η) := by
  unfold headOf at h; split at h
  · cases h; rfl
  · cases h

theorem verOf_some {v : Option (Val Sid Auth WId UId)} {r : VerRec Sid Auth} (h : verOf v = some r) :
    v = some (.ver r) := by
  unfold verOf at h; split at h
  · cases h; rfl
  · cases h

/-- A chain ends with its version. -/
theorem chain_getLast {s : St} : ∀ f v l, chain s f v = some l → ∀ {r}, verOf (s (.ver v)) = some r →
    l.getLast? = some (v, r)
  | 0, _, _, h, _, _ => by cases h
  | f + 1, v, l, h, r, hr => by
    simp only [chain, hr] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h; simp
        · cases h

/-- The head's chain ends with the head version. -/
theorem headChain_last {s : St} {b : Id} {η η' : Nat} {l : List (Id × VerRec Sid Auth)}
    (hl : headChain s = some (η', l)) (hb : headOf (s .head) = some (b, η)) :
    η' = η ∧ ∃ r, verOf (s (.ver b)) = some r ∧ l.getLast? = some (b, r) := by
  unfold headChain at hl
  rw [hb] at hl
  simp only at hl
  split at hl
  · cases hl
  · rename_i r hr
    cases hc : chain s (r.depth + 1) b with
    | none => rw [hc] at hl; cases hl
    | some l' =>
      rw [hc] at hl; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨rfl, r, hr, ?_⟩
      exact chain_getLast _ b _ hc hr

/-- At a valid state with the cache invariant, a lookup of a code in range through any part of
    the history that has the state's head gives `BI` of the state's journal. -/
theorem lk_at {K : KM} {S : Store Sid Auth WId UId → Prop} (hS : Hist K (CacheOK (WId := WId) (UId := UId) F D BI) S) {rs : List St} (hr : ReadFrom S rs) {s : St}
    (hs : S s) (hh : headOf (s .head) = headOf (know rs .head)) {c : Nat} (hc : c < F ^ D)
    {x : Option (List Nat)} (hx : lk F D (know rs) c = some x) :
    ∃ η l, headChain s = some (η, l) ∧ x = BI (chainRecs l) c := by
  have hv := (hS.1 s hs)
  obtain ⟨⟨k, hk⟩, -, -, hcache⟩ := hv
  unfold lk at hx
  split at hx
  · cases hx
  · rename_i b η r z hroot
    obtain ⟨hb, hrv, hz⟩ := headRoot_some hroot
    rw [← hh] at hb
    have hhc : ∃ q, headChain s = some q := by
      unfold decode at hk
      cases h : headChain s with
      | none => rw [h] at hk; cases hk
      | some q => exact ⟨q, rfl⟩
    obtain ⟨⟨η', l⟩, hl⟩ := hhc
    obtain ⟨-, rs', hrs', hlast⟩ := headChain_last hl hb
    -- the head version as read is the head version of `s`
    have hreq : r = rs' := by
      have h1 := verOf_some hrv
      have h2 := verOf_some hrs'
      have := know_agree hS hr hs (k := .ver b) rfl h1 h2
      cases this; rfl
    subst hreq
    have hlen : 0 < l.length := by
      cases l with
      | nil => cases hlast
      | cons _ _ => simp
    obtain ⟨z', hz', hrep⟩ := hcache η' l hl (l.length - 1) (by omega)
    have hl1 : l[l.length - 1]'(by omega) = (b, r) := by
      rw [List.getLast?_eq_getElem?] at hlast
      rw [List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    rw [hl1] at hz'
    simp only at hz'
    rw [hz] at hz'; cases hz'
    rw [show l.length - 1 + 1 = l.length by omega, List.take_length] at hrep
    refine ⟨η', l, hl, ?_⟩
    have hy := hrep c hc
    exact (tget_agree F (fun z n n' h1 h2 => by
      simp only [nget] at h1 h2
      split at h1
      · rename_i v1 hv1
        split at h2
        · rename_i v2 hv2
          cases h1; cases h2
          have := know_agree hS hr hs (k := .node z) rfl hv1 hv2
          cases this; rfl
        · cases h2
      · cases h1) D z c x _ hx hy)

/-- Snapshot: the lookups of a plan describe one state of the history, the one the head was read
    from. -/
theorem lk_snapshot {K : KM} {S : Store Sid Auth WId UId → Prop} (hS : Hist K (CacheOK (WId := WId) (UId := UId) F D BI) S) {rs : List St} (hr : ReadFrom S rs)
    {b : Id} {η : Nat} (hb : headOf (know rs .head) = some (b, η)) :
    ∃ s₁, S s₁ ∧ headOf (s₁ .head) = some (b, η) ∧ ∃ η' l, headChain s₁ = some (η', l) ∧
      ∀ c x, c < F ^ D → lk F D (know rs) c = some x → x = BI (chainRecs l) c := by
  obtain ⟨s₁, hs₁, h₁⟩ := know_from hr .head _ (headOf_some hb)
  have hh : headOf (s₁ .head) = headOf (know rs .head) := by rw [h₁, headOf_some hb]
  have hv := hS.1 s₁ hs₁
  obtain ⟨⟨k, hk⟩, -, -, -⟩ := hv
  have hhc : ∃ q, headChain s₁ = some q := by
    unfold decode at hk
    cases h : headChain s₁ with
    | none => rw [h] at hk; cases hk
    | some q => exact ⟨q, rfl⟩
  obtain ⟨⟨η', l⟩, hl⟩ := hhc
  refine ⟨s₁, hs₁, by rw [hh, hb], η', l, hl, fun c x hc hx => ?_⟩
  obtain ⟨η'', l', hl', hxe⟩ := lk_at F D BI hS hr hs₁ hh hc hx
  rw [hl] at hl'; cases hl'; exact hxe

end Sound

/-! ## Honest runs -/

section Honest
variable (s : Store Sid Auth WId UId) (need : Store Sid Auth WId UId → List Key)
  (BI : List (PRec Sid Auth) → Nat → Option (List Nat))

/-- On a quiet valid Store with the cache invariant, a plan that asks in every round for at
    least what the lookups need finds, after `j₀ + D + 3` rounds, every lookup of a code in
    range: `BI` of the Store's journal. -/
theorem lk_honest {K : KM} (hv : SValid K (CacheOK (WId := WId) (UId := UId) F D BI) s) (cs : List Nat)
    (hneed : ∀ g, ∀ k ∈ lkNeed F D cs g, k ∈ need g) {c : Nat} (hc : c ∈ cs) (hcD : c < F ^ D)
    {j : Nat} (hj : D + 3 ≤ j) :
    ∃ η l, headChain s = some (η, l) ∧ lk F D (know (honest s need j)) c = some (BI (chainRecs l) c) := by
  obtain ⟨⟨k, hk⟩, -, -, hcache⟩ := hv
  have hhc : ∃ q, headChain s = some q := by
    unfold decode at hk
    cases h : headChain s with
    | none => rw [h] at hk; cases hk
    | some q => exact ⟨q, rfl⟩
  obtain ⟨⟨η, l⟩, hl⟩ := hhc
  -- the head and its version
  obtain ⟨b, ηb, hb⟩ : ∃ b ηb, headOf (s .head) = some (b, ηb) := by
    unfold headChain at hl
    cases h : headOf (s .head) with
    | none => rw [h] at hl; cases hl
    | some p => exact ⟨p.1, p.2, rfl⟩
  obtain ⟨-, r, hrv, hlast⟩ := headChain_last hl hb
  have hlen : 0 < l.length := by
    cases l with
    | nil => cases hlast
    | cons _ _ => simp
  obtain ⟨z, hz, hrep⟩ := hcache η l hl (l.length - 1) (by omega)
  have hl1 : l[l.length - 1]'(by omega) = (b, r) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  rw [hl1] at hz; simp only at hz
  rw [show l.length - 1 + 1 = l.length by omega, List.take_length] at hrep
  -- round 0 asks for the head; round 1 for the head version
  have hH : ∀ j', 1 ≤ j' → know (honest s need j') .head = s .head := by
    intro j' hj'
    have := honest_has s need (i := 0) (show 0 < j' by omega)
      (hneed _ _ (by simp [lkNeed])) (headOf_some hb)
    rw [this, headOf_some hb]
  have hV : ∀ j', 2 ≤ j' → know (honest s need j') (.ver b) = s (.ver b) := by
    intro j' hj'
    have hask : Key.ver b ∈ need (know (honest s need 1)) := by
      apply hneed; simp only [lkNeed, hH 1 (Nat.le_refl _), hb]; simp
    rw [honest_has s need (i := 1) (show 1 < j' by omega) hask (verOf_some hrv), verOf_some hrv]
  have hR : ∀ j', 2 ≤ j' → headRoot (know (honest s need j')) = some (b, ηb, r, z) := by
    intro j' hj'
    simp only [headRoot, hH j' (by omega), hb, hV j' hj', hrv, hz]
  -- the path, from round 2 on
  have hy := hrep c hcD
  have hpath := honest_tget s need F D z c _ 2 hy (fun j' hj' z' hz' => by
    apply hneed
    simp only [lkNeed, hR j' hj', List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.mem_map]
    exact .inr (.inr ⟨c, hc, z', hz', rfl⟩)) j (by omega)
  refine ⟨η, l, hl, ?_⟩
  simp only [lk, hR j (by omega)]
  exact hpath

end Honest

end Lookup

end Entelia.Engine.Index
