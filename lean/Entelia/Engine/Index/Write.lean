/-
  Entelia Engine — Indexer bottom layer: cache writes of a commit
  Source: `spec/engine.md` E2.5 (incremental updates), E4.4 (`txCommit` writes the nodes
  `(v', i)`).

  A plan computes its cache updates from what it read (`tputs` over the known nodes); the
  commit writes the resulting nodes. This file connects the two to the Store:
  - after the commit, the Store's nodes are the overlay of the written nodes (`nget_txCommit`);
  - Soundness (`tputs_plan`): if the plan's batch succeeded on its reads, the reads agree with
    the Store where both have nodes, the Store's trie represents `m`, and the written indices
    are fresh in the Store (the commit's guard), then the same batch on the Store gives the same
    nodes, and the new root represents `m` with the updates applied;
  - Completeness (`tputs_known`): if the reads hold the Store's nodes on the paths of the
    updated codes, the plan's batch equals the Store's batch.
-/

import Entelia.Engine.Index.Lookup

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Index

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-! ## The Store after a commit -/

theorem update_append_skip (s : Store Sid Auth WId UId) (A B : List (Key × Option (Val Sid Auth WId UId)))
    {k : Key} (h : ∀ kv ∈ A, kv.1 ≠ k) : update s (A ++ B) k = update s B k := by
  induction A with
  | nil => rfl
  | cons kv A ih =>
    obtain ⟨k', v⟩ := kv
    simp only [List.cons_append, update]
    rw [if_neg (fun he => h _ (List.mem_cons_self ..) he.symm)]
    exact ih (fun kv hkv => h kv (List.mem_cons_of_mem _ hkv))

/-- After a commit, the Store's nodes are the overlay of the plan's cache nodes. -/
theorem nget_txCommit (s : Store Sid Auth WId UId) (o : Origin WId UId) (v' : Id) (P : Plan Sid Auth)
    (h : (txCommit o v' P).applies s = true) :
    nget ((txCommit o v' P).apply s) = ovl (nget s) v' P.idxW := by
  rw [apply_of_applies h]
  funext z
  simp only [nget, ovl]
  rw [show update s (txCommit o v' P).W (.node z) =
      update s (P.idxW.map fun e => (Key.node (v', e.1), some (Val.node e.2))) (.node z) from ?_]
  · rw [update_nodes]
    by_cases hv : z.1 = v'
    · simp only [hv, ite_true]; cases lkup z.2 P.idxW <;> simp
    · simp only [hv, ite_false]
  · simp only [txCommit]
    apply update_append_skip
    intro kv hkv
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at hkv
    rcases hkv with (((rfl | rfl | rfl | h) | h) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    · simp
    · simp
    · simp
    · cases h
    · cases o <;> simp [originW] at h
      subst h; simp
    · simp
    · simp

/-! ## The plan's batch and the Store's batch -/

section Batch
variable (F D : Nat)

/-- A batch that succeeded on the plan's getter succeeds on the Store's with the same result,
    wherever the Store has the path. -/
theorem tput_congr' {g g' : NG Sid Auth} (v' : Id) (hag : NAgree g g') :
    ∀ n z c val i p, tget F g' n z c ≠ none → tput F g v' n z c val i = some p →
      tput F g' v' n z c val i = some p
  | 0, z, c, val, i, p, _, h => h
  | n + 1, z, c, val, i, p, hy, h => by
    simp only [tput] at h
    split at h
    · rename_i cs hz
      split at h
      · rename_i z' hc
        split at h
        · rename_i ws r hp
          simp only [tget] at hy
          split at hy
          · rename_i cs' hz'
            cases hag _ _ _ hz hz'
            rw [hc] at hy
            simp only [tput, hz', hc, tput_congr' v' hag n z' (c / F) val i _ hy hp]
            exact h
          · exact absurd rfl hy
        · cases h
      · cases h
    · cases h

theorem ovl_agree {g g' : NG Sid Auth} (hag : NAgree g g') (v' : Id) (ws : List (Nat × Node Sid Auth)) :
    NAgree (ovl g v' ws) (ovl g' v' ws) := by
  intro z n n' h1 h2
  simp only [ovl] at h1 h2
  split at h1
  · rename_i hv
    rw [if_pos hv] at h2
    split at h1
    · rename_i m hm
      rw [hm] at h2; cases h1; cases h2; rfl
    · rename_i hm
      rw [hm] at h2; exact hag _ _ _ h1 h2
  · rename_i hv
    rw [if_neg hv] at h2; exact hag _ _ _ h1 h2

/-- Soundness of a plan's cache writes: a batch computed on the reads is the Store's batch, and
    its root represents the updated map, when its indices are fresh in the Store. -/
theorem tputs_plan (v' : Id) : ∀ (us : List (Nat × Option (List Nat))) (g g' : NG Sid Auth) r i m ws r',
    NAgree g g' → TrieRep F D g' r m → (∀ u ∈ us, u.1 < F ^ D) →
    tputs F D g v' r us i = some (ws, r') → (∀ e ∈ ws, g' (v', e.1) = none) →
    tputs F D g' v' r us i = some (ws, r') ∧ TrieRep F D (ovl g' v' ws) r' (updM m us)
  | [], g, g', r, i, m, ws, r', _, hrep, _, h, _ => by
    simp only [tputs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    rw [ovl_nil]; exact hrep
  | (c, val) :: us, g, g', r, i, m, ws, r', hag, hrep, hus, h, hf => by
    have hc : c < F ^ D := hus _ (List.mem_cons_self ..)
    simp only [tputs] at h
    split at h
    · rename_i ws₁ r₁ hp
      split at h
      · rename_i ws₂ r₂ hq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hy : tget F g' D r c ≠ none := by rw [hrep c hc]; exact fun h => by cases h
        have hp' := tput_congr' F v' hag D r c val i _ hy hp
        obtain ⟨-, hws⟩ := tput_shape F g' v' D r c val i ws₁ r₁ hp'
        have hf₁ : ∀ j ∈ ws₁.map Prod.fst, g' (v', j) = none := by
          intro j hj
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
          exact hf e (List.mem_append_right _ he)
        have hext := ovl_ext g' v' ws₁ hf₁
        have hnd : (ws₁.map Prod.fst).Nodup := by
          rw [hws]
          exact shift_nodup i _
        have hhas : ∀ e ∈ ws₁, ovl g' v' ws₁ (v', e.1) = some e.2 := by
          intro e he
          exact ovl_hit _ _ (lookup_of_mem_nodup hnd he)
        have hrep₁ : TrieRep F D (ovl g' v' ws₁) r₁ (fun c' => if c' = c then val else m c') := by
          intro c' hc'
          by_cases he : c' = c
          · subst he
            have hv : (fun c'' => if c'' = c' then val else m c'') c' = val := if_pos rfl
            rw [hv]
            exact tget_put_same F g' v' D r c' val i ws₁ r₁ hp' _ hhas
          · have hv : (fun c'' => if c'' = c then val else m c'') c' = m c' := if_neg he
            rw [hv]
            exact tget_put_other F g' v' D r c val i ws₁ r₁ hp' _ hext hhas c' (m c')
              (diff_of_ne F D c' c hc' hc he) (hrep c' hc')
        have hf₂ : ∀ e ∈ ws₂, ovl g' v' ws₁ (v', e.1) = none := by
          intro e he
          have hi := tputs_idx F D v' us _ r₁ (i + D + 1) ws₂ r₂ hq e he
          have hnot : e.1 ∉ ws₁.map Prod.fst := by rw [hws, mem_range_shift]; intro hh; generalize us.length * (D + 1) = P at *; omega
          rw [ovl_miss _ _ (lookup_none_of_not_mem hnot)]
          exact hf e (List.mem_append_left _ he)
        obtain ⟨hq', hrep₂⟩ := tputs_plan v' us (ovl g v' ws₁) (ovl g' v' ws₁) r₁ (i + D + 1) _ ws₂ r₂
          (ovl_agree hag v' ws₁) hrep₁ (fun u hu => hus u (List.mem_cons_of_mem _ hu)) hq hf₂
        refine ⟨by simp only [tputs, hp', hq'], ?_⟩
        rw [← ovl_ovl]; exact hrep₂
      · cases h
    · cases h

/-- Where `G` keeps `g`'s nodes, a complete walk of `g` is a walk of `G`. -/
theorem tpath_old {g G : NG Sid Auth} (hkeep : ∀ z', g z' ≠ none → G z' = g z') :
    ∀ n z c, tget F g n z c ≠ none → tpath F G n z c = tpath F g n z c
  | 0, z, c, _ => rfl
  | n + 1, z, c, h => by
    simp only [tget] at h
    split at h
    · rename_i cs hz
      have hGz : G z = some (.inner cs) := by rw [hkeep z (by rw [hz]; exact fun h => by cases h), hz]
      simp only [tpath, hz, hGz]
      split at h
      · rename_i z' hc
        try rw [hc]
        try simp only
        rw [tpath_old hkeep n z' (c / F) h]
      · exact absurd rfl h
    · exact absurd rfl h

/-- After an update, the walk of any code with a complete old walk visits new nodes or nodes the
    old walk visited. -/
theorem tpath_put {g G : NG Sid Auth} (v' : Id) :
    ∀ n z c val i ws r, tput F g v' n z c val i = some (ws, r) → (∀ e ∈ ws, G (v', e.1) = some e.2) →
      (∀ z', g z' ≠ none → G z' = g z') →
      ∀ c', tget F g n z c' ≠ none →
      ∀ y ∈ tpath F G n r c', (y.1 = v' ∧ y.2 ∈ ws.map Prod.fst) ∨ y ∈ tpath F g n z c'
  | 0, z, c, val, i, ws, r, h, hG', _, c', _, y, hy => by
    simp only [tput, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [tpath, List.mem_singleton] at hy
    subst hy; exact .inl ⟨rfl, by simp⟩
  | n + 1, z, c, val, i, ws, r, h, hG', hkeep, c', hc', y, hy => by
    simp only [tput] at h
    split at h
    · rename_i cs hz
      split at h
      · rename_i z' hc
        split at h
        · rename_i ws₁ r₁ hp
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hroot := hG' _ (List.mem_cons_self ..)
          simp only at hroot
          simp only [tget, hz] at hc'
          simp only [tpath, hroot, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact .inl ⟨rfl, by simp⟩
          · have hlt : c % F < cs.length := by
              rcases Nat.lt_or_ge (c % F) cs.length with h | h
              · exact h
              · rw [List.getElem?_eq_none h] at hc; cases hc
            by_cases hd : c' % F = c % F
            · rw [hd, List.getElem?_set_self hlt] at hy
              rw [hd, hc] at hc'
              simp only at hy hc'
              rcases tpath_put v' n z' (c / F) val i ws₁ r₁ hp
                (fun e he => hG' e (List.mem_cons_of_mem _ he)) hkeep (c' / F) hc' y hy with h1 | h1
              · exact .inl ⟨h1.1, List.mem_cons_of_mem _ h1.2⟩
              · refine .inr ?_
                simp only [tpath, hz, List.mem_cons]
                rw [hd, hc]; exact .inr h1
            · rw [List.getElem?_set_ne (Ne.symm hd)] at hy
              refine .inr ?_
              simp only [tpath, hz, List.mem_cons]
              refine .inr ?_
              split at hc'
              · rename_i z'' hz''
                try rw [hz''] at hy
                try simp only at hy
                rwa [tpath_old F hkeep n z'' (c' / F) hc'] at hy
              · exact absurd rfl hc'
        · cases h
      · cases h
    · cases h

/-- A single update on the plan's getter equals the Store's when the plan holds the Store's
    nodes on the walk. -/
theorem tput_path {g g' : NG Sid Auth} (v' : Id) :
    ∀ n z c val i, tget F g' n z c ≠ none → (∀ y ∈ tpath F g' n z c, g y = g' y) →
      tput F g v' n z c val i = tput F g' v' n z c val i
  | 0, z, c, val, i, _, _ => rfl
  | n + 1, z, c, val, i, hy, hp => by
    simp only [tget] at hy
    split at hy
    · rename_i cs hz
      have hgz : g z = some (.inner cs) := by rw [hp z (by simp [tpath]), hz]
      split at hy
      · rename_i z' hc
        simp only [tput, hz, hgz, hc]
        rw [tput_path v' n z' (c / F) val i hy (fun y hy' => hp y (by
          simp only [tpath, hz, hc, List.mem_cons]; exact .inr hy'))]
      · exact absurd rfl hy
    · exact absurd rfl hy

/-- Completeness of a plan's cache writes: when the plan holds the Store's nodes on the walks of
    the updated codes, its batch is the Store's batch. -/
theorem tputs_known (v' : Id) : ∀ (us : List (Nat × Option (List Nat))) (g g' : NG Sid Auth) r i m,
    TrieRep F D g' r m → (∀ u ∈ us, u.1 < F ^ D) →
    (∀ j, i ≤ j → j < i + us.length * (D + 1) → g' (v', j) = none) →
    (∀ u ∈ us, ∀ y ∈ tpath F g' D r u.1, g y = g' y) →
    tputs F D g v' r us i = tputs F D g' v' r us i
  | [], g, g', r, i, m, _, _, _, _ => rfl
  | (c, val) :: us, g, g', r, i, m, hrep, hus, hf, hpath => by
    have hc : c < F ^ D := hus _ (List.mem_cons_self ..)
    have hy : tget F g' D r c ≠ none := by rw [hrep c hc]; exact fun h => by cases h
    have heq := tput_path F v' D r c val i hy (hpath _ (List.mem_cons_self ..))
    obtain ⟨ws₁, r₁, hp'⟩ := tput_some F g' v' D r c val i _ (hrep c hc)
    obtain ⟨-, hws⟩ := tput_shape F g' v' D r c val i ws₁ r₁ hp'
    have hf₁ : ∀ j ∈ ws₁.map Prod.fst, g' (v', j) = none := by
      intro j hj; rw [hws, mem_range_shift] at hj
      exact hf j hj.1 (by simp only [List.length_cons, Nat.succ_mul]; generalize us.length * (D + 1) = P at *; omega)
    have hext := ovl_ext g' v' ws₁ hf₁
    have hnd : (ws₁.map Prod.fst).Nodup := by
      rw [hws]
      exact shift_nodup i _
    have hhas : ∀ e ∈ ws₁, ovl g' v' ws₁ (v', e.1) = some e.2 := by
      intro e he
      exact ovl_hit _ _ (lookup_of_mem_nodup hnd he)
    have hrep₁ : TrieRep F D (ovl g' v' ws₁) r₁ (fun c' => if c' = c then val else m c') := by
      intro c' hc'
      by_cases he : c' = c
      · subst he
        have hv : (fun c'' => if c'' = c' then val else m c'') c' = val := if_pos rfl
        rw [hv]
        exact tget_put_same F g' v' D r c' val i ws₁ r₁ hp' _ hhas
      · have hv : (fun c'' => if c'' = c then val else m c'') c' = m c' := if_neg he
        rw [hv]
        exact tget_put_other F g' v' D r c val i ws₁ r₁ hp' _ hext hhas c' (m c')
          (diff_of_ne F D c' c hc' hc he) (hrep c' hc')
    have hf₂ : ∀ j, i + D + 1 ≤ j → j < i + D + 1 + us.length * (D + 1) →
        ovl g' v' ws₁ (v', j) = none := by
      intro j h1 h2
      have hnot : j ∉ ws₁.map Prod.fst := by rw [hws, mem_range_shift]; intro hh; generalize us.length * (D + 1) = P at *; omega
      rw [ovl_miss _ _ (lookup_none_of_not_mem hnot)]
      exact hf j (by generalize us.length * (D + 1) = P at *; omega) (by simp only [List.length_cons, Nat.succ_mul]; generalize us.length * (D + 1) = P at *; omega)
    have hkeep : ∀ z', g' z' ≠ none → ovl g' v' ws₁ z' = g' z' := by
      intro z' hz'
      obtain ⟨n', hn'⟩ := Option.ne_none_iff_exists'.mp hz'
      rw [hext z' n' hn', hn']
    have hpath₁ : ∀ u ∈ us, ∀ y ∈ tpath F (ovl g' v' ws₁) D r₁ u.1, ovl g v' ws₁ y = ovl g' v' ws₁ y := by
      intro u hu y hy
      have hcu : u.1 < F ^ D := hus u (List.mem_cons_of_mem _ hu)
      rcases tpath_put F v' D r c val i ws₁ r₁ hp' hhas hkeep u.1
          (by rw [hrep u.1 hcu]; exact fun h => by cases h) y hy with ⟨h1, h2⟩ | h1
      · obtain ⟨y1, y2⟩ := y
        simp only at h1 h2; subst h1
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
        rw [ovl_hit _ _ (lookup_of_mem_nodup hnd he), ovl_hit _ _ (lookup_of_mem_nodup hnd he)]
      · simp only [ovl]
        split
        · split
          · rfl
          · exact hpath u (List.mem_cons_of_mem _ hu) y h1
        · exact hpath u (List.mem_cons_of_mem _ hu) y h1
    have ih := tputs_known v' us (ovl g v' ws₁) (ovl g' v' ws₁) r₁ (i + D + 1) _ hrep₁
      (fun u hu => hus u (List.mem_cons_of_mem _ hu)) hf₂ hpath₁
    simp only [tputs, heq, hp', ih]

end Batch

end Entelia.Engine.Index
