/-
  Entelia Engine — Indexer bottom layer: the cache invariant
  Source: `spec/engine.md` E2.4 (invariant 4), E2.5, E4.3 (`CacheFrame`).

  The Indexer's cache invariant, for a reference index `BI` of physical journals:

      CacheOK s  ⟺  every version on the head's chain has a cache root, and its trie represents
                    BI of the physical journal up to that version.

  `BI` is the mathematical reference (it may be computed by replaying the journal); the runtime
  never computes it, it only looks up and updates the trie. This file proves what holds for every
  `BI`:
  - the invariant reads only the head, the chain's versions and tree nodes, and survives any
    extension of the nodes (`cacheOK_keep`), a move of the head to an ancestor
    (`cacheOK_prefix`), and a new head version whose trie is right (`cacheOK_extend`);
  - it survives every auxiliary transaction of the Engine (`cacheFrame`): they write no head,
    no tree node, and delete only versions off the head's chain.
-/

import Entelia.Engine.Index.Trie
import Entelia.Engine.Valid

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Index

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => Store Sid Auth WId UId
local notation "KM" => KernelModel Id Id (Bag Sid Auth) Sid Auth Nat

section Cache
variable (F D : Nat) (BI : List (PRec Sid Auth) → Nat → Option (List Nat))

/-- The cache invariant. -/
def CacheOK (s : St) : Prop :=
  ∀ η l, headChain s = some (η, l) → ∀ j (h : j < l.length),
    ∃ z, (l[j]'h).2.idx = some z ∧ TrieRep F D (nget s) z (BI (chainRecs (l.take (j + 1))))

/-- The invariant survives a change that keeps the head chain's versions, moves the head to an
    ancestor (a prefix of the chain), and only adds nodes. -/
theorem cacheOK_prefix {s s' : St} (h : CacheOK F D BI s) {η : Nat} {l : List (Id × VerRec Sid Auth)}
    (hl : headChain s = some (η, l)) (hn : NExt (nget s) (nget s')) (k : Nat)
    (hl' : ∀ η' l', headChain s' = some (η', l') → l' = l.take k) : CacheOK F D BI s' := by
  intro η' l' h' j hj
  have he := hl' η' l' h'
  subst he
  have hj' : j < l.length := by simp at hj; omega
  obtain ⟨z, hz, hrep⟩ := h η l hl j hj'
  refine ⟨z, by simpa [List.getElem_take] using hz, ?_⟩
  rw [List.take_take, Nat.min_eq_left (by simp at hj; omega)]
  exact hrep.mono hn

/-- The invariant survives a change that keeps the head and the chain's versions and only adds
    nodes. -/
theorem cacheOK_keep {s s' : St} (h : CacheOK F D BI s) (hh : s' .head = s .head)
    (hver : ∀ η l, headChain s = some (η, l) → ∀ e ∈ l, s' (.ver e.1) = s (.ver e.1))
    (hn : NExt (nget s) (nget s')) (hd : ∃ k, headChain s = some k) : CacheOK F D BI s' := by
  obtain ⟨⟨η, l⟩, hl⟩ := hd
  refine cacheOK_prefix F D BI h hl hn l.length (fun η' l' h' => ?_)
  rw [headChain_keep hl hh (hver η l hl)] at h'
  cases h'; simp

/-- The invariant survives a commit: a new head version `e` on top of the old head chain, whose
    trie represents `BI` of the extended journal, with only nodes added. -/
theorem cacheOK_extend {s s' : St} (h : CacheOK F D BI s) {η η' : Nat}
    {l : List (Id × VerRec Sid Auth)} {e : Id × VerRec Sid Auth}
    (hl : headChain s = some (η, l)) (hl' : headChain s' = some (η', l ++ [e]))
    (hn : NExt (nget s) (nget s')) {z : NodeId} (hz : e.2.idx = some z)
    (hrep : TrieRep F D (nget s') z (BI (chainRecs (l ++ [e])))) : CacheOK F D BI s' := by
  intro η₁ l₁ h₁ j hj
  rw [hl'] at h₁; cases h₁
  by_cases hjl : j < l.length
  · obtain ⟨z', hz', hrep'⟩ := h η l hl j hjl
    refine ⟨z', by rw [List.getElem_append_left hjl]; exact hz', ?_⟩
    rw [List.take_append_of_le_length (by omega)]
    exact hrep'.mono hn
  · have hj' : j = l.length := by simp at hj; omega
    subst hj'
    refine ⟨z, by simpa using hz, ?_⟩
    rw [show l.length + 1 = (l ++ [e]).length by simp, List.take_length]
    exact hrep

/-! ## Auxiliary transactions -/

/-- Keys the invariant reads: the head, versions, tree nodes. -/
def structKey : Key → Bool
  | .head | .ver _ | .node _ => true
  | _ => false

theorem update_struct {s : St} {W : List (Key × Option (Val Sid Auth WId UId))}
    (hW : ∀ kv ∈ W, structKey kv.1 = false) {k : Key} (hk : structKey k = true) :
    update s W k = s k :=
  update_not_mem fun v hv => by have := hW _ hv; simp only at this; rw [hk] at this; cases this

/-- Collecting a version leaves the head chain: it is not an ancestor of the head. -/
theorem colVer_off {s : St} (hP : PosOK s) {v hv : Id} {η : Nat} {r : VerRec Sid Auth}
    {p : Option Id} {rcs : List (Id × Nat)}
    (happ : (txColVer (WId := WId) (UId := UId) v hv η r p rcs).applies s = true) :
    ∀ η' l, headChain s = some (η', l) → ∀ e ∈ l, e.1 ≠ v := by
  simp only [txColVer, Txn.applies, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at happ
  have hR : ∀ k ∈ ([.head, .ver v, .pos r.depth, .ver hv] ++ rcs.map (fun oc => Key.rc oc.1)),
      restrict s ([.head, .ver v, .pos r.depth, .ver hv] ++ rcs.map (fun oc => Key.rc oc.1)) k = s k :=
    fun k hk => by simp only [restrict]; exact if_pos hk
  have hhead : headOf (s .head) = some (hv, η) := by
    have := happ.1.1.1.1.1; rwa [hR _ (by simp)] at this
  have hvr : (verOf (s (.ver v))).map (fun r' => (r'.depth, r'.objs)) = some (r.depth, r.objs) := by
    have := happ.1.1.1.1.2; rwa [hR _ (by simp)] at this
  have hpos : ptrOf (s (.pos r.depth)) = p := by
    have := happ.1.1.1.2; rwa [hR _ (by simp)] at this
  have hoff : ((verOf (s (.ver hv))).map (·.depth)).any (· < r.depth) = true ∨ p ≠ some v := by
    have := happ.1.1.2; rwa [hR _ (by simp)] at this
  obtain ⟨rv, hrv, hdv⟩ : ∃ rv, verOf (s (.ver v)) = some rv ∧ rv.depth = r.depth := by
    cases h' : verOf (s (.ver v)) with
    | none => rw [h'] at hvr; cases hvr
    | some rv =>
      rw [h'] at hvr; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hvr
      exact ⟨rv, rfl, hvr.1⟩
  intro η' l hl e he hev
  obtain ⟨hdep, rh, hrh, hlen⟩ := headChain_depth hl hhead
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp he
  have hmem := headChain_mem hl e he
  rw [hev, hrv] at hmem
  cases hmem
  have hdi : e.2.depth = i := by rw [← hie]; exact hdep i hi
  rcases hoff with hlt | hne
  · rw [hrh] at hlt
    simp only [Option.map_some, Option.any_some, decide_eq_true_eq] at hlt
    omega
  · apply hne
    rw [← hpos, ← hdv, hdi, hP η' l hl i hi, hie, hev]

/-- `CacheFrame`: the cache invariant survives every auxiliary transaction. -/
theorem cacheFrame (K : KM) : CacheFrame K (CacheOK (WId := WId) (UId := UId) F D BI) := by
  intro s T hT hv happ
  obtain ⟨hd, hP, -, hc⟩ := hv
  have hd' : ∃ k, headChain s = some k := by
    obtain ⟨k, hk⟩ := hd
    unfold decode at hk
    cases h : headChain s with
    | none => rw [h] at hk; cases hk
    | some k => exact ⟨k, rfl⟩
  rw [apply_of_applies happ]
  -- Every auxiliary transaction but version collection writes no structural key.
  have plain : (∀ kv ∈ T.W, structKey kv.1 = false) → CacheOK F D BI (update s T.W) := by
    intro hW
    refine cacheOK_keep F D BI hc (update_struct hW rfl)
      (fun _ _ _ e _ => update_struct hW rfl) (fun z n hz => ?_) hd'
    simp only [nget] at hz ⊢
    rw [update_struct hW rfl]; exact hz
  cases hT with
  | read ks => exact plain (by simp [readTx])
  | create x A rcs => exact plain (by simp [txCreate, structKey]; intros; subst_vars; rfl)
  | stage x k o b => exact plain (by simp [txStage, structKey])
  | stageU κ l o b => exact plain (by simp [txStageU, structKey])
  | fail x k => exact plain (by simp [txFail, structKey])
  | assoc κ A => exact plain (by simp [txAssoc, structKey])
  | close κ l => exact plain (by simp [txClose, structKey])
  | colObj o m => exact plain (by simp [txColObj, structKey])
  | colAtt x st rcs => exact plain (by simp [txColAtt, structKey]; intros; subst_vars; rfl)
  | colVer v hv η r p rcs =>
    have hoff := colVer_off hP happ
    have hW : (txColVer (WId := WId) (UId := UId) v hv η r p rcs).W =
        (Key.ver v, none) :: rcs.map fun (o, c) => (Key.rc o, some (Val.count (c - 1))) := rfl
    have hfr : ∀ k, k ≠ .ver v → (∀ o, k ≠ .rc o) →
        update s (txColVer (WId := WId) (UId := UId) v hv η r p rcs).W k = s k := by
      intro k h1 h2
      rw [hW]; simp only [update]; rw [if_neg h1]
      exact update_map_frame _ _ _ _ (fun a _ he => h2 a.1 he.symm)
    refine cacheOK_keep F D BI hc (hfr _ (by simp) (by simp))
      (fun η l hl e he => hfr _ (by simpa using hoff η l hl e he) (by simp)) (fun z n hz => ?_) hd'
    simp only [nget] at hz ⊢
    rw [hfr _ (by simp) (by simp)]; exact hz

end Cache

/-! ## Genesis -/

section Genesis

theorem update_nodes (s : St) (v : Id) (l : List (Nat × Node Sid Auth)) (z : NodeId) :
    update s (l.map fun e => (Key.node (v, e.1), some (Val.node e.2))) (.node z) =
      if z.1 = v then
        (match lkup z.2 l with
          | some n => some (.node n)
          | none => s (.node z))
      else s (.node z) := by
  obtain ⟨w, i⟩ := z
  induction l with
  | nil =>
    show s (.node (w, i)) = _
    by_cases hw : w = v
    · rw [if_pos hw]; rfl
    · rw [if_neg hw]
  | cons e l ih =>
    obtain ⟨j, n⟩ := e
    show (if Key.node (w, i) = Key.node (v, j) then some (Val.node n)
      else update s (l.map fun e => (Key.node (v, e.1), some (Val.node e.2))) (.node (w, i))) = _
    by_cases hw : w = v
    · subst hw
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl]
        show some (Val.node n) = (match (if i = i then some n else lkup i l) with
          | some n => some (Val.node n)
          | none => s (Key.node (w, i)))
        rw [if_pos rfl]
      · rw [if_neg (fun h => hij (by cases h; rfl)), ih, if_pos rfl, if_pos rfl]
        show _ = (match (if i = j then some n else lkup i l) with
          | some n => some (Val.node n)
          | none => s (Key.node (w, i)))
        rw [if_neg hij]
    · rw [if_neg (fun h => hw (by cases h; rfl)), ih, if_neg hw, if_neg hw]

/-- The genesis Store's nodes are the initial cache nodes of the genesis version. -/
theorem nget_genesis (idx0 : Option NodeId) (cache0 : List (Nat × Node Sid Auth)) :
    nget (genesisStore (WId := WId) (UId := UId) idx0 cache0) = ovl (fun _ => none) genesisId cache0 := by
  funext z
  obtain ⟨v, i⟩ := z
  simp only [nget, ovl, genesisStore, List.cons_append, List.nil_append, update, reduceCtorEq,
    ite_false]
  rw [update_nodes]
  by_cases hv : v = genesisId
  · subst hv; simp only [ite_true]; cases lkup i cache0 <;> simp
  · simp [hv]

theorem genesis_lookup (idx0 : Option NodeId) (cache0 : List (Nat × Node Sid Auth)) (k : Key)
    (hk : ∀ z, k ≠ .node z) :
    genesisStore (WId := WId) (UId := UId) idx0 cache0 k =
      update (fun _ => none) [(.head, some (.head genesisId 0)), (.pos 0, some (.ptr genesisId)),
        (.ver genesisId, some (.ver ⟨none, 0, none, idx0, [], none, none⟩))] k := by
  simp only [genesisStore, List.cons_append, List.nil_append, update]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact update_map_frame _ _ _ _ (fun a _ he => hk _ he.symm)

theorem headChain_genesis (idx0 : Option NodeId) (cache0 : List (Nat × Node Sid Auth)) :
    headChain (genesisStore (WId := WId) (UId := UId) idx0 cache0) =
      some (0, [(genesisId, ⟨none, 0, none, idx0, [], none, none⟩)]) := by
  have h1 := genesis_lookup (WId := WId) (UId := UId) idx0 cache0 .head (by simp)
  have h2 := genesis_lookup (WId := WId) (UId := UId) idx0 cache0 (.ver genesisId) (by simp)
  simp only [update, ite_true, reduceCtorEq, ite_false] at h1 h2
  simp [headChain, chain, h1, h2, headOf, verOf]

theorem mem_of_update_ne : ∀ (W : List (Key × Option (Val Sid Auth WId UId))) (k : Key),
    update (fun _ => none) W k ≠ none → k ∈ W.map Prod.fst
  | [], _, h => absurd rfl h
  | (k₀, v) :: W, k, h => by
    simp only [update] at h
    by_cases hk : k = k₀
    · subst hk; exact List.mem_cons_self ..
    · rw [if_neg hk] at h
      exact List.mem_cons_of_mem _ (mem_of_update_ne W k h)

theorem filter_length_zero {α : Type} (p : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p a = false) → (l.filter p).length = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filter_cons, if_neg (by rw [h a (List.mem_cons_self ..)]; exact Bool.false_ne_true)]
    exact filter_length_zero p l (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The genesis Store is valid, for any initial cache with distinct indices on which the cache
    invariant holds. -/
theorem genesis_valid_gen (K : KM) (cacheOK : St → Prop) (idx0 : Option NodeId)
    (cache0 : List (Nat × Node Sid Auth)) (hnd : (cache0.map Prod.fst).Nodup)
    (hc : cacheOK (genesisStore idx0 cache0)) : SValid K cacheOK (genesisStore idx0 cache0) := by
  have hg : ∀ k, (∀ z, k ≠ .node z) → genesisStore (WId := WId) (UId := UId) idx0 cache0 k =
      update (fun _ => none) [(.head, some (.head genesisId 0)), (.pos 0, some (.ptr genesisId)),
        (.ver genesisId, some (.ver ⟨none, 0, none, idx0, [], none, none⟩))] k :=
    genesis_lookup idx0 cache0
  have hhc := headChain_genesis (WId := WId) (UId := UId) idx0 cache0
  refine ⟨⟨_, decode_genesis _ _ _⟩, ?_, ?_, hc⟩
  · intro η l h n hn
    rw [hhc] at h; cases h
    have : n = 0 := by simp at hn; omega
    subst this
    rw [hg _ (by simp)]; simp [update, ptrOf]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro v r h
      rw [hg _ (by simp)] at h
      by_cases hv : v = genesisId
      · subst hv; simp [update, verOf] at h; subst h; simp
      · simp [update, verOf, hv] at h
    · intro x a h; rw [hg _ (by simp)] at h; simp [update, attOf] at h
    · intro o m h; rw [hg _ (by simp)] at h; simp [update, markOf] at h
    · refine ⟨[.head, .pos 0, .ver genesisId] ++ cache0.map (fun e => .node (genesisId, e.1)),
        ⟨?_, ?_⟩, ?_⟩
      · refine List.nodup_append.mpr ⟨by simp [genesisId], ?_, ?_⟩
        · rw [show cache0.map (fun e => Key.node (genesisId, e.1)) =
              (cache0.map Prod.fst).map (fun i => Key.node (genesisId, i)) by simp]
          exact List.Pairwise.map _ (fun a b h he => h (by simpa using he)) hnd
        · intro a ha b hb; simp at ha hb; rcases ha with rfl | rfl | rfl <;>
            obtain ⟨_, _, _, rfl⟩ := hb <;> simp
      · intro k hk
        cases k
        case node z =>
          obtain ⟨v, i⟩ := z
          simp only [genesisStore, List.cons_append, List.nil_append, update, reduceCtorEq,
            ite_false] at hk
          rw [update_nodes] at hk
          refine List.mem_append_right _ (List.mem_map.mpr ?_)
          split at hk
          · rename_i hv
            simp only at hv; subst hv
            split at hk
            · rename_i n hn
              exact ⟨(i, n), lookup_mem hn, rfl⟩
            · simp [update] at hk
          · simp [update] at hk
        all_goals
          rw [hg _ (by intro z h; cases h)] at hk
          exact List.mem_append_left _ (mem_of_update_ne _ _ hk)
      · intro o
        rw [hg _ (by simp)]
        simp only [update, reduceCtorEq, ite_false, cnt]
        symm
        apply filter_length_zero
        intro k hk
        simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at hk
        rcases hk with (rfl | rfl | rfl | h) | ⟨e, -, rfl⟩
        · simp [refersTo]
        · simp [refersTo]
        · rw [refersTo, hg _ (by simp)]; simp [update, verOf]
        · cases h
        · simp [refersTo]

/-! ## The initial cache -/

/-- The empty trie of the genesis version, newest first: `(genesis, 0)` is an empty leaf and
    `(genesis, k + 1)` an inner node whose children are all `(genesis, k)`. -/
def emptyNode (F : Nat) : Nat → Node Sid Auth
  | 0 => .inner []
  | k + 1 => .inner (List.replicate F (genesisId, k))

def emptyNodes (F D : Nat) : List (Nat × Node Sid Auth) :=
  (List.range (D + 1)).reverse.map fun k => (k, emptyNode F k)

theorem emptyNodes_fst (F D : Nat) :
    (emptyNodes (Sid := Sid) (Auth := Auth) F D).map Prod.fst = (List.range (D + 1)).reverse.map (0 + ·) := by
  simp only [emptyNodes, List.map_map]
  apply List.map_congr_left
  intro k _; simp

theorem emptyNodes_get (F D : Nat) {k : Nat} (hk : k ≤ D) :
    ovl (fun _ => none) genesisId (emptyNodes (Sid := Sid) (Auth := Auth) F D) (genesisId, k) =
      some (emptyNode F k) := by
  have hnd : ((emptyNodes (Sid := Sid) (Auth := Auth) F D).map Prod.fst).Nodup := by
    rw [emptyNodes_fst]
    exact shift_nodup 0 _
  have hmem : (k, (emptyNode F k : Node Sid Auth)) ∈ emptyNodes F D := by
    simp only [emptyNodes, List.mem_map, List.mem_reverse, List.mem_range]
    exact ⟨k, by omega, rfl⟩
  simp only [ovl, ite_true]
  rw [lookup_of_mem_nodup hnd hmem]

/-- The empty trie represents the empty map. -/
theorem empty_rep {F : Nat} (hF : 0 < F) (D : Nat) :
    TrieRep F D (ovl (fun _ => none) genesisId (emptyNodes (Sid := Sid) (Auth := Auth) F D))
      (genesisId, D) (fun _ => none) := by
  intro c _
  suffices h : ∀ k, k ≤ D → ∀ c, tget F (ovl (fun _ => none) genesisId (emptyNodes (Sid := Sid) (Auth := Auth) F D))
      k (genesisId, k) c = some none from h D (Nat.le_refl _) c
  intro k
  induction k with
  | zero => intro _ c; simp only [tget, emptyNodes_get F D (Nat.zero_le _), emptyNode]
  | succ k ih =>
    intro hk c
    simp only [tget, emptyNodes_get F D hk, emptyNode]
    rw [List.getElem?_replicate_of_lt (Nat.mod_lt _ hF)]
    exact ih (by omega) _

/-- The initial cache: the empty trie with the updates `us` applied; its nodes, newest first,
    and its root. -/
def initCache (F D : Nat) (us : List (Nat × Option (List Nat))) :
    Option (List (Nat × Node Sid Auth) × NodeId) :=
  (tputs F D (ovl (fun _ => none) genesisId (emptyNodes F D)) genesisId (genesisId, D) us (D + 1)).map
    fun (ws, r) => (ws ++ emptyNodes F D, r)

theorem initCache_rep {F : Nat} (hF : 0 < F) (D : Nat) (us : List (Nat × Option (List Nat)))
    (hus : ∀ u ∈ us, u.1 < F ^ D) :
    ∃ c0 r, initCache (Sid := Sid) (Auth := Auth) F D us = some (c0, r) ∧ (c0.map Prod.fst).Nodup ∧
      TrieRep F D (ovl (fun _ => none) genesisId c0) r (updM (fun _ => none) us) := by
  have hf : ∀ j, D + 1 ≤ j → j < D + 1 + us.length * (D + 1) →
      ovl (fun _ => none) genesisId (emptyNodes (Sid := Sid) (Auth := Auth) F D) (genesisId, j) = none := by
    intro j hj _
    have hnot : j ∉ (emptyNodes (Sid := Sid) (Auth := Auth) F D).map Prod.fst := by
      rw [emptyNodes_fst, mem_range_shift]; generalize us.length * (D + 1) = P at *; omega
    simp only [ovl, ite_true, lookup_none_of_not_mem hnot]
  obtain ⟨ws, r, hp, hrep⟩ := tputs_rep F D genesisId us _ (genesisId, D) (D + 1) _ (empty_rep hF D) hus hf
  refine ⟨ws ++ emptyNodes F D, r, by simp [initCache, hp], ?_, ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨tputs_nodup F D genesisId us _ _ _ ws r hp, ?_, ?_⟩
    · rw [emptyNodes_fst]
      exact shift_nodup 0 _
    · intro a ha b hb hab
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      rw [emptyNodes_fst, mem_range_shift] at hb
      have := tputs_idx F D genesisId us _ _ _ ws r hp e he
      generalize us.length * (D + 1) = P at *; omega
  · rw [← ovl_ovl]; exact hrep

/-- The genesis Store with an initial cache built by `initCache` keeps the cache invariant, for a
    reference index whose value on the empty journal is the initial map. -/
theorem genesis_cacheOK {F : Nat} (hF : 0 < F) (D : Nat)
    (BI : List (PRec Sid Auth) → Nat → Option (List Nat)) (us : List (Nat × Option (List Nat)))
    (hus : ∀ u ∈ us, u.1 < F ^ D) (h0 : ∀ c, c < F ^ D → BI [] c = updM (fun _ => none) us c)
    {c0 : List (Nat × Node Sid Auth)} {r : NodeId} (hc : initCache F D us = some (c0, r)) :
    CacheOK (WId := WId) (UId := UId) F D BI (genesisStore (some r) c0) ∧ (c0.map Prod.fst).Nodup := by
  obtain ⟨c0', r', hc', hnd, hrep⟩ := initCache_rep (Sid := Sid) (Auth := Auth) hF D us hus
  rw [hc] at hc'; cases hc'
  refine ⟨?_, hnd⟩
  intro η l hl j hj
  rw [headChain_genesis] at hl; cases hl
  have : j = 0 := by simp at hj; omega
  subst this
  refine ⟨r, rfl, fun c hcD => ?_⟩
  rw [nget_genesis]
  simp only [List.take, chainRecs, List.filterMap_cons, List.filterMap_nil]
  rw [h0 c hcD]; exact hrep c hcD

end Genesis

end Entelia.Engine.Index
