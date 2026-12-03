/-
  Entelia Engine — auxiliary transactions keep the Store valid
  Source: `spec/engine.md` E2.4, E4.5, E5.3, E8.2 (E-T4, frame part).

  Each auxiliary transaction (attempt creation, failure and release, staging, opening and closing
  connections, collection, reads) that applies to a valid Store yields a valid Store with the same
  decoded Kernel state (`aux_valid`). Attempt creation additionally needs the created attempt's
  context objects among its objects (from `CtxSound`).

  The object invariant `ObjsOK` is kept by a transfer lemma (`ObjsOK.transfer`): versions and
  attempts only disappear or are released, tree nodes stay, objects disappear only when nothing
  names them, staging marks point at existing unreferenced objects, and the reference counts are
  exact over a support list of keys.
-/

import Entelia.Engine.Frame

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-! ## Support lists -/

/-- Append the keys of `es` not yet in `acc`. -/
def addNew : List Key → List Key → List Key
  | acc, [] => acc
  | acc, e :: es => addNew (if e ∈ acc then acc else acc ++ [e]) es

theorem addNew_nodup : ∀ (acc es : List Key), acc.Nodup → (addNew acc es).Nodup
  | acc, [], h => h
  | acc, e :: es, h => by
    simp only [addNew]
    apply addNew_nodup
    split
    · exact h
    · rename_i he
      exact List.nodup_append.mpr ⟨h, by simp, fun a ha b hb => by
        simp at hb; subst hb; intro hab; subst hab; exact he ha⟩

theorem mem_addNew : ∀ (acc es : List Key) (k : Key), k ∈ addNew acc es ↔ k ∈ acc ∨ k ∈ es
  | acc, [], k => by simp [addNew]
  | acc, e :: es, k => by
    simp only [addNew]
    rw [mem_addNew]
    split
    · rename_i he
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact .inl h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact .inl he
          · exact .inr h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h

theorem addNew_filter (p : Key → Bool) :
    ∀ (acc es : List Key), (∀ e ∈ es, e ∉ acc → p e = false) →
      ((addNew acc es).filter p).length = (acc.filter p).length
  | acc, [], _ => rfl
  | acc, e :: es, h => by
    simp only [addNew]
    split
    · exact addNew_filter p acc es (fun e' he' hn => h e' (List.mem_cons_of_mem _ he') hn)
    · rename_i he
      rw [addNew_filter p _ es]
      · simp [List.filter_append, h e (List.mem_cons_self ..) he]
      · intro e' he' hn
        simp only [List.mem_append, List.mem_singleton, not_or] at hn
        exact h e' (List.mem_cons_of_mem _ he') hn.1

/-- Counting over a duplicate-free list: changing the predicate at one key `k₀` of the list
    changes the count by that key alone. -/
theorem filter_change_one (p q : Key → Bool) (k₀ : Key) :
    ∀ (ks : List Key), ks.Nodup → k₀ ∈ ks → (∀ k ∈ ks, k ≠ k₀ → p k = q k) →
      (ks.filter q).length + (if p k₀ then 1 else 0) = (ks.filter p).length + (if q k₀ then 1 else 0)
  | [], _, h, _ => by simp at h
  | k :: ks, hnd, hk, hpq => by
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hk
    by_cases h : k = k₀
    · subst h
      have : (ks.filter q).length = (ks.filter p).length := by
        congr 1
        apply List.filter_congr
        intro k' hk'
        exact (hpq k' (List.mem_cons_of_mem _ hk') (fun he => hnd.1 (he ▸ hk'))).symm
      cases hp : p k <;> cases hq : q k <;> simp [List.filter_cons, hp, hq, this] <;> omega
    · rcases hk with hk | hk
      · exact absurd hk.symm h
      have ih := filter_change_one p q k₀ ks hnd.2 hk (fun k' hk' hne => hpq k' (List.mem_cons_of_mem _ hk') hne)
      have hk' : p k = q k := hpq k (List.mem_cons_self ..) h
      cases hp : p k <;> simp [List.filter_cons, hp, ← hk'] <;> omega

theorem filter_len_congr (p q : Key → Bool) (ks : List Key) (h : ∀ k ∈ ks, p k = q k) :
    (ks.filter p).length = (ks.filter q).length := by
  congr 1; exact List.filter_congr h

theorem filter_len_zero (p : Key → Bool) : ∀ (ks : List Key), (ks.filter p).length = 0 →
    ∀ k ∈ ks, p k = false
  | [], _, k, hk => by cases hk
  | k' :: ks, h, k, hk => by
    cases hp : p k' with
    | true => rw [List.filter_cons_of_pos hp] at h; exact absurd h (Nat.succ_ne_zero _)
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; exact Bool.false_ne_true)] at h
      cases hk with
      | head => exact hp
      | tail _ hk => exact filter_len_zero p ks h k hk

theorem filter_len_pos (p : Key → Bool) : ∀ (ks : List Key) (k : Key), k ∈ ks → p k = true →
    1 ≤ (ks.filter p).length
  | [], _, hk, _ => by cases hk
  | k' :: ks, k, hk, hp => by
    cases hp' : p k' with
    | true => rw [List.filter_cons_of_pos hp']; exact Nat.succ_le_succ (Nat.zero_le _)
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp']; exact Bool.false_ne_true)]
      cases hk with
      | head => rw [hp] at hp'; cases hp'
      | tail _ hk => exact filter_len_pos p ks k hk hp

/-! ## Objects named by values read only tree nodes -/

theorem treeObjs_congr {s s' : Store Sid Auth WId UId} (hn : ∀ z, s' (.node z) = s (.node z)) :
    ∀ f z, treeObjs s' f z = treeObjs s f z
  | 0, _ => rfl
  | f + 1, z => by
    simp only [treeObjs, hn z]
    split <;> try rfl
    congr 1; funext c; exact treeObjs_congr hn f c

theorem pvalObjs_congr {s s' : Store Sid Auth WId UId} (hn : ∀ z, s' (.node z) = s (.node z))
    (v : PVal Sid Auth) : pvalObjs s' v = pvalObjs s v := by
  cases v with
  | rows => rfl
  | tree z d => exact treeObjs_congr hn _ _

theorem recObjs_congr {s s' : Store Sid Auth WId UId} (hn : ∀ z, s' (.node z) = s (.node z))
    (rec : PRec Sid Auth) : recObjs s' rec = recObjs s rec := by
  unfold recObjs; congr 1; funext v; exact pvalObjs_congr hn v

theorem ctxObjs_congr {s s' : Store Sid Auth WId UId} (hn : ∀ z, s' (.node z) = s (.node z))
    (c : Ctx Sid Auth) : ctxObjs s' c = ctxObjs s c := by
  unfold ctxObjs; rw [pvalObjs_congr hn]

/-! ## Transfer of the object invariant -/

/-- The object invariant moves from `s` to `s'` when versions and attempts only disappear or are
    released, nodes stay, a blob disappears only if nothing in `s` names it, staging marks of
    `s'` point at existing objects with no reference, and the counts of `s'` are exact. -/
theorem ObjsOK.transfer {s s' : Store Sid Auth WId UId} (h : ObjsOK s)
    (hver : ∀ v r, verOf (s' (.ver v)) = some r → verOf (s (.ver v)) = some r)
    (hn : ∀ z, s' (.node z) = s (.node z))
    (hatt : ∀ x a, attOf (s' (.att x)) = some a → attOf (s (.att x)) = some a ∧
      (statusOf (s' (.ast x))).isSome ∧
      (statusOf (s' (.ast x)) ≠ some .released → statusOf (s (.ast x)) ≠ some .released))
    (hblob : ∀ o, (blobOf (s (.obj o))).isSome → (blobOf (s' (.obj o))).isSome ∨
      ((∀ v r, verOf (s (.ver v)) = some r → o ∉ r.objs) ∧
       ∀ x a, attOf (s (.att x)) = some a → statusOf (s (.ast x)) ≠ some .released → o ∉ a.objs))
    (hmark : ∀ o m, markOf (s' (.stage o)) = some m →
      (blobOf (s' (.obj o))).isSome ∧ cnt (s' (.rc o)) = 0)
    (hcnt : ∃ ks, Support s' ks ∧ ∀ o, cnt (s' (.rc o)) = (ks.filter (refersTo s' o)).length) :
    ObjsOK s' := by
  obtain ⟨hV, hA, -, -⟩ := h
  refine ⟨fun v r hr => ?_, fun x a ha => ?_, hmark, hcnt⟩
  · have hr0 := hver v r hr
    obtain ⟨h1, h2⟩ := hV v r hr0
    refine ⟨fun rec hrec o ho => h1 rec hrec o (by rw [← recObjs_congr hn]; exact ho), fun o ho => ?_⟩
    rcases hblob o (h2 o ho) with hb | ⟨hb, -⟩
    · exact hb
    · exact absurd ho (hb v r hr0)
  · obtain ⟨ha0, hst, hrel⟩ := hatt x a ha
    obtain ⟨-, h1, h2⟩ := hA x a ha0
    refine ⟨hst, fun o ho => h1 o (by rw [← ctxObjs_congr hn]; exact ho), fun hnr o ho => ?_⟩
    rcases hblob o (h2 (hrel hnr) o ho) with hb | ⟨-, hb⟩
    · exact hb
    · exact absurd ho (hb x a ha0 (hrel hnr))

/-! ## Counts kept when no reference changes -/

/-- A key a Store has no value at refers to nothing. -/
theorem refersTo_absent {s : Store Sid Auth WId UId} {o : Id} {k : Key} (hk : s k = none) :
    refersTo s o k = false := by
  cases k <;> simp_all [refersTo, verOf, attOf]

/-- The counts stay exact when no reference changes and no count changes; the support list grows
    by the written keys. -/
theorem counts_same {s s' : Store Sid Auth WId UId} (E : List Key)
    (hcnt : ∃ ks, Support s ks ∧ ∀ o, cnt (s (.rc o)) = (ks.filter (refersTo s o)).length)
    (hnew : ∀ k, s' k ≠ none → s k ≠ none ∨ k ∈ E)
    (href : ∀ o k, refersTo s' o k = refersTo s o k)
    (hrc : ∀ o, cnt (s' (.rc o)) = cnt (s (.rc o))) :
    ∃ ks, Support s' ks ∧ ∀ o, cnt (s' (.rc o)) = (ks.filter (refersTo s' o)).length := by
  obtain ⟨ks, ⟨hnd, hcov⟩, hc⟩ := hcnt
  refine ⟨addNew ks E, ⟨addNew_nodup ks E hnd, fun k hk => ?_⟩, fun o => ?_⟩
  · rw [mem_addNew]
    rcases hnew k hk with h | h
    · exact .inl (hcov k h)
    · exact .inr h
  · rw [hrc, hc, addNew_filter]
    · exact filter_len_congr _ _ _ (fun k _ => (href o k).symm)
    · intro e _ hn
      rw [href]
      apply refersTo_absent
      cases he : s e with
      | none => rfl
      | some w => exact absurd (hcov e (by rw [he]; simp)) hn

/-! ## Chains name stored versions -/

theorem chain_mem {s : Store Sid Auth WId UId} :
    ∀ f v l, chain s f v = some l → ∀ e ∈ l, verOf (s (.ver e.1)) = some e.2
  | 0, _, _, h, _, _ => by cases h
  | f + 1, v, l, h, e, he => by
    simp only [chain] at h
    split at h
    · cases h
    · rename_i r hr
      split at h
      · split at h
        · cases h; simp only [List.mem_singleton] at he; subst he; exact hr
        · cases h
      · split at h
        · cases h
        · rename_i l' hl'
          split at h
          · cases h
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact chain_mem f _ l' hl' e he
            · exact hr
          · cases h

theorem headChain_mem {s : Store Sid Auth WId UId} {η : Nat} {l : List (Id × VerRec Sid Auth)}
    (h : headChain s = some (η, l)) : ∀ e ∈ l, verOf (s (.ver e.1)) = some e.2 := by
  unfold headChain at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i r _
      cases hc : chain s (r.depth + 1) _ with
      | none => rw [hc] at h; cases h
      | some l' =>
        rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact chain_mem _ _ _ hc

/-- Objects the head chain's records name are objects of stored versions, which exist. -/
theorem chain_objs {s : Store Sid Auth WId UId} (hO : ObjsOK s) {η : Nat}
    {l : List (Id × VerRec Sid Auth)} (h : headChain s = some (η, l)) {rec : PRec Sid Auth}
    (hrec : rec ∈ chainRecs l) {o : Id} (ho : o ∈ recObjs s rec) :
    ∃ e ∈ l, verOf (s (.ver e.1)) = some e.2 ∧ o ∈ e.2.objs ∧ (blobOf (s (.obj o))).isSome := by
  obtain ⟨e, he, hr⟩ := List.mem_filterMap.mp hrec
  have hv := headChain_mem h e he
  obtain ⟨h1, h2⟩ := hO.1 e.1 e.2 hv
  exact ⟨e, he, hv, h1 rec hr o ho, h2 o (h1 rec hr o ho)⟩

/-- An object with count 0 is named by no stored version and no unreleased attempt. -/
theorem zero_unref {s : Store Sid Auth WId UId} (hO : ObjsOK s) {o : Id} (h0 : cnt (s (.rc o)) = 0) :
    (∀ v r, verOf (s (.ver v)) = some r → o ∉ r.objs) ∧
    ∀ x a, attOf (s (.att x)) = some a → statusOf (s (.ast x)) ≠ some .released → o ∉ a.objs := by
  obtain ⟨ks, ⟨-, hcov⟩, hc⟩ := hO.2.2.2
  have hz : ∀ k ∈ ks, refersTo s o k = false :=
    filter_len_zero _ ks (by rw [← hc]; exact h0)
  refine ⟨fun v r hr ho => ?_, fun x a ha hst ho => ?_⟩
  · have hk : (Key.ver v) ∈ ks := hcov _ (by intro h; rw [h] at hr; cases hr)
    have := hz _ hk
    simp only [refersTo, hr] at this
    simp [ho] at this
  · have hk : (Key.att x) ∈ ks := hcov _ (by intro h; rw [h] at ha; cases ha)
    have := hz _ hk
    simp only [refersTo, ha] at this
    cases hs : statusOf (s (.ast x)) with
    | none => exact (hO.2.1 x a ha).1 |> fun h => by rw [hs] at h; cases h
    | some st =>
      rw [hs] at this hst
      have hne : st ≠ .released := fun he => hst (by rw [he])
      have hc1 : a.objs.contains o = true := by simpa using ho
      simp only [hc1, Bool.and_true, decide_eq_false_iff_not] at this
      exact this hne

/-! ## Decoding and `pos` are kept -/

/-- A Store that keeps the head, `pos`, nodes, the head chain's versions, and the contents of the
    objects the chain names keeps the decoded state and the `pos` invariant. -/
theorem decpos_keep (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) {s s' : Store Sid Auth WId UId}
    (hd : ∃ k, decode K s = some k) (hP : PosOK s) (hh : s' .head = s .head)
    (hp : ∀ n, s' (.pos n) = s (.pos n)) (hn : ∀ z, s' (.node z) = s (.node z))
    (hc : ∀ η l, headChain s = some (η, l) → (∀ e ∈ l, s' (.ver e.1) = s (.ver e.1)) ∧
      ∀ rec ∈ chainRecs l, ∀ o ∈ recObjs s rec, content s' o = content s o) :
    decode K s' = decode K s ∧ PosOK s' := by
  obtain ⟨k, hk⟩ := hd
  have : ∃ η l, headChain s = some (η, l) := by
    unfold decode at hk
    cases h : headChain s with
    | none => rw [h] at hk; cases hk
    | some p => exact ⟨p.1, p.2, rfl⟩
  obtain ⟨η, l, hl⟩ := this
  obtain ⟨h1, h2⟩ := hc η l hl
  refine ⟨decode_keep K hl hh h1 hn h2, fun η' l' hl' n hn' => ?_⟩
  rw [headChain_keep hl hh h1] at hl'
  cases hl'
  rw [hp]; exact hP η l hl n hn'

/-! ## Transactions that change no reference -/

/-- A transaction that applies is its writes. -/
theorem apply_of_applies {T : Txn Key (Val Sid Auth WId UId)} {s : Store Sid Auth WId UId}
    (h : T.applies s = true) : T.apply s = update s T.W := by
  simp [Txn.apply, h]

/-- The Store after a transaction that writes only keys not read by `ObjsOK`, decoding or
    `pos`, except statuses that stay unreleased: valid, with the same decoded state. -/
theorem valid_noref (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    {s s' : Store Sid Auth WId UId} (h : SValid K cacheOK s) (hc : cacheOK s') (E : List Key)
    (hfr : ∀ k, (∀ x, k ≠ .ast x) → (∀ κ, k ≠ .assoc κ) → s' k = s k)
    (hast : ∀ x, s' (.ast x) = s (.ast x) ∨ (∃ st, s' (.ast x) = some (.status st) ∧ st ≠ .released ∧
      ∃ st0, statusOf (s (.ast x)) = some st0 ∧ st0 ≠ .released))
    (hnew : ∀ k, s' k ≠ none → s k ≠ none ∨ k ∈ E) :
    SValid K cacheOK s' ∧ decode K s' = decode K s := by
  obtain ⟨hd, hP, hO, -⟩ := h
  have hver : ∀ v, s' (.ver v) = s (.ver v) := fun v => hfr _ (by simp) (by simp)
  have hn : ∀ z, s' (.node z) = s (.node z) := fun z => hfr _ (by simp) (by simp)
  have hobj : ∀ o, s' (.obj o) = s (.obj o) := fun o => hfr _ (by simp) (by simp)
  have hatt : ∀ x, s' (.att x) = s (.att x) := fun x => hfr _ (by simp) (by simp)
  obtain ⟨hdec, hP'⟩ := decpos_keep K hd hP (hfr _ (by simp) (by simp))
    (fun n => hfr _ (by simp) (by simp)) hn
    (fun η l _ => ⟨fun e _ => hver e.1, fun rec _ o _ => by simp only [content, hobj]⟩)
  have hrel : ∀ x, (statusOf (s' (.ast x))).isSome ∨ s' (.ast x) = s (.ast x) := by
    intro x; rcases hast x with h1 | ⟨st, h1, -⟩
    · exact .inr h1
    · exact .inl (by rw [h1]; rfl)
  refine ⟨⟨by rw [hdec]; exact hd, hP', ?_, hc⟩, hdec⟩
  refine hO.transfer (fun v r hr => by rwa [hver] at hr) hn ?_ (fun o hb => .inl (by rwa [hobj]))
    (fun o m hm => ?_) ?_
  · intro x a ha
    rw [hatt] at ha
    refine ⟨ha, ?_, ?_⟩
    · rcases hast x with h1 | ⟨st, h1, -⟩
      · rw [h1]; exact (hO.2.1 x a ha).1
      · rw [h1]; rfl
    · rcases hast x with h1 | ⟨st, h1, -, st0, h2, h3⟩
      · rw [h1]; exact id
      · intro _; rw [h2]; simpa using h3
  · rw [hfr _ (by simp) (by simp)] at hm
    rw [hobj, hfr (.rc o) (by simp) (by simp)]
    exact hO.2.2.1 o m hm
  · refine counts_same E hO.2.2.2 hnew (fun o k => ?_) (fun o => by rw [hfr (.rc o) (by simp) (by simp)])
    cases k with
    | ver v => simp only [refersTo, hver]
    | att x =>
      simp only [refersTo, hatt]
      rcases hast x with h1 | ⟨st, h1, h2, st0, h3, h4⟩
      · rw [h1]
      · rw [h1, h3]
        cases attOf (s (.att x)) <;> simp [statusOf, h2, h4]
    | _ => rfl

theorem valid_fail (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (hCF : CacheFrame K cacheOK) {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) (x : Id) (k : WId)
    (happ : (txFail (Sid := Sid) (Auth := Auth) (UId := UId) x k).applies s = true) :
    SValid K cacheOK ((txFail x k).apply s) ∧ decode K ((txFail x k).apply s) = decode K s := by
  have hc := hCF s _ (.fail x k) h happ
  rw [apply_of_applies happ] at hc ⊢
  have hst : statusOf (s (.ast x)) = some .active := by
    simp only [txFail, Txn.applies, attIs, Bool.and_eq_true, decide_eq_true_eq] at happ
    simpa [restrict] using happ.2
  refine valid_noref K cacheOK h hc [.ast x] (fun k' h1 _ => ?_) (fun y => ?_) (fun k' hk' => ?_)
  · simp only [txFail, update]; rw [if_neg (h1 x)]
  · by_cases hy : y = x
    · subst hy; right
      exact ⟨.failed, by simp [txFail, update], by simp, .active, hst, by simp⟩
    · left; simp only [txFail, update, Key.ast.injEq]; rw [if_neg hy]
  · by_cases hk : k' = .ast x
    · exact .inr (by simp [hk])
    · left; simpa [txFail, update, hk] using hk'

theorem valid_assoc (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (hCF : CacheFrame K cacheOK) {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) (κ : Id) (A : AssocRec UId)
    (happ : (txAssoc (Sid := Sid) (Auth := Auth) (WId := WId) κ A).applies s = true) :
    SValid K cacheOK ((txAssoc κ A).apply s) ∧ decode K ((txAssoc κ A).apply s) = decode K s := by
  have hc := hCF s _ (.assoc κ A) h happ
  rw [apply_of_applies happ] at hc ⊢
  refine valid_noref K cacheOK h hc [.assoc κ] (fun k' _ h2 => ?_) (fun y => .inl ?_) (fun k' hk' => ?_)
  · simp only [txAssoc, update]; rw [if_neg (h2 κ)]
  · simp [txAssoc, update]
  · by_cases hk : k' = .assoc κ
    · exact .inr (by simp [hk])
    · left; simpa [txAssoc, update, hk] using hk'

theorem valid_close (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (hCF : CacheFrame K cacheOK) {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) (κ : Id) (l : UId)
    (happ : (txClose (Sid := Sid) (Auth := Auth) (WId := WId) κ l).applies s = true) :
    SValid K cacheOK ((txClose κ l).apply s) ∧ decode K ((txClose κ l).apply s) = decode K s := by
  have hc := hCF s _ (.close κ l) h happ
  rw [apply_of_applies happ] at hc ⊢
  refine valid_noref K cacheOK h hc [.assoc κ] (fun k' _ h2 => ?_) (fun y => .inl ?_) (fun k' hk' => ?_)
  · simp only [txClose, update]; rw [if_neg (h2 κ)]
  · simp [txClose, update]
  · by_cases hk : k' = .assoc κ
    · exact .inr (by simp [hk])
    · left; simpa [txClose, update, hk] using hk'

theorem valid_read (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) (ks : List Key) :
    SValid K cacheOK ((readTx (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) ks).apply s) ∧
      decode K ((readTx ks).apply s) = decode K s := by
  have : (readTx (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) ks).apply s = s := by
    unfold Txn.apply; split <;> rfl
  rw [this]; exact ⟨h, rfl⟩

/-! ## Staging and object collection -/

/-- Writing a new object `o` with no reference, and its staging mark. -/
theorem valid_put (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    {s s' : Store Sid Auth WId UId} (h : SValid K cacheOK s) (hc : cacheOK s') (o : Id) (b : Blob)
    (hfr : ∀ k, k ≠ .obj o → k ≠ .stage o → s' k = s k) (hobj : s' (.obj o) = some (.blob b))
    (hb0 : blobOf (s (.obj o)) = none) (hrc0 : cnt (s (.rc o)) = 0) :
    SValid K cacheOK s' ∧ decode K s' = decode K s := by
  obtain ⟨hd, hP, hO, -⟩ := h
  have hver : ∀ v, s' (.ver v) = s (.ver v) := fun v => hfr _ (by simp) (by simp)
  have hn : ∀ z, s' (.node z) = s (.node z) := fun z => hfr _ (by simp) (by simp)
  have hatt : ∀ x, s' (.att x) = s (.att x) := fun x => hfr _ (by simp) (by simp)
  have hast : ∀ x, s' (.ast x) = s (.ast x) := fun x => hfr _ (by simp) (by simp)
  have hrc : ∀ o', s' (.rc o') = s (.rc o') := fun o' => hfr _ (by simp) (by simp)
  have hobj' : ∀ o', o' ≠ o → s' (.obj o') = s (.obj o') := fun o' hne => hfr _ (by simpa using hne) (by simp)
  obtain ⟨hdec, hP'⟩ := decpos_keep K hd hP (hfr _ (by simp) (by simp))
    (fun n => hfr _ (by simp) (by simp)) hn (fun η l hl => ⟨fun e _ => hver e.1, fun rec hrec o' ho' => by
      obtain ⟨-, -, -, -, hb⟩ := chain_objs hO hl hrec ho'
      have hne : o' ≠ o := by intro he; subst he; rw [hb0] at hb; cases hb
      simp only [content, hobj' o' hne]⟩)
  refine ⟨⟨by rw [hdec]; exact hd, hP', ?_, hc⟩, hdec⟩
  refine hO.transfer (fun v r hr => by rwa [hver] at hr) hn
    (fun x a ha => by rw [hatt] at ha; rw [hast]; exact ⟨ha, (hO.2.1 x a ha).1, id⟩)
    (fun o' hb => ?_) (fun o' m hm => ?_) ?_
  · by_cases hne : o' = o
    · subst hne; rw [hb0] at hb; cases hb
    · exact .inl (by rwa [hobj' o' hne])
  · by_cases hne : o' = o
    · subst hne; rw [hobj, hrc, hrc0]; exact ⟨rfl, rfl⟩
    · rw [hfr _ (by simp) (by simpa using hne)] at hm
      rw [hobj' o' hne, hrc]; exact hO.2.2.1 o' m hm
  · refine counts_same [.obj o, .stage o] hO.2.2.2 (fun k hk => ?_) (fun o' k => ?_) (fun o' => by rw [hrc])
    · by_cases h1 : k = .obj o
      · exact .inr (by simp [h1])
      · by_cases h2 : k = .stage o
        · exact .inr (by simp [h2])
        · exact .inl (by rwa [hfr k h1 h2] at hk)
    · cases k <;> simp only [refersTo, hver, hatt, hast]

theorem valid_stage (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (hCF : CacheFrame K cacheOK) {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) (x : Id) (k : WId)
    (o : Id) (b : Blob) (happ : (txStage (Sid := Sid) (Auth := Auth) (UId := UId) x k o b).applies s = true) :
    SValid K cacheOK ((txStage x k o b).apply s) ∧ decode K ((txStage x k o b).apply s) = decode K s := by
  have hc := hCF s _ (.stage x k o b) h happ
  rw [apply_of_applies happ] at hc ⊢
  simp only [txStage, Txn.applies, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at happ
  refine valid_put K cacheOK h hc o b (fun k' h1 h2 => ?_) (by simp [txStage, update]) ?_ ?_
  · simp only [txStage, update]; rw [if_neg h1, if_neg h2]
  · have := happ.1.1.2; simpa [restrict] using this
  · have := happ.2; simpa [restrict] using this

theorem valid_stageU (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (hCF : CacheFrame K cacheOK) {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) (κ : Id) (l : UId)
    (o : Id) (b : Blob) (happ : (txStageU (Sid := Sid) (Auth := Auth) (WId := WId) κ l o b).applies s = true) :
    SValid K cacheOK ((txStageU κ l o b).apply s) ∧ decode K ((txStageU κ l o b).apply s) = decode K s := by
  have hc := hCF s _ (.stageU κ l o b) h happ
  rw [apply_of_applies happ] at hc ⊢
  simp only [txStageU, Txn.applies, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at happ
  refine valid_put K cacheOK h hc o b (fun k' h1 h2 => ?_) (by simp [txStageU, update]) ?_ ?_
  · simp only [txStageU, update]; rw [if_neg h1, if_neg h2]
  · have := happ.1.1.2; simpa [restrict] using this
  · have := happ.2; simpa [restrict] using this

theorem valid_colObj (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (hCF : CacheFrame K cacheOK) {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) (o : Id) (m : Option Mark)
    (happ : (txColObj (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) o m).applies s = true) :
    SValid K cacheOK ((txColObj o m).apply s) ∧ decode K ((txColObj o m).apply s) = decode K s := by
  have hc := hCF s _ (.colObj o m) h happ
  rw [apply_of_applies happ] at hc ⊢
  have hrc0 : cnt (s (.rc o)) = 0 := by
    simp only [txColObj, Txn.applies, Bool.and_eq_true, decide_eq_true_eq] at happ
    have := happ.1.1.1; simpa [restrict] using this
  obtain ⟨hd, hP, hO, -⟩ := h
  have hun := zero_unref hO hrc0
  have hfr : ∀ k, k ≠ .obj o → k ≠ .stage o → k ≠ .rc o → update s (txColObj o m).W k = s k := by
    intro k h1 h2 h3; simp only [txColObj, update]; rw [if_neg h1, if_neg h2, if_neg h3]
  have hver : ∀ v, update s (txColObj o m).W (.ver v) = s (.ver v) := fun v => hfr _ (by simp) (by simp) (by simp)
  have hn : ∀ z, update s (txColObj o m).W (.node z) = s (.node z) := fun z => hfr _ (by simp) (by simp) (by simp)
  have hatt : ∀ x, update s (txColObj o m).W (.att x) = s (.att x) := fun x => hfr _ (by simp) (by simp) (by simp)
  have hast : ∀ x, update s (txColObj o m).W (.ast x) = s (.ast x) := fun x => hfr _ (by simp) (by simp) (by simp)
  obtain ⟨hdec, hP'⟩ := decpos_keep K hd hP (hfr _ (by simp) (by simp) (by simp))
    (fun n => hfr _ (by simp) (by simp) (by simp)) hn (fun η l hl => ⟨fun e _ => hver e.1, fun rec hrec o' ho' => by
      obtain ⟨e, -, hv, hoe, -⟩ := chain_objs hO hl hrec ho'
      have hne : o' ≠ o := by intro he; subst he; exact hun.1 _ _ hv hoe
      simp only [content]; rw [hfr _ (by simpa using hne) (by simp) (by simp)]⟩)
  refine ⟨⟨by rw [hdec]; exact hd, hP', ?_, hc⟩, hdec⟩
  refine hO.transfer (fun v r hr => by rwa [hver] at hr) hn
    (fun x a ha => by rw [hatt] at ha; rw [hast]; exact ⟨ha, (hO.2.1 x a ha).1, id⟩)
    (fun o' hb => ?_) (fun o' m' hm => ?_) ?_
  · by_cases hne : o' = o
    · subst hne; exact .inr hun
    · exact .inl (by rwa [hfr _ (by simpa using hne) (by simp) (by simp)])
  · by_cases hne : o' = o
    · subst hne; simp [txColObj, update, markOf] at hm
    · rw [hfr _ (by simp) (by simpa using hne) (by simp)] at hm
      rw [hfr _ (by simpa using hne) (by simp) (by simp), hfr _ (by simp) (by simp) (by simpa using hne)]
      exact hO.2.2.1 o' m' hm
  · refine counts_same [] hO.2.2.2 (fun k hk => .inl ?_) (fun o' k => ?_) (fun o' => ?_)
    · by_cases h1 : k = .obj o
      · subst h1; simp [txColObj, update] at hk
      · by_cases h2 : k = .stage o
        · subst h2; simp [txColObj, update] at hk
        · by_cases h3 : k = .rc o
          · subst h3; simp [txColObj, update] at hk
          · rwa [hfr k h1 h2 h3] at hk
    · cases k <;> simp only [refersTo, hver, hatt, hast]
    · by_cases hne : o' = o
      · subst hne; rw [hrc0]; simp [txColObj, update, cnt]
      · rw [hfr _ (by simp) (by simp) (by simpa using hne)]

/-! ## Counts when one reference changes -/

/-- The counts stay exact when the references change at one key `k₀` and each count changes by
    exactly that. -/
theorem counts_one {s s' : Store Sid Auth WId UId} (k₀ : Key) (E : List Key)
    (hcnt : ∃ ks, Support s ks ∧ ∀ o, cnt (s (.rc o)) = (ks.filter (refersTo s o)).length)
    (hnew : ∀ k, s' k ≠ none → s k ≠ none ∨ k ∈ E)
    (href : ∀ o k, k ≠ k₀ → refersTo s' o k = refersTo s o k)
    (hrc : ∀ o, cnt (s' (.rc o)) + (if refersTo s o k₀ then 1 else 0) =
      cnt (s (.rc o)) + (if refersTo s' o k₀ then 1 else 0)) :
    ∃ ks, Support s' ks ∧ ∀ o, cnt (s' (.rc o)) = (ks.filter (refersTo s' o)).length := by
  obtain ⟨ks, ⟨hnd, hcov⟩, hc⟩ := hcnt
  refine ⟨addNew ks (k₀ :: E), ⟨addNew_nodup ks _ hnd, fun k hk => ?_⟩, fun o => ?_⟩
  · rw [mem_addNew]
    rcases hnew k hk with h | h
    · exact .inl (hcov k h)
    · exact .inr (List.mem_cons_of_mem _ h)
  · have hk₀ : k₀ ∈ addNew ks (k₀ :: E) := (mem_addNew _ _ _).mpr (.inr (List.mem_cons_self ..))
    have h1 := filter_change_one (refersTo s o) (refersTo s' o) k₀ _ (addNew_nodup ks _ hnd) hk₀
      (fun k _ hne => (href o k hne).symm)
    have h2 : ((addNew ks (k₀ :: E)).filter (refersTo s o)).length = (ks.filter (refersTo s o)).length := by
      apply addNew_filter
      intro e _ hn
      apply refersTo_absent
      cases he : s e with
      | none => rfl
      | some w => exact absurd (hcov e (by rw [he]; simp)) hn
    have h3 := hrc o
    rw [h2, ← hc] at h1
    omega

/-- A referenced object has a positive count. -/
theorem cnt_pos {s : Store Sid Auth WId UId} (hO : ObjsOK s) {o : Id} {k : Key}
    (h : refersTo s o k = true) : 1 ≤ cnt (s (.rc o)) := by
  obtain ⟨ks, ⟨-, hcov⟩, hc⟩ := hO.2.2.2
  have hk : k ∈ ks := hcov k (by
    intro hn; rw [refersTo_absent hn] at h; cases h)
  rw [hc]
  exact filter_len_pos _ ks k hk h

/-- An object with a positive count exists. -/
theorem cnt_pos_blob {s : Store Sid Auth WId UId} (hO : ObjsOK s) {o : Id}
    (h : 1 ≤ cnt (s (.rc o))) : (blobOf (s (.obj o))).isSome := by
  obtain ⟨ks, -, hc⟩ := hO.2.2.2
  rw [hc] at h
  obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos h
  have hr := (List.mem_filter.mp hk).2
  cases k with
  | ver v =>
    simp only [refersTo] at hr
    split at hr
    · rename_i r hv; exact (hO.1 v r hv).2 o (by simpa using hr)
    · cases hr
  | att x =>
    simp only [refersTo] at hr
    split at hr
    · rename_i a st ha hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      exact (hO.2.1 x a ha).2.2 (by rw [hs]; simpa using hr.1) o (by simpa using hr.2)
    · cases hr
  | _ => simp [refersTo] at hr

/-- Count writes `(rc o, f c)` for the counts `rcs` as read. -/
theorem update_rcs (s : Store Sid Auth WId UId) (f : Nat → Nat) (rcs : List (Id × Nat))
    (hr : rcsAsRead s rcs = true) (o : Id) :
    update s (rcs.map fun (o, c) => (Key.rc o, some (Val.count (f c)))) (.rc o) =
      if o ∈ rcs.map Prod.fst then some (.count (f (cnt (s (.rc o))))) else s (.rc o) := by
  induction rcs with
  | nil => simp [update]
  | cons e rcs ih =>
    obtain ⟨o', c⟩ := e
    simp only [rcsAsRead, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [List.map_cons, update, Key.rc.injEq, List.mem_cons]
    by_cases h : o = o'
    · subst h; simp [hr.1]
    · rw [if_neg h, ih hr.2]; have hh : (o = o' ∨ o ∈ List.map Prod.fst rcs) ↔ o ∈ List.map Prod.fst rcs := ⟨fun h1 => h1.resolve_left h, Or.inr⟩
      simp only [hh]

/-- Along a chain, the version at index `i` has depth `i`, and the chain's last version is one
    shallower than the chain is long. -/
theorem chain_depth {s : Store Sid Auth WId UId} :
    ∀ f v l, chain s f v = some l → (∀ i (h : i < l.length), (l[i]'h).2.depth = i) ∧
      ∃ r, verOf (s (.ver v)) = some r ∧ r.depth + 1 = l.length
  | 0, _, _, h => by cases h
  | f + 1, v, l, h => by
    simp only [chain] at h
    split at h
    · cases h
    · rename_i r hr
      split at h
      · split at h
        · rename_i hc; cases h
          refine ⟨fun i hi => ?_, r, hr, by simp [hc.1]⟩
          simp at hi; subst hi; simpa using hc.1
        · cases h
      · split at h
        · cases h
        · rename_i l' hl'
          split at h
          · rename_i hc; cases h
            obtain ⟨ih, -⟩ := chain_depth f _ l' hl'
            refine ⟨fun i hi => ?_, r, hr, by simp [hc.1]⟩
            by_cases hi' : i < l'.length
            · rw [List.getElem_append_left hi']; exact ih i hi'
            · simp at hi
              have : i = l'.length := by omega
              subst this
              simp [hc.1]
          · cases h

/-- The head chain: indices are depths, and the head's version is its last. -/
theorem headChain_depth {s : Store Sid Auth WId UId} {η' : Nat} {l : List (Id × VerRec Sid Auth)}
    (h : headChain s = some (η', l)) {hv : Id} {η : Nat} (hh : headOf (s .head) = some (hv, η)) :
    (∀ i (hi : i < l.length), (l[i]'hi).2.depth = i) ∧
      ∃ rh, verOf (s (.ver hv)) = some rh ∧ rh.depth + 1 = l.length := by
  unfold headChain at h
  rw [hh] at h
  simp only at h
  split at h
  · cases h
  · rename_i rh hrh
    cases hc : chain s (rh.depth + 1) hv with
    | none => rw [hc] at h; cases h
    | some l' =>
      rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact chain_depth _ _ _ hc

/-! ## Version collection -/

theorem valid_colVer (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (hCF : CacheFrame K cacheOK) {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) (v hv : Id) (η : Nat)
    (r : VerRec Sid Auth) (p : Option Id) (rcs : List (Id × Nat))
    (happ : (txColVer (WId := WId) (UId := UId) v hv η r p rcs).applies s = true) :
    SValid K cacheOK ((txColVer v hv η r p rcs).apply s) ∧
      decode K ((txColVer v hv η r p rcs).apply s) = decode K s := by
  have hc := hCF s _ (.colVer v hv η r p rcs) h happ
  rw [apply_of_applies happ] at hc ⊢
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
  have hobjs : rcs.map Prod.fst = r.objs := happ.1.2
  have hrd : rcsAsRead s rcs = true := by
    have := happ.2
    simp only [rcsAsRead, List.all_eq_true] at this ⊢
    intro oc hoc; have := this oc hoc
    rwa [hR _ (List.mem_append_right _ (List.mem_map.mpr ⟨oc, hoc, rfl⟩))] at this
  obtain ⟨rv, hrv, hdv, hov⟩ : ∃ rv, verOf (s (.ver v)) = some rv ∧ rv.depth = r.depth ∧ rv.objs = r.objs := by
    cases h' : verOf (s (.ver v)) with
    | none => rw [h'] at hvr; cases hvr
    | some rv =>
      rw [h'] at hvr; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hvr
      exact ⟨rv, rfl, hvr.1, hvr.2⟩
  obtain ⟨hd, hP, hO, -⟩ := h
  -- Values after the transaction.
  have hW : (txColVer (WId := WId) (UId := UId) v hv η r p rcs).W =
      (Key.ver v, none) :: rcs.map fun (o, c) => (Key.rc o, some (Val.count (c - 1))) := rfl
  have hfr : ∀ k, k ≠ .ver v → (∀ o, k ≠ .rc o) → update s (txColVer v hv η r p rcs).W k = s k := by
    intro k h1 h2
    rw [hW]; simp only [update]; rw [if_neg h1]
    exact update_map_frame _ _ _ _ (fun a _ he => h2 a.1 he.symm)
  have hrc : ∀ o, update s (txColVer (WId := WId) (UId := UId) v hv η r p rcs).W (.rc o) =
      if o ∈ r.objs then some (.count (cnt (s (.rc o)) - 1)) else s (.rc o) := by
    intro o; rw [hW]; simp only [update, reduceCtorEq, ite_false]; rw [update_rcs s (· - 1) rcs hrd o, hobjs]
  have hgone : update s (txColVer (WId := WId) (UId := UId) v hv η r p rcs).W (.ver v) = none := by
    rw [hW]; simp [update]
  have hver : ∀ w, w ≠ v → update s (txColVer v hv η r p rcs).W (.ver w) = s (.ver w) :=
    fun w hw => hfr _ (by simpa using hw) (by simp)
  have hn : ∀ z, update s (txColVer v hv η r p rcs).W (.node z) = s (.node z) :=
    fun z => hfr _ (by simp) (by simp)
  have hatt : ∀ x, update s (txColVer v hv η r p rcs).W (.att x) = s (.att x) :=
    fun x => hfr _ (by simp) (by simp)
  have hast : ∀ x, update s (txColVer v hv η r p rcs).W (.ast x) = s (.ast x) :=
    fun x => hfr _ (by simp) (by simp)
  have hobj : ∀ o, update s (txColVer v hv η r p rcs).W (.obj o) = s (.obj o) :=
    fun o => hfr _ (by simp) (by simp)
  -- `v` is off the head chain.
  have hoffc : ∀ η' l, headChain s = some (η', l) → ∀ e ∈ l, e.1 ≠ v := by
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
  obtain ⟨hdec, hP'⟩ := decpos_keep K hd hP (hfr _ (by simp) (by simp))
    (fun n => hfr _ (by simp) (by simp)) hn (fun η' l hl => ⟨fun e he => hver _ (hoffc η' l hl e he),
      fun rec _ o _ => by simp only [content, hobj]⟩)
  refine ⟨⟨by rw [hdec]; exact hd, hP', ?_, hc⟩, hdec⟩
  refine hO.transfer (fun w r' hr => ?_) hn
    (fun x a ha => by rw [hatt] at ha; rw [hast]; exact ⟨ha, (hO.2.1 x a ha).1, id⟩)
    (fun o hb => .inl (by rwa [hobj])) (fun o m hm => ?_) ?_
  · by_cases hw : w = v
    · subst hw; rw [hgone] at hr; cases hr
    · rwa [hver w hw] at hr
  · rw [hfr _ (by simp) (by simp)] at hm
    obtain ⟨hb, h0⟩ := hO.2.2.1 o m hm
    refine ⟨by rwa [hobj], ?_⟩
    rw [hrc]; split
    · show cnt (some (Val.count (cnt (s (.rc o)) - 1))) = 0
      rw [h0]; rfl
    · exact h0
  · refine counts_one (.ver v) (.ver v :: rcs.map (fun oc => Key.rc oc.1)) hO.2.2.2 (fun k hk => ?_)
      (fun o k hk => ?_) (fun o => ?_)
    · by_cases h1 : k = .ver v
      · exact .inr (by simp [h1])
      · cases k
        case rc o =>
          rw [hrc] at hk
          split at hk
          · rename_i ho
            rw [← hobjs] at ho
            obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp ho
            exact .inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨oc, hoc, rfl⟩))
          · exact .inl hk
        all_goals exact .inl (by rwa [hfr _ h1 (fun o he => by cases he)] at hk)
    · cases k with
      | ver w => simp only [refersTo]; rw [hver w (by intro he; exact hk (by rw [he]))]
      | att x => simp only [refersTo, hatt, hast]
      | _ => rfl
    · have h1 : refersTo s o (.ver v) = r.objs.contains o := by simp [refersTo, hrv, hov]
      have h2 : refersTo (update s (txColVer v hv η r p rcs).W) o (.ver v) = false := by
        simp [refersTo, hgone, verOf]
      rw [h1, h2, hrc]
      by_cases ho : o ∈ r.objs
      · have hpos1 := cnt_pos hO (k := .ver v) (by rw [h1]; simpa using ho)
        rw [if_pos ho]
        have hc1 : r.objs.contains o = true := by simpa using ho
        rw [hc1]
        show cnt (s (.rc o)) - 1 + 1 = cnt (s (.rc o)) + 0
        omega
      · rw [if_neg ho]
        have hc1 : r.objs.contains o = false := by simpa using ho
        rw [hc1]

/-! ## Attempt release and creation -/

theorem valid_colAtt (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (hCF : CacheFrame K cacheOK) {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) (x : Id) (st : Status)
    (rcs : List (Id × Nat))
    (happ : (txColAtt (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) x st rcs).applies s = true) :
    SValid K cacheOK ((txColAtt x st rcs).apply s) ∧ decode K ((txColAtt x st rcs).apply s) = decode K s := by
  have hc := hCF s _ (.colAtt x st rcs) h happ
  rw [apply_of_applies happ] at hc ⊢
  simp only [txColAtt, Txn.applies, Bool.and_eq_true, decide_eq_true_eq] at happ
  have hR : ∀ k ∈ ([.att x, .ast x] ++ rcs.map (fun oc => Key.rc oc.1)),
      restrict s ([.att x, .ast x] ++ rcs.map (fun oc => Key.rc oc.1)) k = s k :=
    fun k hk => by simp only [restrict]; exact if_pos hk
  have hst : statusOf (s (.ast x)) = some st := by
    have := happ.1.1.1; rwa [hR _ (by simp)] at this
  have hfin : st = .committed ∨ st = .failed := happ.1.1.2
  have hao : (attOf (s (.att x))).map (·.objs) = some (rcs.map Prod.fst) := by
    have := happ.1.2; rwa [hR _ (by simp)] at this
  have hrd : rcsAsRead s rcs = true := by
    have := happ.2
    simp only [rcsAsRead, List.all_eq_true] at this ⊢
    intro oc hoc; have := this oc hoc
    rwa [hR _ (List.mem_append_right _ (List.mem_map.mpr ⟨oc, hoc, rfl⟩))] at this
  obtain ⟨a, ha, hobjs⟩ : ∃ a, attOf (s (.att x)) = some a ∧ rcs.map Prod.fst = a.objs := by
    cases h' : attOf (s (.att x)) with
    | none => rw [h'] at hao; cases hao
    | some a => rw [h'] at hao; simp only [Option.map_some, Option.some.injEq] at hao; exact ⟨a, rfl, hao.symm⟩
  obtain ⟨hd, hP, hO, -⟩ := h
  have hW : (txColAtt (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) x st rcs).W =
      (Key.ast x, some (Val.status .released)) :: rcs.map fun (o, c) => (Key.rc o, some (Val.count (c - 1))) := rfl
  have hfr : ∀ k, k ≠ .ast x → (∀ o, k ≠ .rc o) → update s (txColAtt x st rcs).W k = s k := by
    intro k h1 h2
    rw [hW]; simp only [update]; rw [if_neg h1]
    exact update_map_frame _ _ _ _ (fun a _ he => h2 a.1 he.symm)
  have hrc : ∀ o, update s (txColAtt (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) x st rcs).W (.rc o) =
      if o ∈ a.objs then some (.count (cnt (s (.rc o)) - 1)) else s (.rc o) := by
    intro o; rw [hW]; simp only [update, reduceCtorEq, ite_false]; rw [update_rcs s (· - 1) rcs hrd o, hobjs]
  have hrel : update s (txColAtt (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) x st rcs).W (.ast x) =
      some (.status .released) := by rw [hW]; simp [update]
  have hver : ∀ w, update s (txColAtt x st rcs).W (.ver w) = s (.ver w) := fun w => hfr _ (by simp) (by simp)
  have hn : ∀ z, update s (txColAtt x st rcs).W (.node z) = s (.node z) := fun z => hfr _ (by simp) (by simp)
  have hatt : ∀ y, update s (txColAtt x st rcs).W (.att y) = s (.att y) := fun y => hfr _ (by simp) (by simp)
  have hast : ∀ y, y ≠ x → update s (txColAtt x st rcs).W (.ast y) = s (.ast y) :=
    fun y hy => hfr _ (by simpa using hy) (by simp)
  have hobj : ∀ o, update s (txColAtt x st rcs).W (.obj o) = s (.obj o) := fun o => hfr _ (by simp) (by simp)
  obtain ⟨hdec, hP'⟩ := decpos_keep K hd hP (hfr _ (by simp) (by simp))
    (fun n => hfr _ (by simp) (by simp)) hn (fun η' l hl => ⟨fun e _ => hver e.1,
      fun rec _ o _ => by simp only [content, hobj]⟩)
  refine ⟨⟨by rw [hdec]; exact hd, hP', ?_, hc⟩, hdec⟩
  refine hO.transfer (fun w r' hr => by rwa [hver] at hr) hn (fun y a' ha' => ?_)
    (fun o hb => .inl (by rwa [hobj])) (fun o m hm => ?_) ?_
  · rw [hatt] at ha'
    by_cases hy : y = x
    · subst hy; rw [hrel]; exact ⟨ha', rfl, fun h => absurd rfl h⟩
    · rw [hast y hy]; exact ⟨ha', (hO.2.1 y a' ha').1, id⟩
  · rw [hfr _ (by simp) (by simp)] at hm
    obtain ⟨hb, h0⟩ := hO.2.2.1 o m hm
    refine ⟨by rwa [hobj], ?_⟩
    rw [hrc]; split
    · show cnt (some (Val.count (cnt (s (.rc o)) - 1))) = 0
      rw [h0]; rfl
    · exact h0
  · refine counts_one (.att x) (.ast x :: rcs.map (fun oc => Key.rc oc.1)) hO.2.2.2 (fun k hk => ?_)
      (fun o k hk => ?_) (fun o => ?_)
    · by_cases h1 : k = .ast x
      · exact .inr (by simp [h1])
      · cases k
        case rc o =>
          rw [hrc] at hk
          split at hk
          · rename_i ho
            rw [← hobjs] at ho
            obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp ho
            exact .inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨oc, hoc, rfl⟩))
          · exact .inl hk
        all_goals exact .inl (by rwa [hfr _ h1 (fun o he => by cases he)] at hk)
    · cases k with
      | ver w => simp only [refersTo, hver]
      | att y =>
        have hy : y ≠ x := fun he => hk (by rw [he])
        simp only [refersTo, hatt, hast y hy]
      | _ => rfl
    · have h1 : refersTo s o (.att x) = a.objs.contains o := by
        simp only [refersTo, ha, hst]
        rcases hfin with rfl | rfl <;> simp
      have h2 : refersTo (update s (txColAtt (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) x st rcs).W)
          o (.att x) = false := by
        simp only [refersTo, hatt, ha, hrel, statusOf]; simp
      rw [h1, h2, hrc]
      by_cases ho : o ∈ a.objs
      · have hpos1 := cnt_pos hO (k := .att x) (by rw [h1]; simpa using ho)
        rw [if_pos ho]
        have hc1 : a.objs.contains o = true := by simpa using ho
        rw [hc1]
        show cnt (s (.rc o)) - 1 + 1 = cnt (s (.rc o)) + 0
        omega
      · rw [if_neg ho]
        have hc1 : a.objs.contains o = false := by simpa using ho
        rw [hc1]

/-- The object invariant with one new attempt, whose context objects are its objects and whose
    objects exist. -/
theorem ObjsOK.transfer_new {s s' : Store Sid Auth WId UId} (h : ObjsOK s)
    (hver : ∀ v r, verOf (s' (.ver v)) = some r → verOf (s (.ver v)) = some r)
    (hn : ∀ z, s' (.node z) = s (.node z))
    (hatt : ∀ x a, attOf (s' (.att x)) = some a → (attOf (s (.att x)) = some a ∧
      (statusOf (s' (.ast x))).isSome ∧
      (statusOf (s' (.ast x)) ≠ some .released → statusOf (s (.ast x)) ≠ some .released)) ∨
      ((statusOf (s' (.ast x))).isSome ∧ (∀ o ∈ ctxObjs s a.ctx, o ∈ a.objs) ∧
        ∀ o ∈ a.objs, (blobOf (s' (.obj o))).isSome))
    (hblob : ∀ o, (blobOf (s (.obj o))).isSome → (blobOf (s' (.obj o))).isSome)
    (hmark : ∀ o m, markOf (s' (.stage o)) = some m →
      (blobOf (s' (.obj o))).isSome ∧ cnt (s' (.rc o)) = 0)
    (hcnt : ∃ ks, Support s' ks ∧ ∀ o, cnt (s' (.rc o)) = (ks.filter (refersTo s' o)).length) :
    ObjsOK s' := by
  obtain ⟨hV, hA, -, -⟩ := h
  refine ⟨fun v r hr => ?_, fun x a ha => ?_, hmark, hcnt⟩
  · have hr0 := hver v r hr
    obtain ⟨h1, h2⟩ := hV v r hr0
    exact ⟨fun rec hrec o ho => h1 rec hrec o (by rw [← recObjs_congr hn]; exact ho),
      fun o ho => hblob o (h2 o ho)⟩
  · rcases hatt x a ha with ⟨ha0, hst, hrel⟩ | ⟨hst, hctx, hb⟩
    · obtain ⟨-, h1, h2⟩ := hA x a ha0
      exact ⟨hst, fun o ho => h1 o (by rw [← ctxObjs_congr hn]; exact ho),
        fun hnr o ho => hblob o (h2 (hrel hnr) o ho)⟩
    · exact ⟨hst, fun o ho => hctx o (by rw [← ctxObjs_congr hn]; exact ho), fun _ => hb⟩

theorem valid_create (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (hCF : CacheFrame K cacheOK) {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) (x : Id)
    (A : AttRec Sid Auth WId) (rcs : List (Id × Nat)) (hctx : ∀ o ∈ ctxObjs s A.ctx, o ∈ A.objs)
    (happ : (txCreate (UId := UId) x A rcs).applies s = true) :
    SValid K cacheOK ((txCreate x A rcs).apply s) ∧ decode K ((txCreate x A rcs).apply s) = decode K s := by
  have hc := hCF s _ (.create x A rcs) h happ
  rw [apply_of_applies happ] at hc ⊢
  simp only [txCreate, Txn.applies, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
    List.all_eq_true] at happ
  have hR : ∀ k ∈ ([.att x, .ast x] ++ rcs.map (fun oc => Key.rc oc.1)),
      restrict s ([.att x, .ast x] ++ rcs.map (fun oc => Key.rc oc.1)) k = s k :=
    fun k hk => by simp only [restrict]; exact if_pos hk
  have hatt0 : s (.att x) = none := by have := happ.1.1.1.1; rwa [hR _ (by simp)] at this
  have hast0 : s (.ast x) = none := by have := happ.1.1.1.2; rwa [hR _ (by simp)] at this
  have hobjs : rcs.map Prod.fst = A.objs := happ.1.1.2
  have hrd : rcsAsRead s rcs = true := by
    have := happ.1.2
    simp only [rcsAsRead, List.all_eq_true] at this ⊢
    intro oc hoc; have := this oc hoc
    rwa [hR _ (List.mem_append_right _ (List.mem_map.mpr ⟨oc, hoc, rfl⟩))] at this
  have hge : ∀ oc ∈ rcs, 1 ≤ oc.2 := fun oc hoc => by simpa using happ.2 oc hoc
  obtain ⟨hd, hP, hO, -⟩ := h
  have hW : (txCreate (UId := UId) x A rcs).W = [(Key.att x, some (Val.att A)),
      (Key.ast x, some (Val.status .active))] ++
      rcs.map fun (o, c) => (Key.rc o, some (Val.count (c + 1))) := rfl
  have hfr : ∀ k, k ≠ .att x → k ≠ .ast x → (∀ o, k ≠ .rc o) → update s (txCreate (UId := UId) x A rcs).W k = s k := by
    intro k h1 h2 h3
    rw [hW]; simp only [List.cons_append, List.nil_append, update]; rw [if_neg h1, if_neg h2]
    exact update_map_frame _ _ _ _ (fun a _ he => h3 a.1 he.symm)
  have hrc : ∀ o, update s (txCreate (UId := UId) x A rcs).W (.rc o) =
      if o ∈ A.objs then some (.count (cnt (s (.rc o)) + 1)) else s (.rc o) := by
    intro o; rw [hW]; simp only [List.cons_append, List.nil_append, update, reduceCtorEq, ite_false]
    rw [update_rcs s (· + 1) rcs hrd o, hobjs]
  have hA1 : update s (txCreate (UId := UId) x A rcs).W (.att x) = some (.att A) := by rw [hW]; simp [update]
  have hS1 : update s (txCreate (UId := UId) x A rcs).W (.ast x) = some (.status .active) := by rw [hW]; simp [update]
  have hver : ∀ w, update s (txCreate (UId := UId) x A rcs).W (.ver w) = s (.ver w) :=
    fun w => hfr _ (by simp) (by simp) (by simp)
  have hn : ∀ z, update s (txCreate (UId := UId) x A rcs).W (.node z) = s (.node z) :=
    fun z => hfr _ (by simp) (by simp) (by simp)
  have hatt : ∀ y, y ≠ x → update s (txCreate (UId := UId) x A rcs).W (.att y) = s (.att y) :=
    fun y hy => hfr _ (by simpa using hy) (by simp) (by simp)
  have hast : ∀ y, y ≠ x → update s (txCreate (UId := UId) x A rcs).W (.ast y) = s (.ast y) :=
    fun y hy => hfr _ (by simp) (by simpa using hy) (by simp)
  have hobj : ∀ o, update s (txCreate (UId := UId) x A rcs).W (.obj o) = s (.obj o) :=
    fun o => hfr _ (by simp) (by simp) (by simp)
  -- Every object of the new attempt is referenced, so it exists.
  have hAb : ∀ o ∈ A.objs, (blobOf (s (.obj o))).isSome := by
    intro o ho
    rw [← hobjs] at ho
    obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp ho
    apply cnt_pos_blob hO
    have := hge oc hoc
    have hr := hrd
    simp only [rcsAsRead, List.all_eq_true, decide_eq_true_eq] at hr
    rw [hr oc hoc]; exact this
  obtain ⟨hdec, hP'⟩ := decpos_keep K hd hP (hfr _ (by simp) (by simp) (by simp))
    (fun n => hfr _ (by simp) (by simp) (by simp)) hn (fun η' l hl => ⟨fun e _ => hver e.1,
      fun rec _ o _ => by simp only [content, hobj]⟩)
  refine ⟨⟨by rw [hdec]; exact hd, hP', ?_, hc⟩, hdec⟩
  refine hO.transfer_new (fun w r' hr => by rwa [hver] at hr) hn (fun y a' ha' => ?_)
    (fun o hb => by rwa [hobj]) (fun o m hm => ?_) ?_
  · by_cases hy : y = x
    · subst hy
      rw [hA1] at ha'; simp only [attOf, Option.some.injEq] at ha'; subst ha'
      exact .inr ⟨by rw [hS1]; rfl, hctx, fun o ho => by rw [hobj]; exact hAb o ho⟩
    · rw [hatt y hy] at ha'; rw [hast y hy]; exact .inl ⟨ha', (hO.2.1 y a' ha').1, id⟩
  · rw [hfr _ (by simp) (by simp) (by simp)] at hm
    obtain ⟨hb, h0⟩ := hO.2.2.1 o m hm
    refine ⟨by rwa [hobj], ?_⟩
    rw [hrc]; split
    · rename_i ho
      exfalso
      rw [← hobjs] at ho
      obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp ho
      have := hge oc hoc
      have hr := hrd
      simp only [rcsAsRead, List.all_eq_true, decide_eq_true_eq] at hr
      rw [← hr oc hoc, h0] at this; cases this
    · exact h0
  · refine counts_one (.att x) (.att x :: .ast x :: rcs.map (fun oc => Key.rc oc.1)) hO.2.2.2 (fun k hk => ?_)
      (fun o k hk => ?_) (fun o => ?_)
    · by_cases h1 : k = .att x
      · exact .inr (by simp [h1])
      · by_cases h2 : k = .ast x
        · exact .inr (by simp [h2])
        · cases k
          case rc o =>
            rw [hrc] at hk
            split at hk
            · rename_i ho
              rw [← hobjs] at ho
              obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp ho
              exact .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨oc, hoc, rfl⟩)))
            · exact .inl hk
          all_goals exact .inl (by rwa [hfr _ h1 h2 (fun o he => by cases he)] at hk)
    · cases k with
      | ver w => simp only [refersTo, hver]
      | att y =>
        have hy : y ≠ x := fun he => hk (by rw [he])
        simp only [refersTo, hatt y hy, hast y hy]
      | _ => rfl
    · have h1 : refersTo s o (.att x) = false := refersTo_absent hatt0
      have h2 : refersTo (update s (txCreate (UId := UId) x A rcs).W) o (.att x) = A.objs.contains o := by
        simp only [refersTo, hA1, hS1, attOf, statusOf]; simp
      rw [h1, h2, hrc]
      by_cases ho : o ∈ A.objs
      · rw [if_pos ho]
        have hc1 : A.objs.contains o = true := by simpa using ho
        rw [hc1]
        rfl
      · rw [if_neg ho]
        have hc1 : A.objs.contains o = false := by simpa using ho
        rw [hc1]

end Entelia.Engine
