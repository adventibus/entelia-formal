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
  have hz : ∀ k ∈ ks, refersTo s o k = false := by
    intro k hk
    have : (ks.filter (refersTo s o)).length = 0 := by rw [← hc]; exact h0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at this
    simpa using this k hk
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
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      rcases this with h | h
      · exact hst (by rw [h])
      · simp [ho] at h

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

end Entelia.Engine
