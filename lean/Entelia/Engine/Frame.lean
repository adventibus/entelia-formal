/-
  Entelia Engine — what decoding reads
  Source: `spec/engine.md` E2.4, E4.4.

  `Decode_K(s)` reads the head, the versions on the head's chain, tree nodes, and the contents
  of the objects the chain's records name (`decode_keep`). A Store that agrees with `s` there
  decodes to the same Kernel state, and has the same head chain (`headChain_keep`).
-/

import Entelia.Engine.Agree

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-! ## Resolving reads only named objects -/

theorem Atom.mapB_congr {B B' : Type} {f g : B → B'} :
    ∀ (a : Atom Sid Auth B), (∀ o ∈ a.blobs, f o = g o) → a.mapB f = a.mapB g
  | .hdr _ _ _, _ => rfl
  | .priv a, h => by simp only [Atom.mapB]; rw [Atom.mapB_congr a h]
  | .field _ a, h => by simp only [Atom.mapB]; rw [Atom.mapB_congr a h]
  | .blob b, h => by simp only [Atom.mapB]; rw [h b (by simp [Atom.blobs])]
  | .ref _, _ => rfl
  | .cre _, _ => rfl
  | .sid _, _ => rfl
  | .name _, _ => rfl
  | .ph _, _ => rfl
  | .reg _ _, _ => rfl
  | .proto _, _ => rfl

theorem rowsBag_eq {s s' : Store Sid Auth WId UId} :
    ∀ (rs : List (PAtom Sid Auth × Nat)), (∀ o ∈ rowsObjs rs, content s' o = content s o) →
      rowsBag s' rs = rowsBag s rs
  | [], _ => rfl
  | (a, k) :: rs, h => by
    have h1 : ∀ o ∈ a.blobs, content s' o = content s o :=
      fun o ho => h o (by simp [rowsObjs]; exact .inl ho)
    have h2 : ∀ o ∈ rowsObjs rs, content s' o = content s o :=
      fun o ho => h o (by simp only [rowsObjs] at ho ⊢; simp only [List.flatMap_cons,
        List.mem_append]; exact .inr ho)
    simp only [rowsBag]
    rw [Atom.mapB_congr a h1, rowsBag_eq rs h2]

theorem treeBag_eq {s s' : Store Sid Auth WId UId} (hn : ∀ z, s' (.node z) = s (.node z)) :
    ∀ f z, (∀ o ∈ treeObjs s f z, content s' o = content s o) → treeBag s' f z = treeBag s f z
  | 0, _, _ => rfl
  | f + 1, z, h => by
    simp only [treeBag, hn z]
    simp only [treeObjs] at h
    split
    · rename_i rs hz; rw [hz] at h; exact rowsBag_eq rs h
    · rename_i cs hz
      rw [hz] at h
      simp only at h
      have : ∀ c ∈ cs, treeBag s' f c = treeBag s f c := fun c hc =>
        treeBag_eq hn f c (fun o ho => h o (List.mem_flatMap.mpr ⟨c, hc, ho⟩))
      clear h hz
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.foldr_cons]
        rw [this c (List.mem_cons_self ..), ih (fun c' hc' => this c' (List.mem_cons_of_mem _ hc'))]
    · rfl

theorem resolve_eq {s s' : Store Sid Auth WId UId} (hn : ∀ z, s' (.node z) = s (.node z))
    (v : PVal Sid Auth) (h : ∀ o ∈ pvalObjs s v, content s' o = content s o) :
    resolve s' v = resolve s v := by
  cases v with
  | rows rs => exact rowsBag_eq rs h
  | tree z d => exact treeBag_eq hn (d + 1) z h

/-! ## Records -/

theorem Record.mapH_congr {f g : PVal Sid Auth → Bag Sid Auth}
    (rec : PRec Sid Auth) (h : ∀ v ∈ recVals rec, f v = g v) :
    rec.mapH f = rec.mapH g := by
  obtain ⟨gen, ⟨cre, V, b', W', kind⟩, w, ⟨parts, chans, req⟩⟩ := rec
  have hm : ∀ v, v ∈ recVals ⟨gen, ⟨cre, V, b', W', kind⟩, w, ⟨parts, chans, req⟩⟩ → f v = g v := h
  simp only [recVals, List.mem_append, List.mem_map, List.mem_flatMap] at hm
  have hV : ∀ pv ∈ V, f pv.2 = g pv.2 :=
    fun pv hpv => hm _ (.inl (.inl (.inl (.inl (.inl ⟨pv, hpv, rfl⟩)))))
  have hb : f b' = g b' := hm _ (.inl (.inl (.inl (.inl (.inr (List.mem_singleton_self _))))))
  have hW : ∀ pv ∈ W', f pv.2 = g pv.2 :=
    fun pv hpv => hm _ (.inl (.inl (.inl (.inr ⟨pv, hpv, rfl⟩))))
  have hK := fun v hv => hm v (.inl (.inl (.inr hv)))
  have hS : ∀ st ∈ w, ∀ v ∈ (match st with
      | .comp _ d' => [d'] | .write _ d v => [d, v] | .read _ u v => [u, v]
      | .spawn _ _ v _ _ => [v] | _ => []), f v = g v :=
    fun st hst v hv => hm v (.inl (.inr ⟨st, hst, hv⟩))
  have hR := fun v hv => hm v (.inr hv)
  simp only [Record.mapH, Result.mapH, Gamma.mapH, Record.mk.injEq, Result.mk.injEq,
    Gamma.mk.injEq, true_and]
  refine ⟨⟨List.map_congr_left (fun pv hpv => by rw [hV pv hpv]), hb,
    List.map_congr_left (fun pv hpv => by rw [hW pv hpv]), ?_⟩,
    List.map_congr_left (fun st hst => ?_), ?_⟩
  · cases kind with
    | ord rq =>
      cases rq with
      | none => rfl
      | some d =>
        obtain ⟨via, op⟩ := d
        cases op <;> simp only [Kind.mapH, Option.map_some, ReqOp.mapH] at hK ⊢
        · rw [hK _ (List.mem_singleton_self _)]
        · rw [hK _ (List.mem_singleton_self _)]
    | prov rq g0 b0 => simp only [Kind.mapH] at hK ⊢; rw [hK b0 (List.mem_singleton_self _)]
    | rej rq reason => simp only [Kind.mapH] at hK ⊢; rw [hK reason (List.mem_singleton_self _)]
    | _ => rfl
  · have := hS st hst
    cases st <;> simp only [TStep.mapH] at this ⊢
    · rw [this _ (List.mem_singleton_self _)]
    · rw [this _ (List.mem_cons_self ..), this _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))]
    · rw [this _ (List.mem_cons_self ..), this _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))]
    · rw [this _ (List.mem_singleton_self _)]
  · cases req with
    | none => rfl
    | some i =>
      obtain ⟨rq, tg, op⟩ := i
      cases op <;> simp only [Option.map_some, ReqOp.mapH] at hR ⊢
      · rw [hR _ (List.mem_singleton_self _)]
      · rw [hR _ (List.mem_singleton_self _)]

/-! ## Chains and decoding -/

theorem chain_last {s : Store Sid Auth WId UId} :
    ∀ f v l, chain s f v = some l → ∃ r, (v, r) ∈ l
  | 0, _, _, h => by cases h
  | f + 1, v, l, h => by
    simp only [chain] at h
    split at h
    · cases h
    · rename_i r _
      split at h
      · split at h
        · cases h; exact ⟨r, by simp⟩
        · cases h
      · split at h
        · cases h
        · split at h
          · cases h; exact ⟨r, by simp⟩
          · cases h

theorem chain_keep {s s' : Store Sid Auth WId UId} :
    ∀ f v l, chain s f v = some l → (∀ e ∈ l, s' (.ver e.1) = s (.ver e.1)) → chain s' f v = some l
  | 0, _, _, h, _ => by cases h
  | f + 1, v, l, h, hl => by
    obtain ⟨r0, hr0⟩ := chain_last (f + 1) v l h
    have hv : s' (.ver v) = s (.ver v) := hl _ hr0
    simp only [chain] at h ⊢
    rw [hv]
    split at h
    · cases h
    · rename_i r _
      split at h
      · exact h
      · split at h
        · cases h
        · rename_i l' hl'
          split at h
          · cases h
            rw [chain_keep f _ l' hl' (fun e he => hl e (by simp [he]))]
            simp_all
          · cases h

theorem headChain_keep {s s' : Store Sid Auth WId UId} {η : Nat} {l : List (Id × VerRec Sid Auth)}
    (h : headChain s = some (η, l)) (hh : s' .head = s .head)
    (hl : ∀ e ∈ l, s' (.ver e.1) = s (.ver e.1)) : headChain s' = some (η, l) := by
  unfold headChain at h ⊢
  rw [hh]
  split at h
  · cases h
  · rename_i v η' _
    split at h
    · cases h
    · rename_i r hr
      cases hc : chain s (r.depth + 1) v with
      | none => rw [hc] at h; cases h
      | some l' =>
        rw [hc] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨r0, hr0⟩ := chain_last _ v _ hc
        rw [hl _ hr0, hr]
        simp only
        rw [chain_keep _ v _ hc hl]
        rfl

/-- `Decode_K` reads the head, the head chain's versions, tree nodes, and the contents of the
    objects the chain's records name. -/
theorem decode_keep (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) {s s' : Store Sid Auth WId UId}
    {η : Nat} {l : List (Id × VerRec Sid Auth)} (h : headChain s = some (η, l))
    (hh : s' .head = s .head) (hl : ∀ e ∈ l, s' (.ver e.1) = s (.ver e.1))
    (hn : ∀ z, s' (.node z) = s (.node z))
    (ho : ∀ rec ∈ chainRecs l, ∀ o ∈ recObjs s rec, content s' o = content s o) :
    decode K s' = decode K s := by
  unfold decode
  rw [headChain_keep h hh hl, h]
  simp only [Option.map_some]
  have : (chainRecs l).map (Record.mapH (resolve s')) = (chainRecs l).map (Record.mapH (resolve s)) := by
    apply List.map_congr_left
    intro rec hrec
    apply Record.mapH_congr
    intro v hv
    exact resolve_eq hn v (fun o hov => ho rec hrec o (List.mem_flatMap.mpr ⟨v, hv, hov⟩))
  rw [this]

end Entelia.Engine
