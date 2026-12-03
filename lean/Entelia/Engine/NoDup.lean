/-
  Entelia Engine — no job commits twice (E-T10, second part)
  Source: `spec/engine.md` E3.3, E4.3, E8.2.

  Version records never change once written (`fid_agree`), so two Store states of a run that
  both define the chain of a version define the same chain (`chain_agree`). Along a run every
  defined chain has distinct jobs, each committed by its executor after its stamp version
  (`JobsOK`, invariant `JJ`):
  - a commit for job `(c, ν)` extends the head chain; its stamp is current at the base
    (`ValStamp`), so no record of `c` follows `ν` on the base chain; an earlier commit of the same
    job would be such a record, after an earlier position of `ν`, and versions on a chain are
    distinct (`stamp_new`);
  - every other version present had its chain defined at some earlier state, which is the same
    chain (`DJ`).
  So no job appears twice on the head chain (`e_T10`, with `e_T10_attempt`).
-/

import Entelia.Engine.Refine

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-! ## Chains -/

/-- The jobs of a chain, in order. -/
def chainJobs (l : List (Id × VerRec Sid Auth)) : List (CreRef × Id) :=
  l.filterMap fun e => e.2.job

/-- A chain whose jobs are distinct, each committed by a record of its executor after a position
    of its stamp version. -/
def JobsOK (l : List (Id × VerRec Sid Auth)) : Prop :=
  (chainJobs l).Nodup ∧
  ∀ j (hj : j < l.length) c ν, (l[j]'hj).2.job = some (c, ν) →
    (∃ rec, (l[j]'hj).2.record = some rec ∧ rec.r.cre = c) ∧
    ∃ i, ∃ hi : i < j, (l[i]'(Nat.lt_trans hi hj)).1 = ν

theorem verOf_some {w : Option (Val Sid Auth WId UId)} {r : VerRec Sid Auth} (h : verOf w = some r) :
    w = some (.ver r) := by
  unfold verOf at h; split at h
  · cases h; rfl
  · cases h

/-- Two Stores that agree on every version present in both define the same chains. -/
theorem chain_agree {s₁ s₂ : Store Sid Auth WId UId}
    (hag : ∀ w x y, s₁ (.ver w) = some x → s₂ (.ver w) = some y → x = y) :
    ∀ f v l l', chain s₁ f v = some l → chain s₂ f v = some l' → l = l'
  | 0, _, _, _, h, _ => by cases h
  | f + 1, v, l, l', h, h' => by
    simp only [chain] at h h'
    split at h
    · cases h
    · rename_i r hr
      split at h'
      · cases h'
      · rename_i r' hr'
        have := hag v _ _ (verOf_some hr) (verOf_some hr')
        cases this
        split at h
        · rename_i hp
          rw [hp] at h'
          simp only at h'
          split at h
          · cases h; split at h' <;> first | (cases h'; rfl) | cases h'
          · cases h
        · rename_i p hp
          rw [hp] at h'
          simp only at h'
          split at h
          · cases h
          · rename_i l₁ hl₁
            split at h'
            · cases h'
            · rename_i l₂ hl₂
              have := chain_agree hag f p l₁ l₂ hl₁ hl₂
              subst this
              split at h
              · cases h; split at h' <;> first | (cases h'; rfl) | cases h'
              · cases h

/-- The last step of a chain whose version has a parent. -/
theorem chain_snoc {s : Store Sid Auth WId UId} {f : Nat} {v : Id} {l : List (Id × VerRec Sid Auth)}
    {r : VerRec Sid Auth} {p : Id} (h : chain s (f + 1) v = some l)
    (hr : verOf (s (.ver v)) = some r) (hp : r.parent = some p) :
    ∃ l', chain s f p = some l' ∧ l'.length = r.depth ∧ l = l' ++ [(v, r)] := by
  simp only [chain, hr, hp] at h
  split at h
  · cases h
  · rename_i l' hl'
    split at h
    · rename_i hc; cases h; exact ⟨l', hl', hc.1, rfl⟩
    · cases h

/-- Versions at distinct positions of a chain are distinct. -/
theorem chain_ids {s : Store Sid Auth WId UId} {f : Nat} {v : Id} {l : List (Id × VerRec Sid Auth)}
    (h : chain s f v = some l) (i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (he : (l[i]'hi).1 = (l[j]'hj).1) : i = j := by
  have h1 := chain_mem f v l h _ (List.getElem_mem hi)
  have h2 := chain_mem f v l h _ (List.getElem_mem hj)
  rw [he, h2] at h1
  have h3 := Option.some.inj h1
  have hd := (chain_depth f v l h).1
  rw [← hd i hi, ← hd j hj, h3]

/-- The head chain is the chain of the head version. -/
theorem headChain_unfold {s : Store Sid Auth WId UId} {η : Nat} {l : List (Id × VerRec Sid Auth)}
    (h : headChain s = some (η, l)) {v : Id} {η' : Nat} (hh : headOf (s .head) = some (v, η')) :
    ∃ r, verOf (s (.ver v)) = some r ∧ chain s (r.depth + 1) v = some l := by
  unfold headChain at h
  rw [hh] at h
  simp only at h
  split at h
  · cases h
  · rename_i r hr
    cases hc : chain s (r.depth + 1) v with
    | none => rw [hc] at h; cases h
    | some l' =>
      rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨r, hr, hc⟩

theorem headChain_of_valid {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat}
    {cacheOK : Store Sid Auth WId UId → Prop} {s : Store Sid Auth WId UId} (h : SValid K cacheOK s) :
    ∃ η l, headChain s = some (η, l) := by
  obtain ⟨⟨k, hk⟩, -⟩ := h
  unfold decode at hk
  cases hc : headChain s with
  | none => rw [hc] at hk; cases hk
  | some p => exact ⟨p.1, p.2, rfl⟩

/-! ## A commit's job is new on the base chain -/

/-- With the job's stamp current at the base, a job is not yet on the base chain. -/
theorem stamp_new (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) {s : Store Sid Auth WId UId}
    {base : Id} {rb : VerRec Sid Auth} {lb : List (Id × VerRec Sid Auth)}
    (hrb : verOf (s (.ver base)) = some rb) (hlb : chain s (rb.depth + 1) base = some lb)
    (hok : JobsOK lb) {c : CreRef} {ν : Id} (hst : StampOK K s base c ν) :
    (c, ν) ∉ chainJobs lb ∧ ∃ i, ∃ hi : i < lb.length, (lb[i]'hi).1 = ν := by
  obtain ⟨r, l, hr, hl, i, hi, hν, -, hlast⟩ := hst
  rw [hrb] at hr; cases hr
  rw [hlb] at hl; cases hl
  refine ⟨?_, i, hi, hν⟩
  intro hm
  obtain ⟨e, he, hej⟩ := List.mem_filterMap.mp hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  obtain ⟨⟨rec, hrec, hcre⟩, i₁, hi₁, hν₁⟩ := hok.2 j hj c ν hej
  have hch : ChangesAt K s lb c j := ⟨hj, .inr (.inl ⟨rec, hrec, hcre⟩)⟩
  have hji : j ≤ i := by
    rcases Nat.lt_or_ge i j with h | h
    · exact absurd hch (hlast j h)
    · exact h
  have := chain_ids hlb i₁ i (by omega) hi (by rw [hν₁, hν])
  omega

theorem chainJobs_snoc (l : List (Id × VerRec Sid Auth)) (e : Id × VerRec Sid Auth) :
    chainJobs (l ++ [e]) = chainJobs l ++ e.2.job.toList := by
  unfold chainJobs
  rw [List.filterMap_append]
  cases h : e.2.job <;> simp [h]

/-- Extending a chain with a version whose job, if any, is new, committed by its executor, after
    a position of its stamp version. -/
theorem JobsOK.snoc {l : List (Id × VerRec Sid Auth)} (hok : JobsOK l) (e : Id × VerRec Sid Auth)
    (hne : ∀ c ν, e.2.job = some (c, ν) → (c, ν) ∉ chainJobs l ∧
      (∃ rec, e.2.record = some rec ∧ rec.r.cre = c) ∧ ∃ i, ∃ hi : i < l.length, (l[i]'hi).1 = ν) :
    JobsOK (l ++ [e]) := by
  refine ⟨?_, ?_⟩
  · rw [chainJobs_snoc]
    cases hj : e.2.job with
    | none => simpa using hok.1
    | some J =>
      obtain ⟨c, ν⟩ := J
      obtain ⟨hn, -, -⟩ := hne c ν hj
      simp only [Option.toList_some]
      refine List.pairwise_append.mpr ⟨hok.1, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      intro hab; subst hab; exact hn ha
  · intro j hj c ν hjob
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j l.length with hjl | hjl
    · rw [List.getElem_append_left hjl] at hjob ⊢
      obtain ⟨h1, i, hi, hν⟩ := hok.2 j hjl c ν hjob
      refine ⟨h1, i, hi, ?_⟩
      rw [List.getElem_append_left (Nat.lt_trans hi hjl)]
      exact hν
    · have hje : j = l.length := by omega
      subst hje
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton] at hjob ⊢
      obtain ⟨-, h1, i, hi, hν⟩ := hne c ν hjob
      refine ⟨h1, i, hi, ?_⟩
      rw [List.getElem_append_left hi]
      exact hν

/-! ## Version writes -/

/-- The version record a commit writes. -/
def commitRec (o : Origin WId UId) (P : Plan Sid Auth) : VerRec Sid Auth :=
  ⟨some P.base, P.depth + 1, some P.record, P.idx, P.rcs.map Prod.fst,
    (match o with | .worker x _ => some x | .user .. => none), P.job⟩

theorem commit_ver {o : Origin WId UId} {v' : Id} {P : Plan Sid Auth} {s : Store Sid Auth WId UId}
    (happ : (txCommit o v' P).applies s = true) (w : Id) :
    (txCommit o v' P).apply s (.ver w) =
      if w = v' then some (.ver (commitRec o P)) else s (.ver w) := by
  unfold Txn.apply
  rw [if_pos happ]
  by_cases hw : w = v'
  · subst hw; simp only [ite_true]; cases o <;> simp [txCommit, update, commitRec]
  · rw [if_neg hw]
    apply update_not_mem
    intro v hv
    simp only [txCommit, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq,
      List.not_mem_nil] at hv
    rcases hv with ((((⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | h1) | h1) | ⟨_, -, h1, -⟩) |
        ⟨_, -, h1, -⟩) | ⟨_, -, h1, -⟩
    · exact hw (Key.ver.inj h1)
    · cases h1
    · cases h1
    · exact h1
    · cases o <;> simp [originW] at h1
    · cases h1
    · cases h1
    · cases h1

theorem commit_head {o : Origin WId UId} {v' : Id} {P : Plan Sid Auth} {s : Store Sid Auth WId UId}
    (happ : (txCommit o v' P).applies s = true) :
    headOf ((txCommit o v' P).apply s .head) = some (v', P.gen) := by
  unfold Txn.apply
  rw [if_pos happ]
  simp [txCommit, update, headOf]

/-- A transaction writing no version keeps every present version. -/
theorem keep_ver {T : Txn Key (Val Sid Auth WId UId)} {s : Store Sid Auth WId UId}
    (hT : ∀ w x, (Key.ver w, some x) ∉ T.W) (w : Id) {r : VerRec Sid Auth}
    (h : verOf (T.apply s (.ver w)) = some r) : T.apply s (.ver w) = s (.ver w) := by
  unfold Txn.apply at h ⊢
  split
  · rename_i happ
    rw [if_pos happ] at h
    rcases update_cases s T.W (.ver w) with hu | ⟨x, hx, hu⟩
    · exact hu
    · rw [hu] at h
      cases x with
      | none => simp [verOf] at h
      | some x => exact absurd hx (hT w x)
  · rfl

theorem tp_cases {C : Conf Sid Auth WId UId} {rd : Store Sid Auth WId UId → Prop}
    {sent : WId → Id → PRes Sid Auth → Ev → Prop} {T : Txn Key (Val Sid Auth WId UId)}
    (hT : TP C rd sent T) :
    (∃ o v' P r ev, T = txCommit o v' P ∧ PlanFrom C rd sent o r ev v' P) ∨
    ∀ w x, (Key.ver w, some x) ∉ T.W := by
  rcases hT with h | ⟨v, η, t, i, κ, l, rs, rfl, -⟩ | ⟨x', A, rcs, rfl, -⟩ | hP
  · exact .inl h
  · exact .inr (fun w x hm => by simp [txRestore] at hm)
  · exact .inr (fun w x hm => by simp [txCreate] at hm)
  · refine .inr (fun w x hm => ?_)
    cases hP <;> simp [readTx, txStage, txStageU, txFail, txAssoc, txClose, txColObj, txColVer,
      txColAtt] at hm

/-! ## The invariant along a run -/

section System
variable (KP : KParams Sid Auth) (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId) (cacheOK : Store Sid Auth WId UId → Prop)
  (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop)

/-- Every chain `s` defines is `JobsOK`. -/
def RJ (s : Store Sid Auth WId UId) : Prop :=
  ∀ v r l, verOf (s (.ver v)) = some r → chain s (r.depth + 1) v = some l → JobsOK l

/-- Every version present in `s` had its chain defined at a state of run `tr`. -/
def DJ (tr : List (SysState (runtime C W U))) (s : Store Sid Auth WId UId) : Prop :=
  ∀ v r, verOf (s (.ver v)) = some r →
    ∃ d₂ ∈ tr, verOf (d₂.s (.ver v)) = some r ∧ ∃ l, chain d₂.s (r.depth + 1) v = some l

/-- The job invariant along run `tr`. -/
def JJ (tr : List (SysState (runtime C W U))) : Prop :=
  ∀ d₁ ∈ tr, RJ d₁.s ∧ DJ C W U tr d₁.s

theorem JJ.genesis : JJ C W U [SysState.init (runtime C W U)] := by
  intro d₁ hd₁
  simp only [List.mem_singleton] at hd₁
  subst hd₁
  have hg : ∀ v r, verOf ((SysState.init (runtime C W U)).s (.ver v)) = some r →
      v = genesisId ∧ r = ⟨none, 0, none, C.idx0, [], none, none⟩ := by
    intro v r hr
    by_cases hv : v = genesisId
    · subst hv
      simp [SysState.init, runtime, genesisStore, update, verOf] at hr
      exact ⟨rfl, hr.symm⟩
    · have : genesisStore (WId := WId) (UId := UId) C.idx0 C.cache0 (.ver v) = none := by
        simp only [genesisStore, List.cons_append, update, reduceCtorEq, ite_false,
          Key.ver.injEq, hv, List.nil_append]
        rw [update_map_frame _ _ _ _ (by simp)]
      change verOf (genesisStore C.idx0 C.cache0 (.ver v)) = some r at hr
      rw [this] at hr; simp [verOf] at hr
  refine ⟨?_, ?_⟩
  · intro v r l hr hl
    obtain ⟨rfl, rfl⟩ := hg v r hr
    simp only [chain, hr] at hl
    simp at hl
    subst hl
    refine ⟨by simp [chainJobs], ?_⟩
    intro j hj c ν hjob
    simp at hj; subst hj; simp at hjob
  · intro v r hr
    obtain ⟨rfl, rfl⟩ := hg v r hr
    refine ⟨_, List.mem_singleton_self _, hr, ?_⟩
    simp only [chain, hr]
    simp

/-- One step keeps the job invariant. -/
theorem JJ.step (hC : Contracts KP.model C cacheOK adm) (hA : Admitted C W U adm)
    {d₀ d' : SysState (runtime C W U)} {rest : List (SysState (runtime C W U))}
    (htr : Trace (runtime C W U) (d₀ :: rest)) (hst : Step (runtime C W U) d₀ d')
    (h : JJ C W U (d₀ :: rest)) : JJ C W U (d' :: d₀ :: rest) := by
  have htr' : Trace (runtime C W U) (d' :: d₀ :: rest) := ⟨hst, htr⟩
  have hd₀ := trace_reach C W U _ htr d₀ (List.mem_cons_self ..)
  have hd' := trace_reach C W U _ htr' d' (List.mem_cons_self ..)
  have hv := e_T6 KP C W U cacheOK adm hC hA d₀ hd₀
  have hv' := e_T6 KP C W U cacheOK adm hC hA d' hd'
  have hVJ := VJ.trace C W U _ d₀ htr rfl
  have hag : ∀ d₁ ∈ d' :: d₀ :: rest, ∀ w x y, d₁.s (.ver w) = some x → d'.s (.ver w) = some y →
      x = y := fun d₁ hd₁ w x y hx hy =>
    fid_agree C W U _ d' htr' rfl (.ver w) rfl d₁ d' hd₁ (List.mem_cons_self ..) x y hx hy
  -- old states keep their facts, with the longer run
  have hold : ∀ d₁ ∈ d₀ :: rest, RJ d₁.s ∧ DJ C W U (d' :: d₀ :: rest) d₁.s := by
    intro d₁ hd₁
    obtain ⟨h1, h2⟩ := h d₁ hd₁
    refine ⟨h1, fun v r hr => ?_⟩
    obtain ⟨d₂, hd₂, h3⟩ := h2 v r hr
    exact ⟨d₂, List.mem_cons_of_mem _ hd₂, h3⟩
  -- a version present in `d'` with the record it had in `d₀`
  have hkept : ∀ v r, verOf (d'.s (.ver v)) = some r → d'.s (.ver v) = d₀.s (.ver v) →
      (∃ d₂ ∈ d' :: d₀ :: rest, verOf (d₂.s (.ver v)) = some r ∧ ∃ l, chain d₂.s (r.depth + 1) v = some l) ∧
      ∀ l, chain d'.s (r.depth + 1) v = some l → JobsOK l := by
    intro v r hr he
    rw [he] at hr
    obtain ⟨d₂, hd₂, hr₂, l₂, hl₂⟩ := (h d₀ (List.mem_cons_self ..)).2 v r hr
    refine ⟨⟨d₂, List.mem_cons_of_mem _ hd₂, hr₂, l₂, hl₂⟩, fun l hl => ?_⟩
    have := chain_agree (hag d₂ (List.mem_cons_of_mem _ hd₂)) _ v l₂ l hl₂ hl
    subst this
    exact (h d₂ hd₂).1 v r l₂ hr₂ hl₂
  have hnew : RJ d'.s ∧ DJ C W U (d' :: d₀ :: rest) d'.s := by
    rcases e_T2 C W U d₀ d' hst with hs | ⟨t, T, n₁, n₂, hn, hs⟩
    · refine ⟨fun v r l hr hl => (hkept v r hr (by rw [hs])).2 l hl,
        fun v r hr => (hkept v r hr (by rw [hs])).1⟩
    have hT : TP C (RunRead C W U (d₀ :: rest)) (Sent C W U (d₀ :: rest)) T :=
      hVJ.2.1 ⟨.mach .engine, .store, .req t T⟩ (by rw [hn]; simp) rfl t T rfl
    rcases tp_cases hT with ⟨o, v', P, r, ev, rfl, hp⟩ | hnv
    · by_cases happ : (txCommit o v' P).applies d₀.s = true
      case neg =>
        have hs' : d'.s = d₀.s := by rw [hs, apply_of_not_applies happ]
        exact ⟨fun v r l hr hl => (hkept v r hr (by rw [hs'])).2 l hl,
          fun v r hr => (hkept v r hr (by rw [hs'])).1⟩
      have hver := commit_ver happ
      rw [← hs] at hver
      have hhead := commit_head happ
      rw [← hs] at hhead
      -- the new version's chain is defined: `d'` is valid and its head is `v'`
      obtain ⟨η', l', hl'⟩ := headChain_of_valid hv'
      obtain ⟨r', hr', hcl'⟩ := headChain_unfold hl' hhead
      have hr'e : r' = commitRec o P := by
        rw [hver v', if_pos rfl] at hr'; simp [verOf] at hr'; exact hr'.symm
      subst hr'e
      refine ⟨fun v r l hr hl => ?_, fun v r hr => ?_⟩
      · by_cases hvv : v = v'
        · subst v
          rw [hr'] at hr; cases hr
          -- the base chain
          have happT := happ
          simp only [txCommit, Txn.applies, Bool.and_eq_true] at happ
          have hb : headOf (d₀.s .head) = some (P.base, P.gen) := by
            have := happ.1.1.1.1.1.1; simpa [restrict] using this
          have hv'0 : verOf (d₀.s (.ver v')) = none := by
            have := happ.1.1.1.1.1.2; simpa [restrict, Option.isNone_iff_eq_none] using this
          obtain ⟨η₀, lb, hlb₀⟩ := headChain_of_valid hv
          obtain ⟨rb, hrb, hlb⟩ := headChain_unfold hlb₀ hb
          obtain ⟨l₁, hl₁, hlen, rfl⟩ := chain_snoc hl hr' rfl
          have hbv : P.base ≠ v' := by
            intro he; rw [he, hv'0] at hrb; cases hrb
          have hrb' : verOf (d'.s (.ver P.base)) = some rb := by
            rw [hver, if_neg hbv]; exact hrb
          obtain ⟨-, rb₁, hrb₁, hlen₁⟩ := chain_depth _ _ _ hl₁
          rw [hrb'] at hrb₁; cases hrb₁
          have hlbne : ∀ e ∈ lb, d'.s (.ver e.1) = d₀.s (.ver e.1) := by
            intro e he
            rw [hver, if_neg]
            intro hev
            have := chain_mem _ _ _ hlb e he
            rw [hev, hv'0] at this; cases this
          have hlb' := chain_keep _ _ _ hlb (fun e he => hlbne e he)
          have hcd : (commitRec o P).depth = P.depth + 1 := rfl
          have hdep : P.depth = rb.depth := by rw [hcd] at hlen; omega
          have hl₁' : chain d'.s (rb.depth + 1) P.base = some l₁ := by
            rw [← hdep, ← hcd]; exact hl₁
          rw [hl₁'] at hlb'; cases hlb'
          have hokb : JobsOK lb := (h d₀ (List.mem_cons_self ..)).1 P.base rb lb hrb hlb
          refine hokb.snoc _ ?_
          intro c ν hjob
          simp only [commitRec] at hjob
          cases o with
          | user l κ A seq inp =>
            have := happ.1.1.1.1.2
            simp only [originOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
            rw [this.2] at hjob; cases hjob
          | worker x k =>
            obtain ⟨rs, hans, hrs, -⟩ := hp
            have hS := hist_run KP C W U cacheOK _ d₀ htr rfl
              (trace_valid KP C W U cacheOK adm hC hA _ htr)
            have hd₀s : runS C W U (d₀ :: rest) d₀.s := ⟨d₀, List.mem_cons_self .., rfl⟩
            have hrf := readFrom_run C W U _ rs hrs
            obtain ⟨A, hA, hj, hcre, -⟩ := hC.window _ d₀.s x k r ev v' rs P hS hd₀s hrf hans happT
            obtain ⟨A₂, hA₂, hst⟩ := hC.stamp _ d₀.s x k r ev v' rs P hS hd₀s hrf hans happT
            rw [hA] at hA₂; cases hA₂
            rw [hj] at hjob
            have hjc : A.job = (c, ν) := Option.some.inj hjob
            rw [hjc] at hst hcre
            obtain ⟨hn, hi⟩ := stamp_new KP.model hrb hlb hokb hst
            exact ⟨hn, ⟨P.record, rfl, by rw [hcre]⟩, hi⟩
        · exact (hkept v r hr (by rw [hver, if_neg hvv])).2 l hl
      · by_cases hvv : v = v'
        · subst v
          rw [hr'] at hr; cases hr
          exact ⟨d', List.mem_cons_self .., hr', l', hcl'⟩
        · exact (hkept v r hr (by rw [hver, if_neg hvv])).1
    · have hk : ∀ w r, verOf (d'.s (.ver w)) = some r → d'.s (.ver w) = d₀.s (.ver w) := by
        intro w r hr; rw [hs] at hr ⊢; exact keep_ver hnv w hr
      exact ⟨fun v r l hr hl => (hkept v r hr (hk v r hr)).2 l hl,
        fun v r hr => (hkept v r hr (hk v r hr)).1⟩
  intro d₁ hd₁
  simp only [List.mem_cons] at hd₁
  rcases hd₁ with rfl | hd₁
  · exact hnew
  · exact hold d₁ (List.mem_cons.mpr hd₁)

/-- Every run satisfies the job invariant. -/
theorem JJ.trace (hC : Contracts KP.model C cacheOK adm) (hA : Admitted C W U adm) :
    ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) tr → tr.head? = some d →
      JJ C W U tr := by
  intro tr
  induction tr with
  | nil => intro d h; exact absurd h id
  | cons d' rest ih =>
    intro d htr hh
    cases rest with
    | nil =>
      have h0 : d' = SysState.init (runtime C W U) := htr
      subst h0
      exact JJ.genesis C W U
    | cons d₀ rest' =>
      obtain ⟨hst, htr'⟩ := htr
      exact JJ.step KP C W U cacheOK adm hC hA htr' hst (ih d₀ htr' rfl)

/-- E-T10: recovery safety. At most one version per attempt, and along the head's chain no job
    commits twice. -/
theorem e_T10 : E_T10 KP C W U cacheOK adm := by
  intro hC hA d hd
  refine ⟨e_T10_attempt C W U d hd, fun η l hl => ?_⟩
  obtain ⟨tr, htr, hh⟩ := reach_trace C W U d hd
  have hdt : d ∈ tr := by
    cases tr with
    | nil => cases hh
    | cons d' _ => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact List.mem_cons_self ..
  have hRJ := (JJ.trace KP C W U cacheOK adm hC hA tr d htr hh d hdt).1
  cases hhd : headOf (d.s .head) with
  | none => simp [headChain, hhd] at hl
  | some p =>
    obtain ⟨v, η'⟩ := p
    obtain ⟨r, hr, hc⟩ := headChain_unfold hl hhd
    exact (hRJ v r l hr hc).1

end System

end Entelia.Engine
