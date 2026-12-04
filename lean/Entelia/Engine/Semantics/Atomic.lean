/-
  Entelia Engine — abstract semantics: atomic results and no duplicate commits (A-T3)
  Source: `spec/engine.md` E3.3, E10.5, E10.8 (S3).

  - **One transaction.** A commit writes the Kernel state, the token and the attempt's status in
    one transaction (`commit_apply`, `commit_sets`): no Store state holds a partial commit.
  - **Per attempt** (`a_T3_attempt`): a commit needs its attempt active (`commit_active`) and
    makes it committed; a status other than active is final under every built transaction
    (`ast_final`, `ast_trace`). So once an attempt has committed or failed, no commit of it
    applies again.
  - **Every applied commit** (`commit_step`) is one Kernel commit of the current state with the
    proposal the Worker sent, for the attempt's job with a stamp current in that state, within
    the attempt's context.
  - **Per job, in the current history** (`job_once`, `a_T3_job`): a commit of job `(cre, ν)`
    adds a record initiated by `cre`, which changes `cre`'s stamp. While that record stays in
    the history, `ν` is not `cre`'s stamp, so no commit of the same job applies. A restore to a
    prefix before the record makes the job current again (E3.3): that is not a duplicate.
-/

import Entelia.Engine.Semantics.Refine

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => AStore Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)
local notation "KM" => KernelModel Id Id (Bag Sid Auth) Sid Auth Nat

/-! ## Status is final once not active -/

theorem statusOf_some {v : Option (Val Sid Auth WId UId)} {st : Status} (h : statusOf v = some st) :
    v = some (.status st) := by
  unfold statusOf at h; split at h <;> simp_all

/-- A commit of attempt `x` applies only while `x` is active and of its Worker. -/
theorem commit_active {x : Id} {k : WId} {τ} {k' : KSt Sid Auth} {s : St}
    (ha : (txCommit (UId := UId) (.worker x k) τ k').applies s = true) :
    s (.ast x) = some (.status .active) := by
  simp only [Txn.applies, txCommit, originOK, attIs, originKeys, Bool.and_eq_true,
    decide_eq_true_eq] at ha
  have := ha.2.2
  rw [restrict_mem (by simp)] at this
  exact statusOf_some this

/-- An applied commit of attempt `x` makes it committed. -/
theorem commit_sets {x : Id} {k : WId} {τ} {k' : KSt Sid Auth} {s : St}
    (ha : (txCommit (UId := UId) (.worker x k) τ k').applies s = true) :
    (txCommit (.worker x k) τ k').apply s (.ast x) = some (.status .committed) := by
  unfold Txn.apply; rw [ha]; simp [txCommit, originW, update]

/-- A status other than active is kept by every built transaction. -/
theorem ast_final {T : TX} (hT : Built T) {s : St} {x : Id} {st : Status}
    (hv : s (.ast x) = some (.status st)) (hst : st ≠ .active) :
    T.apply s (.ast x) = some (.status st) := by
  cases hap : T.applies s
  · rw [notapplied hap]; exact hv
  · cases hT with
    | create y A =>
      by_cases hy : x = y
      · subst hy
        simp only [Txn.applies, txCreate, Bool.and_eq_true, decide_eq_true_eq] at hap
        have h2 := hap.2
        rw [restrict_mem (by simp), hv] at h2; cases h2
      · rw [Txn.apply_frame _ _ (fun w => by simp [txCreate, hy])]; exact hv
    | commit o τ k' =>
      cases o with
      | worker y k =>
        by_cases hy : x = y
        · subst hy; rw [commit_active hap] at hv; cases hv; exact absurd rfl hst
        · rw [Txn.apply_frame _ _ (fun w => by simp [txCommit, originW, hy])]; exact hv
      | user => rw [Txn.apply_frame _ _ (fun w => by simp [txCommit, originW])]; exact hv
    | fail y k =>
      by_cases hy : x = y
      · subst hy
        simp only [Txn.applies, txFail, attIs, Bool.and_eq_true, decide_eq_true_eq] at hap
        have h2 := hap.2
        rw [restrict_mem (by simp), hv] at h2
        simp [statusOf] at h2; exact absurd h2 hst
      · rw [Txn.apply_frame _ _ (fun w => by simp [txFail, hy])]; exact hv
    | read ks => rw [Txn.apply_frame _ _ (fun w => by simp [readTx])]; exact hv
    | assoc κ A => rw [Txn.apply_frame _ _ (fun w => by simp [txAssoc])]; exact hv
    | close κ l => rw [Txn.apply_frame _ _ (fun w => by simp [txClose])]; exact hv
    | restore τ k' κ l => rw [Txn.apply_frame _ _ (fun w => by simp [txRestore])]; exact hv

/-! ## Kernel level: a job does not commit twice in one history -/

/-- A commit of job `(cre, ν)` from `k` to `k₁`: in every state whose journal extends `k₁`'s,
    `ν` is no longer `cre`'s stamp. -/
theorem job_once {K : KM} {k k₁ k₂ : KSt Sid Auth} {r : LRes Sid Auth} {ν : Stamp}
    (hc : CommitOf K k r k₁) (hs : StampAt K k r.cre ν) (hpre : k₁.J <+: k₂.J) :
    ¬ StampAt K k₂ r.cre ν := by
  rintro ⟨i', hν', hch', hlast'⟩
  obtain ⟨i, hν, hch, -⟩ := hs
  obtain ⟨rec, hJ, hrec⟩ : ∃ rec : LRec Sid Auth, k₁.J = k.J ++ [rec] ∧ rec.r.cre = r.cre := by
    cases hc; exact ⟨_, rfl, rfl⟩
  obtain ⟨t, ht⟩ := hpre
  rw [hJ] at ht
  have hn : ChangesAt K k₂.J r.cre (k.J.length + 1) := by
    refine ⟨by rw [← ht]; simp, .inr (.inl ⟨k.J.length, rec, rfl, ?_, hrec⟩)⟩
    rw [← ht]; simp
  have h1 : k.J.length + 1 ≤ i' := by
    rcases Nat.lt_or_ge i' (k.J.length + 1) with hlt | hge
    · exact absurd hn (hlast' _ hlt)
    · exact hge
  have h2 : i ≤ k.J.length := hch.1
  have h3 : i = i' := by
    have := congrArg Prod.fst (hν.symm.trans hν')
    simpa [stampAt] using this
  omega

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- A status other than active, seen anywhere in a run, is the status at its last state. -/
theorem ast_trace : ∀ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)),
    Trace (runtime C W U) (d :: tr) → ∀ d₁ ∈ d :: tr, ∀ x st, st ≠ .active →
    d₁.s (.ast x) = some (.status st) → d.s (.ast x) = some (.status st)
  | [], d, _, d₁, hd₁, x, st, _, hv => by
    simp only [List.mem_singleton] at hd₁; subst hd₁; exact hv
  | d₂ :: tr, d, h, d₁, hd₁, x, st, hst, hv => by
    simp only [List.mem_cons] at hd₁
    rcases hd₁ with rfl | hd₁
    · exact hv
    · have hp := ast_trace tr d₂ h.2 d₁ (by simpa using hd₁) x st hst hv
      rcases built_change C W U h.2 h.1 with he | ⟨T, hT, he⟩
      · rw [he]; exact hp
      · rw [he]; exact ast_final hT hp hst

/-- A-T3, per attempt: once a state of the run shows attempt `x` committed or failed, no commit
    of `x` applies at the last state. -/
theorem a_T3_attempt {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) {d₁} (hd₁ : d₁ ∈ d :: tr) {x : Id} {st : Status}
    (hst : st ≠ .active) (hv : d₁.s (.ast x) = some (.status st)) (k : WId) (τ) (k' : KSt Sid Auth) :
    (txCommit (UId := UId) (.worker x k) τ k').applies d.s = false := by
  cases ha : (txCommit (UId := UId) (.worker x k) τ k').applies d.s
  · rfl
  · have := ast_trace C W U tr d htr d₁ hd₁ x st hst hv
    rw [commit_active ha] at this; cases this; exact absurd rfl hst

variable {C W U}

/-- Every applied commit of an attempt is one Kernel commit of the current state with a
    proposal its Worker sent, for the stored attempt's job, with a stamp current in that state,
    within the attempt's context. -/
theorem commit_step {K : KM} {adm} (hC : Contracts K C adm) {tr} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) (hA : Admitted C W U adm (d :: tr))
    {t : RTag} {x : Id} {k : WId} {τ} {k' : KSt Sid Auth}
    (hp : (⟨.mach .engine, .store, .req t (txCommit (.worker x k) τ k')⟩ : Packet _ _ _ _ _) ∈ d.n)
    (ha : (txCommit (UId := UId) (.worker x k) τ k').applies d.s = true) :
    ∃ (kd : KSt Sid Auth) (A : LAtt Sid Auth WId) (r : LRes Sid Auth) (ev : Ev), cur d.s = some kd ∧ d.s (.att x) = some (.att A) ∧
      A.worker = k ∧ Sent C W U (d :: tr) k x r ev ∧ CommitOf K kd r k' ∧ r.cre = A.job.1 ∧
      StampAt K kd A.job.1 A.job.2 ∧ Covers K kd A r := by
  obtain ⟨ρ, kr, r, ev, A, hρ, hkr, hτ, hA', hAk, hc, hs⟩ := a_T4_commit C W U htr hp
  have hh : d.s .head = some (tokVal τ) := by
    have : headIs (restrict d.s (txCommit (UId := UId) (.worker x k) τ k').R) τ = true := by
      simp only [Txn.applies, txCommit, Bool.and_eq_true] at ha; exact ha.1
    exact headIs_eq (by simp [txCommit]) this
  have hkk := read_is_cur C W U (RJ.trace hC tr d htr hA) hρ hkr hτ hh
  have hadm : ∀ B, some A = some B → adm B.ctx r ev := by
    intro B hB; cases hB; exact hA d List.mem_cons_self k x r ev A hs hA'
  obtain ⟨hcm, hrest⟩ := hC.chk _ _ _ _ _ hc hadm
  obtain ⟨hcre, hst, hcov⟩ := hrest A rfl
  exact ⟨kr, A, r, ev, by simp [cur, kstOf, hkk], hA', hAk, hs, hcm, hcre, hst, hcov⟩

/-- A-T3, per job: if a commit of an attempt of job `j` applied, giving Kernel state `k'`, then
    no commit of an attempt of the same job applies at a later state whose journal still extends
    `k'`'s. -/
theorem a_T3_job {K : KM} {adm} (hC : Contracts K C adm)
    {tr₁ tr₂} {d e : SysState (runtime C W U)}
    (htr₁ : Trace (runtime C W U) (d :: tr₁)) (hA₁ : Admitted C W U adm (d :: tr₁))
    (htr₂ : Trace (runtime C W U) (e :: tr₂)) (hA₂ : Admitted C W U adm (e :: tr₂))
    {t₁ t₂ : RTag} {x y : Id} {k₁ k₂ : WId} {τ₁ τ₂} {k' k'' : KSt Sid Auth}
    (hp₁ : (⟨.mach .engine, .store, .req t₁ (txCommit (.worker x k₁) τ₁ k')⟩ : Packet _ _ _ _ _) ∈ d.n)
    (ha₁ : (txCommit (UId := UId) (.worker x k₁) τ₁ k').applies d.s = true)
    (hp₂ : (⟨.mach .engine, .store, .req t₂ (txCommit (.worker y k₂) τ₂ k'')⟩ : Packet _ _ _ _ _) ∈ e.n)
    (ha₂ : (txCommit (UId := UId) (.worker y k₂) τ₂ k'').applies e.s = true)
    {A B : LAtt Sid Auth WId} (hAx : d.s (.att x) = some (.att A)) (hBy : e.s (.att y) = some (.att B))
    (hj : A.job = B.job) {ke : KSt Sid Auth} (hke : cur e.s = some ke) :
    ¬ k'.J <+: ke.J := by
  obtain ⟨kd, A₁, r, ev, -, hA₁x, -, -, hcm, hcre, hst, -⟩ := commit_step hC htr₁ hA₁ hp₁ ha₁
  obtain ⟨ke₂, B₁, -, -, hke₂, hB₁y, -, -, -, -, hst₂, -⟩ := commit_step hC htr₂ hA₂ hp₂ ha₂
  rw [hAx] at hA₁x; cases hA₁x
  rw [hBy] at hB₁y; cases hB₁y
  rw [hke] at hke₂; cases hke₂
  intro hpre
  rw [← hcre] at hst
  rw [← hj, ← hcre] at hst₂
  exact job_once hcm hst hpre hst₂

end System

end Entelia.Engine.Semantics
