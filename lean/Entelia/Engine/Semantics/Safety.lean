/-
  Entelia Engine — abstract semantics: ownership, attempt records, Execute and commit origin
  Source: `spec/engine.md` E10.5 (A-T1, A-T4), E10.8 (S2).

  From the provenance invariant (`VJ.trace`):
  - **A-T1, ownership** (`a_T1`): every step of a run leaves the Store unchanged or applies a
    transaction the Engine program builds (`Built`); Workers, Users and faults change nothing
    (`fault_store`). Only the Engine may submit, and every request it emits is built.
  - **Attempt records are written once** (`att_mono`, `att_trace`): creation requires the key to
    be absent and no other transaction writes it, so a present record never changes.
  - **A-T4, Execute integrity** (`a_T4_execute`): every `Execute(x, c)` in flight to Worker `k`
    names a stored attempt of `k` whose context is `c`, in the current Store.
  - **A-T4, commit origin** (`a_T4_commit`): a commit for attempt `x` of Worker `k` that applies
    was built by `chk` from a Kernel state and token read in the run, for a `Result(x, r, ev)`
    that `k` sent in the run, and on the attempt `x` stores now, which is `k`'s. With
    `ChkSound` (S3) its record therefore carries the sent proposal.
  None of these needs a contract or a Worker contract.
-/

import Entelia.Engine.Semantics.Prov

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => AStore Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)

/-! ## Built transactions -/

/-- The transactions the Engine program builds. -/
inductive Built : TX → Prop where
  | read (ks) : Built (readTx ks)
  | create (x A) : Built (txCreate x A)
  | commit (o τ k') : Built (txCommit o τ k')
  | fail (x k) : Built (txFail x k)
  | assoc (κ A) : Built (txAssoc κ A)
  | close (κ l) : Built (txClose κ l)
  | restore (τ k' κ l) : Built (txRestore τ k' κ l)

theorem TP.built {C : Conf Sid Auth WId UId} {W U} {tr} {T : TX} (h : TP C W U tr T) : Built T := by
  cases h with
  | read ks => exact .read ks
  | create => exact .create _ _
  | commit => exact .commit _ _ _
  | fail x k => exact .fail x k
  | assoc => exact .assoc _ _
  | close κ l => exact .close κ l
  | restore => exact .restore _ _ _ _

/-! ## Attempt records are written once -/

theorem restrict_mem {s : St} {R : List Key} {k : Key} (h : k ∈ R) : restrict s R k = s k := by
  simp [restrict, h]

theorem update_cons_ne {s : St} {k k' : Key} {v} {Wr : List (Key × Option (Val Sid Auth WId UId))}
    (h : k' ≠ k) : update s ((k, v) :: Wr) k' = update s Wr k' := by
  simp [update, h]

/-- A present attempt record is kept by every built transaction. -/
theorem att_mono {T : TX} (hT : Built T) {s : St} {x : Id} {v} (hv : s (.att x) = some v) :
    T.apply s (.att x) = some v := by
  cases hT with
  | create y A =>
    unfold Txn.apply
    split
    · rename_i ha
      by_cases hy : x = y
      · subst hy
        simp only [Txn.applies, txCreate, Bool.and_eq_true, decide_eq_true_eq] at ha
        rw [restrict_mem (by simp)] at ha
        rw [hv] at ha; cases ha.1
      · simp only [txCreate, update]
        simp [hy, hv]
    · exact hv
  | _ =>
    rw [Txn.apply_frame]
    · exact hv
    · intro w hw
      simp_all [readTx, txCommit, txFail, txAssoc, txClose, txRestore, originW]
      try (rename_i o _ _; cases o <;> simp_all)

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-! ## A-T1: ownership -/

/-- Every step of a run leaves the Store unchanged or applies a built transaction requested by
    the Engine. -/
theorem built_change {tr : List (SysState (runtime C W U))} {d d' : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) (hst : Step (runtime C W U) d d') :
    d'.s = d.s ∨ ∃ T, Built T ∧ d'.s = T.apply d.s := by
  rcases store_change hst with h | ⟨i, t, T, n₁, n₂, hnet, ha, h⟩
  · exact .inl h
  · have hi : i = .engine := ha
    subst hi
    have hv := (VJ.trace C W U tr d htr).2.1 ⟨.mach .engine, .store, .req t T⟩ (by rw [hnet]; simp) rfl
    exact .inr ⟨T, TP.built hv, h⟩

/-- A-T1: only the Engine's built transactions change the Store, and every fault leaves it
    unchanged. -/
theorem a_T1 {tr : List (SysState (runtime C W U))} {d d' : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) (hst : Step (runtime C W U) d d') :
    (d'.s = d.s ∨ ∃ T, Built T ∧ d'.s = T.apply d.s) ∧
    (IsFault (runtime C W U) d d' → d'.s = d.s) :=
  ⟨built_change C W U htr hst, fun hf => fault_store hf⟩

/-- A Store property kept by every built transaction holds at the last state of every run. -/
theorem built_invariant (Q : St → Prop) (hQ : ∀ T s, Built T → Q s → Q (T.apply s))
    (h0 : Q (genesis C.k₀)) :
    ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) (d :: tr) → Q d.s
  | [], d, h => by simp only [Trace] at h; subst h; exact h0
  | d₁ :: tr, d, h => by
    rcases built_change C W U h.2 h.1 with he | ⟨T, hT, he⟩
    · rw [he]; exact built_invariant Q hQ h0 tr d₁ h.2
    · rw [he]; exact hQ T _ hT (built_invariant Q hQ h0 tr d₁ h.2)

/-- Attempt records seen anywhere in a run are present, unchanged, at its last state. -/
theorem att_trace : ∀ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)),
    Trace (runtime C W U) (d :: tr) → ∀ d₁ ∈ d :: tr, ∀ x v, d₁.s (.att x) = some v →
    d.s (.att x) = some v
  | [], d, _, d₁, hd₁, x, v, hv => by
    simp only [List.mem_singleton] at hd₁; subst hd₁; exact hv
  | d₂ :: tr, d, h, d₁, hd₁, x, v, hv => by
    have hprev : d₂.s (.att x) = some v ∨ d₁ = d := by
      simp only [List.mem_cons] at hd₁
      rcases hd₁ with rfl | hd₁
      · exact .inr rfl
      · exact .inl (att_trace tr d₂ h.2 d₁ (by simpa using hd₁) x v hv)
    rcases hprev with hp | rfl
    · rcases built_change C W U h.2 h.1 with he | ⟨T, hT, he⟩
      · rw [he]; exact hp
      · rw [he]; exact att_mono hT hp
    · exact hv

/-! ## A-T4: Execute carries the stored context -/

/-- Every `Execute(x, c)` the Engine has sent to Worker `k`, and still in flight, names a
    stored attempt of `k` with context `c`. -/
theorem a_T4_execute {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) {k : WId} {x : Id} {c : LCtx Sid Auth}
    (hp : (⟨.mach .engine, .mach (.worker k), .msg (.execute x c)⟩ : Packet _ _ _ _ _) ∈ d.n) :
    ∃ A : LAtt Sid Auth WId, d.s (.att x) = some (.att A) ∧ A.worker = k ∧ A.ctx = c := by
  obtain ⟨d₁, hd₁, A, hs, hk, hc⟩ := (VJ.trace C W U tr d htr).2.1 _ hp rfl
  exact ⟨A, att_trace C W U tr d htr d₁ hd₁ x _ hs, hk, hc⟩

/-- The same for an `Execute` still in the Engine's outbox. -/
theorem a_T4_execute_out {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) {xe : EState Sid Auth WId UId}
    (hx : d.p .engine = some xe) {k : WId} {x : Id} {c : LCtx Sid Auth}
    (hp : (.mach (.worker k), .msg (.execute x c)) ∈ xe.out) :
    ∃ A : LAtt Sid Auth WId, d.s (.att x) = some (.att A) ∧ A.worker = k ∧ A.ctx = c := by
  obtain ⟨d₁, hd₁, A, hs, hk, hc⟩ := ((VJ.trace C W U tr d htr).1 xe hx).2.1 _ hp
  exact ⟨A, att_trace C W U tr d htr d₁ hd₁ x _ hs, hk, hc⟩

/-! ## A-T4: every applied commit of an attempt comes from a sent Result -/

theorem attIs_att {ρ : St} {x : Id} {k : WId} {st : Status} (h : attIs ρ x k st = true) :
    ∃ A, attOf (ρ (.att x)) = some A ∧ A.worker = k := by
  simp only [attIs, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, -⟩ := h
  cases hA : attOf (ρ (.att x)) with
  | none => rw [hA] at h1; cases h1
  | some A => rw [hA] at h1; exact ⟨A, rfl, Option.some.inj h1⟩

/-- A commit transaction of an attempt determines its attempt, Worker, token and state: the
    condition, evaluated on a Store where the first one holds, tells them apart. -/
theorem txCommit_worker_inj {x x₀ : Id} {k k₁ : WId} {τ τ₀ : Nat × Nat} {k' k₀ : KSt Sid Auth}
    {A : LAtt Sid Auth WId} (hA : A.worker = k₁)
    (h : txCommit (UId := UId) (.worker x₀ k₁) τ₀ k₀ = txCommit (.worker x k) τ k') :
    x₀ = x ∧ k₁ = k ∧ τ₀ = τ ∧ k₀ = k' := by
  have hR := congrArg Txn.R h
  have hW := congrArg Txn.W h
  simp only [txCommit, originKeys, originW, List.cons_append, List.nil_append, List.cons.injEq,
    Key.att.injEq] at hR hW
  obtain ⟨-, -, rfl, -⟩ := hR
  obtain ⟨hk, -⟩ := hW
  simp only [Prod.mk.injEq, Option.some.injEq, Val.kst.injEq, true_and] at hk
  let ρ₀ : AStore Sid Auth WId UId := fun key =>
    if key = .head then some (tokVal τ₀) else if key = .att x₀ then some (.att A)
    else if key = .ast x₀ then some (.status .active) else none
  have hc := congrArg (fun T => T.cond (restrict ρ₀ T.R)) h
  simp [txCommit, headIs, originOK, originKeys, attIs, ρ₀, restrict, tokOf, attOf, statusOf,
    tokVal, hA] at hc
  exact ⟨rfl, hc.2, hc.1, hk⟩

/-- The provenance of a commit request for attempt `x` of Worker `k`. -/
theorem TP.commit_worker {tr : List (SysState (runtime C W U))} {x : Id} {k : WId} {τ : Nat × Nat}
    {k' : KSt Sid Auth} (h : TP C W U tr (txCommit (.worker x k) τ k')) :
    ∃ ρ kr r ev A, RunRead C W U tr ρ ∧ kstOf (ρ .kst) = some kr ∧ tokOf (ρ .head) = some τ ∧
      attOf (ρ (.att x)) = some A ∧ A.worker = k ∧ C.chk kr (some A) r ev = some k' ∧
      Sent C W U tr k x r ev := by
  generalize hT : txCommit (UId := UId) (.worker x k) τ k' = T at h
  cases h with
  | commit hρ hk hτ hok _hal hc ho =>
    rename_i o τ₀ k₀ ρ kr r ev
    cases o with
    | worker x₀ k₁ =>
      obtain ⟨A, hA, hAk⟩ := attIs_att (st := .active) (by simpa [originOK] using hok)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := txCommit_worker_inj hAk hT.symm
      exact ⟨ρ, kr, r, ev, A, hρ, hk, hτ, hA, hAk, by simpa [originAtt, hA] using hc, ho⟩
    | user l κ A seq input =>
      have := congrArg (fun T => T.W.length) hT; simp [txCommit, originW] at this
  | read ks => have := congrArg (fun T => T.W.length) hT; simp [txCommit, readTx, originW] at this
  | create => have := congrArg (fun T => T.W.length) hT; simp [txCommit, txCreate, originW] at this
  | fail => have := congrArg (fun T => T.W.length) hT; simp [txCommit, txFail, originW] at this
  | assoc => have := congrArg (fun T => T.W.length) hT; simp [txCommit, txAssoc, originW] at this
  | close => have := congrArg (fun T => T.W.length) hT; simp [txCommit, txClose, originW] at this
  | restore => have := congrArg (fun T => T.W.length) hT; simp [txCommit, txRestore, originW] at this

/-- A-T4, commit origin: every commit request for attempt `x` of Worker `k` in flight was built
    by `chk` from a Kernel state and token read in the run, on the attempt `x` stores now (an
    attempt of `k`), for a `Result(x, r, ev)` that `k` sent in the run. -/
theorem a_T4_commit {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) {t : RTag} {x : Id} {k : WId} {τ : Nat × Nat}
    {k' : KSt Sid Auth}
    (hp : (⟨.mach .engine, .store, .req t (txCommit (.worker x k) τ k')⟩ : Packet _ _ _ _ _) ∈ d.n) :
    ∃ ρ kr r ev A, RunRead C W U (d :: tr) ρ ∧ kstOf (ρ .kst) = some kr ∧
      tokOf (ρ .head) = some τ ∧ d.s (.att x) = some (.att A) ∧ A.worker = k ∧
      C.chk kr (some A) r ev = some k' ∧ Sent C W U (d :: tr) k x r ev := by
  have hv := (VJ.trace C W U tr d htr).2.1 _ hp rfl
  obtain ⟨ρ, kr, r, ev, A, hρ, hk, hτ, hA, hAk, hc, hs⟩ := TP.commit_worker C W U hv
  obtain ⟨d₁, hd₁, h₁⟩ := hρ.att hA
  exact ⟨ρ, kr, r, ev, A, hρ, hk, hτ, att_trace C W U tr d htr d₁ hd₁ x _ h₁, hAk, hc, hs⟩

end System

end Entelia.Engine.Semantics
