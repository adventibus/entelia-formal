/-
  Entelia Engine — abstract semantics: recovery and restore (A-T8, A-T9)
  Source: `spec/engine.md` E10.5 (A-T8, A-T9), E10.8 (S6).

  Runs are built explicitly, step by step, from single steps of the Engine, the Store and a
  Worker (`eng_*`, `store_head`, `wk_*`), each leaving the other machines unchanged; a Store
  round trip of the Engine is `round_trip`.
  - **A validation round** (`val_round`): from any state, restored or not, where the Engine is
    up, an attempt is active, and its Worker's `Result` is in flight, if `chk` accepts at the
    current Kernel state then some run commits the checked state. If `chk` rejects, the round
    requests no commit and fails the origin (`onVal_reject`); and every commit that applies is a
    commit of the current state (`commit_step`, S3). So after a restore an active attempt
    commits exactly when `chk` accepts at the restored state.
  - **Start** (`start_exec`): with a fresh next identifier, some run creates the attempt from
    `ctx`'s draft and sends `Execute` with the stored context.
  - **A-T8, recovery as a possibility** (`a_T8`): from any state of any run, after any faults,
    where the Engine is up with a fresh next identifier, an executor is live and a Worker is up
    and would answer with an admissible result, some run commits a new record of that executor.
    Eventual progress under fairness is not claimed (E7.5).
  - **A-T9, restore follows the request** (`a_T9`): a restore that applies restores the current
    Kernel state to the prefix of exactly the length a User asked for in a `Restore(κ, i)`, on
    an operator connection of that User; it is one Kernel restore. The provenance invariant
    records every User message (`USent`) and the operator connection read (`OpRead`).
-/

import Entelia.Engine.Semantics.Boundary
import Entelia.Engine.Semantics.Arrival

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-! ## Runs of any length -/

section Steps
variable {I Msg Tag Key' Val' : Type} [DecidableEq I] [DecidableEq Key']

/-- Steps of a system, any number of them. -/
inductive Steps (D : System I Msg Tag Key' Val') : SysState D → SysState D → Prop where
  | refl (d : SysState D) : Steps D d d
  | step {d d₁ d₂ : SysState D} : Step D d d₁ → Steps D d₁ d₂ → Steps D d d₂

theorem Steps.trans {D : System I Msg Tag Key' Val'} {d₁ d₂ d₃ : SysState D}
    (h₁ : Steps D d₁ d₂) (h₂ : Steps D d₂ d₃) : Steps D d₁ d₃ := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

theorem Steps.single {D : System I Msg Tag Key' Val'} {d d' : SysState D} (h : Step D d d') :
    Steps D d d' := .step h (.refl _)

/-- A run extended by steps is a run. -/
theorem Steps.trace {D : System I Msg Tag Key' Val'} {d d' : SysState D} (h : Steps D d d') :
    ∀ {tr}, Trace D (d :: tr) → ∃ tr', Trace D (d' :: tr') := by
  induction h with
  | refl d => intro tr htr; exact ⟨tr, htr⟩
  | step hs _ ih => intro tr htr; exact ih (tr := _ :: tr) ⟨hs, htr⟩

end Steps

/-- Internal steps of a machine, any number of them. -/
inductive TauStar (M : RMachine Sid Auth WId UId) : M.X → M.X → Prop where
  | refl (y : M.X) : TauStar M y y
  | step {y y' y'' : M.X} : M.tau y y' → TauStar M y' y'' → TauStar M y y''

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

local notation "St" => AStore Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)

/-- Only the Engine moved: every other machine keeps its state. -/
def EFrame (d d' : SysState (runtime C W U)) : Prop := ∀ j, j ≠ Mid.engine → d'.p j = d.p j

/-- Only Worker `w` moved. -/
def WFrame (w : WId) (d d' : SysState (runtime C W U)) : Prop :=
  ∀ j, j ≠ Mid.worker w → d'.p j = d.p j

/-! ## Single steps of the Engine, the Store and a Worker -/

variable {C W U}

theorem eng_local {d : SysState (runtime C W U)} {x x' : EState Sid Auth WId UId}
    (hx : d.p .engine = some x) (ht : (engineMachine C).tau x x') :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p .engine = some x' ∧ d'.s = d.s ∧ d'.n = d.n ∧
      EFrame C W U d d' :=
  ⟨_, Step.local (D := runtime C W U) (i := Mid.engine) (x := x) (x' := x') hx ht, by simp [upd] <;> rfl, rfl, rfl,
    fun j hj => by show upd d.p Mid.engine (some x') j = d.p j; exact upd_ne d.p _ hj⟩

theorem eng_act {d : SysState (runtime C W U)} {x : EState Sid Auth WId UId}
    (hx : d.p .engine = some x) (ch : Choice WId) :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p .engine = some (act x ch) ∧ d'.s = d.s ∧ d'.n = d.n ∧
      EFrame C W U d d' := eng_local hx (.inr ⟨ch, rfl⟩)

theorem eng_handle {d : SysState (runtime C W U)} {x : EState Sid Auth WId UId}
    (hx : d.p .engine = some x) {i : List (Addr (Mid WId UId) × RContent Sid Auth WId UId)} {e}
    (hi : x.inbox = i ++ [e]) :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p .engine = some (handle C { x with inbox := i } e) ∧
      d'.s = d.s ∧ d'.n = d.n ∧ EFrame C W U d d' :=
  eng_local hx (.inl ⟨i, e, [], hi, by simp⟩)

theorem eng_send {d : SysState (runtime C W U)} {x : EState Sid Auth WId UId}
    (hx : d.p .engine = some x) {a c o} (ho : x.out = (a, c) :: o) :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p .engine = some { x with out := o } ∧ d'.s = d.s ∧
      d'.n = ⟨.mach .engine, a, c⟩ :: d.n ∧ EFrame C W U d d' :=
  ⟨_, Step.send (D := runtime C W U) (i := Mid.engine) (x := x) (x' := { x with out := o }) (a := a) (c := c) hx
      (show (engineMachine C).snd x a c { x with out := o } from ⟨[], o, by simpa using ho, rfl⟩),
    by simp [upd] <;> rfl, rfl, rfl,
    fun j hj => by show upd d.p Mid.engine (some _) j = d.p j; exact upd_ne d.p _ hj⟩

theorem eng_recv {d : SysState (runtime C W U)} {x : EState Sid Auth WId UId}
    (hx : d.p .engine = some x) {a c n₁ n₂} (hn : d.n = n₁ ++ ⟨a, .mach .engine, c⟩ :: n₂) :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p .engine = some { x with inbox := x.inbox ++ [(a, c)] } ∧
      d'.s = d.s ∧ d'.n = n₁ ++ n₂ ∧ EFrame C W U d d' :=
  ⟨_, Step.recv (D := runtime C W U) (j := Mid.engine) (y := x) (y' := { x with inbox := x.inbox ++ [(a, c)] }) hn hx
      (show (engineMachine C).rcv x a c { x with inbox := x.inbox ++ [(a, c)] } from rfl),
    by simp [upd] <;> rfl, rfl, rfl,
    fun j hj => by show upd d.p Mid.engine (some _) j = d.p j; exact upd_ne d.p _ hj⟩

theorem store_head {d : SysState (runtime C W U)} {t : RTag} {T : TX} {n}
    (hn : d.n = ⟨.mach .engine, .store, .req t T⟩ :: n) :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p = d.p ∧ d'.s = T.apply d.s ∧
      d'.n = ⟨.store, .mach .engine, .resp t (T.resp d.s)⟩ :: n :=
  ⟨_, Step.store (n₁ := []) (by simpa using hn) rfl, rfl, rfl, rfl⟩

theorem wk_local {d : SysState (runtime C W U)} {w : WId} {y y' : (W w).X}
    (hy : d.p (.worker w) = some y) (ht : (W w).tau y y') :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p (.worker w) = some y' ∧ d'.s = d.s ∧ d'.n = d.n ∧
      WFrame C W U w d d' :=
  ⟨_, Step.local (D := runtime C W U) (i := Mid.worker w) (x := y) (x' := y') hy ht, by simp [upd] <;> rfl, rfl, rfl,
    fun j hj => by show upd d.p (Mid.worker w) (some _) j = d.p j; exact upd_ne d.p _ hj⟩

theorem wk_star {w : WId} {y y' : (W w).X} (h : TauStar (W w) y y') :
    ∀ {d : SysState (runtime C W U)}, d.p (.worker w) = some y →
    ∃ d', Steps (runtime C W U) d d' ∧ d'.p (.worker w) = some y' ∧ d'.s = d.s ∧ d'.n = d.n ∧
      WFrame C W U w d d' := by
  induction h with
  | refl y => intro d hy; exact ⟨d, .refl _, hy, rfl, rfl, fun _ _ => rfl⟩
  | step ht _ ih =>
    intro d hy
    obtain ⟨d₁, h₁, hy₁, hs₁, hn₁, hf₁⟩ := wk_local hy ht
    obtain ⟨d₂, h₂, hy₂, hs₂, hn₂, hf₂⟩ := ih hy₁
    exact ⟨d₂, .step h₁ h₂, hy₂, hs₂.trans hs₁, hn₂.trans hn₁,
      fun j hj => (hf₂ j hj).trans (hf₁ j hj)⟩

theorem wk_send {d : SysState (runtime C W U)} {w : WId} {y y' : (W w).X} {a c}
    (hy : d.p (.worker w) = some y) (ht : (W w).snd y a c y') :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p (.worker w) = some y' ∧ d'.s = d.s ∧
      d'.n = ⟨.mach (.worker w), a, c⟩ :: d.n ∧ WFrame C W U w d d' :=
  ⟨_, Step.send (D := runtime C W U) (i := Mid.worker w) (x := y) (x' := y') (a := a) (c := c) hy ht, by simp [upd] <;> rfl, rfl, rfl,
    fun j hj => by show upd d.p (Mid.worker w) (some _) j = d.p j; exact upd_ne d.p _ hj⟩

theorem wk_recv {d : SysState (runtime C W U)} {w : WId} {y y' : (W w).X} {a c n₁ n₂}
    (hy : d.p (.worker w) = some y) (hn : d.n = n₁ ++ ⟨a, .mach (.worker w), c⟩ :: n₂)
    (ht : (W w).rcv y a c y') :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p (.worker w) = some y' ∧ d'.s = d.s ∧
      d'.n = n₁ ++ n₂ ∧ WFrame C W U w d d' :=
  ⟨_, Step.recv (D := runtime C W U) (j := Mid.worker w) (y := y) (y' := y') hn hy ht, by simp [upd] <;> rfl, rfl, rfl,
    fun j hj => by show upd d.p (Mid.worker w) (some _) j = d.p j; exact upd_ne d.p _ hj⟩

/-! ## A Store round trip of the Engine -/

/-- The Engine sends the request at the head of its outbox, the Store answers, and the Engine
    receives and handles the response. -/
theorem round_trip {d : SysState (runtime C W U)} {x : EState Sid Auth WId UId}
    (hx : d.p .engine = some x) {t : RTag} {T : TX} {o} (ho : x.out = (.store, .req t T) :: o) :
    ∃ d', Steps (runtime C W U) d d' ∧
      d'.p .engine = some (handle C { x with out := o } (.store, .resp t (T.resp d.s))) ∧
      d'.s = T.apply d.s ∧ d'.n = d.n ∧ EFrame C W U d d' := by
  obtain ⟨d₁, s₁, hx₁, hs₁, hn₁, hf₁⟩ := eng_send hx ho
  obtain ⟨d₂, s₂, hp₂, hs₂, hn₂⟩ := store_head (d := d₁) hn₁
  have hx₂ : d₂.p .engine = some { x with out := o } := by rw [hp₂]; exact hx₁
  obtain ⟨d₃, s₃, hx₃, hs₃, hn₃, hf₃⟩ := eng_recv hx₂ (n₁ := []) (by rw [hn₂]; rfl)
  obtain ⟨d₄, s₄, hx₄, hs₄, hn₄, hf₄⟩ := eng_handle hx₃ (i := x.inbox) rfl
  refine ⟨d₄, .step s₁ (.step s₂ (.step s₃ (.single s₄))), ?_, ?_, ?_, ?_⟩
  · rw [hx₄, hs₁]
  · rw [hs₄, hs₃, hs₂, hs₁]
  · rw [hn₄, hn₃]; rfl
  · intro j hj
    rw [hf₄ j hj, hf₃ j hj, hp₂, hf₁ j hj]

/-- Handling the response to a pending request continues its purpose. -/
theorem handle_resp (x : EState Sid Auth WId UId) {n : Nat} {π} (hπ : x.pend n = some π) (res) :
    handle C x (.store, .resp (x.ι, n) res) = onResp C (x.drop n) π res := by
  simp [Semantics.handle, Semantics.takePend, hπ]

/-- The same, with the tag given. -/
theorem handle_resp' (x : EState Sid Auth WId UId) {ι n : Nat} {π} (hι : x.ι = ι)
    (hπ : x.pend n = some π) (res) :
    handle C x (.store, .resp (ι, n) res) = onResp C (x.drop n) π res := by
  subst hι; exact handle_resp x hπ res

theorem req_pend' (y : EState Sid Auth WId UId) (π) (T : TX) (o) {n : Nat} (hn : y.seq = n) :
    ({ y.req π T with out := o } : EState Sid Auth WId UId).pend n = some π := by
  subst hn; simp [EState.req]

theorem req_pend (y : EState Sid Auth WId UId) (π) (T : TX) (o) :
    ({ y.req π T with out := o } : EState Sid Auth WId UId).pend y.seq = some π := by
  simp [EState.req]

/-- A validation round with the reads `ρ` requests the commit when the check accepts. -/
theorem onVal_commit (z : EState Sid Auth WId UId) {ρ : St} {o : Origin WId UId} {r ev k τ k'}
    (hk : kstOf (ρ .kst) = some k) (hτ : tokOf (ρ .head) = some τ) (hok : originOK ρ o = true)
    (hal : allocCur C k o = true) (hc : C.chk k (originAtt ρ o) r ev = some k') :
    onVal C z ρ o r ev = z.req (.commit o r ev) (txCommit o τ k') := by
  simp [Semantics.onVal, hk, hτ, hok, hal, hc]

/-- A-T9: a validation round requests no commit when the check rejects: it fails the origin. -/
theorem onVal_reject (z : EState Sid Auth WId UId) {ρ : St} {o : Origin WId UId} {r ev k τ}
    (hk : kstOf (ρ .kst) = some k) (hτ : tokOf (ρ .head) = some τ)
    (hc : C.chk k (originAtt ρ o) r ev = none) :
    onVal C z ρ o r ev = failOrigin z o := by
  simp only [Semantics.onVal, hk, hτ, hc]
  split <;> rfl

theorem readTx_apply (ks : List Key) (s : St) : (readTx ks).apply s = s := by
  unfold Txn.apply; split <;> rfl

/-- The commit of a Worker's attempt applies on a Store holding the token it read and the
    attempt active, and writes the checked state. -/
theorem txCommit_kst {s : St} {xid : Id} {w : WId} {A : LAtt Sid Auth WId} {k k' : KSt Sid Auth}
    (hA : s (.att xid) = some (.att A)) (hw : A.worker = w)
    (hst : s (.ast xid) = some (.status .active)) (hh : s .head = some (tokVal (tok k))) :
    (txCommit (.worker xid w) (tok k) k').apply s .kst = some (.kst k') := by
  have happ : (txCommit (UId := UId) (.worker xid w) (tok k) k').applies s = true := by
    simp [Txn.applies, txCommit, headIs, originOK, originKeys, attIs, restrict, hh, hA, hst, hw,
      tokOf, attOf, statusOf, tokVal]
  unfold Txn.apply; rw [happ]; simp [txCommit, update]

/-- A-T9, completeness of a round (also the last part of A-T8): from any state where the
    Engine is up, attempt `xid` of Worker `w` is active with record `A`, the Store holds Kernel
    state `k` and its token, and `w`'s `Result(xid, r, ev)` is in flight, if `chk` accepts at
    `k` then some run commits it: the Store then holds the checked state. -/
theorem val_round {d : SysState (runtime C W U)} {x : EState Sid Auth WId UId}
    (hx : d.p .engine = some x) {w : WId} {xid : Id} {r : LRes Sid Auth} {ev : Ev}
    (hp : (⟨.mach (.worker w), .mach .engine, .msg (.result xid r ev)⟩ : Packet _ _ _ _ _) ∈ d.n)
    {A : LAtt Sid Auth WId} (hA : d.s (.att xid) = some (.att A)) (hw : A.worker = w)
    (hst : d.s (.ast xid) = some (.status .active)) {k k' : KSt Sid Auth}
    (hk : d.s .kst = some (.kst k)) (hh : d.s .head = some (tokVal (tok k)))
    (hc : C.chk k (some A) r ev = some k') :
    ∃ d', Steps (runtime C W U) d d' ∧ d'.s .kst = some (.kst k') := by
  obtain ⟨n₁, n₂, hn⟩ := List.append_of_mem hp
  obtain ⟨d₁, s₁, hx₁, hs₁, -, -⟩ := eng_recv hx hn
  obtain ⟨d₂, s₂, hx₂, hs₂, -, -⟩ := eng_handle hx₁ (i := x.inbox) rfl
  -- the Engine starts the round with one read
  let o : Origin WId UId := .worker xid w
  let R : TX := readTx ([.kst, .head] ++ originKeys o)
  have hx₂' : d₂.p .engine = some (x.req (.val o r ev) R) := by rw [hx₂]; rfl
  obtain ⟨d₃, s₃, hx₃, hs₃, -, -⟩ :=
    round_trip hx₂' (t := (x.ι, x.seq)) (T := R) (o := x.out) rfl
  have hsd : d₂.s = d.s := by rw [hs₂, hs₁]
  -- the response: the check accepts, so the Engine requests the commit
  let z : EState Sid Auth WId UId := { x.req (.val o r ev) R with out := x.out }
  have e₁ : handle C z (.store, .resp (x.ι, x.seq) (R.resp d₂.s)) =
      onResp C (z.drop x.seq) (.val o r ev) (R.resp d₂.s) := handle_resp z (req_pend x _ _ _) _
  have e₂ : onResp C (z.drop x.seq) (.val o r ev) (R.resp d₂.s) =
      (z.drop x.seq).req (.commit o r ev) (txCommit o (tok k) k') := by
    show onVal C (z.drop x.seq) (restrict d₂.s R.R) o r ev = _
    rw [hsd]
    apply onVal_commit
    · show kstOf (restrict d.s [Key.kst, .head, .att xid, .ast xid] .kst) = some k
      rw [restrict_mem (by simp), hk]; rfl
    · show tokOf (restrict d.s [Key.kst, .head, .att xid, .ast xid] .head) = some (tok k)
      rw [restrict_mem (by simp), hh]; rfl
    · show attIs (restrict d.s [Key.kst, .head, .att xid, .ast xid]) xid w .active = true
      simp only [attIs, restrict_mem (by simp : Key.att xid ∈ [Key.kst, .head, .att xid, .ast xid]),
        restrict_mem (by simp : Key.ast xid ∈ [Key.kst, .head, .att xid, .ast xid]), hA, hst]
      simp [attOf, statusOf, hw]
    · rfl
    · show C.chk k (attOf (restrict d.s [Key.kst, .head, .att xid, .ast xid] (.att xid))) r ev = some k'
      rw [restrict_mem (by simp), hA]; exact hc
  rw [show ({ x.req (.val o r ev) R with out := x.out } : EState Sid Auth WId UId) = z from rfl,
    e₁, e₂] at hx₃
  -- the commit is sent and applies
  obtain ⟨d₄, s₄, -, hs₄, hn₄, -⟩ := eng_send hx₃ rfl
  obtain ⟨d₅, s₅, -, hs₅, -⟩ := store_head (d := d₄) hn₄
  have hsd₄ : d₄.s = d.s := by rw [hs₄, hs₃, readTx_apply, hsd]
  refine ⟨d₅, .step s₁ (.step s₂ (s₃.trans (.step s₄ (.single s₅)))), ?_⟩
  rw [hs₅, hsd₄]
  exact txCommit_kst hA hw hst hh

/-- Start, as a possibility: from any state where the Engine is up, the Store holds Kernel state
    `k`, `ctx` gives executor `a` a draft `D`, and the Engine's next identifier is fresh, some run
    creates attempt `(ι, seq + 1)` of Worker `w` with the draft and sends `Execute` with its
    context. Only the Engine and the Store move; the Kernel state and its token stay. -/
theorem start_exec {d : SysState (runtime C W U)} {x : EState Sid Auth WId UId}
    (hx : d.p .engine = some x) {k : KSt Sid Auth} (hk : d.s .kst = some (.kst k)) {a : CreRef}
    {D : Draft Sid Auth} (hD : C.ctx k a = some D) (w : WId)
    (hfa : d.s (.att (x.ι, x.seq + 1)) = none) (hfs : d.s (.ast (x.ι, x.seq + 1)) = none) :
    ∃ d' : SysState (runtime C W U), Steps (runtime C W U) d d' ∧ (∃ x', d'.p .engine = some x') ∧
      (⟨.mach .engine, .mach (.worker w), .msg (.execute (x.ι, x.seq + 1) D.ctx)⟩ : Packet _ _ _ _ _) ∈ d'.n ∧
      d'.s (.att (x.ι, x.seq + 1)) = some (.att ⟨D.job, w, D.ctx⟩) ∧
      d'.s (.ast (x.ι, x.seq + 1)) = some (.status .active) ∧
      d'.s .kst = d.s .kst ∧ d'.s .head = d.s .head ∧ EFrame C W U d d' := by
  let xid : Id := (x.ι, x.seq + 1)
  let Aw : LAtt Sid Auth WId := ⟨D.job, w, D.ctx⟩
  -- dispatch: read the Kernel state and the head
  obtain ⟨d₁, s₁, hx₁, hs₁, hn₁, hf₁⟩ := eng_act hx (.dispatch a w)
  let R₁ : TX := readTx [.kst, .head]
  obtain ⟨d₂, s₂, hx₂, hs₂, hn₂, hf₂⟩ :=
    round_trip hx₁ (t := (x.ι, x.seq)) (T := R₁) (o := x.out) rfl
  have hsd₁ : d₁.s = d.s := hs₁
  let z₁ : EState Sid Auth WId UId := { x.req (.start a w) R₁ with out := x.out }
  let y₂ : EState Sid Auth WId UId :=
    ({ z₁.drop x.seq with seq := x.seq + 2 }).req (.create xid Aw) (txCreate xid Aw)
  have e₂ : handle C z₁ (.store, .resp (x.ι, x.seq) (R₁.resp d₁.s)) = y₂ := by
    rw [handle_resp' z₁ (ι := x.ι) (n := x.seq) rfl (req_pend x _ _ _)]
    show respond C (z₁.drop x.seq) (.start a w) (restrict d₁.s [.kst, .head]) (R₁.applies d₁.s) = y₂
    have : kstOf (restrict d₁.s [Key.kst, .head] .kst) = some k := by
      rw [restrict_mem (by simp), hsd₁, hk]; rfl
    simp only [Semantics.respond, this, hD]
    rfl
  rw [show ({ act x (.dispatch a w) with out := x.out } : EState Sid Auth WId UId) = z₁ from rfl,
    e₂] at hx₂
  -- create the attempt: its keys are absent
  let Tc : TX := txCreate xid Aw
  obtain ⟨d₃, s₃, hx₃, hs₃, hn₃, hf₃⟩ :=
    round_trip hx₂ (t := (x.ι, x.seq + 2)) (T := Tc) (o := x.out) rfl
  have hsd₂ : d₂.s = d.s := by rw [hs₂, readTx_apply, hsd₁]
  have happ : Tc.applies d₂.s = true := by
    rw [hsd₂]
    simp [Tc, Txn.applies, txCreate, restrict, hfa, hfs, xid]
  let z₂ : EState Sid Auth WId UId := { y₂ with out := x.out }
  let y₃ : EState Sid Auth WId UId :=
    (z₂.drop (x.seq + 2)).req (.resend xid) (readTx [.att xid, .ast xid])
  have e₃ : handle C z₂ (.store, .resp (x.ι, x.seq + 2) (Tc.resp d₂.s)) = y₃ := by
    rw [handle_resp' z₂ (ι := x.ι) (n := x.seq + 2) rfl (req_pend' _ _ _ _ rfl)]
    show respond C (z₂.drop (x.seq + 2)) (.create xid Aw) (restrict d₂.s Tc.R) (Tc.applies d₂.s) = y₃
    rw [happ]; rfl
  rw [show ({ y₂ with out := x.out } : EState Sid Auth WId UId) = z₂ from rfl, e₃] at hx₃
  have hsd₃ : d₃.s = Tc.apply d.s := by rw [hs₃, hsd₂]
  have happ' : Tc.applies d.s = true := by rw [← hsd₂]; exact happ
  have hca : d₃.s (.att xid) = some (.att Aw) := by
    rw [hsd₃]; unfold Txn.apply; rw [happ']; simp [Tc, txCreate, update]
  have hcs : d₃.s (.ast xid) = some (.status .active) := by
    rw [hsd₃]; unfold Txn.apply; rw [happ']; simp [Tc, txCreate, update]
  have hck : ∀ key, key ≠ .att xid → key ≠ .ast xid → d₃.s key = d.s key := by
    intro key h1 h2
    rw [hsd₃]; exact Txn.apply_frame _ _ (fun v hv => by
      simp only [Tc, txCreate, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact h1 rfl
      · exact h2 rfl)
  -- read the attempt back and send `Execute` from the stored record
  let R₃ : TX := readTx [.att xid, .ast xid]
  obtain ⟨d₄, s₄, hx₄, hs₄, hn₄, hf₄⟩ :=
    round_trip hx₃ (t := (x.ι, x.seq + 3)) (T := R₃) (o := x.out) rfl
  let z₃ : EState Sid Auth WId UId := { y₃ with out := x.out }
  have e₄ : handle C z₃ (.store, .resp (x.ι, x.seq + 3) (R₃.resp d₃.s)) =
      (z₃.drop (x.seq + 3)).say (.worker w) (.execute xid D.ctx) := by
    rw [handle_resp' z₃ (ι := x.ι) (n := x.seq + 3) rfl (req_pend' _ _ _ _ rfl)]
    show respond C (z₃.drop (x.seq + 3)) (.resend xid) (restrict d₃.s [.att xid, .ast xid]) (R₃.applies d₃.s) = _
    have h1 : attOf (restrict d₃.s [Key.att xid, .ast xid] (.att xid)) = some Aw := by
      rw [restrict_mem (by simp), hca]; rfl
    have h2 : statusOf (restrict d₃.s [Key.att xid, .ast xid] (.ast xid)) = some .active := by
      rw [restrict_mem (by simp), hcs]; rfl
    simp only [Semantics.respond, h1, h2]
    rfl
  rw [show ({ y₃ with out := x.out } : EState Sid Auth WId UId) = z₃ from rfl, e₄] at hx₄
  obtain ⟨d₅, s₅, hx₅, hs₅, hn₅, hf₅⟩ := eng_send hx₄ rfl
  have hsd₅ : d₅.s = d₃.s := by rw [hs₅, hs₄, readTx_apply]
  refine ⟨d₅, .step s₁ (s₂.trans (s₃.trans (s₄.trans (.single s₅)))), ⟨_, hx₅⟩,
    by rw [hn₅]; exact List.mem_cons_self .., by rw [hsd₅]; exact hca, by rw [hsd₅]; exact hcs,
    by rw [hsd₅]; exact hck _ (by simp) (by simp), by rw [hsd₅]; exact hck _ (by simp) (by simp), ?_⟩
  intro j hj
  rw [hf₅ j hj, hf₄ j hj, hf₃ j hj, hf₂ j hj, hf₁ j hj]

/-! ## A-T8: recovery, as a possibility -/

/-- Worker machine `M` in state `y` can take `Execute(x, c)`, compute, and answer
    `Result(x, r, ev)`: one answering path for this attempt and this context. -/
def AnswersAt (M : RMachine Sid Auth WId UId) (y : M.X) (xid : Id) (c : LCtx Sid Auth)
    (r : LRes Sid Auth) (ev : Ev) : Prop :=
  ∃ y₁ y₂ y₃, M.rcv y (.mach .engine) (.msg (.execute xid c)) y₁ ∧ TauStar M y₁ y₂ ∧
    M.snd y₂ (.mach .engine) (.msg (.result xid r ev)) y₃

/-- Every state of a run holds a Kernel state and its token. -/
theorem headOK_trace {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) : HeadOK d.s :=
  built_invariant C W U HeadOK (fun _ _ hT h => headOK_built hT h) ⟨C.k₀, rfl, rfl⟩ tr d htr

/-- A-T8, recovery as a possibility. Take any state of any run, after any faults, in which the
    Engine is up with a fresh next identifier, executor `a` is live in the Kernel state `k` the
    Store holds, and Worker `w` is up and, for the draft `ctx` gives and the attempt
    identifier the Engine will use, has one answering path to a result `r` (which may depend on
    the context) that is admissible: a Kernel commit of `k`, admitted for the draft's context,
    with acceptable and bounded evidence, of `a`, covered by the draft. Then some run commits a new record of `a`:
    Start creates an attempt and sends `Execute`, the Worker answers, and one validation round
    commits. Assumptions: the soundness contracts, `ChkComplete` and `CtxComplete`. -/
theorem a_T8 {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {adm evOK} {B : Nat}
    (hC : Contracts K C adm) (hP : Complete K C adm evOK B)
    {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr))
    {k : KSt Sid Auth} (hk : cur d.s = some k) {a : CreRef} {u : Id} (hω : a ≠ .omega)
    (hlive : Live K k.M a u) {x : EState Sid Auth WId UId} (hx : d.p .engine = some x)
    (hfa : d.s (.att (x.ι, x.seq + 1)) = none) (hfs : d.s (.ast (x.ι, x.seq + 1)) = none)
    {w : WId} {y : (W w).X} (hy : d.p (.worker w) = some y)
    (hans : ∀ D, C.ctx k a = some D → ∃ (r : LRes Sid Auth) (ev : Ev),
      AnswersAt (W w) y (x.ι, x.seq + 1) D.ctx r ev ∧
      (∃ k₁, CommitOf K k r k₁) ∧ adm D.ctx r ev ∧ evOK k r ev ∧ BoundedL B r ∧ r.cre = a ∧
        Covers K k ⟨D.job, w, D.ctx⟩ r) :
    ∃ d', Steps (runtime C W U) d d' ∧ ∃ (r : LRes Sid Auth) (k' : KSt Sid Auth), cur d'.s = some k' ∧
      CommitOf K k r k' ∧ ∃ rec : LRec Sid Auth, k'.J = k.J ++ [rec] ∧ rec.r.cre = a := by
  -- the Store holds `k` and its token
  obtain ⟨k₀, hk₀, hh₀⟩ := headOK_trace htr
  have hkk : k₀ = k := by
    have : cur d.s = some k₀ := by simp [cur, hk₀, kstOf]
    rw [hk] at this; exact (Option.some.inj this).symm
  subst hkk
  -- the draft, and the check accepts the Worker's answer
  obtain ⟨D, hD⟩ := hP.ctx k₀ a u hω hlive
  obtain ⟨hja, hstamp, -⟩ := hC.ctx k₀ a D hD
  obtain ⟨r, ev, ⟨y₁, y₂, y₃, hrcv, hstar, hsnd⟩, ⟨k₁, hcm⟩, hadm, hev, hB, hcre, hcov⟩ := hans D hD
  obtain ⟨k'', hc⟩ := hP.chk k₀ ⟨D.job, w, D.ctx⟩ r ev k₁ hcm hadm hev hB
    (by rw [hcre]; exact hja.symm) (by rw [hja]; exact hstamp) hcov
  -- Start
  obtain ⟨d₁, s₁, ⟨x', hx₁⟩, hp₁, ha₁, hst₁, hk₁, hh₁, hf₁⟩ := start_exec hx hk₀ hD w hfa hfs
  have hy₁ : d₁.p (.worker w) = some y := by rw [hf₁ _ (by intro h; cases h)]; exact hy
  -- the Worker receives `Execute`, computes and answers
  obtain ⟨n₁, n₂, hn⟩ := List.append_of_mem hp₁
  obtain ⟨d₂, s₂, hy₂, hs₂, -, hf₂⟩ := wk_recv hy₁ hn hrcv
  obtain ⟨d₃, s₃, hy₃, hs₃, -, hf₃⟩ := wk_star hstar hy₂
  obtain ⟨d₄, s₄, -, hs₄, hn₄, hf₄⟩ := wk_send hy₃ hsnd
  have hs : d₄.s = d₁.s := by rw [hs₄, hs₃, hs₂]
  have hx₄ : d₄.p .engine = some x' := by
    rw [hf₄ _ (by intro h; cases h), hf₃ _ (by intro h; cases h), hf₂ _ (by intro h; cases h)]
    exact hx₁
  -- one validation round commits
  obtain ⟨d₅, s₅, hk₅⟩ := val_round hx₄ (w := w) (xid := (x.ι, x.seq + 1)) (r := r) (ev := ev)
    (by rw [hn₄]; exact List.mem_cons_self ..) (A := ⟨D.job, w, D.ctx⟩)
    (by rw [hs]; exact ha₁) rfl (by rw [hs]; exact hst₁) (by rw [hs, hk₁]; exact hk₀)
    (by rw [hs, hh₁]; exact hh₀) hc
  have hcm' := (hC.chk k₀ (some ⟨D.job, w, D.ctx⟩) r ev k'' hc (fun A hA => by cases hA; exact hadm)).1
  obtain ⟨rec, hrec, hrc⟩ := commit_record hcm'
  exact ⟨d₅, s₁.trans (.step s₂ (s₃.trans (.step s₄ s₅))), r, k'', by simp [cur, hk₅, kstOf], hcm',
    rec, hrec, by rw [hrc, hcre]⟩

/-! ## A-T9: restore follows the request -/

/-- The provenance of a restore request: a `restore` of the prefix a User asked for in a
    `Restore(κ, i)`, on a Kernel state and token read in the run, on an operator connection of
    that User read in the run. -/
theorem TP.restore_inv {tr : List (SysState (runtime C W U))} {τ : Nat × Nat} {k' : KSt Sid Auth}
    {κ : Id} {l : UId} (h : TP C W U tr (txRestore τ k' κ l)) :
    ∃ (ρ : St) (kr : KSt Sid Auth) (i : Nat), RunRead C W U tr ρ ∧ kstOf (ρ .kst) = some kr ∧
      tokOf (ρ .head) = some τ ∧ C.restore kr i = some k' ∧ USent C W U tr l (.restore κ i) := by
  generalize hT : txRestore (WId := WId) τ k' κ l = T at h
  cases h with
  | restore hρ hk hτ hres hu ho =>
    rename_i τ₀ k₀ κ₀ l₀ ρ kr i
    have hR := congrArg Txn.R hT
    have hW := congrArg Txn.W hT
    simp only [txRestore, List.cons.injEq, Key.assoc.injEq, true_and, and_true, Prod.mk.injEq,
      Option.some.injEq, Val.kst.injEq] at hR hW
    subst hR; obtain ⟨rfl, -⟩ := hW
    -- the condition tells the token and the User apart
    obtain ⟨ρ', -, A, -, -, -⟩ := ho
    let ρ₀ : AStore Sid Auth WId UId := fun key =>
      if key = .head then some (tokVal τ₀) else if key = .assoc κ then some (.assoc ⟨l₀, A.p, A.χ, true⟩)
      else none
    have hc := congrArg (fun T => T.cond (restrict ρ₀ T.R)) hT
    simp [txRestore, headIs, assocIs, ρ₀, restrict, tokOf, assocOf, tokVal] at hc
    obtain ⟨h1, rfl⟩ := hc
    subst h1
    exact ⟨ρ, kr, i, hρ, hk, hτ, hres, hu⟩
  | commit hρ hk hτ hok _hal hc ho =>
    rename_i o τ₀ k₀ ρ kr r ev
    cases o with
    | worker x₀ k₁ =>
      have := congrArg (fun T => T.W.length) hT; simp [txCommit, txRestore, originW] at this
    | user l₀ κ₀ A₀ seq₀ input₀ =>
      -- same keys; the conditions differ on a Store with a non-operator connection
      have hR := congrArg Txn.R hT
      simp only [txCommit, txRestore, originKeys, List.cons_append, List.nil_append, List.cons.injEq,
        Key.assoc.injEq, true_and, and_true] at hR
      subst hR
      let ρ₀ : AStore Sid Auth WId UId := fun key =>
        if key = .head then some (tokVal τ₀) else if key = .assoc κ then some (.assoc ⟨l₀, A₀.p, A₀.χ, false⟩)
        else none
      have hc := congrArg (fun T => T.cond (restrict ρ₀ T.R)) hT
      simp [txCommit, txRestore, headIs, originOK, originKeys, assocIs, ρ₀, restrict, tokOf,
        assocOf, tokVal] at hc
  | read ks => have := congrArg (fun T => T.W.length) hT; simp [txRestore, readTx] at this
  | create => have := congrArg (fun T => T.R.length) hT; simp [txRestore, txCreate] at this
  | fail => have := congrArg (fun T => T.W.length) hT; simp [txRestore, txFail] at this
  | assoc => have := congrArg (fun T => T.W.length) hT; simp [txRestore, txAssoc] at this
  | close => have := congrArg (fun T => T.W.length) hT; simp [txRestore, txClose] at this

/-- A-T9, restore is data restore and follows the request: a restore request that applies
    restores the current Kernel state to the prefix of the length a User asked for in a
    `Restore(κ, i)`, on an operator connection of that User, and the result is one Kernel
    restore. -/
theorem a_T9 {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {adm} (hC : Contracts K C adm)
    {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) (hA : Admitted C W U adm (d :: tr))
    {t : RTag} {τ : Nat × Nat} {k' : KSt Sid Auth} {κ : Id} {l : UId}
    (hp : (⟨.mach .engine, .store, .req t (txRestore τ k' κ l)⟩ : Packet _ _ _ _ _) ∈ d.n)
    (ha : (txRestore (WId := WId) τ k' κ l).applies d.s = true) :
    ∃ (kk : KSt Sid Auth) (i : Nat), cur d.s = some kk ∧ Restore K kk k' ∧ i ≤ kk.J.length ∧
      k'.J = kk.J.take i ∧
      USent C W U (d :: tr) l (.restore κ i) ∧
      ∃ A : LAssoc UId, d.s (.assoc κ) = some (.assoc A) ∧ A.user = l ∧ A.operator = true := by
  have hv := (VJ.trace C W U tr d htr).2.1 _ hp rfl
  obtain ⟨ρ, kr, i, hρ, hk, hτ, hres, hu⟩ := TP.restore_inv hv
  have hh : d.s .head = some (tokVal τ) := by
    have : headIs (restrict d.s (txRestore (WId := WId) τ k' κ l).R) τ = true := by
      simp only [Txn.applies, txRestore, Bool.and_eq_true] at ha; exact ha.1.1
    exact headIs_eq (by simp [txRestore]) this
  have hkk := read_is_cur C W U (RJ.trace hC tr d htr hA) hρ hk hτ hh
  obtain ⟨hR, hi, hJ⟩ := hC.restore kr i k' hres
  exact ⟨kr, i, by simp [cur, hkk, kstOf], hR, hi, hJ, hu, restore_auth ha⟩

end System

end Entelia.Engine.Semantics
