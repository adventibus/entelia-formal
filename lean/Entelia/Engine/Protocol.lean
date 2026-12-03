/-
  Entelia Engine — protocol soundness (E-T3, second part)
  Source: `spec/engine.md` E4.1, E8.2.

  Every `Execute(x, c)` the Engine has sent to Worker `k` names a stored attempt `x` of `k` whose
  context is `c` (`e_T3_execute`). The Engine sends `Execute` only from an attempt record it read
  from the Store (after creating it, or on `resend`), and attempt records are immutable and never
  deleted: creation requires the key to hold no value, and no other transaction writes it
  (`att_mono`). So a read attempt record is still in the Store, unchanged, whenever the message
  is in flight.
-/

import Entelia.Engine.Safety

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => Store Sid Auth WId UId
local notation "VV" => Val Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)

/-! ## Attempt records are immutable -/

/-- A present attempt record survives every built transaction unchanged. -/
theorem att_mono {T : TX} (hT : Built T) {s : St} {x : Id} {A : AttRec Sid Auth WId}
    (hA : attOf (s (.att x)) = some A) : attOf (T.apply s (.att x)) = some A := by
  unfold Txn.apply
  split
  case isFalse => exact hA
  rename_i happ
  have frame : (∀ v, (Key.att x, v) ∉ T.W) → attOf (update s T.W (.att x)) = some A := by
    intro h; rw [update_not_mem h]; exact hA
  cases hT with
  | create x' A' rcs =>
    by_cases hx : x = x'
    · subst hx
      simp only [txCreate, Txn.applies, Bool.and_eq_true, Option.isNone_iff_eq_none] at happ
      have h0 : s (.att x) = none := by have := happ.1.1.1.1; simpa [restrict] using this
      rw [h0] at hA; simp [attOf] at hA
    · apply frame; intro v hv
      simp only [txCreate, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq,
        List.not_mem_nil] at hv
      rcases hv with (⟨h1, -⟩ | ⟨h1, -⟩ | h1) | ⟨_, -, h1, -⟩
      · exact hx (Key.att.inj h1)
      · cases h1
      · exact h1
      · cases h1
  | read => apply frame; simp [readTx]
  | stage => apply frame; simp [txStage]
  | stageU => apply frame; simp [txStageU]
  | fail => apply frame; simp [txFail]
  | assoc => apply frame; simp [txAssoc]
  | close => apply frame; simp [txClose]
  | restore => apply frame; simp [txRestore]
  | colObj => apply frame; simp [txColObj]
  | colVer => apply frame; simp [txColVer]
  | colAtt => apply frame; simp [txColAtt]
  | commit o v' P =>
    apply frame; intro v hv
    simp only [txCommit, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq,
      List.not_mem_nil] at hv
    rcases hv with ((((⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | h1) | h1) | ⟨_, -, h1, -⟩) |
        ⟨_, -, h1, -⟩) | ⟨_, -, h1, -⟩
    all_goals first | cases h1 | skip
    cases o <;> simp [originW] at h1

/-- The attempt records of `ρ` are those of `s`. -/
def AttAgree (ρ s : St) : Prop := ∀ x A, attOf (ρ (.att x)) = some A → attOf (s (.att x)) = some A

/-- `Execute(x, c)` to Worker `k` matches a stored attempt. -/
def ExecOK (s : St) (k : WId) (x : Id) (c : Ctx Sid Auth) : Prop :=
  ∃ A, attOf (s (.att x)) = some A ∧ A.worker = k ∧ A.ctx = c

theorem AttAgree.built {T : TX} (hT : Built T) {ρ s : St} (h : AttAgree ρ s) :
    AttAgree ρ (T.apply s) := fun x A hA => att_mono hT (h x A hA)

theorem ExecOK.built {T : TX} (hT : Built T) {s : St} {k x c} (h : ExecOK s k x c) :
    ExecOK (T.apply s) k x c := by
  obtain ⟨A, hA, h1, h2⟩ := h; exact ⟨A, att_mono hT hA, h1, h2⟩

theorem AttAgree.restrict (s : St) (R : List Key) : AttAgree (restrict s R) s := by
  intro x A hA; unfold Entelia.Engine.restrict at hA; split at hA
  · exact hA
  · simp [attOf] at hA

/-! ## The Engine sends `Execute` only from stored attempts -/

/-- The Engine's state, relative to Store `s`: queued `Execute` messages match stored attempts,
    and Store responses in its inbox agree with `s` on attempt records. -/
def EJ (s : St) (x : EState Sid Auth WId UId) : Prop :=
  (∀ k xi c, (Addr.mach (Mid.worker k), Content.msg (Msg.execute xi c)) ∈ x.out → ExecOK s k xi c) ∧
  (∀ t ρ b, (Addr.store, Content.resp t (Resp.ok ρ b)) ∈ x.inbox → AttAgree ρ s)

section EngineLemmas

theorem EJ.req {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (π : Purpose Sid Auth WId UId) (T : TX) : EJ s (x.req π T) := by
  refine ⟨?_, h.2⟩
  intro k xi c hm
  simp only [EState.req, List.mem_cons, Prod.mk.injEq] at hm
  rcases hm with ⟨h1, -⟩ | hm
  · cases h1
  · exact h.1 k xi c hm

theorem EJ.say {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (j : Mid WId UId) (m : Msg Sid Auth)
    (hm : ∀ k xi c, Mid.worker k = j → m = .execute xi c → ExecOK s k xi c) :
    EJ s (x.say j m) := by
  refine ⟨?_, h.2⟩
  intro k xi c hk
  simp only [EState.say, List.mem_cons, Prod.mk.injEq] at hk
  rcases hk with ⟨h1, h2⟩ | hk
  · exact hm k xi c (Addr.mach.inj h1) (Content.msg.inj h2).symm
  · exact h.1 k xi c hk

theorem EJ.seq {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (n : Nat) : EJ s { x with seq := n } := h

theorem EJ.pend {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (p) : EJ s { x with pend := p } := h

theorem EJ.foldl_say {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (A : AssocRec UId) (κ : Id) (es : List (Nat × Blob)) :
    EJ s (es.foldl (fun x e => x.say (.user A.user) (.deliver κ e.1 e.2)) x) := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih => exact ih (h.say _ _ (fun _ _ _ h1 _ => by cases h1))

theorem EJ.loop {A : Type} {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (q : Query Sid Auth WId UId A) (rs)
    {mk : List (Store Sid Auth WId UId) → Purpose Sid Auth WId UId}
    {fin : EState Sid Auth WId UId → A → EState Sid Auth WId UId}
    (hfin : ∀ x a, EJ s x → EJ s (fin x a)) : EJ s (loop x q rs mk fin) := by
  unfold Entelia.Engine.loop
  split
  · exact h.req _ _
  · exact hfin _ _ h

theorem EJ.finVal {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (o : Origin WId UId) (r ev v') (P?) :
    EJ s (finVal o r ev v' x P?) := by
  unfold Entelia.Engine.finVal
  split
  · exact h.req _ _
  · split
    · exact h.req _ _
    · exact h

theorem EJ.startVal (C : Conf Sid Auth WId UId) {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (o : Origin WId UId) (r ev) :
    EJ s (startVal C x o r ev) := by
  unfold Entelia.Engine.startVal
  exact EJ.loop (h.seq _) _ _ (fun x a hx => hx.finVal _ _ _ _ _)

theorem EJ.afterCommit (C : Conf Sid Auth WId UId) {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (applied ρ) (o : Origin WId UId)
    (r ev v' P) : EJ s (afterCommit C x applied ρ o r ev v' P) := by
  unfold Entelia.Engine.afterCommit
  split
  · split
    · exact h.say _ _ (fun _ _ _ _ h2 => by cases h2)
    · split
      · exact h.say _ _ (fun _ _ _ h1 _ => by cases h1)
      · exact h
  · split
    · exact h.startVal C o r ev
    · split
      · exact h.req _ _
      · exact h

theorem EJ.finCtx {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (k : WId) (D?) : EJ s (finCtx k x D?) := by
  unfold Entelia.Engine.finCtx; split
  · exact (h.seq _).req _ _
  · exact h

theorem EJ.finRestore {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) (i κ) (l : UId) (t?) : EJ s (finRestore i κ l x t?) := by
  unfold Entelia.Engine.finRestore; split
  · exact h.req _ _
  · exact h

end EngineLemmas

set_option hygiene false in
/-- Close a goal `EJ s (…)` with no `Execute`, given `h : EJ s x`. -/
macro "ej_close" : tactic => `(tactic| first
  | exact h
  | exact h.say _ _ (fun _ _ _ _ h2 => by cases h2)
  | exact (h.say _ _ (fun _ _ _ _ h2 => by cases h2)).say _ _ (fun _ _ _ _ h2 => by cases h2)
  | exact h.startVal C _ _ _
  | exact h.afterCommit C _ _ _ _ _ _ _
  | exact h.req _ _
  | exact (h.seq _).req _ _
  | exact h.loop _ _ (fun x a hx => hx.finRestore _ _ _ _)
  | exact h.loop _ _ (fun x a hx => hx.foldl_say _ _ _)
  | exact h.loop _ _ (fun x a hx => hx.finVal _ _ _ _ _)
  | exact h.loop _ _ (fun x a hx => hx.finCtx _ _))

theorem EJ.respond (C : Conf Sid Auth WId UId) {s : St} {x : EState Sid Auth WId UId}
    (h : EJ s x) (π : Purpose Sid Auth WId UId) {ρ : St} (hρ : AttAgree ρ s) (applied) :
    EJ s (respond C x π ρ applied) := by
  cases π with
  | resend xid =>
    simp only [Entelia.Engine.respond]
    split
    · rename_i A hA hst
      refine h.say _ _ ?_
      intro k xi c hk hm
      cases hk; cases hm
      exact ⟨A, hρ _ _ hA, rfl, rfl⟩
    · exact h
  | _ => simp only [Entelia.Engine.respond, EState.fresh] <;> (repeat' split) <;> ej_close

theorem EJ.handle (C : Conf Sid Auth WId UId) {s : St} {x : EState Sid Auth WId UId} (h : EJ s x)
    (e : Addr (Mid WId UId) × RContent Sid Auth WId UId)
    (he : ∀ t ρ b, e = (.store, .resp t (.ok ρ b)) → AttAgree ρ s) : EJ s (handle C x e) := by
  unfold Entelia.Engine.handle
  split
  · split
    · rename_i tg rs _ π x1 hp
      have h1 : EJ s x1 := by
        unfold Entelia.Engine.takePend at hp
        split at hp
        · split at hp
          · cases hp; exact h.pend _
          · cases hp
        · cases hp
      unfold Entelia.Engine.onResp
      split
      · exact h1.respond C _ (he _ _ _ rfl) _
      · exact h1.respond C _ (fun _ _ hA => by simp [attOf] at hA) _
    · exact h
  all_goals try simp only [EState.fresh]
  all_goals (repeat' split) <;> ej_close

theorem EJ.act (C : Conf Sid Auth WId UId) {s : St} {x : EState Sid Auth WId UId} (h : EJ s x)
    (ch : Choice WId) : EJ s (act C x ch) := by
  cases ch with
  | dispatch a k => exact h.loop _ _ (fun x a hx => hx.finCtx _ _)
  | recover t =>
    simp only [Entelia.Engine.act]
    split
    · split
      · exact (h.pend _).req _ _
      · exact h.pend _
    · exact h
  | _ => exact h.req _ _

theorem EJ.built {T : TX} (hT : Built T) {s : St} {x : EState Sid Auth WId UId} (h : EJ s x) :
    EJ (T.apply s) x :=
  ⟨fun k xi c hm => (h.1 k xi c hm).built hT, fun t ρ b hm => (h.2 t ρ b hm).built hT⟩

theorem EJ.init (s : St) (ι : Nat) :
    EJ s (EState.init (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) ι) :=
  ⟨fun _ _ _ h => absurd h (by simp [EState.init]), fun _ _ _ h => absurd h (by simp [EState.init])⟩

/-! ## The system invariant -/

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- The protocol invariant: the Engine's state, Store responses and `Execute` messages in the
    network agree with the Store on attempt records. -/
def PJ (d : SysState (runtime C W U)) : Prop :=
  (∀ x : EState Sid Auth WId UId, d.p .engine = some x → EJ d.s x) ∧
  (∀ p ∈ d.n, p.src = .store → ∀ t ρ b, p.body = .resp t (.ok ρ b) → AttAgree ρ d.s) ∧
  (∀ p ∈ d.n, p.src = .mach .engine → ∀ k xi c, p.dst = .mach (.worker k) →
    p.body = .msg (.execute xi c) → ExecOK d.s k xi c)

theorem PJ.step {d d' : SysState (runtime C W U)} (hd : System.Reach (runtime C W U) d)
    (h : PJ C W U d) (hst : Step (runtime C W U) d d') : PJ C W U d' := by
  obtain ⟨he, hr, hx⟩ := h
  cases hst with
  | @«local» i x x' hx' ht =>
    refine ⟨?_, hr, hx⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi
      dsimp only at hy; rw [upd_same] at hy; cases hy
      have h0 : EJ d.s x := he x hx'
      rcases ht with ⟨i₁, e, i₂, hin, rfl⟩ | ⟨ch, rfl⟩
      · refine EJ.handle C (x := { x with inbox := i₁ ++ i₂ })
          ⟨h0.1, fun t ρ b hm => h0.2 t ρ b (by rw [hin]; exact mem_of_mem_drop hm)⟩ e ?_
        intro t ρ b he'
        exact h0.2 t ρ b (by rw [hin, ← he']; simp)
      · exact h0.act C ch
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy
  | @send i x x' a c hx' ht =>
    by_cases hi : Mid.engine = i
    · subst hi
      obtain ⟨o₁, o₂, hout, rfl⟩ := ht
      have h0 : EJ d.s x := he x hx'
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        dsimp only at hy; rw [upd_same] at hy; cases hy
        exact ⟨fun k xi c' hm => h0.1 k xi c' (by rw [hout]; exact mem_of_mem_drop hm), h0.2⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun h' => (by cases h')
        · exact hr p hp
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · intro _ k xi c' hdst hb
          simp only at hdst hb
          subst hdst hb
          exact h0.1 k xi c' (by rw [hout]; simp)
        · exact hx p hp
    · refine ⟨?_, ?_, ?_⟩
      · intro y hy; dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun h' => (by cases h')
        · exact hr p hp
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun h' => absurd (Addr.mach.inj h') (Ne.symm hi)
        · exact hx p hp
  | @recv j y y' a c n₁ n₂ hnet hy ht =>
    have hpk := hr ⟨a, .mach j, c⟩ (by rw [hnet]; simp)
    refine ⟨?_, fun p hp => hr p (by rw [hnet]; exact mem_of_mem_drop hp),
      fun p hp => hx p (by rw [hnet]; exact mem_of_mem_drop hp)⟩
    intro z hz
    by_cases hj : Mid.engine = j
    · subst hj
      dsimp only at hz; rw [upd_same] at hz; cases hz
      have h0 : EJ d.s y := he y hy
      subst ht
      refine ⟨h0.1, ?_⟩
      intro t ρ b hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact h0.2 t ρ b hm
      · simp only [Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact hpk rfl t ρ b rfl
    · dsimp only at hz; rw [upd_ne _ _ hj] at hz; exact he z hz
  | @store i t T n₁ n₂ hnet ha =>
    have hi : i = .engine := ha
    subst hi
    have hT : Built T :=
      (NB.reach C W U d hd).2 ⟨.mach .engine, .store, .req t T⟩ (by rw [hnet]; simp) rfl t T rfl
    refine ⟨fun x hx' => (he x hx').built hT, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro _ t' ρ b hb
        simp only [Txn.resp, Content.resp.injEq, Resp.ok.injEq] at hb
        obtain ⟨-, rfl, -⟩ := hb
        exact (AttAgree.restrict _ _).built hT
      · intro h1 t' ρ b hb
        exact (hr p (by rw [hnet]; exact mem_of_mem_drop hp) h1 t' ρ b hb).built hT
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact fun h' => (by cases h')
      · intro h1 k xi c hdst hb
        exact (hx p (by rw [hnet]; exact mem_of_mem_drop hp) h1 k xi c hdst hb).built hT
  | @denied i t T n₁ n₂ hnet _ =>
    refine ⟨he, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact fun _ t' ρ b hb => (by cases hb)
      · exact hr p (by rw [hnet]; exact mem_of_mem_drop hp)
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact fun h' => (by cases h')
      · exact hx p (by rw [hnet]; exact mem_of_mem_drop hp)
  | @loss m n₁ n₂ hnet =>
    exact ⟨he, fun p hp => hr p (by rw [hnet]; exact mem_of_mem_drop hp),
      fun p hp => hx p (by rw [hnet]; exact mem_of_mem_drop hp)⟩
  | @dup m n₁ n₂ hnet =>
    refine ⟨he, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hr _ (by rw [hnet]; simp)
      · exact hr p hp
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hx _ (by rw [hnet]; simp)
      · exact hx p hp
  | @crash i x hx' =>
    refine ⟨?_, hr, hx⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy
  | @restart i hx' =>
    refine ⟨?_, hr, hx⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy
      exact EJ.init _ _
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy

theorem PJ.reach : ∀ d, System.Reach (runtime C W U) d → PJ C W U d := by
  intro d hd
  induction hd with
  | init h =>
    subst h
    refine ⟨?_, fun _ h => (by cases h), fun _ h => (by cases h)⟩
    intro x hx; simp only [SysState.init] at hx; cases hx
    exact EJ.init _ _
  | step hr hst ih => exact ih.step C W U hr hst

/-- E-T3, second part: every `Execute(x, c)` the Engine has sent to Worker `k` names a stored
    attempt `x` of `k` with context `c`. -/
theorem e_T3_execute : ∀ d : SysState (runtime C W U), System.Reach (runtime C W U) d →
    ∀ k x c, ⟨.mach .engine, .mach (.worker k), .msg (.execute x c)⟩ ∈ d.n →
      ∃ A, attOf (d.s (.att x)) = some A ∧ A.worker = k ∧ A.ctx = c := by
  intro d hd k x c hp
  exact (PJ.reach C W U d hd).2.2 _ hp rfl k x c rfl rfl

end System

end Entelia.Engine
