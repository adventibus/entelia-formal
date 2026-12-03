/-
  Entelia Engine — the Store changes only by the Engine's own transactions
  Source: `spec/engine.md` E2.4, E4.7, E8.2.

  - `Built T`: `T` is one of the transactions the Engine program builds (readTx, txCreate, …,
    txCommit, txRestore).
  - `built_change`: every reachable step leaves the Store unchanged or applies a built
    transaction; so a Store property kept by every built transaction holds in every reachable
    state (`built_invariant`). Workers, Users and faults cannot submit anything else: the
    Store denies their requests, and the Engine's own requests are all built.
  - E-T10, first part (`e_T10_attempt`): at most one version per attempt. An attempt commits
    only while active, the commit marks it committed, and its status never becomes active
    again: attempt creation requires the status key to be absent, and status keys are never
    deleted.
-/

import Entelia.Engine.Bounds

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => Store Sid Auth WId UId
local notation "VV" => Val Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)

/-! ## Built transactions -/

/-- The transactions the Engine program builds. -/
inductive Built : TX → Prop where
  | read (ks) : Built (readTx ks)
  | create (x A rcs) : Built (txCreate x A rcs)
  | stage (x k o b) : Built (txStage x k o b)
  | stageU (κ l o b) : Built (txStageU κ l o b)
  | fail (x k) : Built (txFail x k)
  | assoc (κ A) : Built (txAssoc κ A)
  | close (κ l) : Built (txClose κ l)
  | restore (v η t i κ l) : Built (txRestore v η t i κ l)
  | colObj (o m) : Built (txColObj o m)
  | colVer (v hv η r p rcs) : Built (txColVer v hv η r p rcs)
  | colAtt (x st rcs) : Built (txColAtt x st rcs)
  | commit (o v' P) : Built (txCommit o v' P)

/-- Every request in the Engine's outbox is built. -/
def EB (x : EState Sid Auth WId UId) : Prop :=
  ∀ a c, (a, c) ∈ x.out → ∀ t T, c = .req t T → Built T

section EngineLemmas
variable {x : EState Sid Auth WId UId}

theorem EB.req (h : EB x) (π : Purpose Sid Auth WId UId) {T : TX} (hT : Built T) :
    EB (x.req π T) := by
  intro a c hac t T' hc
  simp only [EState.req, List.mem_cons, Prod.mk.injEq] at hac
  rcases hac with ⟨-, rfl⟩ | hac
  · cases hc; exact hT
  · exact h a c hac t T' hc

theorem EB.say (h : EB x) (j) (m : Msg Sid Auth) : EB (x.say j m) := by
  intro a c hac t T hc
  simp only [EState.say, List.mem_cons, Prod.mk.injEq] at hac
  rcases hac with ⟨-, rfl⟩ | hac
  · cases hc
  · exact h a c hac t T hc

theorem EB.seq (h : EB x) (n : Nat) : EB { x with seq := n } := h

theorem EB.pend (h : EB x) (p) : EB { x with pend := p } := h

theorem EB.foldl_say (h : EB x) (A : AssocRec UId) (κ : Id) (es : List (Nat × Blob)) :
    EB (es.foldl (fun x e => x.say (.user A.user) (.deliver κ e.1 e.2)) x) := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih => exact ih (h.say _ _)

theorem EB.loop {A : Type} (h : EB x) (q : Query Sid Auth WId UId A) (rs)
    {mk : List (Store Sid Auth WId UId) → Purpose Sid Auth WId UId}
    {fin : EState Sid Auth WId UId → A → EState Sid Auth WId UId}
    (hfin : ∀ x a, EB x → EB (fin x a)) : EB (loop x q rs mk fin) := by
  unfold Entelia.Engine.loop
  split
  · exact h.req _ (.read _)
  · exact hfin _ _ h

theorem EB.finVal (h : EB x) (o : Origin WId UId) (r ev v') (P?) :
    EB (finVal o r ev v' x P?) := by
  unfold Entelia.Engine.finVal
  split
  · exact h.req _ (.commit _ _ _)
  · split
    · exact h.req _ (.read _)
    · exact h

theorem EB.startVal (C : Conf Sid Auth WId UId) (h : EB x) (o : Origin WId UId) (r ev) :
    EB (startVal C x o r ev) := by
  unfold Entelia.Engine.startVal
  exact EB.loop (h.seq _) _ _ (fun x a hx => hx.finVal _ _ _ _ _)

theorem EB.afterCommit (C : Conf Sid Auth WId UId) (h : EB x) (applied ρ) (o : Origin WId UId)
    (r ev v' P) : EB (afterCommit C x applied ρ o r ev v' P) := by
  unfold Entelia.Engine.afterCommit
  split
  · split
    · exact h.say _ _
    · split
      · exact h.say _ _
      · exact h
  · split
    · exact h.startVal C o r ev
    · split
      · exact h.req _ (.read _)
      · exact h

theorem EB.finCtx (h : EB x) (k : WId) (D?) : EB (finCtx k x D?) := by
  unfold Entelia.Engine.finCtx; split
  · exact (h.seq _).req _ (.read _)
  · exact h

theorem EB.finRestore (h : EB x) (i κ) (l : UId) (t?) : EB (finRestore i κ l x t?) := by
  unfold Entelia.Engine.finRestore; split
  · exact h.req _ (.restore _ _ _ _ _ _)
  · exact h

end EngineLemmas

set_option hygiene false in
/-- Close a goal `EB (…)`, given `h : EB x`. -/
macro "eb_close" : tactic => `(tactic| first
  | exact h
  | exact h.say _ _
  | exact (h.say _ _).say _ _
  | exact h.startVal C _ _ _
  | exact h.afterCommit C _ _ _ _ _ _ _
  | (refine EB.req h _ ?_; constructor)
  | (refine EB.req (h.seq _) _ ?_; constructor)
  | exact h.loop _ _ (fun x a hx => hx.finRestore _ _ _ _)
  | exact h.loop _ _ (fun x a hx => hx.foldl_say _ _ _)
  | exact h.loop _ _ (fun x a hx => hx.finVal _ _ _ _ _)
  | exact h.loop _ _ (fun x a hx => hx.finCtx _ _))

theorem EB.respond (C : Conf Sid Auth WId UId) {x : EState Sid Auth WId UId} (h : EB x)
    (π : Purpose Sid Auth WId UId) (ρ applied) : EB (respond C x π ρ applied) := by
  cases π <;> simp only [Entelia.Engine.respond, EState.fresh] <;> (repeat' split) <;> eb_close

theorem EB.handle (C : Conf Sid Auth WId UId) {x : EState Sid Auth WId UId} (h : EB x)
    (e : Addr (Mid WId UId) × RContent Sid Auth WId UId) : EB (handle C x e) := by
  unfold Entelia.Engine.handle
  split
  · split
    · rename_i tg rs _ π x1 hp
      have h1 : EB x1 := by
        unfold Entelia.Engine.takePend at hp
        split at hp
        · split at hp
          · cases hp; exact h.pend _
          · cases hp
        · cases hp
      unfold Entelia.Engine.onResp
      split <;> exact h1.respond C _ _ _
    · exact h
  all_goals try simp only [EState.fresh]
  all_goals (repeat' split) <;> eb_close

theorem EB.act (C : Conf Sid Auth WId UId) {x : EState Sid Auth WId UId} (h : EB x)
    (ch : Choice WId) : EB (act C x ch) := by
  cases ch with
  | dispatch a k => exact h.loop _ _ (fun x a hx => hx.finCtx _ _)
  | recover t =>
    simp only [Entelia.Engine.act]
    split
    · split
      · exact (h.pend _).req _ (.read _)
      · exact h.pend _
    · exact h
  | _ => exact h.req _ (.read _)

theorem EB.init (ι : Nat) : EB (EState.init (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) ι) :=
  fun _ _ h => absurd h (by simp [EState.init])

/-! ## The system invariant: only built transactions reach the Store -/

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- Every Engine request, in its outbox or in the network, is built. -/
def NB (d : SysState (runtime C W U)) : Prop :=
  (∀ x : EState Sid Auth WId UId, d.p .engine = some x → EB x) ∧
  ∀ p ∈ d.n, p.src = .mach .engine → ∀ t T, p.body = .req t T → Built T

theorem NB.step {d d' : SysState (runtime C W U)} (h : NB C W U d)
    (hst : Step (runtime C W U) d d') : NB C W U d' := by
  obtain ⟨he, hn⟩ := h
  cases hst with
  | @«local» i x x' hx ht =>
    refine ⟨?_, hn⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi
      dsimp only at hy; rw [upd_same] at hy; cases hy
      have hx' : EB x := he x hx
      rcases ht with ⟨i₁, e, i₂, _, rfl⟩ | ⟨ch, rfl⟩
      · exact EB.handle C (x := { x with inbox := i₁ ++ i₂ }) hx' e
      · exact hx'.act C ch
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy
  | @send i x x' a c hx ht =>
    by_cases hi : Mid.engine = i
    · subst hi
      obtain ⟨o₁, o₂, hout, rfl⟩ := ht
      have hx' : EB x := he x hx
      refine ⟨?_, ?_⟩
      · intro y hy
        dsimp only at hy; rw [upd_same] at hy; cases hy
        exact fun a' c' h' => hx' a' c' (by rw [hout]; exact mem_of_mem_drop h')
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun _ t T hb => hx' a c (by rw [hout]; simp) t T hb
        · exact hn p hp
    · refine ⟨?_, ?_⟩
      · intro y hy; dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun h' => absurd (Addr.mach.inj h') (Ne.symm hi)
        · exact hn p hp
  | @recv j y y' a c n₁ n₂ hnet hy ht =>
    refine ⟨?_, fun p hp => hn p (by rw [hnet]; exact mem_of_mem_drop hp)⟩
    intro z hz
    by_cases hj : Mid.engine = j
    · subst hj
      dsimp only at hz; rw [upd_same] at hz; cases hz
      subst ht
      exact he y hy
    · dsimp only at hz; rw [upd_ne _ _ hj] at hz; exact he z hz
  | @store i t T n₁ n₂ hnet ha =>
    refine ⟨he, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact fun h' => (by cases h')
    · exact hn p (by rw [hnet]; exact mem_of_mem_drop hp)
  | @denied i t T n₁ n₂ hnet _ =>
    refine ⟨he, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact fun h' => (by cases h')
    · exact hn p (by rw [hnet]; exact mem_of_mem_drop hp)
  | @loss m n₁ n₂ hnet =>
    exact ⟨he, fun p hp => hn p (by rw [hnet]; exact mem_of_mem_drop hp)⟩
  | @dup m n₁ n₂ hnet =>
    refine ⟨he, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hn _ (by rw [hnet]; simp)
    · exact hn p hp
  | @crash i x hx =>
    refine ⟨?_, hn⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy
  | @restart i hx =>
    refine ⟨?_, hn⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy; exact EB.init _
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy

theorem NB.reach : ∀ d, System.Reach (runtime C W U) d → NB C W U d := by
  intro d hd
  induction hd with
  | init h =>
    subst h
    refine ⟨?_, fun _ h => by cases h⟩
    intro x hx; simp only [SysState.init] at hx; cases hx; exact EB.init 0
  | step _ hst ih => exact ih.step C W U hst

/-- Every reachable step leaves the Store unchanged or applies a built transaction. -/
theorem built_change {d d' : SysState (runtime C W U)} (hd : System.Reach (runtime C W U) d)
    (hst : Step (runtime C W U) d d') : d'.s = d.s ∨ ∃ T, Built T ∧ d'.s = T.apply d.s := by
  rcases store_change hst with h | ⟨i, t, T, n₁, n₂, hnet, ha, h⟩
  · exact .inl h
  · have hi : i = .engine := ha
    subst hi
    exact .inr ⟨T, (NB.reach C W U d hd).2 ⟨.mach .engine, .store, .req t T⟩ (by rw [hnet]; simp) rfl t T rfl, h⟩

/-- A Store property kept by every built transaction holds in every reachable state. -/
theorem built_invariant (Q : St → Prop) (hQ : ∀ T s, Built T → Q s → Q (T.apply s))
    (h0 : Q (genesisStore C.idx0 C.cache0)) : ∀ d, System.Reach (runtime C W U) d → Q d.s := by
  intro d hd
  induction hd with
  | init h => subst h; exact h0
  | step hr hst ih =>
    rcases built_change C W U hr hst with h | ⟨T, hT, h⟩
    · rw [h]; exact ih
    · rw [h]; exact hQ T _ hT ih

end System

/-! ## E-T10, first part: at most one version per attempt -/

theorem update_append (s : St) (W₁ W₂ : List (Key × Option VV)) :
    update s (W₁ ++ W₂) = update (update s W₂) W₁ := by
  induction W₁ with
  | nil => rfl
  | cons kv W₁ ih => obtain ⟨k, v⟩ := kv; funext k'; simp only [List.cons_append, update, ih]

theorem update_map_frame {α : Type} (s : St) (l : List α) (f : α → Key × Option VV) (k : Key)
    (h : ∀ a ∈ l, (f a).1 ≠ k) : update s (l.map f) k = s k := by
  apply update_not_mem
  intro v hv
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hv
  exact h a ha (by rw [he])

/-- Every version from an attempt has a status other than active, and is the only version
    from that attempt. -/
def VInv (s : St) : Prop :=
  ∀ v r x, verOf (s (.ver v)) = some r → r.origin = some x →
    (s (.ast x)).isSome ∧ s (.ast x) ≠ some (.status .active) ∧
    ∀ w r', verOf (s (.ver w)) = some r' → r'.origin = some x → w = v

section VInvLemmas

theorem VInv.frame {s s' : St} (h : VInv s) (hv : ∀ w, s' (.ver w) = s (.ver w))
    (ha : ∀ y, s' (.ast y) = s (.ast y)) : VInv s' := by
  intro v r x hr ho
  rw [hv] at hr; rw [ha]
  obtain ⟨h1, h2, h3⟩ := h v r x hr ho
  exact ⟨h1, h2, fun w r' hr' ho' => h3 w r' (by rw [← hv]; exact hr') ho'⟩

theorem VInv.setAst {s s' : St} (h : VInv s) (x : Id) (st : Status) (hst : st ≠ .active)
    (hv : ∀ w, s' (.ver w) = s (.ver w))
    (ha : ∀ y, s' (.ast y) = if y = x then some (.status st) else s (.ast y)) : VInv s' := by
  intro v r y hr ho
  rw [hv] at hr
  obtain ⟨h1, h2, h3⟩ := h v r y hr ho
  refine ⟨?_, ?_, fun w r' hr' ho' => h3 w r' (by rw [← hv]; exact hr') ho'⟩
  · rw [ha]; split
    · rfl
    · exact h1
  · rw [ha]; split
    · intro he; cases he; exact hst rfl
    · exact h2

theorem VInv.create {s s' : St} (h : VInv s) (x : Id) (hx : s (.ast x) = none)
    (hv : ∀ w, s' (.ver w) = s (.ver w))
    (ha : ∀ y, s' (.ast y) = if y = x then some (.status .active) else s (.ast y)) : VInv s' := by
  intro v r y hr ho
  rw [hv] at hr
  obtain ⟨h1, h2, h3⟩ := h v r y hr ho
  have hy : y ≠ x := by rintro rfl; rw [hx] at h1; cases h1
  refine ⟨?_, ?_, fun w r' hr' ho' => h3 w r' (by rw [← hv]; exact hr') ho'⟩
  · rw [ha, if_neg hy]; exact h1
  · rw [ha, if_neg hy]; exact h2

theorem VInv.delVer {s s' : St} (h : VInv s) (v₀ : Id)
    (hv : ∀ w, s' (.ver w) = if w = v₀ then none else s (.ver w))
    (ha : ∀ y, s' (.ast y) = s (.ast y)) : VInv s' := by
  intro v r y hr ho
  rw [hv] at hr
  split at hr
  · simp [verOf] at hr
  · obtain ⟨h1, h2, h3⟩ := h v r y hr ho
    refine ⟨(by rw [ha]; exact h1), (by rw [ha]; exact h2), fun w r' hr' ho' => ?_⟩
    rw [hv] at hr'
    split at hr'
    · simp [verOf] at hr'
    · exact h3 w r' hr' ho'

theorem VInv.commit {s s' : St} (h : VInv s) (v' : Id) (R : VerRec Sid Auth) (hv' : verOf (s (.ver v')) = none)
    (hR : ∀ x, R.origin = some x → s (.ast x) = some (.status .active) ∧
      ∀ y, s' (.ast y) = if y = x then some (.status .committed) else s (.ast y))
    (hn : R.origin = none → ∀ y, s' (.ast y) = s (.ast y))
    (hv : ∀ w, s' (.ver w) = if w = v' then some (.ver R) else s (.ver w)) : VInv s' := by
  -- versions from attempt x in s', and the status of x
  intro v r y hr ho
  rw [hv] at hr
  split at hr
  · rename_i hvv; subst hvv
    simp [verOf] at hr; subst hr
    obtain ⟨hact, ha⟩ := hR y ho
    refine ⟨?_, ?_, ?_⟩
    · rw [ha, if_pos rfl]; rfl
    · rw [ha, if_pos rfl]; intro he; cases he
    intro w r' hr' ho'
    rw [hv] at hr'
    split at hr'
    · assumption
    · exact absurd hact ((h w r' y hr' ho').2.1)
  · obtain ⟨h1, h2, h3⟩ := h v r y hr ho
    have hast : s' (.ast y) = s (.ast y) := by
      rcases hro : R.origin with _ | x
      · exact hn hro y
      · obtain ⟨hact, ha⟩ := hR x hro
        rw [ha]
        have : y ≠ x := by rintro rfl; exact h2 hact
        rw [if_neg this]
    refine ⟨(by rw [hast]; exact h1), (by rw [hast]; exact h2), fun w r' hr' ho' => ?_⟩
    rw [hv] at hr'
    split at hr'
    · rename_i hw; subst hw
      simp [verOf] at hr'; subst hr'
      exact absurd (hR y ho').1 h2
    · exact h3 w r' hr' ho'

end VInvLemmas

/-- Every built transaction keeps `VInv`. -/
theorem VInv.built {T : TX} (hT : Built T) {s : St} (h : VInv s) : VInv (T.apply s) := by
  unfold Txn.apply
  split
  case isFalse => exact h
  rename_i happ
  cases hT with
  | read ks => exact h
  | create x A rcs =>
    simp only [txCreate, Txn.applies, Bool.and_eq_true, Option.isNone_iff_eq_none] at happ
    have hx : s (.ast x) = none := by
      have := happ.1.1.1.2; simpa [restrict] using this
    refine h.create x hx (fun w => ?_) (fun y => ?_)
    · simp only [txCreate, List.cons_append, update, reduceCtorEq, ite_false]
      exact update_map_frame _ _ _ _ (by simp)
    · simp only [txCreate, List.cons_append, update, reduceCtorEq, ite_false, Key.ast.injEq]
      split
      · rfl
      · exact update_map_frame _ _ _ _ (by simp)
  | stage x k o b =>
    refine h.frame (fun w => ?_) (fun y => ?_) <;> simp [txStage, update]
  | stageU κ l o b =>
    refine h.frame (fun w => ?_) (fun y => ?_) <;> simp [txStageU, update]
  | fail x k =>
    refine h.setAst x .failed (by decide) (fun w => ?_) (fun y => ?_) <;> simp [txFail, update]
  | assoc κ A =>
    refine h.frame (fun w => ?_) (fun y => ?_) <;> simp [txAssoc, update]
  | close κ l =>
    refine h.frame (fun w => ?_) (fun y => ?_) <;> simp [txClose, update]
  | restore v η t i κ l =>
    refine h.frame (fun w => ?_) (fun y => ?_) <;> simp [txRestore, update]
  | colObj o m =>
    refine h.frame (fun w => ?_) (fun y => ?_) <;> simp [txColObj, update]
  | colVer v hv η r p rcs =>
    refine h.delVer v (fun w => ?_) (fun y => ?_)
    · simp only [txColVer, update, Key.ver.injEq]
      split
      · rfl
      · exact update_map_frame _ _ _ _ (by simp)
    · simp only [txColVer, update, reduceCtorEq, ite_false]
      exact update_map_frame _ _ _ _ (by simp)
  | colAtt x st rcs =>
    refine h.setAst x .released (by decide) (fun w => ?_) (fun y => ?_)
    · simp only [txColAtt, update, reduceCtorEq, ite_false]
      exact update_map_frame _ _ _ _ (by simp)
    · simp only [txColAtt, update, Key.ast.injEq]
      split
      · rfl
      · exact update_map_frame _ _ _ _ (by simp)
  | commit o v' P =>
    simp only [txCommit, Txn.applies, Bool.and_eq_true] at happ
    have hv' : verOf (s (.ver v')) = none := by
      have := happ.1.1.1.1.1.2; simpa [restrict, Option.isNone_iff_eq_none] using this
    have hframe : ∀ k, (∀ v : Option VV, (k, v) ∉ originW (Sid := Sid) (Auth := Auth) o) → (∀ so, k ≠ .stage so) → (∀ so, k ≠ .rc so) →
        (∀ i, k ≠ .node (v', i)) → k ≠ .head → (∀ n, k ≠ .pos n) → k ≠ .ver v' →
        update s ((txCommit o v' P).W) k = s k := by
      intro k h1 h2 h3 h4 h5 h6 h7
      apply update_not_mem
      intro v hv
      simp only [txCommit, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq,
        List.not_mem_nil] at hv
      rcases hv with ((((⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | hv) | hv) | ⟨so, -, hk, -⟩) |
          ⟨⟨so, c⟩, -, hk, -⟩) | ⟨⟨i, n⟩, -, hk, -⟩
      · exact h7 rfl
      · exact h6 _ rfl
      · exact h5 rfl
      · exact hv
      · exact h1 v hv
      · exact h2 so hk.symm
      · exact h3 so hk.symm
      · exact h4 i hk.symm
    refine h.commit (s' := update s (txCommit o v' P).W) v'
      ⟨some P.base, P.depth + 1, some P.record, P.idx, P.rcs.map Prod.fst,
        (match o with | .worker x _ => some x | .user .. => none), P.job⟩ hv' ?_ ?_ ?_
    · intro x hx
      cases o with
      | user => simp at hx
      | worker x' k =>
        simp at hx; subst hx
        refine ⟨?_, fun y => ?_⟩
        · have := happ.1.1.1.1.2
          simp only [originOK, attIs, Bool.and_eq_true, decide_eq_true_eq] at this
          have h := this.1.2
          simp only [restrict, originKeys, List.mem_append, List.mem_cons, reduceCtorEq,
            List.mem_map, false_or, or_true, true_or, ite_true] at h
          unfold statusOf at h
          split at h
          · rename_i st hs; cases h; exact hs
          · cases h
        · by_cases hy : y = x'
          · subst hy
            simp only [if_true]
            simp [txCommit, update, originW]
          · rw [if_neg hy]
            apply hframe
            · intro v hv; simp [originW] at hv; exact hy hv.1
            all_goals simp
    · intro hn y
      apply hframe
      · intro v hv; cases o with
        | user => simp [originW] at hv
        | worker => simp at hn
      all_goals simp
    · intro w
      by_cases hw : w = v'
      · subst hw; simp [txCommit, update]; cases o <;> rfl
      · rw [if_neg hw]
        apply hframe
        · intro v hv; cases o <;> simp [originW] at hv
        all_goals simp [hw]

/-- E-T10, first part: at most one version per attempt, in every reachable Store. -/
theorem e_T10_attempt (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
    (U : UId → RMachine Sid Auth WId UId) :
    ∀ d, System.Reach (runtime C W U) d →
      ∀ v w r r' x, verOf (d.s (.ver v)) = some r → verOf (d.s (.ver w)) = some r' →
        r.origin = some x → r'.origin = some x → v = w := by
  have hinv := built_invariant C W U VInv (fun T s hT h => VInv.built hT h) ?_
  · intro d hd v w r r' x hr hr' ho ho'
    exact ((hinv d hd v r x hr ho).2.2 w r' hr' ho').symm
  · intro v r x hr ho
    exfalso
    by_cases hv : v = genesisId
    · subst hv
      simp [genesisStore, update, verOf] at hr
      subst hr; simp at ho
    · have : genesisStore (WId := WId) (UId := UId) C.idx0 C.cache0 (.ver v) = none := by
        simp only [genesisStore, List.cons_append, update, reduceCtorEq, ite_false, Key.ver.injEq,
          hv, List.nil_append]
        rw [update_map_frame _ _ _ _ (by simp)]
      rw [this] at hr; simp [verOf] at hr

/-! ## E-T4, frame part: transactions off the decoded keys leave `Decode_K` unchanged -/

/-- The keys decoding reads: the head, versions, tree nodes, objects. -/
def Key.dec : Key → Bool
  | .head | .ver _ | .node _ | .obj _ => true
  | _ => false

/-- Two Stores agree on the keys decoding reads. -/
def AgreeDec (s s' : St) : Prop := ∀ k, k.dec = true → s' k = s k

section Congr

theorem content_congr {s s' : St} (h : AgreeDec s s') : content s' = content s := by
  funext o; simp only [content, h (.obj o) rfl]

theorem rowsBag_congr {s s' : St} (h : AgreeDec s s') : rowsBag s' = rowsBag s := by
  funext rs
  induction rs with
  | nil => rfl
  | cons r rs ih => obtain ⟨a, k⟩ := r; simp only [rowsBag, ih, content_congr h]

theorem treeBag_congr {s s' : St} (h : AgreeDec s s') : treeBag s' = treeBag s := by
  funext f z
  induction f generalizing z with
  | zero => rfl
  | succ f ih =>
    simp only [treeBag, h (.node z) rfl, rowsBag_congr h]
    split <;> try rfl
    congr 1; funext c acc; rw [ih]

theorem resolve_congr {s s' : St} (h : AgreeDec s s') : resolve s' = resolve s := by
  funext v; cases v <;> simp only [resolve, rowsBag_congr h, treeBag_congr h]

theorem chain_congr {s s' : St} (h : AgreeDec s s') : chain s' = chain s := by
  funext f v
  induction f generalizing v with
  | zero => rfl
  | succ f ih => simp only [chain, h (.ver v) rfl, ih]

theorem headChain_congr {s s' : St} (h : AgreeDec s s') : headChain s' = headChain s := by
  unfold headChain
  rw [h .head rfl]
  cases headOf (s .head) with
  | none => rfl
  | some p => obtain ⟨v, η⟩ := p; simp only [h (.ver v) rfl, chain_congr h]

theorem decode_congr {s s' : St} (h : AgreeDec s s') (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) : decode K s' = decode K s := by
  unfold decode
  rw [headChain_congr h, resolve_congr h]

end Congr

/-- A transaction that writes no decoded key leaves `Decode_K` unchanged. -/
theorem decode_apply_frame (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) (T : TX) (s : St)
    (hW : ∀ kv ∈ T.W, kv.1.dec = false) : decode K (T.apply s) = decode K s := by
  apply decode_congr _ K
  intro k hk
  apply Txn.apply_frame
  intro v hv
  have := hW _ hv
  simp only at this
  rw [hk] at this; cases this

/-- E-T4, frame part: attempt creation, failure and release, opening and closing connections,
    and reads leave the decoded Kernel state unchanged, on every Store. -/
theorem decode_frame_built (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) {T : TX}
    (hT : Built T) (hk : (∃ x A rcs, T = txCreate x A rcs) ∨ (∃ x k, T = txFail x k) ∨
      (∃ κ A, T = txAssoc κ A) ∨ (∃ κ l, T = txClose κ l) ∨ (∃ x st rcs, T = txColAtt x st rcs) ∨
      (∃ ks, T = readTx ks)) (s : St) : decode K (T.apply s) = decode K s := by
  apply decode_apply_frame
  rcases hk with ⟨x, A, rcs, rfl⟩ | ⟨x, k, rfl⟩ | ⟨κ, A, rfl⟩ | ⟨κ, l, rfl⟩ | ⟨x, st, rcs, rfl⟩ |
      ⟨ks, rfl⟩
  · intro kv hkv
    simp only [txCreate, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at hkv
    rcases hkv with (rfl | rfl | h) | ⟨_, -, rfl⟩
    · rfl
    · rfl
    · cases h
    · rfl
  · intro kv hkv; simp only [txFail, List.mem_cons, List.not_mem_nil] at hkv
    rcases hkv with rfl | h
    · rfl
    · cases h
  · intro kv hkv; simp only [txAssoc, List.mem_cons, List.not_mem_nil] at hkv
    rcases hkv with rfl | h
    · rfl
    · cases h
  · intro kv hkv; simp only [txClose, List.mem_cons, List.not_mem_nil] at hkv
    rcases hkv with rfl | h
    · rfl
    · cases h
  · intro kv hkv; simp only [txColAtt, List.mem_cons, List.mem_map] at hkv
    rcases hkv with rfl | ⟨_, -, rfl⟩
    · rfl
    · rfl
  · intro kv hkv; simp [readTx] at hkv

end Entelia.Engine
