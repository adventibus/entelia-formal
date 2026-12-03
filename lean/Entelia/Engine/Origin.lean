/-
  Entelia Engine — protocol soundness (E-T3, first part, and E-T3 whole)
  Source: `spec/engine.md` E4.3, E8.2.

  A version from attempt `x` answers a `Result(x)` that `x`'s Worker sent, earlier in the run
  (`e_T3_origin`). Along a run `tr`, `Seen tr k x` says Worker `k` sent some `Result(x)`. The
  Engine starts a validation for `x` and `k` only on a `Result(x)` received from `k`; the commit
  transaction it builds names that origin, and it applies only if `x` is an attempt of `k`. So
  every version from `x` is backed by a `Result` of `x`'s Worker. With `e_T3_execute`, this proves
  E-T3 (`e_T3`).
-/

import Entelia.Engine.Protocol

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => Store Sid Auth WId UId
local notation "VV" => Val Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)

/-! ## Origins -/

/-- `T` writes a version from attempt `x`. -/
def WritesOrigin (T : TX) (x : Id) : Prop :=
  ∃ v r, (Key.ver v, some (Val.ver r)) ∈ T.W ∧ r.origin = some x

/-- A transaction that writes a version from attempt `x` is a commit for `x` and a Worker `k`
    that sent `Result(x)`. -/
def TOrig (seen : WId → Id → Prop) (T : TX) : Prop :=
  ∀ x, WritesOrigin T x → ∃ k v' P, T = txCommit (.worker x k) v' P ∧ seen k x

/-- An origin backed by a `Result`. -/
def OSeen (seen : WId → Id → Prop) : Origin WId UId → Prop
  | .worker x k => seen k x
  | .user .. => True

/-- A purpose whose origin is backed. -/
def POrig (seen : WId → Id → Prop) : Purpose Sid Auth WId UId → Prop
  | .val o _ _ _ _ => OSeen seen o
  | .commit o _ _ _ _ => OSeen seen o
  | .probe o _ _ _ _ => OSeen seen o
  | _ => True

theorem TOrig.noVer {seen : WId → Id → Prop} {T : TX}
    (h : ∀ v r, (Key.ver v, some (Val.ver r)) ∉ T.W) : TOrig seen T := by
  intro x ⟨v, r, hm, _⟩; exact absurd hm (h v r)

theorem TOrig.commit {seen : WId → Id → Prop} (o : Origin WId UId) (v' : Id) (P : Plan Sid Auth)
    (ho : OSeen seen o) : TOrig seen (txCommit o v' P) := by
  intro x ⟨v, r, hm, hr⟩
  simp only [txCommit, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq,
    List.not_mem_nil] at hm
  rcases hm with ((((⟨-, hv⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | h1) | h1) | ⟨_, -, h1, -⟩) |
      ⟨_, -, h1, -⟩) | ⟨_, -, h1, -⟩
  · cases hv
    cases o with
    | worker x' k => simp at hr; subst hr; exact ⟨k, v', P, rfl, ho⟩
    | user => simp at hr
  all_goals first | cases h1 | skip
  cases o <;> simp [originW] at h1

theorem TOrig.mono {seen seen' : WId → Id → Prop} (hs : ∀ k x, seen k x → seen' k x) {T : TX}
    (h : TOrig seen T) : TOrig seen' T := by
  intro x hx; obtain ⟨k, v', P, hT, hk⟩ := h x hx; exact ⟨k, v', P, hT, hs _ _ hk⟩

/-- The Engine's state backs every origin: pending validations and commits, `Result`s in its
    inbox, and the version writes of its queued requests. -/
def EO (seen : WId → Id → Prop) (x : EState Sid Auth WId UId) : Prop :=
  (∀ e ∈ x.pend, POrig seen e.2) ∧
  (∀ k xi r ev, (Addr.mach (Mid.worker k), Content.msg (Msg.result xi r ev)) ∈ x.inbox → seen k xi) ∧
  (∀ a t T, (a, Content.req t T) ∈ x.out → TOrig seen T)

section EngineLemmas

theorem EO.req {seen : WId → Id → Prop} {x : EState Sid Auth WId UId} (h : EO seen x)
    {π : Purpose Sid Auth WId UId} (hπ : POrig seen π) {T : TX} (hT : TOrig seen T) :
    EO seen (x.req π T) := by
  refine ⟨?_, h.2.1, ?_⟩
  · intro e he
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · exact hπ
    · exact h.1 e he
  · intro a t T' hm
    simp only [EState.req, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨-, h2⟩ | hm
    · cases h2; exact hT
    · exact h.2.2 a t T' hm

theorem EO.say {seen : WId → Id → Prop} {x : EState Sid Auth WId UId} (h : EO seen x)
    (j : Mid WId UId) (m : Msg Sid Auth) : EO seen (x.say j m) := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro a t T hm
  simp only [EState.say, List.mem_cons, Prod.mk.injEq] at hm
  rcases hm with ⟨-, h2⟩ | hm
  · cases h2
  · exact h.2.2 a t T hm

theorem EO.seq {seen : WId → Id → Prop} {x : EState Sid Auth WId UId} (h : EO seen x) (n : Nat) :
    EO seen { x with seq := n } := h

theorem EO.foldl_say {seen : WId → Id → Prop} {x : EState Sid Auth WId UId} (h : EO seen x)
    (A : AssocRec UId) (κ : Id) (es : List (Nat × Blob)) :
    EO seen (es.foldl (fun x e => x.say (.user A.user) (.deliver κ e.1 e.2)) x) := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih => exact ih (h.say _ _)

theorem EO.loop {A : Type} {seen : WId → Id → Prop} {x : EState Sid Auth WId UId} (h : EO seen x)
    (q : Query Sid Auth WId UId A) (rs)
    {mk : List (Store Sid Auth WId UId) → Purpose Sid Auth WId UId}
    {fin : EState Sid Auth WId UId → A → EState Sid Auth WId UId}
    (hmk : ∀ rs, POrig seen (mk rs)) (hfin : ∀ x a, EO seen x → EO seen (fin x a)) :
    EO seen (loop x q rs mk fin) := by
  unfold Entelia.Engine.loop
  split
  · exact h.req (hmk _) (TOrig.noVer (by simp [readTx]))
  · exact hfin _ _ h

theorem EO.finVal {seen : WId → Id → Prop} {x : EState Sid Auth WId UId} (h : EO seen x)
    {o : Origin WId UId} (ho : OSeen seen o) (r ev v') (P?) : EO seen (finVal o r ev v' x P?) := by
  unfold Entelia.Engine.finVal
  split
  · exact h.req (by exact ho) (TOrig.commit _ _ _ ho)
  · split
    · exact h.req (by exact trivial) (TOrig.noVer (by simp [readTx]))
    · exact h

theorem EO.startVal (C : Conf Sid Auth WId UId) {seen : WId → Id → Prop}
    {x : EState Sid Auth WId UId} (h : EO seen x) {o : Origin WId UId} (ho : OSeen seen o) (r ev) :
    EO seen (startVal C x o r ev) := by
  unfold Entelia.Engine.startVal
  exact EO.loop (h.seq _) _ _ (fun _ => by exact ho) (fun x a hx => hx.finVal ho _ _ _ _)

theorem EO.afterCommit (C : Conf Sid Auth WId UId) {seen : WId → Id → Prop}
    {x : EState Sid Auth WId UId} (h : EO seen x) (applied ρ) {o : Origin WId UId}
    (ho : OSeen seen o) (r ev v' P) : EO seen (afterCommit C x applied ρ o r ev v' P) := by
  unfold Entelia.Engine.afterCommit
  split
  · split
    · exact h.say _ _
    · split
      · exact h.say _ _
      · exact h
  · split
    · exact h.startVal C ho r ev
    · split
      · exact h.req (by exact trivial) (TOrig.noVer (by simp [readTx]))
      · exact h

end EngineLemmas

set_option hygiene false in
/-- Close a goal `EO seen (…)`, given `h : EO seen x`. -/
macro "eo_close" : tactic => `(tactic| first
  | exact h
  | exact h.say _ _
  | exact (h.say _ _).say _ _
  | exact h.startVal C (by simp_all [OSeen, POrig]) _ _
  | exact h.foldl_say _ _ _
  | (refine EO.req h (by simp_all [POrig, OSeen]) (TOrig.noVer ?_); intro v r hv; simp_all [readTx,
      txCreate, txStage, txStageU, txFail, txAssoc, txClose, txRestore, txColObj, txColVer, txColAtt])
  | (refine EO.req (h.seq _) (by simp_all [POrig, OSeen]) (TOrig.noVer ?_); intro v r hv;
      simp_all [readTx, txCreate, txStage, txStageU, txAssoc])
  | exact h.loop _ _ (fun _ => by exact trivial) (fun x a hx => by
      unfold Entelia.Engine.finRestore; split
      · exact hx.req (by exact trivial) (TOrig.noVer (by simp [txRestore]))
      · exact hx)
  | exact h.loop _ _ (fun _ => by exact trivial) (fun x es hx => hx.foldl_say _ _ _))

theorem EO.respond (C : Conf Sid Auth WId UId) {seen : WId → Id → Prop}
    {x : EState Sid Auth WId UId} (h : EO seen x) {π : Purpose Sid Auth WId UId}
    (hπ : POrig seen π) (ρ applied) : EO seen (respond C x π ρ applied) := by
  cases π with
  | ctx a k rs =>
    refine h.loop _ _ (fun _ => by exact trivial) ?_
    intro x D hx; unfold Entelia.Engine.finCtx; split
    · exact (hx.seq _).req (by exact trivial) (TOrig.noVer (by simp [readTx]))
    · exact hx
  | val o r ev v' rs => exact h.loop _ _ (fun _ => hπ) (fun x a hx => hx.finVal hπ _ _ _ _)
  | commit o r ev v' P => exact h.afterCommit C _ _ hπ r ev v' P
  | probe o r ev v' P => exact h.afterCommit C _ _ hπ r ev v' P
  | restoreQ i κ l rs =>
    refine h.loop _ _ (fun _ => by exact trivial) ?_
    intro x t? hx; unfold Entelia.Engine.finRestore; split
    · exact hx.req (by exact trivial) (TOrig.noVer (by simp [txRestore]))
    · exact hx
  | out κ A rs => exact h.loop _ _ (fun _ => by exact trivial) (fun x es hx => hx.foldl_say _ _ _)
  | _ =>
    simp only [Entelia.Engine.respond, EState.fresh]
    repeat' split
    all_goals eo_close

theorem EO.handle (C : Conf Sid Auth WId UId) {seen : WId → Id → Prop}
    {x : EState Sid Auth WId UId} (h : EO seen x)
    (e : Addr (Mid WId UId) × RContent Sid Auth WId UId)
    (he : ∀ k xi r ev, e = (.mach (.worker k), .msg (.result xi r ev)) → seen k xi) :
    EO seen (handle C x e) := by
  unfold Entelia.Engine.handle
  split
  · split
    · rename_i tg rs _ π x1 hp
      have hh : POrig seen π ∧ EO seen x1 := by
        unfold Entelia.Engine.takePend at hp
        split at hp
        · split at hp
          · rename_i e' he'
            cases hp
            exact ⟨h.1 e' (List.mem_of_find?_eq_some he'),
              fun e'' he'' => h.1 e'' (List.mem_filter.mp he'').1, h.2.1, h.2.2⟩
          · cases hp
        · cases hp
      unfold Entelia.Engine.onResp
      split <;> exact hh.2.respond C hh.1 _ _
    · exact h
  · rename_i k m
    split
    · exact h.say _ _
    · rename_i xi r ev
      exact h.startVal C (o := .worker xi k) (he k xi r ev rfl) r ev
    all_goals try simp only [EState.fresh]
    all_goals (repeat' split) <;> eo_close
  all_goals try simp only [EState.fresh]
  all_goals (repeat' split) <;> eo_close

theorem EO.act (C : Conf Sid Auth WId UId) {seen : WId → Id → Prop}
    {x : EState Sid Auth WId UId} (h : EO seen x) (ch : Choice WId) : EO seen (act C x ch) := by
  cases ch with
  | dispatch a k =>
    refine h.loop _ _ (fun _ => by exact trivial) ?_
    intro x D hx; unfold Entelia.Engine.finCtx; split
    · exact (hx.seq _).req (by exact trivial) (TOrig.noVer (by simp [readTx]))
    · exact hx
  | recover t =>
    simp only [Entelia.Engine.act]
    split
    · rename_i e π he
      have hπ : POrig seen π := h.1 _ (List.mem_of_find?_eq_some he)
      have hf : EO seen { x with pend := x.pend.filter fun e => decide (e.1 ≠ t) } :=
        ⟨fun e he => h.1 e (List.mem_filter.mp he).1, h.2.1, h.2.2⟩
      split
      · exact hf.req (by exact hπ) (TOrig.noVer (by simp [readTx]))
      · exact hf
    · exact h
  | _ => exact h.req (by exact trivial) (TOrig.noVer (by simp [readTx]))

theorem EO.mono {seen seen' : WId → Id → Prop} (hs : ∀ k x, seen k x → seen' k x)
    {x : EState Sid Auth WId UId} (h : EO seen x) : EO seen' x := by
  refine ⟨fun e he => ?_, fun k xi r ev hm => hs _ _ (h.2.1 k xi r ev hm),
    fun a t T hm => (h.2.2 a t T hm).mono hs⟩
  have := h.1 e he
  revert this
  rcases e with ⟨_, π⟩
  cases π <;> simp only [POrig] <;> first | exact fun _ => trivial | skip
  all_goals rename_i o _ _ _ _; cases o <;> simp only [OSeen] <;> first | exact hs _ _ | exact id

theorem EO.init (seen : WId → Id → Prop) (ι : Nat) :
    EO seen (EState.init (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) ι) :=
  ⟨fun _ h => absurd h (by simp [EState.init]), fun _ _ _ _ h => absurd h (by simp [EState.init]),
   fun _ _ _ h => absurd h (by simp [EState.init])⟩

/-- An applied commit for attempt `x` and Worker `k` finds `x` an attempt of `k`. -/
theorem commit_applies_att {o : Origin WId UId} {x : Id} {k : WId} (ho : o = .worker x k)
    {v' : Id} {P : Plan Sid Auth} {s : St} (happ : (txCommit o v' P).applies s = true) :
    ∃ A, attOf (s (.att x)) = some A ∧ A.worker = k := by
  subst ho
  simp only [txCommit, Txn.applies, Bool.and_eq_true] at happ
  have := happ.1.1.1.1.2
  simp only [originOK, attIs, Bool.and_eq_true, decide_eq_true_eq] at this
  have h := this.1.1
  simp only [restrict, originKeys, List.mem_append, List.mem_cons, List.mem_map, reduceCtorEq,
    false_or, or_true, true_or, ite_true] at h
  split at h
  · rename_i B hB; exact ⟨B, hB, of_decide_eq_true h⟩
  · cases h

/-! ## The system invariant along a run -/

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- Along run `tr`, Worker `k` sent some `Result(x)`. -/
def Seen (tr : List (SysState (runtime C W U))) (k : WId) (x : Id) : Prop :=
  ∃ d₁ ∈ tr, ∃ rr ev, ⟨.mach (.worker k), .mach .engine, .msg (.result x rr ev)⟩ ∈ d₁.n

/-- The origin invariant at state `d` of run `tr`. -/
def OJ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)) : Prop :=
  (∀ x : EState Sid Auth WId UId, d.p .engine = some x → EO (Seen C W U tr) x) ∧
  (∀ p ∈ d.n, p.src = .mach .engine → ∀ t T, p.body = .req t T → TOrig (Seen C W U tr) T) ∧
  ∀ v r x, verOf (d.s (.ver v)) = some r → r.origin = some x →
    ∃ A, attOf (d.s (.att x)) = some A ∧ Seen C W U tr A.worker x

theorem Seen.mono {tr : List (SysState (runtime C W U))} (d' : SysState (runtime C W U)) {k x}
    (h : Seen C W U tr k x) : Seen C W U (d' :: tr) k x := by
  obtain ⟨d₁, hd, rr, ev, hp⟩ := h; exact ⟨d₁, List.mem_cons_of_mem _ hd, rr, ev, hp⟩

theorem OJ.step {tr : List (SysState (runtime C W U))} {d d' : SysState (runtime C W U)}
    (hd : System.Reach (runtime C W U) d) (hdt : d ∈ tr)
    (h : OJ C W U tr d) (hst : Step (runtime C W U) d d') : OJ C W U (d' :: tr) d' := by
  obtain ⟨he, hn, hv⟩ := h
  have hm : ∀ k x, Seen C W U tr k x → Seen C W U (d' :: tr) k x := fun k x => Seen.mono C W U d'
  have hv' : ∀ v r x, verOf (d.s (.ver v)) = some r → r.origin = some x →
      ∃ A, attOf (d.s (.att x)) = some A ∧ Seen C W U (d' :: tr) A.worker x := by
    intro v r x hr ho; obtain ⟨A, hA, hs⟩ := hv v r x hr ho; exact ⟨A, hA, hm _ _ hs⟩
  have hn' : ∀ p ∈ d.n, p.src = .mach .engine → ∀ t T, p.body = .req t T →
      TOrig (Seen C W U (d' :: tr)) T := fun p hp h1 t T hb => (hn p hp h1 t T hb).mono hm
  show (∀ x : EState Sid Auth WId UId, d'.p .engine = some x → EO (Seen C W U (d' :: tr)) x) ∧
    (∀ p ∈ d'.n, p.src = .mach .engine → ∀ t T, p.body = .req t T →
      TOrig (Seen C W U (d' :: tr)) T) ∧
    ∀ v r x, verOf (d'.s (.ver v)) = some r → r.origin = some x →
      ∃ A, attOf (d'.s (.att x)) = some A ∧ Seen C W U (d' :: tr) A.worker x
  generalize Seen C W U (d' :: tr) = S at hm hv' hn' ⊢
  cases hst with
  | @«local» i x x' hx ht =>
    refine ⟨?_, hn', hv'⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi
      dsimp only at hy; rw [upd_same] at hy; cases hy
      have h0 : EO (Seen C W U tr) x := he x hx
      refine EO.mono hm ?_
      rcases ht with ⟨i₁, e, i₂, hin, rfl⟩ | ⟨ch, rfl⟩
      · refine EO.handle C (x := { x with inbox := i₁ ++ i₂ })
          ⟨h0.1, fun k xi r ev hm' => h0.2.1 k xi r ev (by rw [hin]; exact mem_of_mem_drop hm'),
            h0.2.2⟩ e ?_
        intro k xi r ev he'
        exact h0.2.1 k xi r ev (by rw [hin, ← he']; simp)
      · exact h0.act C ch
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact (he y hy).mono hm
  | @send i x x' a c hx ht =>
    by_cases hi : Mid.engine = i
    · subst hi
      obtain ⟨o₁, o₂, hout, rfl⟩ := ht
      have h0 : EO (Seen C W U tr) x := he x hx
      refine ⟨?_, ?_, hv'⟩
      · intro y hy
        dsimp only at hy; rw [upd_same] at hy; cases hy
        exact EO.mono hm ⟨h0.1, h0.2.1,
          fun a' t T hm' => h0.2.2 a' t T (by rw [hout]; exact mem_of_mem_drop hm')⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · intro _ t T hb
          simp only at hb; subst hb
          exact (h0.2.2 a t T (by rw [hout]; simp)).mono hm
        · exact hn' p hp
    · refine ⟨?_, ?_, hv'⟩
      · intro y hy; dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact (he y hy).mono hm
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun h' => absurd (Addr.mach.inj h') (Ne.symm hi)
        · exact hn' p hp
  | @recv j y y' a c n₁ n₂ hnet hy ht =>
    refine ⟨?_, fun p hp => hn' p (by rw [hnet]; exact mem_of_mem_drop hp), hv'⟩
    intro z hz
    by_cases hj : Mid.engine = j
    · subst hj
      dsimp only at hz; rw [upd_same] at hz; cases hz
      have h0 : EO (Seen C W U tr) y := he y hy
      subst ht
      refine EO.mono hm ⟨h0.1, ?_, h0.2.2⟩
      intro k xi r ev hm'
      simp only [List.mem_append, List.mem_singleton] at hm'
      rcases hm' with hm' | hm'
      · exact h0.2.1 k xi r ev hm'
      · simp only [Prod.mk.injEq] at hm'
        obtain ⟨rfl, rfl⟩ := hm'
        exact ⟨d, hdt, r, ev, by rw [hnet]; simp⟩
    · dsimp only at hz; rw [upd_ne _ _ hj] at hz; exact (he z hz).mono hm
  | @store i t T n₁ n₂ hnet ha =>
    have hi : i = .engine := ha
    subst hi
    have hT : TOrig S T :=
      hn' ⟨.mach .engine, .store, .req t T⟩ (by rw [hnet]; simp) rfl t T rfl
    have hB : Built T :=
      (NB.reach C W U d hd).2 ⟨.mach .engine, .store, .req t T⟩ (by rw [hnet]; simp) rfl t T rfl
    refine ⟨fun x hx => (he x hx).mono hm, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact fun h' => (by cases h')
      · exact hn' p (by rw [hnet]; exact mem_of_mem_drop hp)
    · intro v r x hr ho
      show ∃ A, attOf (T.apply d.s (.att x)) = some A ∧ _
      change verOf (T.apply d.s (.ver v)) = some r at hr
      unfold Txn.apply at hr ⊢
      split
      case isFalse hna =>
        rw [if_neg hna] at hr; exact hv' v r x hr ho
      rename_i happ
      rw [if_pos happ] at hr
      rcases update_cases d.s T.W (.ver v) with hu | ⟨w, hw, hu⟩
      · rw [hu] at hr
        obtain ⟨A, hA, hs⟩ := hv' v r x hr ho
        refine ⟨A, ?_, hs⟩
        have := att_mono hB hA
        unfold Txn.apply at this; rw [if_pos happ] at this; exact this
      · rw [hu] at hr
        have hw' : w = some (.ver r) := by
          unfold verOf at hr; split at hr
          · cases hr; rfl
          · cases hr
        subst hw'
        · obtain ⟨k, v', P, rfl, hs⟩ := hT x ⟨v, r, hw, ho⟩
          obtain ⟨A, hA, hk⟩ := commit_applies_att rfl happ
          refine ⟨A, ?_, by rw [hk]; exact hs⟩
          have := att_mono hB hA
          unfold Txn.apply at this; rw [if_pos happ] at this; exact this
  | @denied i t T n₁ n₂ hnet _ =>
    refine ⟨fun x hx => (he x hx).mono hm, ?_, hv'⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact fun h' => (by cases h')
    · exact hn' p (by rw [hnet]; exact mem_of_mem_drop hp)
  | @loss m n₁ n₂ hnet =>
    exact ⟨fun x hx => (he x hx).mono hm,
      fun p hp => hn' p (by rw [hnet]; exact mem_of_mem_drop hp), hv'⟩
  | @dup m n₁ n₂ hnet =>
    refine ⟨fun x hx => (he x hx).mono hm, ?_, hv'⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hn' _ (by rw [hnet]; simp)
    · exact hn' p hp
  | @crash i x hx =>
    refine ⟨?_, hn', hv'⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact (he y hy).mono hm
  | @restart i hx =>
    refine ⟨?_, hn', hv'⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy; exact EO.init _ _
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact (he y hy).mono hm

/-- The head of a run is reachable and satisfies the origin invariant. -/
theorem OJ.trace : ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) tr →
    tr.head? = some d → System.Reach (runtime C W U) d ∧ OJ C W U tr d := by
  intro tr
  induction tr with
  | nil => intro d h; exact absurd h id
  | cons d' rest ih =>
    intro d htr hh
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst d'
    cases rest with
    | nil =>
      have h0 : d = SysState.init (runtime C W U) := htr
      subst h0
      refine ⟨.init rfl, ?_, fun _ h => (by cases h), ?_⟩
      · intro x hx; simp only [SysState.init] at hx; cases hx; exact EO.init _ _
      · intro v r x hr ho
        exfalso
        by_cases hv : v = genesisId
        · subst hv
          simp [SysState.init, runtime, genesisStore, update, verOf] at hr
          subst hr; simp at ho
        · have : genesisStore (WId := WId) (UId := UId) C.idx0 C.cache0 (.ver v) = none := by
            simp only [genesisStore, List.cons_append, update, reduceCtorEq, ite_false,
              Key.ver.injEq, hv, List.nil_append]
            rw [update_map_frame _ _ _ _ (by simp)]
          change verOf (genesisStore C.idx0 C.cache0 (.ver v)) = some r at hr
          rw [this] at hr; simp [verOf] at hr
    | cons d₀ rest' =>
      obtain ⟨hst, htr'⟩ := htr
      obtain ⟨hr, hoj⟩ := ih d₀ htr' rfl
      exact ⟨.step hr hst, hoj.step C W U hr (List.mem_cons_self ..) hst⟩

/-- E-T3, first part: a version from attempt `x` answers a `Result(x)` that `x`'s Worker sent,
    earlier in the run. -/
theorem e_T3_origin : ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) tr →
    tr.head? = some d → ∀ v r x, verOf (d.s (.ver v)) = some r → r.origin = some x →
      ∃ A, attOf (d.s (.att x)) = some A ∧
        ∃ d₁ ∈ tr, ∃ rr ev, ⟨.mach (.worker A.worker), .mach .engine, .msg (.result x rr ev)⟩ ∈ d₁.n := by
  intro tr d htr hh v r x hr ho
  exact (OJ.trace C W U tr d htr hh).2.2.2 v r x hr ho

/-- E-T3: protocol soundness and context integrity. -/
theorem e_T3 : E_T3 C W U := ⟨e_T3_origin C W U, e_T3_execute C W U⟩

end System

end Entelia.Engine
