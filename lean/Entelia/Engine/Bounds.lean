/-
  Entelia Engine — bounded commit (E-T7)
  Source: `spec/engine.md` E5.2, E8.2.

  With bounded read plans, plans and drafts (`ConfBounded C Q L`), every transaction the
  Engine has requested reads and writes at most `8 + 2L` keys (`e_T7`).

  Some transactions are built from values the Engine read back from the Store: collecting a
  version decrements the counts of the objects its record names, releasing an attempt those
  its context names. So the proof is one invariant of the whole system (`BInv`):
  - Store: every version and attempt record names at most `L` objects;
  - Engine: every request in its outbox is bounded and writes only such records; pending
    purposes carry bounded data; Store responses in its inbox satisfy the Store invariant;
  - network: every Engine request is bounded, and every Store response satisfies the Store
    invariant.
  Every step keeps it, whatever the other machines do and under every fault.
-/

import Entelia.Engine.Obligations

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => Store Sid Auth WId UId
local notation "VV" => Val Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)

/-! ## Bounded values, Stores and transactions -/

section Defs
variable (L : Nat)

/-- A bounded value: a version or attempt record names at most `L` objects. -/
def VOK (v : Option VV) : Prop :=
  (∀ r, verOf v = some r → r.objs.length ≤ L) ∧ (∀ a, attOf v = some a → a.objs.length ≤ L)

/-- A bounded Store. -/
def SOK (s : St) : Prop := ∀ k, VOK L (s k)

/-- A bounded transaction: at most `8 + 2L` keys, and bounded written values. -/
def TOK (T : TX) : Prop := T.R.length + T.W.length ≤ 8 + 2 * L ∧ ∀ kv ∈ T.W, VOK L kv.2

end Defs

section Basic
variable {L : Nat}

theorem vok_none : VOK (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) L none :=
  ⟨fun _ h => by simp [verOf] at h, fun _ h => by simp [attOf] at h⟩

/-- A value other than a version or an attempt record is bounded. -/
theorem vok_of {v : Option VV} (hv : ∀ r, v ≠ some (.ver r)) (ha : ∀ a, v ≠ some (.att a)) :
    VOK L v := by
  refine ⟨fun r h => ?_, fun a h => ?_⟩
  · unfold verOf at h; split at h
    · cases h; exact absurd rfl (hv _)
    · cases h
  · unfold attOf at h; split at h
    · cases h; exact absurd rfl (ha _)
    · cases h

theorem vok_ver {r : VerRec Sid Auth} (h : r.objs.length ≤ L) :
    VOK (WId := WId) (UId := UId) L (some (.ver r)) :=
  ⟨fun r' h' => by simp [verOf] at h'; subst h'; exact h, fun _ h' => by simp [attOf] at h'⟩

theorem vok_att {a : AttRec Sid Auth WId} (h : a.objs.length ≤ L) :
    VOK (UId := UId) L (some (.att a)) :=
  ⟨fun _ h' => by simp [verOf] at h', fun a' h' => by simp [attOf] at h'; subst h'; exact h⟩

/-- The value of a key after `update`: the old one, or a written one. -/
theorem update_cases (s : St) (W : List (Key × Option VV)) (k : Key) :
    update s W k = s k ∨ ∃ v, (k, v) ∈ W ∧ update s W k = v := by
  induction W with
  | nil => exact .inl rfl
  | cons kv W ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [update]
    by_cases hk : k = k'
    · subst hk; simp
    · simp only [hk, ite_false]
      rcases ih with h | ⟨v, hv, h⟩
      · exact .inl h
      · exact .inr ⟨v, List.Mem.tail _ hv, h⟩

theorem SOK.update {s : St} (hs : SOK L s) {W : List (Key × Option VV)}
    (hW : ∀ kv ∈ W, VOK L kv.2) : SOK L (update s W) := by
  intro k
  rcases update_cases s W k with h | ⟨v, hv, h⟩
  · rw [h]; exact hs k
  · rw [h]; exact hW _ hv

theorem SOK.apply {s : St} (hs : SOK L s) {T : TX} (hT : TOK L T) : SOK L (T.apply s) := by
  unfold Txn.apply; split
  · exact hs.update hT.2
  · exact hs

theorem SOK.restrict {s : St} (hs : SOK L s) (R : List Key) : SOK L (restrict s R) := by
  intro k; unfold Entelia.Engine.restrict; split
  · exact hs k
  · exact vok_none

theorem SOK.empty : SOK (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) L (fun _ => none) :=
  fun _ => vok_none

end Basic

/-! ## Each transaction kind is bounded -/

section Builders
variable {L : Nat}

@[simp] theorem markKeys_length (m : Mark) : (markKeys m).length = 1 := by cases m <;> rfl

theorem tok_read (ks : List Key) (h : ks.length ≤ 8 + 2 * L) :
    TOK (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) L (readTx ks) :=
  ⟨by simpa [readTx] using h, by simp [readTx]⟩

theorem tok_create (x : Id) (A : AttRec Sid Auth WId) (rcs : List (Id × Nat))
    (h1 : rcs.length ≤ L) (h2 : A.objs.length ≤ L) :
    TOK (UId := UId) L (txCreate x A rcs) := by
  refine ⟨by simp [txCreate]; omega, ?_⟩
  intro kv hkv
  simp only [txCreate, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at hkv
  rcases hkv with (rfl | rfl | h) | ⟨⟨o, c⟩, -, rfl⟩
  · exact vok_att h2
  · exact vok_of (by simp) (by simp)
  · cases h
  · exact vok_of (by simp) (by simp)

theorem tok_stage (x : Id) (k : WId) (o : Id) (b : Blob) :
    TOK (Sid := Sid) (Auth := Auth) (UId := UId) L (txStage x k o b) := by
  refine ⟨by simp [txStage]; omega, ?_⟩
  intro kv hkv
  simp only [txStage, List.mem_cons, List.not_mem_nil] at hkv
  rcases hkv with rfl | rfl | h
  · exact vok_of (by simp) (by simp)
  · exact vok_of (by simp) (by simp)
  · cases h

theorem tok_stageU (κ : Id) (l : UId) (o : Id) (b : Blob) :
    TOK (Sid := Sid) (Auth := Auth) (WId := WId) L (txStageU κ l o b) := by
  refine ⟨by simp [txStageU]; omega, ?_⟩
  intro kv hkv
  simp only [txStageU, List.mem_cons, List.not_mem_nil] at hkv
  rcases hkv with rfl | rfl | h
  · exact vok_of (by simp) (by simp)
  · exact vok_of (by simp) (by simp)
  · cases h

theorem tok_fail (x : Id) (k : WId) :
    TOK (Sid := Sid) (Auth := Auth) (UId := UId) L (txFail x k) := by
  refine ⟨by simp [txFail]; omega, ?_⟩
  intro kv hkv
  simp only [txFail, List.mem_cons, List.not_mem_nil] at hkv
  rcases hkv with rfl | h
  · exact vok_of (by simp) (by simp)
  · cases h

theorem tok_assoc (κ : Id) (A : AssocRec UId) :
    TOK (Sid := Sid) (Auth := Auth) (WId := WId) L (txAssoc κ A) := by
  refine ⟨by simp [txAssoc]; omega, ?_⟩
  intro kv hkv
  simp only [txAssoc, List.mem_cons, List.not_mem_nil] at hkv
  rcases hkv with rfl | h
  · exact vok_of (by simp) (by simp)
  · cases h

theorem tok_close (κ : Id) (l : UId) :
    TOK (Sid := Sid) (Auth := Auth) (WId := WId) L (txClose κ l) := by
  refine ⟨by simp [txClose]; omega, ?_⟩
  intro kv hkv
  simp only [txClose, List.mem_cons, List.not_mem_nil] at hkv
  rcases hkv with rfl | h
  · exact vok_of (by simp) (by simp)
  · cases h

theorem tok_restore (v : Id) (η : Nat) (t : Id) (i : Nat) (κ : Id) (l : UId) :
    TOK (Sid := Sid) (Auth := Auth) (WId := WId) L (txRestore v η t i κ l) := by
  refine ⟨by simp [txRestore]; omega, ?_⟩
  intro kv hkv
  simp only [txRestore, List.mem_cons, List.not_mem_nil] at hkv
  rcases hkv with rfl | h
  · exact vok_of (by simp) (by simp)
  · cases h

theorem tok_colObj (o : Id) (m : Option Mark) :
    TOK (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) L (txColObj o m) := by
  refine ⟨?_, ?_⟩
  · rcases m with _ | (_ | _) <;> simp [txColObj, markKeys] <;> omega
  · intro kv hkv
    simp only [txColObj, List.mem_cons, List.not_mem_nil] at hkv
    rcases hkv with rfl | rfl | rfl | h
    · exact vok_none
    · exact vok_none
    · exact vok_none
    · cases h

theorem tok_colVer (v hv : Id) (η : Nat) (r : VerRec Sid Auth) (p : Option Id)
    (rcs : List (Id × Nat)) (h : rcs.length ≤ L) :
    TOK (WId := WId) (UId := UId) L (txColVer v hv η r p rcs) := by
  refine ⟨by simp [txColVer]; omega, ?_⟩
  intro kv hkv
  simp only [txColVer, List.mem_cons, List.mem_map] at hkv
  rcases hkv with rfl | ⟨⟨o, c⟩, -, rfl⟩
  · exact vok_none
  · exact vok_of (by simp) (by simp)

theorem tok_colAtt (x : Id) (st : Status) (rcs : List (Id × Nat)) (h : rcs.length ≤ L) :
    TOK (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) L (txColAtt x st rcs) := by
  refine ⟨by simp [txColAtt]; omega, ?_⟩
  intro kv hkv
  simp only [txColAtt, List.mem_cons, List.mem_map] at hkv
  rcases hkv with rfl | ⟨⟨o, c⟩, -, rfl⟩
  · exact vok_of (by simp) (by simp)
  · exact vok_of (by simp) (by simp)

theorem tok_commit (o : Origin WId UId) (v' : Id) (P : Plan Sid Auth)
    (h : P.staged.length + P.rcs.length + P.idxW.length ≤ L) :
    TOK (UId := UId) L (txCommit o v' P) := by
  refine ⟨?_, ?_⟩
  · cases o <;> simp [txCommit, originKeys, originW] <;> omega
  · intro kv hkv
    simp only [txCommit, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at hkv
    rcases hkv with ((((rfl | rfl | rfl | h0) | h1) | ⟨_, -, rfl⟩) | ⟨⟨_, _⟩, -, rfl⟩) |
        ⟨⟨_, _⟩, -, rfl⟩
    · exact vok_ver (by simp; omega)
    · exact vok_of (by simp) (by simp)
    · exact vok_of (by simp) (by simp)
    · cases h0
    · cases o with
      | worker x k =>
        simp only [originW, List.mem_cons, List.not_mem_nil] at h1
        rcases h1 with rfl | h1
        · exact vok_of (by simp) (by simp)
        · cases h1
      | user => simp [originW] at h1
    · exact vok_none
    · exact vok_of (by simp) (by simp)
    · exact vok_of (by simp) (by simp)

end Builders

/-! ## The Engine keeps its state bounded -/

section Engine
variable (L : Nat)

/-- Pending purposes carry bounded object lists. -/
def PurOK : Purpose Sid Auth WId UId → Prop
  | .pin _ A => A.objs.length ≤ L
  | .colVer2 _ _ _ r => r.objs.length ≤ L
  | .colAtt2 _ A _ => A.objs.length ≤ L
  | _ => True

/-- The Engine's state is bounded: outbox requests, Store responses in the inbox, pending
    purposes. -/
def EOK (x : EState Sid Auth WId UId) : Prop :=
  (∀ a c, (a, c) ∈ x.out → ∀ t T, c = .req t T → TOK L T) ∧
  (∀ c, (Addr.store, c) ∈ x.inbox → ∀ t ρ b, c = .resp t (.ok ρ b) → SOK L ρ) ∧
  ∀ e ∈ x.pend, PurOK L e.2

end Engine

section EngineLemmas
variable {L : Nat} {x : EState Sid Auth WId UId}

theorem EOK.req (h : EOK L x) {π : Purpose Sid Auth WId UId} (hπ : PurOK L π) {T : TX}
    (hT : TOK L T) : EOK L (x.req π T) := by
  refine ⟨?_, h.2.1, ?_⟩
  · intro a c hac t T' hc
    simp only [EState.req, List.mem_cons, Prod.mk.injEq] at hac
    rcases hac with ⟨-, rfl⟩ | hac
    · cases hc; exact hT
    · exact h.1 a c hac t T' hc
  · intro e he
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · exact hπ
    · exact h.2.2 e he

theorem EOK.say (h : EOK L x) (j) (m : Msg Sid Auth) : EOK L (x.say j m) := by
  refine ⟨?_, h.2.1, h.2.2⟩
  intro a c hac t T hc
  simp only [EState.say, List.mem_cons, Prod.mk.injEq] at hac
  rcases hac with ⟨-, rfl⟩ | hac
  · cases hc
  · exact h.1 a c hac t T hc

theorem EOK.seq (h : EOK L x) (n : Nat) : EOK L { x with seq := n } := h

theorem EOK.foldl_say (h : EOK L x) (A : AssocRec UId) (κ : Id) (es : List (Nat × Blob)) :
    EOK L (es.foldl (fun x e => x.say (.user A.user) (.deliver κ e.1 e.2)) x) := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih => exact ih (h.say _ _)

theorem EOK.loop {Q : Nat} {A : Type} (h : EOK L x) (q : Query Sid Auth WId UId A)
    (hq : QueryBounded q Q L) (rs)
    {mk : List (Store Sid Auth WId UId) → Purpose Sid Auth WId UId}
    {fin : EState Sid Auth WId UId → A → EState Sid Auth WId UId}
    (hmk : ∀ rs, PurOK L (mk rs)) (hfin : ∀ x rs', EOK L x → EOK L (fin x (q.answer rs'))) :
    EOK L (loop x q rs mk fin) := by
  unfold Entelia.Engine.loop
  split
  · rename_i ks hks
    exact h.req (by exact hmk _) (tok_read _ (by have := (hq rs).2 ks hks; omega))
  · exact hfin _ _ h

theorem EOK.startVal {Q : Nat} (C : Conf Sid Auth WId UId) (hC : ConfBounded C Q L)
    (h : EOK L x) (o : Origin WId UId) (r ev) : EOK L (startVal C x o r ev) := by
  unfold Entelia.Engine.startVal
  refine EOK.loop (h.seq _) _ (hC.2.1 _ _ _ _) _ (fun _ => by exact trivial) ?_
  intro x rs' hx
  unfold Entelia.Engine.finVal
  split
  · rename_i P hP
    exact hx.req (by exact trivial) (tok_commit _ _ _ (hC.2.2.2.2.1 _ _ _ _ _ _ hP).1)
  · split
    · exact hx.req (by exact trivial) (tok_read _ (by simp; omega))
    · exact hx

theorem EOK.afterCommit {Q : Nat} (C : Conf Sid Auth WId UId) (hC : ConfBounded C Q L)
    (h : EOK L x) (applied ρ) (o : Origin WId UId) (r ev v' P) :
    EOK L (afterCommit C x applied ρ o r ev v' P) := by
  unfold Entelia.Engine.afterCommit
  split
  · split
    · exact h.say _ _
    · split
      · exact h.say _ _
      · exact h
  · split
    · exact h.startVal C hC o r ev
    · split
      · exact h.req (by exact trivial) (tok_read _ (by simp; omega))
      · exact h

end EngineLemmas

set_option hygiene false in
/-- Close a goal `EOK L (…)`, given `h : EOK L x` and `hC : ConfBounded C Q L`. -/
macro "eok_close" : tactic => `(tactic| first
  | exact h
  | exact h.say _ _
  | exact (h.say _ _).say _ _
  | exact h.startVal C hC _ _ _
  | (refine EOK.req h (by exact trivial) ?_; first
      | (apply tok_read; simp; omega)
      | apply tok_stage | apply tok_stageU | apply tok_fail | apply tok_assoc | apply tok_close
      | apply tok_restore | apply tok_colObj)
  | (refine EOK.req (h.seq _) (by exact trivial) ?_; first
      | apply tok_stage | apply tok_stageU | apply tok_assoc)
  | exact h.loop _ (hC.2.2.1 _) _ (fun _ => by exact trivial) (fun x rs' hx => by
      unfold Entelia.Engine.finRestore; split
      · exact hx.req (by exact trivial) (tok_restore _ _ _ _ _ _)
      · exact hx)
  | exact h.loop _ (hC.2.2.2.1 _) _ (fun _ => by exact trivial) (fun x es hx => hx.foldl_say _ _ _))

/-- Every response keeps the Engine bounded, for a bounded purpose and bounded reads. -/
theorem EOK.respond {L Q : Nat} (C : Conf Sid Auth WId UId) (hC : ConfBounded C Q L)
    {x : EState Sid Auth WId UId} (h : EOK L x) {π : Purpose Sid Auth WId UId} (hπ : PurOK L π)
    {ρ : St} (hρ : SOK L ρ) (applied : Bool) : EOK L (respond C x π ρ applied) := by
  cases π with
  | ctx a k rs =>
    refine h.loop _ (hC.1 _) _ (fun _ => by exact trivial) ?_
    intro x rs' hx; unfold Entelia.Engine.finCtx; split
    · rename_i D hD
      have hb := (hC.2.2.2.2.2.1 _ _ _ hD).1
      exact (hx.seq _).req (by exact hb) (tok_read _ (by simp; omega))
    · exact hx
  | pin xid A =>
    simp only [PurOK] at hπ
    exact h.req (by exact trivial) (tok_create _ _ _ (by simp; omega) hπ)
  | val o r ev v' rs =>
    refine h.loop _ (hC.2.1 _ _ _ _) _ (fun _ => by exact trivial) ?_
    intro x rs' hx; unfold Entelia.Engine.finVal; split
    · rename_i P hP
      exact hx.req (by exact trivial) (tok_commit _ _ _ (hC.2.2.2.2.1 _ _ _ _ _ _ hP).1)
    · split
      · exact hx.req (by exact trivial) (tok_read _ (by simp; omega))
      · exact hx
  | commit o r ev v' P => exact h.afterCommit C hC _ _ o r ev v' P
  | probe o r ev v' P => exact h.afterCommit C hC _ _ o r ev v' P
  | restoreQ i κ l rs =>
    refine h.loop _ (hC.2.2.1 _) _ (fun _ => by exact trivial) ?_
    intro x rs' hx; unfold Entelia.Engine.finRestore; split
    · exact hx.req (by exact trivial) (tok_restore _ _ _ _ _ _)
    · exact hx
  | out κ A rs => exact h.loop _ (hC.2.2.2.1 _) _ (fun _ => by exact trivial) (fun x es hx => hx.foldl_say _ _ _)
  | colVer1 v =>
    simp only [Entelia.Engine.respond]
    split
    · rename_i hv η r _ hr
      have hb := (hρ (.ver v)).1 r hr
      exact h.req (by exact hb) (tok_read _ (by simp; omega))
    · exact h
  | colVer2 v hv η r =>
    simp only [PurOK] at hπ
    simp only [Entelia.Engine.respond]
    split
    · exact h.req (by exact trivial) (tok_colVer _ _ _ _ _ _ (by simp; omega))
    · exact h
  | colAtt1 xid =>
    simp only [Entelia.Engine.respond]
    split
    · rename_i A st hA _
      have hb := (hρ (.att xid)).2 A hA
      split
      · exact h.req (by exact hb) (tok_read _ (by simp; omega))
      · exact h
    · exact h
  | colAtt2 xid A st =>
    simp only [PurOK] at hπ
    exact h.req (by exact trivial) (tok_colAtt _ _ _ (by simp; omega))
  | _ =>
    simp only [Entelia.Engine.respond, EState.fresh]
    repeat' split
    all_goals eok_close

theorem EOK.onResp {L Q : Nat} (C : Conf Sid Auth WId UId) (hC : ConfBounded C Q L)
    {x : EState Sid Auth WId UId} (h : EOK L x) {π : Purpose Sid Auth WId UId} (hπ : PurOK L π)
    {res : Resp Key VV} (hres : ∀ ρ b, res = .ok ρ b → SOK L ρ) : EOK L (onResp C x π res) := by
  unfold Entelia.Engine.onResp
  split
  · exact h.respond C hC hπ (hres _ _ rfl) _
  · exact h.respond C hC hπ SOK.empty _

theorem EOK.takePend {L : Nat} {x x1 : EState Sid Auth WId UId} (h : EOK L x) {t π}
    (ht : takePend x t = some (π, x1)) : PurOK L π ∧ EOK L x1 := by
  unfold Entelia.Engine.takePend at ht
  split at ht
  · split at ht
    · rename_i e he
      cases ht
      refine ⟨h.2.2 e (List.mem_of_find?_eq_some he), h.1, h.2.1, ?_⟩
      intro e' he'
      exact h.2.2 e' (List.mem_filter.mp he').1
    · cases ht
  · cases ht

/-- Handling an inbox entry keeps the Engine bounded, if the entry, when a Store response,
    carries bounded reads. -/
theorem EOK.handle {L Q : Nat} (C : Conf Sid Auth WId UId) (hC : ConfBounded C Q L)
    {x : EState Sid Auth WId UId} (h : EOK L x) (e : Addr (Mid WId UId) × RContent Sid Auth WId UId)
    (he : e.1 = .store → ∀ t ρ b, e.2 = .resp t (.ok ρ b) → SOK L ρ) :
    EOK L (handle C x e) := by
  unfold Entelia.Engine.handle
  split
  · split
    · rename_i tg rs _ π x1 hp
      obtain ⟨hπ, h1⟩ := h.takePend hp
      exact h1.onResp C hC hπ (fun ρ b hr => he rfl tg ρ b (by rw [hr]))
    · exact h
  all_goals try simp only [EState.fresh]
  all_goals (repeat' split) <;> eok_close

/-- Every scheduling choice keeps the Engine bounded. -/
theorem EOK.act {L Q : Nat} (C : Conf Sid Auth WId UId) (hC : ConfBounded C Q L)
    {x : EState Sid Auth WId UId} (h : EOK L x) (ch : Choice WId) : EOK L (act C x ch) := by
  cases ch with
  | dispatch a k =>
    refine h.loop _ (hC.1 _) _ (fun _ => by exact trivial) ?_
    intro x rs' hx; unfold Entelia.Engine.finCtx; split
    · rename_i D hD
      have hb := (hC.2.2.2.2.2.1 _ _ _ hD).1
      exact (hx.seq _).req (by exact hb) (tok_read _ (by simp; omega))
    · exact hx
  | recover t =>
    simp only [Entelia.Engine.act]
    split
    · rename_i e π he
      have hf : EOK L { x with pend := x.pend.filter fun e => decide (e.1 ≠ t) } :=
        ⟨h.1, h.2.1, fun e he => h.2.2 e (List.mem_filter.mp he).1⟩
      split
      · rename_i o r ev v' P
        exact hf.req (by exact trivial) (tok_read _ (by cases o <;> simp [originKeys] <;> omega))
      · exact hf
    · exact h
  | _ => exact h.req (by exact trivial) (tok_read _ (by simp; omega))

/-! ## The system invariant -/

theorem mem_of_mem_drop {α : Type} {a b : α} {l₁ l₂ : List α} (h : a ∈ l₁ ++ l₂) :
    a ∈ l₁ ++ b :: l₂ := by
  simp only [List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inr h)

/-- A packet is bounded: an Engine request is bounded, a Store response reads a bounded
    Store. -/
def PktOK (L : Nat) (p : Packet (Mid WId UId) (Msg Sid Auth) RTag Key VV) : Prop :=
  (p.src = .mach .engine → ∀ t T, p.body = .req t T → TOK L T) ∧
  (p.src = .store → ∀ t ρ b, p.body = .resp t (.ok ρ b) → SOK L ρ)

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- The system invariant of E-T7. -/
def BInv (L : Nat) (d : SysState (runtime C W U)) : Prop :=
  SOK L d.s ∧ (∀ x : EState Sid Auth WId UId, d.p .engine = some x → EOK L x) ∧
  ∀ p ∈ d.n, PktOK L p

theorem genesis_SOK (L : Nat) (idx0 : Option NodeId) (cache0 : List (Nat × Node Sid Auth)) :
    SOK L (genesisStore (WId := WId) (UId := UId) idx0 cache0) := by
  unfold genesisStore
  refine SOK.empty.update ?_
  intro kv hkv
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at hkv
  rcases hkv with (rfl | rfl | rfl | h) | ⟨⟨i, n⟩, -, rfl⟩
  · exact vok_of (by simp) (by simp)
  · exact vok_of (by simp) (by simp)
  · exact vok_ver (by simp)
  · cases h
  · exact vok_of (by simp) (by simp)

theorem EOK.init (L ι : Nat) : EOK L (EState.init (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) ι) :=
  ⟨fun _ _ h => absurd h (by simp [EState.init]), fun _ h => absurd h (by simp [EState.init]),
   fun _ h => absurd h (by simp [EState.init])⟩

theorem BInv.init {L : Nat} : BInv C W U L (SysState.init (runtime C W U)) := by
  refine ⟨genesis_SOK L _ _, ?_, fun _ h => by cases h⟩
  intro x hx
  simp only [SysState.init] at hx
  cases hx
  exact EOK.init L 0

theorem BInv.step {L Q : Nat} (hC : ConfBounded C Q L) {d d' : SysState (runtime C W U)}
    (h : BInv C W U L d) (hst : Step (runtime C W U) d d') : BInv C W U L d' := by
  obtain ⟨hs, he, hn⟩ := h
  cases hst with
  | @«local» i x x' hx ht =>
    refine ⟨hs, ?_, hn⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi
      dsimp only at hy; rw [upd_same] at hy; cases hy
      have hx' : EOK L x := he x hx
      rcases ht with ⟨i₁, e, i₂, hin, rfl⟩ | ⟨ch, rfl⟩
      · refine EOK.handle C hC (x := { x with inbox := i₁ ++ i₂ })
          ⟨hx'.1, fun c hc => hx'.2.1 c (by rw [hin]; exact mem_of_mem_drop hc), hx'.2.2⟩ e ?_
        intro hs' t ρ b hb
        have he2 : (Addr.store, e.2) = e := by rw [← hs']
        exact hx'.2.1 e.2 (by rw [hin, he2]; simp) t ρ b hb
      · exact hx'.act C hC ch
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy
  | @send i x x' a c hx ht =>
    by_cases hi : Mid.engine = i
    · subst hi
      obtain ⟨o₁, o₂, hout, rfl⟩ := ht
      have hx' : EOK L x := he x hx
      refine ⟨hs, ?_, ?_⟩
      · intro y hy
        dsimp only at hy; rw [upd_same] at hy; cases hy
        exact ⟨fun a' c' h' => hx'.1 a' c' (by rw [hout]; exact mem_of_mem_drop h'), hx'.2.1, hx'.2.2⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · refine ⟨fun _ t T hb => hx'.1 a c (by rw [hout]; simp) t T hb, fun h' => by cases h'⟩
        · exact hn p hp
    · refine ⟨hs, ?_, ?_⟩
      · intro y hy; dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨fun h' => absurd (Addr.mach.inj h') (Ne.symm hi), fun h' => by cases h'⟩
        · exact hn p hp
  | @recv j y y' a c n₁ n₂ hnet hy ht =>
    have hpk : PktOK L ⟨a, .mach j, c⟩ := hn _ (by rw [hnet]; simp)
    refine ⟨hs, ?_, fun p hp => hn p (by rw [hnet]; exact mem_of_mem_drop hp)⟩
    intro z hz
    by_cases hj : Mid.engine = j
    · subst hj
      dsimp only at hz; rw [upd_same] at hz; cases hz
      have hy' : EOK L y := he y hy
      subst ht
      refine ⟨hy'.1, ?_, hy'.2.2⟩
      intro c' hc' t ρ b hb
      simp only [List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hc' | hc'
      · exact hy'.2.1 c' hc' t ρ b hb
      · cases hc'; exact hpk.2 rfl t ρ b hb
    · dsimp only at hz; rw [upd_ne _ _ hj] at hz; exact he z hz
  | @store i t T n₁ n₂ hnet ha =>
    have hi : i = .engine := ha
    subst hi
    have hT : TOK L T := (hn ⟨.mach .engine, .store, .req t T⟩ (by rw [hnet]; simp)).1 rfl t T rfl
    refine ⟨hs.apply hT, he, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨fun h' => (by cases h'), fun _ t' ρ b hb => ?_⟩
      simp only [Txn.resp, Content.resp.injEq, Resp.ok.injEq] at hb
      obtain ⟨-, rfl, -⟩ := hb
      exact hs.restrict _
    · exact hn p (by rw [hnet]; exact mem_of_mem_drop hp)
  | @denied i t T n₁ n₂ hnet _ =>
    refine ⟨hs, he, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨fun h' => (by cases h'), fun _ t' ρ b hb => by cases hb⟩
    · exact hn p (by rw [hnet]; exact mem_of_mem_drop hp)
  | @loss m n₁ n₂ hnet =>
    exact ⟨hs, he, fun p hp => hn p (by rw [hnet]; exact mem_of_mem_drop hp)⟩
  | @dup m n₁ n₂ hnet =>
    refine ⟨hs, he, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hn _ (by rw [hnet]; simp)
    · exact hn p hp
  | @crash i x hx =>
    refine ⟨hs, ?_, hn⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy
  | @restart i hx =>
    refine ⟨hs, ?_, hn⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy; exact EOK.init L _
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he y hy

theorem BInv.reach {L Q : Nat} (hC : ConfBounded C Q L) :
    ∀ d, System.Reach (runtime C W U) d → BInv C W U L d := by
  intro d hd
  induction hd with
  | init h => subst h; exact BInv.init C W U
  | step _ hst ih => exact ih.step C W U hC hst

/-- E-T7: with bounded plans, every transaction the Engine has requested reads and writes at
    most `8 + 2L` keys. -/
theorem e_T7 (Q L : Nat) : E_T7 C W U Q L := by
  intro hC d hd t T hp
  exact ((BInv.reach C W U hC d hd).2.2 _ hp).1 rfl t T rfl |>.1

end System

end Entelia.Engine
