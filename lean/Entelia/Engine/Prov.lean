/-
  Entelia Engine — where the Engine's transactions come from
  Source: `spec/engine.md` E4.1, E4.3, E7.3, E8.2.

  The Indexer contracts speak of a transaction together with the answer of a read plan on reads
  that agree with the Store (`ValSound`, `RestoreSound`, `CtxSound`). This module proves that
  every transaction the Engine has requested comes with such an answer (`TP`):
  - a commit, with a commit plan answered on reads taken in the run, for a `Result` its Worker
    sent (or a User origin);
  - a restore, with a restore target answered on reads taken in the run;
  - an attempt creation, with a dispatch draft answered on reads taken in the run, whose context
    and objects the attempt carries;
  - any other transaction is one whose effect needs no answer (`Plain`).
  The invariant (`VJ`) follows pending purposes, the Engine's inbox and outbox, and the network,
  along a run (`VJ.trace`).
-/

import Entelia.Engine.Valid

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]


/-- Transactions whose effect needs no Indexer answer: they check what they rely on. -/
inductive Plain : Txn Key (Val Sid Auth WId UId) → Prop where
  | read (ks) : Plain (readTx ks)
  | stage (x k o b) : Plain (txStage x k o b)
  | stageU (κ l o b) : Plain (txStageU κ l o b)
  | fail (x k) : Plain (txFail x k)
  | assoc (κ A) : Plain (txAssoc κ A)
  | close (κ l) : Plain (txClose κ l)
  | colObj (o m) : Plain (txColObj o m)
  | colVer (v hv η r p rcs) : Plain (txColVer v hv η r p rcs)
  | colAtt (x st rcs) : Plain (txColAtt x st rcs)

section Defs
variable (C : Conf Sid Auth WId UId) (rd : Store Sid Auth WId UId → Prop) (sent : WId → Id → PRes Sid Auth → Ev → Prop)

/-- An origin backed by a sent `Result` with this proposal and evidence. -/
def OSent : Origin WId UId → PRes Sid Auth → Ev → Prop
  | .worker x k, r, ev => sent k x r ev
  | .user .., _, _ => True

/-- Every read is one of the run's. -/
def Reads (rs : List (Store Sid Auth WId UId)) : Prop := ∀ ρ ∈ rs, rd ρ

/-- Plan `P` answers the commit plan for a backed origin, on reads of the run. -/
def PlanFrom (o : Origin WId UId) (r : PRes Sid Auth) (ev : Ev) (v' : Id) (P : Plan Sid Auth) : Prop :=
  ∃ rs, Answered (C.valQ o r ev v') rs (some P) ∧ Reads rd rs ∧ OSent sent o r ev

/-- Attempt record `A` carries the context and objects of a dispatch draft answered on reads of
    the run. -/
def DraftFor (A : AttRec Sid Auth WId) : Prop :=
  ∃ a rs D, Answered (C.ctxQ a) rs (some D) ∧ Reads rd rs ∧ A.ctx = D.ctx ∧ A.objs = D.objs

/-- A delivery of `(seq, b)` to User `l` on connection `κ`: an entry of the outbox plan's answer,
    on reads of the run, for an association of `l` read in the run. -/
def DelOK (l : UId) (κ : Id) (seq : Nat) (b : Blob) : Prop :=
  ∃ A : AssocRec UId, ∃ ρ rs, A.user = l ∧ rd ρ ∧ assocOf (ρ (.assoc κ)) = some A ∧ Reads rd rs ∧
    (C.outQ A).next rs = none ∧ (seq, b) ∈ (C.outQ A).answer rs

/-- Where a transaction comes from. -/
def TP (T : Txn Key (Val Sid Auth WId UId)) : Prop :=
  (∃ o v' P r ev, T = txCommit o v' P ∧ PlanFrom C rd sent o r ev v' P) ∨
  (∃ v η t i κ l rs, T = txRestore v η t i κ l ∧ Answered (C.restoreQ i) rs (some (v, η, t)) ∧
    Reads rd rs) ∨
  (∃ x A rcs, T = txCreate x A rcs ∧ DraftFor C rd A) ∨
  Plain T

/-- What a pending purpose carries. -/
def PP : Purpose Sid Auth WId UId → Prop
  | .ctx _ _ rs => Reads rd rs
  | .pin _ A => DraftFor C rd A
  | .val o r ev _ rs => OSent sent o r ev ∧ Reads rd rs
  | .commit o r ev v' P => PlanFrom C rd sent o r ev v' P
  | .probe o r ev v' P => PlanFrom C rd sent o r ev v' P
  | .restoreQ _ _ _ rs => Reads rd rs
  | .out κ A rs => (∃ ρ, rd ρ ∧ assocOf (ρ (.assoc κ)) = some A) ∧ Reads rd rs
  | _ => True

/-- The Engine's state: pending purposes, `Result`s and Store responses in its inbox, and
    requests in its outbox. -/
def EP (x : EState Sid Auth WId UId) : Prop :=
  (∀ e ∈ x.pend, PP C rd sent e.2) ∧
  (∀ k xi r ev, (Addr.mach (Mid.worker k), Content.msg (Msg.result xi r ev)) ∈ x.inbox →
    sent k xi r ev) ∧
  (∀ t ρ b, (Addr.store, Content.resp t (Resp.ok ρ b)) ∈ x.inbox → rd ρ) ∧
  (∀ a t T, (a, Content.req t T) ∈ x.out → TP C rd sent T) ∧
  (∀ l κ seq b, (Addr.mach (Mid.user l), Content.msg (Msg.deliver κ seq b)) ∈ x.out →
    DelOK C rd l κ seq b)

end Defs

section EngineLemmas
variable {C : Conf Sid Auth WId UId} {rd : Store Sid Auth WId UId → Prop} {sent : WId → Id → PRes Sid Auth → Ev → Prop}

theorem Reads.nil : Reads rd ([] : List (Store Sid Auth WId UId)) := fun _ h => by cases h

theorem Reads.snoc {rs : List (Store Sid Auth WId UId)} {ρ : Store Sid Auth WId UId} (h : Reads rd rs) (hρ : rd ρ) : Reads rd (rs ++ [ρ]) := by
  intro ρ' hm
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact h ρ' hm
  · exact hρ

theorem EP.req {x : EState Sid Auth WId UId} (h : EP C rd sent x)
    {π : Purpose Sid Auth WId UId} (hπ : PP C rd sent π) {T : Txn Key (Val Sid Auth WId UId)} (hT : TP C rd sent T) :
    EP C rd sent (x.req π T) := by
  refine ⟨?_, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro e he
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · exact hπ
    · exact h.1 e he
  · intro a t T' hm
    simp only [EState.req, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨-, h2⟩ | hm
    · cases h2; exact hT
    · exact h.2.2.2.1 a t T' hm
  · intro l κ seq b hm
    simp only [EState.req, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨h1, -⟩ | hm
    · cases h1
    · exact h.2.2.2.2 l κ seq b hm

theorem EP.reqP {x : EState Sid Auth WId UId} (h : EP C rd sent x)
    {π : Purpose Sid Auth WId UId} (hπ : PP C rd sent π) {T : Txn Key (Val Sid Auth WId UId)} (hT : Plain T) :
    EP C rd sent (x.req π T) := h.req hπ (.inr (.inr (.inr hT)))

theorem EP.say {x : EState Sid Auth WId UId} (h : EP C rd sent x)
    (j : Mid WId UId) (m : Msg Sid Auth)
    (hm : ∀ l κ seq b, j = .user l → m = .deliver κ seq b → DelOK C rd l κ seq b) :
    EP C rd sent (x.say j m) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun a t T hm' => ?_, fun l κ seq b hm' => ?_⟩
  · simp only [EState.say, List.mem_cons, Prod.mk.injEq] at hm'
    rcases hm' with ⟨-, h2⟩ | hm'
    · cases h2
    · exact h.2.2.2.1 a t T hm'
  · simp only [EState.say, List.mem_cons, Prod.mk.injEq] at hm'
    rcases hm' with ⟨h1, h2⟩ | hm'
    · exact hm l κ seq b (Addr.mach.inj h1).symm (Content.msg.inj h2).symm
    · exact h.2.2.2.2 l κ seq b hm'

theorem EP.seq {x : EState Sid Auth WId UId} (h : EP C rd sent x) (n : Nat) :
    EP C rd sent { x with seq := n } := h

theorem EP.foldl_say {x : EState Sid Auth WId UId} (h : EP C rd sent x)
    (A : AssocRec UId) (κ : Id) (es : List (Nat × Blob))
    (hes : ∀ e ∈ es, DelOK C rd A.user κ e.1 e.2) :
    EP C rd sent (es.foldl (fun x e => x.say (.user A.user) (.deliver κ e.1 e.2)) x) := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih =>
    exact ih (h.say _ _ (fun l κ' seq b hj hm => by
      cases hj; cases hm; exact hes e (List.mem_cons_self ..)))
      (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))

theorem EP.loop {A : Type} {x : EState Sid Auth WId UId} (h : EP C rd sent x)
    (q : Query Sid Auth WId UId A) (rs : List (Store Sid Auth WId UId))
    {mk : List (Store Sid Auth WId UId) → Purpose Sid Auth WId UId}
    {fin : EState Sid Auth WId UId → A → EState Sid Auth WId UId}
    (hmk : PP C rd sent (mk rs)) (hfin : ∀ x a, EP C rd sent x → Answered q rs a → EP C rd sent (fin x a)) :
    EP C rd sent (loop x q rs mk fin) := by
  unfold Entelia.Engine.loop
  split
  · exact h.reqP hmk (.read _)
  · rename_i hn
    exact hfin _ _ h ⟨hn, rfl⟩

theorem EP.finVal {x : EState Sid Auth WId UId} (h : EP C rd sent x)
    {o : Origin WId UId} {r ev v'} (ho : OSent sent o r ev) {rs : List (Store Sid Auth WId UId)} (hrs : Reads rd rs)
    {P? : Option (Plan Sid Auth)} (ha : Answered (C.valQ o r ev v') rs P?) :
    EP C rd sent (finVal o r ev v' x P?) := by
  unfold Entelia.Engine.finVal
  split
  · rename_i P
    have hp : PlanFrom C rd sent o r ev v' P := ⟨rs, ha, hrs, ho⟩
    exact h.req (π := .commit o r ev v' P) hp (.inl ⟨o, v', P, r, ev, rfl, hp⟩)
  · split
    · exact h.reqP (by exact trivial) (.read _)
    · exact h

theorem EP.startVal {x : EState Sid Auth WId UId} (h : EP C rd sent x)
    {o : Origin WId UId} {r ev} (ho : OSent sent o r ev) : EP C rd sent (startVal C x o r ev) := by
  unfold Entelia.Engine.startVal
  exact EP.loop (h.seq _) _ _ (by exact ⟨ho, Reads.nil⟩) (fun x a hx ha => hx.finVal ho Reads.nil ha)

theorem PlanFrom.osent {o : Origin WId UId} {r ev v'} {P : Plan Sid Auth}
    (h : PlanFrom C rd sent o r ev v' P) : OSent sent o r ev := by
  obtain ⟨_, _, _, h⟩ := h; exact h

theorem EP.afterCommit {x : EState Sid Auth WId UId} (h : EP C rd sent x) (applied ρ)
    {o : Origin WId UId} {r ev} (ho : OSent sent o r ev) (v' P) :
    EP C rd sent (afterCommit C x applied ρ o r ev v' P) := by
  unfold Entelia.Engine.afterCommit
  split
  · split
    · exact h.say _ _ (fun _ _ _ _ _ hm => by cases hm)
    · split
      · exact h.say _ _ (fun _ _ _ _ _ hm => by cases hm)
      · exact h
  · split
    · exact h.startVal ho
    · split
      · exact h.reqP (by exact trivial) (.read _)
      · exact h

theorem EP.finCtx {x : EState Sid Auth WId UId} (h : EP C rd sent x) (k : WId) {a : CreRef}
    {rs : List (Store Sid Auth WId UId)} (hrs : Reads rd rs) {D? : Option (Draft Sid Auth)} (ha : Answered (C.ctxQ a) rs D?) :
    EP C rd sent (finCtx k x D?) := by
  unfold Entelia.Engine.finCtx
  split
  · rename_i D
    exact (h.seq _).reqP (by exact ⟨a, rs, D, ha, hrs, rfl, rfl⟩) (.read _)
  · exact h

theorem EP.finRestore {x : EState Sid Auth WId UId} (h : EP C rd sent x) (i κ) (l : UId)
    {rs : List (Store Sid Auth WId UId)} (hrs : Reads rd rs) {t? : Option (Id × Nat × Id)} (ha : Answered (C.restoreQ i) rs t?) :
    EP C rd sent (finRestore i κ l x t?) := by
  unfold Entelia.Engine.finRestore
  split
  · rename_i v η t
    exact h.req (by exact trivial) (.inr (.inl ⟨v, η, t, i, κ, l, rs, rfl, ha, hrs⟩))
  · exact h

end EngineLemmas

set_option hygiene false in
/-- Close a goal `EP C rd sent (…)`, given `h : EP C rd sent x`. -/
macro "ep_close" : tactic => `(tactic| first
  | exact h
  | exact h.say _ _ (fun _ _ _ _ _ hm => by cases hm)
  | exact (h.say _ _ (fun _ _ _ _ _ hm => by cases hm)).say _ _ (fun _ _ _ _ _ hm => by cases hm)
  | exact h.startVal (by exact trivial)
  | exact h.reqP (by exact trivial) (.read _)
  | exact h.reqP (by exact trivial) (.fail _ _)
  | exact h.reqP (by exact trivial) (.close _ _)
  | exact h.reqP (by exact trivial) (.colObj _ _)
  | exact h.reqP (by exact trivial) (.colVer _ _ _ _ _ _)
  | exact h.reqP (by exact trivial) (.colAtt _ _ _)
  | exact (h.seq _).reqP (by exact trivial) (.stageU _ _ _ _)
  | exact (h.seq _).reqP (by exact trivial) (.stage _ _ _ _)
  | exact (h.seq _).reqP (by exact trivial) (.assoc _ _)
  | exact h.loop _ _ (by exact Reads.nil) (fun x a hx ha => hx.finRestore _ _ _ Reads.nil ha))

section EngineLemmas2
variable {C : Conf Sid Auth WId UId} {rd : Store Sid Auth WId UId → Prop} {sent : WId → Id → PRes Sid Auth → Ev → Prop}

theorem EP.respond {x : EState Sid Auth WId UId} (h : EP C rd sent x)
    {π : Purpose Sid Auth WId UId} (hπ : PP C rd sent π) {ρ : Store Sid Auth WId UId} (hρ : rd ρ) (applied) :
    EP C rd sent (respond C x π ρ applied) := by
  cases π with
  | ctx a k rs =>
    have hrs : Reads rd (rs ++ [ρ]) := Reads.snoc hπ hρ
    exact h.loop _ _ (by exact hrs) (fun x D hx ha => hx.finCtx k hrs ha)
  | pin xid A => exact h.req (by exact trivial) (.inr (.inr (.inl ⟨xid, A, _, rfl, hπ⟩)))
  | val o r ev v' rs =>
    have hrs : Reads rd (rs ++ [ρ]) := Reads.snoc hπ.2 hρ
    exact h.loop _ _ (by exact ⟨hπ.1, hrs⟩) (fun x a hx ha => hx.finVal hπ.1 hrs ha)
  | commit o r ev v' P => exact h.afterCommit _ _ (PlanFrom.osent hπ) v' P
  | probe o r ev v' P => exact h.afterCommit _ _ (PlanFrom.osent hπ) v' P
  | restoreQ i κ l rs =>
    have hrs : Reads rd (rs ++ [ρ]) := Reads.snoc hπ hρ
    exact h.loop _ _ (by exact hrs) (fun x a hx ha => hx.finRestore i κ l hrs ha)
  | out κ A rs =>
    obtain ⟨⟨ρ₀, hρ₀, hA⟩, hrs0⟩ := hπ
    have hrs : Reads rd (rs ++ [ρ]) := Reads.snoc hrs0 hρ
    exact h.loop _ _ (by exact ⟨⟨ρ₀, hρ₀, hA⟩, hrs⟩) (fun x es hx ha => hx.foldl_say _ _ _
      (fun e he => ⟨A, ρ₀, rs ++ [ρ], rfl, hρ₀, hA, hrs, ha.1, by rw [ha.2]; exact he⟩))
  | outA κ =>
    simp only [Entelia.Engine.respond]
    split
    · rename_i A hA
      exact h.loop _ _ (by exact ⟨⟨ρ, hρ, hA⟩, Reads.nil⟩) (fun x es hx ha => hx.foldl_say _ _ _
        (fun e he => ⟨A, ρ, [], rfl, hρ, hA, Reads.nil, ha.1, by rw [ha.2]; exact he⟩))
    · exact h
  | _ =>
    simp only [Entelia.Engine.respond, EState.fresh]
    repeat' split
    all_goals ep_close

theorem EP.handle {x : EState Sid Auth WId UId} (h : EP C rd sent x)
    (e : Addr (Mid WId UId) × RContent Sid Auth WId UId)
    (hres : ∀ k xi r ev, e = (.mach (.worker k), .msg (.result xi r ev)) → sent k xi r ev)
    (hresp : ∀ t ρ b, e = (.store, .resp t (.ok ρ b)) → rd ρ) (hrd0 : rd (fun _ => none)) :
    EP C rd sent (handle C x e) := by
  unfold Entelia.Engine.handle
  split
  · rename_i t res
    split
    · rename_i π x1 hp
      have hh : PP C rd sent π ∧ EP C rd sent x1 := by
        unfold Entelia.Engine.takePend at hp
        split at hp
        · split at hp
          · rename_i e' he'
            cases hp
            exact ⟨h.1 e' (List.mem_of_find?_eq_some he'),
              fun e'' he'' => h.1 e'' (List.mem_filter.mp he'').1, h.2.1, h.2.2.1, h.2.2.2⟩
          · cases hp
        · cases hp
      unfold Entelia.Engine.onResp
      split
      · rename_i ρ b
        exact hh.2.respond hh.1 (hresp t ρ b rfl) _
      · exact hh.2.respond hh.1 hrd0 _
    · exact h
  · rename_i k m
    split
    · exact h.say _ _ (fun _ _ _ _ _ hm => by cases hm)
    · rename_i xi r ev
      exact h.startVal (o := .worker xi k) (hres k xi r ev rfl)
    all_goals try simp only [EState.fresh]
    all_goals (repeat' split) <;> ep_close
  all_goals try simp only [EState.fresh]
  all_goals (repeat' split) <;> ep_close

theorem EP.act {x : EState Sid Auth WId UId} (h : EP C rd sent x) (ch : Choice WId) :
    EP C rd sent (act C x ch) := by
  cases ch with
  | dispatch a k =>
    exact h.loop _ _ (by exact Reads.nil) (fun x D hx ha => hx.finCtx k Reads.nil ha)
  | recover t =>
    simp only [Entelia.Engine.act]
    split
    · rename_i e π he
      have hπ : PP C rd sent π := h.1 _ (List.mem_of_find?_eq_some he)
      have hf : EP C rd sent { x with pend := x.pend.filter fun e => decide (e.1 ≠ t) } :=
        ⟨fun e he => h.1 e (List.mem_filter.mp he).1, h.2.1, h.2.2.1, h.2.2.2⟩
      split
      · exact hf.reqP (by exact hπ) (.read _)
      · exact hf
    · exact h
  | _ => exact h.reqP (by exact trivial) (.read _)

theorem EP.init (ι : Nat) :
    EP C rd sent (EState.init (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) ι) :=
  ⟨fun _ h => absurd h (by simp [EState.init]), fun _ _ _ _ h => absurd h (by simp [EState.init]),
   fun _ _ _ h => absurd h (by simp [EState.init]), fun _ _ _ h => absurd h (by simp [EState.init]),
   fun _ _ _ _ h => absurd h (by simp [EState.init])⟩

/-! ### Growing the run -/

variable {rd' : Store Sid Auth WId UId → Prop} {sent' : WId → Id → PRes Sid Auth → Ev → Prop}

theorem Reads.mono (hr : ∀ ρ, rd ρ → rd' ρ) {rs : List (Store Sid Auth WId UId)} (h : Reads rd rs) : Reads rd' rs :=
  fun ρ hρ => hr ρ (h ρ hρ)

theorem OSent.mono (hs : ∀ k x r ev, sent k x r ev → sent' k x r ev) {o : Origin WId UId} {r ev}
    (h : OSent sent o r ev) : OSent sent' o r ev := by
  cases o with
  | worker x k => exact hs _ _ _ _ h
  | user => trivial

theorem PlanFrom.mono (hr : ∀ ρ, rd ρ → rd' ρ) (hs : ∀ k x r ev, sent k x r ev → sent' k x r ev)
    {o : Origin WId UId} {r ev v'} {P : Plan Sid Auth} (h : PlanFrom C rd sent o r ev v' P) :
    PlanFrom C rd' sent' o r ev v' P := by
  obtain ⟨rs, ha, hrs, ho⟩ := h; exact ⟨rs, ha, hrs.mono hr, ho.mono hs⟩

theorem DraftFor.mono (hr : ∀ ρ, rd ρ → rd' ρ) {A : AttRec Sid Auth WId} (h : DraftFor C rd A) :
    DraftFor C rd' A := by
  obtain ⟨a, rs, D, ha, hrs, h1, h2⟩ := h; exact ⟨a, rs, D, ha, hrs.mono hr, h1, h2⟩

theorem TP.mono (hr : ∀ ρ, rd ρ → rd' ρ) (hs : ∀ k x r ev, sent k x r ev → sent' k x r ev)
    {T : Txn Key (Val Sid Auth WId UId)} (h : TP C rd sent T) : TP C rd' sent' T := by
  rcases h with ⟨o, v', P, r, ev, hT, hp⟩ | ⟨v, η, t, i, κ, l, rs, hT, ha, hrs⟩ |
    ⟨x, A, rcs, hT, hA⟩ | h
  · exact .inl ⟨o, v', P, r, ev, hT, hp.mono hr hs⟩
  · exact .inr (.inl ⟨v, η, t, i, κ, l, rs, hT, ha, hrs.mono hr⟩)
  · exact .inr (.inr (.inl ⟨x, A, rcs, hT, hA.mono hr⟩))
  · exact .inr (.inr (.inr h))

theorem DelOK.mono (hr : ∀ ρ, rd ρ → rd' ρ) {l : UId} {κ : Id} {seq : Nat} {b : Blob}
    (h : DelOK C rd l κ seq b) : DelOK C rd' l κ seq b := by
  obtain ⟨A, ρ, rs, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨A, ρ, rs, h1, hr _ h2, h3, h4.mono hr, h5, h6⟩

theorem PP.mono (hr : ∀ ρ, rd ρ → rd' ρ) (hs : ∀ k x r ev, sent k x r ev → sent' k x r ev)
    {π : Purpose Sid Auth WId UId} (h : PP C rd sent π) : PP C rd' sent' π := by
  cases π with
  | ctx => exact Reads.mono hr h
  | pin => exact DraftFor.mono hr h
  | val => exact ⟨OSent.mono hs h.1, Reads.mono hr h.2⟩
  | commit => exact PlanFrom.mono hr hs h
  | probe => exact PlanFrom.mono hr hs h
  | restoreQ => exact Reads.mono hr h
  | out =>
    obtain ⟨⟨ρ, hρ, hA⟩, hrs⟩ := h
    exact ⟨⟨ρ, hr _ hρ, hA⟩, Reads.mono hr hrs⟩
  | _ => trivial

theorem EP.mono (hr : ∀ ρ, rd ρ → rd' ρ) (hs : ∀ k x r ev, sent k x r ev → sent' k x r ev)
    {x : EState Sid Auth WId UId} (h : EP C rd sent x) : EP C rd' sent' x :=
  ⟨fun e he => PP.mono hr hs (h.1 e he), fun k xi r ev hm => hs _ _ _ _ (h.2.1 k xi r ev hm),
   fun t ρ b hm => hr _ (h.2.2.1 t ρ b hm), fun a t T hm => TP.mono hr hs (h.2.2.2.1 a t T hm),
   fun l κ seq b hm => DelOK.mono hr (h.2.2.2.2 l κ seq b hm)⟩

end EngineLemmas2

/-! ## The invariant along a run -/

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- Read `ρ` restricts a Store state of run `tr`. -/
def RunRead (tr : List (SysState (runtime C W U))) (ρ : Store Sid Auth WId UId) : Prop :=
  ∃ d₁ ∈ tr, ∀ k, ρ k ≠ none → ρ k = d₁.s k

/-- Along run `tr`, Worker `k` sent `Result(x, r, ev)`. -/
def Sent (tr : List (SysState (runtime C W U))) (k : WId) (x : Id) (r : PRes Sid Auth) (ev : Ev) : Prop :=
  ∃ d₁ ∈ tr, ⟨.mach (.worker k), .mach .engine, .msg (.result x r ev)⟩ ∈ d₁.n

/-- The provenance invariant at state `d` of run `tr`. -/
def VJ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)) : Prop :=
  (∀ x : EState Sid Auth WId UId, d.p .engine = some x → EP C (RunRead C W U tr) (Sent C W U tr) x) ∧
  (∀ p ∈ d.n, p.src = .mach .engine → ∀ t T, p.body = .req t T →
    TP C (RunRead C W U tr) (Sent C W U tr) T) ∧
  (∀ p ∈ d.n, p.src = .store → ∀ t ρ b, p.body = .resp t (.ok ρ b) → RunRead C W U tr ρ) ∧
  (∀ p ∈ d.n, p.src = .mach .engine → ∀ l κ seq b, p.dst = .mach (.user l) →
    p.body = .msg (.deliver κ seq b) → DelOK C (RunRead C W U tr) l κ seq b)

theorem VJ.step {tr : List (SysState (runtime C W U))} {d d' : SysState (runtime C W U)}
    (hdt : d ∈ tr) (h : VJ C W U tr d) (hst : Step (runtime C W U) d d') :
    VJ C W U (d' :: tr) d' := by
  obtain ⟨he, hn, hr, hdl⟩ := h
  have mr : ∀ ρ, RunRead C W U tr ρ → RunRead C W U (d' :: tr) ρ := by
    intro ρ ⟨d₁, hd₁, h1⟩; exact ⟨d₁, List.mem_cons_of_mem _ hd₁, h1⟩
  have ms : ∀ k x r ev, Sent C W U tr k x r ev → Sent C W U (d' :: tr) k x r ev := by
    intro k x r ev ⟨d₁, hd₁, h1⟩; exact ⟨d₁, List.mem_cons_of_mem _ hd₁, h1⟩
  have hdt' : d ∈ d' :: tr := List.mem_cons_of_mem _ hdt
  have he' : ∀ x : EState Sid Auth WId UId, d.p .engine = some x →
      EP C (RunRead C W U (d' :: tr)) (Sent C W U (d' :: tr)) x := fun x hx => (he x hx).mono mr ms
  have hn' : ∀ p ∈ d.n, p.src = .mach .engine → ∀ t T, p.body = .req t T →
      TP C (RunRead C W U (d' :: tr)) (Sent C W U (d' :: tr)) T :=
    fun p hp h1 t T hb => (hn p hp h1 t T hb).mono mr ms
  have hr' : ∀ p ∈ d.n, p.src = .store → ∀ t ρ b, p.body = .resp t (.ok ρ b) →
      RunRead C W U (d' :: tr) ρ := fun p hp h1 t ρ b hb => mr _ (hr p hp h1 t ρ b hb)
  have hdl' : ∀ p ∈ d.n, p.src = .mach .engine → ∀ l κ seq b, p.dst = .mach (.user l) →
      p.body = .msg (.deliver κ seq b) → DelOK C (RunRead C W U (d' :: tr)) l κ seq b :=
    fun p hp h1 l κ seq b h2 h3 => DelOK.mono mr (hdl p hp h1 l κ seq b h2 h3)
  have hrd0 : RunRead C W U (d' :: tr) (fun _ => none) := ⟨d, hdt', fun _ h => absurd rfl h⟩
  clear he hn hr hdl
  cases hst with
  | @«local» i x x' hx ht =>
    refine ⟨?_, hn', hr', hdl'⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi
      dsimp only at hy; rw [upd_same] at hy; cases hy
      have h0 := he' x hx
      rcases ht with ⟨i₁, e, i₂, hin, rfl⟩ | ⟨ch, rfl⟩
      · refine EP.handle (x := { x with inbox := i₁ ++ i₂ })
          ⟨h0.1, fun k xi r ev hm' => h0.2.1 k xi r ev (by rw [hin]; exact mem_of_mem_drop hm'),
            fun t ρ b hm' => h0.2.2.1 t ρ b (by rw [hin]; exact mem_of_mem_drop hm'), h0.2.2.2⟩ e
          ?_ ?_ hrd0
        · intro k xi r ev he'
          exact h0.2.1 k xi r ev (by rw [hin, ← he']; simp)
        · intro t ρ b he'
          exact h0.2.2.1 t ρ b (by rw [hin, ← he']; simp)
      · exact h0.act ch
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he' y hy
  | @send i x x' a c hx ht =>
    by_cases hi : Mid.engine = i
    · subst hi
      obtain ⟨o₁, o₂, hout, rfl⟩ := ht
      have h0 := he' x hx
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy
        dsimp only at hy; rw [upd_same] at hy; cases hy
        exact ⟨h0.1, h0.2.1, h0.2.2.1,
          fun a' t T hm' => h0.2.2.2.1 a' t T (by rw [hout]; exact mem_of_mem_drop hm'),
          fun l κ seq b hm' => h0.2.2.2.2 l κ seq b (by rw [hout]; exact mem_of_mem_drop hm')⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · intro _ t T hb
          simp only at hb; subst hb
          exact h0.2.2.2.1 a t T (by rw [hout]; simp)
        · exact hn' p hp
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun h' => (by cases h')
        · exact hr' p hp
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · intro _ l κ seq b hdst hb
          simp only at hdst hb; subst hdst; subst hb
          exact h0.2.2.2.2 l κ seq b (by rw [hout]; simp)
        · exact hdl' p hp
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy; dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he' y hy
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun h' => absurd (Addr.mach.inj h') (Ne.symm hi)
        · exact hn' p hp
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun h' => (by cases h')
        · exact hr' p hp
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun h' => absurd (Addr.mach.inj h') (Ne.symm hi)
        · exact hdl' p hp
  | @recv j y y' a c n₁ n₂ hnet hy ht =>
    refine ⟨?_, fun p hp => hn' p (by rw [hnet]; exact mem_of_mem_drop hp),
      fun p hp => hr' p (by rw [hnet]; exact mem_of_mem_drop hp),
      fun p hp => hdl' p (by rw [hnet]; exact mem_of_mem_drop hp)⟩
    intro z hz
    by_cases hj : Mid.engine = j
    · subst hj
      dsimp only at hz; rw [upd_same] at hz; cases hz
      have h0 := he' y hy
      subst ht
      refine ⟨h0.1, ?_, ?_, h0.2.2.2⟩
      · intro k xi r ev hm'
        simp only [List.mem_append, List.mem_singleton] at hm'
        rcases hm' with hm' | hm'
        · exact h0.2.1 k xi r ev hm'
        · simp only [Prod.mk.injEq] at hm'
          obtain ⟨rfl, rfl⟩ := hm'
          exact ⟨d, hdt', by rw [hnet]; simp⟩
      · intro t ρ b hm'
        simp only [List.mem_append, List.mem_singleton] at hm'
        rcases hm' with hm' | hm'
        · exact h0.2.2.1 t ρ b hm'
        · simp only [Prod.mk.injEq] at hm'
          obtain ⟨rfl, rfl⟩ := hm'
          exact hr' ⟨.store, .mach .engine, .resp t (.ok ρ b)⟩ (by rw [hnet]; simp) rfl t ρ b rfl
    · dsimp only at hz; rw [upd_ne _ _ hj] at hz; exact he' z hz
  | @store i t T n₁ n₂ hnet ha =>
    refine ⟨he', ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact fun h' => (by cases h')
      · exact hn' p (by rw [hnet]; exact mem_of_mem_drop hp)
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro _ t' ρ b hb
        simp only [Txn.resp, Content.resp.injEq, Resp.ok.injEq] at hb
        obtain ⟨-, rfl, -⟩ := hb
        refine ⟨d, hdt', fun k hk => ?_⟩
        simp only [restrict] at hk ⊢
        split
        · rfl
        · rename_i hkR; simp only [hkR, ite_false] at hk; exact absurd rfl hk
      · exact hr' p (by rw [hnet]; exact mem_of_mem_drop hp)
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact fun h' => (by cases h')
      · exact hdl' p (by rw [hnet]; exact mem_of_mem_drop hp)
  | @denied i t T n₁ n₂ hnet _ =>
    refine ⟨he', ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact fun h' => (by cases h')
      · exact hn' p (by rw [hnet]; exact mem_of_mem_drop hp)
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro _ t' ρ b hb; cases hb
      · exact hr' p (by rw [hnet]; exact mem_of_mem_drop hp)
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact fun h' => (by cases h')
      · exact hdl' p (by rw [hnet]; exact mem_of_mem_drop hp)
  | @loss m n₁ n₂ hnet =>
    exact ⟨he', fun p hp => hn' p (by rw [hnet]; exact mem_of_mem_drop hp),
      fun p hp => hr' p (by rw [hnet]; exact mem_of_mem_drop hp),
      fun p hp => hdl' p (by rw [hnet]; exact mem_of_mem_drop hp)⟩
  | @dup m n₁ n₂ hnet =>
    refine ⟨he', ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hn' _ (by rw [hnet]; simp)
      · exact hn' p hp
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hr' _ (by rw [hnet]; simp)
      · exact hr' p hp
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hdl' _ (by rw [hnet]; simp)
      · exact hdl' p hp
  | @crash i x hx =>
    refine ⟨?_, hn', hr', hdl'⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he' y hy
  | @restart i hx =>
    refine ⟨?_, hn', hr', hdl'⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy; exact EP.init _
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he' y hy

/-- The head of a run satisfies the provenance invariant. -/
theorem VJ.trace : ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) tr →
    tr.head? = some d → VJ C W U tr d := by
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
      refine ⟨?_, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
      intro x hx; simp only [SysState.init] at hx; cases hx; exact EP.init _
    | cons d₀ rest' =>
      obtain ⟨hst, htr'⟩ := htr
      exact (ih d₀ htr' rfl).step C W U (List.mem_cons_self ..) hst

/-- Every reachable state ends a run. -/
theorem reach_trace : ∀ d, System.Reach (runtime C W U) d →
    ∃ tr, Trace (runtime C W U) tr ∧ tr.head? = some d := by
  intro d hd
  induction hd with
  | init h => exact ⟨[_], h, rfl⟩
  | step _ hst ih =>
    obtain ⟨tr, htr, hh⟩ := ih
    cases tr with
    | nil => cases hh
    | cons d₀ rest =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact ⟨_ :: d₀ :: rest, ⟨hst, htr⟩, rfl⟩

end System

end Entelia.Engine
