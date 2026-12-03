/-
  Entelia Engine — bounded realizability (E-T5)
  Source: `spec/engine.md` E8.2.

  The runs are built from the Runtime's own steps, with every other machine still. Each Store
  round trip is one lemma (`round`): an idle Engine that has issued one request sends it, the
  Store applies it, and the Engine handles the response. A read plan on an unchanged Store
  follows `runQ` (`loop_run`).

  Commit (`e_T5`): the Engine crashes and restarts, so its next identifiers are above every
  version identifier in use (`FJ.down`), and above every cache node's version (a node exists
  only for a version written in the run, `NV`). It resends `Execute` for the attempt from the
  stored record; the Worker answers with its result; the Engine follows the validation plan,
  which `ValComplete` answers with a plan whose commit applies; the Store applies the commit.

  Dispatch (`e_T5_dispatch`): a reachable Store holds finitely many keys (`reach_supp`), so
  after enough restarts the Engine's attempt identifiers are unused. The Engine follows the
  context plan, which `CtxComplete` answers; reads the reference counts, which `CtxSound`
  makes at least 1; and creates the attempt.
-/

import Entelia.Engine.Main

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-! ## Node keys accompany written versions -/

theorem tp_node {C : Conf Sid Auth WId UId} {rd : Store Sid Auth WId UId → Prop}
    {sent : WId → Id → PRes Sid Auth → Ev → Prop} {T : Txn Key (Val Sid Auth WId UId)}
    (hT : TP C rd sent T) :
    (∃ o v' P, T = txCommit o v' P) ∨ ∀ w x, (Key.node w, x) ∉ T.W := by
  rcases hT with ⟨o, v', P, -, -, rfl, -⟩ | ⟨v, η, t, i, κ, l, rs, rfl, -⟩ | ⟨x', A, rcs, rfl, -⟩ | hP
  · exact .inl ⟨o, v', P, rfl⟩
  · exact .inr (fun w x hm => by simp [txRestore] at hm)
  · exact .inr (fun w x hm => by simp [txCreate] at hm)
  · refine .inr (fun w x hm => ?_)
    cases hP <;> simp [readTx, txStage, txStageU, txFail, txAssoc, txClose, txColObj, txColVer,
      txColAtt] at hm

theorem commit_node {o : Origin WId UId} {v' : Id} {P : Plan Sid Auth} {v : Id} {i : Nat}
    {x : Option (Val Sid Auth WId UId)} (h : (Key.node (v, i), x) ∈ (txCommit o v' P).W) : v = v' := by
  cases o <;> simp [txCommit, originW] at h <;> obtain ⟨_, _, _, ⟨h, _⟩, _⟩ := h <;> exact h.symm

theorem genesis_node (idx0 : Option NodeId) (cache0 : List (Nat × Node Sid Auth)) (v : Id) (i : Nat)
    (hs : genesisStore (WId := WId) (UId := UId) idx0 cache0 (.node (v, i)) ≠ none) : v = genesisId := by
  by_cases hv : v = genesisId
  · exact hv
  · exfalso; apply hs
    simp only [genesisStore, List.cons_append, update, reduceCtorEq, ite_false, List.nil_append]
    rw [update_map_frame _ _ _ _ (by intro a _ h; simp at h; exact hv h.1.symm)]

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- A cache node present at the head of run `tr` is of a version present in a state of `tr`. -/
def NV (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)) : Prop :=
  ∀ v i, d.s (.node (v, i)) ≠ none → ∃ d₂ ∈ tr, d₂.s (.ver v) ≠ none

theorem NV.trace : ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) tr →
    tr.head? = some d → NV C W U tr d := by
  intro tr
  induction tr with
  | nil => intro d h; exact absurd h id
  | cons d' rest ih =>
    intro d htr hh
    have hd := Option.some.inj hh
    subst d'
    cases rest with
    | nil =>
      have h0 : d = SysState.init (runtime C W U) := htr
      subst h0
      intro v i hn
      have hv := genesis_node C.idx0 C.cache0 v i hn
      subst hv
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp [SysState.init, runtime, genesisStore, update, genesisId]
    | cons d₀ rest =>
      obtain ⟨hst, htr₀⟩ := htr
      have ih₀ := ih d₀ htr₀ rfl
      have hold : ∀ v i, d.s (.node (v, i)) = d₀.s (.node (v, i)) → d.s (.node (v, i)) ≠ none →
          ∃ d₂ ∈ d :: d₀ :: rest, d₂.s (.ver v) ≠ none := by
        intro v i he hn
        obtain ⟨d₂, hd₂, h⟩ := ih₀ v i (by rw [← he]; exact hn)
        exact ⟨d₂, List.mem_cons_of_mem _ hd₂, h⟩
      intro v i hn
      rcases e_T2 C W U d₀ d hst with hs | ⟨t, T, n₁, n₂, hn', hs⟩
      · exact hold v i (by rw [hs]) hn
      have hT : TP C (RunRead C W U (d₀ :: rest)) (Sent C W U (d₀ :: rest)) T :=
        (VJ.trace C W U _ d₀ htr₀ rfl).2.1 ⟨.mach .engine, .store, .req t T⟩ (by rw [hn']; simp)
          rfl t T rfl
      have hupd : ∀ T' : Txn Key (Val Sid Auth WId UId), (∀ x, (Key.node (v, i), x) ∉ T'.W) →
          T'.apply d₀.s (.node (v, i)) = d₀.s (.node (v, i)) := by
        intro T' hk; unfold Txn.apply; split
        · exact update_not_mem hk
        · rfl
      rcases tp_node hT with ⟨o, v', P, rfl⟩ | hno
      · by_cases happ : (txCommit o v' P).applies d₀.s = true
        case neg => exact hold v i (by rw [hs, apply_of_not_applies happ]) hn
        by_cases hvv : v = v'
        · subst hvv
          refine ⟨d, List.mem_cons_self .., ?_⟩
          rw [hs, commit_ver happ, if_pos rfl]; exact fun h => by cases h
        · exact hold v i (by rw [hs]; exact hupd _ fun x hx => hvv (commit_node hx)) hn
      · exact hold v i (by rw [hs]; exact hupd _ (hno _)) hn

/-! ## Steps of the run -/

/-- Only machine `j` changed, and no incarnation. -/
def Frame (j : Mid WId UId) (d d' : SysState (runtime C W U)) : Prop :=
  d'.inc = d.inc ∧ ∀ i, i ≠ j → d'.p i = d.p i

theorem Frame.trans {j : Mid WId UId} {d d' d'' : SysState (runtime C W U)}
    (h₁ : Frame C W U j d d') (h₂ : Frame C W U j d' d'') : Frame C W U j d d'' :=
  ⟨by rw [h₂.1, h₁.1], fun i hi => by rw [h₂.2 i hi, h₁.2 i hi]⟩

theorem m_local {d : SysState (runtime C W U)} {i : Mid WId UId} {x x' : ((runtime C W U).P i).X}
    (hx : d.p i = some x) (ht : ((runtime C W U).P i).tau x x') :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p i = some x' ∧ d'.s = d.s ∧ Frame C W U i d d' :=
  ⟨_, .local hx ht, by simp [upd_same], rfl, rfl, fun j hj => by simp [upd_ne _ _ hj]⟩

theorem m_send {d : SysState (runtime C W U)} {i : Mid WId UId} {x x' : ((runtime C W U).P i).X}
    {a : Addr (Mid WId UId)} {c : RContent Sid Auth WId UId}
    (hx : d.p i = some x) (ht : ((runtime C W U).P i).snd x a c x') :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p i = some x' ∧ d'.s = d.s ∧ ⟨.mach i, a, c⟩ ∈ d'.n ∧
      Frame C W U i d d' :=
  ⟨_, .send hx ht, by simp [upd_same], rfl, List.mem_cons_self .., rfl,
    fun j hj => by simp [upd_ne _ _ hj]⟩

theorem m_recv {d : SysState (runtime C W U)} {j : Mid WId UId} {y y' : ((runtime C W U).P j).X}
    {a : Addr (Mid WId UId)} {c : RContent Sid Auth WId UId}
    (hm : ⟨a, .mach j, c⟩ ∈ d.n) (hy : d.p j = some y) (ht : ((runtime C W U).P j).rcv y a c y') :
    ∃ d', Step (runtime C W U) d d' ∧ d'.p j = some y' ∧ d'.s = d.s ∧ Frame C W U j d d' := by
  obtain ⟨n₁, n₂, hn⟩ := List.append_of_mem hm
  exact ⟨_, .recv hn hy ht, by simp [upd_same], rfl, rfl, fun i hi => by simp [upd_ne _ _ hi]⟩

theorem m_store {d : SysState (runtime C W U)} {t : RTag} {T : Txn Key (Val Sid Auth WId UId)}
    (hm : ⟨.mach .engine, .store, .req t T⟩ ∈ d.n) :
    ∃ d', Step (runtime C W U) d d' ∧ d'.s = T.apply d.s ∧
      ⟨.store, .mach .engine, .resp t (T.resp d.s)⟩ ∈ d'.n ∧ d'.p = d.p ∧ d'.inc = d.inc := by
  obtain ⟨n₁, n₂, hn⟩ := List.append_of_mem hm
  exact ⟨_, .store hn rfl, rfl, List.mem_cons_self .., rfl, rfl⟩

/-- An idle Engine: nothing pending, nothing received, nothing to send. -/
def idle (ι sq : Nat) : EState Sid Auth WId UId := ⟨ι, sq, [], [], []⟩

theorem handle_resp (ι sq : Nat) (π : Purpose Sid Auth WId UId) (res : Resp Key (Val Sid Auth WId UId)) :
    handle C ⟨ι, sq + 1, [(sq, π)], [], []⟩ (.store, .resp (ι, sq) res) = onResp C (idle ι (sq + 1)) π res := by
  simp [handle, takePend, idle]

/-- A Store round trip: an idle Engine that has issued one request sends it, the Store applies
    it, and the Engine receives and handles the response. -/
theorem round {d : SysState (runtime C W U)} {ι sq : Nat} {π : Purpose Sid Auth WId UId}
    {T : Txn Key (Val Sid Auth WId UId)} (hx : d.p .engine = some ((idle ι sq).req π T)) :
    ∃ d', (System.machine (runtime C W U)).Steps d d' ∧
      d'.p .engine = some (respond C (idle ι (sq + 1)) π (restrict d.s T.R) (T.applies d.s)) ∧
      d'.s = T.apply d.s ∧ Frame C W U .engine d d' := by
  obtain ⟨d₁, h₁, hx₁, hs₁, hm₁, hf₁⟩ := m_send C W U (i := .engine)
    (x' := (⟨ι, sq + 1, [(sq, π)], [], []⟩ : EState Sid Auth WId UId)) hx ⟨[], [], rfl, rfl⟩
  obtain ⟨d₂, h₂, hs₂, hm₂, hp₂, hi₂⟩ := m_store C W U hm₁
  obtain ⟨d₃, h₃, hx₃, hs₃, hf₃⟩ := m_recv C W U (j := .engine)
    (y := (⟨ι, sq + 1, [(sq, π)], [], []⟩ : EState Sid Auth WId UId)) (y' := (⟨ι, sq + 1, [(sq, π)], [(.store, .resp (ι, sq) (T.resp d₁.s))], []⟩ : EState Sid Auth WId UId))
    hm₂ (by rw [hp₂]; exact hx₁) rfl
  obtain ⟨d₄, h₄, hx₄, hs₄, hf₄⟩ := m_local C W U (i := .engine) hx₃
    (Or.inl ⟨[], _, [], rfl, rfl⟩)
  refine ⟨d₄, .step h₁ (.step h₂ (.step h₃ (.single h₄))), ?_, ?_, ?_⟩
  · rw [hx₄, ← hs₁]; exact congrArg some ((handle_resp C ι sq π _).trans rfl)
  · rw [hs₄, hs₃, hs₂, hs₁]
  · exact hf₁.trans C W U (Frame.trans C W U ⟨hi₂, fun i _ => by rw [hp₂]⟩ (hf₃.trans C W U hf₄))

theorem readTx_apply (ks : List Key) (s : Store Sid Auth WId UId) : (readTx ks).apply s = s := by
  funext k; simp [Txn.apply, readTx, Txn.applies, update]

/-- A read plan on an unchanged Store follows `runQ`, for a purpose whose response continues
    the plan. -/
theorem loop_run {α : Type} (ι : Nat) (q : Query Sid Auth WId UId α)
    (mk : List (Store Sid Auth WId UId) → Purpose Sid Auth WId UId)
    (fin : EState Sid Auth WId UId → α → EState Sid Auth WId UId)
    (hresp : ∀ sq rs ρ ap, respond C (idle ι sq) (mk rs) ρ ap = loop (idle ι sq) q (rs ++ [ρ]) mk fin) :
    ∀ (n : Nat) (rs : List (Store Sid Auth WId UId)) (d : SysState (runtime C W U)) (sq : Nat),
    d.p .engine = some (loop (idle ι sq) q rs mk fin) →
    ∃ d' sq', (System.machine (runtime C W U)).Steps d d' ∧
      d'.p .engine = some (loop (idle ι sq') q (runQ q d.s n rs) mk fin) ∧ d'.s = d.s ∧
      Frame C W U .engine d d'
  | 0, rs, d, sq, hx => ⟨d, sq, .refl _, hx, rfl, rfl, fun _ _ => rfl⟩
  | n + 1, rs, d, sq, hx => by
    cases hq : q.next rs with
    | none =>
      refine ⟨d, sq, .refl _, ?_, rfl, rfl, fun _ _ => rfl⟩
      simp only [runQ, hq]; exact hx
    | some ks =>
      have hx' : d.p .engine = some ((idle ι sq).req (mk rs) (readTx ks)) := by
        rw [hx]; simp only [loop, hq]; rfl
      obtain ⟨d₁, h₁, hx₁, hs₁, hf₁⟩ := round C W U hx'
      rw [readTx_apply] at hs₁
      obtain ⟨d₂, sq₂, h₂, hx₂, hs₂, hf₂⟩ :=
        loop_run ι q mk fin hresp n (rs ++ [restrict d.s ks]) d₁ (sq + 1) (by rw [hx₁, hresp]; rfl)
      refine ⟨d₂, sq₂, h₁.trans h₂, ?_, by rw [hs₂, hs₁], hf₁.trans C W U hf₂⟩
      rw [hx₂, hs₁]; simp only [runQ, hq]; rfl

theorem val_run (ι : Nat) (o : Origin WId UId) (r : PRes Sid Auth) (ev : Ev) (v' : Id) :
    ∀ (n : Nat) (rs : List (Store Sid Auth WId UId)) (d : SysState (runtime C W U)) (sq : Nat),
    d.p .engine = some (loop (idle ι sq) (C.valQ o r ev v') rs (.val o r ev v') (finVal o r ev v')) →
    ∃ d' sq', (System.machine (runtime C W U)).Steps d d' ∧
      d'.p .engine = some (loop (idle ι sq') (C.valQ o r ev v') (runQ (C.valQ o r ev v') d.s n rs)
        (.val o r ev v') (finVal o r ev v')) ∧ d'.s = d.s ∧ Frame C W U .engine d d' :=
  loop_run C W U ι _ _ _ (fun _ _ _ _ => rfl)

/-- A Worker's internal steps. -/
theorem tau_run {k : WId} {y₁ y₂ : (W k).X} (hτ : TauStar (W k) y₁ y₂) :
    ∀ d : SysState (runtime C W U), d.p (.worker k) = some y₁ →
    ∃ d', (System.machine (runtime C W U)).Steps d d' ∧ d'.p (.worker k) = some y₂ ∧ d'.s = d.s ∧
      Frame C W U (.worker k) d d' := by
  induction hτ with
  | refl y => intro d hy; exact ⟨d, .refl _, hy, rfl, rfl, fun _ _ => rfl⟩
  | step ht _ ih =>
    intro d hy
    obtain ⟨d₁, h₁, hy₁, hs₁, hf₁⟩ := m_local C W U (i := .worker k) hy ht
    obtain ⟨d₂, h₂, hy₂, hs₂, hf₂⟩ := ih d₁ hy₁
    exact ⟨d₂, .step h₁ h₂, hy₂, by rw [hs₂, hs₁], hf₁.trans C W U hf₂⟩

/-- After a crash, the next incarnation's identifiers name no version and no cache node. -/
theorem fresh_next {d : SysState (runtime C W U)} (hd : System.Reach (runtime C W U) d)
    (hE : d.p .engine ≠ none) (sq : Nat) :
    verOf (d.s (.ver (d.inc .engine + 1, sq))) = none ∧
      ∀ i, d.s (.node ((d.inc .engine + 1, sq), i)) = none := by
  obtain ⟨tr, htr, hh⟩ := reach_trace C W U d hd
  cases tr with
  | nil => cases hh
  | cons d₀ rest =>
  cases Option.some.inj hh
  obtain ⟨xe, hxe⟩ := Option.ne_none_iff_exists'.mp hE
  let dc : SysState (runtime C W U) := { d with p := upd d.p .engine none }
  have htc : Trace (runtime C W U) (dc :: d :: rest) := ⟨.crash hxe, htr⟩
  have hF := FJ.trace C W U _ dc htc rfl
  have hdown : ∀ w, ∀ d₂ ∈ d :: rest, d₂.s (.ver (d.inc .engine + 1, sq)) = some w → False := by
    intro w d₂ hd₂ hw
    have := hF.down (by simp [dc, upd_same]) (.ver (d.inc .engine + 1, sq)) w _
      ⟨rfl, .inl ⟨d₂, List.mem_cons_of_mem _ hd₂, hw⟩⟩ rfl
    simp [dc] at this; omega
  refine ⟨?_, fun i => ?_⟩
  · cases hw : d.s (.ver (d.inc .engine + 1, sq)) with
    | none => rfl
    | some w => exact (hdown w d (List.mem_cons_self ..) hw).elim
  · cases hn : d.s (.node ((d.inc .engine + 1, sq), i)) with
    | none => rfl
    | some w =>
      obtain ⟨d₂, hd₂, hv⟩ := NV.trace C W U _ d htr rfl _ i (by rw [hn]; exact fun h => by cases h)
      cases hw : d₂.s (.ver (d.inc .engine + 1, sq)) with
      | none => exact absurd hw hv
      | some w' => exact (hdown w' d₂ hd₂ hw).elim

theorem resend_resp {s : Store Sid Auth WId UId} {x : Id} {A : AttRec Sid Auth WId} (ι sq : Nat)
    (hatt : attOf (s (.att x)) = some A) (hast : statusOf (s (.ast x)) = some .active) (ap : Bool) :
    respond C (idle ι sq) (.resend x) (restrict s [.att x, .ast x]) ap =
      ⟨ι, sq, [], [], [(.mach (.worker A.worker), .msg (.execute x A.ctx))]⟩ := by
  simp [respond, restrict, hatt, hast, idle, EState.say]

/-- E-T5 (commit): bounded realizability. -/
theorem e_T5 (KP : KParams Sid Auth) (B Q : Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (evOK : PRes Sid Auth → Ev → Prop) : E_T5 KP C W U B Q cacheOK evOK := by
  intro hV d k x A b η r rp k' ev hR hSV hdec hhead hatt hast hstamp hcov hcre hev hB hrep hco
    ⟨obs, y, hans, hy, hidle⟩ hE
  obtain ⟨hfv, hfn⟩ := fresh_next C W U hR hE 2
  obtain ⟨P, hP, happ, k'', hdec'', hco''⟩ := hV d.s x A b η r ev k rp k' _ hSV hdec hhead hatt hast
    hstamp hcov hcre hev hB hrep hco hfv hfn
  obtain ⟨xe, hxe⟩ := Option.ne_none_iff_exists'.mp hE
  -- crash and restart the Engine
  let ι := d.inc .engine + 1
  let dc : SysState (runtime C W U) := { d with p := upd d.p .engine none }
  have hc : Step (runtime C W U) d dc := .crash hxe
  let dr : SysState (runtime C W U) :=
    { dc with p := upd dc.p .engine (some ((runtime C W U).P .engine |>.init (dc.inc .engine + 1))),
              inc := upd' dc.inc .engine (dc.inc .engine + 1) }
  have hr : Step (runtime C W U) dc dr := .restart (by simp [dc, upd_same])
  have hxr : dr.p .engine = some (idle ι 1) := by simp [dr, upd_same]; rfl
  have hyr : dr.p (.worker A.worker) = some y := by
    simp [dr, dc, upd_ne _ _ (show Mid.worker A.worker ≠ .engine by simp)]; exact hy
  -- resend `Execute` for attempt `x` from the stored record
  obtain ⟨d₁, h₁, hx₁, hs₁, hf₁⟩ := m_local C W U (i := .engine)
    (x' := (idle ι 1).req (.resend x) (readTx [.att x, .ast x])) hxr (Or.inr ⟨.resend x, rfl⟩)
  obtain ⟨d₂, h₂, hx₂, hs₂, hf₂⟩ := round C W U hx₁
  rw [readTx_apply, hs₁] at hs₂
  rw [show dr.s = d.s from rfl] at hs₂
  have hx₂' : d₂.p .engine = some ⟨ι, 2, [], [], [(.mach (.worker A.worker), .msg (.execute x A.ctx))]⟩ := by
    rw [hx₂, hs₁]; exact congrArg some (resend_resp C ι 2 hatt hast _)
  obtain ⟨d₃, h₃, hx₃, hs₃, hm₃, hf₃⟩ := m_send C W U (i := .engine)
    (x' := (idle ι 2 : EState Sid Auth WId UId)) hx₂' ⟨[], [], rfl, rfl⟩
  have hne : Mid.worker A.worker ≠ (.engine : Mid WId UId) := by simp
  have hy₃ : d₃.p (.worker A.worker) = some y := by
    rw [hf₃.2 _ hne, hf₂.2 _ hne, hf₁.2 _ hne]; exact hyr
  -- the Worker takes `Execute`, runs, and answers
  obtain ⟨y₁, y₂, y₃, hrcv, hτ, hsnd⟩ := hans y x A.ctx hidle
  obtain ⟨d₄, h₄, hy₄, hs₄, hf₄⟩ := m_recv C W U (j := .worker A.worker) hm₃ hy₃ hrcv
  obtain ⟨d₅, h₅, hy₅, hs₅, hf₅⟩ := tau_run C W U hτ d₄ hy₄
  obtain ⟨d₆, h₆, hy₆, hs₆, hm₆, hf₆⟩ := m_send C W U (i := .worker A.worker) hy₅ hsnd
  have hx₆ : d₆.p .engine = some (idle ι 2) := by
    rw [hf₆.2 _ hne.symm, hf₅.2 _ hne.symm, hf₄.2 _ hne.symm]; exact hx₃
  -- the Engine receives the result and starts validating with version `(ι, 2)`
  obtain ⟨d₇, h₇, hx₇, hs₇, hf₇⟩ := m_recv C W U (j := .engine)
    (y' := (⟨ι, 2, [], [(.mach (.worker A.worker), .msg (.result x r ev))], []⟩ : EState Sid Auth WId UId))
    hm₆ hx₆ rfl
  obtain ⟨d₈, h₈, hx₈, hs₈, hf₈⟩ := m_local C W U (i := .engine) hx₇ (Or.inl ⟨[], _, [], rfl, rfl⟩)
  have hs₈' : d₈.s = d.s := by rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂]
  obtain ⟨d₉, sq, h₉, hx₉, hs₉, hf₉⟩ := val_run C W U ι (.worker x A.worker) r ev (ι, 2) Q [] d₈ 3
    (by rw [hx₈]; rfl)
  rw [hs₈'] at hx₉
  have hx₉' : d₉.p .engine = some ((idle ι sq).req (.commit (.worker x A.worker) r ev (ι, 2) P)
      (txCommit (.worker x A.worker) (ι, 2) P)) := by
    have hq₁ : (C.valQ (.worker x A.worker) r ev (ι, 2)).next
        (runQ (C.valQ (.worker x A.worker) r ev (ι, 2)) d.s Q []) = none := hP.1
    have hq₂ : (C.valQ (.worker x A.worker) r ev (ι, 2)).answer
        (runQ (C.valQ (.worker x A.worker) r ev (ι, 2)) d.s Q []) = some P := hP.2
    rw [hx₉]; simp only [loop, hq₁, hq₂]; rfl
  -- the Store applies the commit
  obtain ⟨d₁₀, h₁₀, -, hs₁₀, -⟩ := round C W U hx₉'
  refine ⟨d₁₀, .step hc (.step hr (.step h₁ (h₂.trans (.step h₃ (.step h₄ (h₅.trans (.step h₆
    (.step h₇ (.step h₈ (h₉.trans h₁₀)))))))))), k'', ?_, hco''⟩
  rw [hs₁₀, hs₉, hs₈']; exact hdec''

/-! ## Dispatch -/

/-- The reads of a plan on a quiet Store are restrictions of it. -/
theorem runQ_reads {α : Type} (q : Query Sid Auth WId UId α) (s : Store Sid Auth WId UId) :
    ∀ n rs, ∀ ρ ∈ runQ q s n rs, ρ ∈ rs ∨ ∃ ks, ρ = restrict s ks
  | 0, rs, ρ, h => .inl h
  | n + 1, rs, ρ, h => by
    simp only [runQ] at h
    split at h
    · rcases runQ_reads q s n _ ρ h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr ⟨_, List.mem_singleton.mp h⟩
      · exact .inr h
    · exact .inl h

theorem agreeImm_runQ {α : Type} (q : Query Sid Auth WId UId α) (s : Store Sid Auth WId UId) (n : Nat) :
    AgreeImm s (runQ q s n []) := by
  intro ρ hρ k _ h1 _
  rcases runQ_reads q s n [] ρ hρ with h | ⟨ks, rfl⟩
  · cases h
  · unfold restrict at h1 ⊢; split
    · rfl
    · next h => simp [h] at h1

/-- The keys a Store may hold. -/
def Supp (s : Store Sid Auth WId UId) (L : List Key) : Prop := ∀ k, s k ≠ none → k ∈ L

theorem supp_update (s : Store Sid Auth WId UId) (L : List Key) (h : Supp s L) :
    ∀ Wr : List (Key × Option (Val Sid Auth WId UId)), Supp (update s Wr) (Wr.map Prod.fst ++ L)
  | [], k, hk => h k hk
  | (k', v) :: Wr, k, hk => by
    simp only [update] at hk
    split at hk
    · next he => subst he; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (supp_update s L h Wr k hk)

/-- Every reachable Store holds finitely many keys. -/
theorem reach_supp : ∀ d, System.Reach (runtime C W U) d → ∃ L, Supp d.s L := by
  intro d hd
  induction hd with
  | init h =>
    subst h
    exact ⟨_, supp_update (fun _ => none) [] (fun _ h => absurd rfl h) _⟩
  | step _ hst ih =>
    obtain ⟨L, hL⟩ := ih
    rcases e_T2 C W U _ _ hst with hs | ⟨t, T, n₁, n₂, -, hs⟩
    · exact ⟨L, by rw [hs]; exact hL⟩
    · refine ⟨T.W.map Prod.fst ++ L, ?_⟩
      rw [hs]; unfold Txn.apply; split
      · exact supp_update _ L hL _
      · exact fun k hk => List.mem_append_right _ (hL k hk)

/-- The incarnation an attempt key names. -/
def Key.attInc : Key → Nat
  | .att x => x.1
  | .ast x => x.1
  | _ => 0

theorem le_sum_attInc : ∀ (L : List Key) k, k ∈ L → k.attInc ≤ (L.map Key.attInc).sum
  | [], _, h => by cases h
  | k' :: L, k, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum_attInc L k h; simp; omega

/-- Crash and restart the Engine `m + 1` times. -/
theorem resets : ∀ (m : Nat) (d : SysState (runtime C W U)), d.p .engine ≠ none →
    ∃ d', (System.machine (runtime C W U)).Steps d d' ∧
      d'.p .engine = some (idle (d.inc .engine + m + 1) 1) ∧ d'.inc .engine = d.inc .engine + m + 1 ∧
      d'.s = d.s ∧ ∀ i, i ≠ .engine → d'.p i = d.p i
  | 0, d, hE => by
    obtain ⟨xe, hxe⟩ := Option.ne_none_iff_exists'.mp hE
    let dc : SysState (runtime C W U) := { d with p := upd d.p .engine none }
    have hr : Step (runtime C W U) dc _ := .restart (i := .engine) (by simp [dc, upd_same])
    refine ⟨_, .step (.crash hxe) (.single hr), ?_, ?_, rfl, fun i hi => ?_⟩
    · simp [dc, upd_same]; rfl
    · simp [dc, upd']
    · simp [dc, upd_ne _ _ hi]
  | m + 1, d, hE => by
    obtain ⟨d₁, h₁, hx₁, hi₁, hs₁, hp₁⟩ := resets m d hE
    obtain ⟨d₂, h₂, hx₂, hi₂, hs₂, hp₂⟩ := resets 0 d₁ (by rw [hx₁]; exact fun h => by cases h)
    refine ⟨d₂, h₁.trans h₂, ?_, ?_, by rw [hs₂, hs₁], fun i hi => by rw [hp₂ i hi, hp₁ i hi]⟩
    · rw [hx₂, hi₁]; congr 2
    · rw [hi₂, hi₁]; omega

theorem create_resp {s : Store Sid Auth WId UId} (ι sq : Nat) (xid : Id) (A : AttRec Sid Auth WId) (ap : Bool) :
    respond C (idle ι sq) (.pin xid A) (restrict s (readTx (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) (A.objs.map Key.rc)).R) ap =
      (idle ι sq).req (.create xid A) (txCreate xid A (A.objs.map fun o => (o, cnt (s (.rc o))))) := by
  simp only [respond]
  congr 2
  apply List.map_congr_left
  intro o ho
  simp [restrict, readTx, ho]

/-- A single valid Store is a history. -/
theorem hist_one {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {cacheOK : Store Sid Auth WId UId → Prop}
    {s : Store Sid Auth WId UId} (hv : SValid K cacheOK s) : Hist K cacheOK (· = s) := by
  refine ⟨fun s' h => h ▸ hv, ?_⟩
  rintro s₁ s₂ k w w' rfl rfl _ hw hw'
  rw [hw] at hw'; exact Option.some.inj hw'

/-- The reads of a plan on a quiet Store come from it. -/
theorem readFrom_runQ {α : Type} (q : Query Sid Auth WId UId α) (s : Store Sid Auth WId UId) (n : Nat) :
    ReadFrom (· = s) (runQ q s n []) := by
  intro ρ hρ
  rcases runQ_reads q s n [] ρ hρ with h | ⟨ks, rfl⟩
  · cases h
  · refine ⟨s, rfl, fun k hk => ?_⟩
    unfold restrict at hk ⊢; split
    · rfl
    · next h => simp [h] at hk

/-- Dispatch on an unchanged Store: after enough Engine restarts, the Engine runs the context
    plan, reads the counts and creates the attempt; no other machine moves. -/
theorem dispatch_run (KP : KParams Sid Auth) (cacheOK : Store Sid Auth WId UId → Prop) (Q : Nat)
    (hCC : CtxComplete KP.model C cacheOK Q) (d : SysState (runtime C W U)) k a u (wk : WId)
    (hR : System.Reach (runtime C W U) d) (hSV : SValid KP.model cacheOK d.s)
    (hdec : decode KP.model d.s = some k) (hlive : Live KP.model k.M a u) (hE : d.p .engine ≠ none) :
    ∃ d' D x, (System.machine (runtime C W U)).Steps d d' ∧
      Answered (C.ctxQ a) (runQ (C.ctxQ a) d.s Q []) (some D) ∧
      (txCreate x ⟨D.job, wk, D.ctx, D.objs⟩ (D.objs.map fun o => (o, cnt (d.s (.rc o))))).applies d.s = true ∧
      d'.s = (txCreate x ⟨D.job, wk, D.ctx, D.objs⟩ (D.objs.map fun o => (o, cnt (d.s (.rc o))))).apply d.s ∧
      (∀ i, i ≠ .engine → d'.p i = d.p i) ∧ d'.p .engine ≠ none := by
  obtain ⟨L, hL⟩ := reach_supp C W U d hR
  let N := (L.map Key.attInc).sum
  obtain ⟨d₁, h₁, hx₁, -, hs₁, hp₁⟩ := resets C W U N d hE
  let ι := d.inc .engine + N + 1
  have hfresh : ∀ sq, d.s (.att (ι, sq)) = none ∧ d.s (.ast (ι, sq)) = none := by
    intro sq
    refine ⟨?_, ?_⟩
    · cases h : d.s (.att (ι, sq)) with
      | none => rfl
      | some w =>
        have := le_sum_attInc L _ (hL _ (by rw [h]; exact fun h => by cases h))
        simp [Key.attInc, ι, N] at this; omega
    · cases h : d.s (.ast (ι, sq)) with
      | none => rfl
      | some w =>
        have := le_sum_attInc L _ (hL _ (by rw [h]; exact fun h => by cases h))
        simp [Key.attInc, ι, N] at this; omega
  -- dispatch: run the context plan
  obtain ⟨d₂, h₂, hx₂, hs₂, hf₂⟩ := m_local C W U (i := .engine)
    (x' := loop (idle ι 1) (C.ctxQ a) [] (.ctx a wk) (finCtx wk)) hx₁ (Or.inr ⟨.dispatch a wk, rfl⟩)
  obtain ⟨d₃, sq, h₃, hx₃, hs₃, hf₃⟩ := loop_run C W U ι (C.ctxQ a) (.ctx a wk) (finCtx wk)
    (fun _ _ _ _ => rfl) Q [] d₂ 1 hx₂
  have hs₂' : d₂.s = d.s := by rw [hs₂, hs₁]
  rw [hs₂'] at hx₃
  obtain ⟨D, hD, hrc⟩ := hCC d.s k a u hSV hdec hlive
  let A : AttRec Sid Auth WId := ⟨D.job, wk, D.ctx, D.objs⟩
  have hx₃' : d₃.p .engine = some ((idle ι (sq + 1)).req (.pin (ι, sq) A) (readTx (A.objs.map .rc))) := by
    have hq₁ : (C.ctxQ a).next (runQ (C.ctxQ a) d.s Q []) = none := hD.1
    have hq₂ : (C.ctxQ a).answer (runQ (C.ctxQ a) d.s Q []) = some D := hD.2
    rw [hx₃]; simp only [loop, hq₁, hq₂]; rfl
  -- pin: read the reference counts
  obtain ⟨d₄, h₄, hx₄, hs₄, hf₄⟩ := round C W U hx₃'
  rw [readTx_apply, hs₃, hs₂'] at hs₄
  rw [hs₃, hs₂', create_resp] at hx₄
  -- create the attempt
  obtain ⟨d₅, h₅, hx₅, hs₅, hf₅⟩ := round C W U hx₄
  rw [hs₄] at hs₅
  have happ : (txCreate (ι, sq) A (A.objs.map fun o => (o, cnt (d.s (.rc o))))).applies d.s = true := by
    simp only [txCreate, Txn.applies, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [restrict, (hfresh sq).1]
    · simp [restrict, (hfresh sq).2]
    · simp [A, Function.comp_def]
    · simp only [rcsAsRead, restrict]; simp; intro a b h; simp [h]
    · simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]
      rintro _ ⟨o, ho, rfl⟩; exact hrc o ho
  refine ⟨d₅, D, (ι, sq), h₁.trans (.step h₂ (h₃.trans (h₄.trans h₅))), hD, happ, hs₅,
    fun i hi => ?_, by rw [hx₅]; exact fun h => by cases h⟩
  rw [hf₅.2 i hi, hf₄.2 i hi, hf₃.2 i hi, hf₂.2 i hi, hp₁ i hi]

theorem create_att {s : Store Sid Auth WId UId} {x : Id} {A : AttRec Sid Auth WId} {rcs : List (Id × Nat)}
    (happ : (txCreate x A rcs).applies s = true) :
    attOf ((txCreate x A rcs).apply s (.att x)) = some A ∧
      statusOf ((txCreate x A rcs).apply s (.ast x)) = some .active := by
  unfold Txn.apply; rw [if_pos happ]
  exact ⟨by simp [txCreate, update, attOf], by simp [txCreate, update, statusOf]⟩

/-- E-T5 (dispatch). -/
theorem e_T5_dispatch (KP : KParams Sid Auth) (cacheOK : Store Sid Auth WId UId → Prop) (Q : Nat) :
    E_T5_dispatch KP C W U cacheOK Q := by
  intro hCC hCS d k a u wk hR hSV hdec hlive _ hE
  obtain ⟨d', D, x, hst, hD, happ, hs, -, -⟩ := dispatch_run C W U KP cacheOK Q hCC d k a u wk hR hSV hdec hlive hE
  have hja := (hCS (· = d.s) a _ D (hist_one hSV) (readFrom_runQ (C.ctxQ a) d.s Q) hD).1
  obtain ⟨h1, h2⟩ := create_att happ
  exact ⟨d', hst, x, _, by rw [hs]; exact h1, by rw [hs]; exact h2, hja, rfl⟩

/-! ## Recovery (E-T12) -/

/-- Two Stores agree on versions, tree nodes and objects. -/
def KeepVNO (s s' : Store Sid Auth WId UId) : Prop :=
  (∀ v, s' (.ver v) = s (.ver v)) ∧ (∀ z, s' (.node z) = s (.node z)) ∧ (∀ o, s' (.obj o) = s (.obj o))

theorem chain_vcongr {s s' : Store Sid Auth WId UId} (hv : ∀ v, s' (.ver v) = s (.ver v)) :
    ∀ f v, chain s' f v = chain s f v
  | 0, _ => rfl
  | f + 1, v => by simp only [chain, hv v, chain_vcongr hv f]

theorem resolve_kcongr {s s' : Store Sid Auth WId UId} (h : KeepVNO s s') : resolve s' = resolve s := by
  funext v
  exact resolve_eq h.2.1 v (fun o _ => by simp [content, h.2.2 o])

theorem decodeAt_congr (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) {s s' : Store Sid Auth WId UId}
    (h : KeepVNO s s') (v : Id) (η : Nat) : decodeAt K s' v η = decodeAt K s v η := by
  simp only [decodeAt, h.1 v, chain_vcongr h.1, resolve_kcongr h]

theorem stampOK_congr (K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat) {s s' : Store Sid Auth WId UId}
    (h : KeepVNO s s') (v : Id) (cre : CreRef) (ν : Id) : StampOK K s' v cre ν ↔ StampOK K s v cre ν := by
  simp only [StampOK, ChangesAt, EnvSameAt, h.1 v, chain_vcongr h.1, decodeAt_congr K h]

/-- Creation writes only the attempt and reference counts. -/
theorem create_keep {s : Store Sid Auth WId UId} (x : Id) (A : AttRec Sid Auth WId) (rcs : List (Id × Nat)) :
    KeepVNO s ((txCreate x A rcs).apply s) ∧ (txCreate x A rcs).apply s .head = s .head := by
  have h : ∀ k, (∀ x', k ≠ .att x') → (∀ x', k ≠ .ast x') → (∀ o, k ≠ .rc o) →
      (txCreate x A rcs).apply s k = s k := by
    intro k h1 h2 h3
    unfold Txn.apply; split
    · apply update_not_mem
      intro v hv
      simp only [txCreate, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq,
        List.mem_map] at hv
      rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨⟨o, c⟩, -, he⟩
      · exact h1 x rfl
      · exact h2 x rfl
      · exact h3 o he.1.symm
    · rfl
  exact ⟨⟨fun v => h _ (by simp) (by simp) (by simp), fun z => h _ (by simp) (by simp) (by simp),
    fun o => h _ (by simp) (by simp) (by simp)⟩, h _ (by simp) (by simp) (by simp)⟩

/-- E-T12: conditional recovery, as a possibility. -/
theorem e_T12 (KP : KParams Sid Auth) (B Q : Nat) (cacheOK : Store Sid Auth WId UId → Prop)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) (evOK : PRes Sid Auth → Ev → Prop) :
    E_T12 KP C W U B Q cacheOK adm evOK := by
  intro hC hCC hVC d k a u wk b η hR hSV hdec hhead hlive ⟨obs, y, hy, hidle, hgood⟩
  -- the Engine is up, restarting it if it crashed
  obtain ⟨d0, h0, hs0, hy0, hE0⟩ : ∃ d0, (System.machine (runtime C W U)).Steps d d0 ∧ d0.s = d.s ∧
      d0.p (.worker wk) = some y ∧ d0.p .engine ≠ none := by
    cases he : d.p .engine with
    | some xe => exact ⟨d, .refl _, rfl, hy, by rw [he]; exact fun h => by cases h⟩
    | none =>
      have hr : Step (runtime C W U) d _ := .restart (i := .engine) he
      refine ⟨_, .single hr, rfl, ?_, by simp [upd_same]⟩
      show upd d.p .engine (some (((runtime C W U).P .engine).init (d.inc .engine + 1))) (.worker wk) = some y
      rw [upd_ne _ _ (show Mid.worker wk ≠ .engine by simp)]; exact hy
  have hR0 := hR.steps h0
  rw [← hs0] at hSV hdec hhead
  -- dispatch
  obtain ⟨d₁, D, x, h₁, hD, happ, hs₁, hp₁, hE₁⟩ :=
    dispatch_run C W U KP cacheOK Q hCC d0 k a u wk hR0 hSV hdec hlive hE0
  rw [hs0] at hD
  obtain ⟨r, ev, rp, k', hans, hst, hcov, hcre, hev, hB, hrep, hco⟩ := hgood D hD
  rw [← hs0] at hD hst hrep
  obtain ⟨hja, -, hobj⟩ :=
    hC.ctx (· = d0.s) a _ D (hist_one hSV) (readFrom_runQ (C.ctxQ a) d0.s Q) hD
  let A : AttRec Sid Auth WId := ⟨D.job, wk, D.ctx, D.objs⟩
  obtain ⟨hv₁, hdec₁⟩ := valid_create KP.model cacheOK hC.frame hSV x A _ (hobj d0.s rfl) happ
  obtain ⟨hkeep, hhd⟩ := create_keep (s := d0.s) x A (D.objs.map fun o => (o, cnt (d0.s (.rc o))))
  obtain ⟨hatt, hast⟩ := create_att happ
  rw [← hs₁] at hv₁ hdec₁ hkeep hhd hatt hast
  -- the attempt's Worker answers and the commit applies (E-T5)
  obtain ⟨d₂, h₂, k'', hdec'', hco''⟩ := e_T5 C W U KP B Q cacheOK evOK hVC d₁ k x A b η r rp k' ev
    (hR0.steps h₁) hv₁ (by rw [hdec₁, hdec]) (by rw [hhd]; exact hhead) hatt hast
    (by show StampOK _ _ _ D.job.1 D.job.2; rw [hja, stampOK_congr KP.model hkeep]; exact hst)
    hcov (by rw [hcre]; exact hja.symm) hev hB
    (by show r.mapH (resolve d₁.s) = rp; rw [resolve_kcongr hkeep]; exact hrep) hco
    ⟨obs, y, hans, by rw [hp₁ _ (by simp)]; exact hy0, hidle⟩ hE₁
  refine ⟨d₂, h0.trans (h₁.trans h₂), k'', hdec'', ?_⟩
  cases hco'' with
  | @mk _ _ w γ =>
    refine ⟨⟨k.gen, inst KP.model k rp, w, γ⟩, by simp, ?_⟩
    show (inst KP.model k rp).cre = a
    rw [← hcre]; rfl

end System

end Entelia.Engine
