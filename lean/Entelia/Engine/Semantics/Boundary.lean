/-
  Entelia Engine — abstract semantics: input preservation and the boundary
  Source: `spec/engine.md` E6.1, E6.2, E10.5 (A-T7, A-Users), E10.8 (S5, S7).

  - **A-T7, input preservation** (`a_T7`): every step of a run leaves the Kernel state, restores
    it, or commits; and a commit removes exactly its selection: an endpoint its witness does not
    name keeps its payload, and on an endpoint it reads once, `read p u v`, it finds `u + v` and
    leaves `u`. Rows that arrived while the computation ran stay. This is the Kernel's E-T11
    (`commit_payload`, `commit_read`) applied to the Kernel steps of A-T2.
  - **Associations** (`assoc_adm_trace`, `assoc_once`): every association in the Store was
    admitted by the policy for its User (`admit`), and a connection key, once written, holds
    that association or its tombstone forever.
  - **A-Users, User isolation** (`a_Users_iso`): a commit for a connection that applies was
    built by `chk`, on the current Kernel state, on a proposal of `ω` for that connection's
    stored association; the connection is the sending User's, the association was admitted for
    that User, and its allocation is current in that state (`allocOK`, sound by `AllocSound`).
    With `BoundarySafe` the proposal is for the association (`ForAssoc`): every endpoint and
    channel it names, its kind's included, is the association's, and unless the association
    carries operator decisions it is a plain ordinary commit. No other User is ever admitted to
    that endpoint. Restores and closes apply only on a connection of the requesting User,
    restores only on an operator connection (`restore_auth`, `close_auth`).
  - **A-Users, output isolation** (`a_Users_out`): every `Deliver(κ, seq, b)` in flight to User
    `l` is, with `OutSound`, an entry of the outbox view of the endpoint of an association of `l`
    on `κ`, at a Kernel state of the run in which the association's allocation is current,
    admitted for `l`.
  - **No attempt for `ω`** (`no_omega_att`): no draft exists for `ω`, so every attempt in every
    state of a run is for another executor; no Worker is ever dispatched as `ω`.
-/

import Entelia.Engine.Semantics.Atomic
import Entelia.Engine.Input

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-! ## Store helpers -/

theorem update_cases {Key Val : Type} [DecidableEq Key] (s : Key → Option Val) (k : Key) :
    ∀ Wr : List (Key × Option Val), update s Wr k = s k ∨ ∃ v, (k, v) ∈ Wr ∧ update s Wr k = v
  | [] => .inl rfl
  | (k', v') :: Wr => by
    simp only [update]
    by_cases hk : k = k'
    · subst hk; exact .inr ⟨v', List.mem_cons_self .., by simp⟩
    · simp only [hk, ite_false]
      rcases update_cases s k Wr with h | ⟨v, hv, h⟩
      · exact .inl h
      · exact .inr ⟨v, List.mem_cons_of_mem _ hv, h⟩

/-- A key keeps its value, or the transaction applied and wrote it. -/
theorem apply_cases {Key Val : Type} [DecidableEq Key] (T : Txn Key Val) (s : Key → Option Val)
    (k : Key) : T.apply s k = s k ∨ (T.applies s = true ∧ ∃ v, (k, v) ∈ T.W ∧ T.apply s k = v) := by
  unfold Txn.apply
  cases ha : T.applies s
  · exact .inl rfl
  · rcases update_cases s k T.W with h | h
    · exact .inl (by simpa using h)
    · exact .inr ⟨rfl, by simpa using h⟩

theorem assocOf_some {w : Option (Val Sid Auth WId UId)} {A : LAssoc UId} (h : assocOf w = some A) :
    w = some (.assoc A) := by
  unfold assocOf at h; split at h
  · cases h; rfl
  · cases h

theorem kstOf_some {w : Option (Val Sid Auth WId UId)} {k : KSt Sid Auth} (h : kstOf w = some k) :
    w = some (.kst k) := by
  unfold kstOf at h; split at h
  · cases h; rfl
  · cases h

local notation "St" => AStore Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)

/-! ## A connection key, once written, keeps its association -/

/-- The key holds association `A` or its tombstone. -/
def AssocFrom (A : LAssoc UId) (v : Option (Val Sid Auth WId UId)) : Prop :=
  v = some (.assoc A) ∨ v = some .closed

theorem assoc_keep {T : TX} (hT : Built T) {s : St} {κ : Id} {A : LAssoc UId}
    (h : AssocFrom A (s (.assoc κ))) : AssocFrom A (T.apply s (.assoc κ)) := by
  rcases apply_cases T s (.assoc κ) with he | ⟨ha, v, hv, he⟩
  · rw [he]; exact h
  · rw [he]
    cases hT with
    | assoc κ' A' =>
      simp only [txAssoc, List.mem_singleton, Prod.mk.injEq, Key.assoc.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      simp only [Txn.applies, txAssoc, decide_eq_true_eq, restrict_mem (List.mem_singleton_self _)] at ha
      rcases h with h | h <;> rw [h] at ha <;> cases ha
    | close κ' l =>
      simp only [txClose, List.mem_singleton, Prod.mk.injEq] at hv
      exact .inr hv.2
    | commit o τ k' =>
      cases o <;> simp [txCommit, originW] at hv
    | _ => simp [readTx, txCreate, txFail, txRestore] at hv

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- A connection key, once written, holds that association or its tombstone in every later
    state of the run. -/
theorem assoc_trace : ∀ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)),
    Trace (runtime C W U) (d :: tr) → ∀ d₁ ∈ d :: tr, ∀ κ (A : LAssoc UId),
    AssocFrom A (d₁.s (.assoc κ)) → AssocFrom A (d.s (.assoc κ))
  | [], d, _, d₁, hd₁, κ, A, hv => by
    simp only [List.mem_singleton] at hd₁; subst hd₁; exact hv
  | d₂ :: tr, d, h, d₁, hd₁, κ, A, hv => by
    have hprev : AssocFrom A (d₂.s (.assoc κ)) ∨ d₁ = d := by
      simp only [List.mem_cons] at hd₁
      rcases hd₁ with rfl | hd₁
      · exact .inr rfl
      · exact .inl (assoc_trace tr d₂ h.2 d₁ (by simpa using hd₁) κ A hv)
    rcases hprev with hp | rfl
    · rcases built_change C W U h.2 h.1 with he | ⟨T, hT, he⟩
      · rw [he]; exact hp
      · rw [he]; exact assoc_keep hT hp
    · exact hv

/-- Associations are written once: two states of a run that hold an association on `κ` hold
    the same one. -/
theorem assoc_once {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) {κ : Id} {A A' : LAssoc UId} {d₁ : SysState (runtime C W U)}
    (hd₁ : d₁ ∈ d :: tr) (h₁ : d₁.s (.assoc κ) = some (.assoc A))
    (h : d.s (.assoc κ) = some (.assoc A')) : A' = A := by
  rcases assoc_trace C W U tr d htr d₁ hd₁ κ A (.inl h₁) with h' | h' <;> rw [h] at h'
  · cases h'; rfl
  · cases h'

/-! ## Associations were admitted -/

/-- Every association in Store `s` was admitted by the policy for its User. -/
def AssocAdm (s : St) : Prop :=
  ∀ κ (A : LAssoc UId), s (.assoc κ) = some (.assoc A) → ∃ cred, C.admit A.user cred = some (A.p, A.χ, A.operator)

/-- Every step of a run leaves the Store unchanged or applies a request of the Engine, with its
    provenance. -/
theorem tp_change {tr : List (SysState (runtime C W U))} {d d' : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) (hst : Step (runtime C W U) d d') :
    d'.s = d.s ∨ ∃ T, TP C W U (d :: tr) T ∧ d'.s = T.apply d.s := by
  rcases store_change hst with h | ⟨i, t, T, n₁, n₂, hnet, ha, h⟩
  · exact .inl h
  · have hi : i = .engine := ha
    subst hi
    exact .inr ⟨T, (VJ.trace C W U tr d htr).2.1 ⟨.mach .engine, .store, .req t T⟩ (by rw [hnet]; simp) rfl, h⟩

theorem assocAdm_keep {tr : List (SysState (runtime C W U))} {T : TX} (hT : TP C W U tr T) {s : St}
    (h : AssocAdm C s) : AssocAdm C (T.apply s) := by
  intro κ A hv
  rcases apply_cases T s (.assoc κ) with he | ⟨-, v, hm, he⟩
  · rw [he] at hv; exact h κ A hv
  · rw [he] at hv; subst hv
    cases hT with
    | assoc hadm =>
      simp only [txAssoc, List.mem_singleton, Prod.mk.injEq, Option.some.injEq, Val.assoc.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      exact ⟨_, hadm⟩
    | commit =>
      simp only [txCommit, originW, tokVal, List.cons_append, List.nil_append, List.mem_cons,
        Prod.mk.injEq, reduceCtorEq, false_and, false_or] at hm
      split at hm <;> simp at hm
    | _ => simp [readTx, txCreate, txFail, txClose, txRestore, tokVal] at hm

/-- Every association in every state of a run was admitted by the policy for its User. -/
theorem assoc_adm_trace : ∀ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)),
    Trace (runtime C W U) (d :: tr) → AssocAdm C d.s
  | [], d, h => by
    simp only [Trace] at h; subst h
    intro κ A hv; simp [SysState.init, runtime, genesis] at hv
  | d₁ :: tr, d, h => by
    rcases tp_change C W U h.2 h.1 with he | ⟨T, hT, he⟩
    · rw [he]; exact assoc_adm_trace tr d₁ h.2
    · rw [he]; exact assocAdm_keep C W U hT (assoc_adm_trace tr d₁ h.2)

theorem assoc_adm_mem {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) {d₁ : SysState (runtime C W U)} (hd₁ : d₁ ∈ d :: tr) :
    AssocAdm C d₁.s := by
  induction tr generalizing d with
  | nil =>
    simp only [List.mem_singleton] at hd₁; subst hd₁; exact assoc_adm_trace C W U [] d₁ htr
  | cons d₂ tr ih =>
    simp only [List.mem_cons] at hd₁
    rcases hd₁ with rfl | hd₁
    · exact assoc_adm_trace C W U _ _ htr
    · exact ih htr.2 (by simpa using hd₁)

/-! ## No attempt for `ω`

The boundary is not a Worker job: no draft exists for `ω`, so the Engine creates no attempt for it
and dispatches no Worker as `ω`. -/

/-- Every attempt stored names a job of an executor other than `ω`. -/
def NoOmegaAtt (s : St) : Prop :=
  ∀ x (A : LAtt Sid Auth WId), s (.att x) = some (.att A) → A.job.1 ≠ .omega

theorem noOmegaAtt_keep {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {adm}
    (hC : Contracts K C adm) {tr : List (SysState (runtime C W U))} {T : TX} (hT : TP C W U tr T)
    {s : St} (h : NoOmegaAtt s) : NoOmegaAtt (T.apply s) := by
  intro x A hv
  rcases apply_cases T s (.att x) with he | ⟨-, v, hm, he⟩
  · rw [he] at hv; exact h x A hv
  · rw [he] at hv; subst hv
    cases hT with
    | @create _ _ _ _ a D _ _ hD =>
      simp only [txCreate, List.mem_cons, Prod.mk.injEq, Option.some.injEq,
        Val.att.injEq, reduceCtorEq, and_false, or_false, List.not_mem_nil] at hm
      obtain ⟨-, rfl⟩ := hm
      have hj : D.job.1 = a := (hC.ctx _ _ _ hD).1
      intro ho
      rw [hj] at ho; subst ho
      rw [hC.boundary.2.2.2] at hD; cases hD
    | commit =>
      simp only [txCommit, originW, tokVal, List.cons_append, List.nil_append, List.mem_cons,
        Prod.mk.injEq, reduceCtorEq, false_and, false_or] at hm
      split at hm <;> simp at hm
    | _ => simp [readTx, txAssoc, txFail, txClose, txRestore, tokVal] at hm

/-- No attempt for `ω`: in every state of a run, every stored attempt is for an executor other
    than `ω`. -/
theorem no_omega_att {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {adm}
    (hC : Contracts K C adm) : ∀ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)),
    Trace (runtime C W U) (d :: tr) → NoOmegaAtt d.s
  | [], d, h => by
    simp only [Trace] at h; subst h
    intro x A hv; simp [SysState.init, runtime, genesis] at hv
  | d₁ :: tr, d, h => by
    rcases tp_change C W U h.2 h.1 with he | ⟨T, hT, he⟩
    · rw [he]; exact no_omega_att hC tr d₁ h.2
    · rw [he]; exact noOmegaAtt_keep C W U hC hT (no_omega_att hC tr d₁ h.2)

/-! ## A-T7: input preservation -/

/-- A-T7: every step of a run leaves the Kernel state, restores it, or commits; a commit leaves
    the payload of every endpoint its witness does not name, and on an endpoint it reads once,
    `read p u v`, finds `u + v` and leaves exactly `u`. -/
theorem a_T7 {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {adm} (hC : Contracts K C adm)
    {tr} {d d' : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d' :: d :: tr)) (hA : Admitted C W U adm (d' :: d :: tr)) :
    ∃ k k', cur d.s = some k ∧ cur d'.s = some k' ∧
      (k' = k ∨ Restore K k k' ∨
       (Commit K k k' ∧ ∀ rec ∈ k'.J.drop k.J.length,
         (∀ (p : Ref Id) v, p.chan ∉ rec.w.flatMap TStep.chans → (Payload k.M p v ↔ Payload k'.M p v)) ∧
         ∀ w₁ w₂ (p : Ref Id) u v, rec.w = w₁ ++ TStep.read p u v :: w₂ →
           p.chan ∉ (w₁ ++ w₂).flatMap TStep.chans → Payload k.M p (u + v) ∧ Payload k'.M p u)) := by
  obtain ⟨k, k', hk, hk', h⟩ := a_T2 hC htr hA
  refine ⟨k, k', hk, hk', ?_⟩
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inr ⟨h, fun rec hrec =>
      ⟨Entelia.Engine.commit_payload h rec hrec, Entelia.Engine.commit_read h rec hrec⟩⟩)
  · exact .inr (.inl h)

/-! ## A-Users: User isolation -/

/-- The provenance of a commit request for a connection: a proposal of `ω` for an association
    read in the run, checked by `chk` on a Kernel state and token read in the run, at which the
    association's allocation was current. -/
theorem TP.commit_user {tr : List (SysState (runtime C W U))} {l : UId} {κ : Id} {A : LAssoc UId}
    {seq : Nat} {input : Bool} {τ : Nat × Nat} {k' : KSt Sid Auth}
    (h : TP C W U tr (txCommit (.user l κ A seq input) τ k')) :
    ∃ (A₀ : LAssoc UId) (seq₀ : Nat) (r : LRes Sid Auth) (ev : Ev) (ρ ρ' : St) (kr : KSt Sid Auth),
      RunRead C W U tr ρ ∧ kstOf (ρ .kst) = some kr ∧ tokOf (ρ .head) = some τ ∧
      C.chk kr none r ev = some k' ∧ C.allocOK kr A₀.p A₀.χ = true ∧
      RunRead C W U tr ρ' ∧ assocOf (ρ' (.assoc κ)) = some A₀ ∧
      ((∃ b, r = C.omegaIn A₀ seq₀ b) ∨ r = C.omegaAck A₀ seq₀) := by
  generalize hT : txCommit (Sid := Sid) (Auth := Auth) (WId := WId) (.user l κ A seq input) τ k' = T at h
  cases h with
  | commit hρ hk hτ hok _hal hc ho =>
    rename_i o τ₀ k₀ ρ kr r ev
    cases o with
    | worker x₀ k₁ =>
      have := congrArg (fun T => T.W.length) hT; simp [txCommit, originW] at this
    | user l₀ κ₀ A₀ seq₀ input₀ =>
      have hR := congrArg Txn.R hT
      have hW := congrArg Txn.W hT
      simp only [txCommit, originKeys, originW, List.cons_append, List.nil_append, List.cons.injEq,
        Key.assoc.injEq, List.append_nil, Prod.mk.injEq, Option.some.injEq, Val.kst.injEq,
        true_and] at hR hW
      obtain ⟨rfl, -⟩ := hR
      obtain ⟨rfl, -⟩ := hW
      -- the condition tells the token apart
      let ρ₀ : AStore Sid Auth WId UId := fun key =>
        if key = .head then some (tokVal τ₀) else if key = .assoc κ then some (.assoc A₀)
        else none
      have hc₀ := congrArg (fun T => T.cond (restrict ρ₀ T.R)) hT
      obtain ⟨⟨ρ', hρ', ha'⟩, hl₀, hr⟩ := ho
      simp [txCommit, headIs, originOK, originKeys, assocIs, ρ₀, restrict, tokOf, assocOf, tokVal,
        hl₀] at hc₀
      obtain ⟨h1, -⟩ := hc₀
      subst h1
      refine ⟨A₀, seq₀, r, ev, ρ, ρ', kr, hρ, hk, hτ, by simpa [originAtt] using hc,
        by simpa [allocCur] using _hal, hρ', ha', ?_⟩
      cases input₀
      · exact .inr (by simpa using hr)
      · exact .inl (by simpa using hr)
  | read ks => have := congrArg (fun T => T.W.length) hT; simp [txCommit, readTx, originW] at this
  | create => have := congrArg (fun T => T.R.length) hT; simp [txCommit, txCreate, originKeys] at this
  | fail => have := congrArg (fun T => T.W.length) hT; simp [txCommit, txFail, originW] at this
  | assoc => have := congrArg (fun T => T.W.length) hT; simp [txCommit, txAssoc, originW] at this
  | close => have := congrArg (fun T => T.W.length) hT; simp [txCommit, txClose, originW] at this
  | restore =>
    -- same keys; the conditions differ on a Store with a non-operator connection of `l`
    rename_i τ₀ k₀ κ₀ l₀ _ _ _ _ _ _ _
    have hR := congrArg Txn.R hT
    simp only [txCommit, txRestore, originKeys, List.cons_append, List.nil_append, List.cons.injEq,
      Key.assoc.injEq, true_and, and_true] at hR
    subst hR
    let ρ₀ : AStore Sid Auth WId UId := fun key =>
      if key = .head then some (tokVal τ) else if key = .assoc κ then some (.assoc ⟨l, A.p, A.χ, false⟩)
      else none
    have hc := congrArg (fun T => T.cond (restrict ρ₀ T.R)) hT
    simp [txCommit, txRestore, headIs, originOK, originKeys, assocIs, ρ₀, restrict, tokOf,
      assocOf, tokVal] at hc

/-- A-Users, User isolation: a commit request for connection `κ` of User `l` that applies is a
    `chk`, on the current Kernel state, of a proposal of `ω` for the association stored on `κ`,
    which is `l`'s and was admitted for `l`, and whose allocation is current in that state. With
    `BoundarySafe` the proposal is for that association (`ForAssoc`): every endpoint and channel
    it names, its kind's included, is the association's, and unless the association carries
    operator decisions it is a plain ordinary commit. No other User is ever admitted to the
    association's endpoint. -/
theorem a_Users_iso {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {adm} (hC : Contracts K C adm)
    {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) (hAd : Admitted C W U adm (d :: tr))
    {t : RTag} {l : UId} {κ : Id} {A : LAssoc UId}
    {seq : Nat} {input : Bool} {τ : Nat × Nat} {k' : KSt Sid Auth}
    (hp : (⟨.mach .engine, .store, .req t (txCommit (.user l κ A seq input) τ k')⟩ : Packet _ _ _ _ _) ∈ d.n)
    (ha : (txCommit (.user l κ A seq input) τ k').applies d.s = true) :
    ∃ (A₀ : LAssoc UId) (r : LRes Sid Auth) (ev : Ev) (kr : KSt Sid Auth) (cred : Blob),
      d.s (.assoc κ) = some (.assoc A₀) ∧ A₀.user = l ∧
      C.admit l cred = some (A₀.p, A₀.χ, A₀.operator) ∧
      cur d.s = some kr ∧ C.chk kr none r ev = some k' ∧ ChanAlloc kr.J A₀.χ A₀.p.chan ∧
      ForAssoc A₀ r ∧
      ∀ l' cred' χ' op', C.admit l' cred' = some (A₀.p, χ', op') → l' = l := by
  have hv := (VJ.trace C W U tr d htr).2.1 _ hp rfl
  obtain ⟨A₀, seq₀, r, ev, ρ, ρ', kr, hρ, hk, hτ, hc, hal, ⟨d₂, hd₂, hag'⟩, ha', hr⟩ :=
    TP.commit_user C W U hv
  -- the association read is stored now
  have h₂ : d₂.s (.assoc κ) = some (.assoc A₀) := by
    have h0 := assocOf_some ha'
    rw [← hag' _ (by rw [h0]; exact fun h => by cases h), h0]
  simp only [Txn.applies, txCommit, originKeys, originOK, List.cons_append, List.nil_append,
    Bool.and_eq_true] at ha
  obtain ⟨hhead, hcond⟩ := ha
  simp only [assocIs, decide_eq_true_eq, restrict_mem (by simp : Key.assoc κ ∈ [Key.kst, .head, .assoc κ])] at hcond
  obtain ⟨A₁, hA₁, hl⟩ : ∃ A₁, assocOf (d.s (.assoc κ)) = some A₁ ∧ A₁.user = l := by
    cases h : assocOf (d.s (.assoc κ)) with
    | none => rw [h] at hcond; cases hcond
    | some A₁ => rw [h] at hcond; exact ⟨A₁, rfl, Option.some.inj hcond⟩
  have hs := assocOf_some hA₁
  have he := assoc_once C W U htr hd₂ h₂ hs
  subst he
  obtain ⟨cred, hcred⟩ := assoc_adm_trace C W U tr d htr κ _ hs
  rw [hl] at hcred
  -- the state read is the current one: the head is as read
  have hh : d.s .head = some (tokVal τ) := headIs_eq (by simp) hhead
  have hkk := read_is_cur C W U (RJ.trace hC tr d htr hAd) hρ hk hτ hh
  have hB := hC.boundary
  have hrB : ForAssoc A₁ r := by
    rcases hr with ⟨b, rfl⟩ | rfl
    · exact hB.1 A₁ seq₀ b
    · exact hB.2.1 A₁ seq₀
  exact ⟨A₁, r, ev, kr, cred, hs, hl, hcred, by simp [cur, hkk, kstOf], hc, hC.alloc kr _ _ hal,
    hrB, fun l' cred' χ' op' h' => hB.2.2.1 l' l cred' cred _ _ χ' _ op' _ h' hcred rfl⟩

/-- A restore that applies is on a connection of the requesting User, and an operator one. -/
theorem restore_auth {s : St} {τ : Nat × Nat} {k' : KSt Sid Auth} {κ : Id} {l : UId}
    (h : (txRestore τ k' κ l).applies s = true) :
    ∃ A : LAssoc UId, s (.assoc κ) = some (.assoc A) ∧ A.user = l ∧ A.operator = true := by
  simp only [Txn.applies, txRestore, Bool.and_eq_true, assocIs, decide_eq_true_eq,
    restrict_mem (by simp : Key.assoc κ ∈ [Key.kst, .head, .assoc κ])] at h
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  cases hA : assocOf (s (.assoc κ)) with
  | none => rw [hA] at h1; cases h1
  | some A =>
    rw [hA] at h1 h2
    exact ⟨A, assocOf_some hA, Option.some.inj h1, Option.some.inj h2⟩

/-- A close that applies is on a connection of the requesting User. -/
theorem close_auth {s : St} {κ : Id} {l : UId} (h : (txClose (Sid := Sid) (Auth := Auth) (WId := WId) κ l).applies s = true) :
    ∃ A : LAssoc UId, s (.assoc κ) = some (.assoc A) ∧ A.user = l := by
  simp only [Txn.applies, txClose, assocIs, decide_eq_true_eq,
    restrict_mem (List.mem_singleton_self (Key.assoc κ))] at h
  cases hA : assocOf (s (.assoc κ)) with
  | none => rw [hA] at h; cases h
  | some A => rw [hA] at h; exact ⟨A, assocOf_some hA, Option.some.inj h⟩

/-! ## A-Users: output isolation -/

/-- A-Users, output isolation: every `Deliver(κ, seq, b)` in flight to User `l` is an entry of
    the outbox view of the endpoint of an association of `l` on `κ`, at a Kernel state of the
    run; that association was admitted for `l`, and no other User is admitted to its
    endpoint. -/
theorem a_Users_out {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat} {adm} (hC : Contracts K C adm)
    (view : KSt Sid Auth → Ref Id → List (Nat × Blob)) (hO : OutSound C view)
    {tr : List (SysState (runtime C W U))} {d : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) {l : UId} {κ : Id} {seq : Nat} {b : Blob}
    (hp : (⟨.mach .engine, .mach (.user l), .msg (.deliver κ seq b)⟩ : Packet _ _ _ _ _) ∈ d.n) :
    ∃ d₁ ∈ d :: tr, ∃ (A : LAssoc UId) (kk : KSt Sid Auth) (cred : Blob),
      d₁.s (.assoc κ) = some (.assoc A) ∧ A.user = l ∧ d₁.s .kst = some (.kst kk) ∧
      ChanAlloc kk.J A.χ A.p.chan ∧ (seq, b) ∈ view kk A.p ∧
      C.admit l cred = some (A.p, A.χ, A.operator) ∧
      ∀ l' cred' χ' op', C.admit l' cred' = some (A.p, χ', op') → l' = l := by
  obtain ⟨ρ, ⟨d₁, hd₁, hag⟩, A, kk, hA, hl, hk, hal, hm⟩ := (VJ.trace C W U tr d htr).2.1 _ hp rfl
  have hA₁ : d₁.s (.assoc κ) = some (.assoc A) := by
    have h0 := assocOf_some hA
    rw [← hag _ (by rw [h0]; exact fun h => by cases h), h0]
  have hk₁ : d₁.s .kst = some (.kst kk) := by
    have h0 := kstOf_some hk
    rw [← hag _ (by rw [h0]; exact fun h => by cases h), h0]
  obtain ⟨cred, hcred⟩ := assoc_adm_mem C W U htr hd₁ κ A hA₁
  rw [hl] at hcred
  exact ⟨d₁, hd₁, A, kk, cred, hA₁, hl, hk₁, hC.alloc kk _ _ hal, hO kk A.p _ hm, hcred,
    fun l' cred' χ' op' h' => hC.boundary.2.2.1 l' l cred' cred _ _ χ' _ op' _ h' hcred rfl⟩

end System

end Entelia.Engine.Semantics
