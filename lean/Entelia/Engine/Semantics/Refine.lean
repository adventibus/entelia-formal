/-
  Entelia Engine — abstract semantics: Kernel refinement (A-T2) and restore (A-T9, safety)
  Source: `spec/engine.md` E10.5, E10.8 (S3).

  - The Store always holds a Kernel state and its token (`HeadOK`, kept by every built
    transaction).
  - Along a run, the Kernel state changes only by Kernel steps, and every Kernel step raises the
    token (`tok_step`). So the token never decreases, and two states of a run with the same
    token hold the same Kernel state (`RJ`, proved with the refinement itself by induction).
  - A commit applies only while the head holds the token it read. The token determines the
    Kernel state, so the commit applies to exactly the state `chk` checked, and `ChkSound` makes
    it one Kernel commit of that state. A restore likewise is one Kernel restore, to the
    requested prefix (`RestoreSound`).
  So every step of a run projects to no Kernel step or to one (`a_T2`), and with K-A1 every
  state of a run holds a valid Kernel state (`a_T2_valid`). Admission (`Admitted`) is needed for
  the trusted mode only; in the checked modes it holds trivially (`admitted_checked`).
-/

import Entelia.Engine.Semantics.Safety
import Entelia.Kernel.Preserve

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => AStore Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)
local notation "KM" => KernelModel Id Id (Bag Sid Auth) Sid Auth Nat

/-! ## Tokens -/

def TokLe (τ τ' : Nat × Nat) : Prop := τ = τ' ∨ TokLt τ τ'

theorem TokLt.irrefl {τ : Nat × Nat} (h : TokLt τ τ) : False := by
  rcases h with h | ⟨-, h⟩ <;> omega

theorem TokLe.lt_trans {a b c : Nat × Nat} (h₁ : TokLe a b) (h₂ : TokLt b c) : TokLt a c := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · unfold TokLt at *
    rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega, by omega⟩

/-! ## The Store holds a Kernel state and its token -/

/-- The current Kernel state. -/
def cur (s : St) : Option (KSt Sid Auth) := kstOf (s .kst)

/-- The Store holds a Kernel state and its token. -/
def HeadOK (s : St) : Prop := ∃ k, s .kst = some (.kst k) ∧ s .head = some (tokVal (tok k))

theorem frame_kh {T : TX} {s : St} (h : ∀ w, (Key.kst, w) ∉ T.W ∧ (Key.head, w) ∉ T.W) :
    T.apply s .kst = s .kst ∧ T.apply s .head = s .head :=
  ⟨Txn.apply_frame T s (fun w => (h w).1), Txn.apply_frame T s (fun w => (h w).2)⟩

/-- A transaction that writes neither the Kernel state nor the head. -/
def KFrame (T : TX) : Prop := ∀ w, (Key.kst, w) ∉ T.W ∧ (Key.head, w) ∉ T.W

theorem kframe_read (ks) : KFrame (readTx (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) ks) := by
  intro w; simp [readTx]
theorem kframe_create (x) (A : LAtt Sid Auth WId) : KFrame (txCreate (UId := UId) x A) := by
  intro w; simp [txCreate]
theorem kframe_fail (x) (k : WId) : KFrame (txFail (Sid := Sid) (Auth := Auth) (UId := UId) x k) := by
  intro w; simp [txFail]
theorem kframe_assoc (κ) (A : LAssoc UId) : KFrame (txAssoc (Sid := Sid) (Auth := Auth) (WId := WId) κ A) := by
  intro w; simp [txAssoc]
theorem kframe_close (κ) (l : UId) : KFrame (txClose (Sid := Sid) (Auth := Auth) (WId := WId) κ l) := by
  intro w; simp [txClose]

theorem commit_apply {o : Origin WId UId} {τ} {k' : KSt Sid Auth} {s : St}
    (ha : (txCommit o τ k').applies s = true) :
    (txCommit o τ k').apply s .kst = some (.kst k') ∧
    (txCommit o τ k').apply s .head = some (tokVal (tok k')) := by
  unfold Txn.apply; rw [ha]; simp [txCommit, update]

theorem restore_apply {τ} {k' : KSt Sid Auth} {κ} {l : UId} {s : St}
    (ha : (txRestore (WId := WId) τ k' κ l).applies s = true) :
    (txRestore τ k' κ l).apply s .kst = some (.kst k') ∧
    (txRestore τ k' κ l).apply s .head = some (tokVal (tok k')) := by
  unfold Txn.apply; rw [ha]; simp [txRestore, update]

theorem notapplied {T : TX} {s : St} (ha : T.applies s = false) : T.apply s = s := by
  simp [Txn.apply, ha]

theorem headOK_built {T : TX} (hT : Built T) {s : St} (h : HeadOK s) : HeadOK (T.apply s) := by
  cases ha : T.applies s
  · rw [notapplied ha]; exact h
  · cases hT with
    | commit o τ k' => exact ⟨k', commit_apply ha⟩
    | restore τ k' κ l => exact ⟨k', restore_apply ha⟩
    | read ks => obtain ⟨k, h1, h2⟩ := h; have := frame_kh (s := s) (kframe_read ks); exact ⟨k, this.1 ▸ h1, this.2 ▸ h2⟩
    | create x A => obtain ⟨k, h1, h2⟩ := h; have := frame_kh (s := s) (kframe_create x A); exact ⟨k, this.1 ▸ h1, this.2 ▸ h2⟩
    | fail x k => obtain ⟨k₀, h1, h2⟩ := h; have := frame_kh (s := s) (kframe_fail x k); exact ⟨k₀, this.1 ▸ h1, this.2 ▸ h2⟩
    | assoc κ A => obtain ⟨k, h1, h2⟩ := h; have := frame_kh (s := s) (kframe_assoc κ A); exact ⟨k, this.1 ▸ h1, this.2 ▸ h2⟩
    | close κ l => obtain ⟨k, h1, h2⟩ := h; have := frame_kh (s := s) (kframe_close κ l); exact ⟨k, this.1 ▸ h1, this.2 ▸ h2⟩

theorem headIs_eq {s : St} {R : List Key} (hR : Key.head ∈ R) {τ}
    (h : headIs (restrict s R) τ = true) : s .head = some (tokVal τ) := by
  simp only [headIs, decide_eq_true_eq, restrict_mem hR] at h
  unfold tokOf at h
  split at h
  · rename_i n η hv; cases h; rw [hv]; rfl
  · cases h

/-- A token read from a state where the Store holds `k` and its token is `tok k`. -/
theorem read_tok {s ρ : St} (hs : HeadOK s) (hag : ∀ key, ρ key ≠ none → ρ key = s key)
    {kr : KSt Sid Auth} {τ} (hk : kstOf (ρ .kst) = some kr) (hτ : tokOf (ρ .head) = some τ) :
    s .kst = some (.kst kr) ∧ τ = tok kr := by
  obtain ⟨k, h1, h2⟩ := hs
  have hρk : ρ .kst = some (.kst kr) := by unfold kstOf at hk; split at hk <;> simp_all
  have hρh : ρ .head = some (.tok τ.1 τ.2) := by
    unfold tokOf at hτ
    split at hτ
    · rename_i n η hv; cases hτ; exact hv
    · cases hτ
  rw [hag _ (by simp [hρk]), h1] at hρk
  rw [hag _ (by simp [hρh]), h2] at hρh
  cases hρk
  simp only [tokVal, Option.some.injEq, Val.tok.injEq] at hρh
  exact ⟨h1, Prod.ext hρh.1.symm hρh.2.symm⟩

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-! ## Admission -/

/-- Every result a Worker sent in the run is admitted for the attempt as any state of the run
    stores it. Trivial in the checked modes. -/
def Admitted (adm : LCtx Sid Auth → LRes Sid Auth → Ev → Prop)
    (tr : List (SysState (runtime C W U))) : Prop :=
  ∀ d₁ ∈ tr, ∀ k x r ev (A : LAtt Sid Auth WId), Sent C W U tr k x r ev →
    d₁.s (.att x) = some (.att A) → adm A.ctx r ev

theorem admitted_checked (tr : List (SysState (runtime C W U))) :
    Admitted C W U (fun _ _ _ => True) tr := fun _ _ _ _ _ _ _ _ _ => trivial

theorem Admitted.tail {adm} {d : SysState (runtime C W U)} {tr} (h : Admitted C W U adm (d :: tr)) :
    Admitted C W U adm tr :=
  fun d₁ hd₁ k x r ev A hs hA => h d₁ (List.mem_cons_of_mem _ hd₁) k x r ev A hs.mono hA

/-! ## The refinement invariant -/

/-- Along run `tr` ending at `d`: every state holds a Kernel state and its token; no state of
    the run has a larger token than `d`, and a state with `d`'s token holds `d`'s Kernel
    state. -/
def RJ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)) : Prop :=
  (∀ d₁ ∈ tr, HeadOK d₁.s) ∧
  ∀ d₁ ∈ tr, ∀ k₁ k, cur d₁.s = some k₁ → cur d.s = some k →
    TokLe (tok k₁) (tok k) ∧ (tok k₁ = tok k → k₁ = k)

/-- The Kernel state read by a request equals the current one when the request's head
    condition holds. -/
theorem read_is_cur {tr} {d : SysState (runtime C W U)} (hR : RJ C W U (d :: tr) d)
    {ρ : St} (hρ : RunRead C W U (d :: tr) ρ) {kr : KSt Sid Auth} {τ}
    (hk : kstOf (ρ .kst) = some kr) (hτ : tokOf (ρ .head) = some τ)
    (hh : d.s .head = some (tokVal τ)) : d.s .kst = some (.kst kr) := by
  obtain ⟨d₁, hd₁, hag⟩ := hρ
  obtain ⟨h1, hτr⟩ := read_tok (hR.1 d₁ hd₁) hag hk hτ
  obtain ⟨k, hk1, hk2⟩ := hR.1 d (List.mem_cons_self)
  rw [hk2] at hh
  simp only [tokVal, Option.some.injEq, Val.tok.injEq] at hh
  have htk : tok k = τ := Prod.ext hh.1 hh.2
  have := (hR.2 d₁ hd₁ kr k (by simp [cur, kstOf, h1]) (by simp [cur, kstOf, hk1])).2
    (by rw [htk, hτr])
  subst this; exact hk1

variable {C W U}

/-- One step of a run: the Kernel state is unchanged or makes one Kernel step, and the
    invariant extends. -/
theorem RJ.step {K : KM} {adm} (hC : Contracts K C adm) {tr} {d d' : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d :: tr)) (hA : Admitted C W U adm (d :: tr))
    (hR : RJ C W U (d :: tr) d) (hst : Step (runtime C W U) d d') :
    (∃ k k', cur d.s = some k ∧ cur d'.s = some k' ∧ (k' = k ∨ KStep K k k')) ∧
    RJ C W U (d' :: d :: tr) d' := by
  obtain ⟨k, hk1, hk2⟩ := hR.1 d (List.mem_cons_self)
  have hcur : cur d.s = some k := by simp [cur, kstOf, hk1]
  -- The new Store, its Kernel state and its relation to the old.
  have key : HeadOK d'.s ∧ ∃ k', cur d'.s = some k' ∧ (k' = k ∨ KStep K k k') := by
    rcases store_change hst with h | ⟨i, t, T, n₁, n₂, hnet, ha, h⟩
    · rw [h]; exact ⟨⟨k, hk1, hk2⟩, k, hcur, .inl rfl⟩
    · have hi : i = .engine := ha
      subst hi
      have hTP := (VJ.trace C W U tr d htr).2.1 ⟨.mach .engine, .store, .req t T⟩ (by rw [hnet]; simp) rfl
      rw [h]
      refine ⟨headOK_built (TP.built hTP) ⟨k, hk1, hk2⟩, ?_⟩
      cases hap : T.applies d.s
      · rw [notapplied hap]; exact ⟨k, hcur, .inl rfl⟩
      · cases hTP with
        | commit hρ hkr hτ hok _hal hc ho =>
          rename_i o τ k' ρ kr r ev
          have hh : d.s .head = some (tokVal τ) := by
            have : headIs (restrict d.s (txCommit o τ k').R) τ = true := by
              simp only [Txn.applies, txCommit, Bool.and_eq_true] at hap; exact hap.1
            exact headIs_eq (by simp [txCommit]) this
          have hkk := read_is_cur C W U hR hρ hkr hτ hh
          rw [hk1] at hkk; cases hkk
          have hadm : ∀ A, originAtt ρ o = some A → adm A.ctx r ev := by
            intro A hA'
            cases o with
            | worker x wk =>
              obtain ⟨d₁, hd₁, h₁⟩ := hρ.att (A := A) hA'
              exact hA d₁ hd₁ wk x r ev A ho h₁
            | user => cases hA'
          have hcm := (hC.chk _ _ _ _ _ hc hadm).1
          exact ⟨k', by simp [cur, kstOf, (commit_apply hap).1], .inr (.inl ⟨r, hcm⟩)⟩
        | restore hρ hkr hτ hres _hu _ho =>
          rename_i τ k' κ l ρ kr i
          have hh : d.s .head = some (tokVal τ) := by
            have : headIs (restrict d.s (txRestore (WId := WId) τ k' κ l).R) τ = true := by
              simp only [Txn.applies, txRestore, Bool.and_eq_true] at hap; exact hap.1.1
            exact headIs_eq (by simp [txRestore]) this
          have hkk := read_is_cur C W U hR hρ hkr hτ hh
          rw [hk1] at hkk; cases hkk
          exact ⟨k', by simp [cur, kstOf, (restore_apply hap).1], .inr (.inr (hC.restore _ _ _ hres).1)⟩
        | _ =>
          refine ⟨k, ?_, .inl rfl⟩
          rw [cur, Txn.apply_frame _ _ (fun w => by simp [readTx, txCreate, txFail, txAssoc, txClose])]
          exact hcur
  obtain ⟨hok', k', hk', hstep⟩ := key
  refine ⟨⟨k, k', hcur, hk', hstep⟩, ?_, ?_⟩
  · intro d₁ hd₁
    simp only [List.mem_cons] at hd₁
    rcases hd₁ with rfl | hd₁
    · exact hok'
    · exact hR.1 d₁ (by simpa using hd₁)
  · intro d₁ hd₁ k₁ k₂ h₁ h₂
    rw [hk'] at h₂; cases h₂
    simp only [List.mem_cons] at hd₁
    rcases hd₁ with rfl | hd₁
    · rw [hk'] at h₁; cases h₁; exact ⟨.inl rfl, fun _ => rfl⟩
    · have hold := hR.2 d₁ (by simpa using hd₁) k₁ k h₁ hcur
      rcases hstep with rfl | hs
      · exact hold
      · have hlt := hold.1.lt_trans (tok_step hs)
        exact ⟨.inr hlt, fun he => absurd (he ▸ hlt) TokLt.irrefl⟩

/-- `RJ` holds along every run, under the contracts and admission. -/
theorem RJ.trace {K : KM} {adm} (hC : Contracts K C adm) :
    ∀ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)),
      Trace (runtime C W U) (d :: tr) → Admitted C W U adm (d :: tr) → RJ C W U (d :: tr) d
  | [], d, h, _ => by
    simp only [Trace] at h; subst h
    have h0 : HeadOK (genesis (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) C.k₀) :=
      ⟨C.k₀, rfl, rfl⟩
    refine ⟨fun d₁ hd₁ => by simp at hd₁; subst hd₁; exact h0, ?_⟩
    intro d₁ hd₁ k₁ k h₁ h₂
    simp at hd₁; subst hd₁; rw [h₁] at h₂; cases h₂; exact ⟨.inl rfl, fun _ => rfl⟩
  | d₁ :: tr, d, h, hA =>
    have ih := RJ.trace hC tr d₁ h.2 hA.tail
    (RJ.step hC h.2 hA.tail ih h.1).2

/-! ## A-T2: Kernel refinement -/

/-- A-T2: under the contracts and admission, every step of a run keeps a Kernel state in the
    Store and projects to no Kernel step or to one. -/
theorem a_T2 {K : KM} {adm} (hC : Contracts K C adm) {tr} {d d' : SysState (runtime C W U)}
    (htr : Trace (runtime C W U) (d' :: d :: tr)) (hA : Admitted C W U adm (d' :: d :: tr)) :
    ∃ k k', cur d.s = some k ∧ cur d'.s = some k' ∧ (k' = k ∨ KStep K k k') :=
  (RJ.step hC htr.2 hA.tail (RJ.trace hC tr d htr.2 hA.tail) htr.1).1

/-- A-T2 with K-A1 (and K-C3, proved for every model): every state of a run holds a valid
    Kernel state. -/
theorem a_T2_valid {K : KM} {adm} (hC : Contracts K C adm) (hA1 : K_A1 K) :
    ∀ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)),
      Trace (runtime C W U) (d :: tr) → Admitted C W U adm (d :: tr) →
      ∃ k, cur d.s = some k ∧ Valid K k
  | [], d, h, _ => by
    simp only [Trace] at h; subst h
    exact ⟨C.k₀, rfl, by rw [hC.genesis]; exact hA1.2.2⟩
  | d₁ :: tr, d, h, hA => by
    obtain ⟨k, hk, hv⟩ := a_T2_valid hC hA1 tr d₁ h.2 hA.tail
    obtain ⟨k₁, k', h1, h2, h3⟩ := a_T2 hC h hA
    rw [hk] at h1; cases h1
    refine ⟨k', h2, ?_⟩
    rcases h3 with rfl | hs
    · exact hv
    · exact ((k_C3 K) hA1.1 hA1.2.2).1 _ _ hv hs

end System

end Entelia.Engine.Semantics
