/-
  Entelia-SEL — Realization run S5-H, Recovery (revision 5 draft D14; Final Verification)

  The generic Tool witness (SEL4, `ToolWitness`) and a caller, over a Worker failure, keyed
  retries and a restore. A concrete CEM instance with two types, both Standard Programs: the
  Tool witness with external semantics `𝓕_T(s, q, s', r) ⟺ s' = s + 1 ∧ r = 10·q` and effect
  class `nonRepeatable`, and a scripted caller (a witness choice, not an SEL concept) that
  writes `call(1, 5)`, `call(1, 5)` again (a keyed retry) and `call(1, 7)` (the same key for a
  different request), and records the results it reads.

  The initial configuration has the caller `c` (`0`) and the Tool `t` (`1`) joined by one
  channel `e₀` (`c` holds `e₀⁺`, `t` holds `e₀⁻`): a configuration a provisioning reaches (run
  S5-A shows provisioning by configuration). The run (24 CEM transitions):
  1–3. `c` writes `call(1, 5)` and releases;
  4–5. `t` reads it and records `intent(5)` for `(e₀⁻, 1)`;
  6. the Worker fails after the external call: its right is revoked and nothing more is
     committed (no committed result; the run says nothing about the external effect);
  7–9. another Worker completes the intent: `done(5, 50)` and `reply(1, ok(50))`;
  10–12. `c` reads the result and retries `call(1, 5)`;
  13–16. `t` reads the retry and repeats the recorded result `reply(1, ok(50))` with the record
     unchanged (the keyed retry returns the receipt), then drops the retry from its queue;
  17–19. `c` reads it again and writes `call(1, 7)` with the same key;
  20–21. `t` reads it and drops it: the key is recorded for request `5`, so the conflicting
     request is not recorded and nothing is written;
  22. a restore to the journal prefix of length `2`: only `c`'s first commit and `t`'s intent
     remain; the completion and everything after it are lost;
  23–24. a new Worker declares uncertainty about the intent: `reply(1, uncertain)` (T3).

  Computed on the run: `failed_no_result`, `retry_receipt`, `conflict_ignored`,
  `restored_intent`, `uncertain_declared`. Applications of the general theorems: P-1
  (`programs`), S-1 across the revoke and the restore (`typed_run`), and T0–T3 for the Tool on
  its retained history at every prefix of the run (`tool_satisfies_contract_throughout`).
-/

import Entelia.SEL.Witness.Tool

namespace Entelia.SEL.Runs.Recovery

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.SEL Entelia.SEL.Witness

deriving instance DecidableEq for Entelia.SEL.Tool.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.ToolState

/-! ## Messages and types -/

abbrev E := ChannelName Nat Nat

/-- The caller's state: its phase and the results it read. -/
structure ClState where
  k : Nat
  got : List Nat
  deriving DecidableEq

abbrev TS := ToolState Nat E Nat Nat Nat

/-- Messages: the two states, calls and replies. -/
inductive Msg where
  | cl (x : ClState)
  | tool (x : TS)
  | call (κ q : Nat)
  | ok (κ r : Nat)
  | uncertain (κ : Nat)
  deriving DecidableEq

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l

inductive Ty where
  | cl
  | tool
  deriving DecidableEq

def St : Ty → Type
  | .cl => ClState
  | .tool => TS

def enc : (Σ τ : Ty, St τ) → Msg
  | ⟨.cl, x⟩ => .cl x
  | ⟨.tool, x⟩ => .tool x

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .cl x => some ⟨.cl, x⟩
  | .tool x => some ⟨.tool, x⟩
  | _ => none

theorem decM_enc : ∀ x, decM (enc x) = some x
  | ⟨.cl, _⟩ => rfl
  | ⟨.tool, _⟩ => rfl

theorem enc_of_decM (m : Msg) (x : Σ τ : Ty, St τ) (h : decM m = some x) : m = enc x := by
  cases m <;> cases h <;> rfl

def Init : (τ : Ty) → St τ → Prop
  | .cl, x => x.k = 0 ∧ x.got = []
  | .tool, x => x.record = [] ∧ x.queue = []

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## The Tool and the caller -/

def e0 : E := .initial 0
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩

def toolEnc (x : TS) : D := mk [.tool x]

def toolDec (d : D) : Option TS :=
  match MessageMultiset.theOnly d with
  | some (.tool x) => some x
  | _ => none

theorem toolDec_enc (x : TS) : toolDec (toolEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.tool x)) with
    | some (.tool x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

/-- The call protocol: `call(κ, q)`, `reply(κ, ok(r))` and `reply(κ, uncertain)`. -/
def protocol : Call.Protocol Msg Nat Nat Nat where
  call
    | .call κ q => some (κ, q)
    | _ => none
  reply
    | .ok κ r => some (κ, .ok r)
    | .uncertain κ => some (κ, .uncertain)
    | _ => none

/-- The Tool: `𝓕_T(s, q, s', r) ⟺ s' = s + 1 ∧ r = 10·q`, non-repeatable, every call accepted. -/
def WT : ToolWitness E Msg Nat Nat Nat Nat where
  F s q s' r := s' = s + 1 ∧ r = q * 10
  effectClass := .nonRepeatable
  protocol := protocol
  accepts _ _ _ := True
  okMessage := .ok
  uncertainMessage := .uncertain
  enc := toolEnc
  decode := toolDec

theorem replies : WT.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

def clEnc (x : ClState) : D := mk [.cl x]

/-- The caller's script: `call(1, 5)`, its retry, then `call(1, 7)`. -/
def script : Nat → Option Msg
  | 0 => some (.call 1 5)
  | 1 => some (.call 1 5)
  | 2 => some (.call 1 7)
  | _ => none

/-- The caller records the result of every `ok` reply it reads. -/
def ClState.record (x : ClState) : Msg → ClState
  | .ok _ r => ⟨x.k, r :: x.got⟩
  | _ => x

/-- The caller: its intake reads single messages and records results; a transition writes the
    next call of its script through `e₀⁺`. -/
def clP : StandardProgram I0 Ty.cl where
  X := ClState
  Control := Nat
  control x := x.k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.cl x) => some x
    | _ => none
  enc := clEnc
  Init x := x.k = 0 ∧ x.got = []
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x.record μ
  T _ x o x' := ∃ μ, script x.k = some μ ∧ x' = ⟨x.k + 1, x.got⟩ ∧
    o = [.compute (clEnc x + MessageMultiset.single μ), .write e0p (clEnc x) (MessageMultiset.single μ)]
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .cl => clP.Translation
  | .tool => (WT.program I0 Ty.tool).Translation

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

def programOf : (τ : I.T) → StandardProgram I τ
  | .cl => clP.reindex I Ty.cl
  | .tool => WT.program I Ty.tool

theorem instance_program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .cl => (StandardProgram.reindex_translation (P := clP) (I' := I) (τ' := Ty.cl) rfl).symm
  | .tool => (StandardProgram.reindex_translation (P := WT.program I0 Ty.tool) (I' := I) (τ' := Ty.tool) rfl).symm

theorem typeOf_single_enc (x : Σ τ : Ty, St τ) : typeOf I (MessageMultiset.single (enc x)) = some x.1 := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_enc]; rfl

theorem wellFormed : ∀ τ, (programOf τ).WellFormed
  | .cl => {
      dec_enc := fun _ => rfl
      typed := fun x => typeOf_single_enc ⟨.cl, x⟩
      admit_agree := fun _ _ _ _ _ h => h
      h_agree := fun _ _ _ _ _ _ h => h
      t_agree := fun _ _ _ _ _ _ h => h
      rest_agree := fun _ _ _ _ h => h
      spawns_typed := by
        rintro _ x o _ v e σ ⟨_, _, _, rfl⟩ hs
        simp at hs
      no_read := by
        rintro _ x o _ p u v ⟨_, _, _, rfl⟩ hs
        simp at hs }
  | .tool => ToolWitness.wellFormed toolDec_enc (fun x => typeOf_single_enc ⟨.tool, x⟩) (fun _ _ _ _ _ h => h)

/-- P-1 for this instance: the caller and the Tool are SEM types. -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf instance_program_eq wellFormed

theorem keptFor_all : TypeKeptFor I (fun _ => True) :=
  StandardProgram.keptFor_of_wellFormed (fun τ _ => programOf τ) (fun τ _ => instance_program_eq τ)
    (fun τ _ => wellFormed τ)

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def c0 : ClState := ⟨0, []⟩
def t0 : TS := ⟨0, [], []⟩

def M0 : RawState4 Nat E D :=
  (g0.addChannelOrient .pos e0 0 1, (FinMap.single 0 (clEnc c0)).insert 1 (toolEnc t0))

def creC : ExecutorIdentity Nat := .initial 0
def creT : ExecutorIdentity Nat := .initial 1

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  subst hc
  cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e0
  · subst hc; cases sg <;> rfl
  · rw [dite_eq_right]
    intro h
    exact hc (by simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h)

theorem executable_of {k : EMState Nat E D} {a : Nat} {cre : ExecutorIdentity Nat} (hd : a ∈ k.M.2.dom)
    (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

theorem updR_id (Λ : LocalView E D) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

/-! ## The states along the run -/

def call15 : Msg := .call 1 5
def call17 : Msg := .call 1 7
def ok150 : Msg := .ok 1 50
def unc1 : Msg := .uncertain 1
def sg (μ : Msg) : D := MessageMultiset.single μ

def c1 : ClState := ⟨1, []⟩
def c1r : ClState := ⟨1, [50]⟩
def c2 : ClState := ⟨2, [50]⟩
def c2r : ClState := ⟨2, [50, 50]⟩
def c3 : ClState := ⟨3, [50, 50]⟩

def t1 : TS := ⟨0, [], [(e0n, 1, 5)]⟩
def t2 : TS := ⟨0, [(e0n, 1, .intent 5)], []⟩
def t3 : TS := ⟨1, [(e0n, 1, .done 5 50), (e0n, 1, .intent 5)], []⟩
def t4 : TS := ⟨1, [(e0n, 1, .done 5 50), (e0n, 1, .intent 5)], [(e0n, 1, 5)]⟩
def t6 : TS := ⟨1, [(e0n, 1, .done 5 50), (e0n, 1, .intent 5)], [(e0n, 1, 7)]⟩

/-! ## 1–3. The caller writes `call(1, 5)` -/

def ΛC0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, ΛC0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC0_data : ΛC0.data = clEnc c0 := by decide

def lwC1 : List (LocalStep E D) :=
  [.compute (clEnc c0 + sg call15), .write e0p (clEnc c0) (sg call15), .compute (clEnc c1)]
def ΛC1 : LocalView E D := lrun ΛC0 lwC1
def tC1 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c0 + sg call15), .write e0p (clEnc c0) (sg call15), .compute 0 (clEnc c1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tC1, k0.J ++ [⟨k0.η, creC, tC1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creC (some ⟨0, 0, 1, ΛC1, 0⟩) }

theorem committable_C1 : LocalExecutionAtCount ℓ 0 ΛC0 lwC1 (some ΛC1) :=
  ⟨⟨by simp [lwC1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwC1] at h⟩

theorem caller_conforms_1 : clP.Translation ΛC0 lwC1 :=
  ⟨c0, by rw [ΛC0_data]; rfl, Or.inr ⟨[], ΛC0, c0, [], _, c1, [.compute (clEnc c1)], .nil _ _,
    Or.inr ⟨call15, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C1.1⟩⟩

theorem realized_C1 : Execution ℓ k0.M 0 tC1 (applyPath k0.M tC1) :=
  ⟨by simp [tC1], ⟨⟨clEnc c0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨clEnc c0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creC 0 0 0 lwC1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC1) (r := some ΛC1) rfl (by decide) committable_C1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C1⟩ ⟨creC, realized_C1, by decide, rfl, rfl⟩ ⟨ΛC1, updR_id _, rfl⟩
    (by simp [tC1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creC none }

theorem step3 : CEMStep ℓ M0 s2 (.release creC 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 4–5. The Tool records `intent(5)` -/

def ΛT0 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creT (some ⟨1, 1, 0, ΛT0, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creT 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creT) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛT0_data : ΛT0.data = toolEnc t0 := by decide
theorem arrived1 : ΛT0.incoming e0n = sg call15 := by decide

def lwT1 : List (LocalStep E D) := [.read e0n 0 (sg call15), .compute (toolEnc t1), .compute (toolEnc t2)]
def ΛT1 : LocalView E D := lrun ΛT0 lwT1
def tT1 : List (GlobalStep Nat E D) := [.read e0p 0 (sg call15), .compute 1 (toolEnc t1), .compute 1 (toolEnc t2)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tT1, k1.J ++ [⟨k1.η, creT, tT1, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creT (some ⟨1, 1, 1, ΛT1, 1⟩) }

theorem committable_T1 : LocalExecutionAtCount ℓ 0 ΛT0 lwT1 (some ΛT1) :=
  ⟨⟨by simp [lwT1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwT1] at h⟩

theorem tool_conforms_1 : (WT.program I Ty.tool).Translation ΛT0 lwT1 := by
  refine ⟨t0, by rw [ΛT0_data]; exact toolDec_enc t0, Or.inr ⟨lwT1.take 2, lrun ΛT0 (lwT1.take 2), t1,
    [.channel e0n (sg call15)], [], t2, [.compute (toolEnc t2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e0n, 1, 5, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_T1.1⟩⟩
  refine StandardProgram.Intake.channel (P := WT.program I Ty.tool) (x1 := t1) ⟨e0n, call15, rfl⟩
    ⟨e0n, call15, rfl, Or.inr ⟨1, 5, rfl, trivial, rfl⟩⟩ ?_
  exact .nil _ _

theorem realized_T1 : Execution ℓ k1.M 1 tT1 (applyPath k1.M tT1) :=
  ⟨by simp [tT1], ⟨⟨by decide, by decide, toolEnc t0, by decide⟩, by decide,
    ⟨toolEnc t0 + sg call15, by decide, trivial⟩, rfl, ⟨toolEnc t1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creT 1 1 0 lwT1) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT1) (r := some ΛT1) rfl (by decide) committable_T1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_T1⟩ ⟨creT, realized_T1, by decide, rfl, rfl⟩ ⟨ΛT1, updR_id _, rfl⟩
    (by simp [tT1, PrescribedNames, allocatedName])

/-! ## 6. The Worker fails after the external call -/

def s6 : S := { s5 with right := setAt s5.right creT none }

theorem step6 : CEMStep ℓ M0 s5 (.revoke creT) s6 :=
  .other DEMStep.revoke (fun _ _ _ _ _ h => by cases h)

/-- Computed: after the failure the Tool's committed record holds only `intent(5)` for
    `(e₀⁻, 1)`: no result is committed, and no reply is pending for the caller. -/
theorem failed_no_result : k2.M.2.lookup 1 = some (toolEnc t2) ∧ (observe k2 0).incoming e0p = 0 ∧
    recordOf e0n 1 t2.record = some (.intent 5) ∧ s6.right creT = none :=
  ⟨by decide, by decide, rfl, rfl⟩

/-! ## 7–9. Another Worker completes the intent -/

def ΛT2 : LocalView E D := observe k2 1
def s7 : S :=
  { s6 with right := setAt s6.right creT (some ⟨1, 2, 0, ΛT2, 2⟩), issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s6 (.acquire creT 1 2) s7 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creT) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛT2_data : ΛT2.data = toolEnc t2 := by decide

def lwT2 : List (LocalStep E D) :=
  [.compute (toolEnc t3 + sg ok150), .write e0n (toolEnc t3) (sg ok150), .compute (toolEnc t3)]
def ΛT3 : LocalView E D := lrun ΛT2 lwT2
def tT2 : List (GlobalStep Nat E D) :=
  [.compute 1 (toolEnc t3 + sg ok150), .write e0n (toolEnc t3) (sg ok150), .compute 1 (toolEnc t3)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tT2, k2.J ++ [⟨k2.η, creT, tT2, none⟩], k2.η⟩
def s8 : S := { s7 with k := k3, right := setAt s7.right creT (some ⟨1, 2, 1, ΛT3, 2⟩) }

theorem committable_T2 : LocalExecutionAtCount ℓ 0 ΛT2 lwT2 (some ΛT3) :=
  ⟨⟨by simp [lwT2], trivial, ⟨(by decide : ownerOf k2.M e0n = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwT2] at h⟩

theorem tool_conforms_2 : (WT.program I Ty.tool).Translation ΛT2 lwT2 :=
  ⟨t2, by rw [ΛT2_data]; exact toolDec_enc t2, Or.inr ⟨[], ΛT2, t2, [], _, t3, [.compute (toolEnc t3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, 5, 1, 50, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩))), Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _,
    committable_T2.1⟩⟩

theorem realized_T2 : Execution ℓ k2.M 1 tT2 (applyPath k2.M tT2) :=
  ⟨by simp [tT2], ⟨⟨toolEnc t2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨toolEnc t3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creT 1 2 0 lwT2) s8 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT2) (r := some ΛT3) rfl (by decide) committable_T2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_T2⟩ ⟨creT, realized_T2, by decide, rfl, rfl⟩ ⟨ΛT3, updR_id _, rfl⟩
    (by simp [tT2, PrescribedNames, allocatedName])

def s9 : S := { s8 with right := setAt s8.right creT none }

theorem step9 : CEMStep ℓ M0 s8 (.release creT 1 2) s9 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 10–12. The caller reads the result and retries -/

def ΛC2 : LocalView E D := observe k3 0
def s10 : S :=
  { s9 with right := setAt s9.right creC (some ⟨0, 3, 0, ΛC2, 3⟩), issued := fun y => s9.issued y ∨ y = 3 }

theorem step10 : CEMStep ℓ M0 s9 (.acquire creC 0 3) s10 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC2_data : ΛC2.data = clEnc c1 := by decide
theorem arrived2 : ΛC2.incoming e0p = sg ok150 := by decide

def lwC2 : List (LocalStep E D) :=
  [.read e0p 0 (sg ok150), .compute (clEnc c1r), .compute (clEnc c1r + sg call15),
    .write e0p (clEnc c1r) (sg call15), .compute (clEnc c2)]
def ΛC3 : LocalView E D := lrun ΛC2 lwC2
def tC2 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg ok150), .compute 0 (clEnc c1r), .compute 0 (clEnc c1r + sg call15),
    .write e0p (clEnc c1r) (sg call15), .compute 0 (clEnc c2)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tC2, k3.J ++ [⟨k3.η, creC, tC2, none⟩], k3.η⟩
def s11 : S := { s10 with k := k4, right := setAt s10.right creC (some ⟨0, 3, 1, ΛC3, 3⟩) }

theorem committable_C2 : LocalExecutionAtCount ℓ 0 ΛC2 lwC2 (some ΛC3) :=
  ⟨⟨by simp [lwC2], ⟨(by decide : ownerOf k3.M e0p = some 0), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k3.M e0p = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwC2] at h⟩

theorem caller_conforms_2 : clP.Translation ΛC2 lwC2 := by
  refine ⟨c1, by rw [ΛC2_data]; rfl, Or.inr ⟨lwC2.take 2, lrun ΛC2 (lwC2.take 2), c1r,
    [.channel e0p (sg ok150)], _, c2, [.compute (clEnc c2)], ?_,
    Or.inr ⟨call15, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C2.1⟩⟩
  exact StandardProgram.Intake.channel (P := clP) (x1 := c1r) ⟨e0p, ok150, rfl⟩ ⟨e0p, ok150, rfl, rfl⟩ (.nil _ _)

theorem realized_C2 : Execution ℓ k3.M 0 tC2 (applyPath k3.M tC2) :=
  ⟨by simp [tC2], ⟨⟨by decide, by decide, clEnc c1, by decide⟩, by decide,
    ⟨clEnc c1 + sg ok150, by decide, trivial⟩, rfl, ⟨clEnc c1r, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨clEnc c1r, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step11 : CEMStep ℓ M0 s10 (.commit creC 0 3 0 lwC2) s11 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC2) (r := some ΛC3) rfl (by decide) committable_C2
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_C2⟩ ⟨creC, realized_C2, by decide, rfl, rfl⟩ ⟨ΛC3, updR_id _, rfl⟩
    (by simp [tC2, PrescribedNames, allocatedName])

def s12 : S := { s11 with right := setAt s11.right creC none }

theorem step12 : CEMStep ℓ M0 s11 (.release creC 0 3) s12 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 13–16. The Tool repeats the recorded result for the retry -/

def ΛT4 : LocalView E D := observe k4 1
def s13 : S :=
  { s12 with right := setAt s12.right creT (some ⟨1, 4, 0, ΛT4, 4⟩), issued := fun y => s12.issued y ∨ y = 4 }

theorem step13 : CEMStep ℓ M0 s12 (.acquire creT 1 4) s13 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creT) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛT4_data : ΛT4.data = toolEnc t3 := by decide
theorem arrived3 : ΛT4.incoming e0n = sg call15 := by decide

def lwT3 : List (LocalStep E D) :=
  [.read e0n 0 (sg call15), .compute (toolEnc t4), .compute (toolEnc t4 + sg ok150),
    .write e0n (toolEnc t4) (sg ok150), .compute (toolEnc t4)]
def ΛT5 : LocalView E D := lrun ΛT4 lwT3
def tT3 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg call15), .compute 1 (toolEnc t4), .compute 1 (toolEnc t4 + sg ok150),
    .write e0n (toolEnc t4) (sg ok150), .compute 1 (toolEnc t4)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tT3, k4.J ++ [⟨k4.η, creT, tT3, none⟩], k4.η⟩
def s14 : S := { s13 with k := k5, right := setAt s13.right creT (some ⟨1, 4, 1, ΛT5, 4⟩) }

theorem committable_T3 : LocalExecutionAtCount ℓ 0 ΛT4 lwT3 (some ΛT5) :=
  ⟨⟨by simp [lwT3], ⟨(by decide : ownerOf k4.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k4.M e0n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwT3] at h⟩

theorem tool_conforms_3 : (WT.program I Ty.tool).Translation ΛT4 lwT3 := by
  refine ⟨t3, by rw [ΛT4_data]; exact toolDec_enc t3, Or.inr ⟨lwT3.take 2, lrun ΛT4 (lwT3.take 2), t4,
    [.channel e0n (sg call15)], _, t4, [.compute (toolEnc t4)], ?_,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, 5, 50, rfl, rfl, rfl⟩)))), Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _,
    committable_T3.1⟩⟩
  refine StandardProgram.Intake.channel (P := WT.program I Ty.tool) (x1 := t4) ⟨e0n, call15, rfl⟩
    ⟨e0n, call15, rfl, Or.inr ⟨1, 5, rfl, trivial, rfl⟩⟩ ?_
  exact .nil _ _

theorem realized_T3 : Execution ℓ k4.M 1 tT3 (applyPath k4.M tT3) :=
  ⟨by simp [tT3], ⟨⟨by decide, by decide, toolEnc t3, by decide⟩, by decide,
    ⟨toolEnc t3 + sg call15, by decide, trivial⟩, rfl, ⟨toolEnc t4, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨toolEnc t4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step14 : CEMStep ℓ M0 s13 (.commit creT 1 4 0 lwT3) s14 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT3) (r := some ΛT5) rfl (by decide) committable_T3
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_T3⟩ ⟨creT, realized_T3, by decide, rfl, rfl⟩ ⟨ΛT5, updR_id _, rfl⟩
    (by simp [tT3, PrescribedNames, allocatedName])

/-- Computed: the keyed retry gets the recorded receipt `reply(1, ok(50))`, the same result as
    the first completion, and the record is unchanged. -/
theorem retry_receipt : (observe k5 0).incoming e0p = sg ok150 ∧ t4.record = t3.record ∧
    recordOf e0n 1 t3.record = some (.done 5 50) :=
  ⟨by decide, rfl, rfl⟩

def lwT4 : List (LocalStep E D) := [.compute (toolEnc t3)]
def ΛT6 : LocalView E D := lrun ΛT5 lwT4
def tT4 : List (GlobalStep Nat E D) := [.compute 1 (toolEnc t3)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tT4, k5.J ++ [⟨k5.η, creT, tT4, none⟩], k5.η⟩
def s15 : S := { s14 with k := k6, right := setAt s14.right creT (some ⟨1, 4, 2, ΛT6, 4⟩) }

theorem committable_T4 : LocalExecutionAtCount ℓ 1 ΛT5 lwT4 (some ΛT6) :=
  ⟨⟨by simp [lwT4], trivial, rfl⟩, fun h => by simp [lwT4] at h⟩

theorem ΛT5_data : ΛT5.data = toolEnc t4 := rfl

theorem tool_conforms_4 : (WT.program I Ty.tool).Translation ΛT5 lwT4 :=
  ⟨t4, by rw [ΛT5_data]; exact toolDec_enc t4, Or.inr ⟨[], ΛT5, t4, [], [], t3, [.compute (toolEnc t3)], .nil _ _,
    Or.inr (Or.inl ⟨(e0n, 1, 5), [], rfl, rfl, rfl⟩), Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_T4.1⟩⟩

theorem realized_T4 : Execution ℓ k5.M 1 tT4 (applyPath k5.M tT4) :=
  ⟨by simp [tT4], ⟨⟨toolEnc t4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creT 1 4 1 lwT4) s15 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT4) (r := some ΛT6) rfl (by decide) committable_T4
    ⟨⟨rfl, rfl⟩, realized_T4⟩ ⟨creT, realized_T4, by decide, rfl, rfl⟩ ⟨ΛT6, updR_id _, rfl⟩
    (by simp [tT4, PrescribedNames, allocatedName])

def s16 : S := { s15 with right := setAt s15.right creT none }

theorem step16 : CEMStep ℓ M0 s15 (.release creT 1 4) s16 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 17–19. The caller uses the same key for another request -/

def ΛC4 : LocalView E D := observe k6 0
def s17 : S :=
  { s16 with right := setAt s16.right creC (some ⟨0, 5, 0, ΛC4, 6⟩), issued := fun y => s16.issued y ∨ y = 5 }

theorem step17 : CEMStep ℓ M0 s16 (.acquire creC 0 5) s17 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC4_data : ΛC4.data = clEnc c2 := by decide

def lwC3 : List (LocalStep E D) :=
  [.read e0p 0 (sg ok150), .compute (clEnc c2r), .compute (clEnc c2r + sg call17),
    .write e0p (clEnc c2r) (sg call17), .compute (clEnc c3)]
def ΛC5 : LocalView E D := lrun ΛC4 lwC3
def tC3 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg ok150), .compute 0 (clEnc c2r), .compute 0 (clEnc c2r + sg call17),
    .write e0p (clEnc c2r) (sg call17), .compute 0 (clEnc c3)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tC3, k6.J ++ [⟨k6.η, creC, tC3, none⟩], k6.η⟩
def s18 : S := { s17 with k := k7, right := setAt s17.right creC (some ⟨0, 5, 1, ΛC5, 6⟩) }

theorem committable_C3 : LocalExecutionAtCount ℓ 0 ΛC4 lwC3 (some ΛC5) :=
  ⟨⟨by simp [lwC3], ⟨(by decide : ownerOf k6.M e0p = some 0), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k6.M e0p = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwC3] at h⟩

theorem caller_conforms_3 : clP.Translation ΛC4 lwC3 := by
  refine ⟨c2, by rw [ΛC4_data]; rfl, Or.inr ⟨lwC3.take 2, lrun ΛC4 (lwC3.take 2), c2r,
    [.channel e0p (sg ok150)], _, c3, [.compute (clEnc c3)], ?_,
    Or.inr ⟨call17, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C3.1⟩⟩
  exact StandardProgram.Intake.channel (P := clP) (x1 := c2r) ⟨e0p, ok150, rfl⟩ ⟨e0p, ok150, rfl, rfl⟩ (.nil _ _)

theorem realized_C3 : Execution ℓ k6.M 0 tC3 (applyPath k6.M tC3) :=
  ⟨by simp [tC3], ⟨⟨by decide, by decide, clEnc c2, by decide⟩, by decide,
    ⟨clEnc c2 + sg ok150, by decide, trivial⟩, rfl, ⟨clEnc c2r, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨clEnc c2r, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step18 : CEMStep ℓ M0 s17 (.commit creC 0 5 0 lwC3) s18 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC3) (r := some ΛC5) rfl (by decide) committable_C3
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_C3⟩ ⟨creC, realized_C3, by decide, rfl, rfl⟩ ⟨ΛC5, updR_id _, rfl⟩
    (by simp [tC3, PrescribedNames, allocatedName])

def s19 : S := { s18 with right := setAt s18.right creC none }

theorem step19 : CEMStep ℓ M0 s18 (.release creC 0 5) s19 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 20–21. The Tool drops the conflicting request -/

def ΛT7 : LocalView E D := observe k7 1
def s20 : S :=
  { s19 with right := setAt s19.right creT (some ⟨1, 6, 0, ΛT7, 7⟩), issued := fun y => s19.issued y ∨ y = 6 }

theorem step20 : CEMStep ℓ M0 s19 (.acquire creT 1 6) s20 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creT) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛT7_data : ΛT7.data = toolEnc t3 := by decide
theorem arrived4 : ΛT7.incoming e0n = sg call17 := by decide

def lwT5 : List (LocalStep E D) := [.read e0n 0 (sg call17), .compute (toolEnc t6), .compute (toolEnc t3)]
def ΛT8 : LocalView E D := lrun ΛT7 lwT5
def tT5 : List (GlobalStep Nat E D) := [.read e0p 0 (sg call17), .compute 1 (toolEnc t6), .compute 1 (toolEnc t3)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tT5, k7.J ++ [⟨k7.η, creT, tT5, none⟩], k7.η⟩
def s21 : S := { s20 with k := k8, right := setAt s20.right creT (some ⟨1, 6, 1, ΛT8, 7⟩) }

theorem committable_T5 : LocalExecutionAtCount ℓ 0 ΛT7 lwT5 (some ΛT8) :=
  ⟨⟨by simp [lwT5], ⟨(by decide : ownerOf k7.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwT5] at h⟩

theorem tool_conforms_5 : (WT.program I Ty.tool).Translation ΛT7 lwT5 := by
  refine ⟨t3, by rw [ΛT7_data]; exact toolDec_enc t3, Or.inr ⟨lwT5.take 2, lrun ΛT7 (lwT5.take 2), t6,
    [.channel e0n (sg call17)], [], t3, [.compute (toolEnc t3)], ?_,
    Or.inr (Or.inl ⟨(e0n, 1, 7), [], rfl, rfl, rfl⟩), Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_T5.1⟩⟩
  refine StandardProgram.Intake.channel (P := WT.program I Ty.tool) (x1 := t6) ⟨e0n, call17, rfl⟩
    ⟨e0n, call17, rfl, Or.inr ⟨1, 7, rfl, trivial, rfl⟩⟩ ?_
  exact .nil _ _

theorem realized_T5 : Execution ℓ k7.M 1 tT5 (applyPath k7.M tT5) :=
  ⟨by simp [tT5], ⟨⟨by decide, by decide, toolEnc t3, by decide⟩, by decide,
    ⟨toolEnc t3 + sg call17, by decide, trivial⟩, rfl, ⟨toolEnc t6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step21 : CEMStep ℓ M0 s20 (.commit creT 1 6 0 lwT5) s21 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT5) (r := some ΛT8) rfl (by decide) committable_T5
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_T5⟩ ⟨creT, realized_T5, by decide, rfl, rfl⟩ ⟨ΛT8, updR_id _, rfl⟩
    (by simp [tT5, PrescribedNames, allocatedName])

/-- Computed: the request `7` under the key already recorded for request `5` is not
    recorded, no result is written for it, and the key still denotes request `5`. -/
theorem conflict_ignored : k8.M.2.lookup 1 = some (toolEnc t3) ∧ (observe k8 0).incoming e0p = 0 ∧
    recordOf e0n 1 t3.record = some (.done 5 50) :=
  ⟨by decide, by decide, rfl⟩

/-! ## 22. A restore -/

def k9 : EMState Nat E D := ⟨replay M0 (k8.J.take 2), k8.J.take 2, k8.η + 1⟩
def s22 : S := { k := k9, right := fun _ => none, issued := s21.issued }

theorem step22 : CEMStep ℓ M0 s21 (.restore 2) s22 :=
  .other (DEMStep.restore ⟨by decide, rfl⟩) (fun _ _ _ _ _ h => by cases h)

/-- Computed: after the restore the Tool's data is again `intent(5)` only, the caller is in
    phase `1` with no result, and no right is held. -/
theorem restored_intent : k9.M.2.lookup 1 = some (toolEnc t2) ∧ k9.M.2.lookup 0 = some (clEnc c1) ∧
    ∀ cre, s22.right cre = none :=
  ⟨by decide, by decide, fun _ => rfl⟩

/-! ## 23–24. A new Worker declares uncertainty -/

def ΛT9 : LocalView E D := observe k9 1
def s23 : S :=
  { s22 with right := setAt s22.right creT (some ⟨1, 7, 0, ΛT9, 2⟩), issued := fun y => s22.issued y ∨ y = 7 }

theorem step23 : CEMStep ℓ M0 s22 (.acquire creT 1 7) s23 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creT) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛT9_data : ΛT9.data = toolEnc t2 := by decide

def lwT6 : List (LocalStep E D) :=
  [.compute (toolEnc t2 + sg unc1), .write e0n (toolEnc t2) (sg unc1), .compute (toolEnc t2)]
def ΛT10 : LocalView E D := lrun ΛT9 lwT6
def tT6 : List (GlobalStep Nat E D) :=
  [.compute 1 (toolEnc t2 + sg unc1), .write e0n (toolEnc t2) (sg unc1), .compute 1 (toolEnc t2)]
def k10 : EMState Nat E D := ⟨applyPath k9.M tT6, k9.J ++ [⟨k9.η, creT, tT6, none⟩], k9.η⟩
def s24 : S := { s23 with k := k10, right := setAt s23.right creT (some ⟨1, 7, 1, ΛT10, 2⟩) }

theorem committable_T6 : LocalExecutionAtCount ℓ 0 ΛT9 lwT6 (some ΛT10) :=
  ⟨⟨by simp [lwT6], trivial, ⟨(by decide : ownerOf k9.M e0n = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwT6] at h⟩

theorem tool_conforms_6 : (WT.program I Ty.tool).Translation ΛT9 lwT6 :=
  ⟨t2, by rw [ΛT9_data]; exact toolDec_enc t2, Or.inr ⟨[], ΛT9, t2, [], _, t2, [.compute (toolEnc t2)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e0n, 1, 5, rfl, rfl, rfl⟩)))), Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _,
    committable_T6.1⟩⟩

theorem realized_T6 : Execution ℓ k9.M 1 tT6 (applyPath k9.M tT6) :=
  ⟨by simp [tT6], ⟨⟨toolEnc t2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨toolEnc t2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step24 : CEMStep ℓ M0 s23 (.commit creT 1 7 0 lwT6) s24 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT6) (r := some ΛT10) rfl (by decide) committable_T6
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_T6⟩ ⟨creT, realized_T6, by decide, rfl, rfl⟩ ⟨ΛT10, updR_id _, rfl⟩
    (by simp [tT6, PrescribedNames, allocatedName])

/-- Computed: after the restore, the Tool declares uncertainty about the recorded intent
    (`reply(1, uncertain)` reaches the caller) and keeps the intent. -/
theorem uncertain_declared : (observe k10 0).incoming e0p = sg unc1 ∧ k10.M.2.lookup 1 = some (toolEnc t2) :=
  ⟨by decide, by decide⟩

/-! ## The run conforms: a typed CEM run (S-1), revoke and restore included -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creC ∨ c = creT

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (clEnc c0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.cl, c0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (toolEnc t0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.tool, t0, rfl, trivial, ⟨rfl, rfl⟩⟩

def ConformingStep (s s' : S) : Prop := ∃ l, ConformingCEMStep I M0 Conforming (fun _ => True) s l s'

theorem conformingStep_of_not_commit {s s' : S} {l : Label Nat Nat Nat E D} (h : CEMStep ℓ M0 s l s')
    (hl : ∀ cre w x n lw, l ≠ .commit cre w x n lw) : ConformingStep s s' :=
  ⟨l, h, fun cre w x n lw he => absurd he (hl cre w x n lw)⟩

theorem conformingStep_of_commit {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep E D)}
    {r0 : Right Nat Nat E D} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s')
    (hR : s.right cre = some r0) {τ : Ty} {st : St τ}
    (hd : (MessageMultiset.theOnly r0.view.data).bind decM = some ⟨τ, st⟩)
    (hB : I.program τ r0.view lw) : ConformingStep s s' := by
  refine ⟨_, h, fun cre' w' x' n' lw' he => ?_⟩
  injection he with h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  refine ⟨fun _ r hr => by rw [hR] at hr; cases hr; exact ⟨τ, st, hd, hB⟩, ?_⟩
  intro _ _ _ _ v e σ hm
  obtain ⟨τ', s0, h1, h2⟩ := programs.childrenTyped τ _ lw v e σ hB (List.mem_of_getElem? hm)
  exact ⟨τ', s0, h1, trivial, h2⟩

theorem cl_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : clP.Translation Λ lw) : I.program .cl Λ lw := h
theorem tool_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WT.program I Ty.tool).Translation Λ lw) :
    I.program .tool Λ lw := by rw [instance_program_eq .tool]; exact h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s24 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .cl) (st := c0) (by rw [ΛC0_data]; rfl) (cl_prog caller_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .tool) (st := t0) (by rw [ΛT0_data]; rfl) (tool_prog tool_conforms_1)) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step8 rfl (τ := .tool) (st := t2) (by rw [ΛT2_data]; rfl) (tool_prog tool_conforms_2)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step10 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step11 rfl (τ := .cl) (st := c1) (by rw [ΛC2_data]; rfl) (cl_prog caller_conforms_2)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step13 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step14 rfl (τ := .tool) (st := t3) (by rw [ΛT4_data]; rfl) (tool_prog tool_conforms_3)) <|
  .step (conformingStep_of_commit step15 rfl (τ := .tool) (st := t4) (by rw [ΛT5_data]; rfl) (tool_prog tool_conforms_4)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step17 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step18 rfl (τ := .cl) (st := c2) (by rw [ΛC4_data]; rfl) (cl_prog caller_conforms_3)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step20 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step21 rfl (τ := .tool) (st := t3) (by rw [ΛT7_data]; rfl) (tool_prog tool_conforms_5)) <|
  .step (conformingStep_of_not_commit step22 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step23 (fun _ _ _ _ _ h => by cases h)) <|
  .single (conformingStep_of_commit step24 rfl (τ := .tool) (st := t2) (by rw [ΛT9_data]; rfl) (tool_prog tool_conforms_6))

/-- S-1 on the run, after the revoke and the restore: both executors hold data of the type of
    their initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k10.J).executor b = some c → Conforming c → k10.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k10.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creC 0 0, s1⟩,
   ⟨s1, .commit creC 0 0 0 lwC1, s2⟩,
   ⟨s2, .release creC 0 0, s3⟩,
   ⟨s3, .acquire creT 1 1, s4⟩,
   ⟨s4, .commit creT 1 1 0 lwT1, s5⟩,
   ⟨s5, .revoke creT, s6⟩,
   ⟨s6, .acquire creT 1 2, s7⟩,
   ⟨s7, .commit creT 1 2 0 lwT2, s8⟩,
   ⟨s8, .release creT 1 2, s9⟩,
   ⟨s9, .acquire creC 0 3, s10⟩,
   ⟨s10, .commit creC 0 3 0 lwC2, s11⟩,
   ⟨s11, .release creC 0 3, s12⟩,
   ⟨s12, .acquire creT 1 4, s13⟩,
   ⟨s13, .commit creT 1 4 0 lwT3, s14⟩,
   ⟨s14, .commit creT 1 4 1 lwT4, s15⟩,
   ⟨s15, .release creT 1 4, s16⟩,
   ⟨s16, .acquire creC 0 5, s17⟩,
   ⟨s17, .commit creC 0 5 0 lwC3, s18⟩,
   ⟨s18, .release creC 0 5, s19⟩,
   ⟨s19, .acquire creT 1 6, s20⟩,
   ⟨s20, .commit creT 1 6 0 lwT5, s21⟩,
   ⟨s21, .restore 2, s22⟩,
   ⟨s22, .acquire creT 1 7, s23⟩,
   ⟨s23, .commit creT 1 7 0 lwT6, s24⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8,
    rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15,
    rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22,
    rfl, step23, rfl, step24, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The Tool contract on the run (an application of the general theorem) -/

/-- **SEL4 T0–T3 on the run**: the Tool satisfies its contract on its retained history at every
    prefix of the run, across the Worker failure and the restore
    (`ToolWitness.satisfies_contract_throughout`). -/
theorem tool_satisfies_contract_throughout : SatisfiedThroughout (fun h => WT.tool.Contract h) creT tr := by
  refine ToolWitness.satisfies_contract_throughout (I := I) (τ := Ty.tool) coreRun valid_M0 replies toolDec_enc ?_ ?_
  · intro t _ d hd
    have h1 : M0.2.lookup 1 = some (toolEnc t0) := by decide
    have hd' : d = toolEnc t0 := Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨t0, toolDec_enc t0, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creT = some ⟨1, 1, 0, ΛT0, 1⟩))
      exact tool_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s7.right creT = some ⟨1, 2, 0, ΛT2, 2⟩))
      exact tool_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s13.right creT = some ⟨1, 4, 0, ΛT4, 4⟩))
      exact tool_conforms_3
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creT = some ⟨1, 4, 1, ΛT5, 4⟩))
      exact tool_conforms_4
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s20.right creT = some ⟨1, 6, 0, ΛT7, 7⟩))
      exact tool_conforms_5
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s23.right creT = some ⟨1, 7, 0, ΛT9, 2⟩))
      exact tool_conforms_6

end Entelia.SEL.Runs.Recovery
