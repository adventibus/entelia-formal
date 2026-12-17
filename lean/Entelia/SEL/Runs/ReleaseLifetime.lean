/-
  Entelia-SEL — Realization run, Release lifetime (`spec/sel.md`: the call protocol Release, the Tool
  contract)

  The releasing Tool witness (`ReleasingToolWitness`) and a caller, over the whole life of a
  call key and of the channel that carries it. A Concrete Execution Model instance with two types, both
  Standard Programs: the Tool with external semantics `𝓕_T(s, q, s', r) ⟺ s' = s + 1 ∧ r = 10·q`,
  every call accepted, and `release(n)` releasing every key below `n`; and a scripted caller (a
  witness choice, not an SEL concept).

  The initial configuration has the caller `c` (`0`) and the Tool `t` (`1`) joined by one
  channel `e₀` (`c` holds `e₀⁺`, `t` holds `e₀⁻`). The run (14 Concrete Execution Model transitions):
  1–3. `c` writes `call(1, 5)` and releases;
  4–7. `t` reads it and records `intent(5)` for `(e₀⁻, 1)`; in the next commit of the same
     activation it completes it: `done(5, 50)` and `reply(1, ok(50))`; it releases;
  8–10. `c` reads the result, writes `release(2)` and `call(1, 5)` again, and hands its end
     `e₀⁺` to `t` (the channel's peer);
  11–12. `t` reads the release (the bound of `e₀⁻` becomes `2`) and the repeated call (queued),
     and removes the released result `done(5, 50)`;
  13. `t` drops the repeated call: its key is released, so it is not recorded again and nothing
     is written;
  14. `t`, now holding both ends of `e₀`, closes it: the record and the bound of its ends are
     dropped.

  Computed on the run: `result_released`, `duplicate_refused`, `channel_reclaimed`.
  Applications of the general theorems: program refinement (`programs`), the release bound of the witness
  (`release_bound`), and the Tool contract for the Tool on its retained history at the end of the run
  (`tool_satisfies_contract`), where `ClosedNotHeld` holds because the close is the Tool's last
  commit.
-/

import Entelia.SEL.Witness.ReleasingTool
import Entelia.SEL.Runs.Support

namespace Entelia.SEL.Runs.ReleaseLifetime

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.SEL Entelia.SEL.Witness

deriving instance DecidableEq for Entelia.SEL.Tool.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.ReleasingState

/-! ## Messages and types -/

abbrev E := ChannelName Nat Nat

/-- The caller's state: its phase and the results it read. -/
structure ClState where
  k : Nat
  got : List Nat
  deriving DecidableEq

abbrev TS := ReleasingState Nat E Nat Nat

/-- Messages: the two states, calls, replies and releases. -/
inductive Msg where
  | cl (x : ClState)
  | tool (x : TS)
  | call (κ q : Nat)
  | ok (κ r : Nat)
  | uncertain (κ : Nat)
  | release (n : Nat)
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

def Init : (τ : Ty) → St τ → Prop
  | .cl, x => x.k = 0 ∧ x.got = []
  | .tool, x => x.record = [] ∧ x.queue = [] ∧ x.low = []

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

/-- The Tool: `𝓕_T(s, q, s', r) ⟺ s' = s + 1 ∧ r = 10·q`, non-repeatable, every call accepted;
    `release(n)` releases every key below `n`. -/
def WT : ReleasingToolWitness E Msg Nat Nat Nat where
  F s q s' r := s' = s + 1 ∧ r = q * 10
  effectClass := .nonRepeatable
  protocol := protocol
  accepts _ _ _ := True
  releaseBelow
    | .release n => some n
    | _ => none
  okMessage := .ok
  uncertainMessage := .uncertain
  enc := toolEnc
  decode := toolDec

theorem replies : WT.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The witness keeps the released keys of each end as one bound (`Tool.ReleaseBound`). -/
theorem release_bound : WT.tool.ReleaseBound WT.low := WT.releaseBound

def clEnc (x : ClState) : D := mk [.cl x]

def call15 : Msg := .call 1 5
def ok150 : Msg := .ok 1 50
def rel2 : Msg := .release 2
def sg (μ : Msg) : D := MessageMultiset.single μ

/-- The second write of the caller: `release(2)` and `call(1, 5)` again. -/
def v2 : D := sg call15 + sg rel2

/-- The caller's script: what it writes at each phase, and whether it then hands its end back. -/
def script : Nat → Option (D × Bool)
  | 0 => some (sg call15, false)
  | 1 => some (v2, true)
  | _ => none

/-- The caller records the result of every `ok` reply it reads. -/
def ClState.record (x : ClState) : Msg → ClState
  | .ok _ r => ⟨x.k, r :: x.got⟩
  | _ => x

/-- The caller: its intake reads single messages and records results; a transition writes the
    next value of its script through `e₀⁺` and, at the end of the script, moves `e₀⁺` across
    itself to the Tool. -/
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
  T _ x o x' := ∃ v b, script x.k = some (v, b) ∧ x' = ⟨x.k + 1, x.got⟩ ∧
    o = [.compute (clEnc x + v), .write e0p (clEnc x) v] ++ cond b [.transfer e0p e0p] []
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
        rintro _ x o _ v e σ ⟨_, b, _, _, rfl⟩ hs
        cases b <;> simp at hs
      no_read := by
        rintro _ x o _ p u v ⟨_, b, _, _, rfl⟩ hs
        cases b <;> simp at hs }
  | .tool => ReleasingToolWitness.wellFormed toolDec_enc (fun x => typeOf_single_enc ⟨.tool, x⟩)
      (fun _ _ _ _ _ h => h)

/-- Program refinement for this instance: the caller and the Tool are Typed Program Model types. -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf instance_program_eq wellFormed

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def c0 : ClState := ⟨0, []⟩
def t0 : TS := ⟨0, [], [], []⟩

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

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

/-! ## The states along the run -/

def c1 : ClState := ⟨1, []⟩
def c1r : ClState := ⟨1, [50]⟩
def c2 : ClState := ⟨2, [50]⟩

def rec3 : List (Endpoint E × Nat × Tool.Entry Nat Nat) := [(e0n, 1, .done 5 50), (e0n, 1, .intent 5)]

def t1 : TS := ⟨0, [], [], [(e0n, 1, 5)]⟩
def t2 : TS := ⟨0, [(e0n, 1, .intent 5)], [], []⟩
def t3 : TS := ⟨1, rec3, [], []⟩
def t4 : TS := ⟨1, rec3, [(e0n, 2)], []⟩
def t5 : TS := ⟨1, rec3, [(e0n, 2)], [(e0n, 1, 5)]⟩
def t6 : TS := ⟨1, [], [(e0n, 2)], [(e0n, 1, 5)]⟩
def t7 : TS := ⟨1, [], [(e0n, 2)], []⟩
def t8 : TS := ⟨1, [], [], []⟩

/-! ## 1–3. The caller writes `call(1, 5)` -/

def ΛC0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, ΛC0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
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
    Or.inr ⟨sg call15, false, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C1.1⟩⟩

theorem realized_C1 : Execution ℓ k0.M 0 tC1 (applyPath k0.M tC1) :=
  ⟨by simp [tC1], ⟨⟨clEnc c0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨clEnc c0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creC 0 0 0 lwC1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC1) (r := some ΛC1) rfl (by decide) committable_C1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C1⟩ ⟨creC, realized_C1, by decide, rfl, rfl⟩ ⟨ΛC1, viewAfterCommit_id _, rfl⟩
    (by simp [tC1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creC none }

theorem step3 : CEMStep ℓ M0 s2 (.release creC 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 4–7. The Tool records `intent(5)`, then completes it -/

def ΛT0 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creT (some ⟨1, 1, 0, ΛT0, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creT 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creT) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛT0_data : ΛT0.data = toolEnc t0 := by decide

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
    Or.inr (Or.inr (Or.inl ⟨e0n, 1, 5, [], rfl, rfl, by decide, (by decide : ownerOf k1.M e0n = some 1), rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_T1.1⟩⟩
  refine StandardProgram.Intake.channel (P := WT.program I Ty.tool) (x1 := t1) ⟨e0n, call15, rfl⟩
    ⟨e0n, call15, rfl, Or.inr (Or.inl ⟨1, 5, rfl, trivial, rfl⟩)⟩ ?_
  exact .nil _ _

theorem realized_T1 : Execution ℓ k1.M 1 tT1 (applyPath k1.M tT1) :=
  ⟨by simp [tT1], ⟨⟨by decide, by decide, toolEnc t0, by decide⟩, by decide,
    ⟨toolEnc t0 + sg call15, by decide, trivial⟩, rfl, ⟨toolEnc t1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creT 1 1 0 lwT1) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT1) (r := some ΛT1) rfl (by decide) committable_T1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_T1⟩ ⟨creT, realized_T1, by decide, rfl, rfl⟩ ⟨ΛT1, viewAfterCommit_id _, rfl⟩
    (by simp [tT1, PrescribedNames, allocatedName])

theorem ΛT1_data : ΛT1.data = toolEnc t2 := rfl

def lwT2 : List (LocalStep E D) :=
  [.compute (toolEnc t3 + sg ok150), .write e0n (toolEnc t3) (sg ok150), .compute (toolEnc t3)]
def ΛT2 : LocalView E D := lrun ΛT1 lwT2
def tT2 : List (GlobalStep Nat E D) :=
  [.compute 1 (toolEnc t3 + sg ok150), .write e0n (toolEnc t3) (sg ok150), .compute 1 (toolEnc t3)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tT2, k2.J ++ [⟨k2.η, creT, tT2, none⟩], k2.η⟩
def s6 : S := { s5 with k := k3, right := setAt s5.right creT (some ⟨1, 1, 2, ΛT2, 1⟩) }

theorem committable_T2 : LocalExecutionAtCount ℓ 1 ΛT1 lwT2 (some ΛT2) :=
  ⟨⟨by simp [lwT2], trivial, ⟨(by decide : ownerOf k1.M e0n = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwT2] at h⟩

theorem tool_conforms_2 : (WT.program I Ty.tool).Translation ΛT1 lwT2 :=
  ⟨t2, by rw [ΛT1_data]; exact toolDec_enc t2, Or.inr ⟨[], ΛT1, t2, [], _, t3, [.compute (toolEnc t3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, 5, 1, 50, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_T2.1⟩⟩

theorem realized_T2 : Execution ℓ k2.M 1 tT2 (applyPath k2.M tT2) :=
  ⟨by simp [tT2], ⟨⟨toolEnc t2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨toolEnc t3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step6 : CEMStep ℓ M0 s5 (.commit creT 1 1 1 lwT2) s6 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT2) (r := some ΛT2) rfl (by decide) committable_T2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_T2⟩ ⟨creT, realized_T2, by decide, rfl, rfl⟩ ⟨ΛT2, viewAfterCommit_id _, rfl⟩
    (by simp [tT2, PrescribedNames, allocatedName])

def s7 : S := { s6 with right := setAt s6.right creT none }

theorem step7 : CEMStep ℓ M0 s6 (.release creT 1 1) s7 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 8–10. The caller reads the result, releases the key, repeats the call and hands its end back -/

def ΛC2 : LocalView E D := observe k3 0
def s8 : S :=
  { s7 with right := setAt s7.right creC (some ⟨0, 2, 0, ΛC2, 3⟩), issued := fun y => s7.issued y ∨ y = 2 }

theorem step8 : CEMStep ℓ M0 s7 (.acquire creC 0 2) s8 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC2_data : ΛC2.data = clEnc c1 := by decide

def lwC2 : List (LocalStep E D) :=
  [.read e0p 0 (sg ok150), .compute (clEnc c1r), .compute (clEnc c1r + v2),
    .write e0p (clEnc c1r) v2, .transfer e0p e0p, .compute (clEnc c2)]
def ΛC3 : LocalView E D := lrun ΛC2 lwC2
def tC2 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg ok150), .compute 0 (clEnc c1r), .compute 0 (clEnc c1r + v2),
    .write e0p (clEnc c1r) v2, .transfer e0p e0p 1, .compute 0 (clEnc c2)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tC2, k3.J ++ [⟨k3.η, creC, tC2, none⟩], k3.η⟩
def s9 : S := { s8 with k := k4, right := setAt s8.right creC (some ⟨0, 2, 1, ΛC3, 3⟩) }

theorem committable_C2 : LocalExecutionAtCount ℓ 0 ΛC2 lwC2 (some ΛC3) :=
  ⟨⟨by simp [lwC2], ⟨(by decide : ownerOf k3.M e0p = some 0), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k3.M e0p = some 0), rfl⟩,
    ⟨(by decide : ownerOf k3.M e0p = some 0), (by decide : ownerOf k3.M e0p = some 0)⟩, trivial, rfl⟩,
    fun h => by simp [lwC2] at h⟩

theorem caller_conforms_2 : clP.Translation ΛC2 lwC2 := by
  refine ⟨c1, by rw [ΛC2_data]; rfl, Or.inr ⟨lwC2.take 2, lrun ΛC2 (lwC2.take 2), c1r,
    [.channel e0p (sg ok150)], _, c2, [.compute (clEnc c2)], ?_,
    Or.inr ⟨v2, true, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C2.1⟩⟩
  exact StandardProgram.Intake.channel (P := clP) (x1 := c1r) ⟨e0p, ok150, rfl⟩ ⟨e0p, ok150, rfl, rfl⟩ (.nil _ _)

theorem realized_C2 : Execution ℓ k3.M 0 tC2 (applyPath k3.M tC2) :=
  ⟨by simp [tC2], ⟨⟨by decide, by decide, clEnc c1, by decide⟩, by decide,
    ⟨clEnc c1 + sg ok150, by decide, trivial⟩, rfl, ⟨clEnc c1r, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨clEnc c1r, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step9 : CEMStep ℓ M0 s8 (.commit creC 0 2 0 lwC2) s9 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC2) (r := some ΛC3) rfl (by decide) committable_C2
    ⟨⟨rfl, rfl, rfl, rfl, 1, rfl, rfl, rfl⟩, realized_C2⟩ ⟨creC, realized_C2, by decide, rfl, rfl⟩
    ⟨ΛC3, viewAfterCommit_id _, rfl⟩ (by simp [tC2, PrescribedNames, allocatedName])

def s10 : S := { s9 with right := setAt s9.right creC none }

theorem step10 : CEMStep ℓ M0 s9 (.release creC 0 2) s10 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 11–12. The Tool reads the release and the repeated call, and removes the released result -/

def ΛT3 : LocalView E D := observe k4 1
def s11 : S :=
  { s10 with right := setAt s10.right creT (some ⟨1, 3, 0, ΛT3, 4⟩), issued := fun y => s10.issued y ∨ y = 3 }

theorem step11 : CEMStep ℓ M0 s10 (.acquire creT 1 3) s11 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creT) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛT3_data : ΛT3.data = toolEnc t3 := by decide

def lwT3 : List (LocalStep E D) :=
  [.read e0n (sg call15) (sg rel2), .compute (toolEnc t4), .read e0n 0 (sg call15), .compute (toolEnc t5),
    .compute (toolEnc t6)]
def ΛT4 : LocalView E D := lrun ΛT3 lwT3
def tT3 : List (GlobalStep Nat E D) :=
  [.read e0p (sg call15) (sg rel2), .compute 1 (toolEnc t4), .read e0p 0 (sg call15), .compute 1 (toolEnc t5),
    .compute 1 (toolEnc t6)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tT3, k4.J ++ [⟨k4.η, creT, tT3, none⟩], k4.η⟩
def s12 : S := { s11 with k := k5, right := setAt s11.right creT (some ⟨1, 3, 1, ΛT4, 4⟩) }

theorem committable_T3 : LocalExecutionAtCount ℓ 0 ΛT3 lwT3 (some ΛT4) :=
  ⟨⟨by simp [lwT3], ⟨(by decide : ownerOf k4.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k4.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwT3] at h⟩

theorem tool_conforms_3 : (WT.program I Ty.tool).Translation ΛT3 lwT3 := by
  refine ⟨t3, by rw [ΛT3_data]; exact toolDec_enc t3, Or.inr ⟨lwT3.take 4, lrun ΛT3 (lwT3.take 4), t5,
    [.channel e0n (sg rel2), .channel e0n (sg call15)], [], t6, [.compute (toolEnc t6)], ?_,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, 5, 50, rfl, by decide, rfl, by decide⟩)))))),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_T3.1⟩⟩
  refine StandardProgram.Intake.channel (P := WT.program I Ty.tool) (x1 := t4) ⟨e0n, rel2, rfl⟩
    ⟨e0n, rel2, rfl, Or.inr (Or.inr ⟨2, rfl, by decide⟩)⟩ ?_
  refine StandardProgram.Intake.channel (P := WT.program I Ty.tool) (x1 := t5) ⟨e0n, call15, rfl⟩
    ⟨e0n, call15, rfl, Or.inr (Or.inl ⟨1, 5, rfl, trivial, rfl⟩)⟩ ?_
  exact .nil _ _

theorem realized_T3 : Execution ℓ k4.M 1 tT3 (applyPath k4.M tT3) :=
  ⟨by simp [tT3], ⟨⟨by decide, by decide, toolEnc t3, by decide⟩, by decide,
    ⟨toolEnc t3 + sg rel2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, toolEnc t4, by decide⟩, by decide,
    ⟨toolEnc t4 + sg call15, by decide, trivial⟩, rfl, ⟨toolEnc t5, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step12 : CEMStep ℓ M0 s11 (.commit creT 1 3 0 lwT3) s12 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT3) (r := some ΛT4) rfl (by decide) committable_T3
    ⟨⟨congrArg (fun u => GlobalStep.read e0p u (sg rel2))
      (by decide : sg call15 = sg call15 + arrivals s11.k.J 4 creT (identities M0 s11.k.J).channel e0n),
      rfl, rfl, rfl, rfl, rfl⟩, realized_T3⟩ ⟨creT, realized_T3, by decide, rfl, rfl⟩
    ⟨ΛT4, viewAfterCommit_id _, rfl⟩ (by simp [tT3, PrescribedNames, allocatedName])

/-- Computed: the release raised the bound of `e₀⁻` to `2`, the released result `done(5, 50)`
    of key `1` is removed, and the repeated call is queued. -/
theorem result_released : k5.M.2.lookup 1 = some (toolEnc t6) ∧ recordOf e0n 1 t3.record = some (.done 5 50) ∧
    recordOf e0n 1 t6.record = none ∧ lowOf e0n t6.low = 2 ∧ WT.low (toolEnc t6) e0n = 2 :=
  ⟨by decide, rfl, rfl, rfl, by rw [ReleasingToolWitness.low_of WT (show WT.decode (toolEnc t6) = some t6 from toolDec_enc t6)]; rfl⟩

/-! ## 13. The Tool drops the repeated call -/

theorem ΛT4_data : ΛT4.data = toolEnc t6 := rfl

def lwT4 : List (LocalStep E D) := [.compute (toolEnc t7)]
def ΛT5 : LocalView E D := lrun ΛT4 lwT4
def tT4 : List (GlobalStep Nat E D) := [.compute 1 (toolEnc t7)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tT4, k5.J ++ [⟨k5.η, creT, tT4, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creT (some ⟨1, 3, 2, ΛT5, 4⟩) }

theorem committable_T4 : LocalExecutionAtCount ℓ 1 ΛT4 lwT4 (some ΛT5) :=
  ⟨⟨by simp [lwT4], trivial, rfl⟩, fun h => by simp [lwT4] at h⟩

theorem tool_conforms_4 : (WT.program I Ty.tool).Translation ΛT4 lwT4 :=
  ⟨t6, by rw [ΛT4_data]; exact toolDec_enc t6, Or.inr ⟨[], ΛT4, t6, [], [], t7, [.compute (toolEnc t7)], .nil _ _,
    Or.inr (Or.inl ⟨(e0n, 1, 5), [], rfl, rfl, rfl⟩), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_T4.1⟩⟩

theorem realized_T4 : Execution ℓ k5.M 1 tT4 (applyPath k5.M tT4) :=
  ⟨by simp [tT4], ⟨⟨toolEnc t6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creT 1 3 1 lwT4) s13 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT4) (r := some ΛT5) rfl (by decide) committable_T4
    ⟨⟨rfl, rfl⟩, realized_T4⟩ ⟨creT, realized_T4, by decide, rfl, rfl⟩ ⟨ΛT5, viewAfterCommit_id _, rfl⟩
    (by simp [tT4, PrescribedNames, allocatedName])

/-- Computed: the repeated `call(1, 5)` is refused: its key is released (`1 < 2`), it is not
    recorded again, and no reply is written for it. -/
theorem duplicate_refused : k6.M.2.lookup 1 = some (toolEnc t7) ∧ 1 < lowOf e0n t7.low ∧
    recordOf e0n 1 t7.record = none ∧ t7.queue = [] ∧ (observe k6 1).incoming e0p = 0 :=
  ⟨by decide, by decide, rfl, rfl, by decide⟩

/-! ## 14. The Tool closes the channel and reclaims its ends -/

theorem ΛT5_data : ΛT5.data = toolEnc t7 := rfl

def lwT5 : List (LocalStep E D) := [.close e0, .compute (toolEnc t8)]
def ΛT6 : LocalView E D := lrun ΛT5 lwT5
def tT5 : List (GlobalStep Nat E D) := [.close e0, .compute 1 (toolEnc t8)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tT5, k6.J ++ [⟨k6.η, creT, tT5, none⟩], k6.η⟩
def s14 : S := { s13 with k := k7, right := setAt s13.right creT (some ⟨1, 3, 3, ΛT6, 4⟩) }

theorem committable_T5 : LocalExecutionAtCount ℓ 2 ΛT5 lwT5 (some ΛT6) :=
  ⟨⟨by simp [lwT5], ⟨(by decide : ownerOf k4.M e0p = some 1), (by decide : ownerOf k4.M e0n = some 1),
    (by decide : (observe k4 1).incoming e0p = 0), by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwT5] at h⟩

theorem tool_conforms_5 : (WT.program I Ty.tool).Translation ΛT5 lwT5 :=
  ⟨t7, by rw [ΛT5_data]; exact toolDec_enc t7, Or.inr ⟨[], ΛT5, t7, [], _, t8, [.compute (toolEnc t8)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e0, fun _ _ _ => rfl, rfl, by decide⟩)))))), Or.inl ⟨rfl, by simp⟩, rfl, _,
    committable_T5.1⟩⟩

theorem realized_T5 : Execution ℓ k6.M 1 tT5 (applyPath k6.M tT5) :=
  ⟨by simp [tT5], ⟨⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨toolEnc t7, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step14 : CEMStep ℓ M0 s13 (.commit creT 1 3 2 lwT5) s14 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tT5) (r := some ΛT6) rfl (by decide) committable_T5
    ⟨⟨rfl, rfl, rfl⟩, realized_T5⟩ ⟨creT, realized_T5, by decide, rfl, rfl⟩ ⟨ΛT6, viewAfterCommit_id _, rfl⟩
    (by simp [tT5, PrescribedNames, allocatedName])

/-- Computed: the channel `e₀` is gone, and the Tool's record, bounds and queue are empty: the
    release bound of `e₀⁻`, kept while the end lived, is dropped with it. -/
theorem channel_reclaimed : e0 ∉ k7.M.1.L ∧ k7.M.2.lookup 1 = some (toolEnc t8) ∧
    t8.record = [] ∧ t8.low = [] ∧ t8.queue = [] ∧ lowOf e0n t7.low = 2 :=
  ⟨by decide, by decide, rfl, rfl, rfl, rfl⟩

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creC 0 0, s1⟩,
   ⟨s1, .commit creC 0 0 0 lwC1, s2⟩,
   ⟨s2, .release creC 0 0, s3⟩,
   ⟨s3, .acquire creT 1 1, s4⟩,
   ⟨s4, .commit creT 1 1 0 lwT1, s5⟩,
   ⟨s5, .commit creT 1 1 1 lwT2, s6⟩,
   ⟨s6, .release creT 1 1, s7⟩,
   ⟨s7, .acquire creC 0 2, s8⟩,
   ⟨s8, .commit creC 0 2 0 lwC2, s9⟩,
   ⟨s9, .release creC 0 2, s10⟩,
   ⟨s10, .acquire creT 1 3, s11⟩,
   ⟨s11, .commit creT 1 3 0 lwT3, s12⟩,
   ⟨s12, .commit creT 1 3 1 lwT4, s13⟩,
   ⟨s13, .commit creT 1 3 2 lwT5, s14⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8,
    rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The Tool contract on the run (an application of the general theorem) -/

/-- The Tool's retained history at the end of the run: its five commits. -/
theorem histT : retainedHistory creT tr =
    [⟨4, 1, ΛT0, lwT1⟩, ⟨5, 2, ΛT1, lwT2⟩, ⟨11, 4, ΛT3, lwT3⟩, ⟨12, 5, ΛT4, lwT4⟩, ⟨13, 6, ΛT5, lwT5⟩] := rfl

/-- No view after the close holds an end of `e₀`: the close is the Tool's last commit. -/
theorem closedNotHeld : ReleasingToolWitness.ClosedNotHeld (retainedHistory creT tr) := by
  intro i j ci cj p hij hi hj hc _
  rw [histT] at hi hj
  have hj5 : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
  rcases i with _ | _ | _ | _ | i
  all_goals simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi
  all_goals first | omega | skip
  all_goals subst hi; have hm := hc.mem; simp [lwT1, lwT2, lwT3, lwT4] at hm

/-- **The Tool contract on the run**: the releasing Tool satisfies its contract on its retained history
    at the end of the run, through the release, the refusal and the close
    (`ReleasingToolWitness.satisfies_contract`). -/
theorem tool_satisfies_contract : WT.tool.Contract (retainedHistory creT tr) := by
  have hl := retained_linked coreRun valid_M0 tr.length (Nat.le_refl _) creT
  rw [List.take_length] at hl
  have hl' := hl
  rw [histT] at hl'
  have hd := hl'.1
  rw [hd] at hl
  refine ReleasingToolWitness.satisfies_contract (I := I) (τ := Ty.tool) replies toolDec_enc
    (x00 := t0) (by rw [ΛT0_data]; exact toolDec_enc t0) rfl rfl hl ?_ closedNotHeld
  rw [histT]
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact tool_conforms_1
  · exact tool_conforms_2
  · exact tool_conforms_3
  · exact tool_conforms_4
  · exact tool_conforms_5

end Entelia.SEL.Runs.ReleaseLifetime
