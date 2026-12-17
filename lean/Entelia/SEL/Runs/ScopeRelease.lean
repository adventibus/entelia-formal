/-
  Entelia-SEL — Run: a narrowed scope reclaimed with its channel (`spec/sel.md`: the Workspace
  contract, scope attenuation, Formalization choices)

  A Concrete Execution Model run of a client and a Workspace. The client asks for a narrower scope;
  the Workspace dups across the client's connection, records the scope of its new end `f⁻` and hands
  `f⁺` over; the client releases its key and hands `f⁺` back; the Workspace closes `f` and removes
  the released result and the scope of `f⁻`.

  The Workspace contract is proved on the retained history (`contract`) and `scope_attenuation` is
  applied after the removal (`set_once`, `attenuated`). Removing a scope while its channel is open and
  recording one for a closed channel are refused (`early_removal_refused`, `reuse_refused`). The
  executors' data name a phase each; that a Standard Program realizes a Workspace is
  `Witness/Workspace.lean`.
-/

import Entelia.SEL.Proofs.ScopeAttenuation
import Entelia.SEL.Runs.Support

namespace Entelia.SEL.Runs.ScopeRelease

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.TypedProgram
open Entelia.CEM Entelia.Core Entelia.SEL

/-! ## Messages, channels and the initial configuration -/

abbrev E := ChannelName Nat Nat

/-- Messages: the states of the client and the Workspace (one phase each), the call
    `call(narrow({1}))`, its reply `narrowed(e)` and its release. -/
inductive Msg where
  | client (n : Nat)
  | workspace (n : Nat)
  | call
  | ok (e : Endpoint E)
  | release
  deriving DecidableEq

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

abbrev ℓ : D → D → Prop := fun _ _ => True

def sg (μ : Msg) : D := MessageMultiset.single μ

def e0 : E := .initial 0
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩

/-- The channel of the narrowed access: the canonical name `(1, 0, 2)`. -/
def f : E := .allocated 1 0 2
def fP : Endpoint E := ⟨f, .pos⟩
def fN : Endpoint E := ⟨f, .neg⟩

def C0 : D := sg (.client 0)
def C1 : D := sg (.client 1)
def C2 : D := sg (.client 2)
def W0 : D := sg (.workspace 0)
def W1 : D := sg (.workspace 1)
def W2 : D := sg (.workspace 2)

def call1 : Msg := .call
def ok1 : Msg := .ok fP
def release1 : Msg := .release

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def M0 : RawState4 Nat E D :=
  (g0.addChannelOrient .pos e0 0 1, (FinMap.single 0 C0).insert 1 W0)

def creC : ExecutorIdentity Nat := .initial 0
def creW : ExecutorIdentity Nat := .initial 1

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e0 := by simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  subst hc
  cases s <;> simp [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] <;> decide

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

/-! ## The transitions -/

def Λ1 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, Λ1, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ1_data : Λ1.data = C0 := by decide

/-! ### The client asks for a narrower scope -/

def lw1 : List (LocalStep E D) :=
  [.compute (C1 + sg call1), .write e0p (C1) (sg call1)]
def V1 : LocalView E D := lrun Λ1 lw1
def t1 : List (GlobalStep Nat E D) :=
  [.compute 0 (C1 + sg call1), .write e0p (C1) (sg call1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M t1, k0.J ++ [⟨k0.η, creC, t1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creC (some ⟨0, 0, 1, V1, 0⟩) }

theorem committable1 : LocalExecutionAtCount ℓ 0 Λ1 lw1 (some V1) :=
  ⟨⟨by simp [lw1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, rfl⟩, fun h => by simp [lw1] at h⟩

theorem realized1 : Execution ℓ k0.M 0 t1 (applyPath k0.M t1) :=
  ⟨by simp [t1], ⟨⟨C0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creC 0 0 0 lw1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := t1) (r := some V1) rfl (by decide) committable1
    ⟨⟨rfl, rfl, rfl⟩, realized1⟩ ⟨creC, realized1, by decide, rfl, rfl⟩ ⟨V1, viewAfterCommit_id _, rfl⟩
    (by simp [t1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creC none }

theorem step3 : CEMStep ℓ M0 s2 (.release creC 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def Λ4 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creW (some ⟨1, 1, 0, Λ4, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creW 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creW) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ4_data : Λ4.data = W0 := by decide

theorem fresh_f : ¬ Λ4.KnowsChannel f := by
  rintro ⟨s, h⟩
  cases s <;> simp only [Λ4, observe] at h <;> revert h <;> decide

/-! ### The service dups across `e₀⁻`, records the scope of its new end `f⁻` and replies `narrowed(f⁺)` -/

def lw2 : List (LocalStep E D) :=
  [.read e0n 0 (sg call1), .duplicate e0n f .neg, .compute (W1 + sg ok1), .write e0n (W1) (sg ok1)]
def V2 : LocalView E D := lrun Λ4 lw2
def t2 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg call1), .duplicate 1 0 e0n f .neg, .compute 1 (W1 + sg ok1), .write e0n (W1) (sg ok1)]
def k2 : EMState Nat E D := ⟨applyPath k1.M t2, k1.J ++ [⟨k1.η, creW, t2, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creW (some ⟨1, 1, 1, V2, 1⟩) }

theorem committable2 : LocalExecutionAtCount ℓ 0 Λ4 lw2 (some V2) :=
  ⟨⟨by simp [lw2], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, ⟨(by decide : ownerOf k1.M e0n = some 1), fresh_f⟩, trivial, ⟨Or.inl (Or.inl (by decide : ownerOf k1.M e0n = some 1)), rfl⟩, rfl⟩, fun h => by simp [lw2] at h⟩

theorem realized2 : Execution ℓ k1.M 1 t2 (applyPath k1.M t2) :=
  ⟨by simp [t2], ⟨⟨by decide, by decide, W0, by decide⟩, by decide, ⟨by decide, by decide, by decide, by decide⟩, rfl, ⟨W0 + sg call1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creW 1 1 0 lw2) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := t2) (r := some V2) rfl (by decide) committable2
    ⟨⟨rfl, 0, f, rfl, rfl, rfl, (setAt_id_self f).symm⟩, realized2⟩ ⟨creW, realized2, by decide, rfl, rfl⟩ ⟨V2, viewAfterCommit_id _, rfl⟩
    (by simp [t2, PrescribedNames, allocatedName, f])

def s6 : S := { s5 with right := setAt s5.right creW none }

theorem step6 : CEMStep ℓ M0 s5 (.release creW 1 1) s6 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def Λ7 : LocalView E D := observe k2 0
def s7 : S :=
  { s6 with right := setAt s6.right creC (some ⟨0, 2, 0, Λ7, 2⟩), issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s6 (.acquire creC 0 2) s7 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ7_data : Λ7.data = C1 := by decide

/-! ### The client releases its key and hands `f⁺` back -/

def lw3 : List (LocalStep E D) :=
  [.read e0p 0 (sg ok1), .compute (C2 + sg release1), .write e0p (C2) (sg release1), .transfer fP e0p]
def V3 : LocalView E D := lrun Λ7 lw3
def t3 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg ok1), .compute 0 (C2 + sg release1), .write e0p (C2) (sg release1), .transfer fP e0p 1]
def k3 : EMState Nat E D := ⟨applyPath k2.M t3, k2.J ++ [⟨k2.η, creC, t3, none⟩], k2.η⟩
def s8 : S := { s7 with k := k3, right := setAt s7.right creC (some ⟨0, 2, 1, V3, 2⟩) }

theorem committable3 : LocalExecutionAtCount ℓ 0 Λ7 lw3 (some V3) :=
  ⟨⟨by simp [lw3], ⟨(by decide : ownerOf k2.M e0p = some 0), by decide⟩, trivial, ⟨(by decide : ownerOf k2.M e0p = some 0), rfl⟩, ⟨(by decide : ownerOf k2.M fP = some 0), (by decide : ownerOf k2.M e0p = some 0)⟩, rfl⟩, fun h => by simp [lw3] at h⟩

theorem realized3 : Execution ℓ k2.M 0 t3 (applyPath k2.M t3) :=
  ⟨by simp [t3], ⟨⟨by decide, by decide, C1, by decide⟩, by decide, ⟨C1 + sg ok1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨by decide, by decide, by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creC 0 2 0 lw3) s8 :=
  CEMStep.commit (a := 0) (ρ := id) (t := t3) (r := some V3) rfl (by decide) committable3
    ⟨⟨rfl, rfl, rfl, 1, rfl, rfl⟩, realized3⟩ ⟨creC, realized3, by decide, rfl, rfl⟩ ⟨V3, viewAfterCommit_id _, rfl⟩
    (by simp [t3, PrescribedNames, allocatedName])

def s9 : S := { s8 with right := setAt s8.right creC none }

theorem step9 : CEMStep ℓ M0 s8 (.release creC 0 2) s9 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def Λ10 : LocalView E D := observe k3 1
def s10 : S :=
  { s9 with right := setAt s9.right creW (some ⟨1, 3, 0, Λ10, 3⟩), issued := fun y => s9.issued y ∨ y = 3 }

theorem step10 : CEMStep ℓ M0 s9 (.acquire creW 1 3) s10 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creW) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ10_data : Λ10.data = W1 := by decide

/-! ### The service closes `f` and removes the released result and the scope of `f⁻` -/

def lw4 : List (LocalStep E D) :=
  [.read e0n 0 (sg release1), .close f, .compute (W2)]
def V4 : LocalView E D := lrun Λ10 lw4
def t4 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg release1), .close f, .compute 1 (W2)]
def k4 : EMState Nat E D := ⟨applyPath k3.M t4, k3.J ++ [⟨k3.η, creW, t4, none⟩], k3.η⟩
def s11 : S := { s10 with k := k4, right := setAt s10.right creW (some ⟨1, 3, 1, V4, 3⟩) }

theorem committable4 : LocalExecutionAtCount ℓ 0 Λ10 lw4 (some V4) :=
  ⟨⟨by simp [lw4], ⟨(by decide : ownerOf k3.M e0n = some 1), by decide⟩, ⟨(by decide : ownerOf k3.M ⟨f, .pos⟩ = some 1), (by decide : ownerOf k3.M ⟨f, .neg⟩ = some 1), by decide, by decide⟩, trivial, rfl⟩, fun h => by simp [lw4] at h⟩

theorem realized4 : Execution ℓ k3.M 1 t4 (applyPath k3.M t4) :=
  ⟨by simp [t4], ⟨⟨by decide, by decide, W1, by decide⟩, by decide, ⟨by decide, by decide, by decide, by decide⟩, by decide, ⟨W1 + sg release1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step11 : CEMStep ℓ M0 s10 (.commit creW 1 3 0 lw4) s11 :=
  CEMStep.commit (a := 1) (ρ := id) (t := t4) (r := some V4) rfl (by decide) committable4
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized4⟩ ⟨creW, realized4, by decide, rfl, rfl⟩ ⟨V4, viewAfterCommit_id _, rfl⟩
    (by simp [t4, PrescribedNames, allocatedName])

/-! ## The run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creC 0 0, s1⟩,
   ⟨s1, .commit creC 0 0 0 lw1, s2⟩,
   ⟨s2, .release creC 0 0, s3⟩,
   ⟨s3, .acquire creW 1 1, s4⟩,
   ⟨s4, .commit creW 1 1 0 lw2, s5⟩,
   ⟨s5, .release creW 1 1, s6⟩,
   ⟨s6, .acquire creC 0 2, s7⟩,
   ⟨s7, .commit creC 0 2 0 lw3, s8⟩,
   ⟨s8, .release creC 0 2, s9⟩,
   ⟨s9, .acquire creW 1 3, s10⟩,
   ⟨s10, .commit creW 1 3 0 lw4, s11⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9, rfl, step10, rfl, step11, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The Workspace as its contract reads it -/

/-- The record entry of the client's key in phase `n`: the narrowing result in phase `1`. -/
def entry : Nat → Option (Tool.Entry (Workspace.Request Nat Nat) (Workspace.Result E Nat Nat))
  | 1 => some (.done (.narrow 1) (.narrowed fP))
  | _ => none

def stateOf (n : Nat) : Tool.State Nat E Unit (Workspace.Request Nat Nat) (Workspace.Result E Nat Nat) :=
  ⟨0, fun cb _ => if cb = e0n then entry n else none⟩

/-- The scope record in phase `n`: `2` for the client's end `e₀⁻`, and in phase `1` also `1` for the
    narrowed end `f⁻`. -/
def scopesOf (n : Nat) (e : Endpoint E) : Option Nat :=
  if e = e0n then some 2 else if e = fN ∧ n = 1 then some 1 else none

/-- The Workspace service: scope `n` permits the operations below `n`. -/
def WS : Workspace E Msg Nat Unit Nat Nat Nat Nat where
  scopes := ⟨fun a b => a ≤ b, fun _ => Nat.le_refl _, fun _ _ _ => Nat.le_trans, fun o σ => o < σ⟩
  Fop _ _ _ _ := True
  Fissue _ _ _ _ := True
  credentialFor k σ := k = σ
  effectClass := .idempotent
  decode := fun d => match MessageMultiset.theOnly d with
    | some (.workspace n) => some (stateOf n)
    | _ => none
  scopeRecord := fun d => match MessageMultiset.theOnly d with
    | some (.workspace n) => some (scopesOf n)
    | _ => none
  protocol := ⟨fun μ => match μ with | .call => some ((), .narrow 1) | _ => none,
    fun μ => match μ with | .ok e => some ((), .ok (.narrowed e)) | _ => none⟩
  accepts _ _ _ := True
  releases μ _ := μ = .release
  released d cb _ := cb = e0n ∧ d = W2

theorem compatible : WS.scopes.Compatible := fun _ _ _ hle hw => Nat.lt_of_lt_of_le hw hle

/-! ## The contract on the run -/

/-- The end of the run. -/
abbrev T : Nat := tr.length

theorem histW : retainedHistory creW (tr.take T) = [⟨4, 1, Λ4, lw2⟩, ⟨10, 3, Λ10, lw4⟩] := rfl

def phase : Nat → D
  | 0 => W0
  | 1 => W1
  | _ => W2

/-- The Workspace's commit `k` takes it from phase `k` to phase `k + 1`. -/
theorem states {k : Nat} {cm : CommittedExecution E D} (hk : (retainedHistory creW (tr.take T))[k]? = some cm) :
    k < 2 ∧ cm.view.data = phase k ∧ WS.tool.viewState cm = some (stateOf k) ∧
      WS.tool.finalState cm = some (stateOf (k + 1)) ∧ WS.viewScopes cm = some (scopesOf k) ∧
      WS.finalScopes cm = some (scopesOf (k + 1)) ∧
      ∃ Λ', commitFinalView cm = some Λ' ∧ Λ'.data = phase (k + 1) := by
  rw [histW] at hk
  rcases k with _ | _ | k
  · cases hk; exact ⟨by decide, Λ4_data, rfl, rfl, rfl, rfl, _, rfl, rfl⟩
  · cases hk; exact ⟨by decide, Λ10_data, rfl, rfl, rfl, rfl, _, rfl, rfl⟩
  · cases hk

theorem record_at (n : Nat) (κ : Unit) : (stateOf n).record e0n κ = entry n := by
  show (if e0n = e0n then entry n else none) = entry n
  exact ite_eq_left rfl
theorem record_other {cb : Endpoint E} (h : cb ≠ e0n) (n : Nat) (κ : Unit) : (stateOf n).record cb κ = none := ite_eq_right h

theorem no_intent (n : Nat) (cb : Endpoint E) (κ : Unit) (q : Workspace.Request Nat Nat) :
    (stateOf n).record cb κ ≠ some (.intent q) := by
  by_cases hcb : cb = e0n
  · subst hcb; rw [record_at]; rcases n with _ | _ | n <;> intro h <;> cases h
  · rw [record_other hcb]; intro h; cases h

/-- A recorded result is the narrowing's, in phase `1`. -/
theorem done_only {n : Nat} {cb : Endpoint E} {κ : Unit} {q : Workspace.Request Nat Nat} {r : Workspace.Result E Nat Nat}
    (h : (stateOf n).record cb κ = some (.done q r)) : n = 1 ∧ cb = e0n ∧ q = .narrow 1 ∧ r = .narrowed fP := by
  by_cases hcb : cb = e0n
  · subst hcb; rw [record_at] at h
    rcases n with _ | _ | n <;> cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [record_other hcb] at h; cases h

theorem not_released {k : Nat} (hk : k < 2) : phase k ≠ W2 := by
  rcases k with _ | _ | k
  · show W0 ≠ W2; decide
  · show W1 ≠ W2; decide
  · exact absurd hk (Nat.not_lt.2 (Nat.le_add_left 2 k))

/-- The last commit closes `f`. -/
theorem closes_f : Tool.ClosesChannel (⟨10, 3, Λ10, lw4⟩ : CommittedExecution E D) fN := by
  refine ⟨1, rfl, fun j hj => ?_⟩
  obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
  exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem first_keeps_open (cb : Endpoint E) : ¬ Tool.ClosesChannel (⟨4, 1, Λ4, lw2⟩ : CommittedExecution E D) cb := by
  intro h; have hm := h.mem; simp [lw2] at hm

theorem read_call : ReadOccurrence (retainedHistory creW (tr.take T)) ⟨(0, 0), call1, 0⟩ e0n := ⟨0, _, rfl, by decide⟩
theorem read_release : ReadOccurrence (retainedHistory creW (tr.take T)) ⟨(1, 0), release1, 0⟩ e0n := ⟨0, _, rfl, by decide⟩

theorem final_released {k : Nat} {cm : CommittedExecution E D} (hk : (retainedHistory creW (tr.take T))[k]? = some cm)
    {cb : Endpoint E} {κ : Unit} (h : WS.tool.FinalReleased cm cb κ) : cb = e0n ∧ k = 1 := by
  obtain ⟨hlt, -, -, -, -, -, Λ', hf, hd⟩ := states hk
  obtain ⟨Λ, hf', hcb, hS⟩ := h
  rw [hf] at hf'; cases hf'
  refine ⟨hcb, ?_⟩
  rcases k with _ | _ | k
  · exact absurd (hd.symm.trans hS) (not_released (k := 1) (by decide))
  · rfl
  · exact absurd hlt (Nat.not_lt.2 (Nat.le_add_left 2 k))

/-- **The Tool contract**: the released narrowing result is removed in the commit that reads the
    release. -/
theorem tool_contract : WS.tool.Contract (retainedHistory creW (tr.take T)) where
  decode cm hm := by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨-, -, hv, hf, -, -, Λ', hf', -⟩ := states hk
    refine ⟨⟨_, hv⟩, fun Λ hΛ => ?_⟩
    rw [hf'] at hΛ; cases hΛ
    simp only [Tool.finalState, hf', Option.bind_some] at hf
    exact ⟨_, hf⟩
  monotone := by
    intro k cm st st' hk hv hf cb κ
    obtain ⟨hlt, hd, hv', hf', -, -, Λ', hΛ', hd'⟩ := states hk
    rw [hv'] at hv; rw [hf'] at hf; cases hv; cases hf
    refine ⟨fun h => absurd (hd.symm.trans h.2) (not_released hlt), fun h => ?_, fun q r h => ?_,
      fun q h => absurd h (no_intent _ _ _ _), fun _ e he => ?_⟩
    · obtain ⟨rfl, rfl⟩ := final_released hk h
      exact .inr ⟨⟨(1, 0), release1, 0⟩, read_release, rfl, rfl⟩
    · obtain ⟨rfl, rfl, -, -⟩ := done_only h
      exact .inr ⟨record_at 2 κ, .inl ⟨Λ', hΛ', rfl, hd'⟩⟩
    · cases e with
      | intent q => exact absurd he (no_intent _ _ _ _)
      | done q r =>
        obtain ⟨h1, rfl, rfl, -⟩ := done_only he
        obtain rfl : k = 0 := Nat.succ.inj h1
        refine ⟨fun i ci hi _ => absurd hi (Nat.not_lt_zero _), fun h => absurd (hd.symm.trans h.2) (not_released hlt), fun h => ?_,
          ⟨(0, 0), call1, 0⟩, read_call, rfl, Nat.le_refl _⟩
        cases (final_released hk h).2
  grounded := by
    intro cb mo κ r hw hr
    obtain ⟨d, v, hst, hc⟩ := hw
    rw [histW] at hst
    rcases mo with ⟨⟨k, i⟩, μ, c⟩
    rcases k with _ | _ | k
    · rcases i with _ | _ | _ | _ | i <;> cases hst
      have hμ : μ = ok1 := by
        have h : 0 < [ok1].count μ := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
        rw [List.count_singleton] at h
        by_cases he : ok1 = μ
        · exact he.symm
        · simp [he] at h
      subst hμ; cases hr
      exact ⟨⟨(0, 0), call1, 0⟩, .narrow 1, read_call, rfl, Nat.zero_le _, ⟨_, rfl, trivial⟩, _, rfl, _, rfl, record_at 1 ()⟩
    · rcases i with _ | _ | _ | i <;> cases hst
    · cases hst
  introduced := by
    intro cm hm st st' hv hf cb κ q r hd _
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨-, -, hv', hf', -⟩ := states hk
    rw [hv'] at hv; rw [hf'] at hf; cases hv; cases hf
    obtain ⟨-, -, rfl, rfl⟩ := done_only hd
    exact ⟨rfl, fun h => by cases h⟩
  uncertain := by
    intro mo cb κ _ hr
    rcases mo with ⟨_, μ, _⟩
    cases μ <;> cases hr

/-- A commit of the run that introduces a result is the first, and the result is the narrowing's. -/
theorem introduces_only {cm : CommittedExecution E D} {k : Nat} (hk : (retainedHistory creW (tr.take T))[k]? = some cm)
    {cb : Endpoint E} {κ : Unit} {q : Workspace.Request Nat Nat} {r : Workspace.Result E Nat Nat} (h : WS.Introduces cm cb κ q r) :
    k = 0 ∧ cb = e0n ∧ q = .narrow 1 ∧ r = .narrowed fP := by
  obtain ⟨st, st', -, hf, hd, -⟩ := h
  rw [(states hk).2.2.2.1] at hf; cases hf
  obtain ⟨h1, h2⟩ := done_only hd
  exact ⟨Nat.succ.inj h1, h2⟩

theorem introduces_first : WS.Introduces (⟨4, 1, Λ4, lw2⟩ : CommittedExecution E D) e0n () (.narrow 1) (.narrowed fP) :=
  ⟨stateOf 0, stateOf 1, rfl, rfl, record_at 1 (), fun q r h => by cases (done_only h).1⟩

/-- **Scope retention on the run**: the scope of `f⁻` is set by the first commit and removed by the
    second, which closes `f`; the scope of `e₀⁻`, whose channel stays open, is kept. -/
theorem scopes_kept : WS.ScopeRecordKept (retainedHistory creW (tr.take T)) := by
  intro k cm sc sc' hk hv hf
  obtain ⟨hlt, -, -, -, hv', hf', -⟩ := states hk
  rw [hv'] at hv; rw [hf'] at hf; cases hv; cases hf
  rcases k with _ | _ | k
  · rw [histW] at hk; cases hk
    refine ⟨fun e σ h => .inl ?_, fun e σ h h' => ?_⟩
    · unfold scopesOf at h ⊢
      by_cases he : e = e0n
      · rw [ite_eq_left he] at h ⊢; exact h
      · rw [ite_eq_right he, ite_eq_right (fun h => by cases h.2)] at h; cases h
    · unfold scopesOf at h h'
      by_cases he : e = e0n
      · rw [ite_eq_left he] at h; cases h
      · rw [ite_eq_right he] at h'
        by_cases hf : e = fN
        · subst hf
          rw [ite_eq_left ⟨rfl, rfl⟩] at h'; cases h'
          exact ⟨fun i ci hi _ => absurd hi (Nat.not_lt_zero _), 1, e0n, f, .neg, (), rfl, rfl, introduces_first⟩
        · rw [ite_eq_right (fun h => hf h.1)] at h'; cases h'
  · refine ⟨fun e σ h => ?_, fun e σ h h' => ?_⟩
    · unfold scopesOf at h ⊢
      by_cases he : e = e0n
      · rw [ite_eq_left he] at h ⊢; exact .inl h
      · rw [ite_eq_right he] at h
        by_cases hf : e = fN
        · subst hf
          exact .inr ⟨rfl, 1, _, Nat.le_refl _, rfl, closes_f⟩
        · rw [ite_eq_right (fun h => hf h.1)] at h; cases h
    · unfold scopesOf at h h'
      by_cases he : e = e0n
      · rw [ite_eq_left he] at h; cases h
      · rw [ite_eq_right he, ite_eq_right (fun h => by cases h.2)] at h'; cases h'
  · exact absurd hlt (Nat.not_lt.2 (Nat.le_add_left 2 k))

/-- **The Workspace contract on the run**: the Tool contract and the Workspace clauses, through the
    removal.
-/
theorem contract : WS.Contract (retainedHistory creW (tr.take T)) where
  tool := tool_contract
  scopesDecode cm hm := by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨-, -, -, -, hv, hf, Λ', hf', -⟩ := states hk
    refine ⟨⟨_, hv⟩, fun Λ hΛ => ?_⟩
    rw [hf'] at hΛ; cases hΛ
    simp only [Workspace.finalScopes, hf', Option.bind_some] at hf
    exact ⟨_, hf⟩
  kept := scopes_kept
  narrowing := by
    intro k cm hk cb κ σ' eb h
    obtain ⟨rfl, rfl, h1, h2⟩ := introduces_only hk h
    cases h1; cases h2
    rw [histW] at hk; cases hk
    exact ⟨⟨1, f, .neg, rfl, rfl, scopesOf 0, scopesOf 1, 2, rfl, rfl, rfl, rfl, (by decide : 1 ≤ 2)⟩,
      ⟨(0, 0), call1, 0⟩, read_call, rfl, Nat.le_refl _, _, rfl, trivial⟩
  operations := by
    intro cm hm cb κ o r h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    cases (introduces_only hk h).2.2.1
  attachment := by
    intro cm hm cb κ σ' r h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    cases (introduces_only hk h).2.2.1

theorem linked : Linked (some W0) (retainedHistory creW (tr.take T)) := by
  have hl := retained_linked coreRun valid_M0 T (Nat.le_refl _) creW
  have hl' := hl
  rw [histW] at hl'
  have hd := hl'.1
  rw [hd] at hl
  exact Λ4_data ▸ hl

/-! ## What the run shows -/

/-- Computed: at the end the channel `f` is gone and the Workspace's data record neither the
    narrowing result nor the scope of `f⁻`, which the data before the close recorded; the scope of
    `e₀⁻` remains. -/
theorem scope_reclaimed :
    f ∉ k4.M.1.L ∧ k4.M.2.lookup 1 = some W2 ∧ scopesOf 1 fN = some 1 ∧ scopesOf 2 fN = none ∧
      (stateOf 2).record e0n () = none ∧ scopesOf 2 e0n = some 2 :=
  ⟨by decide, by decide, rfl, rfl, record_at 2 (), rfl⟩

/-- **The scope of `f⁻` is set once**, over the whole history and although it has been removed
    (`scope_attenuation`). -/
theorem set_once {i : Nat} {cm : CommittedExecution E D} {σ : Nat}
    (hi : (retainedHistory creW (tr.take T))[i]? = some cm) (h : WS.SetsScope cm fN σ) : i = 0 :=
  (scope_attenuation WS _ _ _ linked rfl contract).1 i 0 cm ⟨4, 1, Λ4, lw2⟩ fN σ 1 hi (by rw [histW]; rfl) h
    ⟨scopesOf 0, scopesOf 1, rfl, rfl, rfl, rfl⟩

/-- Every scope ever recorded on the run is below the initial scope `2` (`scope_attenuation`). -/
theorem attenuated {k : Nat} {cm : CommittedExecution E D} {sc : Endpoint E → Option Nat} {e : Endpoint E} {σ : Nat}
    (hk : (retainedHistory creW (tr.take T))[k]? = some cm) (hf : WS.finalScopes cm = some sc) (h : sc e = some σ) : σ ≤ 2 := by
  obtain ⟨-, e0', σ0, h0, hle⟩ := ((scope_attenuation WS _ _ _ linked rfl contract).2 k cm hk).1 sc hf e σ h
  change scopesOf 0 e0' = some σ0 at h0
  unfold scopesOf at h0
  by_cases he : e0' = e0n
  · rw [ite_eq_left he] at h0; cases h0; exact hle
  · rw [ite_eq_right he, ite_eq_right (fun h => by cases h.2)] at h0; cases h0

/-- **Refused**: removing the scope of `f⁻` while `f` is open. -/
theorem early_removal_refused :
    ¬ WS.ScopeRecordKept [⟨4, 1, Λ4, lw2⟩, ⟨10, 3, Λ10, [.compute W2]⟩] := by
  intro h
  rcases (h 1 _ (scopesOf 1) (scopesOf 2) rfl rfl rfl).1 fN 1 rfl with h | ⟨-, i, ci, hi, hci, hcl⟩
  · cases h
  · rcases i with _ | _ | i
    · cases hci; exact first_keeps_open fN hcl
    · cases hci; have hm := hcl.mem; simp at hm
    · cases hci

/-- **Refused**: recording a scope for `f⁻` again after `f` was closed. -/
theorem reuse_refused (cm : CommittedExecution E D) (hv : WS.viewScopes cm = some (scopesOf 2))
    (hf : WS.finalScopes cm = some (scopesOf 1)) :
    ¬ WS.ScopeRecordKept [⟨4, 1, Λ4, lw2⟩, ⟨10, 3, Λ10, lw4⟩, cm] := by
  intro h
  exact ((h 2 cm _ _ rfl hv hf).2 fN 1 rfl rfl).1 1 _ (by decide) rfl closes_f

end Entelia.SEL.Runs.ScopeRelease
