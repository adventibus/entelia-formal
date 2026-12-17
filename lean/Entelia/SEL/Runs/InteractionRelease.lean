/-
  Entelia-SEL — Run: a reclaimed interaction, a delegated response and what an observer keeps
  (`spec/sel.md`: the User Interaction contract, response correctness, formalization choices)

  A Concrete Execution Model run of an asker, a User Interaction service and alice's User executor, which
  lets bob respond. The asker calls `ask(10)`; the service records it under a new identity `ι₁` and
  prompts; the User executor admits bob's input and, in a later commit, writes the response on its
  delegated connection; the service resolves `ι₁` with `(bob, 7)`, replies, and tells the outcome on
  `ι₁`; the User executor records what it read; the asker releases its key; and the service removes
  the entry together with its identity and responder.

  The contracts (`service_contract`, `user_contract`) are proved on the retained histories, and the
  general theorems are applied at the end of the run, when the service no longer records the
  interaction: its only resolution (`resolved_once`), the delegated authorization
  (`authorized_by_delegation`), and the source of the outcome the User executor still shows
  (`shown_outcome_grounded`). The executors' data name a phase each; that a Standard Program
  realizes such a service is `Witness/UserInteraction.lean`.
-/

import Entelia.SEL.Proofs.InteractionCorrectness
import Entelia.SEL.Runs.Support

namespace Entelia.SEL.Runs.InteractionRelease

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.SEL

/-! ## Messages, channels and the initial configuration -/

abbrev E := ChannelName Nat Nat

/-- Messages: the states of the asker, the service and the User executor (one phase each), the call
    `call(q)`, its reply, its release, the prompt, the delegated response and the outcome told on
    an identity. -/
inductive Msg where
  | asker (n : Nat)
  | service (n : Nat)
  | user (n : Nat)
  | call (q : Nat)
  | ok (r : Nat)
  | release
  | prompt (q : Nat)
  | resp (ι : E) (u r : Nat)
  | notice (q u r : Nat)
  deriving DecidableEq

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

abbrev ℓ : D → D → Prop := fun _ _ => True

def sg (μ : Msg) : D := MessageMultiset.single μ

def e0 : E := .initial 0
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1 : E := .initial 1
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩

/-- The identity the service allocates: the canonical name `(1, 0, 2)`. -/
def ι1 : E := .allocated 1 0 2
def ι1p : Endpoint E := ⟨ι1, .pos⟩
def ι1n : Endpoint E := ⟨ι1, .neg⟩

def A0 : D := sg (.asker 0)
def A1 : D := sg (.asker 1)
def A2 : D := sg (.asker 2)
def S0 : D := sg (.service 0)
def S1 : D := sg (.service 1)
def S2 : D := sg (.service 2)
def S3 : D := sg (.service 3)
def U0 : D := sg (.user 0)
def U1 : D := sg (.user 1)
def U2 : D := sg (.user 2)
def U3 : D := sg (.user 3)

def call1 : Msg := .call 10
def prompt1 : Msg := .prompt 10
def resp1 : Msg := .resp ι1 2 7
def ok1 : Msg := .ok 7
def notice1 : Msg := .notice 10 2 7
def release1 : Msg := .release

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def M0 : RawState4 Nat E D :=
  ((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 2 1,
    ((FinMap.single 0 A0).insert 1 S0).insert 2 U0)

def creA : ExecutorIdentity Nat := .initial 0
def creS : ExecutorIdentity Nat := .initial 1
def creU : ExecutorIdentity Nat := .initial 2

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e1 ∨ c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  rcases hc with rfl | rfl <;> cases s <;>
    simp [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] <;> decide

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e0
  · subst hc; cases sg <;> rfl
  · by_cases hc1 : c = e1
    · subst hc1; cases sg <;> rfl
    · rw [dite_eq_right]
      intro h
      have : c = e1 ∨ c = e0 := by
        simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h
      rcases this with h | h
      · exact hc1 h
      · exact hc h

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

/-! ## The transitions -/

def Λ1 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creA (some ⟨0, 0, 0, Λ1, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creA 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ1_data : Λ1.data = A0 := by decide

/-! ### The asker writes `call(10)` -/

def lw1 : List (LocalStep E D) :=
  [.compute (A1 + sg call1), .write e0p (A1) (sg call1)]
def V1 : LocalView E D := lrun Λ1 lw1
def t1 : List (GlobalStep Nat E D) :=
  [.compute 0 (A1 + sg call1), .write e0p (A1) (sg call1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M t1, k0.J ++ [⟨k0.η, creA, t1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creA (some ⟨0, 0, 1, V1, 0⟩) }

theorem committable1 : LocalExecutionAtCount ℓ 0 Λ1 lw1 (some V1) :=
  ⟨⟨by simp [lw1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, rfl⟩, fun h => by simp [lw1] at h⟩

theorem realized1 : Execution ℓ k0.M 0 t1 (applyPath k0.M t1) :=
  ⟨by simp [t1], ⟨⟨A0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creA 0 0 0 lw1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := t1) (r := some V1) rfl (by decide) committable1
    ⟨⟨rfl, rfl, rfl⟩, realized1⟩ ⟨creA, realized1, by decide, rfl, rfl⟩ ⟨V1, viewAfterCommit_id _, rfl⟩
    (by simp [t1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creA none }

theorem step3 : CEMStep ℓ M0 s2 (.release creA 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def Λ4 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creS (some ⟨1, 1, 0, Λ4, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creS 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creS) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ4_data : Λ4.data = S0 := by decide

theorem fresh_ι1 : ¬ Λ4.KnowsChannel ι1 := by
  rintro ⟨s, h⟩
  cases s <;> simp only [Λ4, observe] at h <;> revert h <;> decide

/-! ### The service records `intent(10)` under the new identity `ι₁` and writes the prompt on it -/

def lw2 : List (LocalStep E D) :=
  [.read e0n 0 (sg call1), .duplicate e1n ι1 .pos, .compute (S1 + sg prompt1), .write ι1p (S1) (sg prompt1)]
def V2 : LocalView E D := lrun Λ4 lw2
def t2 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg call1), .duplicate 1 2 e1n ι1 .pos, .compute 1 (S1 + sg prompt1), .write ι1p (S1) (sg prompt1)]
def k2 : EMState Nat E D := ⟨applyPath k1.M t2, k1.J ++ [⟨k1.η, creS, t2, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creS (some ⟨1, 1, 1, V2, 1⟩) }

theorem committable2 : LocalExecutionAtCount ℓ 0 Λ4 lw2 (some V2) :=
  ⟨⟨by simp [lw2], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, ⟨(by decide : ownerOf k1.M e1n = some 1), fresh_ι1⟩, trivial, ⟨Or.inl (Or.inr rfl), rfl⟩, rfl⟩, fun h => by simp [lw2] at h⟩

theorem realized2 : Execution ℓ k1.M 1 t2 (applyPath k1.M t2) :=
  ⟨by simp [t2], ⟨⟨by decide, by decide, S0, by decide⟩, by decide, ⟨by decide, by decide, by decide, by decide⟩, rfl, ⟨S0 + sg call1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creS 1 1 0 lw2) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := t2) (r := some V2) rfl (by decide) committable2
    ⟨⟨rfl, 2, ι1, rfl, rfl, rfl, (setAt_id_self ι1).symm⟩, realized2⟩ ⟨creS, realized2, by decide, rfl, rfl⟩ ⟨V2, viewAfterCommit_id _, rfl⟩
    (by simp [t2, PrescribedNames, allocatedName, ι1])

def s6 : S := { s5 with right := setAt s5.right creS none }

theorem step6 : CEMStep ℓ M0 s5 (.release creS 1 1) s6 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def Λ7 : LocalView E D := observe k2 2
def s7 : S :=
  { s6 with right := setAt s6.right creU (some ⟨2, 2, 0, Λ7, 2⟩), issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s6 (.acquire creU 2 2) s7 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ7_data : Λ7.data = U0 := by decide

/-! ### The User executor reads the prompt and admits bob's input -/

def lw3 : List (LocalStep E D) :=
  [.read ι1n 0 (sg prompt1), .compute (U1)]
def V3 : LocalView E D := lrun Λ7 lw3
def t3 : List (GlobalStep Nat E D) :=
  [.read ι1p 0 (sg prompt1), .compute 2 (U1)]
def k3 : EMState Nat E D := ⟨applyPath k2.M t3, k2.J ++ [⟨k2.η, creU, t3, none⟩], k2.η⟩
def s8 : S := { s7 with k := k3, right := setAt s7.right creU (some ⟨2, 2, 1, V3, 2⟩) }

theorem committable3 : LocalExecutionAtCount ℓ 0 Λ7 lw3 (some V3) :=
  ⟨⟨by simp [lw3], ⟨(by decide : ownerOf k2.M ι1n = some 2), by decide⟩, trivial, rfl⟩, fun h => by simp [lw3] at h⟩

theorem realized3 : Execution ℓ k2.M 2 t3 (applyPath k2.M t3) :=
  ⟨by simp [t3], ⟨⟨by decide, by decide, U0, by decide⟩, by decide, ⟨U0 + sg prompt1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creU 2 2 0 lw3) s8 :=
  CEMStep.commit (a := 2) (ρ := id) (t := t3) (r := some V3) rfl (by decide) committable3
    ⟨⟨rfl, rfl, rfl⟩, realized3⟩ ⟨creU, realized3, by decide, rfl, rfl⟩ ⟨V3, viewAfterCommit_id _, rfl⟩
    (by simp [t3, PrescribedNames, allocatedName])

/-! ### In a later commit it writes the response `(ι₁, bob, 7)` -/

def lw4 : List (LocalStep E D) :=
  [.compute (U2 + sg resp1), .write e1p (U2) (sg resp1)]
def V4 : LocalView E D := lrun V3 lw4
def t4 : List (GlobalStep Nat E D) :=
  [.compute 2 (U2 + sg resp1), .write e1p (U2) (sg resp1)]
def k4 : EMState Nat E D := ⟨applyPath k3.M t4, k3.J ++ [⟨k3.η, creU, t4, none⟩], k3.η⟩
def s9 : S := { s8 with k := k4, right := setAt s8.right creU (some ⟨2, 2, 2, V4, 2⟩) }

theorem committable4 : LocalExecutionAtCount ℓ 1 V3 lw4 (some V4) :=
  ⟨⟨by simp [lw4], trivial, ⟨(by decide : ownerOf k3.M e1p = some 2), rfl⟩, rfl⟩, fun h => by simp [lw4] at h⟩

theorem realized4 : Execution ℓ k3.M 2 t4 (applyPath k3.M t4) :=
  ⟨by simp [t4], ⟨⟨U1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step9 : CEMStep ℓ M0 s8 (.commit creU 2 2 1 lw4) s9 :=
  CEMStep.commit (a := 2) (ρ := id) (t := t4) (r := some V4) rfl (by decide) committable4
    ⟨⟨rfl, rfl, rfl⟩, realized4⟩ ⟨creU, realized4, by decide, rfl, rfl⟩ ⟨V4, viewAfterCommit_id _, rfl⟩
    (by simp [t4, PrescribedNames, allocatedName])

def s10 : S := { s9 with right := setAt s9.right creU none }

theorem step10 : CEMStep ℓ M0 s9 (.release creU 2 2) s10 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def Λ11 : LocalView E D := observe k4 1
def s11 : S :=
  { s10 with right := setAt s10.right creS (some ⟨1, 3, 0, Λ11, 4⟩), issued := fun y => s10.issued y ∨ y = 3 }

theorem step11 : CEMStep ℓ M0 s10 (.acquire creS 1 3) s11 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creS) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ11_data : Λ11.data = S1 := by decide

/-! ### The service resolves `ι₁`, replies to the asker and tells the outcome on `ι₁` -/

def lw5 : List (LocalStep E D) :=
  [.read e1n 0 (sg resp1), .compute (S2 + sg ok1), .write e0n (S2) (sg ok1), .compute (S2 + sg notice1), .write ι1p (S2) (sg notice1)]
def V5 : LocalView E D := lrun Λ11 lw5
def t5 : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg resp1), .compute 1 (S2 + sg ok1), .write e0n (S2) (sg ok1), .compute 1 (S2 + sg notice1), .write ι1p (S2) (sg notice1)]
def k5 : EMState Nat E D := ⟨applyPath k4.M t5, k4.J ++ [⟨k4.η, creS, t5, none⟩], k4.η⟩
def s12 : S := { s11 with k := k5, right := setAt s11.right creS (some ⟨1, 3, 1, V5, 4⟩) }

theorem committable5 : LocalExecutionAtCount ℓ 0 Λ11 lw5 (some V5) :=
  ⟨⟨by simp [lw5], ⟨(by decide : ownerOf k4.M e1n = some 1), by decide⟩, trivial, ⟨(by decide : ownerOf k4.M e0n = some 1), rfl⟩, trivial, ⟨(by decide : ownerOf k4.M ι1p = some 1), rfl⟩, rfl⟩, fun h => by simp [lw5] at h⟩

theorem realized5 : Execution ℓ k4.M 1 t5 (applyPath k4.M t5) :=
  ⟨by simp [t5], ⟨⟨by decide, by decide, S1, by decide⟩, by decide, ⟨S1 + sg resp1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨S2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step12 : CEMStep ℓ M0 s11 (.commit creS 1 3 0 lw5) s12 :=
  CEMStep.commit (a := 1) (ρ := id) (t := t5) (r := some V5) rfl (by decide) committable5
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized5⟩ ⟨creS, realized5, by decide, rfl, rfl⟩ ⟨V5, viewAfterCommit_id _, rfl⟩
    (by simp [t5, PrescribedNames, allocatedName])

def s13 : S := { s12 with right := setAt s12.right creS none }

theorem step13 : CEMStep ℓ M0 s12 (.release creS 1 3) s13 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def Λ14 : LocalView E D := observe k5 2
def s14 : S :=
  { s13 with right := setAt s13.right creU (some ⟨2, 4, 0, Λ14, 5⟩), issued := fun y => s13.issued y ∨ y = 4 }

theorem step14 : CEMStep ℓ M0 s13 (.acquire creU 2 4) s14 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ14_data : Λ14.data = U2 := by decide

/-! ### The User executor records the outcome it read -/

def lw6 : List (LocalStep E D) :=
  [.read ι1n 0 (sg notice1), .compute (U3)]
def V6 : LocalView E D := lrun Λ14 lw6
def t6 : List (GlobalStep Nat E D) :=
  [.read ι1p 0 (sg notice1), .compute 2 (U3)]
def k6 : EMState Nat E D := ⟨applyPath k5.M t6, k5.J ++ [⟨k5.η, creU, t6, none⟩], k5.η⟩
def s15 : S := { s14 with k := k6, right := setAt s14.right creU (some ⟨2, 4, 1, V6, 5⟩) }

theorem committable6 : LocalExecutionAtCount ℓ 0 Λ14 lw6 (some V6) :=
  ⟨⟨by simp [lw6], ⟨(by decide : ownerOf k5.M ι1n = some 2), by decide⟩, trivial, rfl⟩, fun h => by simp [lw6] at h⟩

theorem realized6 : Execution ℓ k5.M 2 t6 (applyPath k5.M t6) :=
  ⟨by simp [t6], ⟨⟨by decide, by decide, U2, by decide⟩, by decide, ⟨U2 + sg notice1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creU 2 4 0 lw6) s15 :=
  CEMStep.commit (a := 2) (ρ := id) (t := t6) (r := some V6) rfl (by decide) committable6
    ⟨⟨rfl, rfl, rfl⟩, realized6⟩ ⟨creU, realized6, by decide, rfl, rfl⟩ ⟨V6, viewAfterCommit_id _, rfl⟩
    (by simp [t6, PrescribedNames, allocatedName])

def s16 : S := { s15 with right := setAt s15.right creU none }

theorem step16 : CEMStep ℓ M0 s15 (.release creU 2 4) s16 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def Λ17 : LocalView E D := observe k6 0
def s17 : S :=
  { s16 with right := setAt s16.right creA (some ⟨0, 5, 0, Λ17, 6⟩), issued := fun y => s16.issued y ∨ y = 5 }

theorem step17 : CEMStep ℓ M0 s16 (.acquire creA 0 5) s17 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ17_data : Λ17.data = A1 := by decide

/-! ### The asker releases its key -/

def lw7 : List (LocalStep E D) :=
  [.compute (A2 + sg release1), .write e0p (A2) (sg release1)]
def V7 : LocalView E D := lrun Λ17 lw7
def t7 : List (GlobalStep Nat E D) :=
  [.compute 0 (A2 + sg release1), .write e0p (A2) (sg release1)]
def k7 : EMState Nat E D := ⟨applyPath k6.M t7, k6.J ++ [⟨k6.η, creA, t7, none⟩], k6.η⟩
def s18 : S := { s17 with k := k7, right := setAt s17.right creA (some ⟨0, 5, 1, V7, 6⟩) }

theorem committable7 : LocalExecutionAtCount ℓ 0 Λ17 lw7 (some V7) :=
  ⟨⟨by simp [lw7], trivial, ⟨(by decide : ownerOf k6.M e0p = some 0), rfl⟩, rfl⟩, fun h => by simp [lw7] at h⟩

theorem realized7 : Execution ℓ k6.M 0 t7 (applyPath k6.M t7) :=
  ⟨by simp [t7], ⟨⟨A1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step18 : CEMStep ℓ M0 s17 (.commit creA 0 5 0 lw7) s18 :=
  CEMStep.commit (a := 0) (ρ := id) (t := t7) (r := some V7) rfl (by decide) committable7
    ⟨⟨rfl, rfl, rfl⟩, realized7⟩ ⟨creA, realized7, by decide, rfl, rfl⟩ ⟨V7, viewAfterCommit_id _, rfl⟩
    (by simp [t7, PrescribedNames, allocatedName])

def s19 : S := { s18 with right := setAt s18.right creA none }

theorem step19 : CEMStep ℓ M0 s18 (.release creA 0 5) s19 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def Λ20 : LocalView E D := observe k7 1
def s20 : S :=
  { s19 with right := setAt s19.right creS (some ⟨1, 6, 0, Λ20, 7⟩), issued := fun y => s19.issued y ∨ y = 6 }

theorem step20 : CEMStep ℓ M0 s19 (.acquire creS 1 6) s20 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creS) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem Λ20_data : Λ20.data = S2 := by decide

/-! ### The service reads the release and removes the entry, with its identity and responder -/

def lw8 : List (LocalStep E D) :=
  [.read e0n 0 (sg release1), .compute (S3)]
def V8 : LocalView E D := lrun Λ20 lw8
def t8 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg release1), .compute 1 (S3)]
def k8 : EMState Nat E D := ⟨applyPath k7.M t8, k7.J ++ [⟨k7.η, creS, t8, none⟩], k7.η⟩
def s21 : S := { s20 with k := k8, right := setAt s20.right creS (some ⟨1, 6, 1, V8, 7⟩) }

theorem committable8 : LocalExecutionAtCount ℓ 0 Λ20 lw8 (some V8) :=
  ⟨⟨by simp [lw8], ⟨(by decide : ownerOf k7.M e0n = some 1), by decide⟩, trivial, rfl⟩, fun h => by simp [lw8] at h⟩

theorem realized8 : Execution ℓ k7.M 1 t8 (applyPath k7.M t8) :=
  ⟨by simp [t8], ⟨⟨by decide, by decide, S2, by decide⟩, by decide, ⟨S2 + sg release1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step21 : CEMStep ℓ M0 s20 (.commit creS 1 6 0 lw8) s21 :=
  CEMStep.commit (a := 1) (ρ := id) (t := t8) (r := some V8) rfl (by decide) committable8
    ⟨⟨rfl, rfl, rfl⟩, realized8⟩ ⟨creS, realized8, by decide, rfl, rfl⟩ ⟨V8, viewAfterCommit_id _, rfl⟩
    (by simp [t8, PrescribedNames, allocatedName])

/-! ## The run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creA 0 0, s1⟩,
   ⟨s1, .commit creA 0 0 0 lw1, s2⟩,
   ⟨s2, .release creA 0 0, s3⟩,
   ⟨s3, .acquire creS 1 1, s4⟩,
   ⟨s4, .commit creS 1 1 0 lw2, s5⟩,
   ⟨s5, .release creS 1 1, s6⟩,
   ⟨s6, .acquire creU 2 2, s7⟩,
   ⟨s7, .commit creU 2 2 0 lw3, s8⟩,
   ⟨s8, .commit creU 2 2 1 lw4, s9⟩,
   ⟨s9, .release creU 2 2, s10⟩,
   ⟨s10, .acquire creS 1 3, s11⟩,
   ⟨s11, .commit creS 1 3 0 lw5, s12⟩,
   ⟨s12, .release creS 1 3, s13⟩,
   ⟨s13, .acquire creU 2 4, s14⟩,
   ⟨s14, .commit creU 2 4 0 lw6, s15⟩,
   ⟨s15, .release creU 2 4, s16⟩,
   ⟨s16, .acquire creA 0 5, s17⟩,
   ⟨s17, .commit creA 0 5 0 lw7, s18⟩,
   ⟨s18, .release creA 0 5, s19⟩,
   ⟨s19, .acquire creS 1 6, s20⟩,
   ⟨s20, .commit creS 1 6 0 lw8, s21⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15, rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-- Every allocation of the run has its canonical name: the only one is `ι₁`. -/
theorem canonicalNames : CanonicalNamesAll tr := by
  intro cre st hst w x n lw hl r hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  all_goals cases hl
  all_goals first
    | (simp [CanonicalNames, localAllocatedName, lw1, lw3, lw4, lw5, lw6, lw7, lw8]; done)
    | skip
  obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creS = some ⟨1, 1, 0, Λ4, 1⟩))
  simp [CanonicalNames, localAllocatedName, lw2, ι1]

/-- The end of the run. -/
abbrev T : Nat := tr.length

/-! ## The commits of the run, by executor -/

theorem histS : retainedHistory creS (tr.take T) = [⟨4, 1, Λ4, lw2⟩, ⟨11, 4, Λ11, lw5⟩, ⟨20, 7, Λ20, lw8⟩] := rfl
theorem histU : retainedHistory creU (tr.take T) = [⟨7, 2, Λ7, lw3⟩, ⟨8, 3, V3, lw4⟩, ⟨14, 5, Λ14, lw6⟩] := rfl

/-- Every retained commit of the run, of any executor, is one of the eight. -/
theorem commits {cre : ExecutorIdentity Nat} {cm : CommittedExecution E D} (h : cm ∈ retainedHistory cre (tr.take T)) :
    (cre = creA ∧ (cm.steps = lw1 ∨ cm.steps = lw7)) ∨
    (cre = creS ∧ ((cm.view = Λ4 ∧ cm.steps = lw2) ∨ (cm.view = Λ11 ∧ cm.steps = lw5) ∨ (cm.view = Λ20 ∧ cm.steps = lw8))) ∨
    (cre = creU ∧ ((cm.view = Λ7 ∧ cm.steps = lw3) ∨ (cm.view = V3 ∧ cm.steps = lw4) ∨ (cm.view = Λ14 ∧ cm.steps = lw6))) := by
  obtain ⟨⟨st, w, x, n, r, hst, hl, hr, hv⟩, -⟩ := retained_commitsAt T h
  have hst := List.mem_of_getElem? hst
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  all_goals (injection hl with h1 h2 h3 h4 h5; subst h1; cases hr; rw [← hv, ← h5])
  all_goals simp

theorem eq_of_count {μ ν : Msg} (h : 0 < MessageMultiset.count μ (sg ν)) : μ = ν := by
  change 0 < [ν].count μ at h
  rw [List.count_singleton] at h
  by_cases he : ν = μ
  · exact he.symm
  · simp [he] at h

/-- Every message written in the run: the writer, the end and the message. -/
theorem writes {cre : ExecutorIdentity Nat} {cm : CommittedExecution E D} (h : cm ∈ retainedHistory cre (tr.take T))
    {p : Endpoint E} {μ : Msg} (hw : WritesMessage cm p μ) :
    (cre = creA ∧ p = e0p ∧ (μ = call1 ∨ μ = release1)) ∨
    (cre = creS ∧ cm.view = Λ4 ∧ cm.steps = lw2 ∧ p = ι1p ∧ μ = prompt1) ∨
    (cre = creS ∧ cm.view = Λ11 ∧ cm.steps = lw5 ∧ ((p = e0n ∧ μ = ok1) ∨ (p = ι1p ∧ μ = notice1))) ∨
    (cre = creU ∧ cm.view = V3 ∧ cm.steps = lw4 ∧ p = e1p ∧ μ = resp1) := by
  obtain ⟨i, d, v, hi, hμ⟩ := hw
  rcases commits h with ⟨rfl, hs | hs⟩ | ⟨rfl, ⟨hv, hs⟩ | ⟨hv, hs⟩ | ⟨hv, hs⟩⟩ | ⟨rfl, ⟨hv, hs⟩ | ⟨hv, hs⟩ | ⟨hv, hs⟩⟩
  all_goals rw [hs] at hi
  · rcases i with _ | _ | i <;> cases hi
    exact .inl ⟨rfl, rfl, .inl (eq_of_count hμ)⟩
  · rcases i with _ | _ | i <;> cases hi
    exact .inl ⟨rfl, rfl, .inr (eq_of_count hμ)⟩
  · rcases i with _ | _ | _ | _ | i <;> cases hi
    exact .inr (.inl ⟨rfl, hv, hs, rfl, eq_of_count hμ⟩)
  · rcases i with _ | _ | _ | _ | _ | i <;> cases hi
    · exact .inr (.inr (.inl ⟨rfl, hv, hs, .inl ⟨rfl, eq_of_count hμ⟩⟩))
    · exact .inr (.inr (.inl ⟨rfl, hv, hs, .inr ⟨rfl, eq_of_count hμ⟩⟩))
  · rcases i with _ | _ | i <;> cases hi
  · rcases i with _ | _ | i <;> cases hi
  · rcases i with _ | _ | i <;> cases hi
    exact .inr (.inr (.inr ⟨rfl, hv, hs, rfl, eq_of_count hμ⟩))
  · rcases i with _ | _ | i <;> cases hi

/-! ## The service and the User executor as their contracts read them -/

/-- An input: a credential, the identity it responds to and the answer. -/
structure Input where
  cred : Nat
  ident : E
  answer : Nat

/-- Credentials `1` and `2` verify to alice (`1`) and bob (`2`); every verified principal is allowed
    every response. -/
def authorization : ExternalAuthorization Nat Nat Unit E :=
  ⟨fun k => if k = 1 ∨ k = 2 then some (k, ()) else none, fun _ _ _ => True⟩

/-- The record entry of the call in phase `n`: none, the intent, the result, and none again once
    the key is released. -/
def entry : Nat → Option (Tool.Entry Nat Nat)
  | 1 => some (.intent 10)
  | 2 => some (.done 10 7)
  | _ => none

def stateOf (n : Nat) : Tool.State Nat E Unit Nat Nat := ⟨n, fun cb _ => if cb = e0n then entry n else none⟩

/-- The User Interaction service: one call end `e₀⁻`, one key; the identity is recorded in phases `1`
    and `2`, the responder in phase `2`, and nothing in phase `3`. Question `10` lets bob (`2`)
    answer, and alice and bob observe. -/
def UI : UserInteractionService E Msg Nat Unit Nat Nat Nat Input Nat Unit E where
  tool := {
    F := fun _ _ _ _ => True
    effectClass := .nonRepeatable
    decode := fun d => match MessageMultiset.theOnly d with
      | some (.service n) => some (stateOf n)
      | _ => none
    protocol := ⟨fun μ => match μ with | .call q => some ((), q) | _ => none,
      fun μ => match μ with | .ok r => some ((), .ok r) | _ => none⟩
    accepts := fun _ _ _ => True
    releases := fun μ _ => μ = .release
    released := fun d cb _ => cb = e0n ∧ d = S3 }
  mayRespond q u := q = 10 ∧ u = 2
  mayObserve q u := q = 10 ∧ (u = 1 ∨ u = 2)
  identity n cb _ := if cb = e0n ∧ (n = 1 ∨ n = 2) then some ι1 else none
  responder n cb _ := if cb = e0n ∧ n = 2 then some 2 else none
  evidence _ _ _ := none
  responseOf m := some (m.ident, m.answer)
  authorization := authorization
  cred := Input.cred
  respond ι := ι
  delegationEnd _ p := p = e1n
  response μ := match μ with | .resp ι u r => some (ι, u, r) | _ => none

/-- Bob's input. -/
def bobInput : Input := ⟨2, ι1, 7⟩

/-- The User executor of alice, who delegated responding to bob: it admits bob's input in its
    first commit and keeps it. It dispatches nothing to other executors. -/
def Ux : UserExecutor E Msg Nat Nat Unit E Unit Input Unit Unit Unit where
  authorization := authorization
  cred := Input.cred
  dec := Input.ident
  action _ := ()
  target _ := ()
  principal _ := some 1
  delegations _ u _ := u = 2
  delegate _ q := q
  record d _ := if d = U0 then none else some (.accepted bobInput)
  retired _ _ := False
  acknowledged _ _ := False
  acknowledges _ _ := False
  route _ _ _ := False
  lookups _ _ := none
  binding _ := none
  dispatch _ := none

theorem user_record_initial {κ : Unit} : Ux.record U0 κ = none := by
  show (if U0 = U0 then none else some (Ingress.Entry.accepted bobInput)) = none
  exact ite_eq_left rfl

/-- What a message read through `p` tells: an outcome, of the identity that is `p`'s own channel. -/
def announce (p : Endpoint E) : Msg → Option (UserInteractionService.Observation E Nat Nat Nat)
  | .notice q u r => some (.resolved p.channel q u r)
  | _ => none

/-- The outcome the User executor's data show. -/
def shown (d : D) (item : UserInteractionService.Observation E Nat Nat Nat) : Prop :=
  d = U3 ∧ item = .resolved ι1 10 2 7

/-! ## The contracts on the run -/

def phase : Nat → D
  | 0 => S0
  | 1 => S1
  | 2 => S2
  | _ => S3

/-- The service's commit `k` takes it from phase `k` to phase `k + 1`. -/
theorem service_states {k : Nat} {cm : CommittedExecution E D} (hk : (retainedHistory creS (tr.take T))[k]? = some cm) :
    k < 3 ∧ cm.view.data = phase k ∧ UI.tool.viewState cm = some (stateOf k) ∧
      UI.tool.finalState cm = some (stateOf (k + 1)) ∧ ∃ Λ', commitFinalView cm = some Λ' ∧ Λ'.data = phase (k + 1) := by
  rw [histS] at hk
  rcases k with _ | _ | _ | k
  · cases hk; exact ⟨by omega, Λ4_data, rfl, rfl, _, rfl, rfl⟩
  · cases hk; exact ⟨by omega, Λ11_data, rfl, rfl, _, rfl, rfl⟩
  · cases hk; exact ⟨by omega, Λ20_data, rfl, rfl, _, rfl, rfl⟩
  · simp at hk

theorem not_released {n : Nat} (hn : n < 3) : phase n ≠ S3 := by
  rcases n with _ | _ | _ | n
  · show S0 ≠ S3; decide
  · show S1 ≠ S3; decide
  · show S2 ≠ S3; decide
  · omega

theorem final_released {k : Nat} {cm : CommittedExecution E D} (hk : (retainedHistory creS (tr.take T))[k]? = some cm)
    {cb : Endpoint E} {κ : Unit} (h : UI.tool.FinalReleased cm cb κ) : cb = e0n ∧ k = 2 := by
  obtain ⟨hlt, -, -, -, Λ', hf, hd⟩ := service_states hk
  obtain ⟨Λ, hf', hcb, hS⟩ := h
  rw [hf] at hf'; cases hf'
  refine ⟨hcb, ?_⟩
  by_cases h3 : k + 1 < 3
  · have hS : Λ'.data = S3 := hS
    exact absurd (hd.symm.trans hS) (not_released h3)
  · omega

/-- No commit of the service closes a channel. -/
theorem service_no_close {i : Nat} {ci : CommittedExecution E D} (hi : (retainedHistory creS (tr.take T))[i]? = some ci)
    (cb : Endpoint E) : ¬ Tool.ClosesChannel ci cb := by
  intro hc
  have hm := hc.mem
  rw [histS] at hi
  rcases i with _ | _ | _ | i
  · cases hi; simp [lw2] at hm
  · cases hi; simp [lw5] at hm
  · cases hi; simp [lw8] at hm
  · simp at hi

theorem read_call : ReadOccurrence (retainedHistory creS (tr.take T)) ⟨(0, 0), call1, 0⟩ e0n := ⟨0, _, rfl, by decide⟩
theorem read_release : ReadOccurrence (retainedHistory creS (tr.take T)) ⟨(2, 0), release1, 0⟩ e0n := ⟨0, _, rfl, by decide⟩

theorem record_at (n : Nat) (κ : Unit) : (stateOf n).record e0n κ = entry n := by
  show (if e0n = e0n then entry n else none) = entry n
  exact ite_eq_left rfl
theorem record_other {cb : Endpoint E} (h : cb ≠ e0n) (n : Nat) (κ : Unit) : (stateOf n).record cb κ = none := ite_eq_right h

/-- **The Tool contract for the service**, with its result removed in the commit that reads the release. -/
theorem service_tool : UI.tool.Contract (retainedHistory creS (tr.take T)) where
  decode cm hm := by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨-, -, hv, hf, Λ', hf', -⟩ := service_states hk
    refine ⟨⟨_, hv⟩, fun Λ hΛ => ?_⟩
    rw [hf'] at hΛ; cases hΛ
    simp only [Tool.finalState, hf', Option.bind_some] at hf
    exact ⟨_, hf⟩
  monotone := by
    intro k cm st st' hk hv hf cb κ
    obtain ⟨hlt, hd, hv', hf', Λ', hΛ', hd'⟩ := service_states hk
    rw [hv'] at hv; rw [hf'] at hf; cases hv; cases hf
    have hnr : ¬ UI.tool.released cm.view.data cb κ := fun h => not_released hlt (hd.symm.trans h.2)
    refine ⟨fun h => absurd h hnr, fun h => ?_, ?_, ?_, ?_⟩
    · obtain ⟨rfl, rfl⟩ := final_released hk h
      exact .inr ⟨⟨(2, 0), release1, 0⟩, read_release, rfl, rfl⟩
    all_goals by_cases hcb : cb = e0n
    · subst hcb
      rw [record_at, record_at]
      rcases k with _ | _ | _ | k
      · intro q r h; cases h
      · intro q r h; cases h
      · exact fun q r _ => .inr ⟨rfl, .inl ⟨Λ', hΛ', rfl, hd'⟩⟩
      · exact absurd hlt (Nat.not_lt.2 (Nat.le_add_left 3 k))
    · rw [record_other hcb]; intro q r h; cases h
    · subst hcb
      rw [record_at, record_at]
      rcases k with _ | _ | _ | k
      · intro q h; cases h
      · intro q h; cases h; exact .inr ⟨7, rfl⟩
      · intro q h; cases h
      · exact absurd hlt (Nat.not_lt.2 (Nat.le_add_left 3 k))
    · rw [record_other hcb]; intro q h; cases h
    · subst hcb
      rw [record_at, record_at]
      rcases k with _ | _ | _ | k
      · intro _ e he
        cases he
        refine ⟨fun i ci hi _ => absurd hi (Nat.not_lt_zero _), hnr, fun h => ?_, ⟨(0, 0), call1, 0⟩, read_call, rfl, Nat.le_refl _⟩
        exact absurd (final_released hk h).2 (by omega)
      · intro h; cases h
      · intro h; cases h
      · exact absurd hlt (Nat.not_lt.2 (Nat.le_add_left 3 k))
    · rw [record_other hcb, record_other hcb]; intro _ e h; cases h
  grounded := by
    intro cb mo κ r hw hr
    obtain ⟨d, v, hst, hc⟩ := hw
    rw [histS] at hst
    rcases mo with ⟨⟨k, i⟩, μ, c⟩
    have hμ : ∀ ν, v = sg ν → μ = ν := fun ν hν => by subst hν; exact eq_of_count (Nat.lt_of_le_of_lt (Nat.zero_le _) hc)
    rcases k with _ | _ | _ | k
    · rcases i with _ | _ | _ | _ | i <;> cases hst
      obtain rfl := hμ _ rfl; cases hr
    · rcases i with _ | _ | _ | _ | _ | i <;> cases hst
      · obtain rfl := hμ _ rfl
        cases hr
        exact ⟨⟨(0, 0), call1, 0⟩, 10, read_call, rfl, Nat.zero_le _, ⟨_, rfl, trivial⟩, _, rfl, _, rfl, record_at 2 ()⟩
      · obtain rfl := hμ _ rfl; cases hr
    · rcases i with _ | _ | i <;> cases hst
    · cases hst
  introduced := by
    intro cm hm st st' hv hf cb κ q r hd hnd
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨hlt, -, hv', hf', -⟩ := service_states hk
    rw [hv'] at hv; rw [hf'] at hf; cases hv; cases hf
    refine ⟨trivial, fun _ => ?_⟩
    by_cases hcb : cb = e0n
    · subst hcb
      rw [record_at] at hd ⊢
      rcases k with _ | _ | _ | k
      · cases hd
      · cases hd; rfl
      · cases hd
      · exact absurd hlt (Nat.not_lt.2 (Nat.le_add_left 3 k))
    · rw [record_other hcb] at hd; cases hd
  uncertain := by
    intro mo cb κ _ hr
    rcases mo with ⟨_, μ, _⟩
    cases μ <;> cases hr

/-- **The User Interaction contract for the service**: the identity and the responder last as long as the
entry. -/
theorem service_contract : UI.Contract (retainedHistory creS (tr.take T)) where
  tool := service_tool
  nonRepeatable := rfl
  allocated := by
    intro cm hm st st' hv hf cb κ q h0 h1
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨hlt, -, hv', hf', -⟩ := service_states hk
    rw [hv'] at hv; rw [hf'] at hf; cases hv; cases hf
    by_cases hcb : cb = e0n
    · subst hcb
      rw [record_at] at h0 h1
      rcases k with _ | _ | _ | k
      · rw [histS] at hk; cases hk
        exact ⟨ι1, rfl, 1, .inl ⟨e1n, .pos, rfl⟩⟩
      · cases h0
      · cases h0
      · exact absurd hlt (Nat.not_lt.2 (Nat.le_add_left 3 k))
    · rw [record_other hcb] at h1; cases h1
  injective := by
    intro cm hm st' hf cb κ cb' κ' ι h1 h2 _ _
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨-, -, -, hf', -⟩ := service_states hk
    rw [hf'] at hf; cases hf
    have hcb : cb = e0n := Decidable.byContradiction (fun h => h1 (record_other h _ _))
    have hcb' : cb' = e0n := Decidable.byContradiction (fun h => h2 (record_other h _ _))
    exact ⟨hcb.trans hcb'.symm, rfl⟩
  kept := by
    intro cm hm st st' hv hf cb κ hne
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨hlt, -, hv', hf', -⟩ := service_states hk
    rw [hv'] at hv; rw [hf'] at hf; cases hv; cases hf
    by_cases hcb : cb = e0n
    · subst hcb
      rw [record_at] at hne ⊢
      rcases k with _ | _ | _ | k
      · exact ⟨fun h => absurd rfl h, fun q r h => by cases h⟩
      · exact ⟨fun _ => rfl, fun q r h => by cases h⟩
      · exact absurd rfl hne
      · exact absurd hlt (Nat.not_lt.2 (Nat.le_add_left 3 k))
    · exact absurd (record_other hcb _ _) hne
  admitted := by
    intro cm hm st st' hv hf cb κ q r hd hnd
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨hlt, -, hv', hf', -⟩ := service_states hk
    rw [hv'] at hv; rw [hf'] at hf; cases hv; cases hf
    by_cases hcb : cb = e0n
    · subst hcb
      rw [record_at] at hd
      rcases k with _ | _ | _ | k
      · cases hd
      · cases hd
        rw [histS] at hk; cases hk
        exact ⟨ι1, 2, rfl, rfl, ⟨rfl, rfl⟩, .inr ⟨e1n, resp1, rfl, ⟨0, 0, _, rfl, by decide⟩, rfl⟩⟩
      · cases hd
      · exact absurd hlt (Nat.not_lt.2 (Nat.le_add_left 3 k))
    · rw [record_other hcb] at hd; cases hd

theorem service_conforms : UI.Conforms (retainedHistory creS (tr.take T)) := by
  refine ⟨⟨S0, ?_, stateOf 0, rfl, fun cb κ => ?_⟩, service_contract⟩
  · have hl := retained_linked coreRun valid_M0 T (Nat.le_refl _) creS
    have hl' := hl
    rw [histS] at hl'
    have hd := hl'.1
    rw [hd] at hl
    exact Λ4_data ▸ hl
  · by_cases hcb : cb = e0n
    · subst hcb; exact record_at 0 κ
    · exact record_other hcb 0 κ

theorem user_linked : Linked (some U0) (retainedHistory creU (tr.take T)) := by
  have hl := retained_linked coreRun valid_M0 T (Nat.le_refl _) creU
  have hl' := hl
  rw [histU] at hl'
  have hd := hl'.1
  rw [hd] at hl
  exact Λ7_data ▸ hl

theorem user_states {cm : CommittedExecution E D} (hm : cm ∈ retainedHistory creU (tr.take T)) {Λ' : LocalView E D}
    (hf : commitFinalView cm = some Λ') :
    (cm.view.data = U0 ∧ Λ'.data = U1) ∨ (cm.view.data = U1 ∧ Λ'.data = U2) ∨
      (cm.view.data = U2 ∧ Λ'.data = U3 ∧ ReadsMessage cm ι1n notice1) := by
  rw [histU] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · cases hf; exact .inl ⟨Λ7_data, rfl⟩
  · cases hf; exact .inr (.inl ⟨rfl, rfl⟩)
  · cases hf; exact .inr (.inr ⟨Λ14_data, rfl, 0, 0, _, rfl, by decide⟩)

theorem user_final_ne {cm : CommittedExecution E D} (hm : cm ∈ retainedHistory creU (tr.take T)) {Λ' : LocalView E D}
    (hf : commitFinalView cm = some Λ') : Λ'.data ≠ U0 := by
  rcases user_states hm hf with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩ <;> rw [h] <;> decide

/-- **The User Executor contract for the User executor.** -/
theorem user_contract : Ux.Contract (retainedHistory creU (tr.take T)) where
  monotone := by
    intro cm hm Λ' hf κ
    have hne := user_final_ne hm hf
    have hfin : Ux.record Λ'.data κ = some (.accepted bobInput) := ite_eq_right hne
    refine ⟨fun m r h => ?_, fun m h => .inl ?_, fun _ e he => ⟨fun h => h, 1, rfl, ?_⟩, fun h => h, fun h => h.elim⟩
    · change (if cm.view.data = U0 then none else some (.accepted bobInput)) = some (Ingress.Entry.dispatched m r) at h
      split at h <;> cases h
    · change (if cm.view.data = U0 then none else some (.accepted bobInput)) = some (Ingress.Entry.accepted m) at h
      split at h
      · cases h
      · rw [hfin]; exact h
    · rw [hfin] at he; cases he
      exact ⟨2, (), rfl, trivial, .inr rfl⟩
  dispatch := by
    intro cm hm κ
    refine ⟨fun mo p a h => (by cases h.2), fun Λ' m r hf h => ?_⟩
    have hfin : Ux.record Λ'.data κ = some (.accepted bobInput) := ite_eq_right (user_final_ne hm hf)
    rw [hfin] at h; cases h
  principal _ _ _ _ := rfl
  delegation _ _ _ _ _ _ h hn := absurd h hn
  routes _ _ _ _ _ _ h := h.elim

/-- The User executor writes a response only for an input it recorded (the User Interaction contract,
delegated path). -/
theorem user_responses : Ux.ResponsesAuthorized UI.response UI.responseOf UI.respond (retainedHistory creU (tr.take T)) := by
  intro cm hm p μ ι u r hresp hw
  rcases writes hm hw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hv, -, -, rfl⟩
  · cases h
  · cases h
  · cases h
  · cases hresp
    exact ⟨(), .accepted bobInput, .inl (by rw [hv]; rfl), rfl, rfl, (), rfl, trivial⟩

theorem responders : RespondersConform Ux UI.response UI.responseOf UI.respond tr T := by
  intro creW cm hm p μ ι u r hresp hw
  rcases writes hm hw with ⟨-, -, rfl | rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨rfl, -⟩
  · cases hresp
  · cases hresp
  · cases hresp
  · cases hresp
  · cases hresp
  · exact ⟨user_responses, user_contract, U0, user_linked, fun _ => user_record_initial⟩

/-- The User executor observes the service: the outcome on `ι₁` is written by the service in the
    commit that records it, and shown only once read. -/
theorem observes : ObservesInteractions UI announce shown tr T creU where
  services := by
    intro creW cm hm p μ item ha hw
    rcases writes hm hw with ⟨-, -, rfl | rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨rfl, -⟩ | ⟨-, -, -, -, rfl⟩
    · cases ha
    · cases ha
    · cases ha
    · exact service_conforms
    · cases ha
  announced := by
    intro creW cm hm p μ item ha hw
    rcases writes hm hw with ⟨-, -, rfl | rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, hv, hs, ⟨-, rfl⟩ | ⟨hp, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
    · cases ha
    · cases ha
    · cases ha
    · cases ha
    · have hch : p.channel = ι1 := congrArg Endpoint.channel hp
      change some (UserInteractionService.Observation.resolved p.channel 10 2 7) = some item at ha
      rw [hch] at ha; cases ha
      refine .inr ⟨V5, ?_, stateOf 2, e0n, (), rfl, rfl, record_at 2 (), rfl⟩
      show viewAfterSteps cm.view cm.steps = _
      rw [hv, hs]; rfl
    · cases ha
  initial := ⟨U0, user_linked, fun _ h => absurd h.1 (by decide)⟩
  observed := by
    intro cm hm Λ' hf item ⟨hd, hi⟩
    rcases user_states hm hf with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, hread⟩
    · rw [h] at hd; exact absurd hd (by decide)
    · rw [h] at hd; exact absurd hd (by decide)
    · exact .inr ⟨ι1n, notice1, hread, by rw [hi]; rfl⟩
  distinct := by
    intro cm hm p μ item ha hw
    rcases writes hm hw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, rfl⟩
    · cases h
    · cases h
    · cases h
    · cases ha

/-! ## What the run shows -/

/-- **Reclaimed, and still shown.** At the end of the run the service's data record no question and no
    outcome, of any identity; the User executor's data show the outcome of `ι₁`. -/
theorem reclaimed_and_shown :
    k8.M.2.lookup 1 = some S3 ∧ (∀ item, ¬ UI.Records S3 item) ∧
    k8.M.2.lookup 2 = some U3 ∧ shown U3 (.resolved ι1 10 2 7) := by
  refine ⟨by decide, ?_, by decide, rfl, rfl⟩
  have hnone : ∀ {st : Tool.State Nat E Unit Nat Nat} {cb : Endpoint E} {κ : Unit}, UI.tool.decode S3 = some st →
      st.record cb κ = none := by
    intro st cb κ h
    cases h
    by_cases hcb : cb = e0n
    · subst hcb; exact record_at 3 κ
    · exact record_other hcb 3 κ
  rintro (⟨ι, q⟩ | ⟨ι, q, u, r⟩)
  · rintro ⟨st, cb, κ, hd, -, hr⟩; rw [hnone hd] at hr; cases hr
  · rintro ⟨st, cb, κ, hd, -, hr, -⟩; rw [hnone hd] at hr; cases hr

/-- The service's second commit resolves `ι₁` with `(bob, 7)`. -/
theorem resolves : UI.Resolves ⟨11, 4, Λ11, lw5⟩ e0n () ι1 10 2 7 :=
  ⟨⟨stateOf 1, stateOf 2, rfl, rfl, record_at 2 (), fun q r h => by rw [record_at] at h; cases h⟩,
    ⟨stateOf 2, rfl, by rw [record_at]; exact Option.some_ne_none _, rfl⟩, stateOf 2, rfl, rfl⟩

/-- **The only resolution of `ι₁`**, over the whole history and although the entry is gone (response
correctness (c)). -/
theorem resolved_once {d : Nat} {cd : CommittedExecution E D} {cb : Endpoint E} {κ : Unit} {q u r : Nat}
    (hd : (retainedHistory creS (tr.take T))[d]? = some cd) (hr : UI.Resolves cd cb κ ι1 q u r) :
    d = 1 ∧ cb = e0n ∧ q = 10 ∧ u = 2 ∧ r = 7 := by
  obtain ⟨⟨v, hl, h0⟩, hc⟩ := service_conforms
  obtain ⟨h1, h2, -, -, h3, h4, h5⟩ := (interaction_correctness ℓ M0 UI tr T creS v runHypotheses canonicalNames
    (Nat.le_refl _) hl h0 hc 1 _ e0n () ι1 10 2 7 (by rw [histS]; rfl) resolves).2.2 d cd cb κ ι1 q u r hd hr (.inl rfl)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **The resolution was authorized through a delegation** (response correctness (b)): the service accepted
    the response through its delegation end, and `ResponseProvenance` names the executor, its
    admission commit and the delegation. -/
theorem authorized_by_delegation :
    UI.mayRespond 10 2 ∧ ∃ p μ, UI.delegationEnd Λ11.data p ∧ UI.response μ = some (ι1, 2, 7) ∧
      ResponseProvenance M0 Ux UI.responseOf UI.respond tr T creS ⟨11, 4, Λ11, lw5⟩ p μ ι1 2 7 := by
  obtain ⟨hmay, ⟨st', m, c, -, he, -⟩ | ⟨p, μ, hp, -, hresp, hprov⟩⟩ :=
    resolution_authorized Ux UI.responseOf runHypotheses canonicalNames (Nat.le_refl _) service_conforms responders
      (fun cm hm p μ x hx hw => by
        rcases writes hm hw with ⟨h, -⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨h, -⟩
        · cases h
        · cases hx
        · cases hx
        · cases hx
        · cases h)
      (d := 1) (by rw [histS]; rfl) resolves
  · cases he
  · exact ⟨hmay, p, μ, hp, hresp, hprov⟩

/-- **What the User executor shows was made by the service** (observation): the outcome in its final
    data was made by a retained commit of another executor, strictly before it was shown, and it
    was visible there to every principal the question lets observe. -/
theorem shown_outcome_grounded (w : Nat) (hw : UI.mayObserve 10 w) :
    ∃ creW, creW ≠ creU ∧ ∃ cd ∈ retainedHistory creW (tr.take T), cd.traceIndex < 14 ∧
      ∃ Λd, commitFinalView cd = some Λd ∧ UI.Visible w Λd.data (.resolved ι1 10 2 7) :=
  observed_visible runHypotheses canonicalNames (Nat.le_refl _) observes (k := 2) (cm := ⟨14, 5, Λ14, lw6⟩) (Λ' := V6)
    (by rw [histU]; rfl) rfl ⟨rfl, rfl⟩ hw

/-- A principal the question does not let observe sees nothing of it in the service's data. -/
theorem stranger_sees_nothing (d : D) (ι : E) (u r : Nat) : ¬ UI.Visible 3 d (.resolved ι 10 u r) := by
  rintro ⟨-, -, h | h⟩ <;> cases h

end Entelia.SEL.Runs.InteractionRelease
