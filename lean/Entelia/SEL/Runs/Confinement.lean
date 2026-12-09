/-
  Entelia-SEL — Realization run S5-H, Confinement (revision 5 draft D10, D14; Final Verification)

  SEL-21 (conditional capability flow, `capability_flow`) applied to a concrete CEM run, and the
  point where its transfer hypothesis fails. SEL-21 is a statement about capability flow over any
  CEM run: it does not depend on the programs, so the executors here run no program (the CEM
  label relation `ℓ` is `True`); Sessions are represented by their executors only (run S5-B has
  the Session initialization).

  The initial configuration: a first Session's executors `a` (`0`) and `b` (`1`), with the
  protected channel `e₀` (`a` holds `e₀⁺`, `b` holds `e₀⁻`); a second Session's executors `c`
  (`2`) and `s` (`3`), with the channel `e₂` (`c` holds `e₂⁺`, `s` holds `e₂⁻`); and a channel
  `e₁` from `a` (`e₁⁺`) to `c` (`e₁⁻`). Protected channels `K = {e₀}`, permitted holders
  `H = {a, b}`. The run (9 CEM transitions):
  1–3. `b` writes a message through `e₀⁻` (use of the protected channel inside `H`);
  4–6. `c` writes a message through `e₂⁺` (the second Session's own traffic);
  7–9. `a` transfers `e₀⁺` over `e₁⁺`: by Rule 5.6 it moves to `c`, the owner of `e₁⁻`, an
     executor outside `H` (`c` acts as an intermediary).

  Applications of the general theorem: on the first six transitions every hypothesis of SEL-21
  holds, so at every trace index of that segment every end of `e₀` is owned by `a` or `b`, and
  the second Session holds no protected end (`second_session_no_protected_end`). Computed on the
  run: the commit at trace index `7` falsifies the transfer hypothesis
  (`transfer_hypothesis_fails`), while the step clauses hold at every other index
  (`step_clauses_hold_elsewhere`); right after it, `c` owns `e₀⁺` (`protected_end_leaves`).
-/

import Entelia.SEL.Proofs.CapabilityFlow

namespace Entelia.SEL.Runs.Confinement

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core Entelia.SEL

/-! ## The configuration -/

abbrev E := ChannelName Nat Nat
abbrev D := MessageMultiset Nat
abbrev S := DEMState Nat Nat Nat E D

/-- No program constrains the data: the CEM label relation is `True`. -/
abbrev ℓ : D → D → Prop := fun _ _ => True

def sg (μ : Nat) : D := MessageMultiset.single μ

def e0 : E := .initial 0
def e1 : E := .initial 1
def e2 : E := .initial 2
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩
def e2p : Endpoint E := ⟨e2, .pos⟩
def e2n : Endpoint E := ⟨e2, .neg⟩

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def M0 : RawState4 Nat E D :=
  (((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 0 2).addChannelOrient .pos e2 2 3,
    (((FinMap.single 0 (sg 0)).insert 1 (sg 0)).insert 2 (sg 0)).insert 3 (sg 0))

def creA : ExecutorIdentity Nat := .initial 0
def creB : ExecutorIdentity Nat := .initial 1
def creC : ExecutorIdentity Nat := .initial 2
def creS : ExecutorIdentity Nat := .initial 3

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e2 ∨ c = e1 ∨ c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  rcases hc with rfl | rfl | rfl <;> cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e2 ∨ c = e1 ∨ c = e0
  · rcases hc with rfl | rfl | rfl <;> cases sg <;> rfl
  · rw [dite_eq_right]
    intro h
    exact hc (by simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h)

/-- The initial channel names are initial names (CEM K5). -/
theorem initialNames_M0 : InitialNames M0 := by
  intro e he
  have hc : e = e2 ∨ e = e1 ∨ e = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using he
  rcases hc with rfl | rfl | rfl
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

theorem executable_of {k : EMState Nat E D} {a : Nat} {cre : ExecutorIdentity Nat} (hd : a ∈ k.M.2.dom)
    (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

theorem updR_id (Λ : LocalView E D) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

/-! ## 1–3. `b` writes through the protected channel -/

def ΛB0 : LocalView E D := observe k0 1
def s1 : S :=
  { s0 with right := setAt s0.right creB (some ⟨1, 0, 0, ΛB0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creB 1 0) s1 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creB) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

def lwB : List (LocalStep E D) := [.compute (sg 0 + sg 1), .write e0n (sg 0) (sg 1)]
def ΛB1 : LocalView E D := lrun ΛB0 lwB
def tB : List (GlobalStep Nat E D) := [.compute 1 (sg 0 + sg 1), .write e0n (sg 0) (sg 1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tB, k0.J ++ [⟨k0.η, creB, tB, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creB (some ⟨1, 0, 1, ΛB1, 0⟩) }

theorem committable_B : LocalExecutionAtCount ℓ 0 ΛB0 lwB (some ΛB1) :=
  ⟨⟨by simp [lwB], trivial, ⟨(by decide : ownerOf k0.M e0n = some 1), rfl⟩, rfl⟩, fun h => by simp [lwB] at h⟩

theorem realized_B : Execution ℓ k0.M 1 tB (applyPath k0.M tB) :=
  ⟨by simp [tB], ⟨⟨sg 0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creB 1 0 0 lwB) s2 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tB) (r := some ΛB1) rfl (by decide) committable_B
    ⟨⟨rfl, rfl, rfl⟩, realized_B⟩ ⟨creB, realized_B, by decide, rfl, rfl⟩ ⟨ΛB1, updR_id _, rfl⟩
    (by simp [tB, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creB none }

theorem step3 : CEMStep ℓ M0 s2 (.release creB 1 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 4–6. `c` writes through the second Session's channel -/

def ΛC0 : LocalView E D := observe k1 2
def s4 : S :=
  { s3 with right := setAt s3.right creC (some ⟨2, 1, 0, ΛC0, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creC 2 1) s4 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

def lwC : List (LocalStep E D) := [.compute (sg 0 + sg 2), .write e2p (sg 0) (sg 2)]
def ΛC1 : LocalView E D := lrun ΛC0 lwC
def tC : List (GlobalStep Nat E D) := [.compute 2 (sg 0 + sg 2), .write e2p (sg 0) (sg 2)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tC, k1.J ++ [⟨k1.η, creC, tC, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creC (some ⟨2, 1, 1, ΛC1, 1⟩) }

theorem committable_C : LocalExecutionAtCount ℓ 0 ΛC0 lwC (some ΛC1) :=
  ⟨⟨by simp [lwC], trivial, ⟨(by decide : ownerOf k1.M e2p = some 2), rfl⟩, rfl⟩, fun h => by simp [lwC] at h⟩

theorem realized_C : Execution ℓ k1.M 2 tC (applyPath k1.M tC) :=
  ⟨by simp [tC], ⟨⟨sg 0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creC 2 1 0 lwC) s5 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tC) (r := some ΛC1) rfl (by decide) committable_C
    ⟨⟨rfl, rfl, rfl⟩, realized_C⟩ ⟨creC, realized_C, by decide, rfl, rfl⟩ ⟨ΛC1, updR_id _, rfl⟩
    (by simp [tC, PrescribedNames, allocatedName])

def s6 : S := { s5 with right := setAt s5.right creC none }

theorem step6 : CEMStep ℓ M0 s5 (.release creC 2 1) s6 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 7–9. `a` passes `e₀⁺` to the intermediary `c` -/

def ΛA0 : LocalView E D := observe k2 0
def s7 : S :=
  { s6 with right := setAt s6.right creA (some ⟨0, 2, 0, ΛA0, 2⟩), issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s6 (.acquire creA 0 2) s7 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

def lwA : List (LocalStep E D) := [.transfer e0p e1p]
def ΛA1 : LocalView E D := lrun ΛA0 lwA
def tA : List (GlobalStep Nat E D) := [.transfer e0p e1p 2]
def k3 : EMState Nat E D := ⟨applyPath k2.M tA, k2.J ++ [⟨k2.η, creA, tA, none⟩], k2.η⟩
def s8 : S := { s7 with k := k3, right := setAt s7.right creA (some ⟨0, 2, 1, ΛA1, 2⟩) }

theorem committable_A : LocalExecutionAtCount ℓ 0 ΛA0 lwA (some ΛA1) :=
  ⟨⟨by simp [lwA], ⟨(by decide : ownerOf k2.M e0p = some 0), (by decide : ownerOf k2.M e1p = some 0)⟩, rfl⟩,
    fun h => by simp [lwA] at h⟩

theorem realized_A : Execution ℓ k2.M 0 tA (applyPath k2.M tA) :=
  ⟨by simp [tA], ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creA 0 2 0 lwA) s8 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA) (r := some ΛA1) rfl (by decide) committable_A
    ⟨⟨2, rfl, rfl⟩, realized_A⟩ ⟨creA, realized_A, by decide, rfl, rfl⟩ ⟨ΛA1, updR_id _, rfl⟩
    (by simp [tA, PrescribedNames, allocatedName])

def s9 : S := { s8 with right := setAt s8.right creA none }

theorem step9 : CEMStep ℓ M0 s8 (.release creA 0 2) s9 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## The run and its first segment -/

/-- The first six transitions. -/
def tr1 : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creB 1 0, s1⟩, ⟨s1, .commit creB 1 0 0 lwB, s2⟩, ⟨s2, .release creB 1 0, s3⟩,
   ⟨s3, .acquire creC 2 1, s4⟩, ⟨s4, .commit creC 2 1 0 lwC, s5⟩, ⟨s5, .release creC 2 1, s6⟩]

/-- The whole run. -/
def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creB 1 0, s1⟩, ⟨s1, .commit creB 1 0 0 lwB, s2⟩, ⟨s2, .release creB 1 0, s3⟩,
   ⟨s3, .acquire creC 2 1, s4⟩, ⟨s4, .commit creC 2 1 0 lwC, s5⟩, ⟨s5, .release creC 2 1, s6⟩,
   ⟨s6, .acquire creA 0 2, s7⟩, ⟨s7, .commit creA 0 2 0 lwA, s8⟩, ⟨s8, .release creA 0 2, s9⟩]

theorem tr1_prefix : tr.take 6 = tr1 := rfl

theorem coreRun1 : CoreRun ℓ M0 tr1 :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, trivial⟩

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9,
    trivial⟩

theorem runHypotheses1 : RunHypotheses ℓ M0 tr1 := ⟨coreRun1, valid_M0, payload_M0_empty⟩
theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-- No commit of the run allocates a name, so CanonicalNames holds trivially. -/
theorem canonicalNames1 : CanonicalNamesAll tr1 := by
  intro cre st hst w x n lw hl r _
  simp only [tr1, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl; simp [CanonicalNames, localAllocatedName, lwB]
  · cases hl; simp [CanonicalNames, localAllocatedName, lwC]

/-! ## Protected channels and permitted holders -/

/-- `K = {e₀}`, constant. -/
def Kp (_ : Nat) (e : E) : Prop := e = e0

/-- `H = {a, b}`, constant. -/
def Hp (_ : Nat) (c : ExecutorIdentity Nat) : Prop := c = creA ∨ c = creB

/-- SEL-21's step clauses at trace index `j` of a run: dups across protected ends stay
    protected, owners of protected spawn channels are permitted, and every transfer of a
    protected end leaves it with a permitted holder. -/
def StepClauses (t : List (TraceStep Nat Nat Nat E D)) (j : Nat) : Prop :=
  ∀ st cre w x n lw, t[j]? = some st → st.label = .commit cre w x n lw →
    (∀ (i : Nat), ∀ q f σ, lw[i]? = some (LocalStep.duplicate q f σ) → Kp (j + 1) q.channel → Kp (j + 1) f) ∧
    (∀ (i : Nat), ∀ v f σ, lw[i]? = some (LocalStep.spawn v f σ) → Kp (j + 1) f →
      ∀ σ' c, OwnerIs M0 (stateAt M0 t (j + 1)) c ⟨f, σ'⟩ → Hp (j + 1) c) ∧
    (∀ (i : Nat), ∀ p q, lw[i]? = some (LocalStep.transfer p q) → Kp (j + 1) p.channel →
      ∀ c, OwnerIs M0 (stateAt M0 t (j + 1)) c p → Hp (j + 1) c)

/-- A commit with only computes and writes satisfies the step clauses vacuously. -/
theorem clauses_of_no_moves {t : List (TraceStep Nat Nat Nat E D)} {j : Nat} {lw : List (LocalStep E D)}
    (hd : ∀ q f σ, LocalStep.duplicate q f σ ∉ lw) (hs : ∀ v f σ, LocalStep.spawn v f σ ∉ lw)
    (ht : ∀ p q, LocalStep.transfer p q ∉ lw) :
    (∀ (i : Nat), ∀ q f σ, lw[i]? = some (LocalStep.duplicate q f σ) → Kp (j + 1) q.channel → Kp (j + 1) f) ∧
    (∀ (i : Nat), ∀ v f σ, lw[i]? = some (LocalStep.spawn v f σ) → Kp (j + 1) f →
      ∀ σ' c, OwnerIs M0 (stateAt M0 t (j + 1)) c ⟨f, σ'⟩ → Hp (j + 1) c) ∧
    (∀ (i : Nat), ∀ p q, lw[i]? = some (LocalStep.transfer p q) → Kp (j + 1) p.channel →
      ∀ c, OwnerIs M0 (stateAt M0 t (j + 1)) c p → Hp (j + 1) c) :=
  ⟨fun _ q f σ h => absurd (List.mem_of_getElem? h) (hd q f σ),
   fun _ v f σ h => absurd (List.mem_of_getElem? h) (hs v f σ),
   fun _ p q h => absurd (List.mem_of_getElem? h) (ht p q)⟩

theorem lwB_no_moves : (∀ q f σ, LocalStep.duplicate q f σ ∉ lwB) ∧ (∀ v f σ, LocalStep.spawn v f σ ∉ lwB) ∧
    ∀ p q, LocalStep.transfer p q ∉ lwB :=
  ⟨fun _ _ _ h => by simp [lwB] at h, fun _ _ _ h => by simp [lwB] at h, fun _ _ h => by simp [lwB] at h⟩

theorem lwC_no_moves : (∀ q f σ, LocalStep.duplicate q f σ ∉ lwC) ∧ (∀ v f σ, LocalStep.spawn v f σ ∉ lwC) ∧
    ∀ p q, LocalStep.transfer p q ∉ lwC :=
  ⟨fun _ _ _ h => by simp [lwC] at h, fun _ _ _ h => by simp [lwC] at h, fun _ _ h => by simp [lwC] at h⟩

theorem clauses1 : ∀ j, j < tr1.length → StepClauses tr1 j := by
  intro j hj st cre w x n lw hst hl
  rcases j with _ | _ | _ | _ | _ | _ | j
  · cases hst; cases hl
  · cases hst; cases hl
    exact clauses_of_no_moves lwB_no_moves.1 lwB_no_moves.2.1 lwB_no_moves.2.2
  · cases hst; cases hl
  · cases hst; cases hl
  · cases hst; cases hl
    exact clauses_of_no_moves lwC_no_moves.1 lwC_no_moves.2.1 lwC_no_moves.2.2
  · cases hst; cases hl
  · exact absurd hj (Nat.not_lt.2 (Nat.le_add_left 6 j))

/-! ## SEL-21 on the first segment (an application of the general theorem) -/

theorem owner_e0_initial (σ : Sign) (c : ExecutorIdentity Nat) (h : OwnerIs M0 (stateAt M0 tr1 0) c ⟨e0, σ⟩) :
    Hp 0 c := by
  obtain ⟨a, hi, ho⟩ := h
  cases σ
  · have h0 : ownerOf (stateAt M0 tr1 0).k.M ⟨e0, .pos⟩ = some 0 := by decide
    rw [h0] at ho; cases ho
    have : (identities M0 (stateAt M0 tr1 0).k.J).executor 0 = some creA := by decide
    rw [this] at hi; cases hi; exact Or.inl rfl
  · have h1 : ownerOf (stateAt M0 tr1 0).k.M ⟨e0, .neg⟩ = some 1 := by decide
    rw [h1] at ho; cases ho
    have : (identities M0 (stateAt M0 tr1 0).k.J).executor 1 = some creB := by decide
    rw [this] at hi; cases hi; exact Or.inr rfl

/-- **SEL-21 on the segment of the first six transitions**: every end of the protected channel
    `e₀` is owned by `a` or `b` at every trace index (`capability_flow`, with every hypothesis
    checked on the run). -/
theorem confined_segment : ∀ j, j ≤ tr1.length → ∀ σ c, OwnerIs M0 (stateAt M0 tr1 j) c ⟨e0, σ⟩ → Hp j c := by
  intro j hj σ c ho
  refine capability_flow (W := Nat) ℓ M0 tr1 0 Kp Hp runHypotheses1 initialNames_M0 canonicalNames1
    (Nat.zero_le _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ j (Nat.zero_le _) hj e0 σ c rfl ho
  · intro e he
    subst he
    exact ⟨.pos, creA, 0, by decide, by decide⟩
  · intro e σ' c' he h'
    subst he
    exact owner_e0_initial σ' c' h'
  · intro _ _ _
    exact ⟨fun _ h => h, fun _ h => h⟩
  · intro _ _ _ e h
    exact Or.inl h
  · intro j' _ hj' st cre w x n lw hst hl
    exact clauses1 j' hj' st cre w x n lw hst hl
  · intro _ _ _ c' h1 h2
    exact absurd h1 h2
  · intro j' _ hj' st i hst hl
    rcases j' with _ | _ | _ | _ | _ | _ | j'
    all_goals first | (cases hst; cases hl) | exact absurd hj' (Nat.not_lt.2 (Nat.le_add_left 6 j'))

/-- The second Session holds no protected end: neither `c` nor `s` owns an end of `e₀` at any
    trace index of the segment. -/
theorem second_session_no_protected_end :
    ∀ j, j ≤ tr1.length → ∀ σ, ¬ OwnerIs M0 (stateAt M0 tr1 j) creC ⟨e0, σ⟩ ∧ ¬ OwnerIs M0 (stateAt M0 tr1 j) creS ⟨e0, σ⟩ :=
  fun j hj σ =>
    ⟨fun h => by
      rcases confined_segment j hj σ creC h with h | h <;> injection h with h <;> exact absurd h (by decide),
     fun h => by
      rcases confined_segment j hj σ creS h with h | h <;> injection h with h <;> exact absurd h (by decide)⟩

/-! ## Where the hypothesis fails (computed on the run) -/

theorem stateAt_8 : stateAt M0 tr 8 = s8 := rfl

/-- Computed: the commit at trace index `7` transfers the protected end `e₀⁺`, and right after it
    the end's owner is `c`, outside `H`: SEL-21's transfer hypothesis fails exactly there. -/
theorem transfer_hypothesis_fails : ¬ StepClauses tr 7 := by
  intro h
  have hc := (h _ creA 0 2 0 lwA rfl rfl).2.2 0 e0p e1p rfl rfl creC ⟨2, by decide, by decide⟩
  rcases hc with h | h <;> injection h with h <;> exact absurd h (by decide)

/-- Computed: at every other trace index of the run the step clauses hold. -/
theorem step_clauses_hold_elsewhere : ∀ j, j < tr.length → j ≠ 7 → StepClauses tr j := by
  intro j hj h7 st cre w x n lw hst hl
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · cases hst; cases hl
  · cases hst; cases hl
    exact clauses_of_no_moves lwB_no_moves.1 lwB_no_moves.2.1 lwB_no_moves.2.2
  · cases hst; cases hl
  · cases hst; cases hl
  · cases hst; cases hl
    exact clauses_of_no_moves lwC_no_moves.1 lwC_no_moves.2.1 lwC_no_moves.2.2
  · cases hst; cases hl
  · cases hst; cases hl
  · exact absurd rfl h7
  · cases hst; cases hl
  · exact absurd hj (Nat.not_lt.2 (Nat.le_add_left 9 j))

/-- Computed: after the transfer, the protected end `e₀⁺` is owned by `c`, outside `H`, so the
    conclusion of SEL-21 fails at trace index `8`. -/
theorem protected_end_leaves : OwnerIs M0 (stateAt M0 tr 8) creC e0p ∧ ¬ Hp 8 creC :=
  ⟨⟨2, by decide, by decide⟩, fun h => by rcases h with h | h <;> injection h with h <;> exact absurd h (by decide)⟩

end Entelia.SEL.Runs.Confinement
