/-
  Entelia Distributed Execution Model — Two commits in either order, on the concrete run
  (`spec/distributed.md`: the Lean formalization of distributed execution)

  At the run's state `s3` both rights are held: right `1` (executor `1`) next writes `3` on `0⁻`,
  and right `0` (executor `0`) reads `5` from `0⁺` and computes. Right `1`'s execution only writes
  on channel `0`, the only channel the two touch; right `0`'s only reads there. So
  `commits_commute` applies: both orders are the Distributed Execution Model runs of the same local
  executions, with the same resources, rights and arrivals. In the order the run takes (steps 4 and 5),
  right `0`'s read keeps the arrival `3` as remainder: its record is `t0a`, the shift of `t0`.
-/

import Entelia.Distributed.Run
import Entelia.Distributed.Proofs.CommitCommutation

namespace Entelia.Distributed.Run

open Entelia.Foundation Entelia.Execution Entelia.Distributed

/-- Right `0`'s execution at `s3`, before right `1`'s write: the read leaves `0`. -/
def t0 : List (GlobalStep Nat Nat MaxNat) := [.read ⟨0, .neg⟩ 0 5, .compute 0 6]

/-- Right `1`'s domain: its channels `0` and `1`, and executor `1`. -/
def D1 : Domain Nat Nat := ⟨fun e => e = 0 ∨ e = 1, fun x => x = 1⟩

/-- Right `0`'s domain: channel `0` and executor `0`. -/
def D2 : Domain Nat Nat := ⟨fun e => e = 0, fun x => x = 0⟩

instance : DecidablePred D1.channels := fun e => inferInstanceAs (Decidable (e = 0 ∨ e = 1))
instance : DecidablePred D2.channels := fun e => inferInstanceAs (Decidable (e = 0))
instance : DecidablePred D1.executors := fun x => inferInstanceAs (Decidable (x = 1))
instance : DecidablePred D2.executors := fun x => inferInstanceAs (Decidable (x = 0))

theorem exec0 : Execution ℓ k1.M 0 t0 (applyPath k1.M t0) := by
  refine ⟨by simp [t0], ⟨⟨by decide, rfl, 5, rfl⟩, rfl, ?_⟩, rfl⟩
  exact ⟨⟨5, rfl, rfl⟩, rfl, trivial⟩

theorem realize0 : Realize ℓ M0 s3.k 0 cre0 1 lw0a t0 id := by
  refine ⟨⟨?_, rfl, rfl⟩, exec0⟩
  show GlobalStep.read ⟨0, .neg⟩ 0 5 =
    GlobalStep.read ⟨0, .neg⟩ (0 + arrivals k1.J 1 cre0 (identities M0 k1.J).channel ⟨0, .pos⟩) 5
  rfl

/-- The record right `0` commits after right `1`'s write is the shift of `t0` by that write. -/
theorem shifted_record : shiftReads (fun p => writesTo p t1b) t0 = t0a := rfl

theorem reachable3 : DEMReachable ℓ M0 s3 :=
  .step ⟨_, step1⟩ <| .step ⟨_, step2⟩ <| .single ⟨_, step3⟩

/-- The two commits at `s3` commute: `commits_commute` applies to the run. Both orders are
    reachable, with the same resources and rights, and different histories. -/
theorem commits_commute_on_run : ∃ s12 s21 : S, DEMReachable ℓ M0 s12 ∧ DEMReachable ℓ M0 s21 ∧
    s12.k.M = s21.k.M ∧ s12.right = s21.right ∧ s12.k.J ≠ s21.k.J := by
  obtain ⟨h1, h12, h2, h21, hM, hR, -⟩ := commits_commute (ℓ := ℓ) (M0 := M0) valid_M0
    reachable3 (s := s3)
    (creA := cre1) (creB := cre0) (by decide)
    (a := 1) (lwA := lw1b) (tA := t1b) (ρA := id) (rA' := some ⟨1, 1, 2, Λ1b, 0⟩)
    (b := 0) (lwB := lw0a) (tB := t0) (ρB := id) (rB' := some ⟨0, 0, 1, Λ0', 1⟩)
    rfl (by decide) ⟨localExecution1b, fun h => by simp [lw1b] at h⟩ ⟨⟨rfl, rfl⟩, exec1b⟩
    ⟨Λ1b, viewAfterCommit_id _, rfl⟩
    rfl (by decide) ⟨localExecution0a, fun h => by simp [lw0a] at h⟩ realize0
    ⟨Λ0', viewAfterCommit_id _, rfl⟩
    (D1 := D1) (D2 := D2)
    (fun k t hk => by
      cases k with
      | zero =>
        simp [t1b] at hk; subst hk
        refine ⟨fun e he => .inl he, fun x hx => ?_⟩
        have h1 : ownerOf k1.M ⟨0, .neg⟩ = some 1 := by decide
        have hx' : ownerOf k1.M ⟨0, .neg⟩ = some x := hx
        rw [h1] at hx'; exact (Option.some.inj hx').symm
      | succ k => simp [t1b] at hk)
    (fun k t hk => by
      cases k with
      | zero =>
        simp [t0] at hk; subst hk
        refine ⟨fun e he => he, fun x hx => ?_⟩
        have h1 : ownerOf k1.M (⟨0, .neg⟩ : Endpoint Nat).dual = some 0 := by decide
        have hx' : ownerOf k1.M (⟨0, .neg⟩ : Endpoint Nat).dual = some x := hx
        rw [h1] at hx'; exact (Option.some.inj hx').symm
      | succ k =>
        cases k with
        | zero =>
          simp [t0] at hk; subst hk
          exact ⟨fun _ h => h.elim, fun x hx => hx⟩
        | succ k => simp [t0] at hk)
    (fun x h1 h2 => by
      have h1' : x = 1 := h1
      have h2' : x = 0 := h2
      omega)
    (fun t ht _ _ _ _ => by simp [t1b] at ht; subst ht; trivial)
    (fun t ht c _ _ htc => by
      simp [t0] at ht
      rcases ht with rfl | rfl
      · trivial
      · exact htc.elim)
    rfl rfl
    (fun p hp => by
      obtain ⟨hl, -⟩ := ownerOf_eq_some.1 (show ownerOf k0.M p = some 1 from hp)
      exact channels_k0 hl)
    (fun p hp => by
      have := owned_by0_k1 (show ownerOf k1.M p = some 0 from hp)
      subst this; rfl)
  refine ⟨_, _, StateMachine.Steps.trans reachable3 (.step ⟨_, h1⟩ <| .single ⟨_, h12⟩),
    StateMachine.Steps.trans reachable3 (.step ⟨_, h2⟩ <| .single ⟨_, h21⟩), hM, hR, fun h => ?_⟩
  have := congrArg (fun J : List (Record Nat Nat MaxNat) => (J[1]?).map Record.actorIdentity) h
  simp [s3, s2, k1] at this
  exact absurd this (by decide)

end Entelia.Distributed.Run
