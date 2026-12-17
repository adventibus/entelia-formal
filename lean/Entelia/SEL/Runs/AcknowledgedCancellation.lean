/-
  Entelia-SEL — run: cancelling an accepted input by acknowledgement (`spec/sel.md`: the User Executor
  contract's key retention clause)

  The acknowledging User executor witness (`AcknowledgingUserWitness`) on a history of two of its
  commits, with keys in `ℕ` and acknowledgements that are watermarks: `ack(n)` acknowledges every
  key below `n`. Every request is authorized for the principal (an authorization that accepts
  every credential); whether an acknowledgement is genuine is the External Authorization's
  concern, not the witness's.
  - Commit 0 admits `req(1)`: the key `1` gets the entry `accepted(req(1))`.
  - Commit 1 admits `ack(2)`: it becomes the recorded acknowledgement and retires the keys below
    `2`; the entry of `1`, accepted and never dispatched, is removed (the request is cancelled).
  The two commits satisfy the User Executor contract (`contract`, by
  `AcknowledgingUserWitness.satisfies_contract`). Computed: the entry is removed and the key retired
  (`request_cancelled`), and `req(1)` is not admitted again (`readmission_refused`).
-/

import Entelia.SEL.Witness.AcknowledgingUser

namespace Entelia.SEL.Runs.AcknowledgedCancellation

open Entelia.Foundation Entelia.Distributed Entelia.Specialized Entelia.CEM Entelia.Core Entelia.SEL Entelia.SEL.Witness

/-- The inputs: a request with its key, and an acknowledgement of the keys below `n`. -/
inductive Inp where
  | req (κ : Nat)
  | ack (n : Nat)
  deriving DecidableEq

deriving instance DecidableEq for Entelia.SEL.Ingress.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.AckState

abbrev E := ChannelName Nat Nat

abbrev US := AckState E Unit Unit Nat Inp Unit Unit

/-- The messages: the state, a lookup and a dispatch. -/
inductive Msg where
  | user (x : US)
  | lookup
  | dispatch (κ : Nat)
  deriving DecidableEq

abbrev D := MessageMultiset Msg

def userEnc (x : US) : D := MessageMultiset.single (.user x)

def userDec (d : D) : Option US :=
  match MessageMultiset.theOnly d with
  | some (.user x) => some x
  | _ => none

theorem userDec_enc (x : US) : userDec (userEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.user x)) with
    | some (.user x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

/-- The witness: every credential verifies for the principal, `ack(n)` acknowledges the keys
    below `n`, and a dispatch carries its key. -/
def WU : AcknowledgingUserWitness E Msg Unit Unit Unit Unit Nat Inp Unit Unit Unit where
  authorization := ⟨fun _ => some ((), ()), fun _ _ _ => True⟩
  cred _ := ()
  dec _ := ()
  action _ := ()
  target _ := ()
  key
    | .req κ => κ
    | .ack _ => 0
  delegate _ q := q
  ackOf
    | .ack n => some fun κ => decide (κ < n)
    | .req _ => none
  binding _ := none
  dispatch
    | .dispatch κ => some (κ, ())
    | _ => none
  dispatchMessage κ _ := .dispatch κ
  lookupMessage _ _ := .lookup
  enc := userEnc
  decode := userDec

inductive Ty where
  | user
  deriving DecidableEq

def St : Ty → Type
  | .user => US

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .user x => some ⟨.user, x⟩
  | _ => none

abbrev I : Instance E D := cemInstance E Msg Ty St (fun _ _ => True) (fun _ _ _ => False) decM

/-! ## The history -/

def e0p : Endpoint E := ⟨.initial 0, .pos⟩

def x0 : US := ⟨(), [], [], none, [], [], e0p⟩
def x1 : US := { x0 with record := [(1, .accepted (.req 1))] }
def x2 : US := { x1 with ack := some (.ack 2), record := WU.purge (some (.ack 2)) x1.record }

def Λ0 : LocalView E D := ⟨userEnc x0, fun _ => False, fun _ => 0⟩
def Λ1 : LocalView E D := { Λ0 with data := userEnc x1 }

def c0 : CommittedExecution E D := ⟨0, 0, Λ0, [.compute (userEnc x1), .compute (userEnc x1)]⟩
def c1 : CommittedExecution E D := ⟨1, 1, Λ1, [.compute (userEnc x2), .compute (userEnc x2)]⟩

def h : List (CommittedExecution E D) := [c0, c1]

theorem linked : Linked (some (userEnc x0)) h := ⟨rfl, rfl, trivial⟩

theorem admits (x : US) (m : Inp) : WU.Admits x m := ⟨(), (), rfl, trivial, .inl rfl⟩

/-- Commit 0 is a commit of the witness: `req(1)` is admitted and recorded `accepted`. -/
theorem conforms_0 : (WU.program I Ty.user).Translation c0.view c0.steps :=
  ⟨x0, userDec_enc x0, Or.inr ⟨[.compute (userEnc x1)], _, x1, [.external (.req 1)], [], x1, [.compute (userEnc x1)],
    .external (.inr ⟨_, rfl⟩) (.inr ⟨.req 1, rfl, .inr (.inl ⟨rfl, rfl, rfl, admits x0 _, rfl⟩)⟩) (.nil _ _),
    .inl ⟨rfl, rfl, by simp⟩, .inl ⟨rfl, by simp⟩, rfl, _, by simp [c0], trivial, trivial, rfl⟩⟩

/-- Commit 1 is a commit of the witness: `ack(2)` is admitted, recorded, and removes the entry
    of key `1`. -/
theorem conforms_1 : (WU.program I Ty.user).Translation c1.view c1.steps :=
  ⟨x1, userDec_enc x1, Or.inr ⟨[.compute (userEnc x2)], _, x2, [.external (.ack 2)], [], x2, [.compute (userEnc x2)],
    .external (.inr ⟨_, rfl⟩)
      (.inr ⟨.ack 2, rfl, .inr (.inr ⟨_, rfl, admits x1 _, fun κ hκ => by simp [AcknowledgingUserWitness.retires, x1, x0] at hκ, rfl⟩)⟩)
      (.nil _ _),
    .inl ⟨rfl, rfl, by simp⟩, .inl ⟨rfl, by simp⟩, rfl, _, by simp [c1], trivial, trivial, rfl⟩⟩

/-- **The User Executor contract on the history** (`AcknowledgingUserWitness.satisfies_contract`). -/
theorem contract : WU.executor.Contract h :=
  AcknowledgingUserWitness.satisfies_contract (I := I) (τ := Ty.user) userDec_enc (userDec_enc x0) linked
    (by
      intro c hc
      simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact conforms_0
      · exact conforms_1)

/-- Computed: the accepted request of key `1` is removed by the acknowledgement, which is
    recorded, and the key is retired; it was never dispatched. -/
theorem request_cancelled : WU.executor.record (userEnc x1) 1 = some (.accepted (.req 1)) ∧
    WU.executor.record (userEnc x2) 1 = none ∧ WU.executor.acknowledged (userEnc x2) (.ack 2) ∧
    WU.executor.retired (userEnc x2) 1 := by
  refine ⟨?_, ?_, ⟨x2, userDec_enc x2, rfl⟩, x2, userDec_enc x2, by decide⟩ <;>
    simp [AcknowledgingUserWitness.executor] <;> decide

/-- Computed: `req(1)` is not admitted again: whatever the intake does with it, the record is
    unchanged. -/
theorem readmission_refused (Λ : LocalView E D) (x' : US) (hH : WU.Handler Λ x2 (.external (.req 1)) x') :
    x'.record = x2.record := by
  rcases hH with ⟨_, _, he, _⟩ | ⟨m, he, hx | ⟨-, -, hr, -, -⟩ | ⟨R, hR, -⟩⟩
  · cases he
  · rw [hx]
  · cases he; exact absurd hr (by decide)
  · cases he; cases hR

end Entelia.SEL.Runs.AcknowledgedCancellation
