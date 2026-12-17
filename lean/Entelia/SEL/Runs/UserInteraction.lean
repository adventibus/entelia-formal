/-
  Entelia-SEL — Realization run the User Interaction runs Interaction (`spec/sel.md`: the User Interaction
  contract, the acceptance runs)

  The User Interaction witness (the User Interaction contract, `UserInteractionWitness`), a caller and a
  delegate. A Concrete Execution Model instance with two types, both Standard Programs: the User Interaction
  witness and a scripted sender (a witness choice, not an SEL concept) that writes the messages of its
  script, one per commit, through a fixed endpoint. Choices of this run, not SEL requirements:
  principals `Usr := ℕ` (`1` alice, `2` bob), questions, answers and keys `ℕ`; an external input
  carries a credential, an identity and an answer; credentials `1` and `2` verify to alice and
  bob (`auth`), and every authenticated principal is allowed to respond (`allow`), so refusal of
  a wrong responder comes from the question's responder set `A`; every call is accepted.

  The initial configuration has the caller `c` (`0`), the User Interaction service `ui` (`1`)
  and a delegate `d` (`2`), with two channels: `e₀` between `c` (`e₀⁺`) and `ui` (`e₀⁻`), and `e₁`
  between `d` (`e₁⁺`) and `ui` (`e₁⁻`, the delegation end of `ui`'s initial state): a
  configuration a provisioning reaches (run the bootstrap run shows provisioning by configuration). The run
  (27 Concrete Execution Model transitions):
  1–3. `c` writes `call(1, ask₁)`, `ask₁ = (10, A = {alice}, Obs = {alice})`;
  4–6. `ui` reads it and records `intent(ask₁)` with the new identity `ι₁ = (1, 0, 3)`, allocated
     by a `duplicate` of `e₀⁻`;
  7–9. `c` writes `call(2, ask₂)`, `ask₂ = (20, A = {bob}, Obs = {alice, bob})`;
  10–12. `ui`, in a new activation, takes in bob's external response for `ι₁` and ignores it (bob
     is not a responder of `ask₁`: no resolution is possible, `ι₁` stays pending), reads the
     second call and allocates `ι₂ = (3, 0, 4)`;
  13–15. `d` writes the delegated response `resp(ι₂, bob, 7)` through `e₁⁺`;
  16–19. `ui`, in a third activation: alice's authorized external response `(ι₁, 42)` resolves
     `ι₁` and completes the entry, and `ui` replies `ok(1, 42)`; then, under the same right, it
     reads the delegated response through its delegation end, resolves `ι₂` and replies
     `ok(2, 7)`;
  20–22. `c` repeats `call(1, ask₁)`;
  23–24. `ui` reads the duplicate and repeats the recorded resolution `ok(1, 42)`, its state
     unchanged;
  25. a restore to the journal prefix of length `3`: the allocation of `ι₂` and both resolutions
     are lost;
  26–27. `ui` takes in bob's external response for `ι₂` and ignores it: `ι₂` is no call's
     identity, so no resolution is possible.

  Computed on the run: `allocated_pending`, `wrong_responder_refused`, `direct_resolved`,
  `delegated_resolved`, `duplicate_receipt`, `observer_visible`, `non_observer_not_visible`,
  `restored_not_pending`. Applications of the general theorems: program refinement (`programs`), type
  stability across the restore (`typed_run`), and the User Interaction contract for the service on its
  retained history at every prefix of the run (`interaction_satisfies_contract_throughout`).
-/

import Entelia.SEL.Witness.UserInteraction
import Entelia.SEL.Runs.Support

namespace Entelia.SEL.Runs.UserInteraction

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.SEL Entelia.SEL.Witness

deriving instance DecidableEq for Entelia.SEL.Tool.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.ToolState
deriving instance DecidableEq for Entelia.SEL.Witness.InteractionCore

/-! ## Messages and types -/

abbrev E := ChannelName Nat Nat

/-- An external input: a credential, the identity it responds to and the answer. -/
structure ExtInput where
  cred : Nat
  ident : E
  answer : Nat
  deriving DecidableEq

/-- A scripted sender's state: which script and how far. -/
structure ClState where
  id : Nat
  k : Nat
  deriving DecidableEq

/-- A question of this run: its text, with the lists of those who may answer and observe it. -/
structure AskN where
  question : Nat
  responders : List Nat
  observers : List Nat
  deriving DecidableEq

abbrev UIS := InteractionState E Nat AskN Nat Nat ExtInput

/-- Messages: the two states, calls, replies and delegated responses. -/
inductive Msg where
  | cl (x : ClState)
  | ui (x : UIS)
  | call (κ : Nat) (q : AskN)
  | ok (κ r : Nat)
  | uncertain (κ : Nat)
  | resp (ι : E) (u r : Nat)
  deriving DecidableEq

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l

inductive Ty where
  | cl
  | ui
  deriving DecidableEq

def St : Ty → Type
  | .cl => ClState
  | .ui => UIS

def enc : (Σ τ : Ty, St τ) → Msg
  | ⟨.cl, x⟩ => .cl x
  | ⟨.ui, x⟩ => .ui x

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .cl x => some ⟨.cl, x⟩
  | .ui x => some ⟨.ui, x⟩
  | _ => none

theorem decM_enc : ∀ x, decM (enc x) = some x
  | ⟨.cl, _⟩ => rfl
  | ⟨.ui, _⟩ => rfl

def Init : (τ : Ty) → St τ → Prop
  | .cl, x => x.k = 0
  | .ui, x => x.record = [] ∧ x.queue = [] ∧ x.state.requestIdentities = []

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## The service, the caller and the delegate -/

def e0 : E := .initial 0
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1 : E := .initial 1
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩

/-- The identities `ui` allocates: canonical names `(1, 0, 3)` and `(3, 0, 4)`. -/
def ι1 : E := .allocated 1 0 3
def ι2 : E := .allocated 3 0 4

def ask1 : AskN := ⟨10, [1], [1]⟩
def ask2 : AskN := ⟨20, [2], [1, 2]⟩

def uiEnc (x : UIS) : D := mk [.ui x]

def uiDec (d : D) : Option UIS :=
  match MessageMultiset.theOnly d with
  | some (.ui x) => some x
  | _ => none

theorem uiDec_enc (x : UIS) : uiDec (uiEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.ui x)) with
    | some (.ui x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

/-- The call protocol: `call(κ, ask)`, `reply(κ, ok(r))` and `reply(κ, uncertain)`. -/
def protocol : Call.Protocol Msg Nat AskN Nat where
  call
    | .call κ q => some (κ, q)
    | _ => none
  reply
    | .ok κ r => some (κ, .ok r)
    | .uncertain κ => some (κ, .uncertain)
    | _ => none

/-- Credentials `1` and `2` verify to alice and bob. -/
def auth : Nat → Option (Nat × Unit)
  | 1 => some (1, ())
  | 2 => some (2, ())
  | _ => none

/-- The User Interaction service: every call accepted, delegated responses `resp(ι, u, r)`,
    external responses `(ι, r)` with their credential, every authenticated principal allowed
    to respond. -/
def WU : UserInteractionWitness E Msg Nat AskN Nat Nat ExtInput Nat Unit E where
  protocol := protocol
  accepts _ _ _ := True
  okMessage := .ok
  uncertainMessage := .uncertain
  mayRespond q u := u ∈ q.responders
  mayObserve q u := u ∈ q.observers
  response
    | .resp ι u r => some (ι, u, r)
    | _ => none
  responseOf m := some (m.ident, m.answer)
  authorization := ⟨auth, fun _ _ _ => True⟩
  cred m := m.cred
  respond ι := ι
  enc := uiEnc
  decode := uiDec

theorem replies : WU.toolWitness.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

def clEnc (x : ClState) : D := mk [.cl x]

/-- The scripts: the caller (`0`) writes `call(1, ask₁)`, `call(2, ask₂)` and `call(1, ask₁)`
    again; the delegate (`1`) writes `resp(ι₂, bob, 7)`. -/
def script : Nat → Nat → Option Msg
  | 0, 0 => some (.call 1 ask1)
  | 0, 1 => some (.call 2 ask2)
  | 0, 2 => some (.call 1 ask1)
  | 1, 0 => some (.resp ι2 2 7)
  | _, _ => none

def endOf : Nat → Endpoint E
  | 0 => e0p
  | _ => e1p

/-- A scripted sender: a transition writes the next message of its script through its
    endpoint; it reads nothing. -/
def clP : StandardProgram I0 Ty.cl where
  X := ClState
  Control := Nat
  control x := x.k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.cl x) => some x
    | _ => none
  enc := clEnc
  Init x := x.k = 0
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x
  T _ x o x' := ∃ μ, script x.id x.k = some μ ∧ x' = ⟨x.id, x.k + 1⟩ ∧
    o = [.compute (clEnc x + MessageMultiset.single μ), .write (endOf x.id) (clEnc x) (MessageMultiset.single μ)]
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .cl => clP.Translation
  | .ui => (WU.program I0 Ty.ui).Translation

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

def programOf : (τ : I.T) → StandardProgram I τ
  | .cl => clP.reindex I Ty.cl
  | .ui => WU.program I Ty.ui

theorem instance_program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .cl => (StandardProgram.reindex_translation (P := clP) (I' := I) (τ' := Ty.cl) rfl).symm
  | .ui => (StandardProgram.reindex_translation (P := WU.program I0 Ty.ui) (I' := I) (τ' := Ty.ui) rfl).symm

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
  | .ui => UserInteractionWitness.wellFormed uiDec_enc (fun x => typeOf_single_enc ⟨.ui, x⟩) (fun _ _ _ _ _ h => h)

/-- Program refinement for this instance: the sender and the User Interaction service are Typed Program
Model types. -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf instance_program_eq wellFormed

theorem keptFor_all : TypeKeptFor I (fun _ => True) :=
  StandardProgram.keptFor_of_wellFormed (fun τ _ => programOf τ) (fun τ _ => instance_program_eq τ)
    (fun τ _ => wellFormed τ)

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def c0 : ClState := ⟨0, 0⟩
def d0 : ClState := ⟨1, 0⟩
def u0 : UIS := ⟨⟨[], [], [], [e1n]⟩, [], []⟩

def M0 : RawState4 Nat E D :=
  ((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 2 1,
    ((FinMap.single 0 (clEnc c0)).insert 1 (uiEnc u0)).insert 2 (clEnc d0))

def creC : ExecutorIdentity Nat := .initial 0
def creU : ExecutorIdentity Nat := .initial 1
def creD : ExecutorIdentity Nat := .initial 2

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

/-! ## The states along the run -/

def call1 : Msg := .call 1 ask1
def call2 : Msg := .call 2 ask2
def resp27 : Msg := .resp ι2 2 7
def ok142 : Msg := .ok 1 42
def ok27 : Msg := .ok 2 7
def sg (μ : Msg) : D := MessageMultiset.single μ

/-- Bob's response for `ι₁`, alice's response for `ι₁`, bob's response for `ι₂`. -/
def inB1 : ExtInput := ⟨2, ι1, 99⟩
def inA : ExtInput := ⟨1, ι1, 42⟩
def inB2 : ExtInput := ⟨2, ι2, 9⟩

def c1 : ClState := ⟨0, 1⟩
def c2 : ClState := ⟨0, 2⟩
def c3 : ClState := ⟨0, 3⟩
def d1 : ClState := ⟨1, 1⟩

def uA1 : UIS := { u0 with queue := u0.queue ++ [(e0n, 1, ask1)] }
def uA2 : UIS := UserInteractionWitness.allocate uA1 e0n 1 ask1 ι1 []
def uB1 : UIS := { uA2 with queue := uA2.queue ++ [(e0n, 2, ask2)] }
def uB2 : UIS := UserInteractionWitness.allocate uB1 e0n 2 ask2 ι2 []
def uC1 : UIS := UserInteractionWitness.resolve uB2 e0n 1 ask1 1 42 (((e0n, 1), inA) :: uB2.state.directResponses)
def uD1 : UIS := UserInteractionWitness.resolve uC1 e0n 2 ask2 2 7 uC1.state.directResponses

/-! ## 1–3. The caller writes `call(1, ask₁)` -/

def ΛC0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, ΛC0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC0_data : ΛC0.data = clEnc c0 := by decide

def lwC1 : List (LocalStep E D) :=
  [.compute (clEnc c0 + sg call1), .write e0p (clEnc c0) (sg call1), .compute (clEnc c1)]
def ΛC1 : LocalView E D := lrun ΛC0 lwC1
def tC1 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c0 + sg call1), .write e0p (clEnc c0) (sg call1), .compute 0 (clEnc c1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tC1, k0.J ++ [⟨k0.η, creC, tC1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creC (some ⟨0, 0, 1, ΛC1, 0⟩) }

theorem committable_C1 : LocalExecutionAtCount ℓ 0 ΛC0 lwC1 (some ΛC1) :=
  ⟨⟨by simp [lwC1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwC1] at h⟩

theorem caller_conforms_1 : clP.Translation ΛC0 lwC1 :=
  ⟨c0, by rw [ΛC0_data]; rfl, Or.inr ⟨[], ΛC0, c0, [], _, c1, [.compute (clEnc c1)], .nil _ _,
    Or.inr ⟨call1, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C1.1⟩⟩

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

/-! ## 4–6. The service records `intent(ask₁)` with the new identity `ι₁` -/

def ΛU0 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creU (some ⟨1, 1, 0, ΛU0, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creU 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛU0_data : ΛU0.data = uiEnc u0 := by decide

def lwA : List (LocalStep E D) :=
  [.read e0n 0 (sg call1), .compute (uiEnc uA1), .duplicate e0n ι1 .pos, .compute (uiEnc uA2)]
def ΛU1 : LocalView E D := lrun ΛU0 lwA
def tA : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg call1), .compute 1 (uiEnc uA1), .duplicate 1 0 e0n ι1 .pos, .compute 1 (uiEnc uA2)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tA, k1.J ++ [⟨k1.η, creU, tA, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creU (some ⟨1, 1, 1, ΛU1, 1⟩) }

theorem committable_A : LocalExecutionAtCount ℓ 0 ΛU0 lwA (some ΛU1) := by
  refine ⟨⟨by simp [lwA], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k1.M e0n = some 1), ?_⟩, trivial, rfl⟩, fun h => by simp [lwA] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛU0, observe] at h <;> revert h <;> decide

theorem interaction_conforms_A : (WU.program I Ty.ui).Translation ΛU0 lwA := by
  refine ⟨u0, by rw [ΛU0_data]; exact uiDec_enc u0, Or.inr ⟨lwA.take 2, lrun ΛU0 (lwA.take 2), uA1,
    [.channel e0n (sg call1)], [.duplicate e0n ι1 .pos], uA2, [.compute (uiEnc uA2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e0n, 1, ask1, [], ι1, e0n, .pos, rfl, rfl, by decide,
      (by decide : ownerOf k1.M e0n = some 1), rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A.1⟩⟩
  exact StandardProgram.Intake.channel (P := WU.program I Ty.ui) (x1 := uA1) (.inl ⟨e0n, call1, rfl⟩)
    (.inl ⟨e0n, call1, rfl, .inr (.inl ⟨1, ask1, rfl, trivial, rfl⟩)⟩) (.nil _ _)

theorem realized_A : Execution ℓ k1.M 1 tA (applyPath k1.M tA) :=
  ⟨by simp [tA], ⟨⟨by decide, by decide, uiEnc u0, by decide⟩, by decide,
    ⟨uiEnc u0 + sg call1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨uiEnc uA1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creU 1 1 0 lwA) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tA) (r := some ΛU1) rfl (by decide) committable_A
    ⟨⟨rfl, rfl, 0, ι1, rfl, rfl, (setAt_id_self ι1).symm⟩, realized_A⟩
    ⟨creU, realized_A, by decide, rfl, rfl⟩ ⟨ΛU1, viewAfterCommit_id _, rfl⟩
    (by simp [tA, PrescribedNames, allocatedName, ι1])

/-- Computed: `ι₁` is allocated for the call `(e₀⁻, 1)` and pending, with the entry `intent(ask₁)`. -/
theorem allocated_pending : k2.M.2.lookup 1 = some (uiEnc uA2) ∧
    findKey (e0n, 1) uA2.state.requestIdentities = some ι1 ∧
    recordOf e0n 1 uA2.record = some (.intent ask1) :=
  ⟨by decide, rfl, rfl⟩

def s6 : S := { s5 with right := setAt s5.right creU none }

theorem step6 : CEMStep ℓ M0 s5 (.release creU 1 1) s6 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 7–9. The caller writes `call(2, ask₂)` -/

def ΛC2 : LocalView E D := observe k2 0
def s7 : S :=
  { s6 with right := setAt s6.right creC (some ⟨0, 2, 0, ΛC2, 2⟩), issued := fun y => s6.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s6 (.acquire creC 0 2) s7 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC2_data : ΛC2.data = clEnc c1 := by decide

def lwC2 : List (LocalStep E D) :=
  [.compute (clEnc c1 + sg call2), .write e0p (clEnc c1) (sg call2), .compute (clEnc c2)]
def ΛC3 : LocalView E D := lrun ΛC2 lwC2
def tC2 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c1 + sg call2), .write e0p (clEnc c1) (sg call2), .compute 0 (clEnc c2)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tC2, k2.J ++ [⟨k2.η, creC, tC2, none⟩], k2.η⟩
def s8 : S := { s7 with k := k3, right := setAt s7.right creC (some ⟨0, 2, 1, ΛC3, 2⟩) }

theorem committable_C2 : LocalExecutionAtCount ℓ 0 ΛC2 lwC2 (some ΛC3) :=
  ⟨⟨by simp [lwC2], trivial, ⟨(by decide : ownerOf k2.M e0p = some 0), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwC2] at h⟩

theorem caller_conforms_2 : clP.Translation ΛC2 lwC2 :=
  ⟨c1, by rw [ΛC2_data]; rfl, Or.inr ⟨[], ΛC2, c1, [], _, c2, [.compute (clEnc c2)], .nil _ _,
    Or.inr ⟨call2, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C2.1⟩⟩

theorem realized_C2 : Execution ℓ k2.M 0 tC2 (applyPath k2.M tC2) :=
  ⟨by simp [tC2], ⟨⟨clEnc c1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨clEnc c1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creC 0 2 0 lwC2) s8 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC2) (r := some ΛC3) rfl (by decide) committable_C2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C2⟩ ⟨creC, realized_C2, by decide, rfl, rfl⟩ ⟨ΛC3, viewAfterCommit_id _, rfl⟩
    (by simp [tC2, PrescribedNames, allocatedName])

def s9 : S := { s8 with right := setAt s8.right creC none }

theorem step9 : CEMStep ℓ M0 s8 (.release creC 0 2) s9 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 10–12. A new activation: bob's response for `ι₁` is ignored; `ι₂` is allocated -/

def ΛU2 : LocalView E D := observe k3 1
def s10 : S :=
  { s9 with right := setAt s9.right creU (some ⟨1, 3, 0, ΛU2, 3⟩), issued := fun y => s9.issued y ∨ y = 3 }

theorem step10 : CEMStep ℓ M0 s9 (.acquire creU 1 3) s10 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛU2_data : ΛU2.data = uiEnc uA2 := by decide

def lwB : List (LocalStep E D) :=
  [.compute (uiEnc uA2), .read e0n 0 (sg call2), .compute (uiEnc uB1), .duplicate e0n ι2 .pos,
    .compute (uiEnc uB2)]
def ΛU3 : LocalView E D := lrun ΛU2 lwB
def tB : List (GlobalStep Nat E D) :=
  [.compute 1 (uiEnc uA2), .read e0p 0 (sg call2), .compute 1 (uiEnc uB1), .duplicate 1 0 e0n ι2 .pos,
    .compute 1 (uiEnc uB2)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tB, k3.J ++ [⟨k3.η, creU, tB, none⟩], k3.η⟩
def s11 : S := { s10 with k := k4, right := setAt s10.right creU (some ⟨1, 3, 1, ΛU3, 3⟩) }

theorem committable_B : LocalExecutionAtCount ℓ 0 ΛU2 lwB (some ΛU3) := by
  refine ⟨⟨by simp [lwB], trivial, ⟨(by decide : ownerOf k3.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k3.M e0n = some 1), ?_⟩, trivial, rfl⟩, fun h => by simp [lwB] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛU2, observe] at h <;> revert h <;> decide

theorem interaction_conforms_B : (WU.program I Ty.ui).Translation ΛU2 lwB := by
  refine ⟨uA2, by rw [ΛU2_data]; exact uiDec_enc uA2, Or.inr ⟨lwB.take 3, lrun ΛU2 (lwB.take 3), uB1,
    [.external inB1, .channel e0n (sg call2)], [.duplicate e0n ι2 .pos], uB2, [.compute (uiEnc uB2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e0n, 2, ask2, [], ι2, e0n, .pos, rfl, rfl, by decide,
      (by decide : ownerOf k3.M e0n = some 1), rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_B.1⟩⟩
  refine StandardProgram.Intake.external (P := WU.program I Ty.ui) (x1 := uA2) (.inr ⟨inB1, rfl⟩)
    (.inr ⟨inB1, rfl, .inl rfl⟩) ?_
  exact StandardProgram.Intake.channel (P := WU.program I Ty.ui) (x1 := uB1) (.inl ⟨e0n, call2, rfl⟩)
    (.inl ⟨e0n, call2, rfl, .inr (.inl ⟨2, ask2, rfl, trivial, rfl⟩)⟩) (.nil _ _)

theorem realized_B : Execution ℓ k3.M 1 tB (applyPath k3.M tB) :=
  ⟨by simp [tB], ⟨⟨uiEnc uA2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, uiEnc uA2, by decide⟩, by decide,
    ⟨uiEnc uA2 + sg call2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨uiEnc uB1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step11 : CEMStep ℓ M0 s10 (.commit creU 1 3 0 lwB) s11 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tB) (r := some ΛU3) rfl (by decide) committable_B
    ⟨⟨rfl, rfl, rfl, 0, ι2, rfl, rfl, (setAt_id_self ι2).symm⟩, realized_B⟩
    ⟨creU, realized_B, by decide, rfl, rfl⟩ ⟨ΛU3, viewAfterCommit_id _, rfl⟩
    (by simp [tB, PrescribedNames, allocatedName, ι2])

/-- Computed: bob is not a responder of `ask₁`, so no response of bob can resolve `ι₁`
    (`Resolvable` fails for every call and question); after the activation that took in
    bob's input, `ι₁` is still pending with the entry `intent(ask₁)`, across activations. -/
theorem wrong_responder_refused :
    (∀ cb κ q, ¬ WU.Resolvable uA2 ι1 2 cb κ q) ∧
    k4.M.2.lookup 1 = some (uiEnc uB2) ∧ recordOf e0n 1 uB2.record = some (.intent ask1) := by
  refine ⟨?_, by decide, rfl⟩
  rintro cb κ q ⟨hid, hrec, hu⟩
  change 2 ∈ q.responders at hu
  have hm := findKey_mem hid
  simp only [uA2, UserInteractionWitness.allocate, uA1, u0, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hm
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hm
  have h1 : recordOf e0n 1 uA2.record = some (.intent ask1) := rfl
  rw [h1] at hrec
  injection hrec with hq
  injection hq with hq
  subst hq
  exact absurd hu (by decide)

def s12 : S := { s11 with right := setAt s11.right creU none }

theorem step12 : CEMStep ℓ M0 s11 (.release creU 1 3) s12 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 13–15. The delegate writes `resp(ι₂, bob, 7)` -/

def ΛD0 : LocalView E D := observe k4 2
def s13 : S :=
  { s12 with right := setAt s12.right creD (some ⟨2, 4, 0, ΛD0, 4⟩), issued := fun y => s12.issued y ∨ y = 4 }

theorem step13 : CEMStep ℓ M0 s12 (.acquire creD 2 4) s13 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creD) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛD0_data : ΛD0.data = clEnc d0 := by decide

def lwD1 : List (LocalStep E D) :=
  [.compute (clEnc d0 + sg resp27), .write e1p (clEnc d0) (sg resp27), .compute (clEnc d1)]
def ΛD1 : LocalView E D := lrun ΛD0 lwD1
def tD1 : List (GlobalStep Nat E D) :=
  [.compute 2 (clEnc d0 + sg resp27), .write e1p (clEnc d0) (sg resp27), .compute 2 (clEnc d1)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tD1, k4.J ++ [⟨k4.η, creD, tD1, none⟩], k4.η⟩
def s14 : S := { s13 with k := k5, right := setAt s13.right creD (some ⟨2, 4, 1, ΛD1, 4⟩) }

theorem committable_D1 : LocalExecutionAtCount ℓ 0 ΛD0 lwD1 (some ΛD1) :=
  ⟨⟨by simp [lwD1], trivial, ⟨(by decide : ownerOf k4.M e1p = some 2), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwD1] at h⟩

theorem delegate_conforms : clP.Translation ΛD0 lwD1 :=
  ⟨d0, by rw [ΛD0_data]; rfl, Or.inr ⟨[], ΛD0, d0, [], _, d1, [.compute (clEnc d1)], .nil _ _,
    Or.inr ⟨resp27, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_D1.1⟩⟩

theorem realized_D1 : Execution ℓ k4.M 2 tD1 (applyPath k4.M tD1) :=
  ⟨by simp [tD1], ⟨⟨clEnc d0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨clEnc d0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step14 : CEMStep ℓ M0 s13 (.commit creD 2 4 0 lwD1) s14 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tD1) (r := some ΛD1) rfl (by decide) committable_D1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_D1⟩ ⟨creD, realized_D1, by decide, rfl, rfl⟩ ⟨ΛD1, viewAfterCommit_id _, rfl⟩
    (by simp [tD1, PrescribedNames, allocatedName])

def s15 : S := { s14 with right := setAt s14.right creD none }

theorem step15 : CEMStep ℓ M0 s14 (.release creD 2 4) s15 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 16–19. A third activation: a direct and a delegated response -/

def ΛU4 : LocalView E D := observe k5 1
def s16 : S :=
  { s15 with right := setAt s15.right creU (some ⟨1, 5, 0, ΛU4, 5⟩), issued := fun y => s15.issued y ∨ y = 5 }

theorem step16 : CEMStep ℓ M0 s15 (.acquire creU 1 5) s16 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛU4_data : ΛU4.data = uiEnc uB2 := by decide

def lwC : List (LocalStep E D) :=
  [.compute (uiEnc uC1), .compute (uiEnc uC1 + sg ok142), .write e0n (uiEnc uC1) (sg ok142), .compute (uiEnc uC1)]
def ΛU5 : LocalView E D := lrun ΛU4 lwC
def tCm : List (GlobalStep Nat E D) :=
  [.compute 1 (uiEnc uC1), .compute 1 (uiEnc uC1 + sg ok142), .write e0n (uiEnc uC1) (sg ok142), .compute 1 (uiEnc uC1)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tCm, k5.J ++ [⟨k5.η, creU, tCm, none⟩], k5.η⟩
def s17 : S := { s16 with k := k6, right := setAt s16.right creU (some ⟨1, 5, 1, ΛU5, 5⟩) }

theorem committable_C : LocalExecutionAtCount ℓ 0 ΛU4 lwC (some ΛU5) :=
  ⟨⟨by simp [lwC], trivial, trivial, ⟨(by decide : ownerOf k5.M e0n = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwC] at h⟩

theorem interaction_conforms_C : (WU.program I Ty.ui).Translation ΛU4 lwC := by
  refine ⟨uB2, by rw [ΛU4_data]; exact uiDec_enc uB2, Or.inr ⟨lwC.take 1, lrun ΛU4 (lwC.take 1), uC1,
    [.external inA], ToolWitness.replySteps (uiEnc uC1) e0n ok142, uC1, [.compute (uiEnc uC1)], ?_,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, ask1, 42, rfl, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_C.1⟩⟩
  exact StandardProgram.Intake.external (P := WU.program I Ty.ui) (x1 := uC1) (.inr ⟨inA, rfl⟩)
    (.inr ⟨inA, rfl, .inr ⟨ι1, 1, 42, (), e0n, 1, ask1, rfl, rfl, trivial,
      ⟨rfl, rfl, (by decide : 1 ∈ ask1.responders)⟩, rfl⟩⟩) (.nil _ _)

theorem realized_C : Execution ℓ k5.M 1 tCm (applyPath k5.M tCm) :=
  ⟨by simp [tCm], ⟨⟨uiEnc uB2, by decide, trivial⟩, rfl, ⟨uiEnc uC1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨uiEnc uC1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step17 : CEMStep ℓ M0 s16 (.commit creU 1 5 0 lwC) s17 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tCm) (r := some ΛU5) rfl (by decide) committable_C
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, realized_C⟩ ⟨creU, realized_C, by decide, rfl, rfl⟩ ⟨ΛU5, viewAfterCommit_id _, rfl⟩
    (by simp [tCm, PrescribedNames, allocatedName])

/-- Computed: alice's authorized response resolves `ι₁`: the entry becomes `done(ask₁, 42)`
    with responder alice, the response is stored for the call, and `ok(1, 42)` reaches
    the caller. -/
theorem direct_resolved : findKey (e0n, 1) uC1.state.responders = some 1 ∧
    recordOf e0n 1 uC1.record = some (.done ask1 42) ∧ findKey (e0n, 1) uC1.state.directResponses = some inA ∧
    (observe k6 0).incoming e0p = sg ok142 :=
  ⟨rfl, rfl, rfl, by decide⟩

theorem ΛU5_data : ΛU5.data = uiEnc uC1 := rfl

def lwD : List (LocalStep E D) :=
  [.read e1n 0 (sg resp27), .compute (uiEnc uD1), .compute (uiEnc uD1 + sg ok27),
    .write e0n (uiEnc uD1) (sg ok27), .compute (uiEnc uD1)]
def ΛU6 : LocalView E D := lrun ΛU5 lwD
def tDm : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg resp27), .compute 1 (uiEnc uD1), .compute 1 (uiEnc uD1 + sg ok27),
    .write e0n (uiEnc uD1) (sg ok27), .compute 1 (uiEnc uD1)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tDm, k6.J ++ [⟨k6.η, creU, tDm, none⟩], k6.η⟩
def s18 : S := { s17 with k := k7, right := setAt s17.right creU (some ⟨1, 5, 2, ΛU6, 5⟩) }

theorem committable_D : LocalExecutionAtCount ℓ 1 ΛU5 lwD (some ΛU6) :=
  ⟨⟨by simp [lwD], ⟨(by decide : ownerOf k5.M e1n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k5.M e0n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwD] at h⟩

theorem interaction_conforms_D : (WU.program I Ty.ui).Translation ΛU5 lwD := by
  refine ⟨uC1, by rw [ΛU5_data]; exact uiDec_enc uC1, Or.inr ⟨lwD.take 2, lrun ΛU5 (lwD.take 2), uD1,
    [.channel e1n (sg resp27)], ToolWitness.replySteps (uiEnc uD1) e0n ok27, uD1, [.compute (uiEnc uD1)], ?_,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 2, ask2, 7, rfl, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_D.1⟩⟩
  exact StandardProgram.Intake.channel (P := WU.program I Ty.ui) (x1 := uD1) (.inl ⟨e1n, resp27, rfl⟩)
    (.inl ⟨e1n, resp27, rfl, .inr (.inr ⟨ι2, 2, 7, e0n, 2, ask2, by decide, rfl,
      ⟨rfl, rfl, (by decide : 2 ∈ ask2.responders)⟩, rfl⟩)⟩) (.nil _ _)

theorem realized_D : Execution ℓ k6.M 1 tDm (applyPath k6.M tDm) :=
  ⟨by simp [tDm], ⟨⟨by decide, by decide, uiEnc uC1, by decide⟩, by decide,
    ⟨uiEnc uC1 + sg resp27, by decide, trivial⟩, rfl, ⟨uiEnc uD1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨uiEnc uD1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step18 : CEMStep ℓ M0 s17 (.commit creU 1 5 1 lwD) s18 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tDm) (r := some ΛU6) rfl (by decide) committable_D
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_D⟩ ⟨creU, realized_D, by decide, rfl, rfl⟩ ⟨ΛU6, viewAfterCommit_id _, rfl⟩
    (by simp [tDm, PrescribedNames, allocatedName])

/-- Computed: the delegated response read through the delegation end `e₁⁻` resolves `ι₂`
    with `(bob, 7)` and completes the entry `done(ask₂, 7)`; `ok(2, 7)` follows `ok(1, 42)` to
    the caller. -/
theorem delegated_resolved : e1n ∈ uC1.state.delegationEnds ∧
    findKey (e0n, 2) uD1.state.responders = some 2 ∧ recordOf e0n 2 uD1.record = some (.done ask2 7) ∧
    (observe k7 0).incoming e0p = sg ok142 + sg ok27 :=
  ⟨by decide, rfl, rfl, by decide⟩

def s19 : S := { s18 with right := setAt s18.right creU none }

theorem step19 : CEMStep ℓ M0 s18 (.release creU 1 5) s19 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 20–22. The caller repeats `call(1, ask₁)` -/

def ΛC4 : LocalView E D := observe k7 0
def s20 : S :=
  { s19 with right := setAt s19.right creC (some ⟨0, 6, 0, ΛC4, 7⟩), issued := fun y => s19.issued y ∨ y = 6 }

theorem step20 : CEMStep ℓ M0 s19 (.acquire creC 0 6) s20 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC4_data : ΛC4.data = clEnc c2 := by decide

def lwC3 : List (LocalStep E D) :=
  [.compute (clEnc c2 + sg call1), .write e0p (clEnc c2) (sg call1), .compute (clEnc c3)]
def ΛC5 : LocalView E D := lrun ΛC4 lwC3
def tC3 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c2 + sg call1), .write e0p (clEnc c2) (sg call1), .compute 0 (clEnc c3)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tC3, k7.J ++ [⟨k7.η, creC, tC3, none⟩], k7.η⟩
def s21 : S := { s20 with k := k8, right := setAt s20.right creC (some ⟨0, 6, 1, ΛC5, 7⟩) }

theorem committable_C3 : LocalExecutionAtCount ℓ 0 ΛC4 lwC3 (some ΛC5) :=
  ⟨⟨by simp [lwC3], trivial, ⟨(by decide : ownerOf k7.M e0p = some 0), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwC3] at h⟩

theorem caller_conforms_3 : clP.Translation ΛC4 lwC3 :=
  ⟨c2, by rw [ΛC4_data]; rfl, Or.inr ⟨[], ΛC4, c2, [], _, c3, [.compute (clEnc c3)], .nil _ _,
    Or.inr ⟨call1, rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C3.1⟩⟩

theorem realized_C3 : Execution ℓ k7.M 0 tC3 (applyPath k7.M tC3) :=
  ⟨by simp [tC3], ⟨⟨clEnc c2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨clEnc c2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step21 : CEMStep ℓ M0 s20 (.commit creC 0 6 0 lwC3) s21 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC3) (r := some ΛC5) rfl (by decide) committable_C3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C3⟩ ⟨creC, realized_C3, by decide, rfl, rfl⟩ ⟨ΛC5, viewAfterCommit_id _, rfl⟩
    (by simp [tC3, PrescribedNames, allocatedName])

def s22 : S := { s21 with right := setAt s21.right creC none }

theorem step22 : CEMStep ℓ M0 s21 (.release creC 0 6) s22 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 23–24. The service repeats the recorded resolution for the duplicate call -/

def ΛU7 : LocalView E D := observe k8 1
def s23 : S :=
  { s22 with right := setAt s22.right creU (some ⟨1, 7, 0, ΛU7, 8⟩), issued := fun y => s22.issued y ∨ y = 7 }

theorem step23 : CEMStep ℓ M0 s22 (.acquire creU 1 7) s23 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛU7_data : ΛU7.data = uiEnc uD1 := by decide

def lwE : List (LocalStep E D) :=
  [.read e0n 0 (sg call1), .compute (uiEnc uD1), .compute (uiEnc uD1 + sg ok142),
    .write e0n (uiEnc uD1) (sg ok142), .compute (uiEnc uD1)]
def ΛU8 : LocalView E D := lrun ΛU7 lwE
def tE : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg call1), .compute 1 (uiEnc uD1), .compute 1 (uiEnc uD1 + sg ok142),
    .write e0n (uiEnc uD1) (sg ok142), .compute 1 (uiEnc uD1)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tE, k8.J ++ [⟨k8.η, creU, tE, none⟩], k8.η⟩
def s24 : S := { s23 with k := k9, right := setAt s23.right creU (some ⟨1, 7, 1, ΛU8, 8⟩) }

theorem committable_E : LocalExecutionAtCount ℓ 0 ΛU7 lwE (some ΛU8) :=
  ⟨⟨by simp [lwE], ⟨(by decide : ownerOf k8.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k8.M e0n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwE] at h⟩

theorem interaction_conforms_E : (WU.program I Ty.ui).Translation ΛU7 lwE := by
  refine ⟨uD1, by rw [ΛU7_data]; exact uiDec_enc uD1, Or.inr ⟨lwE.take 2, lrun ΛU7 (lwE.take 2), uD1,
    [.channel e0n (sg call1)], ToolWitness.replySteps (uiEnc uD1) e0n ok142, uD1, [.compute (uiEnc uD1)], ?_,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, ask1, 42, rfl, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_E.1⟩⟩
  exact StandardProgram.Intake.channel (P := WU.program I Ty.ui) (x1 := uD1) (.inl ⟨e0n, call1, rfl⟩)
    (.inl ⟨e0n, call1, rfl, .inl rfl⟩) (.nil _ _)

theorem realized_E : Execution ℓ k8.M 1 tE (applyPath k8.M tE) :=
  ⟨by simp [tE], ⟨⟨by decide, by decide, uiEnc uD1, by decide⟩, by decide,
    ⟨uiEnc uD1 + sg call1, by decide, trivial⟩, rfl, ⟨uiEnc uD1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨uiEnc uD1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step24 : CEMStep ℓ M0 s23 (.commit creU 1 7 0 lwE) s24 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tE) (r := some ΛU8) rfl (by decide) committable_E
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_E⟩ ⟨creU, realized_E, by decide, rfl, rfl⟩ ⟨ΛU8, viewAfterCommit_id _, rfl⟩
    (by simp [tE, PrescribedNames, allocatedName])

/-- Computed: the duplicate call gets the recorded resolution `ok(1, 42)` again, with the
    service's state unchanged. -/
theorem duplicate_receipt : (observe k9 0).incoming e0p = sg ok142 + sg ok27 + sg ok142 ∧
    k9.M.2.lookup 1 = some (uiEnc uD1) :=
  ⟨by decide, by decide⟩

/-- Computed (the User Interaction contract `Obs`): alice, an observer of `ask₁`, may see its resolution in
    the committed data; bob, who is not, may see no resolution of `ι₁`, for any question,
    principal and answer. -/
theorem observer_visible : WU.service.Visible 1 (uiEnc uD1) (.resolved ι1 ask1 1 42) :=
  ⟨⟨ToolWitness.toState uD1, e0n, 1, by show (uiDec (uiEnc uD1)).map ToolWitness.toState = _; rw [uiDec_enc]; rfl,
    rfl, rfl, rfl⟩, (by decide : 1 ∈ ask1.observers)⟩

theorem non_observer_not_visible : ∀ q u r, ¬ WU.service.Visible 2 (uiEnc uD1) (.resolved ι1 q u r) := by
  rintro q u r ⟨⟨st, cb, κ, hd, hid, hrec, -⟩, hobs⟩
  change 2 ∈ q.observers at hobs
  have hdec : WU.service.tool.decode (uiEnc uD1) = some (ToolWitness.toState uD1) := by
    show (uiDec (uiEnc uD1)).map ToolWitness.toState = _; rw [uiDec_enc]; rfl
  rw [hdec] at hd
  obtain rfl := Option.some.inj hd
  change findKey (cb, κ) uD1.state.requestIdentities = some ι1 at hid
  change recordOf cb κ uD1.record = some (.done q r) at hrec
  have hm := findKey_mem hid
  have hl : uD1.state.requestIdentities = [((e0n, 2), ι2), ((e0n, 1), ι1)] := rfl
  rw [hl] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨-, h⟩ | ⟨⟨rfl, rfl⟩, -⟩
  · exact absurd h (by decide)
  · have h1 : recordOf e0n 1 uD1.record = some (.done ask1 42) := rfl
    rw [h1] at hrec
    injection hrec with hq
    injection hq with hq
    subst hq
    exact absurd hobs (by decide)

/-! ## 25. A restore -/

def k10 : EMState Nat E D := ⟨replay M0 (k9.J.take 3), k9.J.take 3, k9.η + 1⟩
def s25 : S := { k := k10, right := fun _ => none, issued := s24.issued, forgotten := fun f => s24.forgotten f ∧ f < 3 }

theorem step25 : CEMStep ℓ M0 s24 (.restore 3) s25 :=
  .other (DEMStep.restore ⟨by decide, rfl⟩ id) (fun _ _ _ _ _ h => by cases h)

/-! ## 26–27. Bob's response for the dropped identity `ι₂` is ignored -/

def ΛU9 : LocalView E D := observe k10 1
def s26 : S :=
  { s25 with right := setAt s25.right creU (some ⟨1, 8, 0, ΛU9, 3⟩), issued := fun y => s25.issued y ∨ y = 8 }

theorem step26 : CEMStep ℓ M0 s25 (.acquire creU 1 8) s26 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creU) (by decide) (by decide) rfl)
    (by rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛU9_data : ΛU9.data = uiEnc uA2 := by decide

def lwF : List (LocalStep E D) := [.compute (uiEnc uA2), .compute (uiEnc uA2)]
def ΛU10 : LocalView E D := lrun ΛU9 lwF
def tF : List (GlobalStep Nat E D) := [.compute 1 (uiEnc uA2), .compute 1 (uiEnc uA2)]
def k11 : EMState Nat E D := ⟨applyPath k10.M tF, k10.J ++ [⟨k10.η, creU, tF, none⟩], k10.η⟩
def s27 : S := { s26 with k := k11, right := setAt s26.right creU (some ⟨1, 8, 1, ΛU10, 3⟩) }

theorem committable_F : LocalExecutionAtCount ℓ 0 ΛU9 lwF (some ΛU10) :=
  ⟨⟨by simp [lwF], trivial, trivial, rfl⟩, fun h => by simp [lwF] at h⟩

theorem interaction_conforms_F : (WU.program I Ty.ui).Translation ΛU9 lwF := by
  refine ⟨uA2, by rw [ΛU9_data]; exact uiDec_enc uA2, Or.inr ⟨lwF.take 1, lrun ΛU9 (lwF.take 1), uA2,
    [.external inB2], [], uA2, [.compute (uiEnc uA2)], ?_, Or.inl ⟨rfl, rfl, by simp⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_F.1⟩⟩
  exact StandardProgram.Intake.external (P := WU.program I Ty.ui) (x1 := uA2) (.inr ⟨inB2, rfl⟩)
    (.inr ⟨inB2, rfl, .inl rfl⟩) (.nil _ _)

theorem realized_F : Execution ℓ k10.M 1 tF (applyPath k10.M tF) :=
  ⟨by simp [tF], ⟨⟨uiEnc uA2, by decide, trivial⟩, rfl, ⟨uiEnc uA2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step27 : CEMStep ℓ M0 s26 (.commit creU 1 8 0 lwF) s27 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tF) (r := some ΛU10) rfl (by decide) committable_F
    ⟨⟨rfl, rfl, rfl⟩, realized_F⟩ ⟨creU, realized_F, by decide, rfl, rfl⟩ ⟨ΛU10, viewAfterCommit_id _, rfl⟩
    (by simp [tF, PrescribedNames, allocatedName])

/-- Computed: after the restore the service's data is again the state with `ι₁` pending and
    no `ι₂`: `ι₂` is no call's identity, so no response for it can be admitted (it is
    ignored), and the resolution of `ι₁` is lost with the commits after the prefix. -/
theorem restored_not_pending : k10.M.2.lookup 1 = some (uiEnc uA2) ∧
    (∀ u cb κ q, ¬ WU.Resolvable uA2 ι2 u cb κ q) ∧
    recordOf e0n 1 uA2.record = some (.intent ask1) ∧ k11.M.2.lookup 1 = some (uiEnc uA2) := by
  refine ⟨by decide, ?_, rfl, by decide⟩
  rintro u cb κ q ⟨hid, -, -⟩
  have hm := findKey_mem hid
  have hl : uA2.state.requestIdentities = [((e0n, 1), ι1)] := rfl
  rw [hl] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  exact absurd hm.2 (by decide)

/-! ## The run conforms: a typed Concrete Execution Model run (type stability), restore included -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creC ∨ c = creU ∨ c = creD

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (clEnc c0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.cl, c0, rfl, trivial, rfl⟩
  · have h1 : M0.2.lookup 1 = some (uiEnc u0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.ui, u0, rfl, trivial, ⟨rfl, rfl, rfl⟩⟩
  · have h2 : M0.2.lookup 2 = some (clEnc d0) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.cl, d0, rfl, trivial, rfl⟩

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
theorem ui_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WU.program I Ty.ui).Translation Λ lw) :
    I.program .ui Λ lw := by rw [instance_program_eq .ui]; exact h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s27 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .cl) (st := c0) (by rw [ΛC0_data]; rfl) (cl_prog caller_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .ui) (st := u0) (by rw [ΛU0_data]; rfl) (ui_prog interaction_conforms_A)) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step8 rfl (τ := .cl) (st := c1) (by rw [ΛC2_data]; rfl) (cl_prog caller_conforms_2)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step10 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step11 rfl (τ := .ui) (st := uA2) (by rw [ΛU2_data]; rfl) (ui_prog interaction_conforms_B)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step13 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step14 rfl (τ := .cl) (st := d0) (by rw [ΛD0_data]; rfl) (cl_prog delegate_conforms)) <|
  .step (conformingStep_of_not_commit step15 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step17 rfl (τ := .ui) (st := uB2) (by rw [ΛU4_data]; rfl) (ui_prog interaction_conforms_C)) <|
  .step (conformingStep_of_commit step18 rfl (τ := .ui) (st := uC1) (by rw [ΛU5_data]; rfl) (ui_prog interaction_conforms_D)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step20 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step21 rfl (τ := .cl) (st := c2) (by rw [ΛC4_data]; rfl) (cl_prog caller_conforms_3)) <|
  .step (conformingStep_of_not_commit step22 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step23 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step24 rfl (τ := .ui) (st := uD1) (by rw [ΛU7_data]; rfl) (ui_prog interaction_conforms_E)) <|
  .step (conformingStep_of_not_commit step25 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step26 (fun _ _ _ _ _ h => by cases h)) <|
  .single (conformingStep_of_commit step27 rfl (τ := .ui) (st := uA2) (by rw [ΛU9_data]; rfl) (ui_prog interaction_conforms_F))

/-- Type stability on the run, after the restore: every executor holds data of the type of its initial
    state. -/
theorem typed_run : ∀ b c d, (identities M0 k11.J).executor b = some c → Conforming c → k11.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k11.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creC 0 0, s1⟩,
   ⟨s1, .commit creC 0 0 0 lwC1, s2⟩,
   ⟨s2, .release creC 0 0, s3⟩,
   ⟨s3, .acquire creU 1 1, s4⟩,
   ⟨s4, .commit creU 1 1 0 lwA, s5⟩,
   ⟨s5, .release creU 1 1, s6⟩,
   ⟨s6, .acquire creC 0 2, s7⟩,
   ⟨s7, .commit creC 0 2 0 lwC2, s8⟩,
   ⟨s8, .release creC 0 2, s9⟩,
   ⟨s9, .acquire creU 1 3, s10⟩,
   ⟨s10, .commit creU 1 3 0 lwB, s11⟩,
   ⟨s11, .release creU 1 3, s12⟩,
   ⟨s12, .acquire creD 2 4, s13⟩,
   ⟨s13, .commit creD 2 4 0 lwD1, s14⟩,
   ⟨s14, .release creD 2 4, s15⟩,
   ⟨s15, .acquire creU 1 5, s16⟩,
   ⟨s16, .commit creU 1 5 0 lwC, s17⟩,
   ⟨s17, .commit creU 1 5 1 lwD, s18⟩,
   ⟨s18, .release creU 1 5, s19⟩,
   ⟨s19, .acquire creC 0 6, s20⟩,
   ⟨s20, .commit creC 0 6 0 lwC3, s21⟩,
   ⟨s21, .release creC 0 6, s22⟩,
   ⟨s22, .acquire creU 1 7, s23⟩,
   ⟨s23, .commit creU 1 7 0 lwE, s24⟩,
   ⟨s24, .restore 3, s25⟩,
   ⟨s25, .acquire creU 1 8, s26⟩,
   ⟨s26, .commit creU 1 8 0 lwF, s27⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8,
    rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15,
    rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22,
    rfl, step23, rfl, step24, rfl, step25, rfl, step26, rfl, step27, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The User Interaction contract on the run (an application of the general theorem) -/

/-- **The User Interaction contract on the run**: the service satisfies the User Interaction contract (the
    Tool contract and the identity and response clauses) on its retained history at every prefix of
    the run, across the restore (`UserInteractionWitness.satisfies_contract_throughout`). -/
theorem interaction_satisfies_contract_throughout :
    SatisfiedThroughout (fun h => WU.service.Contract h) creU tr := by
  refine UserInteractionWitness.satisfies_contract_throughout (I := I) (τ := Ty.ui) coreRun valid_M0 replies uiDec_enc ?_ ?_
  · intro t _ d hd
    have h1 : M0.2.lookup 1 = some (uiEnc u0) := by decide
    have hd' : d = uiEnc u0 := Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨u0, uiDec_enc u0, rfl, rfl, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creU = some ⟨1, 1, 0, ΛU0, 1⟩))
      exact interaction_conforms_A
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s10.right creU = some ⟨1, 3, 0, ΛU2, 3⟩))
      exact interaction_conforms_B
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s16.right creU = some ⟨1, 5, 0, ΛU4, 5⟩))
      exact interaction_conforms_C
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s17.right creU = some ⟨1, 5, 1, ΛU5, 5⟩))
      exact interaction_conforms_D
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s23.right creU = some ⟨1, 7, 0, ΛU7, 8⟩))
      exact interaction_conforms_E
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s26.right creU = some ⟨1, 8, 0, ΛU9, 3⟩))
      exact interaction_conforms_F

end Entelia.SEL.Runs.UserInteraction
