/-
  Entelia-SEL — Realization runs, the life of a question (`spec/sel.md`: the User Interaction contract, the
  Tool contract)

  The reclaiming User Interaction witness (`ReclaimingInteraction.lean`) as an executor of a Concrete
  Execution Model instance with two types, both Standard Programs: the service, and a client that takes in
  what it is sent and writes, hands over or spawns as it chooses (a witness choice, not an SEL concept).
  Questions are numbers; every question may be answered by the user `bob` (`1`) and by the operator `carol`
  (`2`), and is observed by `bob`. An external response is authorized for `carol` alone.

  The initial configuration has the asker (`0`), `bob` (`1`) and the service (`2`): `e₀` joins the
  asker and the service, `e₁` joins `bob` and the service and carries notices one way and delegated
  responses the other, and the service holds both ends of `e₂`, across which it allocates identities.

  `lifetime`: question 1 is asked, shown to `bob`, answered by `bob`, replied, told, released by the
  asker and removed with its identity, responder and response. Question 2 is asked and `bob` never
  answers: `carol`, whom the question allows and the external authorization lets, submits `withdrawn`,
  which is an answer like any other, and the question is released and removed in the same way. At the
  end the clients hand their ends back, the service closes its channels and ends.

  `abandoned`: the question is asked and nobody answers. The service hands its end of `e₀` to the asker
  and its end of `e₁` to `bob`, closes the channels it alone holds and, holding no end, ends with the
  intent in its record. The asker closes `e₀`, spawns a new service and asks it.

  Both are the Concrete Execution Model runs (`lifetime_run`, `abandoned_run`) in which every retained
  commit is one of its program (`lifetime_conforms`, `abandoned_conforms`), so the service satisfies the
  User Interaction contract and tells nothing it has not recorded (`lifetime_contract`, `lifetime_announced`,
  `abandoned_contract`).
-/

import Entelia.SEL.Witness.ReclaimingInteraction
import Entelia.SEL.Proofs.ClosedEnds
import Entelia.Reference.Script

namespace Entelia.SEL.Runs.InteractionLifetime

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.SEL Entelia.SEL.Witness Entelia.Reference
open Entelia.SEL.Witness.ReclaimingInteractionWitness

deriving instance DecidableEq for Entelia.SEL.Tool.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.ReleasingState
deriving instance DecidableEq for Entelia.SEL.Witness.ReclaimingCore
deriving instance DecidableEq for Entelia.SEL.UserInteractionService.Observation

/-! ## Messages, types and the service -/

abbrev E := ChannelName Nat Nat

/-- An external response: the identity it names, the answer and the credential. -/
structure Submission where
  identity : E
  answer : Nat
  credential : Nat
  deriving DecidableEq

abbrev Item := UserInteractionService.Observation E Nat Nat Nat
abbrev Service := ReclaimingState E Nat Nat Nat Submission

/-- A client's state: the results and the notices it has read. -/
structure Client where
  results : List (Nat × Nat)
  seen : List Item
  deriving DecidableEq

inductive Msg where
  | client (x : Client)
  | service (x : Service)
  | call (κ q : Nat)
  | ok (κ r : Nat)
  | uncertain (κ : Nat)
  | release (n : Nat)
  | notice (i : Item)
  | response (ι : E) (u r : Nat)
  deriving DecidableEq

abbrev D := MessageMultiset Msg

def sg (μ : Msg) : D := MessageMultiset.single μ

inductive Ty where
  | client
  | service
  deriving DecidableEq

def St : Ty → Type
  | .client => Client
  | .service => Service

def enc : (Σ τ : Ty, St τ) → Msg
  | ⟨.client, x⟩ => .client x
  | ⟨.service, x⟩ => .service x

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .client x => some ⟨.client, x⟩
  | .service x => some ⟨.service, x⟩
  | _ => none

def Fresh (x : Service) : Prop :=
  x.record = [] ∧ x.queue = [] ∧ x.low = [] ∧ x.state.requestIdentities = [] ∧ x.state.owed = []

def Init : (τ : Ty) → St τ → Prop
  | .client, x => x = ⟨[], []⟩
  | .service, x => Fresh x

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

def serviceEnc (x : Service) : D := sg (.service x)

def serviceDec (d : D) : Option Service :=
  match MessageMultiset.theOnly d with
  | some (.service x) => some x
  | _ => none

theorem serviceDec_enc (x : Service) : serviceDec (serviceEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.service x)) with
    | some (.service x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

def bob : Nat := 1
def carol : Nat := 2

/-- The service: `bob` and `carol` may answer every question, `bob` observes it, and the external
    authorization accepts the operator's credential `99` for `carol` and lets only `carol` respond. -/
def W : ReclaimingInteractionWitness E Msg Nat Nat Nat Submission Nat Unit E where
  protocol := {
    call := fun | .call κ q => some (κ, q) | _ => none
    reply := fun | .ok κ r => some (κ, .ok r) | .uncertain κ => some (κ, .uncertain) | _ => none }
  accepts _ _ _ := True
  releaseBelow := fun | .release n => some n | _ => none
  okMessage := .ok
  uncertainMessage := .uncertain
  notice := .notice
  mayRespond _ u := u = bob ∨ u = carol
  mayObserve _ u := decide (u = bob)
  response := fun | .response ι u r => some (ι, u, r) | _ => none
  responseOf m := some (m.identity, m.answer)
  authorization := ⟨fun k => if k = 99 then some (carol, ()) else none, fun u _ _ => u = carol⟩
  cred := (·.credential)
  respond ι := ι
  enc := serviceEnc
  decode := serviceDec

theorem messages : W.Messages := ⟨⟨fun _ _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-- The notice a message carries. -/
def announce (_ : Endpoint E) : Msg → Option Item
  | .notice i => some i
  | _ => none

theorem announces : W.Announces announce :=
  ⟨fun _ _ _ h => (Option.some.inj h).symm, fun _ _ _ => rfl⟩

/-! ## The client -/

def clientEnc (x : Client) : D := sg (.client x)

/-- What a client does in a commit. -/
inductive Act where
  | write (p : Endpoint E) (v : D)
  | hand (p : Endpoint E)
  | close (e : E)
  | spawn (x : Service) (e : E) (σ : Sign)

/-- The local steps of an act, the state's message being `d`. -/
def Act.steps (d : D) : Act → List (LocalStep E D)
  | .write p v => [.compute (d + v), .write p d v]
  | .hand p => [.transfer p p]
  | .close e => [.close e]
  | .spawn x e σ => [.compute (d + serviceEnc x), .spawn (serviceEnc x) e σ]

def Act.typed : Act → Prop
  | .spawn x _ _ => Fresh x
  | _ => True

def Client.take (x : Client) : Msg → Client
  | .ok κ r => ⟨(κ, r) :: x.results, x.seen⟩
  | .notice i => ⟨x.results, i :: x.seen⟩
  | _ => x

def clientP : StandardProgram I0 Ty.client where
  X := Client
  Control := Unit
  control _ := ()
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.client x) => some x
    | _ => none
  enc := clientEnc
  Init x := x = ⟨[], []⟩
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x.take μ
  T _ x o x' := x' = x ∧ ∃ acts : List Act, (∀ a ∈ acts, a.typed) ∧ o = acts.flatMap (Act.steps (clientEnc x))
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

/-! ## The instance -/

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .client => clientP.Translation
  | .service => (W.program I0 Ty.service).Translation

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

def programOf : (τ : I.T) → StandardProgram I τ
  | .client => clientP.reindex I Ty.client
  | .service => W.program I Ty.service

theorem instance_program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .client => (StandardProgram.reindex_translation (P := clientP) (I' := I) (τ' := Ty.client) rfl).symm
  | .service =>
    (StandardProgram.reindex_translation (P := W.program I0 Ty.service) (I' := I) (τ' := Ty.service) rfl).symm

theorem decM_enc : ∀ x, decM (enc x) = some x
  | ⟨.client, _⟩ => rfl
  | ⟨.service, _⟩ => rfl

theorem dec_single (x : Σ τ : Ty, St τ) : (MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM = some x := by
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_enc]

theorem typeOf_single_enc (x : Σ τ : Ty, St τ) : typeOf I (MessageMultiset.single (enc x)) = some x.1 := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM).map Sigma.fst = _
  rw [dec_single]; rfl

theorem wellFormed : ∀ τ, (programOf τ).WellFormed
  | .client => {
      dec_enc := fun _ => rfl
      typed := fun x => typeOf_single_enc ⟨.client, x⟩
      admit_agree := fun _ _ _ _ _ h => h
      h_agree := fun _ _ _ _ _ _ h => h
      t_agree := fun _ _ _ _ _ _ h => h
      rest_agree := fun _ _ _ _ h => h
      spawns_typed := by
        rintro _ x o _ v e σ ⟨-, acts, ht, rfl⟩ hs
        obtain ⟨a, ha, hs⟩ := List.mem_flatMap.1 hs
        cases a with
        | spawn y e' σ' =>
          simp only [Act.steps, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hs
          cases hs
          exact ⟨Ty.service, y, dec_single ⟨.service, y⟩, ht _ ha⟩
        | _ => simp [Act.steps] at hs
      no_read := by
        rintro _ x o _ p u v ⟨-, acts, -, rfl⟩ hs
        obtain ⟨a, -, hs⟩ := List.mem_flatMap.1 hs
        cases a <;> simp [Act.steps] at hs }
  | .service => ReclaimingInteractionWitness.wellFormed serviceDec_enc (fun x => typeOf_single_enc ⟨.service, x⟩)
      (fun _ _ _ _ _ h => h)

/-- Program refinement for this instance: the client and the service are Typed Program Model types. -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf instance_program_eq wellFormed

theorem total : ∀ d d', I.ℓ d d' := fun _ _ => trivial

/-! ## The initial configuration -/

def e0 : E := .initial 0
def e1 : E := .initial 1
def e2 : E := .initial 2
def asker0 : Endpoint E := ⟨e0, .pos⟩
def service0 : Endpoint E := ⟨e0, .neg⟩
def bob1 : Endpoint E := ⟨e1, .pos⟩
def service1 : Endpoint E := ⟨e1, .neg⟩
def own2 : Endpoint E := ⟨e2, .pos⟩

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def cl0 : Client := ⟨[], []⟩
def x0 : Service := ⟨⟨[], [], [], [service1], [(service1, bob)], []⟩, [], [], []⟩

def M0 : RawState4 Nat E D :=
  (((g0.addChannelOrient .pos e0 0 2).addChannelOrient .pos e1 1 2).addChannelOrient .pos e2 2 2,
    ((FinMap.single 0 (clientEnc cl0)).insert 1 (clientEnc cl0)).insert 2 (serviceEnc x0))

def names0 : List E := [e0, e1, e2]

theorem live_M0 {e : E} (h : e ∈ M0.1.L) : e = e2 ∨ e = e1 ∨ e = e0 := by
  simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h

theorem names0_complete : ∀ e ∈ M0.1.L, e ∈ names0 := by
  intro e h
  rcases live_M0 h with rfl | rfl | rfl <;> simp [names0]

theorem initialNames : InitialNames M0 := by
  intro e h
  rcases live_M0 h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  rcases live_M0 hp with h | h | h <;> cases h <;> cases s <;> revert hp <;> decide +kernel

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, σ⟩ := p
  by_cases hc : c ∈ M0.1.L
  · rcases live_M0 hc with rfl | rfl | rfl <;> cases σ <;> decide +kernel
  · unfold payloadAt; rw [dite_eq_right hc]

def asker : ExecutorIdentity Nat := .initial 0
def observer : ExecutorIdentity Nat := .initial 1
def service : ExecutorIdentity Nat := .initial 2

/-! ## The commits of a program, computed -/

abbrev Cmd := Command Nat Nat Nat E D

/-- A read of one message and the state after it. -/
def readS (p : Endpoint E) (u : D) (μ : Msg) (x : Service) : List (LocalStep E D) :=
  [.read p u (sg μ), .compute (serviceEnc x)]
def readC (p : Endpoint E) (u : D) (μ : Msg) (x : Client) : List (LocalStep E D) :=
  [.read p u (sg μ), .compute (clientEnc x)]
def endS (x : Service) : List (LocalStep E D) := [.compute (serviceEnc x)]
def endC (x : Client) : List (LocalStep E D) := [.compute (clientEnc x)]

/-- A commit of the client: it takes in one message or none, and acts. -/
theorem client_acts {rest : D} {v : View E D} {x : Client} (acts : List Act) (ht : ∀ a ∈ acts, a.typed)
    (hx : v.data = clientEnc x) (hl : (runLocal rest v (acts.flatMap (Act.steps (clientEnc x)) ++ endC x)).isSome = true) :
    clientP.Translation v.toLocal (acts.flatMap (Act.steps (clientEnc x)) ++ endC x) :=
  translation_of_parts (P := clientP) total (x := x) (by rw [hx]; rfl) (.nil _ _) (.inr ⟨rfl, acts, ht, rfl⟩)
    (.inl ⟨rfl, by
      intro h
      obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
      cases a <;> simp [Act.steps] at h⟩) rfl hl

theorem client_reads {rest : D} {v : View E D} {x : Client} (p : Endpoint E) (u : D) (μ : Msg) (acts : List Act)
    (ht : ∀ a ∈ acts, a.typed) (hx : v.data = clientEnc x)
    (hl : (runLocal rest v (readC p u μ (x.take μ) ++ acts.flatMap (Act.steps (clientEnc (x.take μ))) ++
      endC (x.take μ))).isSome = true) :
    clientP.Translation v.toLocal (readC p u μ (x.take μ) ++ acts.flatMap (Act.steps (clientEnc (x.take μ))) ++
      endC (x.take μ)) :=
  translation_of_parts (P := clientP) total (x := x) (by rw [hx]; rfl)
    (.channel ⟨p, μ, rfl⟩ ⟨p, μ, rfl, rfl⟩ (.nil _ _)) (.inr ⟨rfl, acts, ht, rfl⟩)
    (.inl ⟨rfl, by
      intro h
      obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
      cases a <;> simp [Act.steps] at h⟩) rfl hl

/-- A commit of the service that does not end it. -/
theorem service_commit {rest : D} {v : View E D} {x xk x' : Service} {wi o : List (LocalStep E D)} {Λk : LocalView E D}
    {evs : List (InputEvent E D Submission)} (hx : v.data = serviceEnc x)
    (hi : (W.program I0 Ty.service).Intake v.toLocal x wi Λk xk evs) (ht : W.Transition Λk xk o x')
    (hn : ends o = false) (hl : (runLocal rest v (wi ++ o ++ endS x')).isSome = true) :
    (W.program I0 Ty.service).Translation v.toLocal (wi ++ o ++ endS x') :=
  translation_of_parts (P := W.program I0 Ty.service) total (x := x) (by rw [hx]; exact serviceDec_enc x) hi (.inr ht)
    (.inl ⟨rfl, fun h => by rw [ends_of_mem h] at hn; cases hn⟩) rfl hl

/-- The commit that ends the service. -/
theorem service_finish {rest : D} {v : View E D} {x : Service} (hx : v.data = serviceEnc x)
    (hl : (runLocal rest v [.terminate]).isSome = true) : (W.program I0 Ty.service).Translation v.toLocal [.terminate] :=
  translation_of_parts (P := W.program I0 Ty.service) total (x := x) (by rw [hx]; exact serviceDec_enc x) (.nil _ _)
    (.inr .finish) (.inr ⟨rfl, [], rfl⟩) rfl hl

/-! ## The states of the service -/

def ask (x : Service) (p : Endpoint E) (κ q : Nat) (ι : E) : Service :=
  { x with queue := [], record := (p, κ, .intent q) :: x.record
           state := { x.state with requestIdentities := ((p, κ), ι) :: x.state.requestIdentities } }

def queued (x : Service) (p : Endpoint E) (κ q : Nat) : Service := { x with queue := x.queue ++ [(p, κ, q)] }

def released (x : Service) (p : Endpoint E) (n : Nat) : Service := { x with low := setLow p (max (lowOf p x.low) n) x.low }

def removed (x : Service) (p : Endpoint E) (κ : Nat) : Service :=
  { x with record := eraseKey p κ x.record, state := x.state.keep (fun a b => !decide (a = p ∧ b = κ)) }

def closed (x : Service) (e : E) : Service :=
  { x with record := closeRecord e x.record, low := closeLow e x.low
           state := x.state.keep (fun a _ => !decide (a.channel = e)) }

def replyTo (x : Service) (p : Endpoint E) (μ : Msg) : List (LocalStep E D) := ToolWitness.replySteps (serviceEnc x) p μ

/-! ## Questions answered, withdrawn and removed -/

def ι1 : E := .allocated 1 0 3
def ι2 : E := .allocated 5 1 1
def withdrawn : Nat := 0
def withdrawal : Submission := ⟨ι2, withdrawn, 99⟩

def x1 : Service := queued x0 service0 1 10
def x2 : Service := ask x1 service0 1 10 ι1
def x3 : Service := W.resolve x2 service0 1 10 bob 7 []
def x4 : Service := pay x3 ((service0, 1), none)
def x5 : Service := pay x4 ((service0, 1), some service1)
def x6 : Service := released x5 service0 2
def x7 : Service := queued x6 service0 2 11
def x8 : Service := removed x7 service0 1
def x9 : Service := ask x8 service0 2 11 ι2
def x10 : Service := W.resolve x9 service0 2 11 carol withdrawn [((service0, 2), withdrawal)]
def x11 : Service := pay x10 ((service0, 2), none)
def x12 : Service := pay x11 ((service0, 2), some service1)
def x13 : Service := released x12 service0 3
def x14 : Service := removed x13 service0 2
def x15 : Service := closed x14 e0
def x16 : Service := closed x15 e1
def x17 : Service := closed x16 ι1
def x18 : Service := closed x17 ι2
def x19 : Service := closed x18 e2

def a1 : Client := cl0.take (.ok 1 7)
def a2 : Client := a1.take (.ok 2 withdrawn)
def b1 : Client := cl0.take (.notice (.pending ι1 10))
def b2 : Client := b1.take (.notice (.resolved ι1 10 bob 7))
def b3 : Client := b2.take (.notice (.resolved ι2 11 carol withdrawn))

def question1 : List (LocalStep E D) := [Act.write asker0 (sg (.call 1 10))].flatMap (Act.steps (clientEnc cl0)) ++ endC cl0
def asked1 : List (LocalStep E D) := readS service0 0 (.call 1 10) x1 ++ [.duplicate own2 ι1 .pos] ++ endS x2
def shown1 : List (LocalStep E D) := [] ++ replyTo x2 service1 (.notice (.pending ι1 10)) ++ endS x2
def answer1 : List (LocalStep E D) := readC bob1 0 (.notice (.pending ι1 10)) b1 ++
  [Act.write bob1 (sg (.response ι1 bob 7))].flatMap (Act.steps (clientEnc b1)) ++ endC b1
def replied1 : List (LocalStep E D) := readS service1 0 (.response ι1 bob 7) x3 ++ replyTo x4 service0 (.ok 1 7) ++ endS x4
def told1 : List (LocalStep E D) := [] ++ replyTo x5 service1 (.notice (.resolved ι1 10 bob 7)) ++ endS x5
def question2 : List (LocalStep E D) := readC asker0 0 (.ok 1 7) a1 ++
  [Act.write asker0 (sg (.release 2) + sg (.call 2 11))].flatMap (Act.steps (clientEnc a1)) ++ endC a1
def removed1 : List (LocalStep E D) := (readS service0 (sg (.call 2 11)) (.release 2) x6 ++ readS service0 0 (.call 2 11) x7) ++
  [] ++ endS x8
def asked2 : List (LocalStep E D) := [] ++ [.duplicate own2 ι2 .pos] ++ endS x9
def noticed1 : List (LocalStep E D) := readC bob1 0 (.notice (.resolved ι1 10 bob 7)) b2 ++
  ([] : List Act).flatMap (Act.steps (clientEnc b2)) ++ endC b2
def withdrawn2 : List (LocalStep E D) := [.compute (serviceEnc x10)] ++ replyTo x11 service0 (.ok 2 withdrawn) ++ endS x11
def told2 : List (LocalStep E D) := [] ++ replyTo x12 service1 (.notice (.resolved ι2 11 carol withdrawn)) ++ endS x12
def leave : List (LocalStep E D) := readC asker0 0 (.ok 2 withdrawn) a2 ++
  [Act.write asker0 (sg (.release 3)), Act.hand asker0].flatMap (Act.steps (clientEnc a2)) ++ endC a2
def noticed2 : List (LocalStep E D) := readC bob1 0 (.notice (.resolved ι2 11 carol withdrawn)) b3 ++
  [Act.hand bob1].flatMap (Act.steps (clientEnc b3)) ++ endC b3
def removed2 : List (LocalStep E D) := readS service0 0 (.release 3) x13 ++ [] ++ endS x14
def closing (e : E) (x : Service) : List (LocalStep E D) := [] ++ [.close e] ++ endS x

def com (cre : ExecutorIdentity Nat) (a x n : Nat) (lw : List (LocalStep E D)) : Cmd := .commit cre a a x n lw 9 0

def lifetime : List Cmd :=
  [.acquire asker 0 0 0, com asker 0 0 0 question1, .release asker 0 0,
   .acquire service 2 2 1, com service 2 1 0 asked1, com service 2 1 1 shown1, .release service 2 1,
   .acquire observer 1 1 2, com observer 1 2 0 answer1, .release observer 1 2,
   .acquire service 2 2 3, com service 2 3 0 replied1, com service 2 3 1 told1, .release service 2 3,
   .acquire asker 0 0 4, com asker 0 4 0 question2, .release asker 0 4,
   .acquire service 2 2 5, com service 2 5 0 removed1, com service 2 5 1 asked2, .release service 2 5,
   .acquire observer 1 1 6, com observer 1 6 0 noticed1, .release observer 1 6,
   .acquire service 2 2 7, com service 2 7 0 withdrawn2, com service 2 7 1 told2, .release service 2 7,
   .acquire asker 0 0 8, com asker 0 8 0 leave, .release asker 0 8,
   .acquire observer 1 1 9, com observer 1 9 0 noticed2, .release observer 1 9,
   .acquire service 2 2 10, com service 2 10 0 removed2, com service 2 10 1 (closing e0 x15),
   com service 2 10 2 (closing e1 x16), com service 2 10 3 (closing ι1 x17), com service 2 10 4 (closing ι2 x18),
   com service 2 10 5 (closing e2 x19), .release service 2 10,
   .acquire service 2 2 11, com service 2 11 0 [.terminate]]

theorem lifetime_runs : runs M0 names0 lifetime = true := by decide +kernel

/-! ### The commits are those of the programs -/

/-- The views of the run. -/
def V (cre : ExecutorIdentity Nat) (j : Nat) : View E D := viewBefore M0 names0 lifetime cre j

theorem owned_of {v : View E D} {p : Endpoint E} (h : p ∈ v.ends) : v.toLocal.owned p := h

theorem lifetime_conforms (c : Nat × List (LocalStep E D)) (hc : c ∈ commitsOf service 0 lifetime) :
    (W.program I0 Ty.service).Translation (V service c.1).toLocal c.2 := by
  have h : commitsOf service 0 lifetime = [(4, asked1), (5, shown1), (11, replied1), (12, told1), (18, removed1),
    (19, asked2), (25, withdrawn2), (26, told2), (35, removed2), (36, closing e0 x15), (37, closing e1 x16),
    (38, closing ι1 x17), (39, closing ι2 x18), (40, closing e2 x19), (43, [.terminate])] := rfl
  rw [h] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact service_commit (rest := 0) (x := x0) (xk := x1) (by decide +kernel)
      (.channel (.inl ⟨_, _, rfl⟩) (.inr (.inl ⟨service0, .call 1 10, 1, 10, rfl, rfl, trivial, rfl⟩)) (.nil _ _))
      (.ask (p := service0) (κ := 1) (q := 10) rfl rfl (by decide +kernel) (owned_of (by decide +kernel)) (by decide +kernel)
        (owned_of (by decide +kernel))) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x2) (by decide +kernel) (.nil _ _)
      (.prompt (p := service0) (κ := 1) (u' := bob) rfl rfl (by decide +kernel) rfl) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x2) (xk := x3) (by decide +kernel)
      (.channel (.inl ⟨_, _, rfl⟩) (.inr (.inr (.inr (.inl ⟨service1, .response ι1 bob 7, ι1, bob, 7, service0, 1, 10, rfl,
        by decide +kernel, rfl, ⟨rfl, rfl, .inl rfl⟩, rfl⟩)))) (.nil _ _))
      (.reply (p := service0) (κ := 1) (q := 10) rfl (by decide +kernel)) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x4) (by decide +kernel) (.nil _ _)
      (.tell (p := service0) (κ := 1) (u' := bob) rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x5) (xk := x7) (by decide +kernel)
      (StandardProgram.Intake.channel (P := W.program I0 Ty.service) (x1 := x6) (.inl ⟨_, _, rfl⟩)
        (.inr (.inr (.inl ⟨service0, .release 2, 2, rfl, rfl, rfl⟩)))
        (StandardProgram.Intake.channel (P := W.program I0 Ty.service) (.inl ⟨_, _, rfl⟩) (.inr (.inl ⟨service0, .call 2 11, 2, 11, rfl, rfl, trivial, rfl⟩)) (.nil _ _)))
      (.remove (p := service0) (κ := 1) (q := 10) (r := 7) rfl (by decide +kernel)
        (by intro t h; have h0 : x7.state.owed = [] := by decide +kernel
            rw [h0] at h; exact List.not_mem_nil h)) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x8) (by decide +kernel) (.nil _ _)
      (.ask (p := service0) (κ := 2) (q := 11) rfl rfl (by decide +kernel) (owned_of (by decide +kernel)) (by decide +kernel)
        (owned_of (by decide +kernel))) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x9) (xk := x10) (by decide +kernel)
      (.external (.inr ⟨withdrawal, rfl⟩) (.inr (.inr (.inr (.inr ⟨withdrawal, ι2, carol, withdrawn, (), service0, 2, 11, rfl,
        rfl, rfl, rfl, ⟨rfl, rfl, .inr rfl⟩, rfl⟩)))) (.nil _ _))
      (.reply (p := service0) (κ := 2) (q := 11) rfl (by decide +kernel)) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x11) (by decide +kernel) (.nil _ _)
      (.tell (p := service0) (κ := 2) (u' := bob) rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x12) (xk := x13) (by decide +kernel)
      (.channel (.inl ⟨_, _, rfl⟩) (.inr (.inr (.inl ⟨service0, .release 3, 3, rfl, rfl, rfl⟩))) (.nil _ _))
      (.remove (p := service0) (κ := 2) (q := 11) (r := withdrawn) rfl (by decide +kernel)
        (by intro t h; have h0 : x13.state.owed = [] := by decide +kernel
            rw [h0] at h; exact List.not_mem_nil h)) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x14) (by decide +kernel) (.nil _ _)
      (.close (fun _ _ _ => rfl) (by decide +kernel)) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x15) (by decide +kernel) (.nil _ _)
      (.close (fun _ _ _ => rfl) (by decide +kernel)) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x16) (by decide +kernel) (.nil _ _)
      (.close (fun _ _ _ => rfl) (by decide +kernel)) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x17) (by decide +kernel) (.nil _ _)
      (.close (fun _ _ _ => rfl) (by decide +kernel)) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := x18) (by decide +kernel) (.nil _ _)
      (.close (fun _ _ _ => rfl) (by decide +kernel)) rfl (by decide +kernel)
  · exact service_finish (rest := 0) (x := x19) (by decide +kernel) (by decide +kernel)

theorem lifetime_asker (c : Nat × List (LocalStep E D)) (hc : c ∈ commitsOf asker 0 lifetime) :
    clientP.Translation (V asker c.1).toLocal c.2 := by
  have h : commitsOf asker 0 lifetime = [(1, question1), (15, question2), (29, leave)] := rfl
  rw [h] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact client_acts (rest := 0) [.write asker0 (sg (.call 1 10))] (by simp [Act.typed]) (by decide +kernel) (by decide +kernel)
  · exact client_reads (rest := 0) asker0 0 (.ok 1 7) [.write asker0 (sg (.release 2) + sg (.call 2 11))] (by simp [Act.typed])
      (x := cl0) (by decide +kernel) (by decide +kernel)
  · exact client_reads (rest := 0) asker0 0 (.ok 2 withdrawn) [.write asker0 (sg (.release 3)), .hand asker0]
      (by simp [Act.typed]) (x := a1) (by decide +kernel) (by decide +kernel)

theorem lifetime_observer (c : Nat × List (LocalStep E D)) (hc : c ∈ commitsOf observer 0 lifetime) :
    clientP.Translation (V observer c.1).toLocal c.2 := by
  have h : commitsOf observer 0 lifetime = [(8, answer1), (22, noticed1), (32, noticed2)] := rfl
  rw [h] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact client_reads (rest := 0) bob1 0 (.notice (.pending ι1 10)) [.write bob1 (sg (.response ι1 bob 7))]
      (by simp [Act.typed]) (x := cl0) (by decide +kernel) (by decide +kernel)
  · exact client_reads (rest := 0) bob1 0 (.notice (.resolved ι1 10 bob 7)) [] (by simp) (x := b1) (by decide +kernel)
      (by decide +kernel)
  · exact client_reads (rest := 0) bob1 0 (.notice (.resolved ι2 11 carol withdrawn)) [.hand bob1] (by simp [Act.typed])
      (x := b2) (by decide +kernel) (by decide +kernel)

/-! ### The run and its contract -/

/-- A script that runs is a Concrete Execution Model run under the run hypotheses. -/
theorem run_of {cs : List Cmd} (h : runs M0 names0 cs = true) : RunHypotheses I.ℓ M0 (trace M0 names0 cs) :=
  ⟨run_sound total valid_M0 names0_complete (run_states h), valid_M0, payload_M0_empty⟩

/-- The contract of the service of `M0` on a script whose commits are its program's. -/
theorem contract_of {cs : List Cmd} (hr : runs M0 names0 cs = true)
    (hc : ∀ c ∈ commitsOf service 0 cs, (W.program I0 Ty.service).Translation (viewBefore M0 names0 cs service c.1).toLocal c.2)
    {t : Nat} (ht : t ≤ (trace M0 names0 cs).length) :
    W.service.Contract (retainedHistory service ((trace M0 names0 cs).take t)) := by
  have hl := retained_linked (run_of hr).1 valid_M0 t ht service
  have hd : creationData M0 (stateAt M0 (trace M0 names0 cs) t).k.J service = some (serviceEnc x0) := by
    show M0.2.lookup 2 = _
    decide +kernel
  rw [hd] at hl
  exact satisfies_contract (W := W) (I := I0) (τ := Ty.service) (d0 := serviceEnc x0) messages serviceDec_enc (x00 := x0) (serviceDec_enc x0)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ hl (history_conforms hc) (closed_not_held_run (run_of hr) initialNames service ht)

theorem lifetime_run : RunHypotheses I.ℓ M0 (trace M0 names0 lifetime) := run_of lifetime_runs

/-- **The User Interaction contract on the run**, at every prefix. -/
theorem lifetime_contract {t : Nat} (ht : t ≤ (trace M0 names0 lifetime).length) :
    W.service.Contract (retainedHistory service ((trace M0 names0 lifetime).take t)) :=
  contract_of lifetime_runs lifetime_conforms ht

/-- Every notice of the run was recorded when it was told. -/
theorem lifetime_announced (t : Nat) :
    Announced announce W.service.RecordsIn (retainedHistory service ((trace M0 names0 lifetime).take t)) :=
  announced (I := I0) (τ := Ty.service) serviceDec_enc (history_conforms lifetime_conforms) announces

/-- The asker has both results and `bob` the four notices; the service and its channels are gone. -/
theorem lifetime_reclaimed :
    (stateBefore M0 names0 lifetime 44).k.M.2.lookup 0 = some (clientEnc ⟨[(2, withdrawn), (1, 7)], []⟩) ∧
    (stateBefore M0 names0 lifetime 44).k.M.2.lookup 1 = some (clientEnc
      ⟨[], [.resolved ι2 11 carol withdrawn, .resolved ι1 10 bob 7, .pending ι1 10]⟩) ∧
    (stateBefore M0 names0 lifetime 44).k.M.2.lookup 2 = none ∧
    ∀ e ∈ [e0, e1, e2, ι1, ι2], e ∉ (stateBefore M0 names0 lifetime 44).k.M.1.L := by decide +kernel

/-- Before its channels close, the removed questions have left nothing in the service: no entry,
    identity, responder or response. -/
theorem lifetime_removed : x14.record = [] ∧ x14.state.requestIdentities = [] ∧ x14.state.responders = [] ∧
    x14.state.directResponses = [] ∧ x14.state.owed = [] := by decide +kernel

/-! ## A question abandoned with its service -/

def y1 : Service := queued x0 service0 1 11
def y2 : Service := ask y1 service0 1 11 ι1
def y3 : Service := closed y2 e2
def y4 : Service := closed y3 ι1

/-- The new service: its state, its channel and its ends. -/
def z0 : Service := ⟨⟨[], [], [], [], [], []⟩, [], [], []⟩
def e3 : E := .allocated 3 0 3
def asker3 : Endpoint E := ⟨e3, .pos⟩
def service3 : Endpoint E := ⟨e3, .neg⟩
def ι3 : E := .allocated 4 0 3
def z1 : Service := queued z0 service3 1 11
def z2 : Service := ask z1 service3 1 11 ι3

def question : List (LocalStep E D) := [Act.write asker0 (sg (.call 1 11))].flatMap (Act.steps (clientEnc cl0)) ++ endC cl0
def asked : List (LocalStep E D) := readS service0 0 (.call 1 11) y1 ++ [.duplicate own2 ι1 .pos] ++ endS y2
def handed (p : Endpoint E) : List (LocalStep E D) := [] ++ [.transfer p p] ++ endS y2
def renewed : List (LocalStep E D) := [Act.close e0, Act.spawn z0 e3 .pos,
  Act.write asker3 (sg (.call 1 11))].flatMap (Act.steps (clientEnc cl0)) ++ endC cl0
def asked3 : List (LocalStep E D) := readS service3 0 (.call 1 11) z1 ++ [.duplicate service3 ι3 .pos] ++ endS z2

def service' : ExecutorIdentity Nat := .allocated 0 8 3

def abandoned : List Cmd :=
  [.acquire asker 0 0 0, com asker 0 0 0 question, .release asker 0 0,
   .acquire service 2 2 1, com service 2 1 0 asked, com service 2 1 1 (handed service0), com service 2 1 2 (handed service1),
   com service 2 1 3 (closing e2 y3), com service 2 1 4 (closing ι1 y4), .release service 2 1,
   .acquire service 2 2 2, com service 2 2 0 [.terminate],
   .acquire asker 0 0 3, .commit asker 0 0 3 0 renewed 3 (clientEnc cl0), .release asker 0 3,
   .acquire service' 3 3 4, com service' 3 4 0 asked3]

theorem abandoned_runs : runs M0 names0 abandoned = true := by decide +kernel

def U (cre : ExecutorIdentity Nat) (j : Nat) : View E D := viewBefore M0 names0 abandoned cre j

/-- The abandoned question's entry is an intent on `service0` only. -/
theorem no_intent {x : Service} (h : x.record = [(service0, 1, .intent 11)]) {e : E} (he : e ≠ e0) (p : Endpoint E) (κ : Nat)
    (hp : p.channel = e) : isIntent (recordOf p κ x.record) = false := by
  have hn : ¬ (service0 = p ∧ 1 = κ) := fun hk => he (by rw [← hp, ← hk.1]; rfl)
  rw [h]
  simp only [recordOf, hn, ite_false]; rfl

theorem abandoned_conforms (c : Nat × List (LocalStep E D)) (hc : c ∈ commitsOf service 0 abandoned) :
    (W.program I0 Ty.service).Translation (U service c.1).toLocal c.2 := by
  have h : commitsOf service 0 abandoned = [(4, asked), (5, handed service0), (6, handed service1), (7, closing e2 y3),
    (8, closing ι1 y4), (11, [.terminate])] := rfl
  rw [h] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact service_commit (rest := 0) (x := x0) (xk := y1) (by decide +kernel)
      (.channel (.inl ⟨_, _, rfl⟩) (.inr (.inl ⟨service0, .call 1 11, 1, 11, rfl, rfl, trivial, rfl⟩)) (.nil _ _))
      (.ask (p := service0) (κ := 1) (q := 11) rfl rfl (by decide +kernel) (owned_of (by decide +kernel)) (by decide +kernel)
        (owned_of (by decide +kernel))) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := y2) (by decide +kernel) (.nil _ _) (.handBack (owned_of (by decide +kernel))) rfl
      (by decide +kernel)
  · exact service_commit (rest := 0) (x := y2) (by decide +kernel) (.nil _ _) (.handBack (owned_of (by decide +kernel))) rfl
      (by decide +kernel)
  · exact service_commit (rest := 0) (x := y2) (by decide +kernel) (.nil _ _)
      (.close (no_intent rfl (by decide)) (by decide +kernel)) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := y3) (by decide +kernel) (.nil _ _)
      (.close (no_intent (by decide +kernel) (by decide)) (by decide +kernel)) rfl (by decide +kernel)
  · exact service_finish (rest := 0) (x := y4) (by decide +kernel) (by decide +kernel)

theorem abandoned_asker (c : Nat × List (LocalStep E D)) (hc : c ∈ commitsOf asker 0 abandoned) :
    clientP.Translation (U asker c.1).toLocal c.2 := by
  have h : commitsOf asker 0 abandoned = [(1, question), (13, renewed)] := rfl
  rw [h] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact client_acts (rest := 0) [.write asker0 (sg (.call 1 11))] (by simp [Act.typed]) (by decide +kernel) (by decide +kernel)
  · exact client_acts (rest := clientEnc cl0) [.close e0, .spawn z0 e3 .pos, .write asker3 (sg (.call 1 11))]
      (by simp [Act.typed, Fresh, z0]) (by decide +kernel) (by decide +kernel)

/-- The new service is an executor of the same program, created with a fresh state. -/
theorem abandoned_renewed (c : Nat × List (LocalStep E D)) (hc : c ∈ commitsOf service' 0 abandoned) :
    (W.program I0 Ty.service).Translation (U service' c.1).toLocal c.2 := by
  have h : commitsOf service' 0 abandoned = [(16, asked3)] := rfl
  rw [h] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  exact service_commit (rest := 0) (x := z0) (xk := z1) (by decide +kernel)
      (.channel (.inl ⟨_, _, rfl⟩) (.inr (.inl ⟨service3, .call 1 11, 1, 11, rfl, rfl, trivial, rfl⟩)) (.nil _ _))
      (.ask (p := service3) (κ := 1) (q := 11) rfl rfl (by decide +kernel) (owned_of (by decide +kernel)) (by decide +kernel)
        (owned_of (by decide +kernel))) rfl (by decide +kernel)

theorem abandoned_run : RunHypotheses I.ℓ M0 (trace M0 names0 abandoned) := run_of abandoned_runs

/-- **The User Interaction contract, with the Tool contract, on the run**: the service that ends with an
intent recorded satisfies its contract. -/
theorem abandoned_contract {t : Nat} (ht : t ≤ (trace M0 names0 abandoned).length) :
    W.service.Contract (retainedHistory service ((trace M0 names0 abandoned).take t)) :=
  contract_of abandoned_runs abandoned_conforms ht

/-- The intent is in the record until the service ends; then the executor is gone, with the channels
    it held alone and the asker's, and the question is pending in the new service. -/
theorem abandoned_ended :
    recordOf service0 1 y4.record = some (.intent 11) ∧
    (stateBefore M0 names0 abandoned 11).k.M.2.lookup 2 = some (serviceEnc y4) ∧
    (stateBefore M0 names0 abandoned 17).k.M.2.lookup 2 = none ∧
    (∀ e ∈ [e0, e2, ι1], e ∉ (stateBefore M0 names0 abandoned 17).k.M.1.L) ∧
    (stateBefore M0 names0 abandoned 17).k.M.2.lookup 3 = some (serviceEnc z2) ∧
    recordOf service3 1 z2.record = some (.intent 11) := by decide +kernel

end Entelia.SEL.Runs.InteractionLifetime
