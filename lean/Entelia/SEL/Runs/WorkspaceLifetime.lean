/-
  Entelia-SEL — Realization run, the life of a scoped access (`spec/sel.md`: the Workspace contract, the
  Tool contract)

  The reclaiming Workspace witness (`ReclaimingWorkspace.lean`) as an executor of a concrete the Concrete
  Execution Model instance with two types, both Standard Programs: the Workspace, and a client that takes in
  what it is sent and writes or hands over as it chooses (a witness choice, not an SEL concept). Scopes are
  numbers with `≤`, operation `o` lies in scope `σ` if `o ≤ σ`, and it returns `10·o` and counts.

  The initial configuration has the client (`0`) and the Workspace (`1`), joined by `e₀`, whose end at
  the Workspace has scope `3`. The client asks for scope `1`; the Workspace dups across its end for a
  new channel `f`, records scope `1` for its end and replies with the other; the client operates
  through it, releases the narrowing and hands its end back; the Workspace removes the released result
  and closes `f`, which drops the result, the bound and the scope of its ends.

  The run is a Concrete Execution Model run (`lifetime_run`) in which every retained commit is one of its
  program (`lifetime_conforms`, `lifetime_client`), so the Workspace satisfies its contract at every prefix
  (`lifetime_contract`); at the end nothing of `f` is left (`lifetime_reclaimed`).
-/

import Entelia.SEL.Witness.ReclaimingWorkspace
import Entelia.SEL.Proofs.ClosedEnds
import Entelia.Reference.Script

namespace Entelia.SEL.Runs.WorkspaceLifetime

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.SEL Entelia.SEL.Witness Entelia.Reference
open Entelia.SEL.Witness.ReclaimingWorkspaceWitness

deriving instance DecidableEq for Entelia.SEL.Workspace.Request
deriving instance DecidableEq for Entelia.SEL.Workspace.Result
deriving instance DecidableEq for Entelia.SEL.Tool.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.ReleasingState
deriving instance DecidableEq for Entelia.SEL.Witness.ReclaimingWorkspaceState

/-! ## Messages, types and the Workspace -/

abbrev E := ChannelName Nat Nat
abbrev Req := Workspace.Request Nat Nat
abbrev Res := Workspace.Result E Nat Nat
abbrev Service := ReclaimingWorkspaceState Nat E Nat Nat Nat Nat

/-- A client's state: the results it has read. -/
structure Client where
  results : List (Nat × Res)
  deriving DecidableEq

inductive Msg where
  | client (x : Client)
  | service (x : Service)
  | call (κ : Nat) (q : Req)
  | ok (κ : Nat) (r : Res)
  | uncertain (κ : Nat)
  | release (n : Nat)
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

def Init : (τ : Ty) → St τ → Prop
  | .client, x => x = ⟨[]⟩
  | .service, x => x.tool.record = [] ∧ x.tool.queue = [] ∧ x.tool.low = []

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

def W : ReclaimingWorkspaceWitness E Msg Nat Nat Nat Nat Nat where
  scopes := ⟨fun σ' σ => σ' ≤ σ, Nat.le_refl, fun _ _ _ => Nat.le_trans, fun o σ => o ≤ σ⟩
  Fop s o s' r := s' = s + 1 ∧ r = o * 10
  Fissue s σ s' k := s' = s ∧ k = σ
  credentialFor k σ := k = σ
  effectClass := .nonRepeatable
  protocol := {
    call := fun | .call κ q => some (κ, q) | _ => none
    reply := fun | .ok κ r => some (κ, .ok r) | .uncertain κ => some (κ, .uncertain) | _ => none }
  accepts _ _ _ := True
  releaseBelow := fun | .release n => some n | _ => none
  okMessage := .ok
  uncertainMessage := .uncertain
  enc := serviceEnc
  decode := serviceDec

theorem replies : W.toolView.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- A narrower scope permits only what the wider one does. -/
theorem compatible : W.scopes.Compatible := fun _ _ _ hle hw => Nat.le_trans hw hle

/-! ## The client -/

def clientEnc (x : Client) : D := sg (.client x)

/-- What a client does in a commit. -/
inductive Act where
  | write (p : Endpoint E) (v : D)
  | hand (p : Endpoint E)

/-- The local steps of an act, the state's message being `d`. -/
def Act.steps (d : D) : Act → List (LocalStep E D)
  | .write p v => [.compute (d + v), .write p d v]
  | .hand p => [.transfer p p]

def Client.take (x : Client) : Msg → Client
  | .ok κ r => ⟨(κ, r) :: x.results⟩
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
  Init x := x = ⟨[]⟩
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x.take μ
  T _ x o x' := x' = x ∧ ∃ acts : List Act, o = acts.flatMap (Act.steps (clientEnc x))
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
        rintro _ x o _ v e σ ⟨-, acts, rfl⟩ hs
        obtain ⟨a, -, hs⟩ := List.mem_flatMap.1 hs
        cases a <;> simp [Act.steps] at hs
      no_read := by
        rintro _ x o _ p u v ⟨-, acts, rfl⟩ hs
        obtain ⟨a, -, hs⟩ := List.mem_flatMap.1 hs
        cases a <;> simp [Act.steps] at hs }
  | .service => ReclaimingWorkspaceWitness.wellFormed serviceDec_enc (fun x => typeOf_single_enc ⟨.service, x⟩)
      (fun _ _ _ _ _ h => h)

/-- Program refinement for this instance: the client and the Workspace are Typed Program Model types. -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf instance_program_eq wellFormed

theorem total : ∀ d d', I.ℓ d d' := fun _ _ => trivial

/-! ## The initial configuration -/

def e0 : E := .initial 0
def client0 : Endpoint E := ⟨e0, .pos⟩
def service0 : Endpoint E := ⟨e0, .neg⟩

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def cl0 : Client := ⟨[]⟩
def w0 : Service := ⟨⟨0, [], [], []⟩, [(service0, 3)]⟩

def M0 : RawState4 Nat E D :=
  (g0.addChannelOrient .pos e0 0 1, (FinMap.single 0 (clientEnc cl0)).insert 1 (serviceEnc w0))

def names0 : List E := [e0]

theorem live_M0 {e : E} (h : e ∈ M0.1.L) : e = e0 := by
  simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h

theorem names0_complete : ∀ e ∈ M0.1.L, e ∈ names0 := fun _ h => List.mem_singleton.2 (live_M0 h)

theorem initialNames : InitialNames M0 := fun _ h => ⟨0, live_M0 h⟩

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have h := live_M0 hp
  cases h; cases s <;> revert hp <;> decide +kernel

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, σ⟩ := p
  by_cases hc : c ∈ M0.1.L
  · cases live_M0 hc; cases σ <;> decide +kernel
  · unfold payloadAt; rw [dite_eq_right hc]

def client : ExecutorIdentity Nat := .initial 0
def service : ExecutorIdentity Nat := .initial 1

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
theorem client_acts {rest : D} {v : View E D} {x : Client} (acts : List Act)
    (hx : v.data = clientEnc x) (hl : (runLocal rest v (acts.flatMap (Act.steps (clientEnc x)) ++ endC x)).isSome = true) :
    clientP.Translation v.toLocal (acts.flatMap (Act.steps (clientEnc x)) ++ endC x) :=
  translation_of_parts (P := clientP) total (x := x) (by rw [hx]; rfl) (.nil _ _) (.inr ⟨rfl, acts, rfl⟩)
    (.inl ⟨rfl, by
      intro h
      obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
      cases a <;> simp [Act.steps] at h⟩) rfl hl

theorem client_reads {rest : D} {v : View E D} {x : Client} (p : Endpoint E) (u : D) (μ : Msg) (acts : List Act)
    (hx : v.data = clientEnc x)
    (hl : (runLocal rest v (readC p u μ (x.take μ) ++ acts.flatMap (Act.steps (clientEnc (x.take μ))) ++
      endC (x.take μ))).isSome = true) :
    clientP.Translation v.toLocal (readC p u μ (x.take μ) ++ acts.flatMap (Act.steps (clientEnc (x.take μ))) ++
      endC (x.take μ)) :=
  translation_of_parts (P := clientP) total (x := x) (by rw [hx]; rfl)
    (.channel ⟨p, μ, rfl⟩ ⟨p, μ, rfl, rfl⟩ (.nil _ _)) (.inr ⟨rfl, acts, rfl⟩)
    (.inl ⟨rfl, by
      intro h
      obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
      cases a <;> simp [Act.steps] at h⟩) rfl hl

/-- A commit of the Workspace. -/
theorem service_commit {rest : D} {v : View E D} {x xk x' : Service} {wi o : List (LocalStep E D)} {Λk : LocalView E D}
    {evs : List (InputEvent E D Unit)} (hx : v.data = serviceEnc x)
    (hi : (W.program I0 Ty.service).Intake v.toLocal x wi Λk xk evs) (ht : W.Transition Λk xk o x')
    (hn : ends o = false) (hl : (runLocal rest v (wi ++ o ++ endS x')).isSome = true) :
    (W.program I0 Ty.service).Translation v.toLocal (wi ++ o ++ endS x') :=
  translation_of_parts (P := W.program I0 Ty.service) total (x := x) (by rw [hx]; exact serviceDec_enc x) hi (.inr ht)
    (.inl ⟨rfl, fun h => by rw [ends_of_mem h] at hn; cases hn⟩) rfl hl

/-! ## The run -/

/-- The channel of the narrowed access: its end at the Workspace, and at the client. -/
def f : E := .allocated 1 1 1
def narrowS : Endpoint E := ⟨f, .pos⟩
def narrowC : Endpoint E := ⟨f, .neg⟩

def queued (x : Service) (p : Endpoint E) (κ : Nat) (q : Req) : Service :=
  { x with tool := { x.tool with queue := x.tool.queue ++ [(p, κ, q)] } }
def recorded (x : Service) (p : Endpoint E) (κ : Nat) (q : Req) : Service :=
  { x with tool := { x.tool with queue := [], record := (p, κ, .intent q) :: x.tool.record } }
def released (x : Service) (p : Endpoint E) (n : Nat) : Service :=
  { x with tool := { x.tool with low := setLow p (max (lowOf p x.tool.low) n) x.tool.low } }

def w1 : Service := queued w0 service0 1 (.narrow 1)
def w2 : Service := recorded w1 service0 1 (.narrow 1)
def w3 : Service := complete w2 service0 1 (.narrow 1) 0 (.narrowed narrowC) ((narrowS, 1) :: w2.scopes)
def w4 : Service := queued w3 narrowS 1 (.op 1)
def w5 : Service := recorded w4 narrowS 1 (.op 1)
def w6 : Service := complete w5 narrowS 1 (.op 1) 1 (.outcome 10) w5.scopes
def w7 : Service := released w6 service0 2
def w8 : Service := { w7 with tool := { w7.tool with record := eraseKey service0 1 w7.tool.record } }
def w9 : Service := ⟨{ w8.tool with record := closeRecord f w8.tool.record, low := closeLow f w8.tool.low }, closeScopes f w8.scopes⟩

def c1 : Client := cl0.take (.ok 1 (.narrowed narrowC))
def c2 : Client := c1.take (.ok 1 (.outcome 10))

def asked : List (LocalStep E D) := [Act.write client0 (sg (.call 1 (.narrow 1)))].flatMap (Act.steps (clientEnc cl0)) ++ endC cl0
def noted : List (LocalStep E D) := readS service0 0 (.call 1 (.narrow 1)) w1 ++ [] ++ endS w2
def narrowed : List (LocalStep E D) := [] ++ (.duplicate service0 f .pos ::
  ToolWitness.replySteps (serviceEnc w3) service0 (.ok 1 (.narrowed narrowC))) ++ endS w3
def used : List (LocalStep E D) := readC client0 0 (.ok 1 (.narrowed narrowC)) c1 ++
  [Act.write narrowC (sg (.call 1 (.op 1)))].flatMap (Act.steps (clientEnc c1)) ++ endC c1
def noted' : List (LocalStep E D) := readS narrowS 0 (.call 1 (.op 1)) w4 ++ [] ++ endS w5
def operated : List (LocalStep E D) := [] ++ ToolWitness.replySteps (serviceEnc w6) narrowS (.ok 1 (.outcome 10)) ++ endS w6
def returned : List (LocalStep E D) := readC narrowC 0 (.ok 1 (.outcome 10)) c2 ++
  [Act.write client0 (sg (.release 2)), Act.hand narrowC].flatMap (Act.steps (clientEnc c2)) ++ endC c2
def removed : List (LocalStep E D) := readS service0 0 (.release 2) w7 ++ [] ++ endS w8
def closed : List (LocalStep E D) := [] ++ [.close f] ++ endS w9

def com (cre : ExecutorIdentity Nat) (a x n : Nat) (lw : List (LocalStep E D)) : Cmd := .commit cre a a x n lw 9 0

def lifetime : List Cmd :=
  [.acquire client 0 0 0, com client 0 0 0 asked, .release client 0 0,
   .acquire service 1 1 1, com service 1 1 0 noted, com service 1 1 1 narrowed, .release service 1 1,
   .acquire client 0 0 2, com client 0 2 0 used, .release client 0 2,
   .acquire service 1 1 3, com service 1 3 0 noted', com service 1 3 1 operated, .release service 1 3,
   .acquire client 0 0 4, com client 0 4 0 returned, .release client 0 4,
   .acquire service 1 1 5, com service 1 5 0 removed, com service 1 5 1 closed, .release service 1 5]

theorem lifetime_runs : runs M0 names0 lifetime = true := by decide +kernel

def V (cre : ExecutorIdentity Nat) (j : Nat) : View E D := viewBefore M0 names0 lifetime cre j

theorem owned_of {v : View E D} {p : Endpoint E} (h : p ∈ v.ends) : v.toLocal.owned p := h

theorem lifetime_conforms (c : Nat × List (LocalStep E D)) (hc : c ∈ commitsOf service 0 lifetime) :
    (W.program I0 Ty.service).Translation (V service c.1).toLocal c.2 := by
  have h : commitsOf service 0 lifetime = [(4, noted), (5, narrowed), (11, noted'), (12, operated), (18, removed),
    (19, closed)] := rfl
  rw [h] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact service_commit (rest := 0) (x := w0) (xk := w1) (by decide +kernel)
      (.channel ⟨_, _, rfl⟩ (.inr (.inl ⟨service0, .call 1 (.narrow 1), 1, .narrow 1, rfl, rfl, trivial, rfl⟩)) (.nil _ _))
      (.record (p := service0) (κ := 1) (q := .narrow 1) rfl rfl (by decide +kernel) (owned_of (by decide +kernel))) rfl
      (by decide +kernel)
  · exact service_commit (rest := 0) (x := w2) (by decide +kernel) (.nil _ _)
      (.narrow (p := service0) (κ := 1) (σ' := 1) (σ := 3) (f := f) (sg := .pos) rfl rfl (by decide : (1 : Nat) ≤ 3)
        (by decide +kernel)) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := w3) (xk := w4) (by decide +kernel)
      (.channel ⟨_, _, rfl⟩ (.inr (.inl ⟨narrowS, .call 1 (.op 1), 1, .op 1, rfl, rfl, trivial, rfl⟩)) (.nil _ _))
      (.record (p := narrowS) (κ := 1) (q := .op 1) rfl rfl (by decide +kernel) (owned_of (by decide +kernel))) rfl
      (by decide +kernel)
  · exact service_commit (rest := 0) (x := w5) (by decide +kernel) (.nil _ _)
      (.operate (p := narrowS) (κ := 1) (o := 1) (σ := 1) rfl rfl (Nat.le_refl 1) ⟨rfl, rfl⟩) rfl (by decide +kernel)
  · exact service_commit (rest := 0) (x := w6) (xk := w7) (by decide +kernel)
      (.channel ⟨_, _, rfl⟩ (.inr (.inr ⟨service0, .release 2, 2, rfl, rfl, rfl⟩)) (.nil _ _))
      (.remove (p := service0) (κ := 1) (q := .narrow 1) (r := .narrowed narrowC) rfl (by decide +kernel)) rfl (by decide +kernel)
  · refine service_commit (rest := 0) (x := w8) (by decide +kernel) (.nil _ _) (.close (fun p κ _ => ?_)) rfl (by decide +kernel)
    have hr : w8.tool.record = [(narrowS, 1, .done (.op 1) (.outcome 10)), (narrowS, 1, .intent (.op 1))] := by decide +kernel
    rw [hr]
    simp only [recordOf]
    by_cases hk : narrowS = p ∧ 1 = κ
    · rw [ite_eq_left hk]; rfl
    · rw [ite_eq_right hk, ite_eq_right hk]; rfl

theorem lifetime_client (c : Nat × List (LocalStep E D)) (hc : c ∈ commitsOf client 0 lifetime) :
    clientP.Translation (V client c.1).toLocal c.2 := by
  have h : commitsOf client 0 lifetime = [(1, asked), (8, used), (15, returned)] := rfl
  rw [h] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact client_acts (rest := 0) [.write client0 (sg (.call 1 (.narrow 1)))] (by decide +kernel) (by decide +kernel)
  · exact client_reads (rest := 0) client0 0 (.ok 1 (.narrowed narrowC)) [.write narrowC (sg (.call 1 (.op 1)))]
      (x := cl0) (by decide +kernel) (by decide +kernel)
  · exact client_reads (rest := 0) narrowC 0 (.ok 1 (.outcome 10)) [.write client0 (sg (.release 2)), .hand narrowC]
      (x := c1) (by decide +kernel) (by decide +kernel)

theorem lifetime_run : RunHypotheses I.ℓ M0 (trace M0 names0 lifetime) :=
  ⟨run_sound total valid_M0 names0_complete (run_states lifetime_runs), valid_M0, payload_M0_empty⟩

/-- **The Workspace contract, with the Tool contract, on the run**, at every prefix. -/
theorem lifetime_contract {t : Nat} (ht : t ≤ (trace M0 names0 lifetime).length) :
    W.service.Contract (retainedHistory service ((trace M0 names0 lifetime).take t)) := by
  have hl := retained_linked lifetime_run.1 valid_M0 t ht service
  have hd : creationData M0 (stateAt M0 (trace M0 names0 lifetime) t).k.J service = some (serviceEnc w0) := by
    show M0.2.lookup 1 = _
    decide +kernel
  rw [hd] at hl
  exact satisfies_contract (W := W) (I := I0) (τ := Ty.service) (d0 := serviceEnc w0) serviceDec_enc (x00 := w0)
    (serviceDec_enc w0) ⟨rfl, rfl, rfl⟩ hl (history_conforms lifetime_conforms) replies
    (closed_not_held_run lifetime_run initialNames service ht)
    (fun _ _ _ _ _ hik hi hk hcl ha => closed_not_allocated lifetime_run initialNames (run_canonical (run_states lifetime_runs))
      ht hik hi hk hcl ha)

/-- While the access lives its end has scope `1`. At the end the client has the narrowed end's results,
    and the Workspace has no channel `f`, no entry and no scope but that of its initial end. -/
theorem lifetime_reclaimed :
    findKey narrowS w6.scopes = some 1 ∧
    (stateBefore M0 names0 lifetime 21).k.M.2.lookup 0 = some (clientEnc ⟨[(1, .outcome 10), (1, .narrowed narrowC)]⟩) ∧
    (stateBefore M0 names0 lifetime 21).k.M.2.lookup 1 = some (serviceEnc ⟨⟨1, [], [(service0, 2)], []⟩, [(service0, 3)]⟩) ∧
    f ∉ (stateBefore M0 names0 lifetime 21).k.M.1.L := by decide +kernel

end Entelia.SEL.Runs.WorkspaceLifetime
