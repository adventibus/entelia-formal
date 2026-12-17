/-
  Entelia-SEL — Realization run: Workspace narrowing and attachment (the Workspace contract the Workspace
  clauses, attachment and Sandbox)

  The Workspace witness (the Workspace contract, `WorkspaceWitness`) with two scripted clients (a witness
  choice, not an SEL concept). A Concrete Execution Model instance with two types, both Standard Programs: the
  Workspace with files `{1 ↦ 10, 2 ↦ 20}`, `𝓕_op(s, read f, s', r) ⟺ s' = s ∧ r = content(f)`,
  issuance `𝓕_issue(s, σ, s', k) ⟺ s' = s ∧ k = σ` (an abstract credential: the scope it is for,
  `credentialFor k σ ⟺ k = σ`), every call accepted (scopes decide what completes); and a
  scripted executor that performs a fixed script of writes and transfers.

  The initial configuration has the client `c` (`0`), the Workspace `w` (`1`) and a second
  executor `d` (`2`, Sandbox-like: scripted), with channels `e₀` (`c` holds `e₀⁺`, `w` holds
  `e₀⁻` with scope `{1, 2}`, its initial scope under configured provisioning) and `e₁` (`c`
  holds `e₁⁺`, `d` holds `e₁⁻`). The run (21 Concrete Execution Model transitions):
  1–3. `c` writes `narrow({1})` (key `0`) through `e₀⁺`;
  4–7. `w` reads it and records the intent; then it dups across `e₀⁻` with the fresh name
     `f = (1, 1, 1)`, keeps `f⁻` and records scope `{1}` for it, and replies
     `narrowed(f⁺)`; the dup gives `f⁺` to `c` (Rule 5.5);
  8–10. `c` reads the reply, transfers `f⁺` over `e₁⁺` to `d`, and writes `attach({2})`
     (key `1`) and `narrow({3})` (key `2`) through `e₀⁺`;
  11–13. `d` writes `op(read 1)` (key `0`) and `op(read 2)` (key `1`) through `f⁺`;
  14–21. `w` reads the four calls; records the intent of `read 1` and completes it within
     `{1}` (`ok(10)` to `d`); records the intent of `read 2`, which no transition completes
     since `2 ∉ {1}` (operations within scope, fail-closed); records `attach({2})` and answers the
     credential `{2}` (`{2} ⊑ {1, 2}`, attachment within scope); records `narrow({3})`, which no transition
     completes since `{3} ⋢ {1, 2}`: no new end and no new scope entry.

  Applications of the general theorems: program refinement (`programs`), type stability (`typed_run`), the
  Workspace contract the Tool contract and the Workspace clauses on the retained history at every prefix
  (`workspace_satisfies_contract_throughout`, from `WorkspaceWitness.satisfies_contract`), and
  scope attenuation (`scope_attenuation_on_run`, from `scope_attenuation`, its hypotheses checked on the run
  in `attenuation_hypotheses`).
  Computed on the run: `initial_scopes`, `narrowed_end_arrives`, `narrowed_end_moved`,
  `read_within_scope`, `read_outside_scope_refused`, `attach_credential`,
  `narrow_not_below_refused`.

  External, not in the run: what the credential lets a Sandbox reach in its runtime. Attachment and Sandbox's
  `H_K` (a credential for `(w, σ')` gives direct access to at most `σ'`) and the Sandbox's
  isolation are hypotheses on implementations outside the model; the run shows only that the
  credential issued is for a scope below the caller's.
-/

import Entelia.SEL.Witness.Workspace
import Entelia.SEL.Proofs.ScopeAttenuation
import Entelia.SEL.Runs.Support

namespace Entelia.SEL.Runs.WorkspaceScopes

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness Entelia.SEL Entelia.SEL.Witness

deriving instance DecidableEq for Entelia.SEL.Tool.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.ToolState
deriving instance DecidableEq for Entelia.SEL.Workspace.Request
deriving instance DecidableEq for Entelia.SEL.Workspace.Result
deriving instance DecidableEq for Entelia.SEL.Witness.WorkspaceState

/-! ## Messages and types -/

abbrev E := ChannelName Nat Nat

/-- The Workspace's one operation: read file `f`. -/
inductive WOp where
  | read (f : Nat)
  deriving DecidableEq

/-- A scope: the files it permits. -/
abbrev Scope := List Nat

/-- The Workspace's files: `(name, content)`. -/
abbrev FS := List (Nat × Nat)

abbrev Rq := Workspace.Request WOp Scope
abbrev Rs := Workspace.Result E Nat Scope
abbrev WSt := WorkspaceState FS E Nat WOp Scope Nat Scope

/-- A scripted executor's state: its role, how far in its script, and how many messages it read. -/
structure ClState where
  role : Nat
  k : Nat
  got : Nat
  deriving DecidableEq

/-- Messages: the states, Workspace calls and replies. -/
inductive Msg where
  | cl (x : ClState)
  | wst (x : WSt)
  | wcall (κ : Nat) (q : Rq)
  | wok (κ : Nat) (r : Rs)
  | wunc (κ : Nat)
  deriving DecidableEq

abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l
def sg (μ : Msg) : D := MessageMultiset.single μ

inductive Ty where
  | cl
  | ws
  deriving DecidableEq

def St : Ty → Type
  | .cl => ClState
  | .ws => WSt

def enc : (Σ τ : Ty, St τ) → Msg
  | ⟨.cl, x⟩ => .cl x
  | ⟨.ws, x⟩ => .wst x

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .cl x => some ⟨.cl, x⟩
  | .wst x => some ⟨.ws, x⟩
  | _ => none

theorem decM_enc : ∀ x, decM (enc x) = some x
  | ⟨.cl, _⟩ => rfl
  | ⟨.ws, _⟩ => rfl

def Init : (τ : Ty) → St τ → Prop
  | .cl, x => x.k = 0 ∧ x.got = 0
  | .ws, x => x.tool.record = [] ∧ x.tool.queue = []

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## Channels, files, calls -/

def e0 : E := .initial 0
def e1 : E := .initial 1
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1p : Endpoint E := ⟨e1, .pos⟩

/-- The channel the Workspace allocates for the narrowed end: right `1`, its commit `1`,
    step `1`. -/
def f : E := .allocated 1 1 1
/-- The Workspace's new end, with scope `{1}`. -/
def fN : Endpoint E := ⟨f, .neg⟩
/-- The narrowed end returned to the caller. -/
def fP : Endpoint E := ⟨f, .pos⟩

def fs : FS := [(1, 10), (2, 20)]

def qN1 : Rq := .narrow [1]
def qR1 : Rq := .op (.read 1)
def qR2 : Rq := .op (.read 2)
def qA2 : Rq := .attach [2]
def qN3 : Rq := .narrow [3]

def mN1 : Msg := .wcall 0 qN1
def rN : Msg := .wok 0 (.narrowed fP)
def mA2 : Msg := .wcall 1 qA2
def mN3 : Msg := .wcall 2 qN3
def mR1 : Msg := .wcall 0 qR1
def mR2 : Msg := .wcall 1 qR2
def o10 : Msg := .wok 0 (.outcome 10)
def cA : Msg := .wok 1 (.credential [2])

/-! ## The Workspace -/

def wsEnc (x : WSt) : D := mk [.wst x]
def wsDec (d : D) : Option WSt :=
  match MessageMultiset.theOnly d with
  | some (.wst x) => some x
  | _ => none

theorem wsDec_enc (x : WSt) : wsDec (wsEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.wst x)) with
    | some (.wst x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

/-- The content of file `f`. -/
def fileOf (n : Nat) : FS → Option Nat
  | [] => none
  | (m, c) :: r => if m = n then some c else fileOf n r

/-- The scopes: a scope permits the files it lists; `σ' ⊑ σ` is inclusion. -/
def scopes : Workspace.Scopes Scope WOp where
  le σ' σ := ∀ n ∈ σ', n ∈ σ
  le_refl _ _ h := h
  le_trans _ _ _ h1 h2 n hn := h2 n (h1 n hn)
  within o σ := match o with
    | .read n => n ∈ σ

/-- The Workspace's protocol: `wcall(κ, q)`, `wok(κ, r)`, `wunc(κ)`. -/
def wprotocol : Call.Protocol Msg Nat Rq Rs where
  call
    | .wcall κ q => some (κ, q)
    | _ => none
  reply
    | .wok κ r => some (κ, .ok r)
    | .wunc κ => some (κ, .uncertain)
    | _ => none

/-- The Workspace: `read n` returns the content of `n` and keeps the files; `attach(σ)` issues
    the abstract credential `σ`; read-only; every call accepted. -/
def WW : WorkspaceWitness E Msg FS Nat WOp Scope Nat Scope where
  scopes := scopes
  Fop s o s' r := match o with
    | .read n => s' = s ∧ fileOf n s = some r
  Fissue s σ s' k := s' = s ∧ k = σ
  credentialFor k σ := k = σ
  effectClass := .readOnly
  protocol := wprotocol
  accepts _ _ _ := True
  okMessage := .wok
  uncertainMessage := .wunc
  enc := wsEnc
  decode := wsDec

theorem wsReplies : WW.toolView.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-! ## The scripted executors -/

/-- What a scripted executor does in a transition: write a message, or transfer an endpoint. -/
inductive Act where
  | w (p : Endpoint E) (μ : Msg)
  | t (e q : Endpoint E)

def clEnc (x : ClState) : D := mk [.cl x]

/-- The sum of the messages written. -/
def total : List Act → D
  | [] => 0
  | .w _ μ :: r => sg μ + total r
  | .t _ _ :: r => total r

/-- The steps of the actions, leaving `d`. -/
def actSteps (d : D) : List Act → List (LocalStep E D)
  | [] => []
  | .w p μ :: r => .write p (d + total r) (sg μ) :: actSteps d r
  | .t e q :: r => .transfer e q :: actSteps d r

def outSteps (d : D) (as : List Act) : List (LocalStep E D) := .compute (d + total as) :: actSteps d as

/-- The scripts. Role `0` (the client `c`): `narrow({1})`; then the transfer of the narrowed end
    `f⁺` over `e₁⁺` to `d`, `attach({2})` and `narrow({3})`. Role `2` (`d`): `op(read 1)` and
    `op(read 2)` through `f⁺`. -/
def script : Nat → Nat → List Act
  | 0, 0 => [.w e0p mN1]
  | 0, 1 => [.t fP e1p, .w e0p mA2, .w e0p mN3]
  | 2, 0 => [.w fP mR1, .w fP mR2]
  | _, _ => []

/-- A scripted executor: its intake reads single messages and counts them; a transition performs
    the next actions of its script. -/
def clP : StandardProgram I0 Ty.cl where
  X := ClState
  Control := Nat
  control x := x.k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.cl x) => some x
    | _ => none
  enc := clEnc
  Init x := x.k = 0 ∧ x.got = 0
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = ⟨x.role, x.k, x.got + 1⟩
  T _ x o x' := script x.role x.k ≠ [] ∧ x' = ⟨x.role, x.k + 1, x.got⟩ ∧ o = outSteps (clEnc x) (script x.role x.k)
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .cl => clP.Translation
  | .ws => (WW.program I0 Ty.ws).Translation

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

def programOf : (τ : I.T) → StandardProgram I τ
  | .cl => clP.reindex I Ty.cl
  | .ws => WW.program I Ty.ws

theorem instance_program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .cl => (StandardProgram.reindex_translation (P := clP) (I' := I) (τ' := Ty.cl) rfl).symm
  | .ws => (StandardProgram.reindex_translation (P := WW.program I0 Ty.ws) (I' := I) (τ' := Ty.ws) rfl).symm

theorem typeOf_single_enc (x : Σ τ : Ty, St τ) : typeOf I (MessageMultiset.single (enc x)) = some x.1 := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_enc]; rfl

theorem actSteps_no_spawn (d : D) (as : List Act) (v : D) (e : E) (σ : Sign) : LocalStep.spawn v e σ ∉ actSteps d as := by
  induction as with
  | nil => simp [actSteps]
  | cons a r ih => cases a <;> simp [actSteps, ih]

theorem actSteps_no_read (d : D) (as : List Act) (p : Endpoint E) (u v : D) : LocalStep.read p u v ∉ actSteps d as := by
  induction as with
  | nil => simp [actSteps]
  | cons a r ih => cases a <;> simp [actSteps, ih]

theorem wellFormed : ∀ τ, (programOf τ).WellFormed
  | .cl => {
      dec_enc := fun _ => rfl
      typed := fun x => typeOf_single_enc ⟨.cl, x⟩
      admit_agree := fun _ _ _ _ _ h => h
      h_agree := fun _ _ _ _ _ _ h => h
      t_agree := fun _ _ _ _ _ _ h => h
      rest_agree := fun _ _ _ _ h => h
      spawns_typed := by
        rintro _ x o _ v e σ ⟨_, _, rfl⟩ hs
        simp [outSteps] at hs
        exact (actSteps_no_spawn _ _ _ _ _ hs).elim
      no_read := by
        rintro _ x o _ p u v ⟨_, _, rfl⟩ hs
        simp [outSteps] at hs
        exact actSteps_no_read _ _ _ _ _ hs }
  | .ws => WorkspaceWitness.wellFormed wsDec_enc (fun x => typeOf_single_enc ⟨.ws, x⟩) (fun _ _ _ _ _ h => h)

/-- Program refinement for this instance: the scripted executors and the Workspace are Typed Program Model
types. -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf instance_program_eq wellFormed

theorem keptFor_all : TypeKeptFor I (fun _ => True) :=
  StandardProgram.keptFor_of_wellFormed (fun τ _ => programOf τ) (fun τ _ => instance_program_eq τ)
    (fun τ _ => wellFormed τ)

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def c0 : ClState := ⟨0, 0, 0⟩
def d0 : ClState := ⟨2, 0, 0⟩
/-- The Workspace: the files, and scope `{1, 2}` for `c`'s end `e₀⁻`. -/
def w0 : WSt := ⟨⟨fs, [], []⟩, [(e0n, [1, 2])]⟩

def M0 : RawState4 Nat E D :=
  ((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 0 2,
    ((FinMap.single 0 (clEnc c0)).insert 1 (wsEnc w0)).insert 2 (clEnc d0))

def creC : ExecutorIdentity Nat := .initial 0
def creW : ExecutorIdentity Nat := .initial 1
def creD : ExecutorIdentity Nat := .initial 2

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e1 ∨ c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  rcases hc with rfl | rfl <;> cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem payload_M0_empty (p : Endpoint E) : payloadAt M0 p = 0 := by
  obtain ⟨c, sg⟩ := p
  unfold payloadAt
  by_cases hc : c = e1 ∨ c = e0
  · rcases hc with rfl | rfl <;> cases sg <;> rfl
  · rw [dite_eq_right]
    intro h
    exact hc (by simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h)

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

/-! ## The states along the run -/

def c1 : ClState := ⟨0, 1, 0⟩
def c1r : ClState := ⟨0, 1, 1⟩
def c2 : ClState := ⟨0, 2, 1⟩
def d1 : ClState := ⟨2, 1, 0⟩

def w1 : WSt := ⟨⟨fs, [], [(e0n, 0, qN1)]⟩, [(e0n, [1, 2])]⟩
def w2 : WSt := ⟨⟨fs, [(e0n, 0, .intent qN1)], []⟩, [(e0n, [1, 2])]⟩

def rec3 : List (Endpoint E × Nat × Tool.Entry Rq Rs) := [(e0n, 0, .done qN1 (.narrowed fP)), (e0n, 0, .intent qN1)]
/-- The scope record after the narrowing: `f⁻ ↦ {1}`, `e₀⁻ ↦ {1, 2}`. -/
def sc3 : List (Endpoint E × Scope) := [(fN, [1]), (e0n, [1, 2])]
def w3 : WSt := ⟨⟨fs, rec3, []⟩, sc3⟩

def v1 : WSt := ⟨⟨fs, rec3, [(fN, 0, qR1)]⟩, sc3⟩
def v2 : WSt := ⟨⟨fs, rec3, [(fN, 0, qR1), (fN, 1, qR2)]⟩, sc3⟩
def v3 : WSt := ⟨⟨fs, rec3, [(fN, 0, qR1), (fN, 1, qR2), (e0n, 1, qA2)]⟩, sc3⟩
def v4 : WSt := ⟨⟨fs, rec3, [(fN, 0, qR1), (fN, 1, qR2), (e0n, 1, qA2), (e0n, 2, qN3)]⟩, sc3⟩
def rec5 : List (Endpoint E × Nat × Tool.Entry Rq Rs) := (fN, 0, .intent qR1) :: rec3
def v5 : WSt := ⟨⟨fs, rec5, [(fN, 1, qR2), (e0n, 1, qA2), (e0n, 2, qN3)]⟩, sc3⟩
def rec6 : List (Endpoint E × Nat × Tool.Entry Rq Rs) := (fN, 0, .done qR1 (.outcome 10)) :: rec5
def v6 : WSt := ⟨⟨fs, rec6, [(fN, 1, qR2), (e0n, 1, qA2), (e0n, 2, qN3)]⟩, sc3⟩
def rec7 : List (Endpoint E × Nat × Tool.Entry Rq Rs) := (fN, 1, .intent qR2) :: rec6
def v7 : WSt := ⟨⟨fs, rec7, [(e0n, 1, qA2), (e0n, 2, qN3)]⟩, sc3⟩
def rec8 : List (Endpoint E × Nat × Tool.Entry Rq Rs) := (e0n, 1, .intent qA2) :: rec7
def v8 : WSt := ⟨⟨fs, rec8, [(e0n, 2, qN3)]⟩, sc3⟩
def rec9 : List (Endpoint E × Nat × Tool.Entry Rq Rs) := (e0n, 1, .done qA2 (.credential [2])) :: rec8
def v9 : WSt := ⟨⟨fs, rec9, [(e0n, 2, qN3)]⟩, sc3⟩
def rec10 : List (Endpoint E × Nat × Tool.Entry Rq Rs) := (e0n, 2, .intent qN3) :: rec9
def v10 : WSt := ⟨⟨fs, rec10, []⟩, sc3⟩

/-! ## 1–3. `c` asks for `narrow({1})` -/

def ΛC0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creC (some ⟨0, 0, 0, ΛC0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creC 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC0_data : ΛC0.data = clEnc c0 := by decide

def lwC1 : List (LocalStep E D) :=
  [.compute (clEnc c0 + total [.w e0p mN1]), .write e0p (clEnc c0 + total []) (sg mN1), .compute (clEnc c1)]
def ΛC1 : LocalView E D := lrun ΛC0 lwC1
def tC1 : List (GlobalStep Nat E D) :=
  [.compute 0 (clEnc c0 + total [.w e0p mN1]), .write e0p (clEnc c0 + total []) (sg mN1), .compute 0 (clEnc c1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tC1, k0.J ++ [⟨k0.η, creC, tC1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creC (some ⟨0, 0, 1, ΛC1, 0⟩) }

theorem committable_C1 : LocalExecutionAtCount ℓ 0 ΛC0 lwC1 (some ΛC1) :=
  ⟨⟨by simp [lwC1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwC1] at h⟩

theorem client_conforms_1 : clP.Translation ΛC0 lwC1 :=
  ⟨c0, by rw [ΛC0_data]; rfl, Or.inr ⟨[], ΛC0, c0, [], _, c1, [.compute (clEnc c1)], .nil _ _,
    Or.inr ⟨List.cons_ne_nil _ _, rfl, rfl⟩, Or.inl ⟨rfl, by simp [outSteps, actSteps, script, c0]⟩, rfl, _,
    committable_C1.1⟩⟩

theorem realized_C1 : Execution ℓ k0.M 0 tC1 (applyPath k0.M tC1) :=
  ⟨by simp [tC1], ⟨⟨clEnc c0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨clEnc c0 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creC 0 0 0 lwC1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC1) (r := some ΛC1) rfl (by decide) committable_C1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C1⟩ ⟨creC, realized_C1, by decide, rfl, rfl⟩ ⟨ΛC1, viewAfterCommit_id _, rfl⟩
    (by simp [tC1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creC none }

theorem step3 : CEMStep ℓ M0 s2 (.release creC 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 4–7. `w` records the narrowing, dups across `e₀⁻` and replies `narrowed(f⁺)` -/

def ΛW0 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creW (some ⟨1, 1, 0, ΛW0, 1⟩), issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creW 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creW) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛW0_data : ΛW0.data = wsEnc w0 := by decide

def lwW1 : List (LocalStep E D) := [.read e0n 0 (sg mN1), .compute (wsEnc w1), .compute (wsEnc w2)]
def ΛW1 : LocalView E D := lrun ΛW0 lwW1
def tW1 : List (GlobalStep Nat E D) := [.read e0p 0 (sg mN1), .compute 1 (wsEnc w1), .compute 1 (wsEnc w2)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tW1, k1.J ++ [⟨k1.η, creW, tW1, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creW (some ⟨1, 1, 1, ΛW1, 1⟩) }

theorem committable_W1 : LocalExecutionAtCount ℓ 0 ΛW0 lwW1 (some ΛW1) :=
  ⟨⟨by simp [lwW1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwW1] at h⟩

theorem workspace_conforms_1 : (WW.program I Ty.ws).Translation ΛW0 lwW1 := by
  refine ⟨w0, by rw [ΛW0_data]; exact wsDec_enc w0, Or.inr ⟨lwW1.take 2, lrun ΛW0 (lwW1.take 2), w1,
    [.channel e0n (sg mN1)], [], w2, [.compute (wsEnc w2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e0n, 0, qN1, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _,
    committable_W1.1⟩⟩
  exact StandardProgram.Intake.channel (P := WW.program I Ty.ws) (x1 := w1) ⟨e0n, mN1, rfl⟩
    ⟨e0n, mN1, rfl, Or.inr ⟨0, qN1, rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_W1 : Execution ℓ k1.M 1 tW1 (applyPath k1.M tW1) :=
  ⟨by simp [tW1], ⟨⟨by decide, by decide, wsEnc w0, by decide⟩, by decide,
    ⟨wsEnc w0 + sg mN1, by decide, trivial⟩, rfl, ⟨wsEnc w1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creW 1 1 0 lwW1) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tW1) (r := some ΛW1) rfl (by decide) committable_W1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_W1⟩ ⟨creW, realized_W1, by decide, rfl, rfl⟩ ⟨ΛW1, viewAfterCommit_id _, rfl⟩
    (by simp [tW1, PrescribedNames, allocatedName])

theorem ΛW1_data : ΛW1.data = wsEnc w2 := rfl

def lwW2 : List (LocalStep E D) :=
  [.duplicate e0n f .neg, .compute (wsEnc w3 + sg rN), .write e0n (wsEnc w3) (sg rN), .compute (wsEnc w3)]
def ΛW2 : LocalView E D := lrun ΛW1 lwW2
def tW2 : List (GlobalStep Nat E D) :=
  [.duplicate 1 0 e0n f .neg, .compute 1 (wsEnc w3 + sg rN), .write e0n (wsEnc w3) (sg rN), .compute 1 (wsEnc w3)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tW2, k2.J ++ [⟨k2.η, creW, tW2, none⟩], k2.η⟩
def s6 : S := { s5 with k := k3, right := setAt s5.right creW (some ⟨1, 1, 2, ΛW2, 1⟩) }

theorem W1_unknown_f : ¬ ΛW1.KnowsChannel f := by
  rintro ⟨s, h⟩
  change ownerOf k1.M ⟨f, s⟩ = some 1 at h
  cases s <;> revert h <;> decide

theorem committable_W2 : LocalExecutionAtCount ℓ 1 ΛW1 lwW2 (some ΛW2) :=
  ⟨⟨by simp [lwW2], ⟨(by decide : ownerOf k1.M e0n = some 1), W1_unknown_f⟩, trivial,
    ⟨Or.inl (Or.inl (by decide : ownerOf k1.M e0n = some 1)), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwW2] at h⟩

theorem workspace_conforms_2 : (WW.program I Ty.ws).Translation ΛW1 lwW2 :=
  ⟨w2, by rw [ΛW1_data]; exact wsDec_enc w2, Or.inr ⟨[], ΛW1, w2, [], _, w3, [.compute (wsEnc w3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 0, [1], [1, 2], f, .neg, rfl, rfl,
      (by decide : ∀ n ∈ ([1] : List Nat), n ∈ ([1, 2] : List Nat)), by decide, rfl, rfl⟩))))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_W2.1⟩⟩

theorem realized_W2 : Execution ℓ k2.M 1 tW2 (applyPath k2.M tW2) :=
  ⟨by simp [tW2], ⟨⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨wsEnc w2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨wsEnc w3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step6 : CEMStep ℓ M0 s5 (.commit creW 1 1 1 lwW2) s6 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tW2) (r := some ΛW2) rfl (by decide) committable_W2
    ⟨⟨0, f, rfl, rfl, rfl, rfl, (setAt_id_self f).symm⟩, realized_W2⟩ ⟨creW, realized_W2, by decide, rfl, rfl⟩
    ⟨ΛW2, viewAfterCommit_id _, rfl⟩ (by simp [tW2, PrescribedNames, allocatedName, f])

def s7 : S := { s6 with right := setAt s6.right creW none }

theorem step7 : CEMStep ℓ M0 s6 (.release creW 1 1) s7 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 8–10. `c` reads `narrowed(f⁺)`, moves `f⁺` to `d`, and asks for `attach({2})` and `narrow({3})` -/

def ΛC2 : LocalView E D := observe k3 0
def s8 : S :=
  { s7 with right := setAt s7.right creC (some ⟨0, 2, 0, ΛC2, 3⟩), issued := fun y => s7.issued y ∨ y = 2 }

theorem step8 : CEMStep ℓ M0 s7 (.acquire creC 0 2) s8 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛC2_data : ΛC2.data = clEnc c1 := by decide

def actsC2 : List Act := [.t fP e1p, .w e0p mA2, .w e0p mN3]

def lwC2 : List (LocalStep E D) :=
  [.read e0p 0 (sg rN), .compute (clEnc c1r), .compute (clEnc c1r + total actsC2), .transfer fP e1p,
    .write e0p (clEnc c1r + total [.w e0p mN3]) (sg mA2), .write e0p (clEnc c1r + total []) (sg mN3),
    .compute (clEnc c2)]
def ΛC3 : LocalView E D := lrun ΛC2 lwC2
def tC2 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg rN), .compute 0 (clEnc c1r), .compute 0 (clEnc c1r + total actsC2), .transfer fP e1p 2,
    .write e0p (clEnc c1r + total [.w e0p mN3]) (sg mA2), .write e0p (clEnc c1r + total []) (sg mN3),
    .compute 0 (clEnc c2)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tC2, k3.J ++ [⟨k3.η, creC, tC2, none⟩], k3.η⟩
def s9 : S := { s8 with k := k4, right := setAt s8.right creC (some ⟨0, 2, 1, ΛC3, 3⟩) }

theorem committable_C2 : LocalExecutionAtCount ℓ 0 ΛC2 lwC2 (some ΛC3) :=
  ⟨⟨by simp [lwC2], ⟨(by decide : ownerOf k3.M e0p = some 0), by decide⟩, trivial, trivial,
    ⟨(by decide : ownerOf k3.M fP = some 0), (by decide : ownerOf k3.M e1p = some 0)⟩,
    ⟨⟨(by decide : ownerOf k3.M e0p = some 0), Or.inl (by decide)⟩, by decide⟩,
    ⟨⟨(by decide : ownerOf k3.M e0p = some 0), Or.inl (by decide)⟩, by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwC2] at h⟩

theorem client_conforms_2 : clP.Translation ΛC2 lwC2 := by
  refine ⟨c1, by rw [ΛC2_data]; rfl, Or.inr ⟨lwC2.take 2, lrun ΛC2 (lwC2.take 2), c1r,
    [.channel e0p (sg rN)], _, c2, [.compute (clEnc c2)], ?_,
    Or.inr ⟨List.cons_ne_nil _ _, rfl, rfl⟩, Or.inl ⟨rfl, by simp [outSteps, actSteps, script, c1r]⟩, rfl, _,
    committable_C2.1⟩⟩
  exact StandardProgram.Intake.channel (P := clP) (x1 := c1r) ⟨e0p, rN, rfl⟩ ⟨e0p, rN, rfl, rfl⟩ (.nil _ _)

theorem realized_C2 : Execution ℓ k3.M 0 tC2 (applyPath k3.M tC2) :=
  ⟨by simp [tC2], ⟨⟨by decide, by decide, clEnc c1, by decide⟩, by decide,
    ⟨clEnc c1 + sg rN, by decide, trivial⟩, rfl,
    ⟨clEnc c1r, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide⟩, by decide,
    ⟨by decide, by decide⟩, by decide,
    ⟨clEnc c1r + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step9 : CEMStep ℓ M0 s8 (.commit creC 0 2 0 lwC2) s9 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tC2) (r := some ΛC3) rfl (by decide) committable_C2
    ⟨⟨rfl, rfl, rfl, 2, rfl, rfl, rfl, rfl, rfl⟩, realized_C2⟩ ⟨creC, realized_C2, by decide, rfl, rfl⟩
    ⟨ΛC3, viewAfterCommit_id _, rfl⟩ (by simp [tC2, PrescribedNames, allocatedName])

def s10 : S := { s9 with right := setAt s9.right creC none }

theorem step10 : CEMStep ℓ M0 s9 (.release creC 0 2) s10 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 11–13. `d` calls `op(read 1)` and `op(read 2)` through `f⁺` -/

def ΛD0 : LocalView E D := observe k4 2
def s11 : S :=
  { s10 with right := setAt s10.right creD (some ⟨2, 3, 0, ΛD0, 4⟩), issued := fun y => s10.issued y ∨ y = 3 }

theorem step11 : CEMStep ℓ M0 s10 (.acquire creD 2 3) s11 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creD) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛD0_data : ΛD0.data = clEnc d0 := by decide

def actsD : List Act := [.w fP mR1, .w fP mR2]

def lwD1 : List (LocalStep E D) :=
  [.compute (clEnc d0 + total actsD), .write fP (clEnc d0 + total [.w fP mR2]) (sg mR1),
    .write fP (clEnc d0 + total []) (sg mR2), .compute (clEnc d1)]
def ΛD1 : LocalView E D := lrun ΛD0 lwD1
def tD1 : List (GlobalStep Nat E D) :=
  [.compute 2 (clEnc d0 + total actsD), .write fP (clEnc d0 + total [.w fP mR2]) (sg mR1),
    .write fP (clEnc d0 + total []) (sg mR2), .compute 2 (clEnc d1)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tD1, k4.J ++ [⟨k4.η, creD, tD1, none⟩], k4.η⟩
def s12 : S := { s11 with k := k5, right := setAt s11.right creD (some ⟨2, 3, 1, ΛD1, 4⟩) }

theorem committable_D1 : LocalExecutionAtCount ℓ 0 ΛD0 lwD1 (some ΛD1) :=
  ⟨⟨by simp [lwD1], trivial, ⟨(by decide : ownerOf k4.M fP = some 2), by decide⟩,
    ⟨(by decide : ownerOf k4.M fP = some 2), by decide⟩, trivial, rfl⟩, fun h => by simp [lwD1] at h⟩

theorem second_conforms_1 : clP.Translation ΛD0 lwD1 :=
  ⟨d0, by rw [ΛD0_data]; rfl, Or.inr ⟨[], ΛD0, d0, [], _, d1, [.compute (clEnc d1)], .nil _ _,
    Or.inr ⟨List.cons_ne_nil _ _, rfl, rfl⟩, Or.inl ⟨rfl, by simp [outSteps, actSteps, script, d0]⟩, rfl, _,
    committable_D1.1⟩⟩

theorem realized_D1 : Execution ℓ k4.M 2 tD1 (applyPath k4.M tD1) :=
  ⟨by simp [tD1], ⟨⟨clEnc d0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨by decide, by decide⟩, by decide, ⟨clEnc d0 + total [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step12 : CEMStep ℓ M0 s11 (.commit creD 2 3 0 lwD1) s12 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tD1) (r := some ΛD1) rfl (by decide) committable_D1
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, realized_D1⟩ ⟨creD, realized_D1, by decide, rfl, rfl⟩ ⟨ΛD1, viewAfterCommit_id _, rfl⟩
    (by simp [tD1, PrescribedNames, allocatedName])

def s13 : S := { s12 with right := setAt s12.right creD none }

theorem step13 : CEMStep ℓ M0 s12 (.release creD 2 3) s13 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 14–21. `w` reads the four calls and handles them within the scopes -/

def ΛW3 : LocalView E D := observe k5 1
def s14 : S :=
  { s13 with right := setAt s13.right creW (some ⟨1, 4, 0, ΛW3, 5⟩), issued := fun y => s13.issued y ∨ y = 4 }

theorem step14 : CEMStep ℓ M0 s13 (.acquire creW 1 4) s14 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creW) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛW3_data : ΛW3.data = wsEnc w3 := by decide

/-! ### 15. The intake of the four calls; the intent of `read 1` through `f⁻` -/

def lwW3 : List (LocalStep E D) :=
  [.read fN (sg mR2) (sg mR1), .compute (wsEnc v1), .read fN 0 (sg mR2), .compute (wsEnc v2),
    .read e0n (sg mN3) (sg mA2), .compute (wsEnc v3), .read e0n 0 (sg mN3), .compute (wsEnc v4),
    .compute (wsEnc v5)]
def ΛW4 : LocalView E D := lrun ΛW3 lwW3
def tW3 : List (GlobalStep Nat E D) :=
  [.read fP (sg mR2) (sg mR1), .compute 1 (wsEnc v1), .read fP 0 (sg mR2), .compute 1 (wsEnc v2),
    .read e0p (sg mN3) (sg mA2), .compute 1 (wsEnc v3), .read e0p 0 (sg mN3), .compute 1 (wsEnc v4),
    .compute 1 (wsEnc v5)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tW3, k5.J ++ [⟨k5.η, creW, tW3, none⟩], k5.η⟩
def s15 : S := { s14 with k := k6, right := setAt s14.right creW (some ⟨1, 4, 1, ΛW4, 5⟩) }

theorem committable_W3 : LocalExecutionAtCount ℓ 0 ΛW3 lwW3 (some ΛW4) :=
  ⟨⟨by simp [lwW3], ⟨(by decide : ownerOf k5.M fN = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k5.M fN = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k5.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k5.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwW3] at h⟩

theorem workspace_conforms_3 : (WW.program I Ty.ws).Translation ΛW3 lwW3 := by
  refine ⟨w3, by rw [ΛW3_data]; exact wsDec_enc w3, Or.inr ⟨lwW3.take 8, lrun ΛW3 (lwW3.take 8), v4,
    [.channel fN (sg mR1), .channel fN (sg mR2), .channel e0n (sg mA2), .channel e0n (sg mN3)], [], v5,
    [.compute (wsEnc v5)], ?_,
    Or.inr (Or.inr (Or.inl ⟨fN, 0, qR1, [(fN, 1, qR2), (e0n, 1, qA2), (e0n, 2, qN3)], rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_W3.1⟩⟩
  exact StandardProgram.Intake.channel (P := WW.program I Ty.ws) (x1 := v1) ⟨fN, mR1, rfl⟩
    ⟨fN, mR1, rfl, Or.inr ⟨0, qR1, rfl, trivial, rfl⟩⟩ <|
    StandardProgram.Intake.channel (P := WW.program I Ty.ws) (x1 := v2) ⟨fN, mR2, rfl⟩
    ⟨fN, mR2, rfl, Or.inr ⟨1, qR2, rfl, trivial, rfl⟩⟩ <|
    StandardProgram.Intake.channel (P := WW.program I Ty.ws) (x1 := v3) ⟨e0n, mA2, rfl⟩
    ⟨e0n, mA2, rfl, Or.inr ⟨1, qA2, rfl, trivial, rfl⟩⟩ <|
    StandardProgram.Intake.channel (P := WW.program I Ty.ws) (x1 := v4) ⟨e0n, mN3, rfl⟩
    ⟨e0n, mN3, rfl, Or.inr ⟨2, qN3, rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_W3 : Execution ℓ k5.M 1 tW3 (applyPath k5.M tW3) :=
  ⟨by simp [tW3], ⟨⟨by decide, by decide, wsEnc w3, by decide⟩, by decide,
    ⟨wsEnc w3 + sg mR1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, wsEnc v1, by decide⟩, by decide,
    ⟨wsEnc v1 + sg mR2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, wsEnc v2, by decide⟩, by decide,
    ⟨wsEnc v2 + sg mA2, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, wsEnc v3, by decide⟩, by decide,
    ⟨wsEnc v3 + sg mN3, by decide, trivial⟩, rfl,
    ⟨wsEnc v4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creW 1 4 0 lwW3) s15 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tW3) (r := some ΛW4) rfl (by decide) committable_W3
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_W3⟩ ⟨creW, realized_W3, by decide, rfl, rfl⟩
    ⟨ΛW4, viewAfterCommit_id _, rfl⟩ (by simp [tW3, PrescribedNames, allocatedName])

theorem ΛW4_data : ΛW4.data = wsEnc v5 := rfl

/-! ### 16. `read 1` completes within `scope(f⁻) = {1}`: `ok(10)` to `d` -/

def lwW4 : List (LocalStep E D) :=
  [.compute (wsEnc v6 + sg o10), .write fN (wsEnc v6) (sg o10), .compute (wsEnc v6)]
def ΛW5 : LocalView E D := lrun ΛW4 lwW4
def tW4 : List (GlobalStep Nat E D) :=
  [.compute 1 (wsEnc v6 + sg o10), .write fN (wsEnc v6) (sg o10), .compute 1 (wsEnc v6)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tW4, k6.J ++ [⟨k6.η, creW, tW4, none⟩], k6.η⟩
def s16 : S := { s15 with k := k7, right := setAt s15.right creW (some ⟨1, 4, 2, ΛW5, 5⟩) }

theorem committable_W4 : LocalExecutionAtCount ℓ 1 ΛW4 lwW4 (some ΛW5) :=
  ⟨⟨by simp [lwW4], trivial, ⟨(by decide : ownerOf k5.M fN = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwW4] at h⟩

theorem workspace_conforms_4 : (WW.program I Ty.ws).Translation ΛW4 lwW4 :=
  ⟨v5, by rw [ΛW4_data]; exact wsDec_enc v5, Or.inr ⟨[], ΛW4, v5, [], _, v6, [.compute (wsEnc v6)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨fN, 0, .read 1, [1], fs, 10, rfl, by decide, List.mem_cons_self,
      ⟨rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_W4.1⟩⟩

theorem realized_W4 : Execution ℓ k6.M 1 tW4 (applyPath k6.M tW4) :=
  ⟨by simp [tW4], ⟨⟨wsEnc v5, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨wsEnc v6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step16 : CEMStep ℓ M0 s15 (.commit creW 1 4 1 lwW4) s16 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tW4) (r := some ΛW5) rfl (by decide) committable_W4
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_W4⟩ ⟨creW, realized_W4, by decide, rfl, rfl⟩ ⟨ΛW5, viewAfterCommit_id _, rfl⟩
    (by simp [tW4, PrescribedNames, allocatedName])

theorem ΛW5_data : ΛW5.data = wsEnc v6 := rfl

/-! ### 17. The intent of `read 2` through `f⁻` (outside `{1}`: never completed) -/

def lwW5 : List (LocalStep E D) := [.compute (wsEnc v7)]
def ΛW6 : LocalView E D := lrun ΛW5 lwW5
def tW5 : List (GlobalStep Nat E D) := [.compute 1 (wsEnc v7)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tW5, k7.J ++ [⟨k7.η, creW, tW5, none⟩], k7.η⟩
def s17 : S := { s16 with k := k8, right := setAt s16.right creW (some ⟨1, 4, 3, ΛW6, 5⟩) }

theorem committable_W5 : LocalExecutionAtCount ℓ 2 ΛW5 lwW5 (some ΛW6) :=
  ⟨⟨by simp [lwW5], trivial, rfl⟩, fun h => by simp [lwW5] at h⟩

theorem workspace_conforms_5 : (WW.program I Ty.ws).Translation ΛW5 lwW5 :=
  ⟨v6, by rw [ΛW5_data]; exact wsDec_enc v6, Or.inr ⟨[], ΛW5, v6, [], [], v7, [.compute (wsEnc v7)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨fN, 1, qR2, [(e0n, 1, qA2), (e0n, 2, qN3)], rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_W5.1⟩⟩

theorem realized_W5 : Execution ℓ k7.M 1 tW5 (applyPath k7.M tW5) :=
  ⟨by simp [tW5], ⟨⟨wsEnc v6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step17 : CEMStep ℓ M0 s16 (.commit creW 1 4 2 lwW5) s17 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tW5) (r := some ΛW6) rfl (by decide) committable_W5
    ⟨⟨rfl, rfl⟩, realized_W5⟩ ⟨creW, realized_W5, by decide, rfl, rfl⟩ ⟨ΛW6, viewAfterCommit_id _, rfl⟩
    (by simp [tW5, PrescribedNames, allocatedName])

theorem ΛW6_data : ΛW6.data = wsEnc v7 := rfl

/-! ### 18. The intent of `attach({2})` through `e₀⁻` -/

def lwW6 : List (LocalStep E D) := [.compute (wsEnc v8)]
def ΛW7 : LocalView E D := lrun ΛW6 lwW6
def tW6 : List (GlobalStep Nat E D) := [.compute 1 (wsEnc v8)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tW6, k8.J ++ [⟨k8.η, creW, tW6, none⟩], k8.η⟩
def s18 : S := { s17 with k := k9, right := setAt s17.right creW (some ⟨1, 4, 4, ΛW7, 5⟩) }

theorem committable_W6 : LocalExecutionAtCount ℓ 3 ΛW6 lwW6 (some ΛW7) :=
  ⟨⟨by simp [lwW6], trivial, rfl⟩, fun h => by simp [lwW6] at h⟩

theorem workspace_conforms_6 : (WW.program I Ty.ws).Translation ΛW6 lwW6 :=
  ⟨v7, by rw [ΛW6_data]; exact wsDec_enc v7, Or.inr ⟨[], ΛW6, v7, [], [], v8, [.compute (wsEnc v8)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨e0n, 1, qA2, [(e0n, 2, qN3)], rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_W6.1⟩⟩

theorem realized_W6 : Execution ℓ k8.M 1 tW6 (applyPath k8.M tW6) :=
  ⟨by simp [tW6], ⟨⟨wsEnc v7, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step18 : CEMStep ℓ M0 s17 (.commit creW 1 4 3 lwW6) s18 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tW6) (r := some ΛW7) rfl (by decide) committable_W6
    ⟨⟨rfl, rfl⟩, realized_W6⟩ ⟨creW, realized_W6, by decide, rfl, rfl⟩ ⟨ΛW7, viewAfterCommit_id _, rfl⟩
    (by simp [tW6, PrescribedNames, allocatedName])

theorem ΛW7_data : ΛW7.data = wsEnc v8 := rfl

/-! ### 19. `attach({2})` answered: the credential for `{2} ⊑ {1, 2}` -/

def lwW7 : List (LocalStep E D) :=
  [.compute (wsEnc v9 + sg cA), .write e0n (wsEnc v9) (sg cA), .compute (wsEnc v9)]
def ΛW8 : LocalView E D := lrun ΛW7 lwW7
def tW7 : List (GlobalStep Nat E D) :=
  [.compute 1 (wsEnc v9 + sg cA), .write e0n (wsEnc v9) (sg cA), .compute 1 (wsEnc v9)]
def k10 : EMState Nat E D := ⟨applyPath k9.M tW7, k9.J ++ [⟨k9.η, creW, tW7, none⟩], k9.η⟩
def s19 : S := { s18 with k := k10, right := setAt s18.right creW (some ⟨1, 4, 5, ΛW8, 5⟩) }

theorem committable_W7 : LocalExecutionAtCount ℓ 4 ΛW7 lwW7 (some ΛW8) :=
  ⟨⟨by simp [lwW7], trivial, ⟨(by decide : ownerOf k5.M e0n = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwW7] at h⟩

theorem workspace_conforms_7 : (WW.program I Ty.ws).Translation ΛW7 lwW7 :=
  ⟨v8, by rw [ΛW7_data]; exact wsDec_enc v8, Or.inr ⟨[], ΛW7, v8, [], _, v9, [.compute (wsEnc v9)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 1, [2], [1, 2], fs, [2], rfl, by decide,
      (by decide : ∀ n ∈ ([2] : List Nat), n ∈ ([1, 2] : List Nat)), ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_W7.1⟩⟩

theorem realized_W7 : Execution ℓ k9.M 1 tW7 (applyPath k9.M tW7) :=
  ⟨by simp [tW7], ⟨⟨wsEnc v8, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨wsEnc v9, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step19 : CEMStep ℓ M0 s18 (.commit creW 1 4 4 lwW7) s19 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tW7) (r := some ΛW8) rfl (by decide) committable_W7
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_W7⟩ ⟨creW, realized_W7, by decide, rfl, rfl⟩ ⟨ΛW8, viewAfterCommit_id _, rfl⟩
    (by simp [tW7, PrescribedNames, allocatedName])

theorem ΛW8_data : ΛW8.data = wsEnc v9 := rfl

/-! ### 20. The intent of `narrow({3})` through `e₀⁻` (`{3} ⋢ {1, 2}`: never completed) -/

def lwW8 : List (LocalStep E D) := [.compute (wsEnc v10)]
def ΛW9 : LocalView E D := lrun ΛW8 lwW8
def tW8 : List (GlobalStep Nat E D) := [.compute 1 (wsEnc v10)]
def k11 : EMState Nat E D := ⟨applyPath k10.M tW8, k10.J ++ [⟨k10.η, creW, tW8, none⟩], k10.η⟩
def s20 : S := { s19 with k := k11, right := setAt s19.right creW (some ⟨1, 4, 6, ΛW9, 5⟩) }

theorem committable_W8 : LocalExecutionAtCount ℓ 5 ΛW8 lwW8 (some ΛW9) :=
  ⟨⟨by simp [lwW8], trivial, rfl⟩, fun h => by simp [lwW8] at h⟩

theorem workspace_conforms_8 : (WW.program I Ty.ws).Translation ΛW8 lwW8 :=
  ⟨v9, by rw [ΛW8_data]; exact wsDec_enc v9, Or.inr ⟨[], ΛW8, v9, [], [], v10, [.compute (wsEnc v10)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨e0n, 2, qN3, [], rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_W8.1⟩⟩

theorem realized_W8 : Execution ℓ k10.M 1 tW8 (applyPath k10.M tW8) :=
  ⟨by simp [tW8], ⟨⟨wsEnc v9, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step20 : CEMStep ℓ M0 s19 (.commit creW 1 4 5 lwW8) s20 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tW8) (r := some ΛW9) rfl (by decide) committable_W8
    ⟨⟨rfl, rfl⟩, realized_W8⟩ ⟨creW, realized_W8, by decide, rfl, rfl⟩ ⟨ΛW9, viewAfterCommit_id _, rfl⟩
    (by simp [tW8, PrescribedNames, allocatedName])

def s21 : S := { s20 with right := setAt s20.right creW none }

theorem step21 : CEMStep ℓ M0 s20 (.release creW 1 4) s21 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## The run conforms: a typed Concrete Execution Model run (type stability) -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creC ∨ c = creW ∨ c = creD

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (clEnc c0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.cl, c0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (wsEnc w0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.ws, w0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h2 : M0.2.lookup 2 = some (clEnc d0) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.cl, d0, rfl, trivial, ⟨rfl, rfl⟩⟩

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
theorem ws_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WW.program I Ty.ws).Translation Λ lw) :
    I.program .ws Λ lw := by rw [instance_program_eq .ws]; exact h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s21 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .cl) (st := c0) (by rw [ΛC0_data]; rfl) (cl_prog client_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step5 rfl (τ := .ws) (st := w0) (by rw [ΛW0_data]; rfl) (ws_prog workspace_conforms_1)) <|
  .step (conformingStep_of_commit step6 rfl (τ := .ws) (st := w2) (by rw [ΛW1_data]; rfl) (ws_prog workspace_conforms_2)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step9 rfl (τ := .cl) (st := c1) (by rw [ΛC2_data]; rfl) (cl_prog client_conforms_2)) <|
  .step (conformingStep_of_not_commit step10 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step12 rfl (τ := .cl) (st := d0) (by rw [ΛD0_data]; rfl) (cl_prog second_conforms_1)) <|
  .step (conformingStep_of_not_commit step13 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step15 rfl (τ := .ws) (st := w3) (by rw [ΛW3_data]; rfl) (ws_prog workspace_conforms_3)) <|
  .step (conformingStep_of_commit step16 rfl (τ := .ws) (st := v5) (by rw [ΛW4_data]; rfl) (ws_prog workspace_conforms_4)) <|
  .step (conformingStep_of_commit step17 rfl (τ := .ws) (st := v6) (by rw [ΛW5_data]; rfl) (ws_prog workspace_conforms_5)) <|
  .step (conformingStep_of_commit step18 rfl (τ := .ws) (st := v7) (by rw [ΛW6_data]; rfl) (ws_prog workspace_conforms_6)) <|
  .step (conformingStep_of_commit step19 rfl (τ := .ws) (st := v8) (by rw [ΛW7_data]; rfl) (ws_prog workspace_conforms_7)) <|
  .step (conformingStep_of_commit step20 rfl (τ := .ws) (st := v9) (by rw [ΛW8_data]; rfl) (ws_prog workspace_conforms_8)) <|
  .single (conformingStep_of_not_commit step21 (fun _ _ _ _ _ h => by cases h))

/-- Type stability on the run: every executor holds data of the type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k11.J).executor b = some c → Conforming c → k11.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k11.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creC 0 0, s1⟩,
   ⟨s1, .commit creC 0 0 0 lwC1, s2⟩,
   ⟨s2, .release creC 0 0, s3⟩,
   ⟨s3, .acquire creW 1 1, s4⟩,
   ⟨s4, .commit creW 1 1 0 lwW1, s5⟩,
   ⟨s5, .commit creW 1 1 1 lwW2, s6⟩,
   ⟨s6, .release creW 1 1, s7⟩,
   ⟨s7, .acquire creC 0 2, s8⟩,
   ⟨s8, .commit creC 0 2 0 lwC2, s9⟩,
   ⟨s9, .release creC 0 2, s10⟩,
   ⟨s10, .acquire creD 2 3, s11⟩,
   ⟨s11, .commit creD 2 3 0 lwD1, s12⟩,
   ⟨s12, .release creD 2 3, s13⟩,
   ⟨s13, .acquire creW 1 4, s14⟩,
   ⟨s14, .commit creW 1 4 0 lwW3, s15⟩,
   ⟨s15, .commit creW 1 4 1 lwW4, s16⟩,
   ⟨s16, .commit creW 1 4 2 lwW5, s17⟩,
   ⟨s17, .commit creW 1 4 3 lwW6, s18⟩,
   ⟨s18, .commit creW 1 4 4 lwW7, s19⟩,
   ⟨s19, .commit creW 1 4 5 lwW8, s20⟩,
   ⟨s20, .release creW 1 4, s21⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8,
    rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15,
    rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The Workspace contract on the run (applications of the general theorems) -/

theorem workspace_programs :
    SatisfiedThroughout (fun h => ∀ c ∈ h, (WW.program I Ty.ws).Translation c.view c.steps) creW tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creW = some ⟨1, 1, 0, ΛW0, 1⟩))
    exact workspace_conforms_1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s5.right creW = some ⟨1, 1, 1, ΛW1, 1⟩))
    exact workspace_conforms_2
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creW = some ⟨1, 4, 0, ΛW3, 5⟩))
    exact workspace_conforms_3
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s15.right creW = some ⟨1, 4, 1, ΛW4, 5⟩))
    exact workspace_conforms_4
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s16.right creW = some ⟨1, 4, 2, ΛW5, 5⟩))
    exact workspace_conforms_5
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s17.right creW = some ⟨1, 4, 3, ΛW6, 5⟩))
    exact workspace_conforms_6
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s18.right creW = some ⟨1, 4, 4, ΛW7, 5⟩))
    exact workspace_conforms_7
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s19.right creW = some ⟨1, 4, 5, ΛW8, 5⟩))
    exact workspace_conforms_8

/-- The Workspace contract on the empty history. -/
theorem workspace_contract_nil : WW.service.Contract [] where
  tool := ToolWitness.contract_nil _
  scopesDecode := fun _ h => absurd h List.not_mem_nil
  kept := fun k _ _ _ h => by simp at h
  narrowing := fun k _ hk => by simp at hk
  operations := fun _ h => absurd h List.not_mem_nil
  attachment := fun _ h => absurd h List.not_mem_nil

theorem creation_w (t : Nat) : creationData M0 (stateAt M0 tr t).k.J creW = some (wsEnc w0) :=
  (by decide : M0.2.lookup 1 = some (wsEnc w0))

/-- **The Workspace contract (the Tool contract, the Workspace clauses) on the run**
    (`WorkspaceWitness.satisfies_contract`), on the Workspace's retained history at every prefix: the
    narrowing, the operation within the narrowed scope and the attachment are introduced as narrowing to
    attachment within scope require. -/
theorem workspace_satisfies_contract_throughout : SatisfiedThroughout (fun h => WW.service.Contract h) creW tr := by
  intro t ht
  have hl := retained_linked coreRun valid_M0 t ht creW
  have hB := workspace_programs t ht
  cases hh : retainedHistory creW (tr.take t) with
  | nil => exact workspace_contract_nil
  | cons c h' =>
    rw [hh] at hl hB
    have hd := hl.1
    have hd' : c.view.data = wsEnc w0 := Option.some.inj (hd.symm.trans (creation_w t))
    have h0 : WW.decode c.view.data = some w0 := by rw [hd']; exact wsDec_enc w0
    exact WorkspaceWitness.satisfies_contract wsDec_enc h0 rfl rfl (hd ▸ hl) hB wsReplies

theorem scopeRecord_w0 : WW.service.scopeRecord (wsEnc w0) = some (fun p => findKey p w0.scopes) := by
  change (WW.decode (wsEnc w0)).map (fun x p => findKey p x.scopes) = _
  rw [show WW.decode (wsEnc w0) = some w0 from wsDec_enc w0]; rfl

/-- The hypotheses of scope attenuation hold on the run at every prefix: the Workspace's retained history
    is linked from its creation data, the initial scope record decodes, and the contract holds. -/
theorem attenuation_hypotheses (t : Nat) (ht : t ≤ tr.length) :
    Linked (some (wsEnc w0)) (retainedHistory creW (tr.take t)) ∧
      WW.service.scopeRecord (wsEnc w0) = some (fun p => findKey p w0.scopes) ∧
      WW.service.Contract (retainedHistory creW (tr.take t)) :=
  ⟨creation_w t ▸ retained_linked coreRun valid_M0 t ht creW, scopeRecord_w0,
    workspace_satisfies_contract_throughout t ht⟩

/-- **Scope attenuation on the run** (`scope_attenuation`): on the Workspace's retained history at every
    prefix, each scope entry is set by one commit; every final scope entry is initial or set by a
    narrowing from a larger scope, and lies below an initial scope; attachments and operation
    results are introduced within the scope of the end they were read through, below an initial
    scope; and, with compatible scopes, operations are within every scope along the narrowing
    chain. -/
theorem scope_attenuation_on_run (t : Nat) (ht : t ≤ tr.length) :
    let h := retainedHistory creW (tr.take t)
    let sc0 : Endpoint E → Option Scope := fun p => findKey p w0.scopes
    (∀ (i j : Nat), ∀ cmi cmj e σi σj, h[i]? = some cmi → h[j]? = some cmj →
      WW.service.SetsScope cmi e σi → WW.service.SetsScope cmj e σj → i = j) ∧
    ∀ (k : Nat), ∀ cm, h[k]? = some cm →
      (∀ sc', WW.service.finalScopes cm = some sc' → ∀ e σ, sc' e = some σ →
        (sc0 e = some σ ∨
          ∃ (i : Nat), ∃ cmi, i ≤ k ∧ h[i]? = some cmi ∧
            ∃ cb σp, WW.service.NarrowsIn cmi (cb, σp) (e, σ) ∧ WW.service.scopes.le σ σp) ∧
        ∃ e0 σ0, sc0 e0 = some σ0 ∧ WW.service.scopes.le σ σ0) ∧
      (∀ cb κ σ' r, WW.service.Introduces cm cb κ (.attach σ') r →
        ∃ k', r = .credential k' ∧ WW.service.credentialFor k' σ' ∧
          (∃ sc σ, WW.service.viewScopes cm = some sc ∧ sc cb = some σ ∧ WW.service.scopes.le σ' σ) ∧
          ∃ e0 σ0, sc0 e0 = some σ0 ∧ WW.service.scopes.le σ' σ0) ∧
      (∀ cb κ o r, WW.service.Introduces cm cb κ (.op o) r →
        ∃ sc σ, WW.service.viewScopes cm = some sc ∧ sc cb = some σ ∧ WW.service.scopes.within o σ ∧
          ∃ e0 σ0, sc0 e0 = some σ0 ∧ WW.service.scopes.le σ σ0) ∧
      (WW.service.scopes.Compatible → ∀ cb κ o r, WW.service.Introduces cm cb κ (.op o) r →
        ∃ sc σ, WW.service.viewScopes cm = some sc ∧ sc cb = some σ ∧
          (∃ e0 σ0, sc0 e0 = some σ0 ∧ ReflTransGen (WW.service.Narrows h) (e0, σ0) (cb, σ)) ∧
          ∀ e' σ', ReflTransGen (WW.service.Narrows h) (e', σ') (cb, σ) → WW.service.scopes.within o σ') :=
  let H := attenuation_hypotheses t ht
  scope_attenuation WW.service _ _ _ H.1 H.2.1 H.2.2

/-! ## Computed on the run -/

/-- Computed: the Workspace's initial data satisfy the Workspace contract's initial-state condition: the scope
    record decodes and names only `c`'s end `e₀⁻`. -/
theorem initial_scopes : WW.service.InitialScopes (wsEnc w0) [e0n] := by
  refine ⟨fun p => findKey p w0.scopes, scopeRecord_w0, fun e σ h => ?_⟩
  by_cases he : e = e0n
  · subst he; exact List.mem_cons_self
  · simp only [w0] at h
    rw [findKey_cons_ne _ _ (Ne.symm he)] at h
    cases h

/-- Computed: after the narrowing, the Workspace holds the new end `f⁻` with scope
    `{1} ⊑ {1, 2}`, the caller owns `f⁺`, and `narrowed(f⁺)` is waiting at `e₀⁺`. -/
theorem narrowed_end_arrives : ownerOf k3.M fN = some 1 ∧ ownerOf k3.M fP = some 0 ∧
    findKey fN w3.scopes = some [1] ∧ findKey e0n w3.scopes = some [1, 2] ∧ scopes.le [1] [1, 2] ∧
    (observe k3 0).incoming e0p = sg rN :=
  ⟨by decide, by decide, rfl, by decide, (by decide : ∀ n ∈ ([1] : List Nat), n ∈ ([1, 2] : List Nat)), by decide⟩

/-- Computed: `c` moved the narrowed end to `d`. -/
theorem narrowed_end_moved : ownerOf k4.M fP = some 2 ∧ ownerOf k4.M e0p = some 0 := ⟨by decide, by decide⟩

/-- Computed: `read 1` through `f⁻` completed within `scope(f⁻) = {1}`, and its result
    `ok(10)` (the content of file `1`) waits for `d` at `f⁺`, the only reply there. -/
theorem read_within_scope : recordOf fN 0 v10.tool.record = some (.done qR1 (.outcome 10)) ∧
    scopes.within (.read 1) [1] ∧ (observe k11 2).incoming fP = sg o10 :=
  ⟨by decide, List.mem_cons_self, by decide⟩

/-- Computed: `read 2` through `f⁻` stays an intent: `2 ∉ {1} = scope(f⁻)`, so no operation
    transition of the witness applies to it, and no reply for key `1` reaches `d`. -/
theorem read_outside_scope_refused : recordOf fN 1 v10.tool.record = some (.intent qR2) ∧
    findKey fN v10.scopes = some [1] ∧ ¬ scopes.within (.read 2) [1] ∧
    (observe k11 2).incoming fP = sg o10 :=
  ⟨by decide, rfl, (by decide : ¬ (2 ∈ ([1] : List Nat))), by decide⟩

/-- Computed: `attach({2})` through `e₀⁻` was answered with the credential `{2}`, for
    `{2} ⊑ {1, 2} = scope(e₀⁻)`, and the answer waits for `c` at `e₀⁺`. -/
theorem attach_credential : recordOf e0n 1 v10.tool.record = some (.done qA2 (.credential [2])) ∧
    WW.credentialFor [2] [2] ∧ scopes.le [2] [1, 2] ∧ (observe k11 0).incoming e0p = sg cA :=
  ⟨by decide, rfl, (by decide : ∀ n ∈ ([2] : List Nat), n ∈ ([1, 2] : List Nat)), by decide⟩

/-- Computed: `narrow({3})` through `e₀⁻` stays an intent: `{3} ⋢ {1, 2}`, so no narrowing
    transition applies, and the scope record still has only `f⁻` and `e₀⁻`. -/
theorem narrow_not_below_refused : recordOf e0n 2 v10.tool.record = some (.intent qN3) ∧
    findKey e0n v10.scopes = some [1, 2] ∧ ¬ scopes.le [3] [1, 2] ∧ v10.scopes = sc3 :=
  ⟨by decide, by decide, fun h => absurd (h 3 List.mem_cons_self) (by decide), rfl⟩

end Entelia.SEL.Runs.WorkspaceScopes
