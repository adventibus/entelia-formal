/-
  Entelia-Core — A Concrete Execution Model run of Standard Programs (stage program run, `spec/core.md`
  formalization of the Standard Program Model)

  A witness for the Standard Program Model: The Concrete Execution Model instance (`spec/cem.md`: the
  concrete instance) with two types, both given by Standard Programs, so that program refinement makes them
  Typed Program Model types and the history theorems apply.

  * `user`: state an outbox of signals. An external event `ext l` (input from outside) is
    handled by appending `l`; a normal transition writes the outbox on an owned endpoint and
    empties it.
  * `sm`: a small state machine with state `(on, n)`, control part `on`. No external events,
    no transitions; two asynchronous handlers of channel events: `tick` toggles `on`
    (state-changing, along `R_h`), `ping` counts up to 3 and keeps `on` (state-preserving).

  `M₀ = {u, r}`: `u = 0` with `{user []}`, `r = 1` with `{sm false 0}`, one channel `e₀`,
  `e₀⁺` owned by `u` and `e₀⁻` by `r`. The run, every step a Concrete Execution Model step:
  1. `u` acquires a right and commits one step of its program: it handles the external
     input `[tick, ping]` and writes it on `e₀⁺` (transition), ending with the outbox empty.
  2. `r` acquires a right, whose view shows `{tick, ping}` on `e₀⁻`, and commits one step:
     it reads `tick` and handles it (`on := true`), then reads `ping` in the view reached so
     far and handles it (`n := 1`), then writes its final typed state.
  Along the run: both types are Typed Program Model types (`programs`, program refinement); type stability
  (`typed_run`); `r`'s state is reached from its initial state by the two handler edges (`r_history`), along
  the graph (`r_graph`), within the bound (`r_inv`), and it is `(true, 1)` (`r_final_decoded`); each of its
  reads takes in an admitted, handled event (`r_reads`).
-/

import Entelia.Core.StandardProgram.Proofs.History

namespace Entelia.Core.Runs.ProgramRun

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core

/-! ## The instance -/

/-- Signals. -/
inductive Sig where
  | tick
  | ping
  deriving DecidableEq

/-- Messages: the states of the two types, and signals. -/
inductive Msg where
  | user (out : List Sig)
  | sm (on : Bool) (n : Nat)
  | sig (s : Sig)
  deriving DecidableEq

abbrev E := ChannelName Nat Nat
abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l

/-- The types. -/
inductive Ty where
  | user
  | sm
  deriving DecidableEq

def St : Ty → Type
  | .user => List Sig
  | .sm => Bool × Nat

def enc : (Σ τ : Ty, St τ) → Msg
  | ⟨.user, l⟩ => .user l
  | ⟨.sm, x⟩ => .sm x.1 x.2

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .user l => some ⟨.user, l⟩
  | .sm b n => some ⟨.sm, (b, n)⟩
  | .sig _ => none

theorem decM_enc : ∀ x, decM (enc x) = some x
  | ⟨.user, _⟩ => rfl
  | ⟨.sm, _⟩ => rfl

theorem enc_of_decM (m : Msg) (x : Σ τ : Ty, St τ) (h : decM m = some x) : m = enc x := by
  cases m <;> cases h <;> rfl

def Init : (τ : Ty) → St τ → Prop
  | .user, l => l = []
  | .sm, x => x = (false, 0)

/-- The instance without programs, over which the two Standard Programs are written. -/
abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## The two Standard Programs (the definition of a Standard Program) -/

/-- The signals of an outbox, as a payload. -/
def sigs (l : List Sig) : D := mk (l.map .sig)

/-- `user`: external input fills the outbox; a transition writes it on an endpoint. -/
def userProgram : StandardProgram I0 Ty.user where
  X := List Sig
  Control := Unit
  control _ := ()
  Input := List Sig
  dec d := match MessageMultiset.theOnly d with
    | some (.user l) => some l
    | _ => none
  enc l := mk [.user l]
  Init l := l = []
  Admit _ _ e := ∃ l, e = .external l
  H _ x e x' := ∃ l, e = .external l ∧ x' = x ++ l
  T _ x o x' := x ≠ [] ∧ x' = [] ∧
    ∃ p, o = [.compute (mk [.user x] + sigs x), .write p (mk [.user x]) (sigs x)]
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

/-- `sm`: `tick` toggles the control part; `ping` counts up to 3. -/
def smProgram : StandardProgram I0 Ty.sm where
  X := Bool × Nat
  Control := Bool
  control x := x.1
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.sm b n) => some (b, n)
    | _ => none
  enc x := mk [.sm x.1 x.2]
  Init x := x = (false, 0)
  Admit _ _ e := ∃ p s, e = .channel p (mk [.sig s])
  H _ x e x' := ∃ p,
    (e = .channel p (mk [.sig .tick]) ∧ x' = (!x.1, x.2)) ∨
    (e = .channel p (mk [.sig .ping]) ∧ x' = (x.1, if x.2 < 3 then x.2 + 1 else x.2))
  T _ _ _ _ := False
  Rest _ _ := True
  Rt _ _ := False
  Rh a b := b = !a

/-- The programs of the instance: the translations `B_τ[P]`, the empty execution included. -/
def program : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .user => userProgram.Translation
  | .sm => smProgram.Translation

/-- The Concrete Execution Model instance of this run. -/
abbrev I : Instance E D := cemInstance E Msg Ty St Init program decM

abbrev ℓ : D → D → Prop := I.ℓ

/-- The Standard Program of each type, over `I`. -/
def programOf : (τ : I.T) → StandardProgram I τ
  | .user => userProgram.reindex I Ty.user
  | .sm => smProgram.reindex I Ty.sm

theorem program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .user => (StandardProgram.reindex_translation (P := userProgram) (I' := I) (τ' := Ty.user) rfl).symm
  | .sm => (StandardProgram.reindex_translation (P := smProgram) (I' := I) (τ' := Ty.sm) rfl).symm

theorem dec_iff (d : D) (x : Σ τ : Ty, St τ) : I.dec d = some x ↔ d = MessageMultiset.single (enc x) :=
  cemInstance_dec_iff decM_enc enc_of_decM d x

/-! ## Program refinement: both are well-formed Standard Programs, hence Typed Program Model types -/

theorem user_wellFormed : (programOf .user).WellFormed where
  dec_enc _ := rfl
  typed _ := rfl
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ ⟨_, _, p, rfl⟩ hs
    simp at hs
  no_read := by
    rintro _ x o _ p u v ⟨_, _, q, rfl⟩ hs
    simp at hs

theorem sm_wellFormed : (programOf .sm).WellFormed where
  dec_enc _ := rfl
  typed _ := rfl
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed _ _ _ _ _ _ _ h := h.elim
  no_read _ _ _ _ _ _ _ h := h.elim

theorem wellFormed : ∀ τ, (programOf τ).WellFormed
  | .user => user_wellFormed
  | .sm => sm_wellFormed

/-- Program refinement for this instance: both types are Typed Program Model types (executor type, clauses
1–4). -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf program_eq wellFormed

theorem kept : TypeKeptFor I (fun _ => True) :=
  StandardProgram.keptFor_of_wellFormed (fun τ _ => programOf τ) (fun τ _ => program_eq τ) (fun τ _ => wellFormed τ)

/-- The initial states of each program are those of its type. -/
theorem initAgree : ∀ τ, StandardProgram.InitAgree I τ (programOf τ)
  | .user => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.user, s0⟩).1 hd; subst h; exact ⟨s0, rfl, hi⟩
  | .sm => fun d0 s0 hd hi => by
    have h := (dec_iff d0 ⟨Ty.sm, s0⟩).1 hd; subst h; exact ⟨s0, rfl, hi⟩

theorem sm_followsGraph : (programOf .sm).FollowsGraph where
  h_graph := by
    rintro _ x e x' ⟨p, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  t_graph _ _ _ _ h := h.elim

/-! ## The initial configuration -/

def e0 : E := .initial 0
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

/-- `M₀ = {u, r}` with one channel. -/
def M0 : RawState4 Nat E D :=
  (g0.addChannelOrient .pos e0 0 1, (FinMap.single 0 (mk [.user []])).insert 1 (mk [.sm false 0]))

def creU : ExecutorIdentity Nat := .initial 0
def creR : ExecutorIdentity Nat := .initial 1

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

theorem executable_of {k : EMState Nat E D} {a : Nat} {cre : ExecutorIdentity Nat} (hd : a ∈ k.M.2.dom)
    (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

theorem updR_id (Λ : LocalView E D) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

def A (c : ExecutorIdentity Nat) : Prop := c = creU ∨ c = creR

theorem initTyped : InitTypedIn I (fun _ => True) M0 A := by
  intro a d hd hA
  rcases hA with h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (mk [.user []]) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.user, [], rfl, trivial, rfl⟩
  · have h1 : M0.2.lookup 1 = some (mk [.sm false 0]) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.sm, (false, 0), rfl, trivial, rfl⟩

/-! ## 1. `u` handles external input and writes it on `e₀⁺` -/

def ΛU0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creU (some ⟨0, 0, 0, ΛU0, 0⟩),
            issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creU 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide)
    (executable_of (cre := creU) (by decide) (by decide) rfl) (fun h => h))
    (fun _ _ _ _ _ h => by cases h)

def out : List Sig := [.tick, .ping]

/-- Intake `[compute {user out}]` (the external event), the transition's fragment, the final
    typed state. -/
def lwU : List (LocalStep E D) :=
  [.compute (mk [.user out]), .compute (mk [.user out] + sigs out),
    .write e0p (mk [.user out]) (sigs out), .compute (mk [.user []])]
def ΛU1 : LocalView E D :=
  { ΛU0 with data := mk [.user []],
             incoming := setAt ΛU0.incoming e0p.dual (ΛU0.incoming e0p.dual + sigs out) }
def tU : List (GlobalStep Nat E D) :=
  [.compute 0 (mk [.user out]), .compute 0 (mk [.user out] + sigs out),
    .write e0p (mk [.user out]) (sigs out), .compute 0 (mk [.user []])]
def k1 : EMState Nat E D := ⟨applyPath k0.M tU, k0.J ++ [⟨k0.η, creU, tU, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creU (some ⟨0, 0, 1, ΛU1, 0⟩) }

theorem committable_U : LocalExecutionAtCount ℓ 0 ΛU0 lwU (some ΛU1) :=
  ⟨⟨by simp [lwU], trivial, trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩,
    trivial, rfl⟩, fun h => by simp [lwU] at h⟩

theorem ΛU0_data : ΛU0.data = mk [.user []] := by decide

/-- `u`'s commit is a step of the user program: one external event, then the transition. -/
theorem user_translation : I.program .user ΛU0 lwU := by
  show userProgram.Translation ΛU0 lwU
  refine ⟨[], by rw [ΛU0_data]; rfl, Or.inr ⟨[.compute (mk [.user out])], { ΛU0 with data := mk [.user out] },
    out, [.external out], [.compute (mk [.user out] + sigs out), .write e0p (mk [.user out]) (sigs out)],
    [], [.compute (mk [.user []])], ?_, Or.inr ⟨by simp [out], rfl, e0p, rfl⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_U.1⟩⟩
  exact StandardProgram.Intake.external (P := userProgram) ⟨out, rfl⟩ ⟨out, rfl, rfl⟩ (.nil _ _)

theorem execU : Execution ℓ k0.M 0 tU (applyPath k0.M tU) :=
  ⟨by simp [tU], ⟨⟨mk [.user []], by decide, trivial⟩, rfl, ⟨mk [.user out], by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨mk [.user out], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creU 0 0 0 lwU) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tU) (r := some ΛU1) rfl (by decide) committable_U
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, execU⟩ ⟨creU, execU, by decide, rfl, rfl⟩ ⟨ΛU1, updR_id _, rfl⟩
    (by simp [tU, PrescribedNames, allocatedName])

/-! ## 2. `r` handles `tick` and `ping`, each on the view reached so far -/

def ΛR0 : LocalView E D := observe k1 1
def s3 : S :=
  { s2 with right := setAt s2.right creR (some ⟨1, 1, 0, ΛR0, 1⟩),
            issued := fun y => s2.issued y ∨ y = 1 }

theorem step3 : CEMStep ℓ M0 s2 (.acquire creR 1 1) s3 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide)
    (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Interaction: `u`'s signals are in the view of `r`'s new right. -/
theorem arrived : ΛR0.incoming e0n = mk [.sig .tick, .sig .ping] := by decide

theorem ΛR0_data : ΛR0.data = mk [.sm false 0] := by decide

def tk : D := mk [.sig .tick]
def pg : D := mk [.sig .ping]

def lwR : List (LocalStep E D) :=
  [.read e0n pg tk, .compute (mk [.sm true 0]), .read e0n 0 pg, .compute (mk [.sm true 1]),
    .compute (mk [.sm true 1])]
def ΛR1 : LocalView E D :=
  { ΛR0 with data := mk [.sm true 1], incoming := setAt (setAt ΛR0.incoming e0n pg) e0n 0 }
def tR : List (GlobalStep Nat E D) :=
  [.read e0p pg tk, .compute 1 (mk [.sm true 0]), .read e0p 0 pg, .compute 1 (mk [.sm true 1]),
    .compute 1 (mk [.sm true 1])]
def k2 : EMState Nat E D := ⟨applyPath k1.M tR, k1.J ++ [⟨k1.η, creR, tR, none⟩], k1.η⟩
def s4 : S := { s3 with k := k2, right := setAt s3.right creR (some ⟨1, 1, 1, ΛR1, 1⟩) }

theorem committable_R : LocalExecutionAtCount ℓ 0 ΛR0 lwR (some ΛR1) :=
  ⟨⟨by simp [lwR], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwR] at h⟩

/-- `r`'s commit is a step of the state machine: two handled channel events, each on the
    view after the earlier read, and the final typed state. -/
theorem sm_translation : I.program .sm ΛR0 lwR := by
  show smProgram.Translation ΛR0 lwR
  refine ⟨(false, 0), by rw [ΛR0_data]; rfl, Or.inr ⟨lwR.take 4,
    { ΛR0 with data := mk [.sm true 1], incoming := setAt (setAt ΛR0.incoming e0n pg) e0n 0 },
    (true, 1), [.channel e0n tk, .channel e0n pg], [], (true, 1), [.compute (mk [.sm true 1])], ?_,
    Or.inl ⟨rfl, rfl, by simp⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R.1⟩⟩
  refine StandardProgram.Intake.channel (P := smProgram) (x1 := (true, 0)) ⟨e0n, .tick, rfl⟩ ⟨e0n, Or.inl ⟨rfl, rfl⟩⟩ ?_
  refine StandardProgram.Intake.channel (P := smProgram) (x1 := (true, 1)) ⟨e0n, .ping, rfl⟩ ⟨e0n, Or.inr ⟨rfl, rfl⟩⟩ ?_
  exact .nil _ _

theorem execR : Execution ℓ k1.M 1 tR (applyPath k1.M tR) :=
  ⟨by simp [tR], ⟨⟨by decide, by decide, mk [.sm false 0], by decide⟩, by decide,
    ⟨mk [.sm false 0] + tk, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, mk [.sm true 0], by decide⟩, by decide,
    ⟨mk [.sm true 0] + pg, by decide, trivial⟩, rfl,
    ⟨mk [.sm true 1], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step4 : CEMStep ℓ M0 s3 (.commit creR 1 1 0 lwR) s4 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR) (r := some ΛR1) rfl (by decide) committable_R
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, execR⟩ ⟨creR, execR, by decide, rfl, rfl⟩
    ⟨ΛR1, updR_id _, rfl⟩ (by simp [tR, PrescribedNames, allocatedName])

/-! ## The run conforms -/

def CS (s s' : S) : Prop := ∃ l, ConformingCEMStep I M0 A (fun _ => True) s l s'

theorem cs_other {s s' : S} {l : Label Nat Nat Nat E D} (h : CEMStep ℓ M0 s l s')
    (hl : ∀ cre w x n lw, l ≠ .commit cre w x n lw) : CS s s' :=
  ⟨l, h, fun cre w x n lw he => absurd he (hl cre w x n lw)⟩

/-- A commit of a conforming executor: its program step, and no spawn. -/
theorem cs_commit {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep E D)}
    {r0 : Right Nat Nat E D} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s')
    (hR : s.right cre = some r0) {τ : Ty} {st : St τ} (hd : I.dec r0.view.data = some ⟨τ, st⟩)
    (hB : I.program τ r0.view lw) : CS s s' := by
  refine ⟨_, h, fun cre' w' x' n' lw' he => ?_⟩
  injection he with h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  refine ⟨fun _ r hr => by rw [hR] at hr; cases hr; exact ⟨τ, st, hd, hB⟩, ?_⟩
  intro _ _ _ _ v e σ hm
  obtain ⟨τ', s0, h1, h2⟩ := programs.childrenTyped τ _ lw v e σ hB (List.mem_of_getElem? hm)
  exact ⟨τ', s0, h1, trivial, h2⟩

theorem runCS : StateMachine.Steps ⟨CS⟩ s0 s4 :=
  .step (cs_other step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_commit step2 rfl (τ := .user) (st := []) (by rw [ΛU0_data]; rfl) user_translation) <|
  .step (cs_other step3 (fun _ _ _ _ _ h => by cases h)) <|
  .single (cs_commit step4 rfl (τ := .sm) (st := (false, 0)) (by rw [ΛR0_data]; rfl) sm_translation)

/-! ## The results on the run -/

/-- Type stability on the run. -/
theorem typed_run : ∀ b c d, (identities M0 k2.J).executor b = some c → A c → k2.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k2.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 kept initTyped runCS

theorem r_final_data : (identities M0 k2.J).executor 1 = some creR ∧ k2.M.2.lookup 1 = some (mk [.sm true 1]) ∧
    creationData M0 k2.J creR = some (mk [.sm false 0]) := by decide

/-- `r` ends in `(true, 1)`: both signals were handled. -/
theorem r_final_decoded : (programOf .sm).dec (mk [.sm true 1]) = some (true, 1) := rfl

/-- Program transition integrity and program invariant preservation over the run's history
    (`history_expansion_cem`): `r`'s state is reached from its initial state by a chain of handler and
    transition edges, and keeps its type. -/
theorem r_history : ∃ x0 x, (programOf .sm).dec (mk [.sm false 0]) = some x0 ∧ (programOf .sm).Init x0 ∧
    (programOf .sm).dec (mk [.sm true 1]) = some x ∧ (programOf .sm).Expansion x0 x ∧
    typeOf I (mk [.sm true 1]) = some .sm :=
  StandardProgram.history_expansion_cem valid_M0 (program_eq .sm) sm_wellFormed (initAgree .sm) initTyped (hmapG runCS)
    1 creR _ _ r_final_data.1 (Or.inr rfl) r_final_data.2.1 r_final_data.2.2 rfl
where
  hmapG : ∀ {s1 s2 : S}, StateMachine.Steps ⟨CS⟩ s1 s2 →
      StateMachine.Steps ⟨fun s s' => ∃ l, ConformingCEMStep I M0 A (fun _ => True) s l s'⟩ s1 s2 :=
    fun h => h

/-- The run as a Distributed Execution Model run conforming for `A` (every Concrete Execution Model step is
a Distributed Execution Model step). -/
theorem runG : StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A (fun _ => True) s l s'⟩ s0 s4 := by
  have hmap : ∀ s1 s2 : S, StateMachine.Steps ⟨CS⟩ s1 s2 →
      StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A (fun _ => True) s l s'⟩ s1 s2 := by
    intro s1 s2 h
    induction h with
    | refl => exact .refl _
    | step hst _ ih => obtain ⟨l, h1, h2⟩ := hst; exact .step ⟨l, h1.toDEMStep, h2⟩ ih
  exact hmap _ _ runCS

/-- Program transition integrity over the run (graph conformance, `history_follows_graph`): `r`'s control
    part went from `false` to `true` along handler and transition edges of the intended graph. -/
theorem r_graph : ReflTransGen (fun a b => (programOf .sm).Rh a b ∨ (programOf .sm).Rt a b) false true := by
  obtain ⟨x0, x, h0, _, hx, hs⟩ := StandardProgram.history_follows_graph valid_M0 (program_eq .sm) sm_wellFormed (initAgree .sm) sm_followsGraph
    initTyped runG r_final_data.1 (Or.inr rfl) r_final_data.2.1 r_final_data.2.2 rfl
  have e0 : x0 = (false, 0) := (Option.some.inj h0).symm
  have e1 : x = (true, 1) := (Option.some.inj hx).symm
  subst e0 e1
  exact hs

/-- Program invariant preservation over the run (invariant preservation, `history_preserves_invariant`): the
counter stays within its bound. -/
theorem r_inv : ∃ x, (programOf .sm).dec (mk [.sm true 1]) = some x ∧ x.2 ≤ 3 := by
  refine StandardProgram.history_preserves_invariant valid_M0 (program_eq .sm) sm_wellFormed (initAgree .sm) (fun x : Bool × Nat => x.2 ≤ 3)
    ?_ ?_ (fun _ _ _ _ h => h.elim) initTyped runG r_final_data.1 (Or.inr rfl) r_final_data.2.1
    r_final_data.2.2 rfl
  · rintro x rfl; decide
  · rintro _ x e x' ⟨p, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ h
    · exact h
    · show (if x.2 < 3 then x.2 + 1 else x.2) ≤ 3
      split <;> omega

/-- Event handling on `r`'s commit (`translation_read_handled`): each of its reads takes in an admitted,
    handled channel event. -/
theorem r_reads {p : Endpoint E} {u m : D} (hr : LocalStep.read p u m ∈ lwR) :
    ∃ (Λ' : LocalView E D) (x x' : (programOf .sm).X), (programOf .sm).Admit Λ' x (.channel p m) ∧
      (programOf .sm).H Λ' x (.channel p m) x' :=
  StandardProgram.translation_read_handled (Λ := ΛR0) sm_wellFormed ((congrFun (congrFun (program_eq .sm) ΛR0) lwR) ▸ sm_translation) hr

end Entelia.Core.Runs.ProgramRun
