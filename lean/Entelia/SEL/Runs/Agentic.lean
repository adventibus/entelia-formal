/-
  Entelia-SEL — Realization run the agentic runs (`spec/sel.md`: the acceptance runs)

  The pure Agent witness (the pure standard Agent, the Agent contract with caller discipline,
  `AgentWitness`) calling a Model Provider and a native Tool, both instances of the generic Tool witness
  (the Tool contract, `ToolWitness`), under program-managed keys, with a Worker replacement.

  A Concrete Execution Model instance with three types, all Standard Programs:
  * the Agent: work state `h ∈ ℕ` (its phase); `𝓕_A(h, ι, h', outs) ⟺ h' = h + 1 ∧ outs = []`
    (it writes nothing itself: every request goes through the program-managed keys of its
    further outputs, `HarnessCallFree`); its further outputs ask, at phase `0`, an inference
    `5` from the model and the call `3` from the native Tool, and at phase `1` a second
    inference on the sum of the two results it has just read; no task is accepted; RegistryRef
    `Self`;
  * the Model Provider: `𝓕_M(s, q, s', r) ⟺ s' = s + 1 ∧ r = q + 1`, non-repeatable;
  * the native Tool: `𝓕_N(s, q, s', r) ⟺ s' = s ∧ r = 2·q`, read-only.
  Agent states hold multisets (committed pending inputs); a multiset is encoded as the chain
  of its elements sorted by an injective serialization of messages into `List ℕ`, so the
  encoding is canonical (a witness choice of this run, not an SEL concept).

  The initial configuration (a configuration provisioning reaches; the bootstrap run shows provisioning by
  configuration, and the resolution runs shows a binding through a registry): the Agent `a` (`0`), the Model
  Provider `m` (`1`) and the native Tool `n` (`2`), with channels `e₀` (`a` holds `e₀⁺`, `m`
  holds `e₀⁻`) and `e₁` (`a` holds `e₁⁺`, `n` holds `e₁⁻`). The run (26 Concrete Execution Model transitions):
  1–5. `a` takes the `𝓕_A` step of phase `0` (queueing the two requests), then issues
     `call(0, 5)` to `m` and `call(1, 3)` to `n` under keys `0` and `1`, and releases;
  6–9. `m` reads the call, records `intent(5)`, completes it (`done(5, 6)`) and replies
     `ok(0, 6)`;
  10–13. `n` reads its call, records `intent(3)`, completes it and replies `ok(1, 6)`;
  14–15. `a` reads both replies and takes the `𝓕_A` step of phase `1`, queueing the inference
     `6 + 6 = 12`;
  16. its Worker fails: the right is revoked, the request stays queued in committed data;
  17–19. a new Worker issues `call(2, 12)` under the next key `2`, and releases;
  20–23. `m` answers `ok(2, 13)`;
  24–26. `a` reads it and takes the final `𝓕_A` step (phase `3`).

  Computed on the run: `keys_issued`, `results_read`, `queued_across_failure`,
  `second_inference_on_results`, `final_phase`. Applications of the general theorems: program refinement
  (`programs`), type stability across the revoke (`typed_run`), the Agent contract on the Agent's
  retained history at every prefix (`agent_satisfies_contract_throughout`), caller discipline for the run's
  Agent (`agent_calls_keyed`: keys distinct on a channel), and the Tool contract for both Tools
  (`model_satisfies_contract_throughout`, `tool_satisfies_contract_throughout`). Purity (the pure standard
  Agent Pu1) is a property of programs (correspondence with Lean): `agent_pure` applies the witness's
  `no_external_input`, and `impure_agent_not_pure` shows a program that takes in external input failing it.
-/

import Entelia.SEL.Witness.Agent
import Entelia.SEL.Runs.Support

namespace Entelia.SEL.Runs.Agentic

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.SEL Entelia.SEL.Witness

deriving instance DecidableEq for Entelia.SEL.Tool.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.ToolState

abbrev E := ChannelName Nat Nat
abbrev TS := ToolState Nat E Nat Nat Nat

/-! ## Prefix codes into `List ℕ` -/

/-- A prefix code: a serialization no image of which is a proper prefix of another. -/
structure Code (α : Type) where
  ser : α → List Nat
  pre : ∀ a b r s, ser a ++ r = ser b ++ s → a = b ∧ r = s

def natC : Code Nat := ⟨fun n => [n], fun a b r s h => by simpa using h⟩

def prodC {α β : Type} (A : Code α) (B : Code β) : Code (α × β) where
  ser p := A.ser p.1 ++ B.ser p.2
  pre := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ r s h
    simp only [List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := A.pre _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := B.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩

def listSer {α : Type} (A : Code α) : List α → List Nat
  | [] => [0]
  | a :: l => 1 :: A.ser a ++ listSer A l

theorem listSer_pre {α : Type} (A : Code α) : ∀ (a b : List α) (r s : List Nat),
    listSer A a ++ r = listSer A b ++ s → a = b ∧ r = s
  | [], [], r, s, h => by simpa [listSer] using h
  | [], _ :: _, _, _, h => by simp [listSer] at h
  | _ :: _, [], _, _, h => by simp [listSer] at h
  | x :: a, y :: b, r, s, h => by
    simp only [listSer, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := A.pre _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := listSer_pre A a b r s h1
    exact ⟨rfl, rfl⟩

def listC {α : Type} (A : Code α) : Code (List α) := ⟨listSer A, listSer_pre A⟩

def mapC {α β : Type} (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a) (B : Code β) : Code α where
  ser a := B.ser (f a)
  pre a b r s h := by
    obtain ⟨h1, h2⟩ := B.pre _ _ _ _ h
    exact ⟨by rw [← hgf a, h1, hgf], h2⟩

def signC : Code Sign where
  ser
    | .pos => [0]
    | .neg => [1]
  pre a b r s h := by cases a <;> cases b <;> simp_all

def chanC : Code E where
  ser
    | .initial e => [0, e]
    | .allocated x n i => [1, x, n, i]
  pre a b r s h := by cases a <;> cases b <;> simp_all

def epC : Code (Endpoint E) :=
  mapC (fun p => (p.channel, p.sign)) (fun q => ⟨q.1, q.2⟩) (fun _ => rfl) (prodC chanC signC)

def refC : Code (RegistryRef E) where
  ser
    | .self => [0]
    | .endpoint e => 1 :: epC.ser e
    | .pending e => 2 :: epC.ser e
  pre a b r s h := by
    cases a <;> cases b <;> simp only [List.cons_append, List.cons.injEq, List.nil_append, true_and] at h <;>
      first
      | (exact ⟨rfl, h⟩)
      | (obtain ⟨rfl, rfl⟩ := epC.pre _ _ _ _ h; exact ⟨rfl, rfl⟩)
      | (simp at h)

def entryC : Code (Tool.Entry Nat Nat) where
  ser
    | .intent q => [0, q]
    | .done q r => [1, q, r]
  pre a b r s h := by cases a <;> cases b <;> simp_all

def tsC : Code TS :=
  mapC (fun x => (x.state, x.record, x.queue)) (fun y => ⟨y.1, y.2.1, y.2.2⟩) (fun _ => rfl)
    (prodC natC (prodC (listC (prodC epC (prodC natC entryC))) (listC (prodC epC (prodC natC natC)))))

def tasksC : Code (List (Endpoint E × Nat)) := listC (prodC epC natC)

/-! ## Messages -/

/-- Messages: Agent states (pending inputs and reads as chains of endpoints and sorted bags),
    the two Tools' states, calls and replies. -/
inductive Msg where
  | ag (hw : Nat) (pend : Msg) (fresh : Msg) (tasks : List (Endpoint E × Nat)) (ref : RegistryRef E)
      (outbox : List (Endpoint E × Nat)) (nextKey : Nat)
  | pnil
  | pcons (p : Endpoint E) (bag : Msg) (rest : Msg)
  | bnil
  | bcons (μ : Msg) (rest : Msg)
  | model (x : TS)
  | tool (x : TS)
  | call (κ q : Nat)
  | ok (κ r : Nat)
  | unc (κ : Nat)
  deriving DecidableEq

def ser : Msg → List Nat
  | .ag hw pend fresh tasks ref out nk =>
      [0, hw] ++ ser pend ++ ser fresh ++ tasksC.ser tasks ++ refC.ser ref ++ tasksC.ser out ++ [nk]
  | .pnil => [1]
  | .pcons p bag rest => 2 :: epC.ser p ++ ser bag ++ ser rest
  | .bnil => [3]
  | .bcons μ rest => 4 :: ser μ ++ ser rest
  | .model x => 5 :: tsC.ser x
  | .tool x => 6 :: tsC.ser x
  | .call κ q => [7, κ, q]
  | .ok κ r => [8, κ, r]
  | .unc κ => [9, κ]

theorem ser_pre : ∀ (a b : Msg) (r s : List Nat), ser a ++ r = ser b ++ s → a = b ∧ r = s := by
  intro a
  induction a with
  | ag hw pend fresh tasks ref out nk ihp ihf =>
    intro b r s h
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, rfl, h1⟩ := h
    obtain ⟨rfl, h2⟩ := ihp _ _ _ h1
    obtain ⟨rfl, h3⟩ := ihf _ _ _ h2
    obtain ⟨rfl, h4⟩ := tasksC.pre _ _ _ _ h3
    obtain ⟨rfl, h5⟩ := refC.pre _ _ _ _ h4
    obtain ⟨rfl, h6⟩ := tasksC.pre _ _ _ _ h5
    simp only [List.cons.injEq] at h6
    obtain ⟨rfl, rfl⟩ := h6
    exact ⟨rfl, rfl⟩
  | pnil =>
    intro b r s h
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      first | (simp at h; done) | exact ⟨rfl, h.2⟩
  | pcons p bag rest ihb ihr =>
    intro b r s h
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h1⟩ := h
    obtain ⟨rfl, h2⟩ := epC.pre _ _ _ _ h1
    obtain ⟨rfl, h3⟩ := ihb _ _ _ h2
    obtain ⟨rfl, rfl⟩ := ihr _ _ _ h3
    exact ⟨rfl, rfl⟩
  | bnil =>
    intro b r s h
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      first | (simp at h; done) | exact ⟨rfl, h.2⟩
  | bcons μ rest ihm ihr =>
    intro b r s h
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h1⟩ := h
    obtain ⟨rfl, h2⟩ := ihm _ _ _ h1
    obtain ⟨rfl, rfl⟩ := ihr _ _ _ h2
    exact ⟨rfl, rfl⟩
  | model x =>
    intro b r s h
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h1⟩ := h
    obtain ⟨rfl, rfl⟩ := tsC.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | tool x =>
    intro b r s h
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h1⟩ := h
    obtain ⟨rfl, rfl⟩ := tsC.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | call κ q =>
    intro b r s h
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      first | (simp at h; done) | (obtain ⟨-, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
  | ok κ r' =>
    intro b r s h
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      first | (simp at h; done) | (obtain ⟨-, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
  | unc κ =>
    intro b r s h
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      first | (simp at h; done) | (obtain ⟨-, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)

theorem ser_inj {a b : Msg} (h : ser a = ser b) : a = b :=
  (ser_pre a b [] [] (by simpa using h)).1

/-! ## Canonical bags -/

/-- The lexicographic order on `List ℕ` (proved here without choice). -/
def lex : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => if a < b then true else if a = b then lex l m else false

theorem lex_total : ∀ (a b : List Nat), lex a b = true ∨ lex b a = true
  | [], _ => .inl rfl
  | _ :: _, [] => .inr rfl
  | a :: l, b :: m => by
    simp only [lex]
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · exact .inl (by simp [h])
    · simp only [Nat.lt_irrefl, ite_false, ite_true]; exact lex_total l m
    · exact .inr (by simp [h])

theorem lex_trans : ∀ (a b c : List Nat), lex a b = true → lex b c = true → lex a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lex] at h
  | _ :: _, _ :: _, [], _, h => by simp [lex] at h
  | x :: l, y :: m, z :: n, h1, h2 => by
    simp only [lex] at h1 h2 ⊢
    by_cases hxy : x < y
    · by_cases hyz : y < z
      · simp [Nat.lt_trans hxy hyz]
      · by_cases e : y = z
        · subst e; simp [hxy]
        · simp [hyz, e] at h2
    · by_cases e1 : x = y
      · subst e1
        simp only [hxy, ite_false, ite_true] at h1
        by_cases hyz : x < z
        · simp [hyz]
        · by_cases e2 : x = z
          · subst e2; simp only [hyz, ite_false, ite_true] at h2 ⊢; exact lex_trans l m n h1 h2
          · simp [hyz, e2] at h2
      · simp [hxy, e1] at h1

theorem lex_antisymm : ∀ (a b : List Nat), lex a b = true → lex b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [lex] at h
  | _ :: _, [], h, _ => by simp [lex] at h
  | x :: l, y :: m, h1, h2 => by
    simp only [lex] at h1 h2
    rcases Nat.lt_trichotomy x y with h | rfl | h
    · have : ¬ y < x := Nat.lt_asymm h
      have e : y ≠ x := fun e => Nat.lt_irrefl x (e ▸ h)
      simp [this, e] at h2
    · simp only [Nat.lt_irrefl, ite_false, ite_true] at h1 h2; rw [lex_antisymm l m h1 h2]
    · have : ¬ x < y := Nat.lt_asymm h
      have e : x ≠ y := fun e => Nat.lt_irrefl y (e ▸ h)
      simp [this, e] at h1

/-- The order of messages: by their serializations, lexicographically. -/
def le (a b : Msg) : Bool := lex (ser a) (ser b)

theorem le_trans' {a b c : Msg} (h1 : le a b) (h2 : le b c) : le a c := lex_trans _ _ _ h1 h2

theorem le_total' (a b : Msg) : le a b || le b a := by
  rcases lex_total (ser a) (ser b) with h | h <;> simp [le, h]

theorem le_antisymm' {a b : Msg} (h1 : le a b) (h2 : le b a) : a = b := ser_inj (lex_antisymm _ _ h1 h2)

def ins (a : Msg) : List Msg → List Msg
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: ins a l

def isort : List Msg → List Msg
  | [] => []
  | a :: l => ins a (isort l)

theorem ins_perm (a : Msg) : ∀ l, (ins a l).Perm (a :: l)
  | [] => .refl _
  | b :: l => by
    unfold ins
    split
    · exact .refl _
    · exact ((ins_perm a l).cons b).trans (.swap a b l)

theorem isort_perm : ∀ l, (isort l).Perm l
  | [] => .refl _
  | a :: l => (ins_perm a (isort l)).trans ((isort_perm l).cons a)

theorem ins_pairwise (a : Msg) : ∀ l, l.Pairwise (fun x y => le x y = true) → (ins a l).Pairwise (fun x y => le x y = true)
  | [] , _ => by simp [ins]
  | b :: l, h => by
    unfold ins
    split
    · rename_i hab
      refine List.Pairwise.cons ?_ h
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hab
      · exact le_trans' hab (List.rel_of_pairwise_cons h hc)
    · rename_i hab
      refine List.Pairwise.cons ?_ (ins_pairwise a l h.of_cons)
      intro c hc
      rcases List.mem_cons.1 ((ins_perm a l).subset hc) with rfl | hc
      · have := le_total' b c
        simp only [Bool.or_eq_true] at this
        rcases this with h' | h'
        · exact h'
        · exact absurd h' (by simpa using hab)
      · exact List.rel_of_pairwise_cons h hc

theorem isort_pairwise : ∀ l, (isort l).Pairwise (fun x y => le x y = true)
  | [] => .nil
  | a :: l => ins_pairwise a _ (isort_pairwise l)

theorem isort_eq_of_perm {l1 l2 : List Msg} (h : l1.Perm l2) : isort l1 = isort l2 :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm' h1 h2) (isort_pairwise l1) (isort_pairwise l2)
    ((isort_perm l1).trans (h.trans (isort_perm l2).symm))

abbrev D := MessageMultiset Msg

def chain : List Msg → Msg
  | [] => .bnil
  | μ :: r => .bcons μ (chain r)

def unchain : Msg → Option (List Msg)
  | .bnil => some []
  | .bcons μ r => (unchain r).map (μ :: ·)
  | _ => none

theorem unchain_chain : ∀ l, unchain (chain l) = some l
  | [] => rfl
  | μ :: r => by simp [chain, unchain, unchain_chain r]

/-- A bag as a message: its elements in the canonical order. -/
def encBag (d : D) : Msg := Quotient.lift (fun l => chain (isort l)) (fun _ _ h => by rw [isort_eq_of_perm h]) d

def decBag (m : Msg) : Option D := (unchain m).map MessageMultiset.mk

theorem decBag_encBag (d : D) : decBag (encBag d) = some d := by
  induction d using Quotient.ind with
  | _ l =>
    show (unchain (chain (isort l))).map MessageMultiset.mk = some (Quotient.mk _ l)
    rw [unchain_chain]
    exact congrArg some (Quotient.sound (isort_perm l))

def encP : List (Endpoint E × D) → Msg
  | [] => .pnil
  | (p, d) :: r => .pcons p (encBag d) (encP r)

def decP : Msg → Option (List (Endpoint E × D))
  | .pnil => some []
  | .pcons p b r => match decBag b, decP r with
    | some d, some l => some ((p, d) :: l)
    | _, _ => none
  | _ => none

theorem decP_encP : ∀ l, decP (encP l) = some l
  | [] => rfl
  | (p, d) :: r => by simp [encP, decP, decBag_encBag, decP_encP r]

abbrev AS := AgentState E Msg Nat Nat Nat

def encAgMsg (x : AS) : Msg :=
  .ag x.hw (encP x.pendingInputs) (encP x.fresh) x.tasks x.registryRef x.outbox x.nextKey

def decAgMsg : Msg → Option AS
  | .ag hw p f t r o n => match decP p, decP f with
    | some pp, some ff => some ⟨hw, pp, ff, t, r, o, n⟩
    | _, _ => none
  | _ => none

theorem decAgMsg_enc (x : AS) : decAgMsg (encAgMsg x) = some x := by
  simp only [encAgMsg, decAgMsg, decP_encP]

abbrev S := DEMState Nat Nat Nat E D

def sg (μ : Msg) : D := MessageMultiset.single μ

def agEnc (x : AS) : D := sg (encAgMsg x)

def agDec (d : D) : Option AS :=
  match MessageMultiset.theOnly d with
  | some m => decAgMsg m
  | none => none

theorem agDec_enc (x : AS) : agDec (agEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (encAgMsg x)) with
    | some m => decAgMsg m
    | none => none) = _
  rw [MessageMultiset.theOnly_single]
  exact decAgMsg_enc x

def modelEnc (x : TS) : D := sg (.model x)
def modelDec (d : D) : Option TS :=
  match MessageMultiset.theOnly d with
  | some (.model x) => some x
  | _ => none

def toolEnc (x : TS) : D := sg (.tool x)
def toolDec (d : D) : Option TS :=
  match MessageMultiset.theOnly d with
  | some (.tool x) => some x
  | _ => none

theorem modelDec_enc (x : TS) : modelDec (modelEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.model x)) with
    | some (.model x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

theorem toolDec_enc (x : TS) : toolDec (toolEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.tool x)) with
    | some (.tool x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

/-! ## Types and the instance -/

inductive Ty where
  | ag
  | model
  | tool
  deriving DecidableEq

def St : Ty → Type
  | .ag => AS
  | .model => TS
  | .tool => TS

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .model x => some ⟨.model, x⟩
  | .tool x => some ⟨.tool, x⟩
  | m => (decAgMsg m).map fun x => ⟨.ag, x⟩

def Init : (τ : Ty) → St τ → Prop
  | .ag, x => x.fresh = [] ∧ x.tasks = []
  | .model, x => x.record = [] ∧ x.queue = []
  | .tool, x => x.record = [] ∧ x.queue = []

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## The witnesses -/

def e0 : E := .initial 0
def e1 : E := .initial 1
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩

/-- The call protocol: `call(κ, q)`, `reply(κ, ok(r))` and `reply(κ, uncertain)`. -/
def protocol : Call.Protocol Msg Nat Nat Nat where
  call
    | .call κ q => some (κ, q)
    | _ => none
  reply
    | .ok κ r => some (κ, .ok r)
    | .unc κ => some (κ, .uncertain)
    | _ => none

/-- The result an `ok` reply read through `p` carries (`0` if none). -/
def resultOn (p : Endpoint E) (l : List (Endpoint E × D)) : Nat :=
  match l.find? (fun t => decide (t.1 = p)) with
  | some (_, d) => match MessageMultiset.theOnly d with
    | some (.ok _ r) => r
    | _ => 0
  | none => 0

/-- The requests of the harness's further outputs: at phase `0`, the inference `5` and the
    native call `3`; at phase `1`, an inference on the sum of the results just read. -/
def plan : Nat → List (Endpoint E × D) → List (Endpoint E × Nat)
  | 0, _ => [(e0p, 5), (e1p, 3)]
  | 1, fresh => [(e0p, resultOn e0p fresh + resultOn e1p fresh)]
  | _, _ => []

/-- The pure Agent: `𝓕_A(h, ι, h', outs) ⟺ h' = h + 1 ∧ outs = []`, requests from `plan`,
    no task accepted, no environment message. -/
def WA : AgentWitness E Msg Nat Nat Nat Nat where
  F h _ h' outs := h' = h + 1 ∧ outs = []
  further h ι _ trq := trq = ([], plan h ι.1)
  keyOf n := n
  callMsg κ q := .call κ q
  π := ⟨fun _ => none, fun _ => False, fun _ => none⟩
  protocol := protocol
  accepts _ _ _ := False
  enc := agEnc
  decode := agDec

/-- The Model Provider: `𝓕_M(s, q, s', r) ⟺ s' = s + 1 ∧ r = q + 1`, non-repeatable. -/
def WM : ToolWitness E Msg Nat Nat Nat Nat where
  F s q s' r := s' = s + 1 ∧ r = q + 1
  effectClass := .nonRepeatable
  protocol := protocol
  accepts _ _ _ := True
  okMessage := .ok
  uncertainMessage := .unc
  enc := modelEnc
  decode := modelDec

/-- The native Tool: `𝓕_N(s, q, s', r) ⟺ s' = s ∧ r = 2·q`, read-only. -/
def WN : ToolWitness E Msg Nat Nat Nat Nat where
  F s q s' r := s' = s ∧ r = 2 * q
  effectClass := .readOnly
  protocol := protocol
  accepts _ _ _ := True
  okMessage := .ok
  uncertainMessage := .unc
  enc := toolEnc
  decode := toolDec

theorem replies : WM.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩
theorem repliesN : WN.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .ag => WA.agentProgram I0 Ty.ag
  | .model => (WM.program I0 Ty.model).Translation
  | .tool => (WN.program I0 Ty.tool).Translation

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

theorem typeOf_ag (x : AS) : typeOf I (agEnc x) = some .ag := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (encAgMsg x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  show ((decAgMsg (encAgMsg x)).map fun x => (⟨.ag, x⟩ : Σ τ : Ty, St τ)).map Sigma.fst = _
  rw [decAgMsg_enc]; rfl

theorem typeOf_model (x : TS) : typeOf I (modelEnc x) = some .model := rfl
theorem typeOf_tool (x : TS) : typeOf I (toolEnc x) = some .tool := rfl

theorem agWellFormed : (WA.program I Ty.ag).WellFormed :=
  AgentWitness.wellFormed agDec_enc typeOf_ag (fun _ _ _ _ _ h => h)

theorem modelWellFormed : (WM.program I Ty.model).WellFormed :=
  ToolWitness.wellFormed modelDec_enc typeOf_model (fun _ _ _ _ _ h => h)

theorem toolWellFormed : (WN.program I Ty.tool).WellFormed :=
  ToolWitness.wellFormed toolDec_enc typeOf_tool (fun _ _ _ _ _ h => h)

theorem ag_program_eq : I.program .ag = WA.agentProgram I Ty.ag := by
  funext Λ w
  show ((WA.program I0 Ty.ag).Translation Λ w ∧ WA.Cleared w) = ((WA.program I Ty.ag).Translation Λ w ∧ WA.Cleared w)
  rw [← StandardProgram.reindex_translation (P := WA.program I0 Ty.ag) (I' := I) (τ' := Ty.ag) rfl]
  rfl

theorem model_program_eq : I.program .model = (WM.program I Ty.model).Translation :=
  (StandardProgram.reindex_translation (P := WM.program I0 Ty.model) (I' := I) (τ' := Ty.model) rfl).symm

theorem tool_program_eq : I.program .tool = (WN.program I Ty.tool).Translation :=
  (StandardProgram.reindex_translation (P := WN.program I0 Ty.tool) (I' := I) (τ' := Ty.tool) rfl).symm

/-- Program refinement for this instance: the Agent and both Tools are Typed Program Model types. -/
theorem programs : I.WellFormed where
  observable
    | .ag, _, _, w, h => by rw [ag_program_eq]; exact AgentWitness.agentProgram_agree_iff agWellFormed h w
    | .model, _, _, w, h => by rw [model_program_eq]; exact StandardProgram.translation_agree_iff modelWellFormed h w
    | .tool, _, _, w, h => by rw [tool_program_eq]; exact StandardProgram.translation_agree_iff toolWellFormed h w
  legal
    | .ag, _, _, hB, hw => by rw [ag_program_eq] at hB; exact AgentWitness.agentProgram_legal hB hw
    | .model, _, _, hB, hw => by rw [model_program_eq] at hB; exact StandardProgram.translation_legal hB hw
    | .tool, _, _, hB, hw => by rw [tool_program_eq] at hB; exact StandardProgram.translation_legal hB hw
  typeKept
    | .ag, _, _, _, hB, hl => by
      rw [ag_program_eq] at hB; exact AgentWitness.agentProgram_keeps_type agWellFormed hB hl
    | .model, _, _, _, hB, hl => by
      rw [model_program_eq] at hB; exact StandardProgram.translation_keeps_type modelWellFormed hB hl
    | .tool, _, _, _, hB, hl => by
      rw [tool_program_eq] at hB; exact StandardProgram.translation_keeps_type toolWellFormed hB hl
  childrenTyped
    | .ag, _, _, _, _, _, hB, hs => by
      rw [ag_program_eq] at hB; exact AgentWitness.agentProgram_spawns_typed agWellFormed hB hs
    | .model, _, _, _, _, _, hB, hs => by
      rw [model_program_eq] at hB; exact StandardProgram.translation_spawns_typed modelWellFormed hB hs
    | .tool, _, _, _, _, _, hB, hs => by
      rw [tool_program_eq] at hB; exact StandardProgram.translation_spawns_typed toolWellFormed hB hs

theorem keptFor_all : TypeKeptFor I (fun _ => True) := fun τ _ => programs.typeKept τ

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

/-- The Agent: phase `0`, nothing pending, RegistryRef `Self`. -/
def x0 : AS := ⟨0, [], [], [], .self, [], 0⟩
def m0 : TS := ⟨0, [], []⟩

def M0 : RawState4 Nat E D :=
  ((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 0 2,
    ((FinMap.single 0 (agEnc x0)).insert 1 (modelEnc m0)).insert 2 (toolEnc m0))

def creA : ExecutorIdentity Nat := .initial 0
def creM : ExecutorIdentity Nat := .initial 1
def creN : ExecutorIdentity Nat := .initial 2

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

theorem cleared_of {w : List (LocalStep E D)} {x : AS} (h : w.getLast? = some (.compute (agEnc x)))
    (hx : x.fresh = []) : WA.Cleared w := by
  intro d hd y hy
  rw [h] at hd; cases hd
  change agDec (agEnc x) = some y at hy
  rw [agDec_enc] at hy; cases hy; exact hx

theorem no_replies (tasks : List (Endpoint E × Nat)) : WA.RepliesTasked tasks [] :=
  fun _ _ h => absurd h List.not_mem_nil

theorem keeps (ref : RegistryRef E) : AgentWitness.KeepsRegistry ref [] :=
  fun _ h => absurd h List.not_mem_nil

/-! ## Messages and states along the run -/

def c05 : Msg := .call 0 5
def c13 : Msg := .call 1 3
def ok06 : Msg := .ok 0 6
def ok16 : Msg := .ok 1 6
def c212 : Msg := .call 2 12
def ok213 : Msg := .ok 2 13

def x1 : AS := { x0 with hw := 1, pendingInputs := [], fresh := [], outbox := x0.outbox ++ [(e0p, 5), (e1p, 3)] }
def x2 : AS := { x1 with fresh := [], outbox := [(e1p, 3)], nextKey := x1.nextKey + 1, pendingInputs := x1.pendingInputs ++ x1.fresh ++ [(e0p, sg c05)] }
def x3 : AS := { x2 with fresh := [], outbox := [], nextKey := x2.nextKey + 1, pendingInputs := x2.pendingInputs ++ x2.fresh ++ [(e1p, sg c13)] }
def y1 : AS := { x3 with fresh := x3.fresh ++ [(e0p, sg ok06)] }
def y2 : AS := { y1 with fresh := y1.fresh ++ [(e1p, sg ok16)] }
def x4 : AS := { y2 with hw := 2, pendingInputs := [], fresh := [], outbox := y2.outbox ++ [(e0p, 12)] }
def x5 : AS := { x4 with fresh := [], outbox := [], nextKey := x4.nextKey + 1, pendingInputs := x4.pendingInputs ++ x4.fresh ++ [(e0p, sg c212)] }
def y3 : AS := { x5 with fresh := x5.fresh ++ [(e0p, sg ok213)] }
def x6 : AS := { y3 with hw := 3, pendingInputs := [], fresh := [], outbox := y3.outbox ++ [] }

def m1 : TS := ⟨0, [], [(e0n, 0, 5)]⟩
def m2 : TS := ⟨0, [(e0n, 0, .intent 5)], []⟩
def m3 : TS := ⟨1, [(e0n, 0, .done 5 6), (e0n, 0, .intent 5)], []⟩
def m4 : TS := ⟨1, [(e0n, 0, .done 5 6), (e0n, 0, .intent 5)], [(e0n, 2, 12)]⟩
def m5 : TS := ⟨1, [(e0n, 2, .intent 12), (e0n, 0, .done 5 6), (e0n, 0, .intent 5)], []⟩
def m6 : TS := ⟨2, [(e0n, 2, .done 12 13), (e0n, 2, .intent 12), (e0n, 0, .done 5 6), (e0n, 0, .intent 5)], []⟩

def n1 : TS := ⟨0, [], [(e1n, 1, 3)]⟩
def n2 : TS := ⟨0, [(e1n, 1, .intent 3)], []⟩
def n3 : TS := ⟨0, [(e1n, 1, .done 3 6), (e1n, 1, .intent 3)], []⟩

/-! ## 1–5. The Agent's first step and two keyed calls -/

def ΛA0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creA (some ⟨0, 0, 0, ΛA0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creA 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA0_data : ΛA0.data = agEnc x0 := by decide

def lwA1 : List (LocalStep E D) := [.compute (agEnc x1)]
def ΛA1 : LocalView E D := lrun ΛA0 lwA1
def tA1 : List (GlobalStep Nat E D) := [.compute 0 (agEnc x1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tA1, k0.J ++ [⟨k0.η, creA, tA1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creA (some ⟨0, 0, 1, ΛA1, 0⟩) }

theorem committable_A1 : LocalExecutionAtCount ℓ 0 ΛA0 lwA1 (some ΛA1) :=
  ⟨⟨by simp [lwA1], trivial, rfl⟩, fun h => by simp [lwA1] at h⟩

/-- The Agent's first commit: the `𝓕_A` step of phase `0`, writing nothing and queueing the
    inference `5` and the native call `3`. -/
theorem agent_conforms_1 : WA.agentProgram I Ty.ag ΛA0 lwA1 :=
  ⟨⟨x0, by rw [ΛA0_data]; exact agDec_enc x0, Or.inr ⟨[], ΛA0, x0, [], [], x1, [.compute (agEnc x1)], .nil _ _,
    Or.inr (Or.inr (Or.inr ⟨[], [], 1, [], [], [(e0p, 5), (e1p, 3)], .refl _, ⟨rfl, rfl⟩, rfl, no_replies _,
      keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A1.1⟩⟩, cleared_of rfl rfl⟩

theorem realized_A1 : Execution ℓ k0.M 0 tA1 (applyPath k0.M tA1) :=
  ⟨by simp [tA1], ⟨⟨agEnc x0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creA 0 0 0 lwA1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA1) (r := some ΛA1) rfl (by decide) committable_A1
    ⟨⟨rfl, rfl⟩, realized_A1⟩ ⟨creA, realized_A1, by decide, rfl, rfl⟩ ⟨ΛA1, viewAfterCommit_id _, rfl⟩
    (by simp [tA1, PrescribedNames, allocatedName])

theorem ΛA1_data : ΛA1.data = agEnc x1 := rfl

def lwA2 : List (LocalStep E D) := [.compute (agEnc x2 + sg c05), .write e0p (agEnc x2) (sg c05), .compute (agEnc x2)]
def ΛA2 : LocalView E D := lrun ΛA1 lwA2
def tA2 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x2 + sg c05), .write e0p (agEnc x2) (sg c05), .compute 0 (agEnc x2)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tA2, k1.J ++ [⟨k1.η, creA, tA2, none⟩], k1.η⟩
def s3 : S := { s2 with k := k2, right := setAt s2.right creA (some ⟨0, 0, 2, ΛA2, 0⟩) }

theorem committable_A2 : LocalExecutionAtCount ℓ 1 ΛA1 lwA2 (some ΛA2) :=
  ⟨⟨by simp [lwA2], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwA2] at h⟩

/-- The Agent issues `call(0, 5)` to the model under the program-managed key `0` (stuttering). -/
theorem agent_conforms_2 : WA.agentProgram I Ty.ag ΛA1 lwA2 :=
  ⟨⟨x1, by rw [ΛA1_data]; exact agDec_enc x1, Or.inr ⟨[], ΛA1, x1, [], _, x2, [.compute (agEnc x2)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨e0p, 5, [(e1p, 3)], c05, rfl, rfl, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [AgentWitness.outSteps]⟩, rfl, _, committable_A2.1⟩⟩, cleared_of rfl rfl⟩

theorem realized_A2 : Execution ℓ k1.M 0 tA2 (applyPath k1.M tA2) :=
  ⟨by simp [tA2], ⟨⟨agEnc x1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨agEnc x2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step3 : CEMStep ℓ M0 s2 (.commit creA 0 0 1 lwA2) s3 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA2) (r := some ΛA2) rfl (by decide) committable_A2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A2⟩ ⟨creA, realized_A2, by decide, rfl, rfl⟩ ⟨ΛA2, viewAfterCommit_id _, rfl⟩
    (by simp [tA2, PrescribedNames, allocatedName])

theorem ΛA2_data : ΛA2.data = agEnc x2 := rfl

def lwA3 : List (LocalStep E D) := [.compute (agEnc x3 + sg c13), .write e1p (agEnc x3) (sg c13), .compute (agEnc x3)]
def ΛA3 : LocalView E D := lrun ΛA2 lwA3
def tA3 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x3 + sg c13), .write e1p (agEnc x3) (sg c13), .compute 0 (agEnc x3)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tA3, k2.J ++ [⟨k2.η, creA, tA3, none⟩], k2.η⟩
def s4 : S := { s3 with k := k3, right := setAt s3.right creA (some ⟨0, 0, 3, ΛA3, 0⟩) }

theorem committable_A3 : LocalExecutionAtCount ℓ 2 ΛA2 lwA3 (some ΛA3) :=
  ⟨⟨by simp [lwA3], trivial, ⟨(by decide : ownerOf k0.M e1p = some 0), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwA3] at h⟩

/-- The Agent issues `call(1, 3)` to the native Tool under the key `1` (stuttering). -/
theorem agent_conforms_3 : WA.agentProgram I Ty.ag ΛA2 lwA3 :=
  ⟨⟨x2, by rw [ΛA2_data]; exact agDec_enc x2, Or.inr ⟨[], ΛA2, x2, [], _, x3, [.compute (agEnc x3)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨e1p, 3, [], c13, rfl, rfl, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [AgentWitness.outSteps]⟩, rfl, _, committable_A3.1⟩⟩, cleared_of rfl rfl⟩

theorem realized_A3 : Execution ℓ k2.M 0 tA3 (applyPath k2.M tA3) :=
  ⟨by simp [tA3], ⟨⟨agEnc x2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨agEnc x3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step4 : CEMStep ℓ M0 s3 (.commit creA 0 0 2 lwA3) s4 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA3) (r := some ΛA3) rfl (by decide) committable_A3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A3⟩ ⟨creA, realized_A3, by decide, rfl, rfl⟩ ⟨ΛA3, viewAfterCommit_id _, rfl⟩
    (by simp [tA3, PrescribedNames, allocatedName])

def s5 : S := { s4 with right := setAt s4.right creA none }

theorem step5 : CEMStep ℓ M0 s4 (.release creA 0 0) s5 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 6–9. The model answers `ok(0, 6)` -/

def ΛM0 : LocalView E D := observe k3 1
def s6 : S :=
  { s5 with right := setAt s5.right creM (some ⟨1, 1, 0, ΛM0, 3⟩), issued := fun y => s5.issued y ∨ y = 1 }

theorem step6 : CEMStep ℓ M0 s5 (.acquire creM 1 1) s6 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creM) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛM0_data : ΛM0.data = modelEnc m0 := by decide

def lwM1 : List (LocalStep E D) := [.read e0n 0 (sg c05), .compute (modelEnc m1), .compute (modelEnc m2)]
def ΛM1 : LocalView E D := lrun ΛM0 lwM1
def tM1 : List (GlobalStep Nat E D) := [.read e0p 0 (sg c05), .compute 1 (modelEnc m1), .compute 1 (modelEnc m2)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tM1, k3.J ++ [⟨k3.η, creM, tM1, none⟩], k3.η⟩
def s7 : S := { s6 with k := k4, right := setAt s6.right creM (some ⟨1, 1, 1, ΛM1, 3⟩) }

theorem committable_M1 : LocalExecutionAtCount ℓ 0 ΛM0 lwM1 (some ΛM1) :=
  ⟨⟨by simp [lwM1], ⟨(by decide : ownerOf k3.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwM1] at h⟩

theorem model_conforms_1 : (WM.program I Ty.model).Translation ΛM0 lwM1 := by
  refine ⟨m0, by rw [ΛM0_data]; exact modelDec_enc m0, Or.inr ⟨lwM1.take 2, lrun ΛM0 (lwM1.take 2), m1,
    [.channel e0n (sg c05)], [], m2, [.compute (modelEnc m2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e0n, 0, 5, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_M1.1⟩⟩
  exact StandardProgram.Intake.channel (P := WM.program I Ty.model) (x1 := m1) ⟨e0n, c05, rfl⟩
    ⟨e0n, c05, rfl, Or.inr ⟨0, 5, rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_M1 : Execution ℓ k3.M 1 tM1 (applyPath k3.M tM1) :=
  ⟨by simp [tM1], ⟨⟨by decide, by decide, modelEnc m0, by decide⟩, by decide,
    ⟨modelEnc m0 + sg c05, by decide, trivial⟩, rfl, ⟨modelEnc m1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step7 : CEMStep ℓ M0 s6 (.commit creM 1 1 0 lwM1) s7 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tM1) (r := some ΛM1) rfl (by decide) committable_M1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M1⟩ ⟨creM, realized_M1, by decide, rfl, rfl⟩ ⟨ΛM1, viewAfterCommit_id _, rfl⟩
    (by simp [tM1, PrescribedNames, allocatedName])

theorem ΛM1_data : ΛM1.data = modelEnc m2 := rfl

def lwM2 : List (LocalStep E D) :=
  [.compute (modelEnc m3 + sg ok06), .write e0n (modelEnc m3) (sg ok06), .compute (modelEnc m3)]
def ΛM2 : LocalView E D := lrun ΛM1 lwM2
def tM2 : List (GlobalStep Nat E D) :=
  [.compute 1 (modelEnc m3 + sg ok06), .write e0n (modelEnc m3) (sg ok06), .compute 1 (modelEnc m3)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tM2, k4.J ++ [⟨k4.η, creM, tM2, none⟩], k4.η⟩
def s8 : S := { s7 with k := k5, right := setAt s7.right creM (some ⟨1, 1, 2, ΛM2, 3⟩) }

theorem committable_M2 : LocalExecutionAtCount ℓ 1 ΛM1 lwM2 (some ΛM2) :=
  ⟨⟨by simp [lwM2], trivial, ⟨(by decide : ownerOf k3.M e0n = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwM2] at h⟩

theorem model_conforms_2 : (WM.program I Ty.model).Translation ΛM1 lwM2 :=
  ⟨m2, by rw [ΛM1_data]; exact modelDec_enc m2, Or.inr ⟨[], ΛM1, m2, [], _, m3, [.compute (modelEnc m3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 0, 5, 1, 6, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_M2.1⟩⟩

theorem realized_M2 : Execution ℓ k4.M 1 tM2 (applyPath k4.M tM2) :=
  ⟨by simp [tM2], ⟨⟨modelEnc m2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨modelEnc m3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creM 1 1 1 lwM2) s8 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tM2) (r := some ΛM2) rfl (by decide) committable_M2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M2⟩ ⟨creM, realized_M2, by decide, rfl, rfl⟩ ⟨ΛM2, viewAfterCommit_id _, rfl⟩
    (by simp [tM2, PrescribedNames, allocatedName])

def s9 : S := { s8 with right := setAt s8.right creM none }

theorem step9 : CEMStep ℓ M0 s8 (.release creM 1 1) s9 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 10–13. The native Tool answers `ok(1, 6)` -/

def ΛN0 : LocalView E D := observe k5 2
def s10 : S :=
  { s9 with right := setAt s9.right creN (some ⟨2, 2, 0, ΛN0, 5⟩), issued := fun y => s9.issued y ∨ y = 2 }

theorem step10 : CEMStep ℓ M0 s9 (.acquire creN 2 2) s10 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creN) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛN0_data : ΛN0.data = toolEnc m0 := by decide

def lwN1 : List (LocalStep E D) := [.read e1n 0 (sg c13), .compute (toolEnc n1), .compute (toolEnc n2)]
def ΛN1 : LocalView E D := lrun ΛN0 lwN1
def tN1 : List (GlobalStep Nat E D) := [.read e1p 0 (sg c13), .compute 2 (toolEnc n1), .compute 2 (toolEnc n2)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tN1, k5.J ++ [⟨k5.η, creN, tN1, none⟩], k5.η⟩
def s11 : S := { s10 with k := k6, right := setAt s10.right creN (some ⟨2, 2, 1, ΛN1, 5⟩) }

theorem committable_N1 : LocalExecutionAtCount ℓ 0 ΛN0 lwN1 (some ΛN1) :=
  ⟨⟨by simp [lwN1], ⟨(by decide : ownerOf k5.M e1n = some 2), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwN1] at h⟩

theorem tool_conforms_1 : (WN.program I Ty.tool).Translation ΛN0 lwN1 := by
  refine ⟨m0, by rw [ΛN0_data]; exact toolDec_enc m0, Or.inr ⟨lwN1.take 2, lrun ΛN0 (lwN1.take 2), n1,
    [.channel e1n (sg c13)], [], n2, [.compute (toolEnc n2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e1n, 1, 3, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_N1.1⟩⟩
  exact StandardProgram.Intake.channel (P := WN.program I Ty.tool) (x1 := n1) ⟨e1n, c13, rfl⟩
    ⟨e1n, c13, rfl, Or.inr ⟨1, 3, rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_N1 : Execution ℓ k5.M 2 tN1 (applyPath k5.M tN1) :=
  ⟨by simp [tN1], ⟨⟨by decide, by decide, toolEnc m0, by decide⟩, by decide,
    ⟨toolEnc m0 + sg c13, by decide, trivial⟩, rfl, ⟨toolEnc n1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step11 : CEMStep ℓ M0 s10 (.commit creN 2 2 0 lwN1) s11 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tN1) (r := some ΛN1) rfl (by decide) committable_N1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_N1⟩ ⟨creN, realized_N1, by decide, rfl, rfl⟩ ⟨ΛN1, viewAfterCommit_id _, rfl⟩
    (by simp [tN1, PrescribedNames, allocatedName])

theorem ΛN1_data : ΛN1.data = toolEnc n2 := rfl

def lwN2 : List (LocalStep E D) :=
  [.compute (toolEnc n3 + sg ok16), .write e1n (toolEnc n3) (sg ok16), .compute (toolEnc n3)]
def ΛN2 : LocalView E D := lrun ΛN1 lwN2
def tN2 : List (GlobalStep Nat E D) :=
  [.compute 2 (toolEnc n3 + sg ok16), .write e1n (toolEnc n3) (sg ok16), .compute 2 (toolEnc n3)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tN2, k6.J ++ [⟨k6.η, creN, tN2, none⟩], k6.η⟩
def s12 : S := { s11 with k := k7, right := setAt s11.right creN (some ⟨2, 2, 2, ΛN2, 5⟩) }

theorem committable_N2 : LocalExecutionAtCount ℓ 1 ΛN1 lwN2 (some ΛN2) :=
  ⟨⟨by simp [lwN2], trivial, ⟨(by decide : ownerOf k5.M e1n = some 2), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwN2] at h⟩

theorem tool_conforms_2 : (WN.program I Ty.tool).Translation ΛN1 lwN2 :=
  ⟨n2, by rw [ΛN1_data]; exact toolDec_enc n2, Or.inr ⟨[], ΛN1, n2, [], _, n3, [.compute (toolEnc n3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e1n, 1, 3, 0, 6, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_N2.1⟩⟩

theorem realized_N2 : Execution ℓ k6.M 2 tN2 (applyPath k6.M tN2) :=
  ⟨by simp [tN2], ⟨⟨toolEnc n2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨toolEnc n3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step12 : CEMStep ℓ M0 s11 (.commit creN 2 2 1 lwN2) s12 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tN2) (r := some ΛN2) rfl (by decide) committable_N2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_N2⟩ ⟨creN, realized_N2, by decide, rfl, rfl⟩ ⟨ΛN2, viewAfterCommit_id _, rfl⟩
    (by simp [tN2, PrescribedNames, allocatedName])

def s13 : S := { s12 with right := setAt s12.right creN none }

theorem step13 : CEMStep ℓ M0 s12 (.release creN 2 2) s13 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: the two calls carry the program-managed keys `0` and `1`, on distinct channels,
    and both results reach the Agent. -/
theorem keys_issued : x3.nextKey = 2 ∧ x3.pendingInputs = [(e0p, sg c05), (e1p, sg c13)] ∧
    (observe k7 0).incoming e0p = sg ok06 ∧ (observe k7 0).incoming e1p = sg ok16 :=
  ⟨rfl, rfl, by decide, by decide⟩

/-! ## 14–16. The Agent reads both results and steps; its Worker fails -/

def ΛA4 : LocalView E D := observe k7 0
def s14 : S :=
  { s13 with right := setAt s13.right creA (some ⟨0, 3, 0, ΛA4, 7⟩), issued := fun y => s13.issued y ∨ y = 3 }

theorem step14 : CEMStep ℓ M0 s13 (.acquire creA 0 3) s14 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA4_data : ΛA4.data = agEnc x3 := by decide

/-- The second inference is on the results just read: `6 + 6 = 12`. -/
theorem plan_1 : ([], [(e0p, 12)]) = (([] : List (Endpoint E × Endpoint E)), plan 1 y2.fresh) := by decide

def lwA4 : List (LocalStep E D) :=
  [.read e0p 0 (sg ok06), .compute (agEnc y1), .read e1p 0 (sg ok16), .compute (agEnc y2), .compute (agEnc x4)]
def ΛA5 : LocalView E D := lrun ΛA4 lwA4
def tA4 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg ok06), .compute 0 (agEnc y1), .read e1n 0 (sg ok16), .compute 0 (agEnc y2), .compute 0 (agEnc x4)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tA4, k7.J ++ [⟨k7.η, creA, tA4, none⟩], k7.η⟩
def s15 : S := { s14 with k := k8, right := setAt s14.right creA (some ⟨0, 3, 1, ΛA5, 7⟩) }

theorem committable_A4 : LocalExecutionAtCount ℓ 0 ΛA4 lwA4 (some ΛA5) :=
  ⟨⟨by simp [lwA4], ⟨(by decide : ownerOf k7.M e0p = some 0), by decide⟩, trivial,
    ⟨(by decide : ownerOf k7.M e1p = some 0), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwA4] at h⟩

/-- The Agent reads `ok(0, 6)` and `ok(1, 6)` and takes the `𝓕_A` step of phase `1` on them,
    consuming both committed calls and queueing the inference `12`. -/
theorem agent_conforms_4 : WA.agentProgram I Ty.ag ΛA4 lwA4 := by
  refine ⟨⟨x3, by rw [ΛA4_data]; exact agDec_enc x3, Or.inr ⟨lwA4.take 4, lrun ΛA4 (lwA4.take 4), y2,
    [.channel e0p (sg ok06), .channel e1p (sg ok16)], [], x4, [.compute (agEnc x4)], ?_,
    Or.inr (Or.inr (Or.inr ⟨y2.pendingInputs, [], 2, [], [], [(e0p, 12)], by rw [List.append_nil], ⟨rfl, rfl⟩,
      plan_1, no_replies _, keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A4.1⟩⟩,
    cleared_of rfl rfl⟩
  exact StandardProgram.Intake.channel (P := WA.program I Ty.ag) (x1 := y1) ⟨e0p, sg ok06, rfl⟩
    ⟨e0p, sg ok06, rfl, Or.inl rfl⟩
    (StandardProgram.Intake.channel (P := WA.program I Ty.ag) (x1 := y2) ⟨e1p, sg ok16, rfl⟩
      ⟨e1p, sg ok16, rfl, Or.inl rfl⟩ (.nil _ _))

theorem realized_A4 : Execution ℓ k7.M 0 tA4 (applyPath k7.M tA4) :=
  ⟨by simp [tA4], ⟨⟨by decide, by decide, agEnc x3, by decide⟩, by decide,
    ⟨agEnc x3 + sg ok06, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, agEnc y1, by decide⟩, by decide,
    ⟨agEnc y1 + sg ok16, by decide, trivial⟩, rfl, ⟨agEnc y2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creA 0 3 0 lwA4) s15 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA4) (r := some ΛA5) rfl (by decide) committable_A4
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_A4⟩ ⟨creA, realized_A4, by decide, rfl, rfl⟩ ⟨ΛA5, viewAfterCommit_id _, rfl⟩
    (by simp [tA4, PrescribedNames, allocatedName])

def s16 : S := { s15 with right := setAt s15.right creA none }

theorem step16 : CEMStep ℓ M0 s15 (.revoke creA) s16 :=
  .other DEMStep.revoke (fun _ _ _ _ _ h => by cases h)

/-- Computed: after the Worker failure, the inference `12` (on the two results read) is queued
    in the Agent's committed data, the key counter at `2`, and no right is held for it. -/
theorem queued_across_failure : k8.M.2.lookup 0 = some (agEnc x4) ∧ x4.outbox = [(e0p, 12)] ∧ x4.nextKey = 2 ∧
    s16.right creA = none :=
  ⟨by decide, rfl, rfl, rfl⟩

/-! ## 17–19. A new Worker issues `call(2, 12)` -/

def ΛA6 : LocalView E D := observe k8 0
def s17 : S :=
  { s16 with right := setAt s16.right creA (some ⟨0, 4, 0, ΛA6, 8⟩), issued := fun y => s16.issued y ∨ y = 4 }

theorem step17 : CEMStep ℓ M0 s16 (.acquire creA 0 4) s17 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA6_data : ΛA6.data = agEnc x4 := by decide

def lwA5 : List (LocalStep E D) := [.compute (agEnc x5 + sg c212), .write e0p (agEnc x5) (sg c212), .compute (agEnc x5)]
def ΛA7 : LocalView E D := lrun ΛA6 lwA5
def tA5 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x5 + sg c212), .write e0p (agEnc x5) (sg c212), .compute 0 (agEnc x5)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tA5, k8.J ++ [⟨k8.η, creA, tA5, none⟩], k8.η⟩
def s18 : S := { s17 with k := k9, right := setAt s17.right creA (some ⟨0, 4, 1, ΛA7, 8⟩) }

theorem committable_A5 : LocalExecutionAtCount ℓ 0 ΛA6 lwA5 (some ΛA7) :=
  ⟨⟨by simp [lwA5], trivial, ⟨(by decide : ownerOf k8.M e0p = some 0), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwA5] at h⟩

/-- The new Worker issues the queued inference as `call(2, 12)` under the next key `2`. -/
theorem agent_conforms_5 : WA.agentProgram I Ty.ag ΛA6 lwA5 :=
  ⟨⟨x4, by rw [ΛA6_data]; exact agDec_enc x4, Or.inr ⟨[], ΛA6, x4, [], _, x5, [.compute (agEnc x5)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨e0p, 12, [], c212, rfl, rfl, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [AgentWitness.outSteps]⟩, rfl, _, committable_A5.1⟩⟩, cleared_of rfl rfl⟩

theorem realized_A5 : Execution ℓ k8.M 0 tA5 (applyPath k8.M tA5) :=
  ⟨by simp [tA5], ⟨⟨agEnc x4, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨agEnc x5, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step18 : CEMStep ℓ M0 s17 (.commit creA 0 4 0 lwA5) s18 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA5) (r := some ΛA7) rfl (by decide) committable_A5
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A5⟩ ⟨creA, realized_A5, by decide, rfl, rfl⟩ ⟨ΛA7, viewAfterCommit_id _, rfl⟩
    (by simp [tA5, PrescribedNames, allocatedName])

def s19 : S := { s18 with right := setAt s18.right creA none }

theorem step19 : CEMStep ℓ M0 s18 (.release creA 0 4) s19 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 20–23. The model answers `ok(2, 13)` -/

def ΛM3 : LocalView E D := observe k9 1
def s20 : S :=
  { s19 with right := setAt s19.right creM (some ⟨1, 5, 0, ΛM3, 9⟩), issued := fun y => s19.issued y ∨ y = 5 }

theorem step20 : CEMStep ℓ M0 s19 (.acquire creM 1 5) s20 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creM) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛM3_data : ΛM3.data = modelEnc m3 := by decide

def lwM3 : List (LocalStep E D) := [.read e0n 0 (sg c212), .compute (modelEnc m4), .compute (modelEnc m5)]
def ΛM4 : LocalView E D := lrun ΛM3 lwM3
def tM3 : List (GlobalStep Nat E D) := [.read e0p 0 (sg c212), .compute 1 (modelEnc m4), .compute 1 (modelEnc m5)]
def k10 : EMState Nat E D := ⟨applyPath k9.M tM3, k9.J ++ [⟨k9.η, creM, tM3, none⟩], k9.η⟩
def s21 : S := { s20 with k := k10, right := setAt s20.right creM (some ⟨1, 5, 1, ΛM4, 9⟩) }

theorem committable_M3 : LocalExecutionAtCount ℓ 0 ΛM3 lwM3 (some ΛM4) :=
  ⟨⟨by simp [lwM3], ⟨(by decide : ownerOf k9.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwM3] at h⟩

theorem model_conforms_3 : (WM.program I Ty.model).Translation ΛM3 lwM3 := by
  refine ⟨m3, by rw [ΛM3_data]; exact modelDec_enc m3, Or.inr ⟨lwM3.take 2, lrun ΛM3 (lwM3.take 2), m4,
    [.channel e0n (sg c212)], [], m5, [.compute (modelEnc m5)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e0n, 2, 12, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_M3.1⟩⟩
  exact StandardProgram.Intake.channel (P := WM.program I Ty.model) (x1 := m4) ⟨e0n, c212, rfl⟩
    ⟨e0n, c212, rfl, Or.inr ⟨2, 12, rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_M3 : Execution ℓ k9.M 1 tM3 (applyPath k9.M tM3) :=
  ⟨by simp [tM3], ⟨⟨by decide, by decide, modelEnc m3, by decide⟩, by decide,
    ⟨modelEnc m3 + sg c212, by decide, trivial⟩, rfl, ⟨modelEnc m4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step21 : CEMStep ℓ M0 s20 (.commit creM 1 5 0 lwM3) s21 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tM3) (r := some ΛM4) rfl (by decide) committable_M3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M3⟩ ⟨creM, realized_M3, by decide, rfl, rfl⟩ ⟨ΛM4, viewAfterCommit_id _, rfl⟩
    (by simp [tM3, PrescribedNames, allocatedName])

theorem ΛM4_data : ΛM4.data = modelEnc m5 := rfl

def lwM4 : List (LocalStep E D) :=
  [.compute (modelEnc m6 + sg ok213), .write e0n (modelEnc m6) (sg ok213), .compute (modelEnc m6)]
def ΛM5 : LocalView E D := lrun ΛM4 lwM4
def tM4 : List (GlobalStep Nat E D) :=
  [.compute 1 (modelEnc m6 + sg ok213), .write e0n (modelEnc m6) (sg ok213), .compute 1 (modelEnc m6)]
def k11 : EMState Nat E D := ⟨applyPath k10.M tM4, k10.J ++ [⟨k10.η, creM, tM4, none⟩], k10.η⟩
def s22 : S := { s21 with k := k11, right := setAt s21.right creM (some ⟨1, 5, 2, ΛM5, 9⟩) }

theorem committable_M4 : LocalExecutionAtCount ℓ 1 ΛM4 lwM4 (some ΛM5) :=
  ⟨⟨by simp [lwM4], trivial, ⟨(by decide : ownerOf k9.M e0n = some 1), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwM4] at h⟩

theorem model_conforms_4 : (WM.program I Ty.model).Translation ΛM4 lwM4 :=
  ⟨m5, by rw [ΛM4_data]; exact modelDec_enc m5, Or.inr ⟨[], ΛM4, m5, [], _, m6, [.compute (modelEnc m6)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 2, 12, 2, 13, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_M4.1⟩⟩

theorem realized_M4 : Execution ℓ k10.M 1 tM4 (applyPath k10.M tM4) :=
  ⟨by simp [tM4], ⟨⟨modelEnc m5, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨modelEnc m6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step22 : CEMStep ℓ M0 s21 (.commit creM 1 5 1 lwM4) s22 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tM4) (r := some ΛM5) rfl (by decide) committable_M4
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M4⟩ ⟨creM, realized_M4, by decide, rfl, rfl⟩ ⟨ΛM5, viewAfterCommit_id _, rfl⟩
    (by simp [tM4, PrescribedNames, allocatedName])

def s23 : S := { s22 with right := setAt s22.right creM none }

theorem step23 : CEMStep ℓ M0 s22 (.release creM 1 5) s23 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 24–26. The Agent reads the second inference and takes its final step -/

def ΛA8 : LocalView E D := observe k11 0
def s24 : S :=
  { s23 with right := setAt s23.right creA (some ⟨0, 6, 0, ΛA8, 11⟩), issued := fun y => s23.issued y ∨ y = 6 }

theorem step24 : CEMStep ℓ M0 s23 (.acquire creA 0 6) s24 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA8_data : ΛA8.data = agEnc x5 := by decide

def lwA6 : List (LocalStep E D) := [.read e0p 0 (sg ok213), .compute (agEnc y3), .compute (agEnc x6)]
def ΛA9 : LocalView E D := lrun ΛA8 lwA6
def tA6 : List (GlobalStep Nat E D) := [.read e0n 0 (sg ok213), .compute 0 (agEnc y3), .compute 0 (agEnc x6)]
def k12 : EMState Nat E D := ⟨applyPath k11.M tA6, k11.J ++ [⟨k11.η, creA, tA6, none⟩], k11.η⟩
def s25 : S := { s24 with k := k12, right := setAt s24.right creA (some ⟨0, 6, 1, ΛA9, 11⟩) }

theorem committable_A6 : LocalExecutionAtCount ℓ 0 ΛA8 lwA6 (some ΛA9) :=
  ⟨⟨by simp [lwA6], ⟨(by decide : ownerOf k11.M e0p = some 0), by decide⟩, trivial, trivial, rfl⟩,
    fun h => by simp [lwA6] at h⟩

/-- The Agent reads `ok(2, 13)` and takes the final `𝓕_A` step (phase `3`, no request). -/
theorem agent_conforms_6 : WA.agentProgram I Ty.ag ΛA8 lwA6 := by
  refine ⟨⟨x5, by rw [ΛA8_data]; exact agDec_enc x5, Or.inr ⟨lwA6.take 2, lrun ΛA8 (lwA6.take 2), y3,
    [.channel e0p (sg ok213)], [], x6, [.compute (agEnc x6)], ?_,
    Or.inr (Or.inr (Or.inr ⟨y3.pendingInputs, [], 3, [], [], [], by rw [List.append_nil], ⟨rfl, rfl⟩,
      rfl, no_replies _, keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A6.1⟩⟩,
    cleared_of rfl rfl⟩
  exact StandardProgram.Intake.channel (P := WA.program I Ty.ag) (x1 := y3) ⟨e0p, sg ok213, rfl⟩
    ⟨e0p, sg ok213, rfl, Or.inl rfl⟩ (.nil _ _)

theorem realized_A6 : Execution ℓ k11.M 0 tA6 (applyPath k11.M tA6) :=
  ⟨by simp [tA6], ⟨⟨by decide, by decide, agEnc x5, by decide⟩, by decide,
    ⟨agEnc x5 + sg ok213, by decide, trivial⟩, rfl, ⟨agEnc y3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step25 : CEMStep ℓ M0 s24 (.commit creA 0 6 0 lwA6) s25 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA6) (r := some ΛA9) rfl (by decide) committable_A6
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A6⟩ ⟨creA, realized_A6, by decide, rfl, rfl⟩ ⟨ΛA9, viewAfterCommit_id _, rfl⟩
    (by simp [tA6, PrescribedNames, allocatedName])

def s26 : S := { s25 with right := setAt s25.right creA none }

theorem step26 : CEMStep ℓ M0 s25 (.release creA 0 6) s26 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-- Computed: the Agent read both results (in its committed reads at that commit), and its
    second inference was on their sum: `call(2, 12)` reached the model, answered `ok(2, 13)`. -/
theorem results_read : y2.fresh = [(e0p, sg ok06), (e1p, sg ok16)] ∧ resultOn e0p y2.fresh = 6 ∧
    resultOn e1p y2.fresh = 6 :=
  ⟨rfl, by decide, by decide⟩

theorem second_inference_on_results : plan 1 y2.fresh = [(e0p, 12)] ∧ x5.nextKey = 3 ∧
    k12.M.2.lookup 1 = some (modelEnc m6) ∧ recordOf e0n 2 m6.record = some (.done 12 13) :=
  ⟨by decide, rfl, by decide, rfl⟩

theorem final_phase : k12.M.2.lookup 0 = some (agEnc x6) ∧ x6.hw = 3 ∧ x6.outbox = [] ∧ x6.pendingInputs = [] :=
  ⟨by decide, rfl, rfl, rfl⟩

/-! ## The run conforms: a typed Concrete Execution Model run (type stability), the revoke included -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creA ∨ c = creM ∨ c = creN

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (agEnc x0) := by decide
    rw [h0] at hd; cases hd
    refine ⟨.ag, x0, ?_, trivial, ⟨rfl, rfl⟩⟩
    show ((MessageMultiset.theOnly (MessageMultiset.single (encAgMsg x0))).bind decM) = _
    rw [MessageMultiset.theOnly_single, Option.bind_some]
    show (decAgMsg (encAgMsg x0)).map _ = _
    rw [decAgMsg_enc]; rfl
  · have h1 : M0.2.lookup 1 = some (modelEnc m0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.model, m0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h2 : M0.2.lookup 2 = some (toolEnc m0) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.tool, m0, rfl, trivial, ⟨rfl, rfl⟩⟩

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

theorem decM_ag {Λ : LocalView E D} {x : AS} (h : Λ.data = agEnc x) :
    (MessageMultiset.theOnly Λ.data).bind decM = some ⟨.ag, x⟩ := by
  rw [h]
  show ((MessageMultiset.theOnly (MessageMultiset.single (encAgMsg x))).bind decM) = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  show (decAgMsg (encAgMsg x)).map _ = _
  rw [decAgMsg_enc]; rfl

theorem ag_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : WA.agentProgram I Ty.ag Λ lw) :
    I.program .ag Λ lw := by rw [ag_program_eq]; exact h
theorem model_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WM.program I Ty.model).Translation Λ lw) :
    I.program .model Λ lw := by rw [model_program_eq]; exact h
theorem tool_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WN.program I Ty.tool).Translation Λ lw) :
    I.program .tool Λ lw := by rw [tool_program_eq]; exact h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s26 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (decM_ag ΛA0_data) (ag_prog agent_conforms_1)) <|
  .step (conformingStep_of_commit step3 rfl (decM_ag ΛA1_data) (ag_prog agent_conforms_2)) <|
  .step (conformingStep_of_commit step4 rfl (decM_ag ΛA2_data) (ag_prog agent_conforms_3)) <|
  .step (conformingStep_of_not_commit step5 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step7 rfl (τ := .model) (st := m0) (by rw [ΛM0_data]; rfl) (model_prog model_conforms_1)) <|
  .step (conformingStep_of_commit step8 rfl (τ := .model) (st := m2) (by rw [ΛM1_data]; rfl) (model_prog model_conforms_2)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step10 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step11 rfl (τ := .tool) (st := m0) (by rw [ΛN0_data]; rfl) (tool_prog tool_conforms_1)) <|
  .step (conformingStep_of_commit step12 rfl (τ := .tool) (st := n2) (by rw [ΛN1_data]; rfl) (tool_prog tool_conforms_2)) <|
  .step (conformingStep_of_not_commit step13 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step15 rfl (decM_ag ΛA4_data) (ag_prog agent_conforms_4)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step17 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step18 rfl (decM_ag ΛA6_data) (ag_prog agent_conforms_5)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step20 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step21 rfl (τ := .model) (st := m3) (by rw [ΛM3_data]; rfl) (model_prog model_conforms_3)) <|
  .step (conformingStep_of_commit step22 rfl (τ := .model) (st := m5) (by rw [ΛM4_data]; rfl) (model_prog model_conforms_4)) <|
  .step (conformingStep_of_not_commit step23 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step24 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step25 rfl (decM_ag ΛA8_data) (ag_prog agent_conforms_6)) <|
  .single (conformingStep_of_not_commit step26 (fun _ _ _ _ _ h => by cases h))

/-- Type stability on the run, after the revoke: the Agent and both Tools hold data of the type of their
    initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k12.J).executor b = some c → Conforming c → k12.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k12.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creA 0 0, s1⟩,
   ⟨s1, .commit creA 0 0 0 lwA1, s2⟩,
   ⟨s2, .commit creA 0 0 1 lwA2, s3⟩,
   ⟨s3, .commit creA 0 0 2 lwA3, s4⟩,
   ⟨s4, .release creA 0 0, s5⟩,
   ⟨s5, .acquire creM 1 1, s6⟩,
   ⟨s6, .commit creM 1 1 0 lwM1, s7⟩,
   ⟨s7, .commit creM 1 1 1 lwM2, s8⟩,
   ⟨s8, .release creM 1 1, s9⟩,
   ⟨s9, .acquire creN 2 2, s10⟩,
   ⟨s10, .commit creN 2 2 0 lwN1, s11⟩,
   ⟨s11, .commit creN 2 2 1 lwN2, s12⟩,
   ⟨s12, .release creN 2 2, s13⟩,
   ⟨s13, .acquire creA 0 3, s14⟩,
   ⟨s14, .commit creA 0 3 0 lwA4, s15⟩,
   ⟨s15, .revoke creA, s16⟩,
   ⟨s16, .acquire creA 0 4, s17⟩,
   ⟨s17, .commit creA 0 4 0 lwA5, s18⟩,
   ⟨s18, .release creA 0 4, s19⟩,
   ⟨s19, .acquire creM 1 5, s20⟩,
   ⟨s20, .commit creM 1 5 0 lwM3, s21⟩,
   ⟨s21, .commit creM 1 5 1 lwM4, s22⟩,
   ⟨s22, .release creM 1 5, s23⟩,
   ⟨s23, .acquire creA 0 6, s24⟩,
   ⟨s24, .commit creA 0 6 0 lwA6, s25⟩,
   ⟨s25, .release creA 0 6, s26⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8,
    rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15,
    rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22,
    rfl, step23, rfl, step24, rfl, step25, rfl, step26, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The contracts on the run (applications of the general theorems) -/

/-- Every commit of the Agent on the run is a commit of its program. -/
theorem agent_programs : SatisfiedThroughout (fun h => ∀ c ∈ h, WA.agentProgram I Ty.ag c.view c.steps) creA tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s1.right creA = some ⟨0, 0, 0, ΛA0, 0⟩))
    exact agent_conforms_1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s2.right creA = some ⟨0, 0, 1, ΛA1, 0⟩))
    exact agent_conforms_2
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s3.right creA = some ⟨0, 0, 2, ΛA2, 0⟩))
    exact agent_conforms_3
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creA = some ⟨0, 3, 0, ΛA4, 7⟩))
    exact agent_conforms_4
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s17.right creA = some ⟨0, 4, 0, ΛA6, 8⟩))
    exact agent_conforms_5
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s24.right creA = some ⟨0, 6, 0, ΛA8, 11⟩))
    exact agent_conforms_6

theorem agent_creation (t : Nat) (d : D) (hd : creationData M0 (stateAt M0 tr t).k.J creA = some d) : d = agEnc x0 :=
  Option.some.inj (hd.symm.trans (by decide : M0.2.lookup 0 = some (agEnc x0)))

/-- **The Agent contract on the run**: the Agent satisfies its contract on its retained history at every
    prefix of the run, across the Worker failure (`AgentWitness.satisfies_contract_throughout`). -/
theorem agent_satisfies_contract_throughout : SatisfiedThroughout (fun h => WA.agent.Contract h) creA tr :=
  AgentWitness.satisfies_contract_throughout (I := I) (τ := Ty.ag) coreRun valid_M0 agDec_enc
    (fun t _ d hd => by rw [agent_creation t d hd]; exact ⟨x0, agDec_enc x0, rfl, rfl⟩) agent_programs

/-- The harness writes no call itself: every call goes through a program-managed key. -/
theorem harnessCallFree : WA.HarnessCallFree := by
  rintro _ _ _ _ ⟨_, rfl⟩ p v hm
  exact absurd hm List.not_mem_nil

/-- **Caller discipline on the run**: on the Agent's retained history at every
    prefix of the run, a key written in a call is written by one commit only, through one endpoint, for one
    request (`AgentWitness.calls_keyed`). -/
theorem agent_calls_keyed (t : Nat) (ht : t ≤ tr.length) {j k : Nat}
    {cmj cmk : CommittedExecution E D} (hj : (retainedHistory creA (tr.take t))[j]? = some cmj)
    (hk : (retainedHistory creA (tr.take t))[k]? = some cmk) {c c' : Endpoint E} {μ μ' : Msg} {κ q q' : Nat}
    (hw1 : WritesMessage cmj c μ) (hc1 : protocol.call μ = some (κ, q))
    (hw2 : WritesMessage cmk c' μ') (hc2 : protocol.call μ' = some (κ, q')) : j = k ∧ c = c' ∧ q = q' := by
  have hl := retained_linked coreRun valid_M0 t ht creA
  have hB := agent_programs t ht
  generalize hh : retainedHistory creA (tr.take t) = h at hl hB hj hk
  cases h with
  | nil => simp at hj
  | cons c0 h' =>
    have hd := hl.1
    have h0 : WA.decode c0.view.data = some x0 := by
      rw [agent_creation t _ hd]; exact agDec_enc x0
    exact AgentWitness.calls_keyed agDec_enc h0 (hd ▸ hl) hB harnessCallFree (fun _ _ h => h) hj hk hw1 hc1 hw2 hc2

theorem model_programs : SatisfiedThroughout (fun h => ∀ c ∈ h, (WM.program I Ty.model).Translation c.view c.steps) creM tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s6.right creM = some ⟨1, 1, 0, ΛM0, 3⟩))
    exact model_conforms_1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s7.right creM = some ⟨1, 1, 1, ΛM1, 3⟩))
    exact model_conforms_2
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s20.right creM = some ⟨1, 5, 0, ΛM3, 9⟩))
    exact model_conforms_3
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s21.right creM = some ⟨1, 5, 1, ΛM4, 9⟩))
    exact model_conforms_4

/-- **The Tool contract on the run for the Model Provider** (`ToolWitness.satisfies_contract_throughout`). -/
theorem model_satisfies_contract_throughout : SatisfiedThroughout (fun h => WM.tool.Contract h) creM tr := by
  refine ToolWitness.satisfies_contract_throughout (I := I) (τ := Ty.model) coreRun valid_M0 replies modelDec_enc ?_
    model_programs
  intro t _ d hd
  have hd' : d = modelEnc m0 := Option.some.inj (hd.symm.trans (by decide : M0.2.lookup 1 = some (modelEnc m0)))
  subst hd'
  exact ⟨m0, modelDec_enc m0, rfl, rfl⟩

theorem tool_programs : SatisfiedThroughout (fun h => ∀ c ∈ h, (WN.program I Ty.tool).Translation c.view c.steps) creN tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s10.right creN = some ⟨2, 2, 0, ΛN0, 5⟩))
    exact tool_conforms_1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s11.right creN = some ⟨2, 2, 1, ΛN1, 5⟩))
    exact tool_conforms_2

/-- **The Tool contract on the run for the native Tool** (`ToolWitness.satisfies_contract_throughout`). -/
theorem tool_satisfies_contract_throughout : SatisfiedThroughout (fun h => WN.tool.Contract h) creN tr := by
  refine ToolWitness.satisfies_contract_throughout (I := I) (τ := Ty.tool) coreRun valid_M0 repliesN toolDec_enc ?_
    tool_programs
  intro t _ d hd
  have hd' : d = toolEnc m0 := Option.some.inj (hd.symm.trans (by decide : M0.2.lookup 2 = some (toolEnc m0)))
  subst hd'
  exact ⟨m0, toolDec_enc m0, rfl, rfl⟩

/-! ## Purity (the pure standard Agent Pu1, a property of programs) -/

/-- The pure standard Agent Pu1 for the run's Agent: no intake of its program takes in external input
    (`AgentWitness.no_external_input`). -/
theorem agent_pure : ∀ (Λ : LocalView E D) x wi Λk xk evs, (WA.program I Ty.ag).Intake Λ x wi Λk xk evs →
    ∀ e ∈ evs, ∃ p m, e = .channel p m :=
  fun _ _ _ _ _ _ h => AgentWitness.no_external_input h

/-- A non-pure Agent: the same state, transitions and encoding, but an external input type `ℕ`
    whose inputs it takes in (and ignores). -/
def impureP : StandardProgram I Ty.ag where
  X := AS
  Control := Unit
  control _ := ()
  Input := Nat
  dec := agDec
  enc := agEnc
  Init x := x.fresh = [] ∧ x.tasks = []
  Admit _ _ _ := True
  H _ x _ x' := x' = x
  T := WA.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

/-- Computed: the non-pure Agent fails Pu1: an intake of its program takes in the external
    input `7`. -/
theorem impure_agent_not_pure : ¬ ∀ (Λ : LocalView E D) x wi Λk xk evs, impureP.Intake Λ x wi Λk xk evs →
    ∀ e ∈ evs, ∃ p m, e = .channel p m := by
  intro h
  have hi : impureP.Intake ΛA0 x0 [.compute (agEnc x0)] { ΛA0 with data := agEnc x0 } x0 [.external (7 : Nat)] :=
    StandardProgram.Intake.external (P := impureP) (x1 := x0) trivial rfl (.nil _ _)
  obtain ⟨p, m, he⟩ := h _ _ _ _ _ _ hi (.external (7 : Nat)) List.mem_cons_self
  cases he

end Entelia.SEL.Runs.Agentic
