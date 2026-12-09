/-
  Entelia-SEL — Realization run S5-G, Agentic files and tools (revision 5 draft D14; Final
  Verification): a Skill read through the Workspace's file interface, a Sandbox and an MCP
  adapter

  A supplement to `Agentic.lean` and `AgenticResources.lean` for the part of the S5-G row "it
  reads a Skill through the file interface and uses Workspace, Sandbox, a native Tool and
  MCP" (the native Tool is in `Agentic.lean`).

  A concrete CEM instance with four types, all Standard Programs:
  * the pure Agent witness (D7, `AgentWitness`): `𝓕_A(h, ι, h', outs) ⟺ h' = h + 1 ∧
    outs = []`; its further outputs ask, at phase `0`, `op(read 1)` (the Skill, file `1`)
    through the Workspace end `e₀⁺`, and at phase `1` a Sandbox run and an MCP call, both on
    the Skill's content just read; RegistryRef `Self`;
  * the Workspace witness (SEL7, `WorkspaceWitness`): files `[(1, 4)]`, scopes are file sets
    with `⊑` inclusion and `within(read f, σ) ⟺ f ∈ σ`, `read f` returns the content of `f`,
    no credential issuance, read-only; the Agent's end `e₀⁻` has the initial scope `{1}`;
  * the Sandbox, the described Tool instance (D8, `ToolWitness.described`) of a Tool witness
    with `𝓕(s, q, s', r) ⟺ s' = s ∧ r = 2·q`: one declared operation `exec`, input contract
    `q > 0`, result contract `r = 2·q`;
  * the MCP adapter, the described Tool instance of a Tool witness with
    `𝓕(s, q, s', r) ⟺ s' = s + 1 ∧ r = q + 10`, non-repeatable: one declared tool `fetch`
    with result contract `r = q + 10`. Whether an MCP server's results are those of `𝓕`
    (`H_MCP`), and the Sandbox's isolation, are external hypotheses (D8), not shown here.

  The initial configuration (a configuration provisioning reaches; S5-A shows provisioning by
  configuration): the Agent `a` (`0`), the Workspace `w` (`1`), the Sandbox `x` (`2`) and the
  MCP adapter `p` (`3`), with channels `e₀` (`a`–`w`), `e₁` (`a`–`x`) and `e₂` (`a`–`p`), `a`
  holding the positive ends. The run (24 CEM transitions):
  1–4. `a` takes the `𝓕_A` step of phase `0` and issues `wcall(0, op(read 1))` through `e₀⁺`;
  5–8. `w` reads it through `e₀⁻`, records the intent, and completes it within the scope
     `{1}` of `e₀⁻`, replying `wok(0, outcome 4)`;
  9–13. `a` reads the Skill's content `4`, takes the `𝓕_A` step of phase `1`, and issues
     `scall(1, 4)` through `e₁⁺` and `mcall(2, 4)` through `e₂⁺`, under its keys `1` and `2`;
  14–17. `x` answers `ok(1, 8)`; 18–21. `p` answers `ok(2, 14)`;
  22–24. `a` reads both results and takes its final step.

  Computed on the run: `initial_scopes` (SEL7's initial-state condition for `e₀⁻`),
  `skill_feeds_next_step`, `results_read`. Applications of the general theorems: P-1
  (`programs`), S-1 (`typed_run`), the Agent contract A1–A2
  (`agent_satisfies_contract_throughout`), A3 (`agent_calls_keyed`), Pu1 (`agent_pure`), the
  Workspace contract T0–T3 and W0–W3 (`workspace_satisfies_contract_throughout`, from
  `WorkspaceWitness.satisfies_contract`), T0–T3 for the Sandbox and the MCP adapter
  (`sandbox_satisfies_contract_throughout`, `mcp_satisfies_contract_throughout`), each on the
  retained history at every prefix, and description soundness for both (`sandbox_described`,
  `mcp_described`, from `ToolWitness.described_sound`).
-/

import Entelia.SEL.Witness.Agent
import Entelia.SEL.Witness.Workspace
import Entelia.SEL.Witness.ToolInstances

namespace Entelia.SEL.Runs.AgenticFiles

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness Entelia.SEL Entelia.SEL.Witness

deriving instance DecidableEq for Entelia.SEL.Tool.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.ToolState
deriving instance DecidableEq for Entelia.SEL.Workspace.Request
deriving instance DecidableEq for Entelia.SEL.Workspace.Result
deriving instance DecidableEq for Entelia.SEL.Witness.WorkspaceState

abbrev E := ChannelName Nat Nat
abbrev TS := ToolState Nat E Nat Nat Nat

/-! ## The Workspace's operations, scopes and files -/

/-- The Workspace's one operation: read file `f`. -/
inductive WOp where
  | read (f : Nat)
  deriving DecidableEq

/-- A scope: the files it permits. -/
abbrev Scope := List Nat

/-- The Workspace's files: `(name, content)`. -/
abbrev FS := List (Nat × Nat)

abbrev Rq := Workspace.Request WOp Scope
abbrev Rs := Workspace.Result E Nat Nat
abbrev WSt := WorkspaceState FS E Nat WOp Scope Nat Nat

/-- The Agent's requests: a Workspace request, a Sandbox run, an MCP call. -/
inductive AReq where
  | ws (q : Rq)
  | run (q : Nat)
  | mcp (q : Nat)
  deriving DecidableEq

/-! ## Prefix codes into `List ℕ` -/

/-- A prefix code: a serialization no image of which is a proper prefix of another. -/
structure Code (α : Type) where
  ser : α → List Nat
  pre : ∀ a b r s, ser a ++ r = ser b ++ s → a = b ∧ r = s

def natC : Code Nat := ⟨fun n => [n], fun a b r s h => by simpa using h⟩

def unitC : Code Unit := ⟨fun _ => [], fun a b r s h => by cases a; cases b; simpa using h⟩

def boolC : Code Bool where
  ser b := [if b then 1 else 0]
  pre a b r s h := by cases a <;> cases b <;> simp_all

def prodC {α β : Type} (A : Code α) (B : Code β) : Code (α × β) where
  ser p := A.ser p.1 ++ B.ser p.2
  pre := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ r s h
    simp only [List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := A.pre _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := B.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩

def optC {α : Type} (A : Code α) : Code (Option α) where
  ser
    | none => [0]
    | some a => 1 :: A.ser a
  pre a b r s h := by
    cases a <;> cases b <;> simp only [List.cons_append, List.nil_append, List.cons.injEq] at h <;>
      first
      | (simp at h; done)
      | exact ⟨rfl, h.2⟩
      | (obtain ⟨rfl, rfl⟩ := A.pre _ _ _ _ h.2; exact ⟨rfl, rfl⟩)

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

def wopC : Code WOp where
  ser
    | .read f => [f]
  pre a b r s h := by cases a; cases b; simp_all

def scopeC : Code Scope := listC natC

def rqC : Code Rq where
  ser
    | .op o => 0 :: wopC.ser o
    | .narrow σ => 1 :: scopeC.ser σ
    | .attach σ => 2 :: scopeC.ser σ
  pre a b r s h := by
    cases a <;> cases b <;> simp only [List.cons_append, List.cons.injEq] at h <;>
      first
      | (simp at h; done)
      | (obtain ⟨rfl, rfl⟩ := wopC.pre _ _ _ _ h.2; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl, rfl⟩ := scopeC.pre _ _ _ _ h.2; exact ⟨rfl, rfl⟩)

def rsC : Code Rs where
  ser
    | .outcome r => [0, r]
    | .narrowed e => 1 :: epC.ser e
    | .credential k => [2, k]
  pre a b r s h := by
    cases a <;> cases b <;> simp only [List.cons_append, List.cons.injEq, List.nil_append] at h <;>
      first
      | (simp at h; done)
      | (obtain ⟨-, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl, rfl⟩ := epC.pre _ _ _ _ h.2; exact ⟨rfl, rfl⟩)

def wentryC : Code (Tool.Entry Rq Rs) where
  ser
    | .intent q => 0 :: rqC.ser q
    | .done q r => 1 :: (rqC.ser q ++ rsC.ser r)
  pre a b r s h := by
    cases a <;> cases b <;> simp only [List.cons_append, List.cons.injEq, List.append_assoc] at h <;>
      first
      | (simp at h; done)
      | (obtain ⟨rfl, rfl⟩ := rqC.pre _ _ _ _ h.2; exact ⟨rfl, rfl⟩)
      | (obtain ⟨-, h1⟩ := h
         obtain ⟨rfl, h2⟩ := rqC.pre _ _ _ _ h1
         obtain ⟨rfl, rfl⟩ := rsC.pre _ _ _ _ h2
         exact ⟨rfl, rfl⟩)

def wsC : Code WSt :=
  mapC (fun x => (x.tool.state, x.tool.record, x.tool.queue, x.scopes)) (fun y => ⟨⟨y.1, y.2.1, y.2.2.1⟩, y.2.2.2⟩)
    (fun _ => rfl)
    (prodC (listC (prodC natC natC)) (prodC (listC (prodC epC (prodC natC wentryC)))
      (prodC (listC (prodC epC (prodC natC rqC))) (listC (prodC epC scopeC)))))

def areqC : Code AReq where
  ser
    | .ws q => 0 :: rqC.ser q
    | .run q => [1, q]
    | .mcp q => [2, q]
  pre a b r s h := by
    cases a <;> cases b <;> simp only [List.cons_append, List.cons.injEq, List.nil_append] at h <;>
      first
      | (simp at h; done)
      | (obtain ⟨-, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl, rfl⟩ := rqC.pre _ _ _ _ h.2; exact ⟨rfl, rfl⟩)

def outboxC : Code (List (Endpoint E × AReq)) := listC (prodC epC areqC)

/-! ## Messages -/

inductive Msg where
  | ag (hw : Nat) (pend : Msg) (fresh : Msg) (tasks : List (Endpoint E × Nat)) (ref : RegistryRef E) (outbox : List (Endpoint E × AReq)) (nextKey : Nat)
  | pnil
  | pcons (p : Endpoint E) (bag : Msg) (rest : Msg)
  | bnil
  | bcons (μ : Msg) (rest : Msg)
  | wst (x : WSt)
  | sbx (x : TS)
  | mcpst (x : TS)
  | wcall (κ : Nat) (q : Rq)
  | wok (κ : Nat) (r : Rs)
  | wunc (κ : Nat)
  | scall (κ : Nat) (q : Nat)
  | mcall (κ : Nat) (q : Nat)
  | ok (κ : Nat) (r : Nat)
  | unc (κ : Nat)
  deriving DecidableEq

def ser : Msg → List Nat
  | .ag a_hw a_pend a_fresh a_tasks a_ref a_outbox a_nextKey => 0 :: (natC.ser a_hw ++ ser a_pend ++ ser a_fresh ++ tasksC.ser a_tasks ++ refC.ser a_ref ++ outboxC.ser a_outbox ++ natC.ser a_nextKey)
  | .pnil => [1]
  | .pcons a_p a_bag a_rest => 2 :: (epC.ser a_p ++ ser a_bag ++ ser a_rest)
  | .bnil => [3]
  | .bcons a_μ a_rest => 4 :: (ser a_μ ++ ser a_rest)
  | .wst a_x => 5 :: (wsC.ser a_x)
  | .sbx a_x => 6 :: (tsC.ser a_x)
  | .mcpst a_x => 7 :: (tsC.ser a_x)
  | .wcall a_κ a_q => 8 :: (natC.ser a_κ ++ rqC.ser a_q)
  | .wok a_κ a_r => 9 :: (natC.ser a_κ ++ rsC.ser a_r)
  | .wunc a_κ => 10 :: (natC.ser a_κ)
  | .scall a_κ a_q => 11 :: (natC.ser a_κ ++ natC.ser a_q)
  | .mcall a_κ a_q => 12 :: (natC.ser a_κ ++ natC.ser a_q)
  | .ok a_κ a_r => 13 :: (natC.ser a_κ ++ natC.ser a_r)
  | .unc a_κ => 14 :: (natC.ser a_κ)

theorem ser_pre : ∀ (a b : Msg) (r s : List Nat), ser a ++ r = ser b ++ s → a = b ∧ r = s
  | .ag a_hw a_pend a_fresh a_tasks a_ref a_outbox a_nextKey, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := natC.pre _ _ _ _ h0
    obtain ⟨rfl, h2⟩ := ser_pre _ _ _ _ h1
    obtain ⟨rfl, h3⟩ := ser_pre _ _ _ _ h2
    obtain ⟨rfl, h4⟩ := tasksC.pre _ _ _ _ h3
    obtain ⟨rfl, h5⟩ := refC.pre _ _ _ _ h4
    obtain ⟨rfl, h6⟩ := outboxC.pre _ _ _ _ h5
    obtain ⟨rfl, rfl⟩ := natC.pre _ _ _ _ h6
    exact ⟨rfl, rfl⟩
  | .pnil, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    exact ⟨rfl, h.2⟩
  | .pcons a_p a_bag a_rest, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := epC.pre _ _ _ _ h0
    obtain ⟨rfl, h2⟩ := ser_pre _ _ _ _ h1
    obtain ⟨rfl, rfl⟩ := ser_pre _ _ _ _ h2
    exact ⟨rfl, rfl⟩
  | .bnil, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    exact ⟨rfl, h.2⟩
  | .bcons a_μ a_rest, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := ser_pre _ _ _ _ h0
    obtain ⟨rfl, rfl⟩ := ser_pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | .wst a_x, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := wsC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .sbx a_x, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := tsC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .mcpst a_x, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := tsC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .wcall a_κ a_q, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := natC.pre _ _ _ _ h0
    obtain ⟨rfl, rfl⟩ := rqC.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | .wok a_κ a_r, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := natC.pre _ _ _ _ h0
    obtain ⟨rfl, rfl⟩ := rsC.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | .wunc a_κ, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := natC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .scall a_κ a_q, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := natC.pre _ _ _ _ h0
    obtain ⟨rfl, rfl⟩ := natC.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | .mcall a_κ a_q, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := natC.pre _ _ _ _ h0
    obtain ⟨rfl, rfl⟩ := natC.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | .ok a_κ a_r, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := natC.pre _ _ _ _ h0
    obtain ⟨rfl, rfl⟩ := natC.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | .unc a_κ, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := natC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩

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

/-! ## States as messages -/

abbrev AS := AgentState E Msg Nat Nat AReq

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

def wsEnc (x : WSt) : D := sg (.wst x)
def wsDec (d : D) : Option WSt :=
  match MessageMultiset.theOnly d with
  | some (.wst x) => some x
  | _ => none

theorem wsDec_enc (x : WSt) : wsDec (wsEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.wst x)) with
    | some (.wst x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

def sbxEnc (x : TS) : D := sg (.sbx x)
def sbxDec (d : D) : Option TS :=
  match MessageMultiset.theOnly d with
  | some (.sbx x) => some x
  | _ => none

theorem sbxDec_enc (x : TS) : sbxDec (sbxEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.sbx x)) with
    | some (.sbx x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

def mcpEnc (x : TS) : D := sg (.mcpst x)
def mcpDec (d : D) : Option TS :=
  match MessageMultiset.theOnly d with
  | some (.mcpst x) => some x
  | _ => none

theorem mcpDec_enc (x : TS) : mcpDec (mcpEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.mcpst x)) with
    | some (.mcpst x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

/-! ## Types and the instance -/

inductive Ty where
  | ag
  | ws
  | sbx
  | mcp
  deriving DecidableEq

def St : Ty → Type
  | .ag => AS
  | .ws => WSt
  | .sbx => TS
  | .mcp => TS

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .wst x => some ⟨.ws, x⟩
  | .sbx x => some ⟨.sbx, x⟩
  | .mcpst x => some ⟨.mcp, x⟩
  | m => (decAgMsg m).map fun x => ⟨.ag, x⟩

def Init : (τ : Ty) → St τ → Prop
  | .ag, x => x.fresh = [] ∧ x.tasks = []
  | .ws, x => x.tool.record = [] ∧ x.tool.queue = []
  | .sbx, x => x.record = [] ∧ x.queue = []
  | .mcp, x => x.record = [] ∧ x.queue = []

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## The witnesses -/

def e0 : E := .initial 0
def e1 : E := .initial 1
def e2 : E := .initial 2
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1p : Endpoint E := ⟨e1, .pos⟩
def e1n : Endpoint E := ⟨e1, .neg⟩
def e2p : Endpoint E := ⟨e2, .pos⟩
def e2n : Endpoint E := ⟨e2, .neg⟩

/-- The content of file `f`. -/
def fileOf (f : Nat) : FS → Option Nat
  | [] => none
  | (n, c) :: r => if n = f then some c else fileOf f r

/-- The scopes: a scope permits the files it lists; `σ' ⊑ σ` is inclusion. -/
def scopes : Workspace.Scopes Scope WOp where
  le σ' σ := ∀ f ∈ σ', f ∈ σ
  le_refl _ _ h := h
  le_trans _ _ _ h1 h2 f hf := h2 f (h1 f hf)
  within o σ := match o with
    | .read f => f ∈ σ

/-- The Workspace's file protocol: `wcall(κ, q)`, `wok(κ, r)`, `wunc(κ)`. -/
def wprotocol : Call.Protocol Msg Nat Rq Rs where
  call
    | .wcall κ q => some (κ, q)
    | _ => none
  reply
    | .wok κ r => some (κ, .ok r)
    | .wunc κ => some (κ, .uncertain)
    | _ => none

/-- The Workspace: `read f` returns the content of `f` and keeps the files; no credential is
    issued; read-only; every call accepted (scopes decide what completes). -/
def WW : WorkspaceWitness E Msg FS Nat WOp Scope Nat Nat where
  scopes := scopes
  Fop s o s' r := match o with
    | .read f => s' = s ∧ fileOf f s = some r
  Fissue _ _ _ _ := False
  credentialFor _ _ := False
  effectClass := .readOnly
  protocol := wprotocol
  accepts _ _ _ := True
  okMessage := .wok
  uncertainMessage := .wunc
  enc := wsEnc
  decode := wsDec

theorem wsReplies : WW.toolView.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The Sandbox's protocol: `scall(κ, q)`, `ok(κ, r)`, `unc(κ)`. -/
def sprotocol : Call.Protocol Msg Nat Nat Nat where
  call
    | .scall κ q => some (κ, q)
    | _ => none
  reply
    | .ok κ r => some (κ, .ok r)
    | .unc κ => some (κ, .uncertain)
    | _ => none

/-- The MCP adapter's protocol: `mcall(κ, q)`, `ok(κ, r)`, `unc(κ)`. -/
def mprotocol : Call.Protocol Msg Nat Nat Nat where
  call
    | .mcall κ q => some (κ, q)
    | _ => none
  reply
    | .ok κ r => some (κ, .ok r)
    | .unc κ => some (κ, .uncertain)
    | _ => none

/-- The Sandbox's one operation: run a script. -/
inductive SOp where
  | exec
  deriving DecidableEq

/-- The MCP server's one tool. -/
inductive MOp where
  | fetch
  deriving DecidableEq

/-- The Sandbox's description: `exec`, declared, on a non-empty script `q > 0`, with result
    `2·q`. -/
def OS : Operations Nat Nat SOp := ⟨fun _ => some .exec, fun _ => True, fun _ q => 0 < q, fun _ q r => r = 2 * q⟩

/-- The MCP server's description: `fetch`, declared, with result `q + 10`. -/
def OM : Operations Nat Nat MOp := ⟨fun _ => some .fetch, fun _ => True, fun _ _ => True, fun _ q r => r = q + 10⟩

/-- The Sandbox before its description: `𝓕(s, q, s', r) ⟺ s' = s ∧ r = 2·q`. -/
def WS0 : ToolWitness E Msg Nat Nat Nat Nat where
  F s q s' r := s' = s ∧ r = 2 * q
  effectClass := .idempotent
  protocol := sprotocol
  accepts _ _ _ := True
  okMessage := .ok
  uncertainMessage := .unc
  enc := sbxEnc
  decode := sbxDec

/-- The MCP adapter before its description: `𝓕(s, q, s', r) ⟺ s' = s + 1 ∧ r = q + 10`,
    non-repeatable (an external effect). -/
def WM0 : ToolWitness E Msg Nat Nat Nat Nat where
  F s q s' r := s' = s + 1 ∧ r = q + 10
  effectClass := .nonRepeatable
  protocol := mprotocol
  accepts _ _ _ := True
  okMessage := .ok
  uncertainMessage := .unc
  enc := mcpEnc
  decode := mcpDec

/-- The Sandbox: the described Tool instance (D8). -/
def WS : ToolWitness E Msg Nat Nat Nat Nat := WS0.described OS

/-- The MCP adapter: the described Tool instance (D8). -/
def WMc : ToolWitness E Msg Nat Nat Nat Nat := WM0.described OM

theorem sReplies : WS.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩
theorem mReplies : WMc.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The Agent's call protocol: Workspace, Sandbox and MCP calls under its program-managed
    keys. -/
def aprotocol : Call.Protocol Msg Nat AReq Nat where
  call
    | .wcall κ q => some (κ, .ws q)
    | .scall κ q => some (κ, .run q)
    | .mcall κ q => some (κ, .mcp q)
    | _ => none
  reply
    | .ok κ r => some (κ, .ok r)
    | .unc κ => some (κ, .uncertain)
    | _ => none

/-- The content of the Skill read through `p` (`0` if none). -/
def skillOn (p : Endpoint E) (l : List (Endpoint E × D)) : Nat :=
  match l.find? (fun t => decide (t.1 = p)) with
  | some (_, d) => match MessageMultiset.theOnly d with
    | some (.wok _ (.outcome r)) => r
    | _ => 0
  | none => 0

/-- The requests of the harness's further outputs: at phase `0`, read the Skill (file `1`)
    through the Workspace end `e₀⁺`; at phase `1`, run the Skill's content in the Sandbox and
    pass it to the MCP tool. -/
def plan : Nat → List (Endpoint E × D) → List (Endpoint E × AReq)
  | 0, _ => [(e0p, .ws (.op (.read 1)))]
  | 1, fresh => [(e1p, .run (skillOn e0p fresh)), (e2p, .mcp (skillOn e0p fresh))]
  | _, _ => []

/-- The pure Agent: `𝓕_A(h, ι, h', outs) ⟺ h' = h + 1 ∧ outs = []`, requests from `plan`. -/
def WA : AgentWitness E Msg Nat Nat AReq Nat where
  F h _ h' outs := h' = h + 1 ∧ outs = []
  further h ι _ trq := trq = ([], plan h ι.1)
  keyOf n := n
  callMsg κ q := match q with
    | .ws q => .wcall κ q
    | .run q => .scall κ q
    | .mcp q => .mcall κ q
  π := ⟨fun _ => none, fun _ => False, fun _ => none⟩
  protocol := aprotocol
  accepts _ _ _ := False
  enc := agEnc
  decode := agDec

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .ag => WA.agentProgram I0 Ty.ag
  | .ws => (WW.program I0 Ty.ws).Translation
  | .sbx => (WS.program I0 Ty.sbx).Translation
  | .mcp => (WMc.program I0 Ty.mcp).Translation

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

theorem typeOf_ag (x : AS) : typeOf I (agEnc x) = some .ag := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (encAgMsg x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  show ((decAgMsg (encAgMsg x)).map fun x => (⟨.ag, x⟩ : Σ τ : Ty, St τ)).map Sigma.fst = _
  rw [decAgMsg_enc]; rfl

theorem typeOf_ws (x : WSt) : typeOf I (wsEnc x) = some .ws := rfl
theorem typeOf_sbx (x : TS) : typeOf I (sbxEnc x) = some .sbx := rfl
theorem typeOf_mcp (x : TS) : typeOf I (mcpEnc x) = some .mcp := rfl

theorem agWellFormed : (WA.program I Ty.ag).WellFormed :=
  AgentWitness.wellFormed agDec_enc typeOf_ag (fun _ _ _ _ _ h => h)

theorem wsWellFormed : (WW.program I Ty.ws).WellFormed :=
  WorkspaceWitness.wellFormed wsDec_enc typeOf_ws (fun _ _ _ _ _ h => h)

theorem sbxWellFormed : (WS.program I Ty.sbx).WellFormed :=
  ToolWitness.wellFormed sbxDec_enc typeOf_sbx (ToolWitness.described_observable OS (fun _ _ _ _ _ h => h))

theorem mcpWellFormed : (WMc.program I Ty.mcp).WellFormed :=
  ToolWitness.wellFormed mcpDec_enc typeOf_mcp (ToolWitness.described_observable OM (fun _ _ _ _ _ h => h))

theorem ag_program_eq : I.program .ag = WA.agentProgram I Ty.ag := by
  funext Λ w
  show ((WA.program I0 Ty.ag).Translation Λ w ∧ WA.Cleared w) = ((WA.program I Ty.ag).Translation Λ w ∧ WA.Cleared w)
  rw [← StandardProgram.reindex_translation (P := WA.program I0 Ty.ag) (I' := I) (τ' := Ty.ag) rfl]
  rfl

theorem ws_program_eq : I.program .ws = (WW.program I Ty.ws).Translation :=
  (StandardProgram.reindex_translation (P := WW.program I0 Ty.ws) (I' := I) (τ' := Ty.ws) rfl).symm

theorem sbx_program_eq : I.program .sbx = (WS.program I Ty.sbx).Translation :=
  (StandardProgram.reindex_translation (P := WS.program I0 Ty.sbx) (I' := I) (τ' := Ty.sbx) rfl).symm

theorem mcp_program_eq : I.program .mcp = (WMc.program I Ty.mcp).Translation :=
  (StandardProgram.reindex_translation (P := WMc.program I0 Ty.mcp) (I' := I) (τ' := Ty.mcp) rfl).symm

/-- P-1 for this instance: the Agent, the Workspace, the Sandbox and the MCP adapter are SEM
    types. -/
theorem programs : I.WellFormed where
  observable
    | .ag, _, _, w, h => by rw [ag_program_eq]; exact AgentWitness.agentProgram_agree_iff agWellFormed h w
    | .ws, _, _, w, h => by rw [ws_program_eq]; exact StandardProgram.translation_agree_iff wsWellFormed h w
    | .sbx, _, _, w, h => by rw [sbx_program_eq]; exact StandardProgram.translation_agree_iff sbxWellFormed h w
    | .mcp, _, _, w, h => by rw [mcp_program_eq]; exact StandardProgram.translation_agree_iff mcpWellFormed h w
  legal
    | .ag, _, _, hB, hw => by rw [ag_program_eq] at hB; exact AgentWitness.agentProgram_legal hB hw
    | .ws, _, _, hB, hw => by rw [ws_program_eq] at hB; exact StandardProgram.translation_legal hB hw
    | .sbx, _, _, hB, hw => by rw [sbx_program_eq] at hB; exact StandardProgram.translation_legal hB hw
    | .mcp, _, _, hB, hw => by rw [mcp_program_eq] at hB; exact StandardProgram.translation_legal hB hw
  typeKept
    | .ag, _, _, _, hB, hl => by
      rw [ag_program_eq] at hB; exact AgentWitness.agentProgram_keeps_type agWellFormed hB hl
    | .ws, _, _, _, hB, hl => by
      rw [ws_program_eq] at hB; exact StandardProgram.translation_keeps_type wsWellFormed hB hl
    | .sbx, _, _, _, hB, hl => by
      rw [sbx_program_eq] at hB; exact StandardProgram.translation_keeps_type sbxWellFormed hB hl
    | .mcp, _, _, _, hB, hl => by
      rw [mcp_program_eq] at hB; exact StandardProgram.translation_keeps_type mcpWellFormed hB hl
  childrenTyped
    | .ag, _, _, _, _, _, hB, hs => by
      rw [ag_program_eq] at hB; exact AgentWitness.agentProgram_spawns_typed agWellFormed hB hs
    | .ws, _, _, _, _, _, hB, hs => by
      rw [ws_program_eq] at hB; exact StandardProgram.translation_spawns_typed wsWellFormed hB hs
    | .sbx, _, _, _, _, _, hB, hs => by
      rw [sbx_program_eq] at hB; exact StandardProgram.translation_spawns_typed sbxWellFormed hB hs
    | .mcp, _, _, _, _, _, hB, hs => by
      rw [mcp_program_eq] at hB; exact StandardProgram.translation_spawns_typed mcpWellFormed hB hs

theorem keptFor_all : TypeKeptFor I (fun _ => True) := fun τ _ => programs.typeKept τ

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

/-- The Agent: phase `0`, nothing pending. -/
def x0 : AS := ⟨0, [], [], [], .self, [], 0⟩
/-- The Workspace: the Skill file `1` with content `4`; the Agent's end `e₀⁻` has scope `{1}`
    (its initial scope under configured provisioning). -/
def w0 : WSt := ⟨⟨[(1, 4)], [], []⟩, [(e0n, [1])]⟩
def t0 : TS := ⟨0, [], []⟩

def M0 : RawState4 Nat E D :=
  (((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 0 2).addChannelOrient .pos e2 0 3,
    (((FinMap.single 0 (agEnc x0)).insert 1 (wsEnc w0)).insert 2 (sbxEnc t0)).insert 3 (mcpEnc t0))

def creA : ExecutorIdentity Nat := .initial 0
def creW : ExecutorIdentity Nat := .initial 1
def creS : ExecutorIdentity Nat := .initial 2
def creP : ExecutorIdentity Nat := .initial 3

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

theorem executable_of {k : EMState Nat E D} {a : Nat} {cre : ExecutorIdentity Nat} (hd : a ∈ k.M.2.dom)
    (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

theorem updR_id (Λ : LocalView E D) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

def lrun (Λ : LocalView E D) (w : List (LocalStep E D)) : LocalView E D :=
  w.foldl (fun Λ s => (applyLocalStep Λ s).getD Λ) Λ

theorem ag_cleared {w : List (LocalStep E D)} {x : AS} (h : w.getLast? = some (.compute (agEnc x)))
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

def wc : Msg := .wcall 0 (.op (.read 1))
def wr : Msg := .wok 0 (.outcome 4)
def sc : Msg := .scall 1 4
def ok18 : Msg := .ok 1 8
def mc : Msg := .mcall 2 4
def ok214 : Msg := .ok 2 14

def x1 : AS := { x0 with hw := 1, pendingInputs := [], fresh := [], outbox := x0.outbox ++ [(e0p, .ws (.op (.read 1)))] }
def x2 : AS := { x1 with fresh := [], outbox := [], nextKey := x1.nextKey + 1, pendingInputs := x1.pendingInputs ++ x1.fresh ++ [(e0p, sg wc)] }
def y1 : AS := { x2 with fresh := x2.fresh ++ [(e0p, sg wr)] }
def x3 : AS := { y1 with hw := 2, pendingInputs := [], fresh := [], outbox := y1.outbox ++ [(e1p, .run 4), (e2p, .mcp 4)] }
def x4 : AS := { x3 with fresh := [], outbox := [(e2p, .mcp 4)], nextKey := x3.nextKey + 1, pendingInputs := x3.pendingInputs ++ x3.fresh ++ [(e1p, sg sc)] }
def x5 : AS := { x4 with fresh := [], outbox := [], nextKey := x4.nextKey + 1, pendingInputs := x4.pendingInputs ++ x4.fresh ++ [(e2p, sg mc)] }
def y2 : AS := { x5 with fresh := x5.fresh ++ [(e1p, sg ok18)] }
def y3 : AS := { y2 with fresh := y2.fresh ++ [(e2p, sg ok214)] }
def x6 : AS := { y3 with hw := 3, pendingInputs := [], fresh := [], outbox := y3.outbox ++ [] }

def w1 : WSt := ⟨⟨[(1, 4)], [], [(e0n, 0, .op (.read 1))]⟩, [(e0n, [1])]⟩
def w2 : WSt := ⟨⟨[(1, 4)], [(e0n, 0, .intent (.op (.read 1)))], []⟩, [(e0n, [1])]⟩
def w3 : WSt := ⟨⟨[(1, 4)], [(e0n, 0, .done (.op (.read 1)) (.outcome 4)), (e0n, 0, .intent (.op (.read 1)))], []⟩, [(e0n, [1])]⟩

def sb1 : TS := ⟨0, [], [(e1n, 1, 4)]⟩
def sb2 : TS := ⟨0, [(e1n, 1, .intent 4)], []⟩
def sb3 : TS := ⟨0, [(e1n, 1, .done 4 8), (e1n, 1, .intent 4)], []⟩

def mp1 : TS := ⟨0, [], [(e2n, 2, 4)]⟩
def mp2 : TS := ⟨0, [(e2n, 2, .intent 4)], []⟩
def mp3 : TS := ⟨1, [(e2n, 2, .done 4 14), (e2n, 2, .intent 4)], []⟩

/-! ## 1–4. The Agent asks the Workspace for the Skill -/


def ΛA0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creA (some ⟨0, 0, 0, ΛA0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creA 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛA0_data : ΛA0.data = agEnc x0 := by decide

def lwA1 : List (LocalStep E D) :=
  [.compute (agEnc x1)]
def ΛA1' : LocalView E D := lrun ΛA0 lwA1
def tA1 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x1)]
def k1 : EMState Nat E D := ⟨applyPath k0.M tA1, k0.J ++ [⟨k0.η, creA, tA1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creA (some ⟨0, 0, 1, ΛA1', 0⟩) }

theorem committable_A1 : LocalExecutionAtCount ℓ 0 ΛA0 lwA1 (some ΛA1') :=
  ⟨⟨by simp [lwA1], trivial, rfl⟩, fun h => by simp [lwA1] at h⟩

theorem agent_conforms_A1 : WA.agentProgram I Ty.ag ΛA0 lwA1 :=
  ⟨⟨x0, by rw [ΛA0_data]; exact agDec_enc x0, Or.inr ⟨[], ΛA0, x0, [], [], x1, [.compute (agEnc x1)], .nil _ _,
    Or.inr (Or.inr (Or.inr ⟨[], [], 1, [], [], [(e0p, .ws (.op (.read 1)))], .refl _, ⟨rfl, rfl⟩,
      (by decide : ((([] : List (Endpoint E × Endpoint E)), (([(e0p, .ws (.op (.read 1)))] : List (Endpoint E × AReq)))) = ([], plan x0.hw x0.fresh))), no_replies _,
      keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A1.1⟩⟩, ag_cleared rfl rfl⟩

theorem realized_A1 : Execution ℓ k0.M 0 tA1 (applyPath k0.M tA1) :=
  ⟨by simp [tA1], ⟨⟨agEnc x0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creA 0 0 0 lwA1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA1) (r := some ΛA1') rfl (by decide) committable_A1
    ⟨⟨rfl, rfl⟩, realized_A1⟩ ⟨creA, realized_A1, by decide, rfl, rfl⟩ ⟨ΛA1', updR_id _, rfl⟩
    (by simp [tA1, PrescribedNames, allocatedName])


theorem ΛA1'_data : ΛA1'.data = agEnc x1 := rfl

def lwA2 : List (LocalStep E D) :=
  [.compute (agEnc x2 + sg wc), .write e0p (agEnc x2) (sg wc), .compute (agEnc x2)]
def ΛA2' : LocalView E D := lrun ΛA1' lwA2
def tA2 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x2 + sg wc), .write e0p (agEnc x2) (sg wc), .compute 0 (agEnc x2)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tA2, k1.J ++ [⟨k1.η, creA, tA2, none⟩], k1.η⟩
def s3 : S := { s2 with k := k2, right := setAt s2.right creA (some ⟨0, 0, 2, ΛA2', 0⟩) }

theorem committable_A2 : LocalExecutionAtCount ℓ 1 ΛA1' lwA2 (some ΛA2') :=
  ⟨⟨by simp [lwA2], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwA2] at h⟩

theorem agent_conforms_A2 : WA.agentProgram I Ty.ag ΛA1' lwA2 :=
  ⟨⟨x1, by rw [ΛA1'_data]; exact agDec_enc x1, Or.inr ⟨[], ΛA1', x1, [], _, x2, [.compute (agEnc x2)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨e0p, .ws (.op (.read 1)), [], wc, rfl, rfl, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [AgentWitness.outSteps]⟩, rfl, _, committable_A2.1⟩⟩, ag_cleared rfl rfl⟩

theorem realized_A2 : Execution ℓ k1.M 0 tA2 (applyPath k1.M tA2) :=
  ⟨by simp [tA2], ⟨⟨agEnc x1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨agEnc x2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step3 : CEMStep ℓ M0 s2 (.commit creA 0 0 1 lwA2) s3 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA2) (r := some ΛA2') rfl (by decide) committable_A2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A2⟩ ⟨creA, realized_A2, by decide, rfl, rfl⟩ ⟨ΛA2', updR_id _, rfl⟩
    (by simp [tA2, PrescribedNames, allocatedName])


def s4 : S := { s3 with right := setAt s3.right creA none }

theorem step4 : CEMStep ℓ M0 s3 (.release creA 0 0) s4 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 5–8. The Workspace reads the Skill within the end's scope -/


def ΛW0 : LocalView E D := observe k2 1
def s5 : S :=
  { s4 with right := setAt s4.right creW (some ⟨1, 1, 0, ΛW0, 2⟩), issued := fun y => s4.issued y ∨ y = 1 }

theorem step5 : CEMStep ℓ M0 s4 (.acquire creW 1 1) s5 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creW) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛW0_data : ΛW0.data = wsEnc w0 := by decide

def lwW1 : List (LocalStep E D) :=
  [.read e0n 0 (sg wc), .compute (wsEnc w1), .compute (wsEnc w2)]
def ΛW1' : LocalView E D := lrun ΛW0 lwW1
def tW1 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg wc), .compute 1 (wsEnc w1), .compute 1 (wsEnc w2)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tW1, k2.J ++ [⟨k2.η, creW, tW1, none⟩], k2.η⟩
def s6 : S := { s5 with k := k3, right := setAt s5.right creW (some ⟨1, 1, 1, ΛW1', 2⟩) }

theorem committable_W1 : LocalExecutionAtCount ℓ 0 ΛW0 lwW1 (some ΛW1') :=
  ⟨⟨by simp [lwW1], ⟨(by decide : ownerOf k2.M e0n = some 1), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwW1] at h⟩

theorem workspace_conforms_1 : (WW.program I Ty.ws).Translation ΛW0 lwW1 := by
  refine ⟨w0, by rw [ΛW0_data]; exact wsDec_enc w0, Or.inr ⟨lwW1.take 2, lrun ΛW0 (lwW1.take 2), w1,
    [.channel e0n (sg wc)], [], w2, [.compute (wsEnc w2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e0n, 0, .op (.read 1), [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_W1.1⟩⟩
  exact StandardProgram.Intake.channel (P := WW.program I Ty.ws) (x1 := w1) ⟨e0n, wc, rfl⟩
    ⟨e0n, wc, rfl, Or.inr ⟨0, .op (.read 1), rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_W1 : Execution ℓ k2.M 1 tW1 (applyPath k2.M tW1) :=
  ⟨by simp [tW1], ⟨⟨by decide, by decide, wsEnc w0, by decide⟩, by decide, ⟨wsEnc w0 + sg wc, by decide, trivial⟩, rfl, ⟨wsEnc w1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step6 : CEMStep ℓ M0 s5 (.commit creW 1 1 0 lwW1) s6 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tW1) (r := some ΛW1') rfl (by decide) committable_W1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_W1⟩ ⟨creW, realized_W1, by decide, rfl, rfl⟩ ⟨ΛW1', updR_id _, rfl⟩
    (by simp [tW1, PrescribedNames, allocatedName])


theorem ΛW1'_data : ΛW1'.data = wsEnc w2 := rfl

def lwW2 : List (LocalStep E D) :=
  [.compute (wsEnc w3 + sg wr), .write e0n (wsEnc w3) (sg wr), .compute (wsEnc w3)]
def ΛW2' : LocalView E D := lrun ΛW1' lwW2
def tW2 : List (GlobalStep Nat E D) :=
  [.compute 1 (wsEnc w3 + sg wr), .write e0n (wsEnc w3) (sg wr), .compute 1 (wsEnc w3)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tW2, k3.J ++ [⟨k3.η, creW, tW2, none⟩], k3.η⟩
def s7 : S := { s6 with k := k4, right := setAt s6.right creW (some ⟨1, 1, 2, ΛW2', 2⟩) }

theorem committable_W2 : LocalExecutionAtCount ℓ 1 ΛW1' lwW2 (some ΛW2') :=
  ⟨⟨by simp [lwW2], trivial, ⟨(by decide : ownerOf k2.M e0n = some 1), rfl⟩, trivial, rfl⟩, fun h => by simp [lwW2] at h⟩

theorem workspace_conforms_2 : (WW.program I Ty.ws).Translation ΛW1' lwW2 :=
  ⟨w2, by rw [ΛW1'_data]; exact wsDec_enc w2, Or.inr ⟨[], ΛW1', w2, [], _, w3, [.compute (wsEnc w3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e0n, 0, .read 1, [1], [(1, 4)], 4, rfl, by decide, List.mem_cons_self, ⟨rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_W2.1⟩⟩

theorem realized_W2 : Execution ℓ k3.M 1 tW2 (applyPath k3.M tW2) :=
  ⟨by simp [tW2], ⟨⟨wsEnc w2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨wsEnc w3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step7 : CEMStep ℓ M0 s6 (.commit creW 1 1 1 lwW2) s7 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tW2) (r := some ΛW2') rfl (by decide) committable_W2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_W2⟩ ⟨creW, realized_W2, by decide, rfl, rfl⟩ ⟨ΛW2', updR_id _, rfl⟩
    (by simp [tW2, PrescribedNames, allocatedName])


def s8 : S := { s7 with right := setAt s7.right creW none }

theorem step8 : CEMStep ℓ M0 s7 (.release creW 1 1) s8 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 9–13. The Agent reads the Skill and calls the Sandbox and the MCP tool with it -/


def ΛA2 : LocalView E D := observe k4 0
def s9 : S :=
  { s8 with right := setAt s8.right creA (some ⟨0, 2, 0, ΛA2, 4⟩), issued := fun y => s8.issued y ∨ y = 2 }

theorem step9 : CEMStep ℓ M0 s8 (.acquire creA 0 2) s9 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛA2_data : ΛA2.data = agEnc x2 := by decide

def lwA3 : List (LocalStep E D) :=
  [.read e0p 0 (sg wr), .compute (agEnc y1), .compute (agEnc x3)]
def ΛA3' : LocalView E D := lrun ΛA2 lwA3
def tA3 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg wr), .compute 0 (agEnc y1), .compute 0 (agEnc x3)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tA3, k4.J ++ [⟨k4.η, creA, tA3, none⟩], k4.η⟩
def s10 : S := { s9 with k := k5, right := setAt s9.right creA (some ⟨0, 2, 1, ΛA3', 4⟩) }

theorem committable_A3 : LocalExecutionAtCount ℓ 0 ΛA2 lwA3 (some ΛA3') :=
  ⟨⟨by simp [lwA3], ⟨(by decide : ownerOf k4.M e0p = some 0), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwA3] at h⟩

theorem agent_conforms_A3 : WA.agentProgram I Ty.ag ΛA2 lwA3 := by
  refine ⟨⟨x2, by rw [ΛA2_data]; exact agDec_enc x2, Or.inr ⟨lwA3.take 2, lrun ΛA2 (lwA3.take 2), y1,
    [.channel e0p (sg wr)], [], x3, [.compute (agEnc x3)], ?_,
    Or.inr (Or.inr (Or.inr ⟨y1.pendingInputs, [], 2, [], [], [(e1p, .run 4), (e2p, .mcp 4)], by rw [List.append_nil], ⟨rfl, rfl⟩,
      (by decide : ((([] : List (Endpoint E × Endpoint E)), (([(e1p, .run 4), (e2p, .mcp 4)] : List (Endpoint E × AReq)))) = ([], plan y1.hw y1.fresh))), no_replies _,
      keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A3.1⟩⟩,
    ag_cleared rfl rfl⟩
  exact (StandardProgram.Intake.channel (P := WA.program I Ty.ag) (x1 := y1) ⟨e0p, sg wr, rfl⟩
      ⟨e0p, sg wr, rfl, Or.inl rfl⟩ (.nil _ _))

theorem realized_A3 : Execution ℓ k4.M 0 tA3 (applyPath k4.M tA3) :=
  ⟨by simp [tA3], ⟨⟨by decide, by decide, agEnc x2, by decide⟩, by decide, ⟨agEnc x2 + sg wr, by decide, trivial⟩, rfl, ⟨agEnc y1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step10 : CEMStep ℓ M0 s9 (.commit creA 0 2 0 lwA3) s10 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA3) (r := some ΛA3') rfl (by decide) committable_A3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A3⟩ ⟨creA, realized_A3, by decide, rfl, rfl⟩ ⟨ΛA3', updR_id _, rfl⟩
    (by simp [tA3, PrescribedNames, allocatedName])


theorem ΛA3'_data : ΛA3'.data = agEnc x3 := rfl

def lwA4 : List (LocalStep E D) :=
  [.compute (agEnc x4 + sg sc), .write e1p (agEnc x4) (sg sc), .compute (agEnc x4)]
def ΛA4' : LocalView E D := lrun ΛA3' lwA4
def tA4 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x4 + sg sc), .write e1p (agEnc x4) (sg sc), .compute 0 (agEnc x4)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tA4, k5.J ++ [⟨k5.η, creA, tA4, none⟩], k5.η⟩
def s11 : S := { s10 with k := k6, right := setAt s10.right creA (some ⟨0, 2, 2, ΛA4', 4⟩) }

theorem committable_A4 : LocalExecutionAtCount ℓ 1 ΛA3' lwA4 (some ΛA4') :=
  ⟨⟨by simp [lwA4], trivial, ⟨(by decide : ownerOf k4.M e1p = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwA4] at h⟩

theorem agent_conforms_A4 : WA.agentProgram I Ty.ag ΛA3' lwA4 :=
  ⟨⟨x3, by rw [ΛA3'_data]; exact agDec_enc x3, Or.inr ⟨[], ΛA3', x3, [], _, x4, [.compute (agEnc x4)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨e1p, .run 4, [(e2p, .mcp 4)], sc, rfl, rfl, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [AgentWitness.outSteps]⟩, rfl, _, committable_A4.1⟩⟩, ag_cleared rfl rfl⟩

theorem realized_A4 : Execution ℓ k5.M 0 tA4 (applyPath k5.M tA4) :=
  ⟨by simp [tA4], ⟨⟨agEnc x3, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨agEnc x4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step11 : CEMStep ℓ M0 s10 (.commit creA 0 2 1 lwA4) s11 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA4) (r := some ΛA4') rfl (by decide) committable_A4
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A4⟩ ⟨creA, realized_A4, by decide, rfl, rfl⟩ ⟨ΛA4', updR_id _, rfl⟩
    (by simp [tA4, PrescribedNames, allocatedName])


theorem ΛA4'_data : ΛA4'.data = agEnc x4 := rfl

def lwA5 : List (LocalStep E D) :=
  [.compute (agEnc x5 + sg mc), .write e2p (agEnc x5) (sg mc), .compute (agEnc x5)]
def ΛA5' : LocalView E D := lrun ΛA4' lwA5
def tA5 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x5 + sg mc), .write e2p (agEnc x5) (sg mc), .compute 0 (agEnc x5)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tA5, k6.J ++ [⟨k6.η, creA, tA5, none⟩], k6.η⟩
def s12 : S := { s11 with k := k7, right := setAt s11.right creA (some ⟨0, 2, 3, ΛA5', 4⟩) }

theorem committable_A5 : LocalExecutionAtCount ℓ 2 ΛA4' lwA5 (some ΛA5') :=
  ⟨⟨by simp [lwA5], trivial, ⟨(by decide : ownerOf k4.M e2p = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwA5] at h⟩

theorem agent_conforms_A5 : WA.agentProgram I Ty.ag ΛA4' lwA5 :=
  ⟨⟨x4, by rw [ΛA4'_data]; exact agDec_enc x4, Or.inr ⟨[], ΛA4', x4, [], _, x5, [.compute (agEnc x5)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨e2p, .mcp 4, [], mc, rfl, rfl, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [AgentWitness.outSteps]⟩, rfl, _, committable_A5.1⟩⟩, ag_cleared rfl rfl⟩

theorem realized_A5 : Execution ℓ k6.M 0 tA5 (applyPath k6.M tA5) :=
  ⟨by simp [tA5], ⟨⟨agEnc x4, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨agEnc x5, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step12 : CEMStep ℓ M0 s11 (.commit creA 0 2 2 lwA5) s12 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA5) (r := some ΛA5') rfl (by decide) committable_A5
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A5⟩ ⟨creA, realized_A5, by decide, rfl, rfl⟩ ⟨ΛA5', updR_id _, rfl⟩
    (by simp [tA5, PrescribedNames, allocatedName])


def s13 : S := { s12 with right := setAt s12.right creA none }

theorem step13 : CEMStep ℓ M0 s12 (.release creA 0 2) s13 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 14–17. The Sandbox runs the Skill's script -/


def ΛS0 : LocalView E D := observe k7 2
def s14 : S :=
  { s13 with right := setAt s13.right creS (some ⟨2, 3, 0, ΛS0, 7⟩), issued := fun y => s13.issued y ∨ y = 3 }

theorem step14 : CEMStep ℓ M0 s13 (.acquire creS 2 3) s14 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of (cre := creS) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛS0_data : ΛS0.data = sbxEnc t0 := by decide

def lwS1 : List (LocalStep E D) :=
  [.read e1n 0 (sg sc), .compute (sbxEnc sb1), .compute (sbxEnc sb2)]
def ΛS1' : LocalView E D := lrun ΛS0 lwS1
def tS1 : List (GlobalStep Nat E D) :=
  [.read e1p 0 (sg sc), .compute 2 (sbxEnc sb1), .compute 2 (sbxEnc sb2)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tS1, k7.J ++ [⟨k7.η, creS, tS1, none⟩], k7.η⟩
def s15 : S := { s14 with k := k8, right := setAt s14.right creS (some ⟨2, 3, 1, ΛS1', 7⟩) }

theorem committable_S1 : LocalExecutionAtCount ℓ 0 ΛS0 lwS1 (some ΛS1') :=
  ⟨⟨by simp [lwS1], ⟨(by decide : ownerOf k7.M e1n = some 2), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwS1] at h⟩

theorem sandbox_conforms_1 : (WS.program I Ty.sbx).Translation ΛS0 lwS1 := by
  refine ⟨t0, by rw [ΛS0_data]; exact sbxDec_enc t0, Or.inr ⟨lwS1.take 2, lrun ΛS0 (lwS1.take 2), sb1,
    [.channel e1n (sg sc)], [], sb2, [.compute (sbxEnc sb2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e1n, 1, 4, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_S1.1⟩⟩
  exact StandardProgram.Intake.channel (P := WS.program I Ty.sbx) (x1 := sb1) ⟨e1n, sc, rfl⟩
    ⟨e1n, sc, rfl, Or.inr ⟨1, 4, rfl, ⟨trivial, .exec, rfl, trivial, (by decide : 0 < 4)⟩, rfl⟩⟩ (.nil _ _)

theorem realized_S1 : Execution ℓ k7.M 2 tS1 (applyPath k7.M tS1) :=
  ⟨by simp [tS1], ⟨⟨by decide, by decide, sbxEnc t0, by decide⟩, by decide, ⟨sbxEnc t0 + sg sc, by decide, trivial⟩, rfl, ⟨sbxEnc sb1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creS 2 3 0 lwS1) s15 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tS1) (r := some ΛS1') rfl (by decide) committable_S1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_S1⟩ ⟨creS, realized_S1, by decide, rfl, rfl⟩ ⟨ΛS1', updR_id _, rfl⟩
    (by simp [tS1, PrescribedNames, allocatedName])


theorem ΛS1'_data : ΛS1'.data = sbxEnc sb2 := rfl

def lwS2 : List (LocalStep E D) :=
  [.compute (sbxEnc sb3 + sg ok18), .write e1n (sbxEnc sb3) (sg ok18), .compute (sbxEnc sb3)]
def ΛS2' : LocalView E D := lrun ΛS1' lwS2
def tS2 : List (GlobalStep Nat E D) :=
  [.compute 2 (sbxEnc sb3 + sg ok18), .write e1n (sbxEnc sb3) (sg ok18), .compute 2 (sbxEnc sb3)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tS2, k8.J ++ [⟨k8.η, creS, tS2, none⟩], k8.η⟩
def s16 : S := { s15 with k := k9, right := setAt s15.right creS (some ⟨2, 3, 2, ΛS2', 7⟩) }

theorem committable_S2 : LocalExecutionAtCount ℓ 1 ΛS1' lwS2 (some ΛS2') :=
  ⟨⟨by simp [lwS2], trivial, ⟨(by decide : ownerOf k7.M e1n = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwS2] at h⟩

theorem sandbox_conforms_2 : (WS.program I Ty.sbx).Translation ΛS1' lwS2 :=
  ⟨sb2, by rw [ΛS1'_data]; exact sbxDec_enc sb2, Or.inr ⟨[], ΛS1', sb2, [], _, sb3, [.compute (sbxEnc sb3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e1n, 1, 4, 0, 8, rfl, ⟨⟨rfl, rfl⟩, .exec, rfl, trivial, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_S2.1⟩⟩

theorem realized_S2 : Execution ℓ k8.M 2 tS2 (applyPath k8.M tS2) :=
  ⟨by simp [tS2], ⟨⟨sbxEnc sb2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨sbxEnc sb3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step16 : CEMStep ℓ M0 s15 (.commit creS 2 3 1 lwS2) s16 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tS2) (r := some ΛS2') rfl (by decide) committable_S2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_S2⟩ ⟨creS, realized_S2, by decide, rfl, rfl⟩ ⟨ΛS2', updR_id _, rfl⟩
    (by simp [tS2, PrescribedNames, allocatedName])


def s17 : S := { s16 with right := setAt s16.right creS none }

theorem step17 : CEMStep ℓ M0 s16 (.release creS 2 3) s17 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 18–21. The MCP adapter calls its server's tool -/


def ΛP0 : LocalView E D := observe k9 3
def s18 : S :=
  { s17 with right := setAt s17.right creP (some ⟨3, 4, 0, ΛP0, 9⟩), issued := fun y => s17.issued y ∨ y = 4 }

theorem step18 : CEMStep ℓ M0 s17 (.acquire creP 3 4) s18 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide) (executable_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛP0_data : ΛP0.data = mcpEnc t0 := by decide

def lwP1 : List (LocalStep E D) :=
  [.read e2n 0 (sg mc), .compute (mcpEnc mp1), .compute (mcpEnc mp2)]
def ΛP1' : LocalView E D := lrun ΛP0 lwP1
def tP1 : List (GlobalStep Nat E D) :=
  [.read e2p 0 (sg mc), .compute 3 (mcpEnc mp1), .compute 3 (mcpEnc mp2)]
def k10 : EMState Nat E D := ⟨applyPath k9.M tP1, k9.J ++ [⟨k9.η, creP, tP1, none⟩], k9.η⟩
def s19 : S := { s18 with k := k10, right := setAt s18.right creP (some ⟨3, 4, 1, ΛP1', 9⟩) }

theorem committable_P1 : LocalExecutionAtCount ℓ 0 ΛP0 lwP1 (some ΛP1') :=
  ⟨⟨by simp [lwP1], ⟨(by decide : ownerOf k9.M e2n = some 3), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwP1] at h⟩

theorem mcp_conforms_1 : (WMc.program I Ty.mcp).Translation ΛP0 lwP1 := by
  refine ⟨t0, by rw [ΛP0_data]; exact mcpDec_enc t0, Or.inr ⟨lwP1.take 2, lrun ΛP0 (lwP1.take 2), mp1,
    [.channel e2n (sg mc)], [], mp2, [.compute (mcpEnc mp2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨e2n, 2, 4, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_P1.1⟩⟩
  exact StandardProgram.Intake.channel (P := WMc.program I Ty.mcp) (x1 := mp1) ⟨e2n, mc, rfl⟩
    ⟨e2n, mc, rfl, Or.inr ⟨2, 4, rfl, ⟨trivial, .fetch, rfl, trivial, trivial⟩, rfl⟩⟩ (.nil _ _)

theorem realized_P1 : Execution ℓ k9.M 3 tP1 (applyPath k9.M tP1) :=
  ⟨by simp [tP1], ⟨⟨by decide, by decide, mcpEnc t0, by decide⟩, by decide, ⟨mcpEnc t0 + sg mc, by decide, trivial⟩, rfl, ⟨mcpEnc mp1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step19 : CEMStep ℓ M0 s18 (.commit creP 3 4 0 lwP1) s19 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tP1) (r := some ΛP1') rfl (by decide) committable_P1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_P1⟩ ⟨creP, realized_P1, by decide, rfl, rfl⟩ ⟨ΛP1', updR_id _, rfl⟩
    (by simp [tP1, PrescribedNames, allocatedName])


theorem ΛP1'_data : ΛP1'.data = mcpEnc mp2 := rfl

def lwP2 : List (LocalStep E D) :=
  [.compute (mcpEnc mp3 + sg ok214), .write e2n (mcpEnc mp3) (sg ok214), .compute (mcpEnc mp3)]
def ΛP2' : LocalView E D := lrun ΛP1' lwP2
def tP2 : List (GlobalStep Nat E D) :=
  [.compute 3 (mcpEnc mp3 + sg ok214), .write e2n (mcpEnc mp3) (sg ok214), .compute 3 (mcpEnc mp3)]
def k11 : EMState Nat E D := ⟨applyPath k10.M tP2, k10.J ++ [⟨k10.η, creP, tP2, none⟩], k10.η⟩
def s20 : S := { s19 with k := k11, right := setAt s19.right creP (some ⟨3, 4, 2, ΛP2', 9⟩) }

theorem committable_P2 : LocalExecutionAtCount ℓ 1 ΛP1' lwP2 (some ΛP2') :=
  ⟨⟨by simp [lwP2], trivial, ⟨(by decide : ownerOf k9.M e2n = some 3), rfl⟩, trivial, rfl⟩, fun h => by simp [lwP2] at h⟩

theorem mcp_conforms_2 : (WMc.program I Ty.mcp).Translation ΛP1' lwP2 :=
  ⟨mp2, by rw [ΛP1'_data]; exact mcpDec_enc mp2, Or.inr ⟨[], ΛP1', mp2, [], _, mp3, [.compute (mcpEnc mp3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e2n, 2, 4, 1, 14, rfl, ⟨⟨rfl, rfl⟩, .fetch, rfl, trivial, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_P2.1⟩⟩

theorem realized_P2 : Execution ℓ k10.M 3 tP2 (applyPath k10.M tP2) :=
  ⟨by simp [tP2], ⟨⟨mcpEnc mp2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨mcpEnc mp3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step20 : CEMStep ℓ M0 s19 (.commit creP 3 4 1 lwP2) s20 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tP2) (r := some ΛP2') rfl (by decide) committable_P2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_P2⟩ ⟨creP, realized_P2, by decide, rfl, rfl⟩ ⟨ΛP2', updR_id _, rfl⟩
    (by simp [tP2, PrescribedNames, allocatedName])


def s21 : S := { s20 with right := setAt s20.right creP none }

theorem step21 : CEMStep ℓ M0 s20 (.release creP 3 4) s21 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 22–24. The Agent reads both results and takes its final step -/


def ΛA5 : LocalView E D := observe k11 0
def s22 : S :=
  { s21 with right := setAt s21.right creA (some ⟨0, 5, 0, ΛA5, 11⟩), issued := fun y => s21.issued y ∨ y = 5 }

theorem step22 : CEMStep ℓ M0 s21 (.acquire creA 0 5) s22 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛA5_data : ΛA5.data = agEnc x5 := by decide

def lwA6 : List (LocalStep E D) :=
  [.read e1p 0 (sg ok18), .compute (agEnc y2), .read e2p 0 (sg ok214), .compute (agEnc y3), .compute (agEnc x6)]
def ΛA6' : LocalView E D := lrun ΛA5 lwA6
def tA6 : List (GlobalStep Nat E D) :=
  [.read e1n 0 (sg ok18), .compute 0 (agEnc y2), .read e2n 0 (sg ok214), .compute 0 (agEnc y3), .compute 0 (agEnc x6)]
def k12 : EMState Nat E D := ⟨applyPath k11.M tA6, k11.J ++ [⟨k11.η, creA, tA6, none⟩], k11.η⟩
def s23 : S := { s22 with k := k12, right := setAt s22.right creA (some ⟨0, 5, 1, ΛA6', 11⟩) }

theorem committable_A6 : LocalExecutionAtCount ℓ 0 ΛA5 lwA6 (some ΛA6') :=
  ⟨⟨by simp [lwA6], ⟨(by decide : ownerOf k11.M e1p = some 0), by decide⟩, trivial, ⟨(by decide : ownerOf k11.M e2p = some 0), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwA6] at h⟩

theorem agent_conforms_A6 : WA.agentProgram I Ty.ag ΛA5 lwA6 := by
  refine ⟨⟨x5, by rw [ΛA5_data]; exact agDec_enc x5, Or.inr ⟨lwA6.take 4, lrun ΛA5 (lwA6.take 4), y3,
    [.channel e1p (sg ok18), .channel e2p (sg ok214)], [], x6, [.compute (agEnc x6)], ?_,
    Or.inr (Or.inr (Or.inr ⟨y3.pendingInputs, [], 3, [], [], [], by rw [List.append_nil], ⟨rfl, rfl⟩,
      (by decide : ((([] : List (Endpoint E × Endpoint E)), (([] : List (Endpoint E × AReq)))) = ([], plan y3.hw y3.fresh))), no_replies _,
      keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A6.1⟩⟩,
    ag_cleared rfl rfl⟩
  exact (StandardProgram.Intake.channel (P := WA.program I Ty.ag) (x1 := y2) ⟨e1p, sg ok18, rfl⟩
      ⟨e1p, sg ok18, rfl, Or.inl rfl⟩ (StandardProgram.Intake.channel (P := WA.program I Ty.ag) (x1 := y3) ⟨e2p, sg ok214, rfl⟩
      ⟨e2p, sg ok214, rfl, Or.inl rfl⟩ (.nil _ _)))

theorem realized_A6 : Execution ℓ k11.M 0 tA6 (applyPath k11.M tA6) :=
  ⟨by simp [tA6], ⟨⟨by decide, by decide, agEnc x5, by decide⟩, by decide, ⟨agEnc x5 + sg ok18, by decide, trivial⟩, rfl, ⟨by decide, by decide, agEnc y2, by decide⟩, by decide, ⟨agEnc y2 + sg ok214, by decide, trivial⟩, rfl, ⟨agEnc y3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step23 : CEMStep ℓ M0 s22 (.commit creA 0 5 0 lwA6) s23 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA6) (r := some ΛA6') rfl (by decide) committable_A6
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, realized_A6⟩ ⟨creA, realized_A6, by decide, rfl, rfl⟩ ⟨ΛA6', updR_id _, rfl⟩
    (by simp [tA6, PrescribedNames, allocatedName])


def s24 : S := { s23 with right := setAt s23.right creA none }

theorem step24 : CEMStep ℓ M0 s23 (.release creA 0 5) s24 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## Conformance and type stability -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creA ∨ c = creW ∨ c = creS ∨ c = creP

theorem decM_ag {Λ : LocalView E D} {x : AS} (h : Λ.data = agEnc x) :
    (MessageMultiset.theOnly Λ.data).bind decM = some ⟨.ag, x⟩ := by
  rw [h]
  show ((MessageMultiset.theOnly (MessageMultiset.single (encAgMsg x))).bind decM) = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  show (decAgMsg (encAgMsg x)).map _ = _
  rw [decAgMsg_enc]; rfl

theorem decM_ws {Λ : LocalView E D} {x : WSt} (h : Λ.data = wsEnc x) :
    (MessageMultiset.theOnly Λ.data).bind decM = some ⟨.ws, x⟩ := by rw [h]; rfl
theorem decM_sbx {Λ : LocalView E D} {x : TS} (h : Λ.data = sbxEnc x) :
    (MessageMultiset.theOnly Λ.data).bind decM = some ⟨.sbx, x⟩ := by rw [h]; rfl
theorem decM_mcp {Λ : LocalView E D} {x : TS} (h : Λ.data = mcpEnc x) :
    (MessageMultiset.theOnly Λ.data).bind decM = some ⟨.mcp, x⟩ := by rw [h]; rfl

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (agEnc x0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.ag, x0, decM_ag (Λ := { observe k0 0 with data := agEnc x0 }) rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (wsEnc w0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.ws, w0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h2 : M0.2.lookup 2 = some (sbxEnc t0) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.sbx, t0, rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h3 : M0.2.lookup 3 = some (mcpEnc t0) := by decide
    rw [h3] at hd; cases hd
    exact ⟨.mcp, t0, rfl, trivial, ⟨rfl, rfl⟩⟩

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

theorem ag_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : WA.agentProgram I Ty.ag Λ lw) :
    I.program .ag Λ lw := by rw [ag_program_eq]; exact h
theorem ws_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WW.program I Ty.ws).Translation Λ lw) :
    I.program .ws Λ lw := by rw [ws_program_eq]; exact h
theorem sbx_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WS.program I Ty.sbx).Translation Λ lw) :
    I.program .sbx Λ lw := by rw [sbx_program_eq]; exact h
theorem mcp_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WMc.program I Ty.mcp).Translation Λ lw) :
    I.program .mcp Λ lw := by rw [mcp_program_eq]; exact h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s24 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (decM_ag ΛA0_data) (ag_prog agent_conforms_A1)) <|
  .step (conformingStep_of_commit step3 rfl (decM_ag ΛA1'_data) (ag_prog agent_conforms_A2)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step5 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step6 rfl (decM_ws ΛW0_data) (ws_prog workspace_conforms_1)) <|
  .step (conformingStep_of_commit step7 rfl (decM_ws ΛW1'_data) (ws_prog workspace_conforms_2)) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step10 rfl (decM_ag ΛA2_data) (ag_prog agent_conforms_A3)) <|
  .step (conformingStep_of_commit step11 rfl (decM_ag ΛA3'_data) (ag_prog agent_conforms_A4)) <|
  .step (conformingStep_of_commit step12 rfl (decM_ag ΛA4'_data) (ag_prog agent_conforms_A5)) <|
  .step (conformingStep_of_not_commit step13 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step15 rfl (decM_sbx ΛS0_data) (sbx_prog sandbox_conforms_1)) <|
  .step (conformingStep_of_commit step16 rfl (decM_sbx ΛS1'_data) (sbx_prog sandbox_conforms_2)) <|
  .step (conformingStep_of_not_commit step17 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step18 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step19 rfl (decM_mcp ΛP0_data) (mcp_prog mcp_conforms_1)) <|
  .step (conformingStep_of_commit step20 rfl (decM_mcp ΛP1'_data) (mcp_prog mcp_conforms_2)) <|
  .step (conformingStep_of_not_commit step21 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step22 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step23 rfl (decM_ag ΛA5_data) (ag_prog agent_conforms_A6)) <|
  .single (conformingStep_of_not_commit step24 (fun _ _ _ _ _ h => by cases h))

/-- S-1 on the run: every executor holds data of the type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k12.J).executor b = some c → Conforming c → k12.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k12.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creA 0 0, s1⟩,
   ⟨s1, .commit creA 0 0 0 lwA1, s2⟩,
   ⟨s2, .commit creA 0 0 1 lwA2, s3⟩,
   ⟨s3, .release creA 0 0, s4⟩,
   ⟨s4, .acquire creW 1 1, s5⟩,
   ⟨s5, .commit creW 1 1 0 lwW1, s6⟩,
   ⟨s6, .commit creW 1 1 1 lwW2, s7⟩,
   ⟨s7, .release creW 1 1, s8⟩,
   ⟨s8, .acquire creA 0 2, s9⟩,
   ⟨s9, .commit creA 0 2 0 lwA3, s10⟩,
   ⟨s10, .commit creA 0 2 1 lwA4, s11⟩,
   ⟨s11, .commit creA 0 2 2 lwA5, s12⟩,
   ⟨s12, .release creA 0 2, s13⟩,
   ⟨s13, .acquire creS 2 3, s14⟩,
   ⟨s14, .commit creS 2 3 0 lwS1, s15⟩,
   ⟨s15, .commit creS 2 3 1 lwS2, s16⟩,
   ⟨s16, .release creS 2 3, s17⟩,
   ⟨s17, .acquire creP 3 4, s18⟩,
   ⟨s18, .commit creP 3 4 0 lwP1, s19⟩,
   ⟨s19, .commit creP 3 4 1 lwP2, s20⟩,
   ⟨s20, .release creP 3 4, s21⟩,
   ⟨s21, .acquire creA 0 5, s22⟩,
   ⟨s22, .commit creA 0 5 0 lwA6, s23⟩,
   ⟨s23, .release creA 0 5, s24⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15, rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22, rfl, step23, rfl, step24, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The contracts on the run (applications of the general theorems) -/

theorem agent_programs : SatisfiedThroughout (fun h => ∀ c ∈ h, WA.agentProgram I Ty.ag c.view c.steps) creA tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s1.right creA = some ⟨0, 0, 0, ΛA0, 0⟩))
    exact agent_conforms_A1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s2.right creA = some ⟨0, 0, 1, ΛA1', 0⟩))
    exact agent_conforms_A2
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s9.right creA = some ⟨0, 2, 0, ΛA2, 4⟩))
    exact agent_conforms_A3
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s10.right creA = some ⟨0, 2, 1, ΛA3', 4⟩))
    exact agent_conforms_A4
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s11.right creA = some ⟨0, 2, 2, ΛA4', 4⟩))
    exact agent_conforms_A5
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s22.right creA = some ⟨0, 5, 0, ΛA5, 11⟩))
    exact agent_conforms_A6

theorem workspace_programs : SatisfiedThroughout (fun h => ∀ c ∈ h, (WW.program I Ty.ws).Translation c.view c.steps) creW tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s5.right creW = some ⟨1, 1, 0, ΛW0, 2⟩))
    exact workspace_conforms_1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s6.right creW = some ⟨1, 1, 1, ΛW1', 2⟩))
    exact workspace_conforms_2

theorem sandbox_programs : SatisfiedThroughout (fun h => ∀ c ∈ h, (WS.program I Ty.sbx).Translation c.view c.steps) creS tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creS = some ⟨2, 3, 0, ΛS0, 7⟩))
    exact sandbox_conforms_1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s15.right creS = some ⟨2, 3, 1, ΛS1', 7⟩))
    exact sandbox_conforms_2

theorem mcp_programs : SatisfiedThroughout (fun h => ∀ c ∈ h, (WMc.program I Ty.mcp).Translation c.view c.steps) creP tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s18.right creP = some ⟨3, 4, 0, ΛP0, 9⟩))
    exact mcp_conforms_1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s19.right creP = some ⟨3, 4, 1, ΛP1', 9⟩))
    exact mcp_conforms_2

theorem agent_creation (t : Nat) (d : D) (hd : creationData M0 (stateAt M0 tr t).k.J creA = some d) : d = agEnc x0 :=
  Option.some.inj (hd.symm.trans (by decide : M0.2.lookup 0 = some (agEnc x0)))

/-- **SEL5 A1–A2 on the run** (`AgentWitness.satisfies_contract_throughout`). -/
theorem agent_satisfies_contract_throughout : SatisfiedThroughout (fun h => WA.agent.Contract h) creA tr :=
  AgentWitness.satisfies_contract_throughout (I := I) (τ := Ty.ag) coreRun valid_M0 agDec_enc
    (fun t _ d hd => by rw [agent_creation t d hd]; exact ⟨x0, agDec_enc x0, rfl, rfl⟩) agent_programs

theorem harnessCallFree : WA.HarnessCallFree := by
  rintro _ _ _ _ ⟨_, rfl⟩ p v hm
  exact absurd hm List.not_mem_nil

/-- **SEL5 A3 on the run** (`AgentWitness.calls_keyed`): the Workspace, Sandbox and MCP calls
    carry distinct program-managed keys. -/
theorem agent_calls_keyed (t : Nat) (ht : t ≤ tr.length) {j k : Nat}
    {cmj cmk : CommittedExecution E D} (hj : (retainedHistory creA (tr.take t))[j]? = some cmj)
    (hk : (retainedHistory creA (tr.take t))[k]? = some cmk) {c c' : Endpoint E} {μ μ' : Msg} {κ : Nat} {q q' : AReq}
    (hw1 : WritesMessage cmj c μ) (hc1 : aprotocol.call μ = some (κ, q))
    (hw2 : WritesMessage cmk c' μ') (hc2 : aprotocol.call μ' = some (κ, q')) : j = k ∧ c = c' ∧ q = q' := by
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

/-- The Workspace contract on the empty history. -/
theorem workspace_contract_nil : WW.service.Contract [] where
  tool := ToolWitness.contract_nil _
  scopesDecode := fun _ h => absurd h List.not_mem_nil
  kept := fun _ h => absurd h List.not_mem_nil
  narrowing := fun k _ hk => by simp at hk
  operations := fun _ h => absurd h List.not_mem_nil
  attachment := fun _ h => absurd h List.not_mem_nil

/-- **SEL7 (T0–T3, W0–W3) on the run for the Workspace** (`WorkspaceWitness.satisfies_contract`),
    on its retained history at every prefix: the Skill is read only within the end's scope. -/
theorem workspace_satisfies_contract_throughout : SatisfiedThroughout (fun h => WW.service.Contract h) creW tr := by
  intro t ht
  have hl := retained_linked coreRun valid_M0 t ht creW
  have hB := workspace_programs t ht
  cases hh : retainedHistory creW (tr.take t) with
  | nil => exact workspace_contract_nil
  | cons c h' =>
    rw [hh] at hl hB
    have hd := hl.1
    have hd' : c.view.data = wsEnc w0 :=
      Option.some.inj (hd.symm.trans (by decide : M0.2.lookup 1 = some (wsEnc w0)))
    have h0 : WW.decode c.view.data = some w0 := by rw [hd']; exact wsDec_enc w0
    exact WorkspaceWitness.satisfies_contract wsDec_enc h0 rfl rfl (hd ▸ hl) hB wsReplies

/-- **SEL4 T0–T3 on the run for the Sandbox** (`ToolWitness.satisfies_contract_throughout`). -/
theorem sandbox_satisfies_contract_throughout : SatisfiedThroughout (fun h => WS.tool.Contract h) creS tr := by
  refine ToolWitness.satisfies_contract_throughout (I := I) (τ := Ty.sbx) coreRun valid_M0 sReplies sbxDec_enc ?_
    sandbox_programs
  intro t _ d hd
  have hd' : d = sbxEnc t0 := Option.some.inj (hd.symm.trans (by decide : M0.2.lookup 2 = some (sbxEnc t0)))
  subst hd'
  exact ⟨t0, sbxDec_enc t0, rfl, rfl⟩

/-- **SEL4 T0–T3 on the run for the MCP adapter** (`ToolWitness.satisfies_contract_throughout`). -/
theorem mcp_satisfies_contract_throughout : SatisfiedThroughout (fun h => WMc.tool.Contract h) creP tr := by
  refine ToolWitness.satisfies_contract_throughout (I := I) (τ := Ty.mcp) coreRun valid_M0 mReplies mcpDec_enc ?_
    mcp_programs
  intro t _ d hd
  have hd' : d = mcpEnc t0 := Option.some.inj (hd.symm.trans (by decide : M0.2.lookup 3 = some (mcpEnc t0)))
  subst hd'
  exact ⟨t0, mcpDec_enc t0, rfl, rfl⟩

/-- **D8 for the Sandbox**: its description is sound (`ToolWitness.described_sound`). -/
theorem sandbox_described : OS.Sound WS.tool := ToolWitness.described_sound OS WS0

/-- **D8 for the MCP adapter**: its description is sound (`ToolWitness.described_sound`).
    Whether the MCP server's results are those of `𝓕` (`H_MCP`) stays an external hypothesis. -/
theorem mcp_described : OM.Sound WMc.tool := ToolWitness.described_sound OM WM0

/-- D7 Pu1 for the run's Agent (`AgentWitness.no_external_input`). -/
theorem agent_pure : ∀ (Λ : LocalView E D) x wi Λk xk evs, (WA.program I Ty.ag).Intake Λ x wi Λk xk evs →
    ∀ e ∈ evs, ∃ p m, e = .channel p m :=
  fun _ _ _ _ _ _ h => AgentWitness.no_external_input h

/-! ## Computed on the run -/

/-- Computed: the Workspace's initial data satisfy SEL7's initial-state condition for the
    Agent's end: the scope record decodes and names only `e₀⁻`. -/
theorem initial_scopes : WW.service.InitialScopes (wsEnc w0) [e0n] := by
  refine ⟨fun p => findKey p w0.scopes, ?_, fun e σ h => ?_⟩
  · change (WW.decode (wsEnc w0)).map (fun x p => findKey p x.scopes) = _
    rw [show WW.decode (wsEnc w0) = some w0 from wsDec_enc w0]; rfl
  by_cases he : e = e0n
  · subst he; exact List.mem_cons_self
  · simp only [w0] at h
    rw [findKey_cons_ne _ _ (Ne.symm he)] at h
    cases h

/-- Computed: the Skill (file `1`, content `4`) is read within the scope `{1}` of the Agent's
    end, and its content feeds the Agent's next step: the Sandbox run and the MCP call both
    carry `4`. -/
theorem skill_feeds_next_step : w3.tool.record.head? = some (e0n, 0, .done (.op (.read 1)) (.outcome 4)) ∧
    scopes.within (.read 1) [1] ∧ x3.outbox = [(e1p, .run 4), (e2p, .mcp 4)] ∧ plan 1 y1.fresh = x3.outbox := by
  refine ⟨rfl, List.mem_cons_self, rfl, by decide⟩

/-- Computed: both results reach the Agent (`2·4 = 8` from the Sandbox, `4 + 10 = 14` from the
    MCP tool), and its final step consumes them. -/
theorem results_read : (observe k11 0).incoming e1p = sg ok18 ∧ (observe k11 0).incoming e2p = sg ok214 ∧
    x6.hw = 3 ∧ x6.pendingInputs = [] :=
  ⟨by decide, by decide, rfl, rfl⟩

end Entelia.SEL.Runs.AgenticFiles
