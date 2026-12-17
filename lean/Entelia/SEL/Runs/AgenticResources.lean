/-
  Entelia-SEL — Realization run the agentic runs resources (`spec/sel.md`
  the acceptance runs): the Model Provider bound once through a registry, three inferences over the
  binding

  A supplement to `Agentic.lean` (Worker replacement, purity) for the part of the agentic runs row "a
  pure Agent binds the Model Provider once and makes three inferences". The three inferences
  are keyed invocations of one long-lived Model service over the binding, not provisionings
  (provisioning per inference is the optional one-shot pattern, `spec/sel.md` model and Tool patterns). The
  Skill, the Workspace, the Sandbox and MCP are in `AgenticFiles.lean`.

  A Concrete Execution Model instance with three types, all Standard Programs:
  * the pure Agent witness (the pure standard Agent, `AgentWitness`): work state `h = (phase, binding)`;
    `𝓕_A(h, ι, h', outs) ⟺ h' = stepH(h, ι) ∧ outs = []`, where `stepH` advances the phase and
    keeps the binding, or reads it from a resolve reply among the inputs; its further outputs
    ask, at phase `0`, `resolve(model, 1)` through the RegistryRef's end `e₀⁺`, at phase `1`
    the inference `5` through the binding, at phases `2` and `3` an inference on the result
    just read through the same binding; RegistryRef `Endpoint(e₀⁺)`;
  * the standard registry witness (the standard registry to hierarchical resolution,
    `StandardRegistryWitness`) with the entry `model ↦ e₁⁺`, no environment, every resolve accepted, no
    migration;
  * the Model Provider, the generic Tool witness (the Tool contract) with
    `𝓕_M(s, q, s', r) ⟺ s' = s + 1 ∧ r = q + 1`, non-repeatable.
  As in `Agentic.lean`, a multiset in the Agent's state is encoded as the chain of its
  elements sorted by an injective serialization of messages into `List ℕ` (a witness choice of
  this run, not an SEL concept).

  The initial configuration (a configuration provisioning reaches; the bootstrap run shows provisioning by
  configuration): the Agent `a` (`0`), the registry `R` (`1`) and the Model Provider `m`
  (`2`), with channels `e₀` (`a` holds `e₀⁺`, `R` holds `e₀⁻`) and `e₁` (`R` holds `e₁⁺`, its
  table entry, `m` holds `e₁⁻`). The run (34 Concrete Execution Model transitions):
  1–4. `a` takes the `𝓕_A` step of phase `0`, issues `call(0, resolve(model, 1))` under its
     key `0` through `e₀⁺`, and releases;
  5–7. `R` reads the resolve and answers with a fresh binding: a dup across `e₁⁺` allocating
     `g = (1, 0, 3)` (`m` receives `g⁻`), the new end `g⁺` moved over `e₀⁻` to `a`, and the
     reply `reply(0, ok(bound g⁺))`;
  8–11. `a` reads the reply, takes the `𝓕_A` step that keeps `g⁺` in its work state, and
     issues the inference `icall(1, 5)` through `g⁺`;
  12–15. `m` reads it through `g⁻`, records the intent and answers `ok(1, 6)`;
  16–19. `a` reads `6` and issues `icall(2, 6)` through `g⁺`; 20–23. `m` answers `ok(2, 7)`;
  24–27. `a` reads `7` and issues `icall(3, 7)`; 28–31. `m` answers `ok(3, 8)`;
  32–34. `a` reads `8` and takes its final step.

  Computed on the run: `resolved_once` (the Agent's commits write one resolve through `e₀⁺`
  and then only inferences through `g⁺`, keys `0`–`3`), `binding_connects_model`,
  `binding_kept`, `three_inferences`. Applications of the general theorems: program refinement (`programs`),
  type stability (`typed_run`), the Agent contract (`agent_satisfies_contract_throughout`), caller discipline
  (`agent_calls_keyed`), Pu1 (`agent_pure`), the standard registry contract
  (`registry_satisfies_contract_throughout`) and the Tool contract for the Model Provider
  (`model_satisfies_contract_throughout`), each on the retained history at every prefix.

  The Agent learns the binding from the reply's content and owns `g⁺` because the registry
  moved it; nothing in the Agent witness is specific to bindings: the endpoint is an ordinary
  value of `𝓕_A`'s work state, and the request endpoint of a further output.
-/

import Entelia.SEL.Witness.Agent
import Entelia.SEL.Witness.StandardRegistry
import Entelia.SEL.Runs.Support

namespace Entelia.SEL.Runs.AgenticResources

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness Entelia.SEL Entelia.SEL.Witness

deriving instance DecidableEq for Entelia.SEL.Tool.Entry
deriving instance DecidableEq for Entelia.SEL.Witness.ToolState
deriving instance DecidableEq for Entelia.SEL.Resolution
deriving instance DecidableEq for Entelia.SEL.Call.Outcome
deriving instance DecidableEq for Entelia.SEL.StandardRegistry.Migration

abbrev E := ChannelName Nat Nat
abbrev TS := ToolState Nat E Nat Nat Nat

/-! ## Names, requests and registry fields -/

/-- The one name the run resolves: the Model Provider's. -/
inductive Nm where
  | model
  deriving DecidableEq

/-- Listing filters have decidable equality: `Nm × Option Unit` is finite. -/
instance : DecidableEq (Nm → Option Unit → Bool) := fun f g =>
  if h : f .model none = g .model none ∧ f .model (some ()) = g .model (some ()) then
    isTrue (funext fun n => funext fun o => by
      obtain ⟨h1, h2⟩ := h
      cases n <;> cases o <;> assumption)
  else isFalse (fun e => h (by subst e; exact ⟨rfl, rfl⟩))

abbrev Out := Call.Outcome (Resolution E)

/-- The Agent's requests: a resolve `resolve(n, k)` to its registry, an inference `q`. -/
inductive AReq where
  | res (n : Nm) (k : Nat)
  | inf (q : Nat)
  deriving DecidableEq

/-- The Agent's work state: its phase and the binding it holds, once read. -/
abbrev HW := Nat × Option (Endpoint E)

/-- The fields of a registry state that hold no message. -/
structure RC where
  table : List (Nm × Endpoint E)
  descriptions : List (Nm × Unit)
  reserved : List (Endpoint E)
  env : Option (RegistryRef E)
  admin : List (Endpoint E)
  members : List (Endpoint E)
  registryMembers : List (Endpoint E)
  forwards : List (Nat × (Endpoint E × Nat × Nm))
  nextKey : Nat
  offered : List (E × (Endpoint E × Endpoint E))
  consented : List (E × (Endpoint E × Endpoint E))
  migrateRequests : List (Endpoint E)
  offersReceived : List (E × Endpoint E × Endpoint E)
  consentsReceived : List (E × Endpoint E × Endpoint E)
  reads : Nat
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

def nmC : Code Nm where
  ser _ := [0]
  pre a b r s h := by cases a; cases b; simp_all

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

def areqC : Code AReq where
  ser
    | .res _ k => [0, k]
    | .inf q => [1, q]
  pre a b r s h := by
    cases a with
    | res n k => cases b with
      | res n' k' => cases n; cases n'; simp_all
      | inf _ => simp_all
    | inf q => cases b <;> simp_all

def outboxC : Code (List (Endpoint E × AReq)) := listC (prodC epC areqC)

def hwC : Code HW := prodC natC (optC epC)

def boolsC : Code (List Bool) := listC boolC

def outC : Code Out where
  ser
    | .ok (.bound g) => 0 :: epC.ser g
    | .ok .refused => [1]
    | .ok .notFound => [2]
    | .uncertain => [3]
  pre a b r s h := by
    rcases a with (g | _ | _) | _ <;> rcases b with (g' | _ | _) | _ <;>
      simp only [List.cons_append, List.cons.injEq, List.nil_append] at h <;>
      first
      | (simp at h; done)
      | exact ⟨rfl, h.2⟩
      | (obtain ⟨rfl, rfl⟩ := epC.pre _ _ _ _ h.2; exact ⟨rfl, rfl⟩)

def migC : Code (StandardRegistry.Migration E E) where
  ser
    | .offer μ e => 0 :: (chanC.ser μ ++ epC.ser e)
    | .consent μ e => 1 :: (chanC.ser μ ++ epC.ser e)
    | .moved μ e => 2 :: (chanC.ser μ ++ epC.ser e)
  pre a b r s h := by
    cases a <;> cases b <;> simp only [List.cons_append, List.cons.injEq, List.append_assoc] at h <;>
      first
      | (simp at h; done)
      | (obtain ⟨-, h1⟩ := h
         obtain ⟨rfl, h2⟩ := chanC.pre _ _ _ _ h1
         obtain ⟨rfl, rfl⟩ := epC.pre _ _ _ _ h2
         exact ⟨rfl, rfl⟩)

def rcC : Code RC :=
  mapC (fun c => (c.table, c.descriptions, c.reserved, c.env, c.admin, c.members, c.registryMembers, c.forwards, c.nextKey, c.offered, c.consented, c.migrateRequests, c.offersReceived, c.consentsReceived, c.reads))
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩) (fun _ => rfl)
    (prodC (listC (prodC nmC epC)) ((prodC (listC (prodC nmC unitC)) ((prodC (listC epC) ((prodC (optC refC) ((prodC (listC epC) ((prodC (listC epC) ((prodC (listC epC) ((prodC (listC (prodC natC (prodC epC (prodC natC nmC)))) ((prodC (natC) ((prodC (listC (prodC chanC (prodC epC epC))) ((prodC (listC (prodC chanC (prodC epC epC))) ((prodC (listC epC) ((prodC (listC (prodC chanC (prodC epC epC))) ((prodC (listC (prodC chanC (prodC epC epC))) (natC))))))))))))))))))))))))))))

/-! ## Messages -/

inductive Msg where
  | ag (hw : HW) (pend : Msg) (fresh : Msg) (tasks : List (Endpoint E × Nat)) (ref : RegistryRef E) (outbox : List (Endpoint E × AReq)) (nextKey : Nat)
  | pnil
  | pcons (p : Endpoint E) (bag : Msg) (rest : Msg)
  | bnil
  | bcons (μ : Msg) (rest : Msg)
  | model (x : TS)
  | icall (κ : Nat) (q : Nat)
  | ok (κ : Nat) (r : Nat)
  | unc (κ : Nat)
  | reg (c : RC) (p : Msg) (rs : Msg)
  | pnone
  | presolve (ρ : Endpoint E) (κ : Nat) (n : Nm) (k : Nat)
  | panswer (κ : Nat) (out : Out)
  | pgrant (ρ : Endpoint E)
  | pmember (p : Endpoint E)
  | pattach (e : Endpoint E)
  | pregistered (ρ : Endpoint E) (m : Msg)
  | punregister (ρ : Endpoint E) (m : Msg) (n : Nm)
  | plookup (ρ : Endpoint E) (m : Msg) (n : Nm)
  | plist (ρ : Endpoint E) (κ : Nat) (bs : List Bool)
  | pmembers (ρ : Endpoint E) (κ : Nat)
  | pleave (p : Endpoint E)
  | pcreate (ρ : Endpoint E) (m : Msg) (n : Nm) (i : Nat)
  | rnil
  | rcons (n : Nm) (m : Msg) (k : Nat) (rest : Msg)
  | call (κ : Nat) (n : Nm) (k : Nat)
  | reply (κ : Nat) (out : Out)
  | mig (m : StandardRegistry.Migration E E)
  | admin (e : Endpoint E)
  | other
  deriving DecidableEq

def ser : Msg → List Nat
  | .ag a_hw a_pend a_fresh a_tasks a_ref a_outbox a_nextKey => 0 :: (hwC.ser a_hw ++ ser a_pend ++ ser a_fresh ++ tasksC.ser a_tasks ++ refC.ser a_ref ++ outboxC.ser a_outbox ++ natC.ser a_nextKey)
  | .pnil => [1]
  | .pcons a_p a_bag a_rest => 2 :: (epC.ser a_p ++ ser a_bag ++ ser a_rest)
  | .bnil => [3]
  | .bcons a_μ a_rest => 4 :: (ser a_μ ++ ser a_rest)
  | .model a_x => 5 :: (tsC.ser a_x)
  | .icall a_κ a_q => 6 :: (natC.ser a_κ ++ natC.ser a_q)
  | .ok a_κ a_r => 7 :: (natC.ser a_κ ++ natC.ser a_r)
  | .unc a_κ => 8 :: (natC.ser a_κ)
  | .reg a_c a_p a_rs => 9 :: (rcC.ser a_c ++ ser a_p ++ ser a_rs)
  | .pnone => [10]
  | .presolve a_ρ a_κ a_n a_k => 11 :: (epC.ser a_ρ ++ natC.ser a_κ ++ nmC.ser a_n ++ natC.ser a_k)
  | .panswer a_κ a_out => 12 :: (natC.ser a_κ ++ outC.ser a_out)
  | .pgrant a_ρ => 13 :: (epC.ser a_ρ)
  | .pmember a_p => 14 :: (epC.ser a_p)
  | .pattach a_e => 15 :: (epC.ser a_e)
  | .pregistered a_ρ a_m => 16 :: (epC.ser a_ρ ++ ser a_m)
  | .punregister a_ρ a_m a_n => 17 :: (epC.ser a_ρ ++ ser a_m ++ nmC.ser a_n)
  | .plookup a_ρ a_m a_n => 18 :: (epC.ser a_ρ ++ ser a_m ++ nmC.ser a_n)
  | .plist a_ρ a_κ a_bs => 19 :: (epC.ser a_ρ ++ natC.ser a_κ ++ boolsC.ser a_bs)
  | .pmembers a_ρ a_κ => 20 :: (epC.ser a_ρ ++ natC.ser a_κ)
  | .pleave a_p => 21 :: (epC.ser a_p)
  | .rnil => [22]
  | .rcons a_n a_m a_k a_rest => 23 :: (nmC.ser a_n ++ ser a_m ++ natC.ser a_k ++ ser a_rest)
  | .call a_κ a_n a_k => 24 :: (natC.ser a_κ ++ nmC.ser a_n ++ natC.ser a_k)
  | .reply a_κ a_out => 25 :: (natC.ser a_κ ++ outC.ser a_out)
  | .mig a_m => 26 :: (migC.ser a_m)
  | .admin a_e => 27 :: (epC.ser a_e)
  | .other => [28]
  | .pcreate a_ρ a_m a_n a_i => 29 :: (epC.ser a_ρ ++ ser a_m ++ nmC.ser a_n ++ natC.ser a_i)

theorem ser_pre : ∀ (a b : Msg) (r s : List Nat), ser a ++ r = ser b ++ s → a = b ∧ r = s
  | .ag a_hw a_pend a_fresh a_tasks a_ref a_outbox a_nextKey, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := hwC.pre _ _ _ _ h0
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
  | .model a_x, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := tsC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .icall a_κ a_q, b, r, s, h => by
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
  | .reg a_c a_p a_rs, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := rcC.pre _ _ _ _ h0
    obtain ⟨rfl, h2⟩ := ser_pre _ _ _ _ h1
    obtain ⟨rfl, rfl⟩ := ser_pre _ _ _ _ h2
    exact ⟨rfl, rfl⟩
  | .pnone, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    exact ⟨rfl, h.2⟩
  | .presolve a_ρ a_κ a_n a_k, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := epC.pre _ _ _ _ h0
    obtain ⟨rfl, h2⟩ := natC.pre _ _ _ _ h1
    obtain ⟨rfl, h3⟩ := nmC.pre _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := natC.pre _ _ _ _ h3
    exact ⟨rfl, rfl⟩
  | .panswer a_κ a_out, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := natC.pre _ _ _ _ h0
    obtain ⟨rfl, rfl⟩ := outC.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | .pgrant a_ρ, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := epC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .pmember a_p, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := epC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .pattach a_e, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := epC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .pregistered a_ρ a_m, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := epC.pre _ _ _ _ h0
    obtain ⟨rfl, rfl⟩ := ser_pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | .punregister a_ρ a_m a_n, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := epC.pre _ _ _ _ h0
    obtain ⟨rfl, h2⟩ := ser_pre _ _ _ _ h1
    obtain ⟨rfl, rfl⟩ := nmC.pre _ _ _ _ h2
    exact ⟨rfl, rfl⟩
  | .plookup a_ρ a_m a_n, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := epC.pre _ _ _ _ h0
    obtain ⟨rfl, h2⟩ := ser_pre _ _ _ _ h1
    obtain ⟨rfl, rfl⟩ := nmC.pre _ _ _ _ h2
    exact ⟨rfl, rfl⟩
  | .plist a_ρ a_κ a_bs, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := epC.pre _ _ _ _ h0
    obtain ⟨rfl, h2⟩ := natC.pre _ _ _ _ h1
    obtain ⟨rfl, rfl⟩ := boolsC.pre _ _ _ _ h2
    exact ⟨rfl, rfl⟩
  | .pmembers a_ρ a_κ, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := epC.pre _ _ _ _ h0
    obtain ⟨rfl, rfl⟩ := natC.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | .pleave a_p, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := epC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .pcreate a_ρ a_m a_n a_i, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := epC.pre _ _ _ _ h0
    obtain ⟨rfl, h2⟩ := ser_pre _ _ _ _ h1
    obtain ⟨rfl, h3⟩ := nmC.pre _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := natC.pre _ _ _ _ h3
    exact ⟨rfl, rfl⟩
  | .rnil, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    exact ⟨rfl, h.2⟩
  | .rcons a_n a_m a_k a_rest, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := nmC.pre _ _ _ _ h0
    obtain ⟨rfl, h2⟩ := ser_pre _ _ _ _ h1
    obtain ⟨rfl, h3⟩ := natC.pre _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := ser_pre _ _ _ _ h3
    exact ⟨rfl, rfl⟩
  | .call a_κ a_n a_k, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := natC.pre _ _ _ _ h0
    obtain ⟨rfl, h2⟩ := nmC.pre _ _ _ _ h1
    obtain ⟨rfl, rfl⟩ := natC.pre _ _ _ _ h2
    exact ⟨rfl, rfl⟩
  | .reply a_κ a_out, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, h1⟩ := natC.pre _ _ _ _ h0
    obtain ⟨rfl, rfl⟩ := outC.pre _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  | .mig a_m, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := migC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .admin a_e, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    obtain ⟨-, h0⟩ := h
    obtain ⟨rfl, rfl⟩ := epC.pre _ _ _ _ h0
    exact ⟨rfl, rfl⟩
  | .other, b, r, s, h => by
    cases b <;> simp only [ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      try (simp at h; done)
    exact ⟨rfl, h.2⟩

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

abbrev AS := AgentState E Msg HW Nat AReq

def encAgMsg (x : AS) : Msg :=
  .ag x.hw (encP x.pendingInputs) (encP x.fresh) x.tasks x.registryRef x.outbox x.nextKey

def decAgMsg : Msg → Option AS
  | .ag hw p f t r o n => match decP p, decP f with
    | some pp, some ff => some ⟨hw, pp, ff, t, r, o, n⟩
    | _, _ => none
  | _ => none

theorem decAgMsg_enc (x : AS) : decAgMsg (encAgMsg x) = some x := by
  simp only [encAgMsg, decAgMsg, decP_encP]

abbrev RW := RegistryWork Nm E Msg Nat Unit
abbrev RS := StandardRegistryState Nm E Msg Nat Unit

abbrev S := DEMState Nat Nat Nat E D

def sg (μ : Msg) : D := MessageMultiset.single μ

def encφ (φ : Nm → Option Unit → Bool) : List Bool := [φ .model none, φ .model (some ())]

def decφ : List Bool → Option (Nm → Option Unit → Bool)
  | [a, b] => some fun n o => match n, o with
    | .model, none => a
    | .model, some _ => b
  | _ => none

theorem decφ_encφ (φ : Nm → Option Unit → Bool) : decφ (encφ φ) = some φ := by
  simp only [encφ, decφ, Option.some.injEq]
  funext n o
  cases n <;> cases o <;> rfl

def encW : Option RW → Msg
  | none => .pnone
  | some (.resolve ρ κ n k) => .presolve ρ κ n k
  | some (.answer κ out) => .panswer κ out
  | some (.grant ρ) => .pgrant ρ
  | some (.member p) => .pmember p
  | some (.attach e) => .pattach e
  | some (.registered ρ m) => .pregistered ρ m
  | some (.unregister ρ m n) => .punregister ρ m n
  | some (.lookup ρ m n) => .plookup ρ m n
  | some (.list ρ κ φ) => .plist ρ κ (encφ φ)
  | some (.members ρ κ) => .pmembers ρ κ
  | some (.leave p) => .pleave p
  | some (.create ρ m n i) => .pcreate ρ m n i

def decW : Msg → Option (Option RW)
  | .pnone => some none
  | .presolve ρ κ n k => some (some (.resolve ρ κ n k))
  | .panswer κ out => some (some (.answer κ out))
  | .pgrant ρ => some (some (.grant ρ))
  | .pmember p => some (some (.member p))
  | .pattach e => some (some (.attach e))
  | .pregistered ρ m => some (some (.registered ρ m))
  | .punregister ρ m n => some (some (.unregister ρ m n))
  | .plookup ρ m n => some (some (.lookup ρ m n))
  | .plist ρ κ bs => (decφ bs).map fun φ => some (.list ρ κ φ)
  | .pmembers ρ κ => some (some (.members ρ κ))
  | .pleave p => some (some (.leave p))
  | .pcreate ρ m n i => some (some (.create ρ m n i))
  | _ => none

theorem decW_encW : ∀ w, decW (encW w) = some w
  | none => rfl
  | some (.resolve ..) => rfl
  | some (.answer ..) => rfl
  | some (.grant ..) => rfl
  | some (.member ..) => rfl
  | some (.attach ..) => rfl
  | some (.registered ..) => rfl
  | some (.unregister ..) => rfl
  | some (.lookup ..) => rfl
  | some (.list ρ κ φ) => by simp [encW, decW, decφ_encφ]
  | some (.members ..) => rfl
  | some (.leave ..) => rfl
  | some (.create ..) => rfl

def encR : List (Nm × Msg × Nat) → Msg
  | [] => .rnil
  | (n, m, k) :: r => .rcons n m k (encR r)

def decR : Msg → Option (List (Nm × Msg × Nat))
  | .rnil => some []
  | .rcons n m k r => (decR r).map ((n, m, k) :: ·)
  | _ => none

theorem decR_encR : ∀ l, decR (encR l) = some l
  | [] => rfl
  | (n, m, k) :: r => by simp [encR, decR, decR_encR r]

def core (x : RS) : RC :=
  ⟨x.table, x.descriptions, x.reserved, x.env, x.admin, x.members, x.registryMembers, x.forwards, x.nextKey,
    x.offered, x.consented, x.migrateRequests, x.offersReceived, x.consentsReceived, x.reads⟩

def build (c : RC) (p : Option RW) (r : List (Nm × Msg × Nat)) : RS :=
  ⟨c.table, c.descriptions, c.reserved, c.env, c.admin, c.members, c.registryMembers, c.forwards, c.nextKey,
    c.offered, c.consented, c.migrateRequests, c.offersReceived, c.consentsReceived, p, c.reads, r⟩

def encMsg (x : RS) : Msg := .reg (core x) (encW x.pending) (encR x.regs)

def decodeMsg : Msg → Option RS
  | .reg c p rs => match decW p, decR rs with
    | some pw, some r => some (build c pw r)
    | _, _ => none
  | _ => none

theorem decodeMsg_encMsg (x : RS) : decodeMsg (encMsg x) = some x := by
  simp only [encMsg, decodeMsg, decW_encW, decR_encR]
  rfl

/-- Registry states have decidable equality, through their encoding. -/
instance : DecidableEq RS := fun a b =>
  if h : encMsg a = encMsg b then
    isTrue (by have := congrArg decodeMsg h; rw [decodeMsg_encMsg, decodeMsg_encMsg] at this; exact Option.some.inj this)
  else isFalse (fun e => h (e ▸ rfl))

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

def regEnc (x : RS) : D := sg (encMsg x)

def regDec (d : D) : Option RS :=
  match MessageMultiset.theOnly d with
  | some m => decodeMsg m
  | none => none

theorem regDec_enc (x : RS) : regDec (regEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (encMsg x)) with
    | some m => decodeMsg m
    | none => none) = _
  rw [MessageMultiset.theOnly_single]
  exact decodeMsg_encMsg x

def modelEnc (x : TS) : D := sg (.model x)
def modelDec (d : D) : Option TS :=
  match MessageMultiset.theOnly d with
  | some (.model x) => some x
  | _ => none

theorem modelDec_enc (x : TS) : modelDec (modelEnc x) = some x := by
  show (match MessageMultiset.theOnly (MessageMultiset.single (Msg.model x)) with
    | some (.model x) => some x
    | _ => none) = _
  rw [MessageMultiset.theOnly_single]

/-! ## Types and the instance -/

inductive Ty where
  | ag
  | reg
  | model
  deriving DecidableEq

def St : Ty → Type
  | .ag => AS
  | .reg => RS
  | .model => TS

def decM : Msg → Option (Σ τ : Ty, St τ)
  | .model x => some ⟨.model, x⟩
  | .ag hw p f t r o n => (decAgMsg (.ag hw p f t r o n)).map fun x => ⟨.ag, x⟩
  | m => (decodeMsg m).map fun x => ⟨.reg, x⟩

def regInit (x : RS) : Prop :=
  x.forwards = [] ∧ x.pending = none ∧ x.migrateRequests = [] ∧ x.offersReceived = [] ∧
    x.consentsReceived = [] ∧ x.reads = 0 ∧ x.regs = []

def Init : (τ : Ty) → St τ → Prop
  | .ag, x => x.fresh = [] ∧ x.tasks = []
  | .reg, x => regInit x
  | .model, x => x.record = [] ∧ x.queue = []

abbrev I0 : Instance E D := cemInstance E Msg Ty St Init (fun _ _ _ => False) decM

/-! ## The witnesses -/

def e0 : E := .initial 0
def e1 : E := .initial 1
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩
def e1p : Endpoint E := ⟨e1, .pos⟩

/-- The resolve protocol: `call(κ, resolve(n, k))` and `reply(κ, out)`. -/
def rprotocol : Call.Protocol Msg Nat (Nm × Nat) (Resolution E) where
  call
    | .call κ n k => some (κ, (n, k))
    | _ => none
  reply
    | .reply κ out => some (κ, out)
    | _ => none

/-- The standard registry: every resolve accepted, no forwarding (it has no environment), no
    migration, no Core service request, forward keys `κ'ᵢ = i`. -/
def W : StandardRegistryWitness Nm Unit E Msg Nat (Nm × Nat) Unit where
  request _ := none
  allow _ _ _ := True
  providerRole := ⟨fun _ => False, fun _ _ _ => False, fun _ _ _ _ _ => False⟩
  descriptionOf _ := none
  protocol := rprotocol
  resolve q := some q
  resolveRequest n k := (n, k)
  resolveAccepts _ _ _ := True
  management _ := none
  notice _ := none
  migration
    | .mig m => some m
    | _ => none
  fwd _ _ _ := False
  migAllow _ _ := False
  callMessage κ q := .call κ q.1 q.2
  replyMessage := .reply
  adminAnswer := .admin
  offerMessage i e := .mig (.offer i e)
  consentMessage i e := .mig (.consent i e)
  movedMessage i e := .mig (.moved i e)
  okMsg _ _ := .other
  refusalMsg _ := .other
  listProtocol := ⟨fun _ => none, fun _ => none⟩
  listAccepts _ _ _ := True
  listReplyMessage _ _ := .other
  membersProtocol := ⟨fun _ => none, fun _ => none⟩
  membersReplyMessage _ _ := .other
  key n := n
  enc := regEnc
  decode := regDec

theorem messages : W.Messages where
  reply_reply _ _ := rfl
  call_call _ _ := rfl
  resolve_request _ _ := rfl
  migration_offer _ _ := rfl
  migration_consent _ _ := rfl
  migration_moved _ _ := rfl
  reply_call _ _ := rfl
  reply_admin _ := rfl
  reply_offer _ _ := rfl
  reply_consent _ _ := rfl
  reply_moved _ _ := rfl
  call_reply _ _ := rfl
  call_admin _ := rfl
  call_offer _ _ := rfl
  call_consent _ _ := rfl
  call_moved _ _ := rfl
  migration_reply _ _ := rfl
  migration_call _ _ := rfl
  migration_admin _ := rfl
  reply_ok _ _ := rfl
  reply_refusal _ := rfl
  reply_list _ _ := rfl
  reply_members _ _ := rfl
  call_ok _ _ := rfl
  call_refusal _ := rfl
  call_list _ _ := rfl
  call_members _ _ := rfl
  migration_ok _ _ := rfl
  migration_refusal _ := rfl
  migration_list _ _ := rfl
  migration_members _ _ := rfl
  key_injective _ _ h := h

/-- The Agent's call protocol: resolve calls to its registry and inference calls, under its
    program-managed keys; the Model's replies. -/
def aprotocol : Call.Protocol Msg Nat AReq Nat where
  call
    | .call κ n k => some (κ, .res n k)
    | .icall κ q => some (κ, .inf q)
    | _ => none
  reply
    | .ok κ r => some (κ, .ok r)
    | .unc κ => some (κ, .uncertain)
    | _ => none

/-- The binding a resolve reply carries, if the bag is one. -/
def bindingOf (d : D) : Option (Endpoint E) :=
  match MessageMultiset.theOnly d with
  | some (.reply _ (.ok (.bound g))) => some g
  | _ => none

/-- The first binding read among `l`. -/
def bindingIn : List (Endpoint E × D) → Option (Endpoint E)
  | [] => none
  | (_, d) :: r => match bindingOf d with
    | some g => some g
    | none => bindingIn r

/-- The binding the Agent holds: kept once read. -/
def bnd : Option (Endpoint E) → List (Endpoint E × D) → Option (Endpoint E)
  | some g, _ => some g
  | none, l => bindingIn l

/-- The `𝓕_A` step on the work state: the phase advances, the binding is kept or read. -/
def stepH (h : HW) (fresh : List (Endpoint E × D)) : HW := (h.1 + 1, bnd h.2 fresh)

/-- The result an `ok` reply read through `p` carries (`0` if none). -/
def resultOn (p : Endpoint E) (l : List (Endpoint E × D)) : Nat :=
  match l.find? (fun t => decide (t.1 = p)) with
  | some (_, d) => match MessageMultiset.theOnly d with
    | some (.ok _ r) => r
    | _ => 0
  | none => 0

/-- The requests of the harness's further outputs: at phase `0`, resolve the Model Provider's
    name through the RegistryRef's end; at phase `1`, the first inference `5` over the binding
    just read; at phases `2` and `3`, an inference on the result just read, over the same
    binding. -/
def plan (h : HW) (fresh : List (Endpoint E × D)) : List (Endpoint E × AReq) :=
  match h.1, bnd h.2 fresh with
  | 0, _ => [(e0p, .res .model 1)]
  | 1, some g => [(g, .inf 5)]
  | 2, some g => [(g, .inf (resultOn g fresh))]
  | 3, some g => [(g, .inf (resultOn g fresh))]
  | _, _ => []

/-- The pure Agent: `𝓕_A(h, ι, h', outs) ⟺ h' = stepH(h, ι) ∧ outs = []`, requests from
    `plan`, no task accepted, no environment message. -/
def WA : AgentWitness E Msg HW Nat AReq Nat where
  F h ι h' outs := h' = stepH h ι.1 ∧ outs = []
  further h ι _ trq := trq = ([], plan h ι.1)
  keyOf n := n
  callMsg κ q := match q with
    | .res n k => .call κ n k
    | .inf q => .icall κ q
  π := ⟨fun _ => none, fun _ => False, fun _ => none⟩
  protocol := aprotocol
  accepts _ _ _ := False
  enc := agEnc
  decode := agDec

/-- The Model Provider's inference protocol. -/
def mprotocol : Call.Protocol Msg Nat Nat Nat where
  call
    | .icall κ q => some (κ, q)
    | _ => none
  reply
    | .ok κ r => some (κ, .ok r)
    | .unc κ => some (κ, .uncertain)
    | _ => none

/-- The Model Provider: `𝓕_M(s, q, s', r) ⟺ s' = s + 1 ∧ r = q + 1`, non-repeatable. -/
def WM : ToolWitness E Msg Nat Nat Nat Nat where
  F s q s' r := s' = s + 1 ∧ r = q + 1
  effectClass := .nonRepeatable
  protocol := mprotocol
  accepts _ _ _ := True
  okMessage := .ok
  uncertainMessage := .unc
  enc := modelEnc
  decode := modelDec

theorem replies : WM.ProtocolReplies := ⟨fun _ _ => rfl, fun _ => rfl⟩

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .ag => WA.agentProgram I0 Ty.ag
  | .reg => W.registryProgram I0 Ty.reg
  | .model => (WM.program I0 Ty.model).Translation

abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

theorem typeOf_ag (x : AS) : typeOf I (agEnc x) = some .ag := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (encAgMsg x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  show ((decAgMsg (encAgMsg x)).map fun x => (⟨.ag, x⟩ : Σ τ : Ty, St τ)).map Sigma.fst = _
  rw [decAgMsg_enc]; rfl

theorem typeOf_reg (x : RS) : typeOf I (regEnc x) = some .reg := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (encMsg x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  show ((decodeMsg (encMsg x)).map fun x => (⟨.reg, x⟩ : Σ τ : Ty, St τ)).map Sigma.fst = _
  rw [decodeMsg_encMsg]; rfl

theorem typeOf_model (x : TS) : typeOf I (modelEnc x) = some .model := rfl

theorem agWellFormed : (WA.program I Ty.ag).WellFormed :=
  AgentWitness.wellFormed agDec_enc typeOf_ag (fun _ _ _ _ _ h => h)

theorem regWellFormed : (W.program I Ty.reg).WellFormed :=
  StandardRegistryWitness.wellFormed regDec_enc typeOf_reg
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
    (fun _ _ _ _ _ h => h.elim)

theorem modelWellFormed : (WM.program I Ty.model).WellFormed :=
  ToolWitness.wellFormed modelDec_enc typeOf_model (fun _ _ _ _ _ h => h)

theorem ag_program_eq : I.program .ag = WA.agentProgram I Ty.ag := by
  funext Λ w
  show ((WA.program I0 Ty.ag).Translation Λ w ∧ WA.Cleared w) = ((WA.program I Ty.ag).Translation Λ w ∧ WA.Cleared w)
  rw [← StandardProgram.reindex_translation (P := WA.program I0 Ty.ag) (I' := I) (τ' := Ty.ag) rfl]
  rfl

theorem reg_program_eq : I.program .reg = W.registryProgram I Ty.reg := by
  funext Λ w
  show ((W.program I0 Ty.reg).Translation Λ w ∧ W.Cleared w) = ((W.program I Ty.reg).Translation Λ w ∧ W.Cleared w)
  rw [← StandardProgram.reindex_translation (P := W.program I0 Ty.reg) (I' := I) (τ' := Ty.reg) rfl]
  rfl

theorem model_program_eq : I.program .model = (WM.program I Ty.model).Translation :=
  (StandardProgram.reindex_translation (P := WM.program I0 Ty.model) (I' := I) (τ' := Ty.model) rfl).symm

/-- Program refinement for this instance: the Agent, the standard registry and the Model Provider are the
    Typed Program Model types. -/
theorem programs : I.WellFormed where
  observable
    | .ag, _, _, w, h => by rw [ag_program_eq]; exact AgentWitness.agentProgram_agree_iff agWellFormed h w
    | .reg, _, _, w, h => by rw [reg_program_eq]; exact StandardRegistryWitness.registryProgram_agree_iff regWellFormed h w
    | .model, _, _, w, h => by rw [model_program_eq]; exact StandardProgram.translation_agree_iff modelWellFormed h w
  legal
    | .ag, _, _, hB, hw => by rw [ag_program_eq] at hB; exact AgentWitness.agentProgram_legal hB hw
    | .reg, _, _, hB, hw => by rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_legal hB hw
    | .model, _, _, hB, hw => by rw [model_program_eq] at hB; exact StandardProgram.translation_legal hB hw
  typeKept
    | .ag, _, _, _, hB, hl => by
      rw [ag_program_eq] at hB; exact AgentWitness.agentProgram_keeps_type agWellFormed hB hl
    | .reg, _, _, _, hB, hl => by
      rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_keeps_type regWellFormed hB hl
    | .model, _, _, _, hB, hl => by
      rw [model_program_eq] at hB; exact StandardProgram.translation_keeps_type modelWellFormed hB hl
  childrenTyped
    | .ag, _, _, _, _, _, hB, hs => by
      rw [ag_program_eq] at hB; exact AgentWitness.agentProgram_spawns_typed agWellFormed hB hs
    | .reg, _, _, _, _, _, hB, hs => by
      rw [reg_program_eq] at hB; exact StandardRegistryWitness.registryProgram_spawns_typed regWellFormed hB hs
    | .model, _, _, _, _, _, hB, hs => by
      rw [model_program_eq] at hB; exact StandardProgram.translation_spawns_typed modelWellFormed hB hs

theorem keptFor_all : TypeKeptFor I (fun _ => True) := fun τ _ => programs.typeKept τ

/-! ## The initial configuration -/

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

/-- The Agent: phase `0`, no binding, nothing pending, RegistryRef `Endpoint(e₀⁺)`. -/
def x0 : AS := ⟨(0, none), [], [], [], .endpoint e0p, [], 0⟩

def emptyRS : RS := ⟨[], [], [], none, [], [], [], [], 0, [], [], [], [], [], none, 0, []⟩
/-- The registry: the entry `model ↦ e₁⁺`, no environment. -/
def b0 : RS := { emptyRS with table := [(.model, e1p)], descriptions := [(.model, ())] }

def m0 : TS := ⟨0, [], []⟩

def M0 : RawState4 Nat E D :=
  ((g0.addChannelOrient .pos e0 0 1).addChannelOrient .pos e1 1 2,
    ((FinMap.single 0 (agEnc x0)).insert 1 (regEnc b0)).insert 2 (modelEnc m0))

def creA : ExecutorIdentity Nat := .initial 0
def creR : ExecutorIdentity Nat := .initial 1
def creM : ExecutorIdentity Nat := .initial 2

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

theorem ag_cleared {w : List (LocalStep E D)} {x : AS} (h : w.getLast? = some (.compute (agEnc x)))
    (hx : x.fresh = []) : WA.Cleared w := by
  intro d hd y hy
  rw [h] at hd; cases hd
  change agDec (agEnc x) = some y at hy
  rw [agDec_enc] at hy; cases hy; exact hx

theorem reg_cleared {w : List (LocalStep E D)} {x : RS} (h : w.getLast? = some (.compute (regEnc x)))
    (hx : x.pending = none ∧ x.reads = 0) : W.Cleared w := by
  intro d hd y hy
  rw [h] at hd; cases hd
  change regDec (regEnc x) = some y at hy
  rw [regDec_enc] at hy; cases hy; exact hx

theorem no_replies (tasks : List (Endpoint E × Nat)) : WA.RepliesTasked tasks [] :=
  fun _ _ h => absurd h List.not_mem_nil

theorem keeps (ref : RegistryRef E) : AgentWitness.KeepsRegistry ref [] :=
  fun _ h => absurd h List.not_mem_nil

def withP (x : RS) (w : RW) : RS := { x with pending := some w, reads := x.reads + 1 }

/-! ## Messages and states along the run -/

/-- The resolve call `call(0, resolve(model, 1))`, under the Agent's key `0`. -/
def cR : Msg := .call 0 .model 1

/-- The binding: the canonical name `(1, 0, 3)` of the registry's dup under right `1`; the
    Agent receives `g⁺`, the Model Provider holds `g⁻`. -/
def g : E := .allocated 1 0 3
def gp : Endpoint E := ⟨g, .pos⟩
def gn : Endpoint E := ⟨g, .neg⟩

def rep : Msg := .reply 0 (.ok (.bound gp))
def ci1 : Msg := .icall 1 5
def ok16 : Msg := .ok 1 6
def ci2 : Msg := .icall 2 6
def ok27 : Msg := .ok 2 7
def ci3 : Msg := .icall 3 7
def ok38 : Msg := .ok 3 8

theorem fresh_entry (g' : Endpoint E) (hg : g' ≠ e1p) : ∀ n', entryOf n' b0.table ≠ some g' := by
  intro n'; cases n' <;> simp [b0, emptyRS, entryOf] <;> exact fun h => hg h.symm

def xr1 : RS := withP b0 (.resolve e0n 0 .model 1)

def x1 : AS := { x0 with hw := (1, none), pendingInputs := [], fresh := [], outbox := x0.outbox ++ [(e0p, .res .model 1)] }
def x2 : AS := { x1 with fresh := [], outbox := [], nextKey := x1.nextKey + 1, pendingInputs := x1.pendingInputs ++ x1.fresh ++ [(e0p, sg cR)] }
def y1 : AS := { x2 with fresh := x2.fresh ++ [(e0p, sg rep)] }
def x3 : AS := { y1 with hw := (2, some gp), pendingInputs := [], fresh := [], outbox := y1.outbox ++ [(gp, .inf 5)] }
def x4 : AS := { x3 with fresh := [], outbox := [], nextKey := x3.nextKey + 1, pendingInputs := x3.pendingInputs ++ x3.fresh ++ [(gp, sg ci1)] }
def y2 : AS := { x4 with fresh := x4.fresh ++ [(gp, sg ok16)] }
def x5 : AS := { y2 with hw := (3, some gp), pendingInputs := [], fresh := [], outbox := y2.outbox ++ [(gp, .inf 6)] }
def x6 : AS := { x5 with fresh := [], outbox := [], nextKey := x5.nextKey + 1, pendingInputs := x5.pendingInputs ++ x5.fresh ++ [(gp, sg ci2)] }
def y3 : AS := { x6 with fresh := x6.fresh ++ [(gp, sg ok27)] }
def x7 : AS := { y3 with hw := (4, some gp), pendingInputs := [], fresh := [], outbox := y3.outbox ++ [(gp, .inf 7)] }
def x8 : AS := { x7 with fresh := [], outbox := [], nextKey := x7.nextKey + 1, pendingInputs := x7.pendingInputs ++ x7.fresh ++ [(gp, sg ci3)] }
def y4 : AS := { x8 with fresh := x8.fresh ++ [(gp, sg ok38)] }
def x9 : AS := { y4 with hw := (5, some gp), pendingInputs := [], fresh := [], outbox := y4.outbox ++ [] }

def mm1 : TS := ⟨0, [], [(gn, 1, 5)]⟩
def mm2 : TS := ⟨0, [(gn, 1, .intent 5)], []⟩
def mm3 : TS := ⟨1, [(gn, 1, .done 5 6), (gn, 1, .intent 5)], []⟩
def mm4 : TS := ⟨1, mm3.record, [(gn, 2, 6)]⟩
def mm5 : TS := ⟨1, (gn, 2, .intent 6) :: mm3.record, []⟩
def mm6 : TS := ⟨2, (gn, 2, .done 6 7) :: mm5.record, []⟩
def mm7 : TS := ⟨2, mm6.record, [(gn, 3, 7)]⟩
def mm8 : TS := ⟨2, (gn, 3, .intent 7) :: mm6.record, []⟩
def mm9 : TS := ⟨3, (gn, 3, .done 7 8) :: mm8.record, []⟩

/-! ## 1–4. The Agent asks its registry for the Model Provider, once -/


def ΛA0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creA (some ⟨0, 0, 0, ΛA0, 0⟩), issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creA 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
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
    Or.inr (Or.inr (Or.inr ⟨[], [], (1, none), [], [], [(e0p, .res .model 1)], .refl _, ⟨by decide, rfl⟩,
      (by decide : ((([] : List (Endpoint E × Endpoint E)), ([(e0p, .res .model 1)] : List (Endpoint E × AReq))) = ([], plan x0.hw x0.fresh))), no_replies _,
      keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A1.1⟩⟩, ag_cleared rfl rfl⟩

theorem realized_A1 : Execution ℓ k0.M 0 tA1 (applyPath k0.M tA1) :=
  ⟨by simp [tA1], ⟨⟨agEnc x0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creA 0 0 0 lwA1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA1) (r := some ΛA1') rfl (by decide) committable_A1
    ⟨⟨rfl, rfl⟩, realized_A1⟩ ⟨creA, realized_A1, by decide, rfl, rfl⟩ ⟨ΛA1', viewAfterCommit_id _, rfl⟩
    (by simp [tA1, PrescribedNames, allocatedName])


theorem ΛA1'_data : ΛA1'.data = agEnc x1 := rfl

def lwA2 : List (LocalStep E D) :=
  [.compute (agEnc x2 + sg cR), .write e0p (agEnc x2) (sg cR), .compute (agEnc x2)]
def ΛA2' : LocalView E D := lrun ΛA1' lwA2
def tA2 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x2 + sg cR), .write e0p (agEnc x2) (sg cR), .compute 0 (agEnc x2)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tA2, k1.J ++ [⟨k1.η, creA, tA2, none⟩], k1.η⟩
def s3 : S := { s2 with k := k2, right := setAt s2.right creA (some ⟨0, 0, 2, ΛA2', 0⟩) }

theorem committable_A2 : LocalExecutionAtCount ℓ 1 ΛA1' lwA2 (some ΛA2') :=
  ⟨⟨by simp [lwA2], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwA2] at h⟩

theorem agent_conforms_A2 : WA.agentProgram I Ty.ag ΛA1' lwA2 :=
  ⟨⟨x1, by rw [ΛA1'_data]; exact agDec_enc x1, Or.inr ⟨[], ΛA1', x1, [], _, x2, [.compute (agEnc x2)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨e0p, .res .model 1, [], cR, rfl, rfl, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [AgentWitness.outSteps]⟩, rfl, _, committable_A2.1⟩⟩, ag_cleared rfl rfl⟩

theorem realized_A2 : Execution ℓ k1.M 0 tA2 (applyPath k1.M tA2) :=
  ⟨by simp [tA2], ⟨⟨agEnc x1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨agEnc x2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step3 : CEMStep ℓ M0 s2 (.commit creA 0 0 1 lwA2) s3 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA2) (r := some ΛA2') rfl (by decide) committable_A2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A2⟩ ⟨creA, realized_A2, by decide, rfl, rfl⟩ ⟨ΛA2', viewAfterCommit_id _, rfl⟩
    (by simp [tA2, PrescribedNames, allocatedName])


def s4 : S := { s3 with right := setAt s3.right creA none }

theorem step4 : CEMStep ℓ M0 s3 (.release creA 0 0) s4 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 5–7. The registry answers with a fresh binding to the Model Provider -/


def ΛR0 : LocalView E D := observe k2 1
def s5 : S :=
  { s4 with right := setAt s4.right creR (some ⟨1, 1, 0, ΛR0, 2⟩), issued := fun y => s4.issued y ∨ y = 1 }

theorem step5 : CEMStep ℓ M0 s4 (.acquire creR 1 1) s5 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of_no_empty_record (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛR0_data : ΛR0.data = regEnc b0 := by decide

def lwR1 : List (LocalStep E D) :=
  [.read e0n 0 (sg cR), .compute (regEnc xr1), .duplicate e1p g .pos, .transfer gp e0n, .compute (regEnc b0 + sg rep), .write e0n (regEnc b0) (sg rep), .compute (regEnc b0)]
def ΛR1 : LocalView E D := lrun ΛR0 lwR1
def tR1 : List (GlobalStep Nat E D) :=
  [.read e0p 0 (sg cR), .compute 1 (regEnc xr1), .duplicate 1 2 e1p g .pos, .transfer gp e0n 0, .compute 1 (regEnc b0 + sg rep), .write e0n (regEnc b0) (sg rep), .compute 1 (regEnc b0)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tR1, k2.J ++ [⟨k2.η, creR, tR1, none⟩], k2.η⟩
def s6 : S := { s5 with k := k3, right := setAt s5.right creR (some ⟨1, 1, 1, ΛR1, 2⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 ΛR0 lwR1 (some ΛR1) := by
  refine ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k2.M e0n = some 1), by decide⟩, trivial,
    ⟨(by decide : ownerOf k2.M e1p = some 1), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k2.M e0n = some 1))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (by decide : ownerOf k2.M e0n = some 1)), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwR1] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛR0, observe] at h <;> revert h <;> decide

theorem registry_conforms_1 : W.registryProgram I Ty.reg ΛR0 lwR1 := by
  refine ⟨⟨b0, by rw [ΛR0_data]; exact regDec_enc b0, Or.inr ⟨lwR1.take 2, lrun ΛR0 (lwR1.take 2), xr1,
    [.channel e0n (sg cR)], _, b0, [.compute (regEnc b0)], ?_,
    Or.inr (Or.inl (Or.inr (Or.inl ⟨e0n, 0, .model, 1, e1p, g, .pos, rfl, rfl, by decide,
      fresh_entry gp (by decide), by decide, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_R1.1⟩⟩, reg_cleared rfl ⟨rfl, rfl⟩⟩
  exact StandardProgram.Intake.channel (P := W.program I Ty.reg) (x1 := xr1) ⟨e0n, cR, rfl⟩
    ⟨e0n, cR, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, _, Or.inl ⟨0, (.model, 1), .model, 1, rfl, rfl, trivial, rfl⟩, rfl⟩))⟩
    (.nil _ _)

theorem realized_R1 : Execution ℓ k2.M 1 tR1 (applyPath k2.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, regEnc b0, by decide⟩, by decide, ⟨regEnc b0 + sg cR, by decide, trivial⟩, rfl, ⟨by decide, by decide, by decide, by decide⟩, rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, ⟨regEnc xr1, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨regEnc b0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step6 : CEMStep ℓ M0 s5 (.commit creR 1 1 0 lwR1) s6 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, 2, g, rfl, 0, rfl, rfl, rfl, rfl, (setAt_id_self g).symm⟩, realized_R1⟩ ⟨creR, realized_R1, by decide, rfl, rfl⟩ ⟨ΛR1, viewAfterCommit_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName, g])


def s7 : S := { s6 with right := setAt s6.right creR none }

theorem step7 : CEMStep ℓ M0 s6 (.release creR 1 1) s7 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 8–11. The Agent reads the binding and asks the first inference over it -/


def ΛA2 : LocalView E D := observe k3 0
def s8 : S :=
  { s7 with right := setAt s7.right creA (some ⟨0, 2, 0, ΛA2, 3⟩), issued := fun y => s7.issued y ∨ y = 2 }

theorem step8 : CEMStep ℓ M0 s7 (.acquire creA 0 2) s8 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛA2_data : ΛA2.data = agEnc x2 := by decide

def lwA3 : List (LocalStep E D) :=
  [.read e0p 0 (sg rep), .compute (agEnc y1), .compute (agEnc x3)]
def ΛA3' : LocalView E D := lrun ΛA2 lwA3
def tA3 : List (GlobalStep Nat E D) :=
  [.read e0n 0 (sg rep), .compute 0 (agEnc y1), .compute 0 (agEnc x3)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tA3, k3.J ++ [⟨k3.η, creA, tA3, none⟩], k3.η⟩
def s9 : S := { s8 with k := k4, right := setAt s8.right creA (some ⟨0, 2, 1, ΛA3', 3⟩) }

theorem committable_A3 : LocalExecutionAtCount ℓ 0 ΛA2 lwA3 (some ΛA3') :=
  ⟨⟨by simp [lwA3], ⟨(by decide : ownerOf k3.M e0p = some 0), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwA3] at h⟩

theorem agent_conforms_A3 : WA.agentProgram I Ty.ag ΛA2 lwA3 := by
  refine ⟨⟨x2, by rw [ΛA2_data]; exact agDec_enc x2, Or.inr ⟨lwA3.take 2, lrun ΛA2 (lwA3.take 2), y1,
    [.channel e0p (sg rep)], [], x3, [.compute (agEnc x3)], ?_,
    Or.inr (Or.inr (Or.inr ⟨y1.pendingInputs, [], (2, some gp), [], [], [(gp, .inf 5)], by rw [List.append_nil], ⟨by decide, rfl⟩,
      (by decide : ((([] : List (Endpoint E × Endpoint E)), ([(gp, .inf 5)] : List (Endpoint E × AReq))) = ([], plan y1.hw y1.fresh))), no_replies _, keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A3.1⟩⟩,
    ag_cleared rfl rfl⟩
  exact StandardProgram.Intake.channel (P := WA.program I Ty.ag) (x1 := y1) ⟨e0p, sg rep, rfl⟩
    ⟨e0p, sg rep, rfl, Or.inl rfl⟩ (.nil _ _)

theorem realized_A3 : Execution ℓ k3.M 0 tA3 (applyPath k3.M tA3) :=
  ⟨by simp [tA3], ⟨⟨by decide, by decide, agEnc x2, by decide⟩, by decide, ⟨agEnc x2 + sg rep, by decide, trivial⟩, rfl, ⟨agEnc y1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step9 : CEMStep ℓ M0 s8 (.commit creA 0 2 0 lwA3) s9 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA3) (r := some ΛA3') rfl (by decide) committable_A3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A3⟩ ⟨creA, realized_A3, by decide, rfl, rfl⟩ ⟨ΛA3', viewAfterCommit_id _, rfl⟩
    (by simp [tA3, PrescribedNames, allocatedName])


theorem ΛA3'_data : ΛA3'.data = agEnc x3 := rfl

def lwA4 : List (LocalStep E D) :=
  [.compute (agEnc x4 + sg ci1), .write gp (agEnc x4) (sg ci1), .compute (agEnc x4)]
def ΛA4' : LocalView E D := lrun ΛA3' lwA4
def tA4 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x4 + sg ci1), .write gp (agEnc x4) (sg ci1), .compute 0 (agEnc x4)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tA4, k4.J ++ [⟨k4.η, creA, tA4, none⟩], k4.η⟩
def s10 : S := { s9 with k := k5, right := setAt s9.right creA (some ⟨0, 2, 2, ΛA4', 3⟩) }

theorem committable_A4 : LocalExecutionAtCount ℓ 1 ΛA3' lwA4 (some ΛA4') :=
  ⟨⟨by simp [lwA4], trivial, ⟨(by decide : ownerOf k3.M gp = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwA4] at h⟩

theorem agent_conforms_A4 : WA.agentProgram I Ty.ag ΛA3' lwA4 :=
  ⟨⟨x3, by rw [ΛA3'_data]; exact agDec_enc x3, Or.inr ⟨[], ΛA3', x3, [], _, x4, [.compute (agEnc x4)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨gp, .inf 5, [], ci1, rfl, rfl, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [AgentWitness.outSteps]⟩, rfl, _, committable_A4.1⟩⟩, ag_cleared rfl rfl⟩

theorem realized_A4 : Execution ℓ k4.M 0 tA4 (applyPath k4.M tA4) :=
  ⟨by simp [tA4], ⟨⟨agEnc x3, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨agEnc x4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step10 : CEMStep ℓ M0 s9 (.commit creA 0 2 1 lwA4) s10 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA4) (r := some ΛA4') rfl (by decide) committable_A4
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A4⟩ ⟨creA, realized_A4, by decide, rfl, rfl⟩ ⟨ΛA4', viewAfterCommit_id _, rfl⟩
    (by simp [tA4, PrescribedNames, allocatedName])


def s11 : S := { s10 with right := setAt s10.right creA none }

theorem step11 : CEMStep ℓ M0 s10 (.release creA 0 2) s11 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 12–15. The Model Provider answers `ok(1, 6)` -/


def ΛM0 : LocalView E D := observe k5 2
def s12 : S :=
  { s11 with right := setAt s11.right creM (some ⟨2, 3, 0, ΛM0, 5⟩), issued := fun y => s11.issued y ∨ y = 3 }

theorem step12 : CEMStep ℓ M0 s11 (.acquire creM 2 3) s12 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creM) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛM0_data : ΛM0.data = modelEnc m0 := by decide

def lwM1 : List (LocalStep E D) :=
  [.read gn 0 (sg ci1), .compute (modelEnc mm1), .compute (modelEnc mm2)]
def ΛM1' : LocalView E D := lrun ΛM0 lwM1
def tM1 : List (GlobalStep Nat E D) :=
  [.read gp 0 (sg ci1), .compute 2 (modelEnc mm1), .compute 2 (modelEnc mm2)]
def k6 : EMState Nat E D := ⟨applyPath k5.M tM1, k5.J ++ [⟨k5.η, creM, tM1, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creM (some ⟨2, 3, 1, ΛM1', 5⟩) }

theorem committable_M1 : LocalExecutionAtCount ℓ 0 ΛM0 lwM1 (some ΛM1') :=
  ⟨⟨by simp [lwM1], ⟨(by decide : ownerOf k5.M gn = some 2), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwM1] at h⟩

theorem model_conforms_M1 : (WM.program I Ty.model).Translation ΛM0 lwM1 := by
  refine ⟨m0, by rw [ΛM0_data]; exact modelDec_enc m0, Or.inr ⟨lwM1.take 2, lrun ΛM0 (lwM1.take 2), mm1,
    [.channel gn (sg ci1)], [], mm2, [.compute (modelEnc mm2)], ?_,
    Or.inr (Or.inr (Or.inl ⟨gn, 1, 5, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_M1.1⟩⟩
  exact StandardProgram.Intake.channel (P := WM.program I Ty.model) (x1 := mm1) ⟨gn, ci1, rfl⟩
    ⟨gn, ci1, rfl, Or.inr ⟨1, 5, rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_M1 : Execution ℓ k5.M 2 tM1 (applyPath k5.M tM1) :=
  ⟨by simp [tM1], ⟨⟨by decide, by decide, modelEnc m0, by decide⟩, by decide, ⟨modelEnc m0 + sg ci1, by decide, trivial⟩, rfl, ⟨modelEnc mm1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creM 2 3 0 lwM1) s13 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tM1) (r := some ΛM1') rfl (by decide) committable_M1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M1⟩ ⟨creM, realized_M1, by decide, rfl, rfl⟩ ⟨ΛM1', viewAfterCommit_id _, rfl⟩
    (by simp [tM1, PrescribedNames, allocatedName])


theorem ΛM1'_data : ΛM1'.data = modelEnc mm2 := rfl

def lwM2 : List (LocalStep E D) :=
  [.compute (modelEnc mm3 + sg ok16), .write gn (modelEnc mm3) (sg ok16), .compute (modelEnc mm3)]
def ΛM2' : LocalView E D := lrun ΛM1' lwM2
def tM2 : List (GlobalStep Nat E D) :=
  [.compute 2 (modelEnc mm3 + sg ok16), .write gn (modelEnc mm3) (sg ok16), .compute 2 (modelEnc mm3)]
def k7 : EMState Nat E D := ⟨applyPath k6.M tM2, k6.J ++ [⟨k6.η, creM, tM2, none⟩], k6.η⟩
def s14 : S := { s13 with k := k7, right := setAt s13.right creM (some ⟨2, 3, 2, ΛM2', 5⟩) }

theorem committable_M2 : LocalExecutionAtCount ℓ 1 ΛM1' lwM2 (some ΛM2') :=
  ⟨⟨by simp [lwM2], trivial, ⟨(by decide : ownerOf k5.M gn = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwM2] at h⟩

theorem model_conforms_M2 : (WM.program I Ty.model).Translation ΛM1' lwM2 :=
  ⟨mm2, by rw [ΛM1'_data]; exact modelDec_enc mm2, Or.inr ⟨[], ΛM1', mm2, [], _, mm3, [.compute (modelEnc mm3)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨gn, 1, 5, 1, 6, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_M2.1⟩⟩

theorem realized_M2 : Execution ℓ k6.M 2 tM2 (applyPath k6.M tM2) :=
  ⟨by simp [tM2], ⟨⟨modelEnc mm2, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨modelEnc mm3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step14 : CEMStep ℓ M0 s13 (.commit creM 2 3 1 lwM2) s14 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tM2) (r := some ΛM2') rfl (by decide) committable_M2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M2⟩ ⟨creM, realized_M2, by decide, rfl, rfl⟩ ⟨ΛM2', viewAfterCommit_id _, rfl⟩
    (by simp [tM2, PrescribedNames, allocatedName])


def s15 : S := { s14 with right := setAt s14.right creM none }

theorem step15 : CEMStep ℓ M0 s14 (.release creM 2 3) s15 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 16–19. The second inference, on the first result, over the same binding -/


def ΛA4 : LocalView E D := observe k7 0
def s16 : S :=
  { s15 with right := setAt s15.right creA (some ⟨0, 4, 0, ΛA4, 7⟩), issued := fun y => s15.issued y ∨ y = 4 }

theorem step16 : CEMStep ℓ M0 s15 (.acquire creA 0 4) s16 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛA4_data : ΛA4.data = agEnc x4 := by decide

def lwA5 : List (LocalStep E D) :=
  [.read gp 0 (sg ok16), .compute (agEnc y2), .compute (agEnc x5)]
def ΛA5' : LocalView E D := lrun ΛA4 lwA5
def tA5 : List (GlobalStep Nat E D) :=
  [.read gn 0 (sg ok16), .compute 0 (agEnc y2), .compute 0 (agEnc x5)]
def k8 : EMState Nat E D := ⟨applyPath k7.M tA5, k7.J ++ [⟨k7.η, creA, tA5, none⟩], k7.η⟩
def s17 : S := { s16 with k := k8, right := setAt s16.right creA (some ⟨0, 4, 1, ΛA5', 7⟩) }

theorem committable_A5 : LocalExecutionAtCount ℓ 0 ΛA4 lwA5 (some ΛA5') :=
  ⟨⟨by simp [lwA5], ⟨(by decide : ownerOf k7.M gp = some 0), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwA5] at h⟩

theorem agent_conforms_A5 : WA.agentProgram I Ty.ag ΛA4 lwA5 := by
  refine ⟨⟨x4, by rw [ΛA4_data]; exact agDec_enc x4, Or.inr ⟨lwA5.take 2, lrun ΛA4 (lwA5.take 2), y2,
    [.channel gp (sg ok16)], [], x5, [.compute (agEnc x5)], ?_,
    Or.inr (Or.inr (Or.inr ⟨y2.pendingInputs, [], (3, some gp), [], [], [(gp, .inf 6)], by rw [List.append_nil], ⟨by decide, rfl⟩,
      (by decide : ((([] : List (Endpoint E × Endpoint E)), ([(gp, .inf 6)] : List (Endpoint E × AReq))) = ([], plan y2.hw y2.fresh))), no_replies _, keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A5.1⟩⟩,
    ag_cleared rfl rfl⟩
  exact StandardProgram.Intake.channel (P := WA.program I Ty.ag) (x1 := y2) ⟨gp, sg ok16, rfl⟩
    ⟨gp, sg ok16, rfl, Or.inl rfl⟩ (.nil _ _)

theorem realized_A5 : Execution ℓ k7.M 0 tA5 (applyPath k7.M tA5) :=
  ⟨by simp [tA5], ⟨⟨by decide, by decide, agEnc x4, by decide⟩, by decide, ⟨agEnc x4 + sg ok16, by decide, trivial⟩, rfl, ⟨agEnc y2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step17 : CEMStep ℓ M0 s16 (.commit creA 0 4 0 lwA5) s17 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA5) (r := some ΛA5') rfl (by decide) committable_A5
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A5⟩ ⟨creA, realized_A5, by decide, rfl, rfl⟩ ⟨ΛA5', viewAfterCommit_id _, rfl⟩
    (by simp [tA5, PrescribedNames, allocatedName])


theorem ΛA5'_data : ΛA5'.data = agEnc x5 := rfl

def lwA6 : List (LocalStep E D) :=
  [.compute (agEnc x6 + sg ci2), .write gp (agEnc x6) (sg ci2), .compute (agEnc x6)]
def ΛA6' : LocalView E D := lrun ΛA5' lwA6
def tA6 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x6 + sg ci2), .write gp (agEnc x6) (sg ci2), .compute 0 (agEnc x6)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tA6, k8.J ++ [⟨k8.η, creA, tA6, none⟩], k8.η⟩
def s18 : S := { s17 with k := k9, right := setAt s17.right creA (some ⟨0, 4, 2, ΛA6', 7⟩) }

theorem committable_A6 : LocalExecutionAtCount ℓ 1 ΛA5' lwA6 (some ΛA6') :=
  ⟨⟨by simp [lwA6], trivial, ⟨(by decide : ownerOf k7.M gp = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwA6] at h⟩

theorem agent_conforms_A6 : WA.agentProgram I Ty.ag ΛA5' lwA6 :=
  ⟨⟨x5, by rw [ΛA5'_data]; exact agDec_enc x5, Or.inr ⟨[], ΛA5', x5, [], _, x6, [.compute (agEnc x6)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨gp, .inf 6, [], ci2, rfl, rfl, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [AgentWitness.outSteps]⟩, rfl, _, committable_A6.1⟩⟩, ag_cleared rfl rfl⟩

theorem realized_A6 : Execution ℓ k8.M 0 tA6 (applyPath k8.M tA6) :=
  ⟨by simp [tA6], ⟨⟨agEnc x5, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨agEnc x6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step18 : CEMStep ℓ M0 s17 (.commit creA 0 4 1 lwA6) s18 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA6) (r := some ΛA6') rfl (by decide) committable_A6
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A6⟩ ⟨creA, realized_A6, by decide, rfl, rfl⟩ ⟨ΛA6', viewAfterCommit_id _, rfl⟩
    (by simp [tA6, PrescribedNames, allocatedName])


def s19 : S := { s18 with right := setAt s18.right creA none }

theorem step19 : CEMStep ℓ M0 s18 (.release creA 0 4) s19 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 20–23. The Model Provider answers `ok(2, 7)` -/


def ΛM2 : LocalView E D := observe k9 2
def s20 : S :=
  { s19 with right := setAt s19.right creM (some ⟨2, 5, 0, ΛM2, 9⟩), issued := fun y => s19.issued y ∨ y = 5 }

theorem step20 : CEMStep ℓ M0 s19 (.acquire creM 2 5) s20 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creM) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛM2_data : ΛM2.data = modelEnc mm3 := by decide

def lwM3 : List (LocalStep E D) :=
  [.read gn 0 (sg ci2), .compute (modelEnc mm4), .compute (modelEnc mm5)]
def ΛM3' : LocalView E D := lrun ΛM2 lwM3
def tM3 : List (GlobalStep Nat E D) :=
  [.read gp 0 (sg ci2), .compute 2 (modelEnc mm4), .compute 2 (modelEnc mm5)]
def k10 : EMState Nat E D := ⟨applyPath k9.M tM3, k9.J ++ [⟨k9.η, creM, tM3, none⟩], k9.η⟩
def s21 : S := { s20 with k := k10, right := setAt s20.right creM (some ⟨2, 5, 1, ΛM3', 9⟩) }

theorem committable_M3 : LocalExecutionAtCount ℓ 0 ΛM2 lwM3 (some ΛM3') :=
  ⟨⟨by simp [lwM3], ⟨(by decide : ownerOf k9.M gn = some 2), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwM3] at h⟩

theorem model_conforms_M3 : (WM.program I Ty.model).Translation ΛM2 lwM3 := by
  refine ⟨mm3, by rw [ΛM2_data]; exact modelDec_enc mm3, Or.inr ⟨lwM3.take 2, lrun ΛM2 (lwM3.take 2), mm4,
    [.channel gn (sg ci2)], [], mm5, [.compute (modelEnc mm5)], ?_,
    Or.inr (Or.inr (Or.inl ⟨gn, 2, 6, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_M3.1⟩⟩
  exact StandardProgram.Intake.channel (P := WM.program I Ty.model) (x1 := mm4) ⟨gn, ci2, rfl⟩
    ⟨gn, ci2, rfl, Or.inr ⟨2, 6, rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_M3 : Execution ℓ k9.M 2 tM3 (applyPath k9.M tM3) :=
  ⟨by simp [tM3], ⟨⟨by decide, by decide, modelEnc mm3, by decide⟩, by decide, ⟨modelEnc mm3 + sg ci2, by decide, trivial⟩, rfl, ⟨modelEnc mm4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step21 : CEMStep ℓ M0 s20 (.commit creM 2 5 0 lwM3) s21 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tM3) (r := some ΛM3') rfl (by decide) committable_M3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M3⟩ ⟨creM, realized_M3, by decide, rfl, rfl⟩ ⟨ΛM3', viewAfterCommit_id _, rfl⟩
    (by simp [tM3, PrescribedNames, allocatedName])


theorem ΛM3'_data : ΛM3'.data = modelEnc mm5 := rfl

def lwM4 : List (LocalStep E D) :=
  [.compute (modelEnc mm6 + sg ok27), .write gn (modelEnc mm6) (sg ok27), .compute (modelEnc mm6)]
def ΛM4' : LocalView E D := lrun ΛM3' lwM4
def tM4 : List (GlobalStep Nat E D) :=
  [.compute 2 (modelEnc mm6 + sg ok27), .write gn (modelEnc mm6) (sg ok27), .compute 2 (modelEnc mm6)]
def k11 : EMState Nat E D := ⟨applyPath k10.M tM4, k10.J ++ [⟨k10.η, creM, tM4, none⟩], k10.η⟩
def s22 : S := { s21 with k := k11, right := setAt s21.right creM (some ⟨2, 5, 2, ΛM4', 9⟩) }

theorem committable_M4 : LocalExecutionAtCount ℓ 1 ΛM3' lwM4 (some ΛM4') :=
  ⟨⟨by simp [lwM4], trivial, ⟨(by decide : ownerOf k9.M gn = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwM4] at h⟩

theorem model_conforms_M4 : (WM.program I Ty.model).Translation ΛM3' lwM4 :=
  ⟨mm5, by rw [ΛM3'_data]; exact modelDec_enc mm5, Or.inr ⟨[], ΛM3', mm5, [], _, mm6, [.compute (modelEnc mm6)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨gn, 2, 6, 2, 7, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_M4.1⟩⟩

theorem realized_M4 : Execution ℓ k10.M 2 tM4 (applyPath k10.M tM4) :=
  ⟨by simp [tM4], ⟨⟨modelEnc mm5, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨modelEnc mm6, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step22 : CEMStep ℓ M0 s21 (.commit creM 2 5 1 lwM4) s22 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tM4) (r := some ΛM4') rfl (by decide) committable_M4
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M4⟩ ⟨creM, realized_M4, by decide, rfl, rfl⟩ ⟨ΛM4', viewAfterCommit_id _, rfl⟩
    (by simp [tM4, PrescribedNames, allocatedName])


def s23 : S := { s22 with right := setAt s22.right creM none }

theorem step23 : CEMStep ℓ M0 s22 (.release creM 2 5) s23 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 24–27. The third inference, on the second result -/


def ΛA6 : LocalView E D := observe k11 0
def s24 : S :=
  { s23 with right := setAt s23.right creA (some ⟨0, 6, 0, ΛA6, 11⟩), issued := fun y => s23.issued y ∨ y = 6 }

theorem step24 : CEMStep ℓ M0 s23 (.acquire creA 0 6) s24 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛA6_data : ΛA6.data = agEnc x6 := by decide

def lwA7 : List (LocalStep E D) :=
  [.read gp 0 (sg ok27), .compute (agEnc y3), .compute (agEnc x7)]
def ΛA7' : LocalView E D := lrun ΛA6 lwA7
def tA7 : List (GlobalStep Nat E D) :=
  [.read gn 0 (sg ok27), .compute 0 (agEnc y3), .compute 0 (agEnc x7)]
def k12 : EMState Nat E D := ⟨applyPath k11.M tA7, k11.J ++ [⟨k11.η, creA, tA7, none⟩], k11.η⟩
def s25 : S := { s24 with k := k12, right := setAt s24.right creA (some ⟨0, 6, 1, ΛA7', 11⟩) }

theorem committable_A7 : LocalExecutionAtCount ℓ 0 ΛA6 lwA7 (some ΛA7') :=
  ⟨⟨by simp [lwA7], ⟨(by decide : ownerOf k11.M gp = some 0), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwA7] at h⟩

theorem agent_conforms_A7 : WA.agentProgram I Ty.ag ΛA6 lwA7 := by
  refine ⟨⟨x6, by rw [ΛA6_data]; exact agDec_enc x6, Or.inr ⟨lwA7.take 2, lrun ΛA6 (lwA7.take 2), y3,
    [.channel gp (sg ok27)], [], x7, [.compute (agEnc x7)], ?_,
    Or.inr (Or.inr (Or.inr ⟨y3.pendingInputs, [], (4, some gp), [], [], [(gp, .inf 7)], by rw [List.append_nil], ⟨by decide, rfl⟩,
      (by decide : ((([] : List (Endpoint E × Endpoint E)), ([(gp, .inf 7)] : List (Endpoint E × AReq))) = ([], plan y3.hw y3.fresh))), no_replies _, keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A7.1⟩⟩,
    ag_cleared rfl rfl⟩
  exact StandardProgram.Intake.channel (P := WA.program I Ty.ag) (x1 := y3) ⟨gp, sg ok27, rfl⟩
    ⟨gp, sg ok27, rfl, Or.inl rfl⟩ (.nil _ _)

theorem realized_A7 : Execution ℓ k11.M 0 tA7 (applyPath k11.M tA7) :=
  ⟨by simp [tA7], ⟨⟨by decide, by decide, agEnc x6, by decide⟩, by decide, ⟨agEnc x6 + sg ok27, by decide, trivial⟩, rfl, ⟨agEnc y3, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step25 : CEMStep ℓ M0 s24 (.commit creA 0 6 0 lwA7) s25 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA7) (r := some ΛA7') rfl (by decide) committable_A7
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A7⟩ ⟨creA, realized_A7, by decide, rfl, rfl⟩ ⟨ΛA7', viewAfterCommit_id _, rfl⟩
    (by simp [tA7, PrescribedNames, allocatedName])


theorem ΛA7'_data : ΛA7'.data = agEnc x7 := rfl

def lwA8 : List (LocalStep E D) :=
  [.compute (agEnc x8 + sg ci3), .write gp (agEnc x8) (sg ci3), .compute (agEnc x8)]
def ΛA8' : LocalView E D := lrun ΛA7' lwA8
def tA8 : List (GlobalStep Nat E D) :=
  [.compute 0 (agEnc x8 + sg ci3), .write gp (agEnc x8) (sg ci3), .compute 0 (agEnc x8)]
def k13 : EMState Nat E D := ⟨applyPath k12.M tA8, k12.J ++ [⟨k12.η, creA, tA8, none⟩], k12.η⟩
def s26 : S := { s25 with k := k13, right := setAt s25.right creA (some ⟨0, 6, 2, ΛA8', 11⟩) }

theorem committable_A8 : LocalExecutionAtCount ℓ 1 ΛA7' lwA8 (some ΛA8') :=
  ⟨⟨by simp [lwA8], trivial, ⟨(by decide : ownerOf k11.M gp = some 0), rfl⟩, trivial, rfl⟩, fun h => by simp [lwA8] at h⟩

theorem agent_conforms_A8 : WA.agentProgram I Ty.ag ΛA7' lwA8 :=
  ⟨⟨x7, by rw [ΛA7'_data]; exact agDec_enc x7, Or.inr ⟨[], ΛA7', x7, [], _, x8, [.compute (agEnc x8)], .nil _ _,
    Or.inr (Or.inr (Or.inl ⟨gp, .inf 7, [], ci3, rfl, rfl, rfl, rfl, rfl, rfl⟩)),
    Or.inl ⟨rfl, by simp [AgentWitness.outSteps]⟩, rfl, _, committable_A8.1⟩⟩, ag_cleared rfl rfl⟩

theorem realized_A8 : Execution ℓ k12.M 0 tA8 (applyPath k12.M tA8) :=
  ⟨by simp [tA8], ⟨⟨agEnc x7, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨agEnc x8, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step26 : CEMStep ℓ M0 s25 (.commit creA 0 6 1 lwA8) s26 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA8) (r := some ΛA8') rfl (by decide) committable_A8
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A8⟩ ⟨creA, realized_A8, by decide, rfl, rfl⟩ ⟨ΛA8', viewAfterCommit_id _, rfl⟩
    (by simp [tA8, PrescribedNames, allocatedName])


def s27 : S := { s26 with right := setAt s26.right creA none }

theorem step27 : CEMStep ℓ M0 s26 (.release creA 0 6) s27 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 28–31. The Model Provider answers `ok(3, 8)` -/


def ΛM4 : LocalView E D := observe k13 2
def s28 : S :=
  { s27 with right := setAt s27.right creM (some ⟨2, 7, 0, ΛM4, 13⟩), issued := fun y => s27.issued y ∨ y = 7 }

theorem step28 : CEMStep ℓ M0 s27 (.acquire creM 2 7) s28 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide) (executable_of_no_empty_record (cre := creM) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛM4_data : ΛM4.data = modelEnc mm6 := by decide

def lwM5 : List (LocalStep E D) :=
  [.read gn 0 (sg ci3), .compute (modelEnc mm7), .compute (modelEnc mm8)]
def ΛM5' : LocalView E D := lrun ΛM4 lwM5
def tM5 : List (GlobalStep Nat E D) :=
  [.read gp 0 (sg ci3), .compute 2 (modelEnc mm7), .compute 2 (modelEnc mm8)]
def k14 : EMState Nat E D := ⟨applyPath k13.M tM5, k13.J ++ [⟨k13.η, creM, tM5, none⟩], k13.η⟩
def s29 : S := { s28 with k := k14, right := setAt s28.right creM (some ⟨2, 7, 1, ΛM5', 13⟩) }

theorem committable_M5 : LocalExecutionAtCount ℓ 0 ΛM4 lwM5 (some ΛM5') :=
  ⟨⟨by simp [lwM5], ⟨(by decide : ownerOf k13.M gn = some 2), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwM5] at h⟩

theorem model_conforms_M5 : (WM.program I Ty.model).Translation ΛM4 lwM5 := by
  refine ⟨mm6, by rw [ΛM4_data]; exact modelDec_enc mm6, Or.inr ⟨lwM5.take 2, lrun ΛM4 (lwM5.take 2), mm7,
    [.channel gn (sg ci3)], [], mm8, [.compute (modelEnc mm8)], ?_,
    Or.inr (Or.inr (Or.inl ⟨gn, 3, 7, [], rfl, rfl, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_M5.1⟩⟩
  exact StandardProgram.Intake.channel (P := WM.program I Ty.model) (x1 := mm7) ⟨gn, ci3, rfl⟩
    ⟨gn, ci3, rfl, Or.inr ⟨3, 7, rfl, trivial, rfl⟩⟩ (.nil _ _)

theorem realized_M5 : Execution ℓ k13.M 2 tM5 (applyPath k13.M tM5) :=
  ⟨by simp [tM5], ⟨⟨by decide, by decide, modelEnc mm6, by decide⟩, by decide, ⟨modelEnc mm6 + sg ci3, by decide, trivial⟩, rfl, ⟨modelEnc mm7, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step29 : CEMStep ℓ M0 s28 (.commit creM 2 7 0 lwM5) s29 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tM5) (r := some ΛM5') rfl (by decide) committable_M5
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M5⟩ ⟨creM, realized_M5, by decide, rfl, rfl⟩ ⟨ΛM5', viewAfterCommit_id _, rfl⟩
    (by simp [tM5, PrescribedNames, allocatedName])


theorem ΛM5'_data : ΛM5'.data = modelEnc mm8 := rfl

def lwM6 : List (LocalStep E D) :=
  [.compute (modelEnc mm9 + sg ok38), .write gn (modelEnc mm9) (sg ok38), .compute (modelEnc mm9)]
def ΛM6' : LocalView E D := lrun ΛM5' lwM6
def tM6 : List (GlobalStep Nat E D) :=
  [.compute 2 (modelEnc mm9 + sg ok38), .write gn (modelEnc mm9) (sg ok38), .compute 2 (modelEnc mm9)]
def k15 : EMState Nat E D := ⟨applyPath k14.M tM6, k14.J ++ [⟨k14.η, creM, tM6, none⟩], k14.η⟩
def s30 : S := { s29 with k := k15, right := setAt s29.right creM (some ⟨2, 7, 2, ΛM6', 13⟩) }

theorem committable_M6 : LocalExecutionAtCount ℓ 1 ΛM5' lwM6 (some ΛM6') :=
  ⟨⟨by simp [lwM6], trivial, ⟨(by decide : ownerOf k13.M gn = some 2), rfl⟩, trivial, rfl⟩, fun h => by simp [lwM6] at h⟩

theorem model_conforms_M6 : (WM.program I Ty.model).Translation ΛM5' lwM6 :=
  ⟨mm8, by rw [ΛM5'_data]; exact modelDec_enc mm8, Or.inr ⟨[], ΛM5', mm8, [], _, mm9, [.compute (modelEnc mm9)], .nil _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨gn, 3, 7, 3, 8, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩))),
    Or.inl ⟨rfl, by simp [ToolWitness.replySteps]⟩, rfl, _, committable_M6.1⟩⟩

theorem realized_M6 : Execution ℓ k14.M 2 tM6 (applyPath k14.M tM6) :=
  ⟨by simp [tM6], ⟨⟨modelEnc mm8, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, ⟨modelEnc mm9, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step30 : CEMStep ℓ M0 s29 (.commit creM 2 7 1 lwM6) s30 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tM6) (r := some ΛM6') rfl (by decide) committable_M6
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_M6⟩ ⟨creM, realized_M6, by decide, rfl, rfl⟩ ⟨ΛM6', viewAfterCommit_id _, rfl⟩
    (by simp [tM6, PrescribedNames, allocatedName])


def s31 : S := { s30 with right := setAt s30.right creM none }

theorem step31 : CEMStep ℓ M0 s30 (.release creM 2 7) s31 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)


/-! ## 32–34. The Agent reads the third result and takes its final step -/


def ΛA8 : LocalView E D := observe k15 0
def s32 : S :=
  { s31 with right := setAt s31.right creA (some ⟨0, 8, 0, ΛA8, 15⟩), issued := fun y => s31.issued y ∨ y = 8 }

theorem step32 : CEMStep ℓ M0 s31 (.acquire creA 0 8) s32 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of_no_empty_record (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)


theorem ΛA8_data : ΛA8.data = agEnc x8 := by decide

def lwA9 : List (LocalStep E D) :=
  [.read gp 0 (sg ok38), .compute (agEnc y4), .compute (agEnc x9)]
def ΛA9' : LocalView E D := lrun ΛA8 lwA9
def tA9 : List (GlobalStep Nat E D) :=
  [.read gn 0 (sg ok38), .compute 0 (agEnc y4), .compute 0 (agEnc x9)]
def k16 : EMState Nat E D := ⟨applyPath k15.M tA9, k15.J ++ [⟨k15.η, creA, tA9, none⟩], k15.η⟩
def s33 : S := { s32 with k := k16, right := setAt s32.right creA (some ⟨0, 8, 1, ΛA9', 15⟩) }

theorem committable_A9 : LocalExecutionAtCount ℓ 0 ΛA8 lwA9 (some ΛA9') :=
  ⟨⟨by simp [lwA9], ⟨(by decide : ownerOf k15.M gp = some 0), by decide⟩, trivial, trivial, rfl⟩, fun h => by simp [lwA9] at h⟩

theorem agent_conforms_A9 : WA.agentProgram I Ty.ag ΛA8 lwA9 := by
  refine ⟨⟨x8, by rw [ΛA8_data]; exact agDec_enc x8, Or.inr ⟨lwA9.take 2, lrun ΛA8 (lwA9.take 2), y4,
    [.channel gp (sg ok38)], [], x9, [.compute (agEnc x9)], ?_,
    Or.inr (Or.inr (Or.inr ⟨y4.pendingInputs, [], (5, some gp), [], [], [], by rw [List.append_nil], ⟨by decide, rfl⟩,
      (by decide : ((([] : List (Endpoint E × Endpoint E)), ([] : List (Endpoint E × AReq))) = ([], plan y4.hw y4.fresh))), no_replies _, keeps _, rfl, rfl⟩)), Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A9.1⟩⟩,
    ag_cleared rfl rfl⟩
  exact StandardProgram.Intake.channel (P := WA.program I Ty.ag) (x1 := y4) ⟨gp, sg ok38, rfl⟩
    ⟨gp, sg ok38, rfl, Or.inl rfl⟩ (.nil _ _)

theorem realized_A9 : Execution ℓ k15.M 0 tA9 (applyPath k15.M tA9) :=
  ⟨by simp [tA9], ⟨⟨by decide, by decide, agEnc x8, by decide⟩, by decide, ⟨agEnc x8 + sg ok38, by decide, trivial⟩, rfl, ⟨agEnc y4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step33 : CEMStep ℓ M0 s32 (.commit creA 0 8 0 lwA9) s33 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA9) (r := some ΛA9') rfl (by decide) committable_A9
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A9⟩ ⟨creA, realized_A9, by decide, rfl, rfl⟩ ⟨ΛA9', viewAfterCommit_id _, rfl⟩
    (by simp [tA9, PrescribedNames, allocatedName])


def s34 : S := { s33 with right := setAt s33.right creA none }

theorem step34 : CEMStep ℓ M0 s33 (.release creA 0 8) s34 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## Conformance and type stability -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creA ∨ c = creR ∨ c = creM

theorem decM_ag {Λ : LocalView E D} {x : AS} (h : Λ.data = agEnc x) :
    (MessageMultiset.theOnly Λ.data).bind decM = some ⟨.ag, x⟩ := by
  rw [h]
  show ((MessageMultiset.theOnly (MessageMultiset.single (encAgMsg x))).bind decM) = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  show (decAgMsg (encAgMsg x)).map _ = _
  rw [decAgMsg_enc]; rfl

theorem decM_reg {Λ : LocalView E D} {x : RS} (h : Λ.data = regEnc x) :
    (MessageMultiset.theOnly Λ.data).bind decM = some ⟨.reg, x⟩ := by
  rw [h]
  show ((MessageMultiset.theOnly (MessageMultiset.single (encMsg x))).bind decM) = _
  rw [MessageMultiset.theOnly_single, Option.bind_some]
  show (decodeMsg (encMsg x)).map _ = _
  rw [decodeMsg_encMsg]; rfl

theorem decM_model {Λ : LocalView E D} {x : TS} (h : Λ.data = modelEnc x) :
    (MessageMultiset.theOnly Λ.data).bind decM = some ⟨.model, x⟩ := by
  rw [h]; rfl

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (agEnc x0) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.ag, x0, decM_ag (Λ := { observe k0 0 with data := agEnc x0 }) rfl, trivial, ⟨rfl, rfl⟩⟩
  · have h1 : M0.2.lookup 1 = some (regEnc b0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.reg, b0, decM_reg (Λ := { observe k0 0 with data := regEnc b0 }) rfl, trivial,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have h2 : M0.2.lookup 2 = some (modelEnc m0) := by decide
    rw [h2] at hd; cases hd
    exact ⟨.model, m0, rfl, trivial, ⟨rfl, rfl⟩⟩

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
theorem reg_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : W.registryProgram I Ty.reg Λ lw) :
    I.program .reg Λ lw := by rw [reg_program_eq]; exact h
theorem model_prog {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WM.program I Ty.model).Translation Λ lw) :
    I.program .model Λ lw := by rw [model_program_eq]; exact h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s34 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (decM_ag ΛA0_data) (ag_prog agent_conforms_A1)) <|
  .step (conformingStep_of_commit step3 rfl (decM_ag ΛA1'_data) (ag_prog agent_conforms_A2)) <|
  .step (conformingStep_of_not_commit step4 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step5 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step6 rfl (decM_reg ΛR0_data) (reg_prog registry_conforms_1)) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step9 rfl (decM_ag ΛA2_data) (ag_prog agent_conforms_A3)) <|
  .step (conformingStep_of_commit step10 rfl (decM_ag ΛA3'_data) (ag_prog agent_conforms_A4)) <|
  .step (conformingStep_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step13 rfl (decM_model ΛM0_data) (model_prog model_conforms_M1)) <|
  .step (conformingStep_of_commit step14 rfl (decM_model ΛM1'_data) (model_prog model_conforms_M2)) <|
  .step (conformingStep_of_not_commit step15 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step17 rfl (decM_ag ΛA4_data) (ag_prog agent_conforms_A5)) <|
  .step (conformingStep_of_commit step18 rfl (decM_ag ΛA5'_data) (ag_prog agent_conforms_A6)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step20 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step21 rfl (decM_model ΛM2_data) (model_prog model_conforms_M3)) <|
  .step (conformingStep_of_commit step22 rfl (decM_model ΛM3'_data) (model_prog model_conforms_M4)) <|
  .step (conformingStep_of_not_commit step23 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step24 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step25 rfl (decM_ag ΛA6_data) (ag_prog agent_conforms_A7)) <|
  .step (conformingStep_of_commit step26 rfl (decM_ag ΛA7'_data) (ag_prog agent_conforms_A8)) <|
  .step (conformingStep_of_not_commit step27 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step28 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step29 rfl (decM_model ΛM4_data) (model_prog model_conforms_M5)) <|
  .step (conformingStep_of_commit step30 rfl (decM_model ΛM5'_data) (model_prog model_conforms_M6)) <|
  .step (conformingStep_of_not_commit step31 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step32 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step33 rfl (decM_ag ΛA8_data) (ag_prog agent_conforms_A9)) <|
  .single (conformingStep_of_not_commit step34 (fun _ _ _ _ _ h => by cases h))

/-- Type stability on the run: the Agent, the registry and the Model Provider hold data of the type of
    their initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k16.J).executor b = some c → Conforming c → k16.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k16.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creA 0 0, s1⟩,
   ⟨s1, .commit creA 0 0 0 lwA1, s2⟩,
   ⟨s2, .commit creA 0 0 1 lwA2, s3⟩,
   ⟨s3, .release creA 0 0, s4⟩,
   ⟨s4, .acquire creR 1 1, s5⟩,
   ⟨s5, .commit creR 1 1 0 lwR1, s6⟩,
   ⟨s6, .release creR 1 1, s7⟩,
   ⟨s7, .acquire creA 0 2, s8⟩,
   ⟨s8, .commit creA 0 2 0 lwA3, s9⟩,
   ⟨s9, .commit creA 0 2 1 lwA4, s10⟩,
   ⟨s10, .release creA 0 2, s11⟩,
   ⟨s11, .acquire creM 2 3, s12⟩,
   ⟨s12, .commit creM 2 3 0 lwM1, s13⟩,
   ⟨s13, .commit creM 2 3 1 lwM2, s14⟩,
   ⟨s14, .release creM 2 3, s15⟩,
   ⟨s15, .acquire creA 0 4, s16⟩,
   ⟨s16, .commit creA 0 4 0 lwA5, s17⟩,
   ⟨s17, .commit creA 0 4 1 lwA6, s18⟩,
   ⟨s18, .release creA 0 4, s19⟩,
   ⟨s19, .acquire creM 2 5, s20⟩,
   ⟨s20, .commit creM 2 5 0 lwM3, s21⟩,
   ⟨s21, .commit creM 2 5 1 lwM4, s22⟩,
   ⟨s22, .release creM 2 5, s23⟩,
   ⟨s23, .acquire creA 0 6, s24⟩,
   ⟨s24, .commit creA 0 6 0 lwA7, s25⟩,
   ⟨s25, .commit creA 0 6 1 lwA8, s26⟩,
   ⟨s26, .release creA 0 6, s27⟩,
   ⟨s27, .acquire creM 2 7, s28⟩,
   ⟨s28, .commit creM 2 7 0 lwM5, s29⟩,
   ⟨s29, .commit creM 2 7 1 lwM6, s30⟩,
   ⟨s30, .release creM 2 7, s31⟩,
   ⟨s31, .acquire creA 0 8, s32⟩,
   ⟨s32, .commit creA 0 8 0 lwA9, s33⟩,
   ⟨s33, .release creA 0 8, s34⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8, rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15, rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22, rfl, step23, rfl, step24, rfl, step25, rfl, step26, rfl, step27, rfl, step28, rfl, step29, rfl, step30, rfl, step31, rfl, step32, rfl, step33, rfl, step34, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## The contracts on the run (applications of the general theorems) -/

theorem agent_programs : SatisfiedThroughout (fun h => ∀ c ∈ h, WA.agentProgram I Ty.ag c.view c.steps) creA tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s1.right creA = some ⟨0, 0, 0, ΛA0, 0⟩))
    exact agent_conforms_A1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s2.right creA = some ⟨0, 0, 1, ΛA1', 0⟩))
    exact agent_conforms_A2
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s8.right creA = some ⟨0, 2, 0, ΛA2, 3⟩))
    exact agent_conforms_A3
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s9.right creA = some ⟨0, 2, 1, ΛA3', 3⟩))
    exact agent_conforms_A4
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s16.right creA = some ⟨0, 4, 0, ΛA4, 7⟩))
    exact agent_conforms_A5
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s17.right creA = some ⟨0, 4, 1, ΛA5', 7⟩))
    exact agent_conforms_A6
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s24.right creA = some ⟨0, 6, 0, ΛA6, 11⟩))
    exact agent_conforms_A7
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s25.right creA = some ⟨0, 6, 1, ΛA7', 11⟩))
    exact agent_conforms_A8
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s32.right creA = some ⟨0, 8, 0, ΛA8, 15⟩))
    exact agent_conforms_A9

theorem registry_programs : SatisfiedThroughout (fun h => ∀ c ∈ h, W.registryProgram I Ty.reg c.view c.steps) creR tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s5.right creR = some ⟨1, 1, 0, ΛR0, 2⟩))
    exact registry_conforms_1

theorem model_programs : SatisfiedThroughout (fun h => ∀ c ∈ h, (WM.program I Ty.model).Translation c.view c.steps) creM tr := by
  refine satisfiedThroughout_of_commits ?_
  intro st hst a rid n lw r hl hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s12.right creM = some ⟨2, 3, 0, ΛM0, 5⟩))
    exact model_conforms_M1
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s13.right creM = some ⟨2, 3, 1, ΛM1', 5⟩))
    exact model_conforms_M2
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s20.right creM = some ⟨2, 5, 0, ΛM2, 9⟩))
    exact model_conforms_M3
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s21.right creM = some ⟨2, 5, 1, ΛM3', 9⟩))
    exact model_conforms_M4
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s28.right creM = some ⟨2, 7, 0, ΛM4, 13⟩))
    exact model_conforms_M5
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s29.right creM = some ⟨2, 7, 1, ΛM5', 13⟩))
    exact model_conforms_M6

theorem agent_creation (t : Nat) (d : D) (hd : creationData M0 (stateAt M0 tr t).k.J creA = some d) : d = agEnc x0 :=
  Option.some.inj (hd.symm.trans (by decide : M0.2.lookup 0 = some (agEnc x0)))

/-- **The Agent contract on the run**: the Agent satisfies its contract on its retained history at every
    prefix of the run (`AgentWitness.satisfies_contract_throughout`). -/
theorem agent_satisfies_contract_throughout : SatisfiedThroughout (fun h => WA.agent.Contract h) creA tr :=
  AgentWitness.satisfies_contract_throughout (I := I) (τ := Ty.ag) coreRun valid_M0 agDec_enc
    (fun t _ d hd => by rw [agent_creation t d hd]; exact ⟨x0, agDec_enc x0, rfl, rfl⟩) agent_programs

/-- The harness writes no call itself: the resolve and every inference go through
    program-managed keys. -/
theorem harnessCallFree : WA.HarnessCallFree := by
  rintro _ _ _ _ ⟨_, rfl⟩ p v hm
  exact absurd hm List.not_mem_nil

/-- **Caller discipline on the run**: on the Agent's retained history at every
    prefix of the run, a key written in a call (the resolve or an inference) is written by one commit only,
    through one endpoint, for one request (`AgentWitness.calls_keyed`). -/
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

/-- **The standard registry contract on the run** (`StandardRegistryWitness.satisfies_contract_throughout`):
    the binding it hands out is a fresh dup of its table entry. -/
theorem registry_satisfies_contract_throughout : SatisfiedThroughout (fun h => W.registry.Contract h) creR tr := by
  refine StandardRegistryWitness.satisfies_contract_throughout (I := I) (τ := Ty.reg) coreRun valid_M0 regDec_enc
    messages ?_ registry_programs
  intro t _ d hd
  have h1 : M0.2.lookup 1 = some (regEnc b0) := by decide
  have hd' : d = regEnc b0 := Option.some.inj (hd.symm.trans h1)
  subst hd'
  exact ⟨b0, regDec_enc b0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The Tool contract on the run for the Model Provider** (`ToolWitness.satisfies_contract_throughout`),
    for its three inferences over the binding. -/
theorem model_satisfies_contract_throughout : SatisfiedThroughout (fun h => WM.tool.Contract h) creM tr := by
  refine ToolWitness.satisfies_contract_throughout (I := I) (τ := Ty.model) coreRun valid_M0 replies modelDec_enc ?_
    model_programs
  intro t _ d hd
  have hd' : d = modelEnc m0 := Option.some.inj (hd.symm.trans (by decide : M0.2.lookup 2 = some (modelEnc m0)))
  subst hd'
  exact ⟨m0, modelDec_enc m0, rfl, rfl⟩

/-- The pure standard Agent Pu1 for the run's Agent: no intake of its program takes in external input
    (`AgentWitness.no_external_input`). -/
theorem agent_pure : ∀ (Λ : LocalView E D) x wi Λk xk evs, (WA.program I Ty.ag).Intake Λ x wi Λk xk evs →
    ∀ e ∈ evs, ∃ p m, e = .channel p m :=
  fun _ _ _ _ _ _ h => AgentWitness.no_external_input h

/-! ## Computed on the run -/

/-- The calls the Agent writes, commit by commit, along the run. -/
def agentWrites : List (List (Endpoint E × D)) :=
  tr.filterMap fun st => match st.label with
    | .commit c _ _ _ lw => if c = creA then some (writesOf lw) else none
    | _ => none

/-- Computed: the Agent's commits write one resolve call through the RegistryRef's end `e₀⁺`
    and then only inference calls, all through the binding `g⁺`, under the keys `0`–`3`. -/
theorem resolved_once : agentWrites =
    [[], [(e0p, sg cR)], [], [(gp, sg ci1)], [], [(gp, sg ci2)], [], [(gp, sg ci3)], []] := by
  decide

/-- Computed: after the registry's commit, the Agent owns the binding's end `g⁺` and the Model
    Provider owns its far end `g⁻`; the registry keeps its table entry `e₁⁺`. -/
theorem binding_connects_model : ownerOf k3.M gp = some 0 ∧ ownerOf k3.M gn = some 2 ∧ ownerOf k3.M e1p = some 1 := by
  decide

/-- Computed: the Agent reads the binding and keeps it: its work state holds `g⁺` from the
    binding step on, and the RegistryRef is unchanged. -/
theorem binding_kept : x3.hw = (2, some gp) ∧ x9.hw = (5, some gp) ∧ x9.registryRef = .endpoint e0p :=
  ⟨rfl, rfl, rfl⟩

/-- Computed: each inference is on the result of the previous one (`5 ↦ 6 ↦ 7 ↦ 8`): the
    Model Provider's record holds the three completed inferences, and the third result reached
    the Agent. -/
theorem three_inferences : mm9.record = [(gn, 3, .done 7 8), (gn, 3, .intent 7), (gn, 2, .done 6 7), (gn, 2, .intent 6),
    (gn, 1, .done 5 6), (gn, 1, .intent 5)] ∧ mm9.state = 3 ∧ (observe k15 0).incoming gp = sg ok38 :=
  ⟨rfl, rfl, by decide⟩

end Entelia.SEL.Runs.AgenticResources
