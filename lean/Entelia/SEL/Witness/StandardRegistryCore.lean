/-
  Entelia-SEL — the standard registry witness under Core's registry contract (D17.8)
  The same program `registryProgram` satisfies Core's contract R (`Registry.Contract`, C5.2)
  for its Core part `W.registry.core`, together with the standard registry contract
  (`StandardRegistry.Contract`): one program, both contracts (joint realizability).
  * Consistency: an intake only reads and computes; a Register adds an endpoint owned and not
    reserved at the read; a Create adds its own spawn end, owned to the end of the commit
    (`spawn_owned`); every other transition keeps the table and `Res` and transfers only
    endpoints that are neither entries nor reserved (fresh bound ends, upstream bindings,
    detached members), so designated endpoints stay owned.
  * Additions: the table gains entries only through Register at intake or Create, each
    accepted by `Allow` at its read and recorded in `regs` with its read index; the assignment
    reads the record from the committed state, with no choice, and assigns a Create its spawn,
    the commit's first (`create_spawnIndex`), with Core's Create effect reused from the Generic
    Registry (`createFragment`, `create_effect`).
  * X1: every ok-answer (register, unregister, lookup, Create) answers a request read through
    the same end in the same commit and accepted by `Allow`, with C5.2's effect in that commit
    (`core_answers_grounded`); SEL's messages are not Core answers (`CoreAnswers`). X2 is the
    protocol's (`StopReserved`), as for Core's Generic Registry.
-/
import Entelia.SEL.Witness.StandardRegistry

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {N K E Msg Key Req Dsc : Type} [DecidableEq N] [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

local notation "C" => MessageMultiset Msg

/-! ## Ownership along a fragment -/

/-- A fragment with no `close` keeps every endpoint it does not transfer. -/
theorem path_keeps_owned {ℓ : C → C → Prop} {r : Endpoint E} :
    ∀ (w : List (LocalStep E C)) {Λ Λ' : LocalView E C}, LocalExecutionPath ℓ Λ w (some Λ') →
      (∀ p q, LocalStep.transfer p q ∈ w → p ≠ r) → (∀ e, LocalStep.close e ∉ w) → Λ.owned r → Λ'.owned r
  | [], Λ, Λ', h, _, _, hr => by
    simp only [LocalExecutionPath, Option.some.injEq] at h; subst h; exact hr
  | t :: w, Λ, Λ', h, ht, hc, hr => by
    obtain ⟨-, h⟩ := h
    have ht' : ∀ p q, LocalStep.transfer p q ∈ w → p ≠ r := fun p q hm => ht p q (List.mem_cons_of_mem _ hm)
    have hc' : ∀ e, LocalStep.close e ∉ w := fun e hm => hc e (List.mem_cons_of_mem _ hm)
    cases t with
    | compute d => exact path_keeps_owned w h ht' hc' hr
    | write p d v => exact path_keeps_owned w h ht' hc' hr
    | read p u v => exact path_keeps_owned w h ht' hc' hr
    | spawn v e σ => exact path_keeps_owned w h ht' hc' (.inl hr)
    | duplicate q f σ => exact path_keeps_owned w h ht' hc' (.inl (.inl hr))
    | transfer p q =>
      exact path_keeps_owned w h ht' hc' ⟨hr, .inl (Ne.symm (ht p q List.mem_cons_self))⟩
    | close e => exact absurd List.mem_cons_self (hc e)
    | terminate => simp only [applyLocalStep] at h; cases h.2

namespace StandardRegistryWitness

variable {W : StandardRegistryWitness N K E Msg Key Req Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-! ## What a transition does to designated endpoints -/

/-- Every transfer of a transition moves an endpoint that is neither an entry nor reserved at its
    end. -/
theorem transition_transfer_undesignated {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc}
    {o : List (LocalStep E C)} (T : W.Transition Λ x o x') {p q : Endpoint E} (hm : LocalStep.transfer p q ∈ o) :
    (∀ n, entryOf n x'.table ≠ some p) ∧ p ∉ x'.reserved := by
  rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hme, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
  all_goals first
    | exact absurd hm List.not_mem_nil
    | (simp [ToolWitness.replySteps] at hm; done)
    | skip
  · simp [ToolWitness.replySteps] at hm; obtain ⟨rfl, -⟩ := hm; exact ⟨hfe, hfr⟩
  · simp [ToolWitness.replySteps] at hm; obtain ⟨rfl, -⟩ := hm; exact ⟨hge, hgr⟩
  · simp [ToolWitness.replySteps] at hm; obtain ⟨rfl, -⟩ := hm; exact ⟨hfe, hfr⟩
  · simp [ToolWitness.replySteps] at hm; obtain ⟨rfl, -⟩ := hm
    exact ⟨fun n h => (entryOf_dropAliases h).2 rfl, her⟩

/-- No transition closes a channel. -/
theorem transition_no_close {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc}
    {o : List (LocalStep E C)} (T : W.Transition Λ x o x') (e : E) : LocalStep.close e ∉ o := by
  intro hm
  rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hme, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
  all_goals first
    | exact absurd hm List.not_mem_nil
    | simp [ToolWitness.replySteps] at hm

/-- Transitions keep the registration records, except a Create, which records its own. -/
theorem transition_regs {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc}
    {o : List (LocalStep E C)} (T : W.Transition Λ x o x') :
    x'.regs = x.regs ∨ ∃ ρ m n j, x.pending = some (.create ρ m n j) ∧ entryOf n x.table = none ∧
      x'.regs = (n, m, j) :: x.regs := by
  rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hme, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
  all_goals first
    | exact .inl rfl
    | exact .inr ⟨ρ, m, n, j, hp, hn, rfl⟩

/-- After the intake, a transition keeps every owned endpoint designated by the table or `Res`. -/
theorem transition_keeps_designated {ℓ : C → C → Prop} {Λk Λ' : LocalView E C}
    {xk x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)} {d : C} (T : W.Transition Λk xk o x')
    (hp : LocalExecutionPath ℓ Λk (o ++ [LocalStep.compute d]) (some Λ')) {r : Endpoint E}
    (hr : (∃ n, entryOf n x'.table = some r) ∨ r ∈ x'.reserved) (ho : Λk.owned r) : Λ'.owned r := by
  refine path_keeps_owned _ hp (fun p q hm => ?_) (fun e hm => ?_) ho
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨hne, hnr⟩ := transition_transfer_undesignated T hm
      rintro rfl
      rcases hr with ⟨n, hn⟩ | hr
      · exact hne n hn
      · exact hnr hr
    · simp at hm
  · rcases List.mem_append.1 hm with hm | hm
    · exact transition_no_close T e hm
    · simp at hm

/-- The Create fragment keeps its spawn end to the end of the commit. -/
theorem spawn_owned {ℓ : C → C → Prop} {Λk Λ' : LocalView E C} {d1 d2 d3 v : C} {e : E} {σ : Sign}
    {ρ : Endpoint E} {μ : Msg}
    (hp : LocalExecutionPath ℓ Λk ((LocalStep.compute d1 :: .spawn v e σ :: ToolWitness.replySteps d2 ρ μ) ++
      [LocalStep.compute d3]) (some Λ')) : Λ'.owned ⟨e, σ⟩ := by
  simp only [ToolWitness.replySteps, List.cons_append, List.nil_append, LocalExecutionPath, applyLocalStep,
    Option.some.injEq] at hp
  obtain ⟨-, -, -, -, -, rfl⟩ := hp
  exact .inr rfl

/-! ## Consistency -/

/-- The Core part reads the table and `Res` of the decoded state. -/
theorem core_entry {d : C} {x : StandardRegistryState N E Msg Key Dsc} (hd : W.decode d = some x) (n : N) :
    W.registry.core.entry d n = entryOf n x.table := by
  change (W.decode d).bind _ = _
  rw [hd]; rfl

theorem core_reserved {d : C} {x : StandardRegistryState N E Msg Key Dsc} (hd : W.decode d = some x) (p : Endpoint E) :
    W.registry.core.reserved d p ↔ p ∈ x.reserved := by
  change (∃ x', W.decode d = some x' ∧ p ∈ x'.reserved) ↔ _
  rw [hd]
  exact ⟨fun ⟨x', hx', hp⟩ => by injection hx' with hx'; subst hx'; exact hp, fun hp => ⟨x, rfl, hp⟩⟩

/-- The final view of a commit of the program, for any legality `ℓ`: the transition's fragment
    after the intake, ending with the data of the new state. -/
theorem commit_final {ℓ : C → C → Prop} {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {Λk : LocalView E C}
    {x0 xk x' : StandardRegistryState N E Msg Key Dsc} (F : W.IntakeFacts Λ x0 wi Λk xk)
    (hl : LocalExecution ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) :
    LocalExecutionPath ℓ Λk (o ++ [LocalStep.compute (W.enc x')]) (some Λ') ∧ Λ'.data = W.enc x' := by
  refine ⟨?_, by rw [CEM.localExecution_data hl, lpriv_append_compute]⟩
  have h2 := hl.2
  rw [List.append_assoc] at h2
  exact localExecutionPath_suffix h2 F.view

/-- C5.2 (1) for the standard registry witness: every commit is consistent. -/
theorem core_consistent (hget : ∀ x, W.decode (W.enc x) = some x) {ℓ : C → C → Prop}
    {c : CommittedExecution E C} (hB : W.registryProgram I τ c.view c.steps) :
    Registry.Consistent W.registry.core ℓ c.view c.steps := by
  intro Λ' hl
  obtain ⟨x0, wi, Λk, xk, o, x', hx0, F, T, hw, -⟩ := commit_shape hget hB hl.1
  rw [hw] at hl
  obtain ⟨hp, hd⟩ := commit_final F hl
  have hx' : W.decode Λ'.data = some x' := by rw [hd]; exact hget x'
  obtain ⟨-, hres, -⟩ := transition_keeps T
  have hres0 : x'.reserved = x0.reserved := by rw [hres, F.reserved]
  refine ⟨fun hall p hp' => ?_, fun hun n p he hr => ?_⟩
  · rcases hp' with ⟨n, he⟩ | hr
    · rw [core_entry hx'] at he
      rcases transition_table T he with he' | ⟨ρ, m, j, κ, v, e, σ, -, -, -, rfl, -, -, -, -, ho⟩
      · apply transition_keeps_designated T hp (.inl ⟨n, he⟩)
        rw [F.owned]
        rcases F.newEntries n p he' with he0 | ⟨ho, -⟩
        · exact hall p (.inl ⟨n, by rw [core_entry hx0]; exact he0⟩)
        · exact ho
      · -- the spawn end of a Create
        rw [ho] at hp
        exact spawn_owned hp
    · rw [core_reserved hx'] at hr
      apply transition_keeps_designated T hp (.inr hr)
      rw [F.owned]
      exact hall p (.inr ((core_reserved hx0 p).2 (hres0 ▸ hr)))
  · rw [core_entry hx'] at he
    rw [core_reserved hx', hres0] at hr
    rcases transition_table T he with he | ⟨_, _, _, _, _, _, _, -, -, -, rfl, hnr, -⟩
    · rcases F.newEntries n p he with he0 | ⟨-, hnr⟩
      · exact hun n p (by rw [core_entry hx0]; exact he0) ((core_reserved hx0 p).2 hr)
      · exact hnr hr
    · exact hnr (by rw [F.reserved]; exact hr)

/-! ## Additions -/

theorem findKey_append_of_mem {α β : Type} [DecidableEq α] {a : α} :
    ∀ {l : List (α × β)} (l' : List (α × β)), (∃ t ∈ l, t.1 = a) → ∃ b, findKey a (l ++ l') = some b ∧ (a, b) ∈ l
  | [], _, ⟨_, ht, _⟩ => absurd ht List.not_mem_nil
  | (a', b') :: l, l', ⟨t, ht, hta⟩ => by
    by_cases h : a' = a
    · subst h; exact ⟨b', by simp [findKey], List.mem_cons_self⟩
    · have hl : ∃ t ∈ l, t.1 = a := by
        rcases List.mem_cons.1 ht with rfl | ht
        · exact absurd hta h
        · exact ⟨t, ht, hta⟩
      obtain ⟨b, hb, hm⟩ := findKey_append_of_mem l' hl
      exact ⟨b, by simp only [List.cons_append, findKey, h, ↓reduceIte]; exact hb, List.mem_cons_of_mem _ hm⟩

/-- The request occurrence of an addition of name `n` in commit `k`: the registration record of
    `n` in the committed state, at its intake index. -/
def registrationRequest [Inhabited Msg] (W : StandardRegistryWitness N K E Msg Key Req Dsc)
    (h : List (CommittedExecution E C)) (k : Nat) (n : N) : MessageOccurrence Msg :=
  match h[k]? with
  | some c =>
    match W.decode c.view.data, (commitFinalView c).bind (fun Λ' => W.decode Λ'.data) with
    | some x0, some x =>
      match findKey n x.regs with
      | some (μ, i) => ⟨(k, i - 2 * x0.reads), μ, 0⟩
      | none => ⟨(k, 0), default, 0⟩
    | _, _ => ⟨(k, 0), default, 0⟩
  | none => ⟨(0, 0), default, 0⟩

/-- Whether a registry request is a Create. -/
def isCreate : Option (Registry.Request N K E) → Bool
  | some (.create ..) => true
  | _ => false

/-- Core's Generic Registry with this witness's Core part (C5.1), whose Create fragment from data
    `d` is the steps of `CreateTransition`: its encoding is constantly `d`; its queue, protocol and
    decoder are not used. It lets the witness reuse the Generic Registry's Create effect
    (`GenericRegistry.create_effect`). -/
def createFragment (W : StandardRegistryWitness N K E Msg Key Req Dsc) (d : C) : GenericRegistry N K E Msg :=
  ⟨⟨fun _ => none, fun _ => False, fun _ => none⟩, W.registry.core, W.registry.ρE, W.okMsg, W.refusalMsg,
    fun _ => d, fun _ => none⟩

/-- The Create fragment of the witness has Core's Create effect (C4.2: no access grant, no
    handover; the child holds exactly its spawn end's dual), by the Generic Registry's. -/
theorem create_effect {Λ Λk : LocalView E C} {wi : List (LocalStep E C)} {xk x' : StandardRegistryState N E Msg Key Dsc}
    {v : C} {e : E} {σ : Sign} {ρ : Endpoint E} {m : Msg} (hwi : viewAfterSteps Λ wi = some Λk)
    (hprov : W.providerRole.prov { Λk with data := W.enc xk + v } none m v [])
    (henv : CreationEnvironment W.registry.ρE v ⟨e, σ.flip⟩ [] none) :
    Provider.ProvisioningEffectAt (CreationEnvironment W.registry.ρE) W.registry.core.provider m none [] Λ
      (wi ++ (LocalStep.compute (W.enc xk + v) :: .spawn v e σ :: ToolWitness.replySteps (W.enc x') ρ (W.okMsg m []))
        ++ [LocalStep.compute (W.enc x')]) [wi.length + 1] (wi.length + 1) ⟨e, σ⟩ :=
  GenericRegistry.create_effect (W := W.createFragment (W.enc xk)) (xk := ⟨[], [], [], 0⟩) (d' := W.enc x')
    (d'' := W.enc x') hwi hprov henv

/-- The first spawn of a commit whose transition is a Create is the Create's spawn. -/
theorem create_spawnIndex {cm : CommittedExecution E C} {wi : List (LocalStep E C)} {x0 xk x' : StandardRegistryState N E Msg Key Dsc}
    {Λk : LocalView E C} {v : C} {e : E} {σ : Sign} {ρ : Endpoint E} {m : Msg}
    (F : W.IntakeFacts cm.view x0 wi Λk xk)
    (hw : cm.steps = wi ++ (LocalStep.compute (W.enc xk + v) :: .spawn v e σ ::
      ToolWitness.replySteps (W.enc x') ρ (W.okMsg m [])) ++ [LocalStep.compute (W.enc x')]) :
    GenericRegistry.firstSpawn cm.steps = wi.length + 1 := by
  rw [hw, List.append_assoc, GenericRegistry.firstSpawn_append wi _ F.steps]
  simp [GenericRegistry.firstSpawn]

/-! ## X1 and the contract -/

/-- The witness's messages under Core's answer function: its ok and refusal answers are Core
    answers to the request they carry; SEL's reply, call, admin, migration, listing and `members`
    messages are not Core answers. A witness hypothesis on the encoding (protocol
    interpretation), like `Messages`. -/
structure CoreAnswers (W : StandardRegistryWitness N K E Msg Key Req Dsc) (π : Protocol E Msg) : Prop where
  ok : ∀ m Ns, π.ans (W.okMsg m Ns) = some (m, .ok Ns)
  refused : ∀ m, π.ans (W.refusalMsg m) = some (m, .refused)
  reply : ∀ κ out, π.ans (W.replyMessage κ out) = none
  call : ∀ κ q, π.ans (W.callMessage κ q) = none
  admin : ∀ e, π.ans (W.adminAnswer e) = none
  offer : ∀ i e, π.ans (W.offerMessage i e) = none
  consent : ∀ i e, π.ans (W.consentMessage i e) = none
  moved : ∀ i e, π.ans (W.movedMessage i e) = none
  list : ∀ κ L, π.ans (W.listReplyMessage κ L) = none
  members : ∀ κ L, π.ans (W.membersReplyMessage κ L) = none

section Answers

variable (hget : ∀ x, W.decode (W.enc x) = some x) (hM : W.Messages) {d0 : MessageMultiset Msg}
  {x00 : StandardRegistryState N E Msg Key Dsc} (h0 : W.decode d0 = some x00) (hinit : (W.program I τ).Init x00)
  {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, W.registryProgram I τ c.view c.steps)
include hget hM h0 hinit hl hB

/-- Every addition of a commit is a Register or a Create read in its intake, accepted by `Allow`
    at the read: a Register of an endpoint owned and not reserved at the end of the commit, or a
    Create with Core's Create effect at the commit's first spawn, whose registration record is the
    first of the commit's final records. -/
theorem registrationRequest_spec [Inhabited Msg] {k : Nat} {c : CommittedExecution E C} {n : N} {p : Endpoint E}
    (hk : h[k]? = some c) (hadd : Registry.Adds W.registry.core c n p) :
    ∃ (i : Nat), ∃ μ cb u Λr Λ', W.registrationRequest h k n = ⟨(k, i), μ, 0⟩ ∧
      c.steps[i]? = some (LocalStep.read cb u (MessageMultiset.single μ)) ∧
      viewAfterSteps c.view (c.steps.take i) = some Λr ∧ W.allow Λr cb μ ∧ commitFinalView c = some Λ' ∧
      ((W.request μ = some (.register n p) ∧ Λ'.owned p ∧ ¬ W.registry.core.reserved Λ'.data p) ∨
       (∃ κ, W.request μ = some (.create n κ) ∧
         Registry.CreateEffect W.registry.core W.registry.ρE μ n c.view c.steps [GenericRegistry.assignedSpawnIndex h k n]
           (GenericRegistry.assignedSpawnIndex h k n) p ∧
         ∃ x' t rest, W.decode Λ'.data = some x' ∧ x'.regs = (n, t) :: rest)) := by
  obtain ⟨Λ', hv, hen, hen0⟩ := hadd
  have hne : c.steps ≠ [] := by
    intro h0
    simp only [commitFinalView, h0, viewAfterSteps, Option.some.injEq] at hv
    subst hv; exact hen0 hen
  obtain ⟨x0, hx0, hI⟩ := inv_all hget hM h0 hinit hl hB k c hk
  obtain ⟨x1, wi, Λk, xk, o, x', Λ'', hx1, F, T, hw, hv', hx', hlx⟩ :=
    step_facts hget (hB c (List.mem_of_getElem? hk)) hne
  rw [hx0] at hx1; injection hx1 with hx1; subst hx1
  rw [hv] at hv'; injection hv' with hv'; subst hv'
  obtain ⟨-, hres, -⟩ := transition_keeps T
  rw [core_entry hx'] at hen
  have hen' := hen
  rw [core_entry hx0] at hen0
  obtain ⟨hp, -⟩ := commit_final F (hw ▸ hlx)
  have hrq : ∀ t, findKey n x'.regs = some t → W.registrationRequest h k n = ⟨(k, t.2 - 2 * x0.reads), t.1, 0⟩ := by
    intro t ht
    unfold registrationRequest
    rw [hk]
    dsimp only
    rw [hx0, hv, Option.bind_some, hx']
    dsimp only
    rw [ht]
  rcases transition_table T hen with hen | ⟨ρ, m, j, κ, v, e, σ, hpk, hq, hn, rfl, hr, hprov, henv, hregs', ho⟩
  · -- a Register taken in at intake
    obtain ⟨new, hregs, hcov, hnew⟩ := F.regs
    have hin : ∃ t ∈ new, t.1 = n := by
      rcases hcov n p hen with h0 | h0
      · exact absurd h0 hen0
      · exact h0
    obtain ⟨⟨μ, j⟩, hfind, hmem⟩ := findKey_append_of_mem x0.regs hin
    obtain ⟨-, cb, f, Λr, hra, hvr, hal, hq, hf, ho, hfr⟩ := hnew (n, μ, j) hmem
    dsimp only at hra hvr hal hq hf ho hfr
    rw [hen] at hf; injection hf with hf; subst hf
    obtain ⟨u, hu⟩ := commit_read F hw hra
    have hfind' : findKey n x'.regs = some (μ, j) := by
      rcases transition_regs T with hr' | ⟨ρ, m, n1, j1, -, hn1, hr'⟩
      · rw [hr', hregs, hfind]
      · have hne1 : n1 ≠ n := fun h1 => by rw [h1, hen] at hn1; cases hn1
        rw [hr', findKey_cons_ne _ _ hne1, hregs, hfind]
    refine ⟨j - 2 * x0.reads, μ, cb, u, Λr, Λ', hrq _ hfind', hu, ?_, hal, hv, .inl ⟨hq, ?_, ?_⟩⟩
    · rw [commit_take F hw (Nat.le_of_lt hra.1)]; exact hvr
    · apply transition_keeps_designated T hp (.inl ⟨n, hen'⟩)
      rw [F.owned]; exact ho
    · rw [core_reserved hx', hres, F.reserved]; exact hfr
  · -- a Create, executed by the transition on the request it read
    obtain ⟨-, Λr, hra, hvr, hs⟩ := F.created hI.pending ρ m n j hpk
    obtain ⟨-, -, -, -, -, hal⟩ := slotFill_create hs
    obtain ⟨u, hu⟩ := commit_read F hw hra
    rw [ho] at hw
    have hsp : GenericRegistry.assignedSpawnIndex h k n = wi.length + 1 := by
      simp only [GenericRegistry.assignedSpawnIndex, hk]; exact create_spawnIndex F hw
    refine ⟨j - 2 * x0.reads, m, ρ, u, Λr, Λ', hrq _ (by rw [hregs', findKey_cons_self]), hu, ?_, hal, hv,
      .inr ⟨κ, hq, ⟨?_, Λ', hv, by rw [core_entry hx']; exact hen', by rw [core_entry hx0]; exact hen0⟩, x', (m, j),
        xk.regs, hx', hregs'⟩⟩
    · rw [commit_take F (ho ▸ hw) (Nat.le_of_lt hra.1)]; exact hvr
    · rw [hsp, hw]; exact create_effect F.view hprov henv

/-- C5.2 (2) for the standard registry witness: the addition assignment, read from the
    registration records with no choice; a Create's effect is its spawn, the commit's first. -/
def additionAssignment [Inhabited Msg] : Registry.AdditionAssignment W.registry.core W.registry.ρE h where
  request := W.registrationRequest h
  spawnIndex := GenericRegistry.assignedSpawnIndex h
  effect k n := if isCreate (W.request (W.registrationRequest h k n).message) then [GenericRegistry.assignedSpawnIndex h k n] else []
  grounded k c n p hk hadd := by
    obtain ⟨i, μ, cb, u, Λr, Λ', hrq, hs, hvr, hal, hv, hcase⟩ :=
      registrationRequest_spec hget hM h0 hinit hl hB hk hadd
    rw [hrq]
    refine ⟨cb, ?_, Nat.le_refl _, ⟨Λr, ?_, hal⟩, ?_⟩
    · exact ⟨u, MessageMultiset.single μ, by simp [stepAt, hk, hs], by rw [count_single_self]; exact Nat.one_pos⟩
    · simp [viewAt, hk, hvr]
    · rcases hcase with ⟨hq, ho, hnr⟩ | ⟨κ, hq, hce, -⟩
      · exact .inr ⟨hq, Λ', hv, ho, hnr⟩
      · refine .inl ⟨κ, hq, ?_⟩
        simp only [hq, isCreate, ↓reduceIte]
        exact hce
  injective k k' c c' n n' p p' hk hk' ha ha' hne heq := by
    obtain ⟨i, μ, -, -, -, Λ1, hrq, -, -, -, -, hc⟩ := registrationRequest_spec hget hM h0 hinit hl hB hk ha
    obtain ⟨i', μ', -, -, -, Λ2, hrq', -, -, -, -, hc'⟩ := registrationRequest_spec hget hM h0 hinit hl hB hk' ha'
    rw [hrq, hrq'] at heq
    injection heq with hs hm
    injection hs with hkk
    subst hkk hm
    rcases hc with ⟨hq, -⟩ | ⟨κ, hq, -⟩ <;> rcases hc' with ⟨hq', -⟩ | ⟨κ', hq', -⟩ <;> rw [hq] at hq' <;>
      simp only [Option.some.injEq, reduceCtorEq, Registry.Request.register.injEq,
        Registry.Request.create.injEq] at hq'
    · exact hne (by rw [hq'.1])
    · exact hne (by rw [hq'.1])
  disjoint k c n n' p p' hk ha ha' hne i t _ _ hi hi' := by
    obtain ⟨_, μ, _, _, _, Λ1, hrq, -, -, -, hv, hc⟩ := registrationRequest_spec hget hM h0 hinit hl hB hk ha
    obtain ⟨_, μ', _, _, _, Λ2, hrq', -, -, -, hv', hc'⟩ := registrationRequest_spec hget hM h0 hinit hl hB hk ha'
    rcases hc with ⟨hq, -⟩ | ⟨κ, hq, -, x1, t1, r1, hx1, hr1⟩
    · simp [hrq, hq, isCreate] at hi
    rcases hc' with ⟨hq', -⟩ | ⟨κ', hq', -, x2, t2, r2, hx2, hr2⟩
    · simp [hrq', hq', isCreate] at hi'
    rw [hv] at hv'; injection hv' with hv'; subst hv'
    rw [hx1] at hx2; injection hx2 with hx2; subst hx2
    rw [hr1] at hr2; injection hr2 with hr2; injection hr2 with hnn
    exact hne hnn

/-- X1 for the standard registry witness: every ok-answer it writes (to a register, an unregister
    or a lookup) answers a request read through the same end in the same commit, accepted by
    `Allow` at the read, with the effect of C5.2 in that commit (the committed register or
    removal, or a fresh binding). -/
theorem core_answers_grounded {π : Protocol E Msg} (hA : W.CoreAnswers π) :
    AnswersGrounded π (fun v => W.registry.core.request v ≠ none ∨ W.registry.core.provider.isRequest v)
      (Registry.Acceptance W.registry.core) (Registry.Result W.registry.core W.registry.ρE) h := by
  intro mo cb m Ns ⟨⟨d, v, hst, hcnt⟩, hans⟩ _
  rcases mo with ⟨⟨k, j⟩, μm, cp⟩
  cases hk : h[k]? with
  | none => simp [stepAt, hk] at hst
  | some c =>
  have hsc : c.steps[j]? = some (LocalStep.write cb d v) := by simpa [stepAt, hk] using hst
  have hne : c.steps ≠ [] := by intro h0; rw [h0] at hsc; simp at hsc
  obtain ⟨x0, hx0, hI⟩ := inv_all hget hM h0 hinit hl hB k c hk
  obtain ⟨x1, wi, Λk, xk, o, x', Λ', hx1, F, T, hw, hv', hx', hlx⟩ := step_facts hget (hB c (List.mem_of_getElem? hk)) hne
  rw [hx0] at hx1; injection hx1 with hx1; subst hx1
  obtain ⟨hp, -⟩ := commit_final F (hw ▸ hlx)
  obtain ⟨μ, rfl, hcl⟩ := transition_write T (commit_write F hw hsc)
  obtain ⟨hmμ, -⟩ := count_single_lt hcnt
  change π.ans μm = _ at hans
  change μm = _ at hmμ
  rw [hmμ] at hans
  rcases hcl with ⟨_, _, _, _, _, _, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl, _⟩ | hsv
  · rw [hA.reply] at hans; cases hans
  · rw [hA.reply] at hans; cases hans
  · rw [hA.reply] at hans; cases hans
  · rw [hA.call] at hans; cases hans
  · rw [hA.reply] at hans; cases hans
  · rw [hA.reply] at hans; cases hans
  · rw [hA.reply] at hans; cases hans
  · rw [hA.admin] at hans; cases hans
  · rw [hA.offer] at hans; cases hans
  · rw [hA.consent] at hans; cases hans
  · rw [hA.moved] at hans; cases hans
  rcases hsv with ⟨m0, n, f, hpd, hq, he, ho, hr, hx'', rfl⟩ | ⟨m0, n, hpd, htab, rfl⟩ |
    ⟨m0, n, e, f, σ, hpd, he, hx'', rfl, hd, ht⟩ | ⟨m0, rfl⟩ | ⟨κ, φ, -, -, rfl⟩ | ⟨κ, -, -, rfl⟩ |
    ⟨m0, rfl, n, j, hpd, ρ', m', n', j', κ, v, e, σ, δ, hp', hq, -, hn, -, hprov, henv, hx'', ho⟩
  · -- the answer to a register taken in at intake
    rw [hA.ok] at hans
    simp only [Option.some.injEq, Prod.mk.injEq, Outcome.ok.injEq] at hans
    obtain ⟨rfl, rfl⟩ := hans
    obtain ⟨i, p, μr, Λr, r1, -, -, hvr, -, hs⟩ := pending_read hk F hw hI.pending hpd
    obtain ⟨rfl, rfl, n', f', hq', -, hal, hn'⟩ := slotFill_registered hs
    rw [hq] at hq'
    simp only [Option.some.injEq, Registry.Request.register.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    refine ⟨⟨(k, i), _, 0⟩, r1, rfl, Nat.le_refl _, ⟨Λr, hvr, .inl ⟨fun h' => ?_, hal⟩⟩, k, c, [], Nat.le_refl _,
      Nat.le_refl _, hk, .inr (.inr (.inl ⟨rfl, n, f, hq, rfl, Λ', hv', ?_, ?_, ?_, ?_⟩))⟩
    · change W.request _ = none at h'; rw [hq] at h'; cases h'
    · rw [core_entry hx', hx'']; exact he
    · exact transition_keeps_designated T hp (.inl ⟨n, by rw [hx'']; exact he⟩) ho
    · rw [core_reserved hx', hx'']; exact hr
    · rw [core_entry hx0, hn']; simp
  · -- the answer to an unregister
    rw [hA.ok] at hans
    simp only [Option.some.injEq, Prod.mk.injEq, Outcome.ok.injEq] at hans
    obtain ⟨rfl, rfl⟩ := hans
    obtain ⟨i, p, μr, Λr, r1, -, -, hvr, -, hs⟩ := pending_read hk F hw hI.pending hpd
    obtain ⟨rfl, rfl, hq, -, hal⟩ := slotFill_unregister hs
    refine ⟨⟨(k, i), _, 0⟩, r1, rfl, Nat.le_refl _, ⟨Λr, hvr, .inl ⟨fun h' => ?_, hal⟩⟩, k, c, [], Nat.le_refl _,
      Nat.le_refl _, hk, .inr (.inr (.inr (.inl ⟨rfl, n, hq, rfl, Λ', hv', ?_⟩)))⟩
    · change W.request _ = none at h'; rw [hq] at h'; cases h'
    · rw [core_entry hx', htab]; exact entryOf_unbind_self n _
  · -- the answer to a lookup: a fresh binding
    rw [hA.ok] at hans
    simp only [Option.some.injEq, Prod.mk.injEq, Outcome.ok.injEq] at hans
    obtain ⟨rfl, rfl⟩ := hans
    obtain ⟨i, p, μr, Λr, r1, -, -, hvr, -, hs⟩ := pending_read hk F hw hI.pending hpd
    obtain ⟨rfl, rfl, hq, hal⟩ := slotFill_lookup hs
    obtain ⟨jd, hjd⟩ := commit_index_of_mem F hw hd
    obtain ⟨jt, hjt⟩ := commit_index_of_mem F hw ht
    refine ⟨⟨(k, i), _, 0⟩, r1, rfl, Nat.le_refl _, ⟨Λr, hvr, .inl ⟨fun h' => ?_, hal⟩⟩, k, c, [jd, jt],
      Nat.le_refl _, Nat.le_refl _, hk, .inl ⟨n, hq, jd, jt, e, f, σ, hjd, .inr ⟨Λ', hv', ?_⟩, hjt, rfl, by simp⟩⟩
    · change W.request _ = none at h'; rw [hq] at h'; cases h'
    · rw [core_entry hx', hx'']; exact he
  · rw [hA.refused] at hans; simp at hans
  · rw [hA.list] at hans; cases hans
  · rw [hA.members] at hans; cases hans
  · -- the answer to a Create: Core's Create effect, at the commit's first spawn
    rw [hA.ok] at hans
    simp only [Option.some.injEq, Prod.mk.injEq, Outcome.ok.injEq] at hans
    obtain ⟨rfl, rfl⟩ := hans
    rw [hpd] at hp'
    simp only [Option.some.injEq, RegistryWork.create.injEq] at hp'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp'
    obtain ⟨i, p, μr, Λr, r1, -, -, hvr, -, hs⟩ := pending_read hk F hw hI.pending hpd
    obtain ⟨rfl, rfl, -, -, -, hal⟩ := slotFill_create hs
    rw [ho] at hw
    refine ⟨⟨(k, i), _, 0⟩, r1, rfl, Nat.le_refl _, ⟨Λr, hvr, .inl ⟨fun h' => ?_, hal⟩⟩, k, c, [wi.length + 1],
      Nat.le_refl _, Nat.le_refl _, hk, .inr (.inl ⟨n, κ, wi.length + 1, ⟨e, σ⟩, hq, rfl, ?_, Λ', hv', ?_, ?_⟩)⟩
    · change W.request _ = none at h'; rw [hq] at h'; cases h'
    · rw [hw]; exact create_effect F.view hprov henv
    · rw [core_entry hx', hx'']; exact entryOf_cons_self _ _ _
    · rw [core_entry hx0]
      intro h1
      rw [F.table _ _ h1] at hn
      cases hn

/-- Core's contract R (C5.2) for the standard registry witness, on every linked history of its
    commits from initial data. -/
theorem satisfies_core_contract [Inhabited Msg] {π : Protocol E Msg} (hA : W.CoreAnswers π)
    (hstop : StopReserved π (fun v => W.registry.core.request v ≠ none ∨ W.registry.core.provider.isRequest v))
    {ℓ : C → C → Prop} : Registry.Contract W.registry.core π W.registry.ρE ℓ h :=
  ⟨fun c hc => core_consistent hget (hB c hc), ⟨additionAssignment hget hM h0 hinit hl hB⟩,
    core_answers_grounded hget hM h0 hinit hl hB hA, hstop⟩

/-- Joint realizability of the standard registry (D17.8): one program satisfies both Core's
    contract R for its Core part, with its ok-answers grounded, and the standard registry
    contract. -/
theorem joint_contract [Inhabited Msg] {π : Protocol E Msg} (hA : W.CoreAnswers π)
    (hstop : StopReserved π (fun v => W.registry.core.request v ≠ none ∨ W.registry.core.provider.isRequest v))
    {ℓ : C → C → Prop} : Registry.Contract W.registry.core π W.registry.ρE ℓ h ∧ W.registry.Contract h :=
  ⟨satisfies_core_contract hget hM h0 hinit hl hB hA hstop, satisfies_contract hget hM h0 hinit hl hB⟩

end Answers

end StandardRegistryWitness

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- Both contracts along a Core run, restores included: each retained history of the
    executor running the standard registry program. -/
theorem StandardRegistryWitness.joint_contract_throughout [Inhabited Msg]
    {W : StandardRegistryWitness N K (ChannelName E0 X) Msg Key Req Dsc}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hget : ∀ x, W.decode (W.enc x) = some x) (hM : W.Messages)
    {π : Protocol (ChannelName E0 X) Msg} (hA : W.CoreAnswers π)
    (hstop : StopReserved π (fun v => W.registry.core.request v ≠ none ∨ W.registry.core.provider.isRequest v))
    {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d →
      ∃ x, W.decode d = some x ∧ (W.program I τ).Init x)
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, W.registryProgram I τ c.view c.steps) cre tr) :
    SatisfiedThroughout (fun h => Registry.Contract W.registry.core π W.registry.ρE ℓ h ∧ W.registry.Contract h)
      cre tr := by
  intro t ht
  have hl := retained_linked hrun hv t ht cre
  cases hh : retainedHistory cre (tr.take t) with
  | nil =>
    refine ⟨⟨fun c hc => absurd hc List.not_mem_nil, ⟨⟨fun _ _ => ⟨(0, 0), default, 0⟩, fun _ _ => 0, fun _ _ => [],
      fun _ _ _ _ hk => by simp at hk, fun _ _ _ _ _ _ _ _ hk => by simp at hk, fun _ _ _ _ _ _ hk => by simp at hk⟩⟩,
      fun mo _ _ _ ⟨⟨_, _, hst, _⟩, _⟩ => by simp [stepAt] at hst, hstop⟩, StandardRegistry.contract_nil _⟩
  | cons c h' =>
    rw [hh] at hl
    have hd := hl.1
    have hB' := hB t ht
    rw [hh] at hB'
    obtain ⟨x, hx, hix⟩ := hinit t ht _ hd
    exact StandardRegistryWitness.joint_contract hget hM hx hix (hd ▸ hl) hB' hA hstop

end Run

end Witness

end Entelia.SEL
