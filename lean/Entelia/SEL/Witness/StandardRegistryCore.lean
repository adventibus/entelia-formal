/-
  Entelia-SEL — the standard registry witness under Core's registry contract (D17.8)
  The same program `registryProgram` satisfies Core's contract R (`Registry.Contract`, C5.2)
  for its Core part `W.registry.core`, together with the standard registry contract
  (`StandardRegistry.Contract`): one program, both contracts (joint realizability).
  * Consistency: an intake only reads and computes; a Register adds an endpoint owned and not
    reserved at the read; every transition keeps the table and `Res` and transfers only
    endpoints that are neither entries nor reserved (fresh bound ends, upstream bindings,
    detached members), so designated endpoints stay owned.
  * Additions: the table gains entries only through Register at intake, each accepted by
    `Allow` at its read and recorded in `regs` with its intake index; the assignment reads the
    record from the committed state, with no choice. No Create: the witness implements only
    the operations it needs.
  * X1: the witness writes no Core answer (`CoreSilent`), so X1 holds by operation scope;
    X2 is the protocol's (`StopReserved`), as for Core's Generic Registry.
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

/-- Every transfer of a transition moves an endpoint that is neither an entry nor reserved. -/
theorem transition_transfer_undesignated {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc}
    {o : List (LocalStep E C)} (T : W.Transition Λ x o x') {p q : Endpoint E} (hm : LocalStep.transfer p q ∈ o) :
    (∀ n, entryOf n x.table ≠ some p) ∧ p ∉ x.reserved := by
  rcases T with ⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hme, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, hent, had, hfw, her, rfl, rfl⟩
  · exact absurd hm List.not_mem_nil
  · simp [ToolWitness.replySteps] at hm; obtain ⟨rfl, -⟩ := hm; exact ⟨hfe, hfr⟩
  · simp [ToolWitness.replySteps] at hm
  · simp [ToolWitness.replySteps] at hm
  · simp [ToolWitness.replySteps] at hm
  · simp [ToolWitness.replySteps] at hm; obtain ⟨rfl, -⟩ := hm; exact ⟨hge, hgr⟩
  · simp [ToolWitness.replySteps] at hm
  · simp [ToolWitness.replySteps] at hm
  · simp [ToolWitness.replySteps] at hm
  · exact absurd hm List.not_mem_nil
  · exact absurd hm List.not_mem_nil
  · simp [ToolWitness.replySteps] at hm
  · simp [ToolWitness.replySteps] at hm
  · simp [ToolWitness.replySteps] at hm; obtain ⟨rfl, -⟩ := hm; exact ⟨hent, her⟩

/-- No transition closes a channel. -/
theorem transition_no_close {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc}
    {o : List (LocalStep E C)} (T : W.Transition Λ x o x') (e : E) : LocalStep.close e ∉ o := by
  intro hm
  rcases T with ⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hme, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, hent, had, hfw, her, rfl, rfl⟩
  all_goals first
    | exact absurd hm List.not_mem_nil
    | simp [ToolWitness.replySteps] at hm

/-- Transitions keep the registration records. -/
theorem transition_regs {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc}
    {o : List (LocalStep E C)} (T : W.Transition Λ x o x') : x'.regs = x.regs := by
  rcases T with ⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hme, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, hent, had, hfw, her, rfl, rfl⟩
  all_goals rfl

/-- After the intake, a transition keeps every owned endpoint designated by the table or `Res`. -/
theorem transition_keeps_designated {ℓ : C → C → Prop} {Λk Λ' : LocalView E C}
    {xk x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)} {d : C} (T : W.Transition Λk xk o x')
    (hp : LocalExecutionPath ℓ Λk (o ++ [LocalStep.compute d]) (some Λ')) {r : Endpoint E}
    (hr : (∃ n, entryOf n xk.table = some r) ∨ r ∈ xk.reserved) (ho : Λk.owned r) : Λ'.owned r := by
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
  obtain ⟨-, htab, -, hres, -⟩ := transition_keeps T
  have hres0 : x'.reserved = x0.reserved := by rw [hres, F.reserved]
  refine ⟨fun hall p hp' => ?_, fun hun n p he hr => ?_⟩
  · rcases hp' with ⟨n, he⟩ | hr
    · rw [core_entry hx', htab] at he
      apply transition_keeps_designated T hp (.inl ⟨n, he⟩)
      rw [F.owned]
      rcases F.newEntries n p he with he0 | ⟨ho, -⟩
      · exact hall p (.inl ⟨n, by rw [core_entry hx0]; exact he0⟩)
      · exact ho
    · rw [core_reserved hx', hres0] at hr
      apply transition_keeps_designated T hp (.inr (F.reserved ▸ hr))
      rw [F.owned]
      exact hall p (.inr ((core_reserved hx0 p).2 hr))
  · rw [core_entry hx', htab] at he
    rw [core_reserved hx', hres0] at hr
    rcases F.newEntries n p he with he0 | ⟨-, hnr⟩
    · exact hun n p (by rw [core_entry hx0]; exact he0) ((core_reserved hx0 p).2 hr)
    · exact hnr hr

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

/-- Every addition of a commit is a Register read in its intake, accepted by `Allow` at the read,
    of an endpoint owned and not reserved at the end of the commit. -/
theorem registrationRequest_spec [Inhabited Msg] (hget : ∀ x, W.decode (W.enc x) = some x)
    {h : List (CommittedExecution E C)} (hB : ∀ c ∈ h, W.registryProgram I τ c.view c.steps)
    {k : Nat} {c : CommittedExecution E C} {n : N} {p : Endpoint E} (hk : h[k]? = some c)
    (hadd : Registry.Adds W.registry.core c n p) :
    ∃ (i : Nat), ∃ μ cb u Λr Λ', W.registrationRequest h k n = ⟨(k, i), μ, 0⟩ ∧
      c.steps[i]? = some (LocalStep.read cb u (MessageMultiset.single μ)) ∧
      viewAfterSteps c.view (c.steps.take i) = some Λr ∧ W.allow Λr cb μ ∧
      W.request μ = some (.register n p) ∧ commitFinalView c = some Λ' ∧ Λ'.owned p ∧
      ¬ W.registry.core.reserved Λ'.data p := by
  obtain ⟨Λ', hv, hen, hen0⟩ := hadd
  have hne : c.steps ≠ [] := by
    intro h0
    simp only [commitFinalView, h0, viewAfterSteps, Option.some.injEq] at hv
    subst hv; exact hen0 hen
  obtain ⟨x0, wi, Λk, xk, o, x', Λ'', hx0, F, T, hw, hv', hx', hl⟩ :=
    step_facts hget (hB c (List.mem_of_getElem? hk)) hne
  rw [hv] at hv'; injection hv' with hv'; subst hv'
  obtain ⟨-, htab, -, hres, -⟩ := transition_keeps T
  rw [core_entry hx', htab] at hen
  rw [core_entry hx0] at hen0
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
  rw [hw] at hl
  obtain ⟨hp, -⟩ := commit_final F hl
  refine ⟨j - 2 * x0.reads, μ, cb, u, Λr, Λ', ?_, hu, ?_, hal, hq, hv, ?_, ?_⟩
  · unfold registrationRequest
    rw [hk]
    dsimp only
    rw [hx0, hv, Option.bind_some, hx']
    dsimp only
    rw [transition_regs T, hregs, hfind]
  · rw [commit_take F hw (Nat.le_of_lt hra.1)]; exact hvr
  · apply transition_keeps_designated T hp (.inl ⟨n, hen⟩)
    rw [F.owned]; exact ho
  · rw [core_reserved hx', hres, F.reserved]; exact hfr

/-- C5.2 (2) for the standard registry witness: the addition assignment, read from the
    registration records with no choice. -/
def additionAssignment [Inhabited Msg] (hget : ∀ x, W.decode (W.enc x) = some x)
    (ρE : EnvironmentInterpretation E C) {h : List (CommittedExecution E C)}
    (hB : ∀ c ∈ h, W.registryProgram I τ c.view c.steps) : Registry.AdditionAssignment W.registry.core ρE h where
  request := W.registrationRequest h
  spawnIndex _ _ := 0
  effect _ _ := []
  grounded k c n p hk hadd := by
    obtain ⟨i, μ, cb, u, Λr, Λ', hrq, hs, hvr, hal, hq, hv, ho, hnr⟩ := registrationRequest_spec hget hB hk hadd
    rw [hrq]
    refine ⟨cb, ?_, Nat.le_refl _, ⟨Λr, ?_, hal⟩, .inr ⟨hq, Λ', hv, ho, hnr⟩⟩
    · exact ⟨u, MessageMultiset.single μ, by simp [stepAt, hk, hs], by rw [count_single_self]; exact Nat.one_pos⟩
    · simp [viewAt, hk, hvr]
  injective k k' c c' n n' p p' hk hk' ha ha' hne heq := by
    obtain ⟨i, μ, -, -, -, -, hrq, -, -, -, hq, -⟩ := registrationRequest_spec hget hB hk ha
    obtain ⟨i', μ', -, -, -, -, hrq', -, -, -, hq', -⟩ := registrationRequest_spec hget hB hk' ha'
    rw [hrq, hrq'] at heq
    injection heq with hs hm
    injection hs with hkk
    subst hkk hm
    rw [hq] at hq'
    injection hq' with hq'
    injection hq' with hnn
    exact hne (by rw [hnn])
  disjoint _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi := absurd hi List.not_mem_nil

/-! ## X1 and the contract -/

/-- The messages the witness writes are not Core answers: SEL's reply, call, admin and migration
    messages carry no Core outcome. A witness hypothesis on the encoding (protocol
    interpretation), like `Messages`. -/
structure CoreSilent (W : StandardRegistryWitness N K E Msg Key Req Dsc) (π : Protocol E Msg) : Prop where
  reply : ∀ κ out, π.ans (W.replyMessage κ out) = none
  call : ∀ κ q, π.ans (W.callMessage κ q) = none
  admin : ∀ e, π.ans (W.adminAnswer e) = none
  offer : ∀ i e, π.ans (W.offerMessage i e) = none
  consent : ∀ i e, π.ans (W.consentMessage i e) = none
  moved : ∀ i e, π.ans (W.movedMessage i e) = none

/-- X1 for the standard registry witness: it writes no Core answer. -/
theorem core_answers_grounded (hget : ∀ x, W.decode (W.enc x) = some x) {π : Protocol E Msg}
    (hs : W.CoreSilent π) {h : List (CommittedExecution E C)} (hB : ∀ c ∈ h, W.registryProgram I τ c.view c.steps) :
    AnswersGrounded π (fun v => W.registry.core.request v ≠ none ∨ W.registry.core.provider.isRequest v)
      (Registry.Acceptance W.registry.core) (Registry.Result W.registry.core W.registry.ρE) h := by
  refine answers_grounded_of_no_answer fun mo cb m Ns _ ⟨⟨d, v, hst, hcnt⟩, hans⟩ => ?_
  cases hk : h[mo.step.1]? with
  | none => simp [stepAt, hk] at hst
  | some c =>
    have hsc : c.steps[mo.step.2]? = some (LocalStep.write cb d v) := by simpa [stepAt, hk] using hst
    have hne : c.steps ≠ [] := by intro h0; rw [h0] at hsc; simp at hsc
    obtain ⟨x0, wi, Λk, xk, o, x', hx0, F, T, hw, -⟩ := commit_shape hget (hB c (List.mem_of_getElem? hk)) hne
    obtain ⟨μ, rfl, hcl⟩ := transition_write T (commit_write F hw hsc)
    obtain ⟨hmμ, -⟩ := count_single_lt hcnt
    rw [hmμ] at hans
    rcases hcl with ⟨_, _, _, _, _, _, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩
    · rw [hs.reply] at hans; cases hans
    · rw [hs.reply] at hans; cases hans
    · rw [hs.reply] at hans; cases hans
    · rw [hs.call] at hans; cases hans
    · rw [hs.reply] at hans; cases hans
    · rw [hs.reply] at hans; cases hans
    · rw [hs.reply] at hans; cases hans
    · rw [hs.admin] at hans; cases hans
    · rw [hs.offer] at hans; cases hans
    · rw [hs.consent] at hans; cases hans
    · rw [hs.moved] at hans; cases hans

/-- Core's contract R (C5.2) for the standard registry witness, on any history of its commits. -/
theorem satisfies_core_contract [Inhabited Msg] (hget : ∀ x, W.decode (W.enc x) = some x) {π : Protocol E Msg}
    (hs : W.CoreSilent π)
    (hstop : StopReserved π (fun v => W.registry.core.request v ≠ none ∨ W.registry.core.provider.isRequest v))
    {ℓ : C → C → Prop} {h : List (CommittedExecution E C)} (hB : ∀ c ∈ h, W.registryProgram I τ c.view c.steps) :
    Registry.Contract W.registry.core π W.registry.ρE ℓ h :=
  ⟨fun c hc => core_consistent hget (hB c hc), ⟨additionAssignment hget _ hB⟩, core_answers_grounded hget hs hB, hstop⟩

/-- Joint realizability of the standard registry (D17.8): one program satisfies both Core's
    contract R for its Core part and the standard registry contract. -/
theorem joint_contract [Inhabited Msg] (hget : ∀ x, W.decode (W.enc x) = some x) (hM : W.Messages)
    {π : Protocol E Msg} (hs : W.CoreSilent π)
    (hstop : StopReserved π (fun v => W.registry.core.request v ≠ none ∨ W.registry.core.provider.isRequest v))
    {ℓ : C → C → Prop} {d0 : C} {x00 : StandardRegistryState N E Msg Key Dsc} (h0 : W.decode d0 = some x00)
    (hinit : (W.program I τ).Init x00) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, W.registryProgram I τ c.view c.steps) :
    Registry.Contract W.registry.core π W.registry.ρE ℓ h ∧ W.registry.Contract h :=
  ⟨satisfies_core_contract hget hs hstop hB, satisfies_contract hget hM h0 hinit hl hB⟩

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
    {π : Protocol (ChannelName E0 X) Msg} (hs : W.CoreSilent π)
    (hstop : StopReserved π (fun v => W.registry.core.request v ≠ none ∨ W.registry.core.provider.isRequest v))
    {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d →
      ∃ x, W.decode d = some x ∧ (W.program I τ).Init x)
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, W.registryProgram I τ c.view c.steps) cre tr) :
    SatisfiedThroughout (fun h => Registry.Contract W.registry.core π W.registry.ρE ℓ h ∧ W.registry.Contract h)
      cre tr :=
  fun t ht => ⟨StandardRegistryWitness.satisfies_core_contract hget hs hstop (hB t ht),
    StandardRegistryWitness.satisfies_contract_throughout hrun hv hget hM hinit hB t ht⟩

end Run

end Witness

end Entelia.SEL
