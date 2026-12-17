/-
  Entelia-SEL — Witness: the Workspace service (`spec/sel.md`: the Workspace contract)

  A Standard Program (the Standard Program Model) built on the Tool record of `Witness/Tool.lean` that
  satisfies the Workspace contract: Tool contract (from commit summaries, `contract_of_summaries`, with no
  second copy of the record semantics) and the Workspace clauses, for any scopes, operations `Fop`,
  credential issuance `Fissue`, acceptance policy and effect class.

  Choices of this witness, not SEL requirements:
  * the state is the Tool record and queue (`ToolState`) and a scope record kept apart from the
    Tool state `s` (narrowing is a pure result of `𝓕_W`: it leaves `s` unchanged);
  * at intake a call `call(κ, q)` accepted by `Acc` on the view at that read is queued, as in
    the Tool witness;
  * one transition per commit: drop the head; record it as an intent; complete an intent:
    - `op(o)` through `c̄` with `scope(c̄) = σ` and `within(o, σ)`, by `Fop`, replying the outcome;
    - `attach(σ')` with `scope(c̄) = σ`, `σ' ⊑ σ`, by `Fissue`, a credential for `σ'`;
    - `narrow(σ')` with `scope(c̄) = σ`, `σ' ⊑ σ`: dup across `c̄` allocating `⟨f, sg⟩` (the
      service's new end; the owner of `c` receives `⟨f, sg.flip⟩`), record `scope(⟨f, sg⟩) = σ'`
      and reply `narrowed(⟨f, sg.flip⟩)`; the name `f` is new to the scope record;
    repeat a recorded result; declare uncertainty about an intent. It reads no release and closes
    no channel, so every entry and scope is kept (reclamation: `Runs/ScopeRelease.lean`). An end with no
    recorded scope gets no result (fail-closed). The initial scope record comes with the creation data
    (`InitialScopes` under configured provisioning).
-/

import Entelia.SEL.Witness.Tool
import Entelia.SEL.Workspace

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg S Key Op Scope Out Cred : Type} [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

local notation "C" => MessageMultiset Msg
local notation "Rq" => Workspace.Request Op Scope
local notation "Rs" => Workspace.Result E Out Cred

/-- The state of the Workspace witness: the Tool record and queue, and the scope record. -/
structure WorkspaceState (S E Key Op Scope Out Cred : Type) where
  tool : ToolState S E Key (Workspace.Request Op Scope) (Workspace.Result E Out Cred)
  scopes : List (Endpoint E × Scope)

/-- Update the Tool part. -/
def WorkspaceState.withTool (x : WorkspaceState S E Key Op Scope Out Cred) (t : ToolState S E Key Rq Rs) :
    WorkspaceState S E Key Op Scope Out Cred := { x with tool := t }

/-- The parameters of the Workspace witness: the service's scopes, operations, issuance, effect
    class, call protocol, acceptance policy, reply messages and the state encoding. -/
structure WorkspaceWitness (E Msg S Key Op Scope Out Cred : Type) where
  scopes : Workspace.Scopes Scope Op
  Fop : S → Op → S → Out → Prop
  Fissue : S → Scope → S → Cred → Prop
  credentialFor : Cred → Scope → Prop
  effectClass : Tool.EffectClass
  protocol : Call.Protocol Msg Key (Workspace.Request Op Scope) (Workspace.Result E Out Cred)
  accepts : Call.AcceptancePolicy E Msg (Workspace.Request Op Scope)
  okMessage : Key → Workspace.Result E Out Cred → Msg
  uncertainMessage : Key → Msg
  enc : WorkspaceState S E Key Op Scope Out Cred → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (WorkspaceState S E Key Op Scope Out Cred)

namespace WorkspaceWitness

variable (W : WorkspaceWitness E Msg S Key Op Scope Out Cred)

/-- The Workspace service the witness implements (the Workspace contract). -/
def service : Workspace E Msg S Key Op Scope Out Cred where
  scopes := W.scopes
  Fop := W.Fop
  Fissue := W.Fissue
  credentialFor := W.credentialFor
  effectClass := W.effectClass
  decode d := ((W.decode d).map (·.tool)).map ToolWitness.toState
  scopeRecord d := (W.decode d).map (fun x p => findKey p x.scopes)
  protocol := W.protocol
  accepts := W.accepts
  releases _ _ := False
  released _ _ _ := False

/-- The Tool part of the witness, for its record semantics and the Tool contract: `𝓕_W`, the Tool state read
    from the witness state. Its encoding is not used. -/
def toolView : ToolWitness E Msg S Key Rq Rs :=
  ⟨W.service.F, W.effectClass, W.protocol, W.accepts, W.okMessage, W.uncertainMessage, fun _ => 0,
    fun d => (W.decode d).map (·.tool)⟩

/-- The transitions (one per commit). -/
def Transition (_ : LocalView E C) (x : WorkspaceState S E Key Op Scope Out Cred) (o : List (LocalStep E C))
    (x' : WorkspaceState S E Key Op Scope Out Cred) : Prop :=
  (∃ it rest, x.tool.queue = it :: rest ∧ o = [] ∧ x' = x.withTool { x.tool with queue := rest }) ∨
  (∃ p κ q rest, x.tool.queue = (p, κ, q) :: rest ∧ recordOf p κ x.tool.record = none ∧ o = [] ∧
    x' = x.withTool { x.tool with queue := rest, record := (p, κ, .intent q) :: x.tool.record }) ∨
  (∃ p κ op σ s' r, recordOf p κ x.tool.record = some (.intent (.op op)) ∧ findKey p x.scopes = some σ ∧
    W.scopes.within op σ ∧ W.Fop x.tool.state op s' r ∧
    x' = x.withTool { x.tool with state := s', record := (p, κ, .done (.op op) (.outcome r)) :: x.tool.record } ∧
    o = ToolWitness.replySteps (W.enc x') p (W.okMessage κ (.outcome r))) ∨
  (∃ p κ σ' σ s' k, recordOf p κ x.tool.record = some (.intent (.attach σ')) ∧ findKey p x.scopes = some σ ∧
    W.scopes.le σ' σ ∧ W.Fissue x.tool.state σ' s' k ∧ W.credentialFor k σ' ∧
    x' = x.withTool { x.tool with state := s', record := (p, κ, .done (.attach σ') (.credential k)) :: x.tool.record } ∧
    o = ToolWitness.replySteps (W.enc x') p (W.okMessage κ (.credential k))) ∨
  (∃ p κ σ' σ f sg, recordOf p κ x.tool.record = some (.intent (.narrow σ')) ∧ findKey p x.scopes = some σ ∧
    W.scopes.le σ' σ ∧ (∀ t ∈ x.scopes, t.1.channel ≠ f) ∧
    x' = ⟨{ x.tool with record := (p, κ, .done (.narrow σ') (.narrowed ⟨f, sg.flip⟩)) :: x.tool.record },
      (⟨f, sg⟩, σ') :: x.scopes⟩ ∧
    o = .duplicate p f sg :: ToolWitness.replySteps (W.enc x') p (W.okMessage κ (.narrowed ⟨f, sg.flip⟩))) ∨
  (∃ p κ q r, recordOf p κ x.tool.record = some (.done q r) ∧ x' = x ∧
    o = ToolWitness.replySteps (W.enc x) p (W.okMessage κ r)) ∨
  (∃ p κ q, recordOf p κ x.tool.record = some (.intent q) ∧ x' = x ∧
    o = ToolWitness.replySteps (W.enc x) p (W.uncertainMessage κ))

/-- The Workspace contract: the Workspace witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := WorkspaceState S E Key Op Scope Out Cred
  Control := Unit
  control _ := ()
  Input := Unit
  dec := W.decode
  enc := W.enc
  Init x := x.tool.record = [] ∧ x.tool.queue = []
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H Λ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨ ∃ κ q, W.protocol.call μ = some (κ, q) ∧ W.accepts Λ p q ∧
      x' = x.withTool { x.tool with queue := x.tool.queue ++ [(p, κ, q)] })
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end WorkspaceWitness

namespace WorkspaceWitness

variable {W : WorkspaceWitness E Msg S Key Op Scope Out Cred} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-! ## The intake and the shape of a commit -/

/-- What an intake does: it reaches its last view, writes nothing, does not end the executor,
    keeps the Tool state, the record and the scopes, and only appends calls read and accepted in
    it to the queue. -/
def IntakeFacts (W : WorkspaceWitness E Msg S Key Op Scope Out Cred) (Λ : LocalView E C)
    (x : WorkspaceState S E Key Op Scope Out Cred) (wi : List (LocalStep E C)) (Λk : LocalView E C)
    (xk : WorkspaceState S E Key Op Scope Out Cred) : Prop :=
  viewAfterSteps Λ wi = some Λk ∧ (∀ p d v, LocalStep.write p d v ∉ wi) ∧ LocalStep.terminate ∉ wi ∧
  xk.tool.state = x.tool.state ∧ xk.tool.record = x.tool.record ∧ xk.scopes = x.scopes ∧
  ∃ new, xk.tool.queue = x.tool.queue ++ new ∧ ∀ it ∈ new, ∃ (i : Nat), ∃ u μ Λr, i < wi.length ∧
    wi[i]? = some (.read it.1 u (MessageMultiset.single μ)) ∧ viewAfterSteps Λ (wi.take i) = some Λr ∧
    W.protocol.call μ = some (it.2.1, it.2.2) ∧ W.accepts Λr it.1 it.2.2

theorem intake_facts {Λ : LocalView E C} {x : WorkspaceState S E Key Op Scope Out Cred} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : WorkspaceState S E Key Op Scope Out Cred}
    {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi Λk xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi Λk xk) ?_ ?_ ?_ hi
  · intro Λ x
    exact ⟨rfl, fun _ _ _ h => absurd h List.not_mem_nil, List.not_mem_nil, rfl, rfl, rfl, [],
      (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨h1, h2, h2', h3, h4, h5, new, hxk, hnew⟩ := ih
    obtain ⟨p0, μ, he, hx1⟩ := hh
    injection he with hp hm
    subst hp hm
    have hw : ∀ p0 d v, LocalStep.write p0 d v ∉
        (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w) := by
      intro p0 d v hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      · exact h2 p0 d v hm
    have ht : LocalStep.terminate ∉
        (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w) := by
      simp only [List.mem_cons, reduceCtorEq, false_or]; exact h2'
    have shift : ∀ it ∈ new, ∃ (i : Nat), ∃ u' μ' Λr,
        i < (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w).length ∧
        (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w)[i]? =
          some (.read it.1 u' (MessageMultiset.single μ')) ∧
        viewAfterSteps Λ ((LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w).take i) =
          some Λr ∧ W.protocol.call μ' = some (it.2.1, it.2.2) ∧ W.accepts Λr it.1 it.2.2 := by
      intro it hit
      obtain ⟨i, u', μ', Λr, hlt, hi', hv, hc, hacc⟩ := hnew it hit
      refine ⟨i + 2, u', μ', Λr, Nat.add_lt_add_right hlt 2, hi', ?_, hc, hacc⟩
      rw [List.take_succ_cons, List.take_succ_cons]
      exact hv
    rcases hx1 with rfl | ⟨κ, q, hc, hacc, rfl⟩
    · exact ⟨h1, hw, ht, h3, h4, h5, new, hxk, shift⟩
    · refine ⟨h1, hw, ht, h3, h4, h5, (p, κ, q) :: new, ?_, fun it hit => ?_⟩
      · rw [hxk]; exact List.append_assoc _ [(p, κ, q)] new
      rcases List.mem_cons.1 hit with rfl | hit
      · exact ⟨0, u, μ, Λ, Nat.zero_lt_succ _, rfl, rfl, hc, hacc⟩
      · exact shift it hit
  · intro Λ x x1 i w Λk xk evs ha _ _ _
    obtain ⟨_, _, he⟩ := ha
    cases he

/-- No transition ends the executor. -/
theorem terminate_not_mem_transition {Λk : LocalView E C} {xk x' : WorkspaceState S E Key Op Scope Out Cred}
    {o : List (LocalStep E C)} (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : LocalStep.terminate ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  all_goals simp [ToolWitness.replySteps]

/-- No transition closes a channel. -/
theorem close_not_mem_transition {Λk : LocalView E C} {xk x' : WorkspaceState S E Key Op Scope Out Cred}
    {o : List (LocalStep E C)} (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') (e : E) : LocalStep.close e ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  all_goals simp [ToolWitness.replySteps]

/-- A non-empty commit: the intake from the decoded state, no transition or one, then the final
    Compute of the new state. -/
theorem commit_shape {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (W.program I τ).Translation Λ w)
    (hne : w ≠ []) :
    ∃ x0 wi Λk xk evs o x', W.decode Λ.data = some x0 ∧ (W.program I τ).Intake Λ x0 wi Λk xk evs ∧
      ((o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') ∧ w = wi ++ o ++ [.compute (W.enc x')] ∧
      ∃ r, LocalExecution I.ℓ Λ w r := by
  obtain ⟨x0, hx0, ⟨h0, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩ := hB
  · exact absurd h0 hne
  have ht' : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x' := by
    rcases ht with ⟨h1, h2, _⟩ | ht
    · exact .inl ⟨h1, h2⟩
    · exact .inr ht
  refine ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht', ?_, r, hl⟩
  rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', ho⟩
  · exact hw
  · exact absurd (ho ▸ List.mem_append_right o' (List.mem_singleton_self _)) (terminate_not_mem_transition ht')

/-! ## The history invariant -/

theorem grounded_intake {h : List (CommittedExecution E C)} {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) {wi rest : List (LocalStep E C)} (hw : c.steps = wi ++ rest)
    {x : WorkspaceState S E Key Op Scope Out Cred} {Λk : LocalView E C} {xk : WorkspaceState S E Key Op Scope Out Cred}
    (F : W.IntakeFacts c.view x wi Λk xk) (hg : W.toolView.Grounded h k x.tool) :
    W.toolView.Grounded h (k + 1) xk.tool := by
  obtain ⟨-, -, -, -, hrec, -, new, hq, hnew⟩ := F
  refine ⟨fun p κ e hm => ToolWitness.readAccepted_mono (hg.1 p κ e (hrec ▸ hm)) (Nat.le_succ k), fun p κ q hm => ?_⟩
  rw [hq] at hm
  rcases List.mem_append.1 hm with hm | hm
  · exact ToolWitness.readAccepted_mono (hg.2 p κ q hm) (Nat.le_succ k)
  · obtain ⟨i, u, μ, Λr, hlt, hri, hv, hc, hacc⟩ := hnew (p, κ, q) hm
    refine ⟨⟨(k, i), μ, 0⟩, Nat.lt_succ_self k, ⟨u, MessageMultiset.single μ, ?_, ?_⟩, hc, Λr, ?_, hacc⟩
    · simp only [stepAt, hk, Option.bind_some, hw]
      rw [List.getElem?_append_left hlt]; exact hri
    · show 0 < MessageMultiset.count μ (MessageMultiset.single μ)
      rw [count_single_self]; exact Nat.one_pos
    · simp only [viewAt, hk, Option.bind_some, hw]
      rw [take_append_of_le (Nat.le_of_lt hlt)]; exact hv

theorem grounded_transition {h : List (CommittedExecution E C)} {k : Nat} {Λk : LocalView E C}
    {xk x' : WorkspaceState S E Key Op Scope Out Cred} {o : List (LocalStep E C)}
    (hg : W.toolView.Grounded h k xk.tool) (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') :
    W.toolView.Grounded h k x'.tool := by
  rcases ht with ⟨-, rfl⟩ | ⟨it, rest, hq, -, rfl⟩ | ⟨p, κ, q, rest, hq, -, -, rfl⟩ |
      ⟨p, κ, op, σ, s', r, hr, -, -, -, rfl, -⟩ | ⟨p, κ, σ', σ, s', k', hr, -, -, -, -, rfl, -⟩ |
      ⟨p, κ, σ', σ, f, sg, hr, -, -, -, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩
  · exact hg
  · exact ⟨hg.1, fun p κ q hm => hg.2 p κ q (by rw [hq]; exact List.mem_cons_of_mem _ hm)⟩
  · refine ⟨fun p' κ' e hm => ?_, fun p' κ' q' hm => hg.2 p' κ' q' (by rw [hq]; exact List.mem_cons_of_mem _ hm)⟩
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; exact hg.2 p κ q (by rw [hq]; exact List.mem_cons_self)
    · exact hg.1 p' κ' e hm
  all_goals first
    | exact hg
    | (refine ⟨fun p' κ' e hm => ?_, hg.2⟩
       rcases List.mem_cons.1 hm with hm | hm
       · cases hm; exact hg.1 _ _ (.intent _) (recordOf_mem hr)
       · exact hg.1 p' κ' e hm)

theorem final_data {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {x' : WorkspaceState S E Key Op Scope Out Cred}
    (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) : Λ'.data = W.enc x' := by
  rw [CEM.localExecution_data hl, lpriv_append_compute]

theorem commit_not_terminate {Λ : LocalView E C} {wi o : List (LocalStep E C)} {Λk : LocalView E C}
    {xk x' x0 : WorkspaceState S E Key Op Scope Out Cred} (F : W.IntakeFacts Λ x0 wi Λk xk)
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x')
    {r : Option (LocalView E C)} (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) r) :
    ∃ Λ', r = some Λ' := by
  cases r with
  | some Λ' => exact ⟨Λ', rfl⟩
  | none =>
    exfalso
    have hterm := localExecutionPath_none_terminate hl.2
    rcases List.mem_append.1 hterm with hterm | hterm
    · rcases List.mem_append.1 hterm with hterm | hterm
      · exact F.2.2.1 hterm
      · exact terminate_not_mem_transition ht hterm
    · simp at hterm

/-- What a non-empty commit consists of. -/
structure CommitFacts (W : WorkspaceWitness E Msg S Key Op Scope Out Cred) (h : List (CommittedExecution E C)) (k : Nat)
    (c : CommittedExecution E C) (x : WorkspaceState S E Key Op Scope Out Cred) : Prop where
  facts : ∃ wi Λk xk o x' Λ', W.IntakeFacts c.view x wi Λk xk ∧ W.toolView.Grounded h (k + 1) xk.tool ∧
    ((o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') ∧ c.steps = wi ++ o ++ [.compute (W.enc x')] ∧
    commitFinalView c = some Λ' ∧ W.decode Λ'.data = some x'

/-- At the start of every commit of a linked history of the witness, from an empty record and
    queue, the decoded state is grounded; and every non-empty commit has its facts. -/
theorem invariant (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : WorkspaceState S E Key Op Scope Out Cred}
    (h0 : W.decode d0 = some x00) (hR0 : x00.tool.record = []) (hQ0 : x00.tool.queue = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    ∀ k c, h[k]? = some c → ∃ x, W.decode c.view.data = some x ∧ W.toolView.Grounded h k x.tool ∧
      (c.steps ≠ [] → W.CommitFacts h k c x) := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  have step : ∀ k c x, h[k]? = some c → W.decode c.view.data = some x → W.toolView.Grounded h k x.tool →
      c.steps ≠ [] → W.CommitFacts h k c x := by
    intro k c x hk hx hg hne
    obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := commit_shape (hB c (List.mem_of_getElem? hk)) hne
    rw [hx] at hx0; injection hx0 with hx0; subst hx0
    have F := intake_facts hi
    obtain ⟨Λ', rfl⟩ := commit_not_terminate F ht (hw ▸ hlx)
    exact ⟨wi, Λk, xk, o, x', Λ', F, grounded_intake hk (by rw [hw, List.append_assoc]) F hg, ht, hw,
      localExecutionPath_viewAfterSteps hlx.2, by rw [final_data (hw ▸ hlx)]; exact hget x'⟩
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    have hg : W.toolView.Grounded h 0 x00.tool := by
      refine ⟨fun p κ e hm => ?_, fun p κ q hm => ?_⟩
      · rw [hR0] at hm; exact absurd hm List.not_mem_nil
      · rw [hQ0] at hm; exact absurd hm List.not_mem_nil
    exact ⟨x00, hd ▸ h0, hg, step 0 c x00 hc (hd ▸ h0) hg⟩
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hg, -⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      have hg' : W.toolView.Grounded h (k + 1) x.tool :=
        ⟨fun p κ e hm => ToolWitness.readAccepted_mono (hg.1 p κ e hm) (Nat.le_succ k),
          fun p κ q hm => ToolWitness.readAccepted_mono (hg.2 p κ q hm) (Nat.le_succ k)⟩
      exact ⟨x, hp ▸ hx, hg', step (k + 1) c' x hc' (hp ▸ hx) hg'⟩
    · obtain ⟨wi, Λk, xk, o, x', Λ', F, hgk, ht, hw, hv, hx'⟩ := (step k h[k] x hc hx hg hne).facts
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      have hg' := grounded_transition hgk ht
      exact ⟨x', by rw [← hp]; exact hx', hg', step (k + 1) c' x' hc' (by rw [← hp]; exact hx') hg'⟩

/-! ## One transition -/

section OneTransition

variable {Λk : LocalView E (MessageMultiset Msg)} {xk x' : WorkspaceState S E Key Op Scope Out Cred}
  {o : List (LocalStep E (MessageMultiset Msg))}

/-- How a transition changes the scope record: not at all, or a narrowing. -/
theorem transition_scopes (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') :
    x'.scopes = xk.scopes ∨
    ∃ p κ σ' σ f sg, recordOf p κ xk.tool.record = some (.intent (.narrow σ')) ∧ findKey p xk.scopes = some σ ∧
      W.scopes.le σ' σ ∧ (∀ t ∈ xk.scopes, t.1.channel ≠ f) ∧ x'.scopes = (⟨f, sg⟩, σ') :: xk.scopes ∧
      recordOf p κ x'.tool.record = some (.done (.narrow σ') (.narrowed ⟨f, sg.flip⟩)) ∧
      o.head? = some (.duplicate p f sg) := by
  rcases ht with ⟨-, rfl⟩ | ⟨_, _, -, -, rfl⟩ | ⟨_, _, _, _, -, -, -, rfl⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, rfl, -⟩ |
      ⟨p, κ, σ', σ, f, sg, hr, hs, hle, hfr, rfl, rfl⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩
  all_goals first
    | exact .inl rfl
    | exact .inr ⟨p, κ, σ', σ, f, sg, hr, hs, hle, hfr, rfl, recordOf_cons_self _ _ _ _, rfl⟩

/-- A transition that introduces a result for `(c̄, κ)` (an entry that was not a result becomes
    one) is a completion of the intent of that call, with its scope condition. -/
theorem transition_done (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') {cb : Endpoint E} {κ : Key}
    {q : Rq} {r : Rs} (hd : recordOf cb κ x'.tool.record = some (.done q r))
    (hn : ∀ q' r', recordOf cb κ xk.tool.record ≠ some (.done q' r')) :
    recordOf cb κ xk.tool.record = some (.intent q) ∧
    ((∃ op σ r0, q = .op op ∧ r = .outcome r0 ∧ findKey cb xk.scopes = some σ ∧ W.scopes.within op σ) ∨
     (∃ σ' σ k, q = .attach σ' ∧ r = .credential k ∧ findKey cb xk.scopes = some σ ∧ W.scopes.le σ' σ ∧
        W.credentialFor k σ') ∨
     (∃ σ' σ f sg, q = .narrow σ' ∧ r = .narrowed ⟨f, sg.flip⟩ ∧ findKey cb xk.scopes = some σ ∧
        W.scopes.le σ' σ ∧ x'.scopes = (⟨f, sg⟩, σ') :: xk.scopes ∧ o.head? = some (.duplicate cb f sg))) := by
  rcases ht with ⟨-, rfl⟩ | ⟨_, _, -, -, rfl⟩ | ⟨p, κ0, q0, rest, -, -, -, rfl⟩ |
      ⟨p, κ0, op, σ, s', r0, hr, hs, hwi, -, rfl, -⟩ | ⟨p, κ0, σ', σ, s', k0, hr, hs, hle, -, hcr, rfl, -⟩ |
      ⟨p, κ0, σ', σ, f, sg, hr, hs, hle, -, rfl, rfl⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩
  · exact absurd hd (hn q r)
  · exact absurd hd (hn q r)
  · by_cases hc : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [WorkspaceState.withTool, recordOf_cons_self] at hd; cases hd
    · simp only [WorkspaceState.withTool] at hd
      rw [recordOf_cons_ne _ _ hc] at hd; exact absurd hd (hn q r)
  · by_cases hc : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [WorkspaceState.withTool, recordOf_cons_self, Option.some.injEq, Tool.Entry.done.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact ⟨hr, .inl ⟨op, σ, r0, rfl, rfl, hs, hwi⟩⟩
    · simp only [WorkspaceState.withTool] at hd
      rw [recordOf_cons_ne _ _ hc] at hd; exact absurd hd (hn q r)
  · by_cases hc : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [WorkspaceState.withTool, recordOf_cons_self, Option.some.injEq, Tool.Entry.done.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact ⟨hr, .inr (.inl ⟨σ', σ, k0, rfl, rfl, hs, hle, hcr⟩)⟩
    · simp only [WorkspaceState.withTool] at hd
      rw [recordOf_cons_ne _ _ hc] at hd; exact absurd hd (hn q r)
  · by_cases hc : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [recordOf_cons_self, Option.some.injEq, Tool.Entry.done.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact ⟨hr, .inr (.inr ⟨σ', σ, f, sg, rfl, rfl, hs, hle, rfl, rfl⟩)⟩
    · simp only at hd
      rw [recordOf_cons_ne _ _ hc] at hd; exact absurd hd (hn q r)
  · exact absurd hd (hn q r)
  · exact absurd hd (hn q r)

end OneTransition

/-! ## The Workspace contract -/

theorem view_states {c : CommittedExecution E C} {x : WorkspaceState S E Key Op Scope Out Cred}
    (hx : W.decode c.view.data = some x) :
    W.service.tool.viewState c = some (ToolWitness.toState x.tool) ∧
      W.service.viewScopes c = some (fun p => findKey p x.scopes) := by
  simp [Tool.viewState, Workspace.tool, Workspace.viewScopes, service, hx]

theorem final_states {c : CommittedExecution E C} {Λ' : LocalView E C} {x' : WorkspaceState S E Key Op Scope Out Cred}
    (hv : commitFinalView c = some Λ') (hx : W.decode Λ'.data = some x') :
    W.service.tool.finalState c = some (ToolWitness.toState x'.tool) ∧
      W.service.finalScopes c = some (fun p => findKey p x'.scopes) := by
  simp [Tool.finalState, Workspace.tool, Workspace.finalScopes, service, hv, hx]


section History

variable (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg} {x00 : WorkspaceState S E Key Op Scope Out Cred}
  (h0 : W.decode d0 = some x00) (hR0 : x00.tool.record = []) (hQ0 : x00.tool.queue = [])
  {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)
include hget h0 hR0 hQ0 hl hB

theorem summary : ∀ k c, h[k]? = some c → W.toolView.Summary h k c := by
  intro k c hk
  obtain ⟨x, hx, -, hcf⟩ := invariant hget h0 hR0 hQ0 hl hB k c hk
  have hxv : W.toolView.decode c.view.data = some x.tool := by simp [toolView, hx]
  by_cases hne : c.steps = []
  · refine ⟨x.tool, hxv, .inl ⟨x.tool, c.view, by simp [commitFinalView, hne, viewAfterSteps], hxv,
      fun cb κ => .inl rfl, fun i cb d v hs => ?_⟩⟩
    rw [hne] at hs; simp at hs
  obtain ⟨wi, Λk, xk, o, x', Λ', ⟨-, hwi, -, hst, hrec, -⟩, hgk, ht, hw, hv', hx'⟩ := (hcf hne).facts
  have hxv' : W.toolView.decode Λ'.data = some x'.tool := by simp [toolView, hx']
  refine ⟨x.tool, hxv, .inl ⟨x'.tool, Λ', hv', hxv', fun cb κ => ?_, fun i cb d v hs => ?_⟩⟩
  · have e0 : recordOf cb κ x.tool.record = recordOf cb κ xk.tool.record := by rw [hrec]
    rcases ht with ⟨-, rfl⟩ | ⟨it, rest, hq, -, rfl⟩ | ⟨p, κ0, q, rest, hq, hnone, -, rfl⟩ |
        ⟨p, κ0, op, σ, s', r0, hr, -, -, hF, rfl, -⟩ | ⟨p, κ0, σ', σ, s', k0, hr, -, -, hF, -, rfl, -⟩ |
        ⟨p, κ0, σ', σ, f, sg, hr, -, -, -, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩
    · exact .inl e0.symm
    · exact .inl e0.symm
    · by_cases hc : p = cb ∧ κ0 = κ
      · obtain ⟨rfl, rfl⟩ := hc
        refine .inr (.inl ⟨by rw [e0]; exact hnone, q, recordOf_cons_self _ _ _ _, ?_⟩)
        exact hgk.2 p κ0 q (by rw [hq]; exact List.mem_cons_self)
      · exact .inl ((recordOf_cons_ne _ _ hc).trans e0.symm)
    · by_cases hc : p = cb ∧ κ0 = κ
      · obtain ⟨rfl, rfl⟩ := hc
        exact .inr (.inr ⟨_, _, by rw [e0]; exact hr, by rw [← hst]; exact hF, recordOf_cons_self _ _ _ _⟩)
      · exact .inl ((recordOf_cons_ne _ _ hc).trans e0.symm)
    · by_cases hc : p = cb ∧ κ0 = κ
      · obtain ⟨rfl, rfl⟩ := hc
        exact .inr (.inr ⟨_, _, by rw [e0]; exact hr, by rw [← hst]; exact hF, recordOf_cons_self _ _ _ _⟩)
      · exact .inl ((recordOf_cons_ne _ _ hc).trans e0.symm)
    · by_cases hc : p = cb ∧ κ0 = κ
      · obtain ⟨rfl, rfl⟩ := hc
        exact .inr (.inr ⟨.narrow σ', .narrowed ⟨f, sg.flip⟩, by rw [e0]; exact hr, hst, recordOf_cons_self _ _ _ _⟩)
      · exact .inl ((recordOf_cons_ne _ _ hc).trans e0.symm)
    · exact .inl e0.symm
    · exact .inl e0.symm
  · have hmem : LocalStep.write cb d v ∈ c.steps := List.mem_of_getElem? hs
    rw [hw] at hmem
    have hmo : LocalStep.write cb d v ∈ o := by
      rcases List.mem_append.1 hmem with hmem | hmem
      · rcases List.mem_append.1 hmem with hmem | hmem
        · exact absurd hmem (hwi cb d v)
        · exact hmem
      · simp at hmem
    rcases ht with ⟨rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ |
        ⟨p, κ0, op, σ, s', r0, hr, -, -, -, rfl, rfl⟩ | ⟨p, κ0, σ', σ, s', k0, hr, -, -, -, -, rfl, rfl⟩ |
        ⟨p, κ0, σ', σ, f, sg, hr, -, -, -, rfl, rfl⟩ | ⟨p, κ0, q, r, hr, rfl, rfl⟩ | ⟨p, κ0, q, hr, rfl, rfl⟩
    · cases hmo
    · cases hmo
    · cases hmo
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmo
      exact ⟨κ0, .inl ⟨_, _, recordOf_cons_self _ _ _ _, hgk.1 cb κ0 _ (recordOf_mem hr), rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmo
      exact ⟨κ0, .inl ⟨_, _, recordOf_cons_self _ _ _ _, hgk.1 cb κ0 _ (recordOf_mem hr), rfl⟩⟩
    · rcases List.mem_cons.1 hmo with hmo | hmo
      · cases hmo
      obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmo
      exact ⟨κ0, .inl ⟨_, _, recordOf_cons_self _ _ _ _, hgk.1 cb κ0 _ (recordOf_mem hr), rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmo
      exact ⟨κ0, .inl ⟨q, r, hr, hgk.1 cb κ0 (.done q r) (recordOf_mem hr), rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write hmo
      exact ⟨κ0, .inr ⟨q, by rw [← hrec]; exact hr, rfl⟩⟩

/-- The facts the Workspace clauses use about a commit that introduces a result. -/
theorem introduced_facts {k : Nat} {c : CommittedExecution E C} (hk : h[k]? = some c) {cb : Endpoint E}
    {κ : Key} {q : Rq} {r : Rs} (hI : W.service.Introduces c cb κ q r) :
    ∃ x x' wi o, W.decode c.view.data = some x ∧ (∃ Λ', commitFinalView c = some Λ' ∧ W.decode Λ'.data = some x') ∧
      c.steps = wi ++ o ++ [.compute (W.enc x')] ∧ W.toolView.ReadAccepted h (k + 1) cb κ q ∧
      ((∃ op σ r0, q = .op op ∧ r = .outcome r0 ∧ findKey cb x.scopes = some σ ∧ W.scopes.within op σ) ∨
       (∃ σ' σ k, q = .attach σ' ∧ r = .credential k ∧ findKey cb x.scopes = some σ ∧ W.scopes.le σ' σ ∧
          W.credentialFor k σ') ∨
       (∃ σ' σ f sg, q = .narrow σ' ∧ r = .narrowed ⟨f, sg.flip⟩ ∧ findKey cb x.scopes = some σ ∧
          W.scopes.le σ' σ ∧ x'.scopes = (⟨f, sg⟩, σ') :: x.scopes ∧ o.head? = some (.duplicate cb f sg))) := by
  obtain ⟨st, st', hst, hst', hd, hn⟩ := hI
  obtain ⟨x, hx, -, hcf⟩ := invariant hget h0 hR0 hQ0 hl hB k c hk
  rw [(view_states hx).1] at hst; cases hst
  by_cases hne : c.steps = []
  · have hv : commitFinalView c = some c.view := by simp [commitFinalView, hne, viewAfterSteps]
    rw [(final_states hv hx).1] at hst'; cases hst'
    exact absurd hd (hn q r)
  obtain ⟨wi, Λk, xk, o, x', Λ', ⟨-, -, -, -, hrec, hsc, -⟩, hgk, ht, hw, hv', hx'⟩ := (hcf hne).facts
  rw [(final_states hv' hx').1] at hst'; cases hst'
  change recordOf cb κ x'.tool.record = some (.done q r) at hd
  change ∀ q' r', recordOf cb κ x.tool.record ≠ some (.done q' r') at hn
  rw [← hrec] at hn
  obtain ⟨hint, hcase⟩ := transition_done ht hd hn
  refine ⟨x, x', wi, o, hx, ⟨Λ', hv', hx'⟩, hw, hgk.1 cb κ (.intent q) (recordOf_mem hint), ?_⟩
  rw [← hsc]
  exact hcase

/-- **The Workspace contract (the Tool contract, the Workspace clauses) for the Workspace witness**, on a
    linked history of its commits from a state with an empty record and queue. -/
theorem satisfies_contract (hrep : W.toolView.ProtocolReplies) : W.service.Contract h where
  tool := ToolWitness.contract_of_summaries hrep (summary hget h0 hR0 hQ0 hl hB)
    (fun c hc => close_not_mem_translation (hB c hc) (fun Λk xk o x' ht => close_not_mem_transition (W := W) (Λk := Λk) (xk := xk) (o := o) (x' := x') (.inr ht)))
  scopesDecode := by
    intro c hc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hc
    obtain ⟨x, hx, -, hcf⟩ := invariant hget h0 hR0 hQ0 hl hB k c hk
    refine ⟨⟨_, (view_states hx).2⟩, fun Λ' hv => ?_⟩
    by_cases hne : c.steps = []
    · have hv0 : commitFinalView c = some c.view := by simp [commitFinalView, hne, viewAfterSteps]
      rw [hv0] at hv; cases hv
      exact ⟨_, by show Option.map _ (W.decode _) = _; rw [hx]; rfl⟩
    · obtain ⟨-, -, -, -, x', Λ'', -, -, -, -, hv', hx'⟩ := (hcf hne).facts
      rw [hv] at hv'; cases hv'
      exact ⟨_, by show Option.map _ (W.decode _) = _; rw [hx']; rfl⟩
  kept := by
    intro k c sc sc' hk hs hs'
    have hnc : ∀ (i : Nat) ci (e : Endpoint E), h[i]? = some ci → ¬ Tool.ClosesChannel ci e := fun i ci e hi hcl =>
      close_not_mem_translation (hB ci (List.mem_of_getElem? hi))
        (fun Λk xk o x' ht => close_not_mem_transition (W := W) (Λk := Λk) (xk := xk) (o := o) (x' := x') (.inr ht))
        e.channel hcl.mem
    obtain ⟨x, hx, -, hcf⟩ := invariant hget h0 hR0 hQ0 hl hB k c hk
    rw [(view_states hx).2] at hs; cases hs
    by_cases hne : c.steps = []
    · have hv0 : commitFinalView c = some c.view := by simp [commitFinalView, hne, viewAfterSteps]
      rw [(final_states hv0 hx).2] at hs'; cases hs'
      exact ⟨fun _ _ h => .inl h, fun e σ h1 h2 => by rw [h1] at h2; cases h2⟩
    obtain ⟨wi, Λk, xk, o, x', Λ', ⟨-, -, -, -, hrec, hsc, -⟩, -, ht, hw, hv', hx'⟩ := (hcf hne).facts
    rw [(final_states hv' hx').2] at hs'; cases hs'
    rcases transition_scopes ht with heq | ⟨p, κ, σ', σ, f, sg, hr, -, -, hfr, hsc', hd, ho⟩
    · rw [heq, hsc]
      exact ⟨fun _ _ h => .inl h, fun e σ h1 h2 => by rw [h1] at h2; cases h2⟩
    rw [hsc', hsc]
    refine ⟨fun e σ0 he => .inl ?_, fun e σ0 h1 h2 => ⟨fun i ci _ hi => hnc i ci e hi, ?_⟩⟩
    · show findKey e ((⟨f, sg⟩, σ') :: x.scopes) = some σ0
      have hne' : (⟨f, sg⟩ : Endpoint E) ≠ e := by
        rintro rfl
        exact hfr _ (by rw [hsc]; exact findKey_mem he) rfl
      rw [findKey_cons_ne _ _ hne']; exact he
    · change findKey e ((⟨f, sg⟩, σ') :: x.scopes) = some σ0 at h2
      by_cases he : (⟨f, sg⟩ : Endpoint E) = e
      · subst he
        rw [findKey_cons_self] at h2; cases h2
        refine ⟨wi.length, p, f, sg, κ, ?_, rfl, ?_⟩
        · rw [hw, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          cases o with
          | nil => cases ho
          | cons s o' => cases ho; rfl
        · refine ⟨_, _, (view_states hx).1, (final_states hv' hx').1, hd, fun q' r' h' => ?_⟩
          change recordOf p κ x.tool.record = _ at h'
          rw [← hrec, hr] at h'; cases h'
      · rw [findKey_cons_ne _ _ he] at h2
        change findKey e x.scopes = none at h1
        rw [h1] at h2; cases h2
  narrowing := by
    intro k c hk cb κ σ' eb hI
    obtain ⟨x, x', wi, o, hx, ⟨Λ', hv', hx'⟩, hw, ⟨ro, hlt, hro, hc, Λr, hvr, hacc⟩, hcase⟩ :=
      introduced_facts hget h0 hR0 hQ0 hl hB hk hI
    rcases hcase with ⟨_, _, _, hq, -⟩ | ⟨_, _, _, hq, -⟩ | ⟨σ'', σ, f, sg, hq, hr, hs, hle, hsc', ho⟩
    · cases hq
    · cases hq
    cases hq
    cases hr
    refine ⟨⟨wi.length, f, sg, ?_, rfl, _, _, σ, (view_states hx).2, (final_states hv' hx').2, ?_, hs, hle⟩,
      ro, hro, hc, Nat.le_of_lt_succ hlt, Λr, hvr, hacc⟩
    · rw [hw, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      cases o with
      | nil => cases ho
      | cons s o' => cases ho; rfl
    · show findKey _ x'.scopes = _
      rw [hsc']; exact findKey_cons_self _ _ _
  operations := by
    intro c hc cb κ op r hI
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hc
    obtain ⟨x, x', wi, o, hx, -, -, -, hcase⟩ := introduced_facts hget h0 hR0 hQ0 hl hB hk hI
    rcases hcase with ⟨op', σ, r0, hq, -, hs, hwi⟩ | ⟨_, _, _, hq, -⟩ | ⟨_, _, _, _, hq, -⟩
    · cases hq; exact ⟨_, σ, (view_states hx).2, hs, hwi⟩
    · cases hq
    · cases hq
  attachment := by
    intro c hc cb κ σ' r hI
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hc
    obtain ⟨x, x', wi, o, hx, -, -, -, hcase⟩ := introduced_facts hget h0 hR0 hQ0 hl hB hk hI
    rcases hcase with ⟨_, _, _, hq, -⟩ | ⟨σ'', σ, k0, hq, hr, hs, hle, hcr⟩ | ⟨_, _, _, _, hq, -⟩
    · cases hq
    · cases hq; exact ⟨_, σ, k0, (view_states hx).2, hs, hle, hr, hcr⟩
    · cases hq

end History

/-! ## Validity -/

/-- The acceptance policy reads only what a Worker observes. -/
def Observable (W : WorkspaceWitness E Msg S Key Op Scope Out Cred) : Prop :=
  ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p q, W.accepts Λ1 p q → W.accepts Λ2 p q

/-- The Standard Program Model validity of the Workspace witness: the encoding decodes and is typed, and the
    acceptance policy is observable. Its transitions spawn nothing and read nothing. -/
theorem wellFormed (hget : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : W.Observable) : (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' ⟨p, μ, rfl, h | ⟨κ, q, hc, ha, hx⟩⟩
    · exact ⟨p, μ, rfl, .inl h⟩
    · exact ⟨p, μ, rfl, .inr ⟨κ, q, hc, hobs _ _ hA _ _ ha, hx⟩⟩
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro Λ x o x' v e σ (⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    · exact absurd hs List.not_mem_nil
    all_goals simp [ToolWitness.replySteps] at hs
  no_read := by
    rintro Λ x o x' p u v (⟨_, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    · exact absurd hs List.not_mem_nil
    all_goals simp [ToolWitness.replySteps] at hs

end WorkspaceWitness

end Witness

end Entelia.SEL
