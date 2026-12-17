/-
  Entelia-SEL — Witness: a Workspace that reclaims its scopes (`spec/sel.md`: the Workspace contract, the
  Tool contract)

  A Standard Program (the Standard Program Model) that satisfies the Workspace contract over the whole life
  of a scoped access: narrowed for a caller, used, handed back, its channel closed and its scope removed. The
  record part is that of `ReleasingRecord.lean`; the scope record is a list of ends with their scopes.
  Choices of this witness, not SEL requirements:
  * one message per read step: at intake a call is queued, a release raises the bound of its end, and
    anything else is ignored;
  * one transition per commit: drop the head of the queue; record it as an intent; complete an
    operation, an attachment or a narrowing within the scope of its end, with the reply (a narrowing
    dups across the end and records the scope of the new end); repeat a recorded result; remove a
    released result; close a channel with no intent on its ends, dropping the ends' results, bounds
    and scopes.

  `satisfies_contract` holds for every linked history of its commits in which no view after a close
  holds an end of the closed channel (`closed_not_held_run`) and no later commit allocates it
  (`closed_not_allocated`); every Concrete Execution Model run from initial names with canonical names
  provides both.
-/

import Entelia.SEL.Witness.ReleasingRecord
import Entelia.SEL.Workspace
import Entelia.SEL.UserInteraction

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg S Op Scope Out Cred : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- The state: the record, bounds and queue, and the scope of each scoped end. -/
structure ReclaimingWorkspaceState (S E Op Scope Out Cred : Type) where
  tool : ReleasingState S E (Workspace.Request Op Scope) (Workspace.Result E Out Cred)
  scopes : List (Endpoint E × Scope)

/-- The scopes after closing channel `e`: the ends of `e` have none. -/
def closeScopes (e : E) (l : List (Endpoint E × Scope)) : List (Endpoint E × Scope) :=
  l.filter (fun y => !decide (y.1.channel = e))

theorem findKey_closeScopes (e : E) (p : Endpoint E) :
    ∀ l : List (Endpoint E × Scope), findKey p (closeScopes e l) = if p.channel = e then none else findKey p l
  | [] => by simp [closeScopes, findKey]
  | (p', σ) :: l => by
    have ih := findKey_closeScopes e p l
    simp only [closeScopes] at ih ⊢
    by_cases hp : p' = p
    · subst hp
      by_cases he : p'.channel = e
      · simp only [List.filter_cons, he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
      · simp only [List.filter_cons, he, decide_false, Bool.not_false, ↓reduceIte, findKey_cons_self]
    · by_cases he : p'.channel = e
      · simp only [List.filter_cons, he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, findKey_cons_ne _ _ hp]
        exact ih
      · simp only [List.filter_cons, he, decide_false, Bool.not_false, ↓reduceIte, findKey_cons_ne _ _ hp]; exact ih

/-- The parameters of the witness: the service's scopes, operations, issuance and effect class, the
    call protocol with its replies and releases, the acceptance policy and the state encoding. -/
structure ReclaimingWorkspaceWitness (E Msg S Op Scope Out Cred : Type) where
  scopes : Workspace.Scopes Scope Op
  Fop : S → Op → S → Out → Prop
  Fissue : S → Scope → S → Cred → Prop
  credentialFor : Cred → Scope → Prop
  effectClass : Tool.EffectClass
  protocol : Call.Protocol Msg Nat (Workspace.Request Op Scope) (Workspace.Result E Out Cred)
  accepts : Call.AcceptancePolicy E Msg (Workspace.Request Op Scope)
  releaseBelow : Msg → Option Nat
  okMessage : Nat → Workspace.Result E Out Cred → Msg
  uncertainMessage : Nat → Msg
  enc : ReclaimingWorkspaceState S E Op Scope Out Cred → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (ReclaimingWorkspaceState S E Op Scope Out Cred)

namespace ReclaimingWorkspaceWitness

variable (W : ReclaimingWorkspaceWitness E Msg S Op Scope Out Cred)

/-- `𝓕_W` (the Workspace contract): the external semantics of the Workspace. -/
def semantics : S → Workspace.Request Op Scope → S → Workspace.Result E Out Cred → Prop
  | s, .op o, s', .outcome r => W.Fop s o s' r
  | s, .narrow _, s', .narrowed _ => s' = s
  | s, .attach σ, s', .credential k => W.Fissue s σ s' k
  | _, _, _, _ => False

/-- The record part. Its encoding is not used. -/
def toolView : ReleasingToolWitness E Msg S (Workspace.Request Op Scope) (Workspace.Result E Out Cred) :=
  ⟨W.semantics, W.effectClass, W.protocol, W.accepts, W.releaseBelow, W.okMessage, W.uncertainMessage, fun _ => 0,
    fun d => (W.decode d).map (·.tool)⟩

/-- The Workspace service the witness implements (the Workspace contract). -/
def service : Workspace E Msg S Nat Op Scope Out Cred where
  scopes := W.scopes
  Fop := W.Fop
  Fissue := W.Fissue
  credentialFor := W.credentialFor
  effectClass := W.effectClass
  decode := W.toolView.tool.decode
  scopeRecord d := (W.decode d).map (fun x p => findKey p x.scopes)
  protocol := W.protocol
  accepts := W.accepts
  releases := W.toolView.tool.releases
  released := W.toolView.tool.released

/-- The service's Tool is the Tool of the record part. -/
theorem service_tool : W.service.tool = W.toolView.tool := by
  have h : W.service.F = W.semantics := by
    funext s q s' r
    cases q <;> cases r <;> rfl
  show Tool.mk W.service.F _ _ _ _ _ _ = Tool.mk W.semantics _ _ _ _ _ _
  rw [h]; rfl

/-- The intake handlers: queue an accepted call, raise a bound on a release, or ignore. -/
def Handler (Λ : LocalView E C) (x : ReclaimingWorkspaceState S E Op Scope Out Cred) (e : InputEvent E C Unit)
    (x' : ReclaimingWorkspaceState S E Op Scope Out Cred) : Prop :=
  x' = x ∨
  (∃ p μ κ q, e = .channel p (MessageMultiset.single μ) ∧ W.protocol.call μ = some (κ, q) ∧ W.accepts Λ p q ∧
    x' = { x with tool := { x.tool with queue := x.tool.queue ++ [(p, κ, q)] } }) ∨
  (∃ p μ n, e = .channel p (MessageMultiset.single μ) ∧ W.releaseBelow μ = some n ∧
    x' = { x with tool := { x.tool with low := setLow p (max (lowOf p x.tool.low) n) x.tool.low } })

/-- Complete the intent of `(c̄, κ)` with `r`, the external state becoming `s'`. -/
def complete (x : ReclaimingWorkspaceState S E Op Scope Out Cred) (p : Endpoint E) (κ : Nat) (q : Workspace.Request Op Scope)
    (s' : S) (r : Workspace.Result E Out Cred) (scopes : List (Endpoint E × Scope)) :
    ReclaimingWorkspaceState S E Op Scope Out Cred :=
  ⟨{ x.tool with state := s', record := (p, κ, .done q r) :: x.tool.record }, scopes⟩

/-- The transitions (one per commit). -/
inductive Transition (Λ : LocalView E C) (x : ReclaimingWorkspaceState S E Op Scope Out Cred) :
    List (LocalStep E C) → ReclaimingWorkspaceState S E Op Scope Out Cred → Prop where
  | drop {it rest} : x.tool.queue = it :: rest → Transition Λ x [] { x with tool := { x.tool with queue := rest } }
  | record {p κ q rest} : x.tool.queue = (p, κ, q) :: rest → recordOf p κ x.tool.record = none → lowOf p x.tool.low ≤ κ →
      Λ.owned p →
      Transition Λ x [] { x with tool := { x.tool with queue := rest, record := (p, κ, .intent q) :: x.tool.record } }
  | operate {p κ o σ s' r} : recordOf p κ x.tool.record = some (.intent (.op o)) → findKey p x.scopes = some σ →
      W.scopes.within o σ → W.Fop x.tool.state o s' r →
      Transition Λ x (ToolWitness.replySteps (W.enc (complete x p κ (.op o) s' (.outcome r) x.scopes)) p
        (W.okMessage κ (.outcome r))) (complete x p κ (.op o) s' (.outcome r) x.scopes)
  | attach {p κ σ' σ s' k} : recordOf p κ x.tool.record = some (.intent (.attach σ')) → findKey p x.scopes = some σ →
      W.scopes.le σ' σ → W.Fissue x.tool.state σ' s' k → W.credentialFor k σ' →
      Transition Λ x (ToolWitness.replySteps (W.enc (complete x p κ (.attach σ') s' (.credential k) x.scopes)) p
        (W.okMessage κ (.credential k))) (complete x p κ (.attach σ') s' (.credential k) x.scopes)
  | narrow {p κ σ' σ f sg} : recordOf p κ x.tool.record = some (.intent (.narrow σ')) → findKey p x.scopes = some σ →
      W.scopes.le σ' σ → (∀ t ∈ x.scopes, t.1.channel ≠ f) →
      Transition Λ x (.duplicate p f sg ::
        ToolWitness.replySteps (W.enc (complete x p κ (.narrow σ') x.tool.state (.narrowed ⟨f, sg.flip⟩)
          ((⟨f, sg⟩, σ') :: x.scopes))) p (W.okMessage κ (.narrowed ⟨f, sg.flip⟩)))
        (complete x p κ (.narrow σ') x.tool.state (.narrowed ⟨f, sg.flip⟩) ((⟨f, sg⟩, σ') :: x.scopes))
  | repeat {p κ q r} : recordOf p κ x.tool.record = some (.done q r) →
      Transition Λ x (ToolWitness.replySteps (W.enc x) p (W.okMessage κ r)) x
  | remove {p κ q r} : recordOf p κ x.tool.record = some (.done q r) → κ < lowOf p x.tool.low →
      Transition Λ x [] { x with tool := { x.tool with record := eraseKey p κ x.tool.record } }
  | close {e} : (∀ p κ, p.channel = e → isIntent (recordOf p κ x.tool.record) = false) →
      Transition Λ x [.close e]
        ⟨{ x.tool with record := closeRecord e x.tool.record, low := closeLow e x.tool.low }, closeScopes e x.scopes⟩

/-- The Workspace contract: the reclaiming Workspace witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := ReclaimingWorkspaceState S E Op Scope Out Cred
  Control := Unit
  control _ := ()
  Input := Unit
  dec := W.decode
  enc := W.enc
  Init x := x.tool.record = [] ∧ x.tool.queue = [] ∧ x.tool.low = []
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H := W.Handler
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

variable {W} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-! ## The Tool contract -/

theorem handler_effect {Λ : LocalView E C} {x x' : ReclaimingWorkspaceState S E Op Scope Out Cred}
    {e : InputEvent E C Unit} (h : W.Handler Λ x e x') : W.toolView.HandlerEffect Λ x.tool e x'.tool := by
  rcases h with rfl | ⟨p, μ, κ, q, rfl, hc, ha, rfl⟩ | ⟨p, μ, n, rfl, hn, rfl⟩
  · exact .keep _ rfl rfl rfl
  · exact ⟨fun _ _ => .inl rfl, fun _ _ _ h => .inl h, .inr ⟨p, μ, κ, q, rfl, hc, ha, rfl⟩, .inl rfl⟩
  · exact ⟨fun _ _ => .inl rfl, fun _ _ _ h => .inl h, .inl rfl, .inr ⟨p, μ, n, rfl, hn, rfl⟩⟩

/-- A handler keeps the external state, the record and the scopes. -/
theorem handler_keeps {Λ : LocalView E C} {x x' : ReclaimingWorkspaceState S E Op Scope Out Cred}
    {e : InputEvent E C Unit} (h : W.Handler Λ x e x') :
    x'.tool.state = x.tool.state ∧ x'.tool.record = x.tool.record ∧ x'.scopes = x.scopes := by
  rcases h with rfl | ⟨_, _, _, _, -, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

theorem intake_keeps {Λ : LocalView E C} {x : ReclaimingWorkspaceState S E Op Scope Out Cred} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : ReclaimingWorkspaceState S E Op Scope Out Cred} {evs : List (InputEvent E C Unit)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) :
    xk.tool.state = x.tool.state ∧ xk.tool.record = x.tool.record ∧ xk.scopes = x.scopes :=
  intake_relation (P := W.program I τ)
    (R := fun x x' => x'.tool.state = x.tool.state ∧ x'.tool.record = x.tool.record ∧ x'.scopes = x.scopes)
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩)
    (fun _ _ _ _ h => handler_keeps h) hi

/-- A completion by a result of `𝓕_W`, whose only writes reply it. -/
theorem complete_effect {Λ : LocalView E C} {x : ReclaimingWorkspaceState S E Op Scope Out Cred} {p : Endpoint E} {κ : Nat}
    {q : Workspace.Request Op Scope} {s' : S} {r : Workspace.Result E Out Cred} {scopes : List (Endpoint E × Scope)}
    {o : List (LocalStep E C)} (hi : recordOf p κ x.tool.record = some (.intent q)) (hF : W.semantics x.tool.state q s' r)
    (hw : ∀ cb d v, LocalStep.write cb d v ∈ o → cb = p ∧ v = MessageMultiset.single (W.okMessage κ r)) :
    W.toolView.TransitionEffect Λ x.tool o (complete x p κ q s' r scopes).tool := by
  refine ⟨fun cb κ' => ?_, fun _ => .inl rfl, fun p' κ' t ht => ?_, fun _ h => h, fun cb d v h => ?_⟩
  · by_cases hk : p = cb ∧ κ = κ'
    · obtain ⟨rfl, rfl⟩ := hk
      exact .inr (.inr (.inl ⟨q, r, hi, hF, recordOf_cons_self _ _ _ _⟩))
    · exact .inl (recordOf_cons_ne _ _ hk)
  · rcases List.mem_cons.1 ht with ht | ht
    · cases ht; exact .inr (.inl ⟨q, r, rfl, recordOf_mem hi⟩)
    · exact .inl ht
  · obtain ⟨rfl, rfl⟩ := hw cb d v h
    exact ⟨_, rfl, .inl ⟨κ, q, r, recordOf_cons_self _ _ _ _, rfl⟩⟩

theorem transition_effect {Λ : LocalView E C} {x x' : ReclaimingWorkspaceState S E Op Scope Out Cred}
    {o : List (LocalStep E C)} (h : W.Transition Λ x o x') : W.toolView.TransitionEffect Λ x.tool o x'.tool := by
  cases h with
  | drop hq =>
    exact .keep _ rfl (fun it h => by rw [hq]; exact List.mem_cons_of_mem _ h) rfl (fun _ _ _ h => absurd h List.not_mem_nil)
  | @record p κ q rest hq hn hlow hp =>
    refine ⟨fun cb κ' => ?_, fun _ => .inl rfl, fun p' κ' t ht => ?_, fun it h => by rw [hq]; exact List.mem_cons_of_mem _ h,
      fun _ _ _ h => absurd h List.not_mem_nil⟩
    · by_cases hk : p = cb ∧ κ = κ'
      · obtain ⟨rfl, rfl⟩ := hk
        exact .inr (.inl ⟨q, rest, hq, hn, hlow, hp, rfl, recordOf_cons_self _ _ _ _⟩)
      · exact .inl (recordOf_cons_ne _ _ hk)
    · rcases List.mem_cons.1 ht with ht | ht
      · cases ht; exact .inr (.inr ⟨q, rfl, by rw [hq]; exact List.mem_cons_self⟩)
      · exact .inl ht
  | operate hi _ _ hF => exact complete_effect hi hF (fun _ _ _ h => ToolWitness.mem_replySteps_write h)
  | attach hi _ _ hF _ => exact complete_effect hi hF (fun _ _ _ h => ToolWitness.mem_replySteps_write h)
  | narrow hi _ _ _ =>
    refine complete_effect hi rfl (fun _ _ _ h => ?_)
    rcases List.mem_cons.1 h with h | h
    · cases h
    · exact ToolWitness.mem_replySteps_write h
  | @«repeat» p κ q r hd =>
    refine .keep _ rfl (fun _ h => h) rfl (fun cb d v h => ?_)
    obtain ⟨rfl, rfl⟩ := ToolWitness.mem_replySteps_write h
    exact ⟨_, rfl, .inl ⟨κ, q, r, hd, rfl⟩⟩
  | @remove p κ q r hd hlt =>
    refine ⟨fun cb κ' => ?_, fun _ => .inl rfl, fun _ _ _ ht => .inl (List.mem_filter.1 ht).1, fun _ h => h,
      fun _ _ _ h => absurd h List.not_mem_nil⟩
    by_cases hk : cb = p ∧ κ' = κ
    · obtain ⟨rfl, rfl⟩ := hk
      exact .inr (.inr (.inr (.inl ⟨q, r, hd, hlt, rfl, by rw [recordOf_eraseKey, ite_eq_left ⟨rfl, rfl⟩]⟩)))
    · exact .inl (by rw [recordOf_eraseKey, ite_eq_right hk])
  | @close e hi =>
    refine ⟨fun cb κ' => ?_, fun p => ?_, fun _ _ _ ht => .inl (List.mem_filter.1 ht).1, fun _ h => h,
      fun _ _ _ h => absurd h (by simp)⟩
    · by_cases hk : cb.channel = e
      · subst hk
        exact .inr (.inr (.inr (.inr ⟨rfl, hi cb κ' rfl, by rw [recordOf_closeRecord, ite_eq_left rfl]⟩)))
      · exact .inl (by rw [recordOf_closeRecord, ite_eq_right hk])
    · by_cases hk : p.channel = e
      · subst hk; exact .inr ⟨rfl, by rw [lowOf_closeLow, ite_eq_left rfl]⟩
      · exact .inl (by rw [lowOf_closeLow, ite_eq_right hk])

theorem terminate_not_mem {Λ : LocalView E C} {x x' : ReclaimingWorkspaceState S E Op Scope Out Cred}
    {o : List (LocalStep E C)} (h : W.Transition Λ x o x') : LocalStep.terminate ∉ o := by
  cases h <;> simp [ToolWitness.replySteps]

theorem implements (hdec : ∀ x, W.decode (W.enc x) = some x) :
    W.toolView.Implements (W.program I τ) (fun x => x.tool) where
  dec_enc := hdec
  decode _ := rfl
  handler _ _ _ _ h := handler_effect h
  transition _ _ _ _ h := transition_effect h
  external _ _ _ _ _ _ hi q s r h := by rw [(intake_keeps hi).1] at h; exact h
  completed _ _ _ _ _ _ _ _ hi _ _ _ _ _ h1 h2 := by rw [(intake_keeps hi).2.1, h1] at h2; cases h2
  ending _ _ _ _ h hterm := absurd hterm (terminate_not_mem h)

/-! ## The Workspace contract -/

/-- How a transition changes the scopes: not at all; a narrowing, which dups across an end for the
    new one; or a close, which drops the scopes of its channel's ends. -/
theorem transition_scopes {Λ : LocalView E C} {x x' : ReclaimingWorkspaceState S E Op Scope Out Cred}
    {o : List (LocalStep E C)} (h : W.Transition Λ x o x') :
    x'.scopes = x.scopes ∨
    (∃ p κ σ' f sg, recordOf p κ x.tool.record = some (.intent (.narrow σ')) ∧ (∀ t ∈ x.scopes, t.1.channel ≠ f) ∧
      x'.scopes = (⟨f, sg⟩, σ') :: x.scopes ∧
      recordOf p κ x'.tool.record = some (.done (.narrow σ') (.narrowed ⟨f, sg.flip⟩)) ∧ o[0]? = some (.duplicate p f sg)) ∨
    ∃ e, x'.scopes = closeScopes e x.scopes ∧ o[0]? = some (.close e) := by
  cases h with
  | @narrow p κ σ' σ f sg hi _ _ hf => exact .inr (.inl ⟨p, κ, σ', f, sg, hi, hf, rfl, recordOf_cons_self _ _ _ _, rfl⟩)
  | @close e => exact .inr (.inr ⟨e, rfl, rfl⟩)
  | _ => exact .inl rfl

/-- A transition that introduces a result completes the intent of that call within the scope of its
    end. -/
theorem transition_done {Λ : LocalView E C} {x x' : ReclaimingWorkspaceState S E Op Scope Out Cred}
    {o : List (LocalStep E C)} (h : W.Transition Λ x o x') {cb : Endpoint E} {κ : Nat} {q : Workspace.Request Op Scope}
    {r : Workspace.Result E Out Cred} (hd : recordOf cb κ x'.tool.record = some (.done q r))
    (hn : ∀ q' r', recordOf cb κ x.tool.record ≠ some (.done q' r')) :
    recordOf cb κ x.tool.record = some (.intent q) ∧
    ((∃ o σ r0, q = .op o ∧ r = .outcome r0 ∧ findKey cb x.scopes = some σ ∧ W.scopes.within o σ) ∨
     (∃ σ' σ k, q = .attach σ' ∧ r = .credential k ∧ findKey cb x.scopes = some σ ∧ W.scopes.le σ' σ ∧
        W.credentialFor k σ') ∨
     (∃ σ' σ f sg, q = .narrow σ' ∧ r = .narrowed ⟨f, sg.flip⟩ ∧ findKey cb x.scopes = some σ ∧
        W.scopes.le σ' σ ∧ x'.scopes = (⟨f, sg⟩, σ') :: x.scopes ∧ o[0]? = some (.duplicate cb f sg))) := by
  have comp : ∀ {p κ0 q0 s' r0 scopes}, recordOf cb κ (complete x p κ0 q0 s' r0 scopes).tool.record = some (.done q r) →
      (p = cb ∧ κ0 = κ) ∧ q0 = q ∧ r0 = r := by
    intro p κ0 q0 s' r0 scopes hd
    by_cases hc : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [complete, recordOf_cons_self, Option.some.injEq, Tool.Entry.done.injEq] at hd
      exact ⟨⟨rfl, rfl⟩, hd⟩
    · simp only [complete] at hd
      rw [recordOf_cons_ne _ _ hc] at hd; exact absurd hd (hn q r)
  cases h with
  | @record p κ0 q0 rest =>
    by_cases hc : p = cb ∧ κ0 = κ
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [recordOf_cons_self] at hd; cases hd
    · simp only at hd
      rw [recordOf_cons_ne _ _ hc] at hd; exact absurd hd (hn q r)
  | operate hi hs hw _ =>
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := comp hd
    exact ⟨hi, .inl ⟨_, _, _, rfl, rfl, hs, hw⟩⟩
  | attach hi hs hle _ hk =>
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := comp hd
    exact ⟨hi, .inr (.inl ⟨_, _, _, rfl, rfl, hs, hle, hk⟩)⟩
  | narrow hi hs hle _ =>
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := comp hd
    exact ⟨hi, .inr (.inr ⟨_, _, _, _, rfl, rfl, hs, hle, rfl, rfl⟩)⟩
  | @remove p κ0 =>
    simp only [recordOf_eraseKey] at hd
    split at hd
    · cases hd
    · exact absurd hd (hn q r)
  | @close e =>
    simp only [recordOf_closeRecord] at hd
    split at hd
    · cases hd
    · exact absurd hd (hn q r)
  | _ => exact absurd hd (hn q r)

theorem view_states {c : CommittedExecution E C} {x : ReclaimingWorkspaceState S E Op Scope Out Cred}
    (hx : W.decode c.view.data = some x) : W.service.tool.viewState c = some (ReleasingToolWitness.toState x.tool) ∧
      W.service.viewScopes c = some (fun p => findKey p x.scopes) := by
  refine ⟨?_, by show (W.decode _).map _ = _; rw [hx]; rfl⟩
  rw [service_tool]
  exact ReleasingToolWitness.tool_viewState (by show (W.decode _).map _ = _; rw [hx]; rfl)

theorem final_states {c : CommittedExecution E C} {Λ' : LocalView E C} {x' : ReclaimingWorkspaceState S E Op Scope Out Cred}
    (hv : commitFinalView c = some Λ') (hx : W.decode Λ'.data = some x') :
    W.service.tool.finalState c = some (ReleasingToolWitness.toState x'.tool) ∧
      W.service.finalScopes c = some (fun p => findKey p x'.scopes) := by
  refine ⟨?_, by show (commitFinalView c).bind _ = _; rw [hv]; show (W.decode _).map _ = _; rw [hx]; rfl⟩
  rw [service_tool]
  exact ReleasingToolWitness.tool_finalState hv (by show (W.decode _).map _ = _; rw [hx]; rfl)

/-- In the history, no commit allocates the channel of an end that an earlier one closed. Every Concrete
    Execution Model run from initial names with canonical names provides it (`closed_not_allocated`). -/
def ClosedNotAllocated (h : List (CommittedExecution E C)) : Prop :=
  ∀ (i k : Nat) ci ck p, i < k → h[i]? = some ci → h[k]? = some ck → Tool.ClosesChannel ci p →
    ¬ CommittedExecution.Allocates ck p.channel

/-- A step that begins a transition is a step of its commit, with no allocation before it. -/
theorem first_step {c : CommittedExecution E C} {x xk x' : ReclaimingWorkspaceState S E Op Scope Out Cred}
    {wi o d : List (LocalStep E C)} {Λk : LocalView E C} {evs : List (InputEvent E C Unit)}
    (hp : CommitParts (W.program I τ) c x wi Λk xk evs o d x') {s : LocalStep E C} (hs : o[0]? = some s) :
    c.steps[wi.length]? = some s ∧ ∀ (j : Nat), j < wi.length → ∀ f, (∀ v σ, c.steps[j]? ≠ some (LocalStep.spawn v f σ)) ∧
      ∀ q σ, c.steps[j]? ≠ some (LocalStep.duplicate q f σ) := by
  refine ⟨?_, fun j hj f => ?_⟩
  · rw [hp.steps, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_append_left (lt_length_of_getElem?_eq_some hs)]
    exact hs
  · rw [hp.steps, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    rcases intake_reads hp.intake _ (List.getElem_mem hj) with ⟨p, u, v, he⟩ | ⟨d, he⟩ <;> rw [he] <;>
      exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

section History

variable (hdec : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg}
  {x00 : ReclaimingWorkspaceState S E Op Scope Out Cred} (h0 : W.decode d0 = some x00) (hI0 : (W.program I τ).Init x00)
  {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)

include hdec hB in
/-- The parts of every commit: the witness never ends its executor. -/
theorem commit_facts {c : CommittedExecution E C} (hc : c ∈ h) : ∃ x wi Λk xk evs o d x' Λ',
    CommitParts (W.program I τ) c x wi Λk xk evs o d x' ∧ W.decode c.view.data = some x ∧
      commitFinalView c = some Λ' ∧ W.decode Λ'.data = some x' := by
  obtain ⟨x, hx, ⟨wi, Λk, xk, evs, o, d, x', hp⟩ | ⟨-, wi, Λk, xk, evs, o, x', -, ht, hterm, -⟩⟩ :=
    commit_parts (P := W.program I τ) hdec (hB c hc)
  · obtain ⟨Λ', hv, hx'⟩ := hp.final
    exact ⟨x, wi, Λk, xk, evs, o, d, x', Λ', hp, hx, hv, hx'⟩
  · exact absurd hterm (terminate_not_mem ht)

include hdec hB in
/-- What introduces a result, with its scope in the commit's view. -/
theorem introduced_facts {c : CommittedExecution E C} (hc : c ∈ h) {cb : Endpoint E} {κ : Nat}
    {q : Workspace.Request Op Scope} {r : Workspace.Result E Out Cred} (hI : W.service.Introduces c cb κ q r) :
    ∃ x x', W.decode c.view.data = some x ∧ (∃ Λ', commitFinalView c = some Λ' ∧ W.decode Λ'.data = some x') ∧
      recordOf cb κ x.tool.record = some (.intent q) ∧
      ((∃ o σ r0, q = .op o ∧ r = .outcome r0 ∧ findKey cb x.scopes = some σ ∧ W.scopes.within o σ) ∨
       (∃ σ' σ k, q = .attach σ' ∧ r = .credential k ∧ findKey cb x.scopes = some σ ∧ W.scopes.le σ' σ ∧
          W.credentialFor k σ') ∨
       (∃ σ' σ f sg, q = .narrow σ' ∧ r = .narrowed ⟨f, sg.flip⟩ ∧ findKey cb x.scopes = some σ ∧
          W.scopes.le σ' σ ∧ x'.scopes = (⟨f, sg⟩, σ') :: x.scopes ∧
          ∃ (j : Nat), c.steps[j]? = some (.duplicate cb f sg))) := by
  obtain ⟨st, st', hst, hst', hd, hn⟩ := hI
  obtain ⟨x, wi, Λk, xk, evs, o, d, x', Λ', hp, hx, hv, hx'⟩ := commit_facts hdec hB hc
  rw [(view_states hx).1] at hst; cases hst
  rw [(final_states hv hx').1] at hst'; cases hst'
  obtain ⟨-, hrec, hsc⟩ := intake_keeps hp.intake
  change recordOf cb κ x'.tool.record = _ at hd
  change ∀ q' r', recordOf cb κ x.tool.record ≠ _ at hn
  rw [← hrec] at hn
  rcases hp.transition with ⟨-, rfl⟩ | ht
  · exact absurd hd (hn q r)
  obtain ⟨hi, hcase⟩ := transition_done ht hd hn
  rw [hrec] at hi; rw [hsc] at hcase
  refine ⟨x, x', hx, ⟨Λ', hv, hx'⟩, hi, ?_⟩
  rcases hcase with h | h | ⟨σ', σ, f, sg, h1, h2, h3, h4, h5, h6⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨σ', σ, f, sg, h1, h2, h3, h4, h5, wi.length, (first_step hp h6).1⟩)

include hdec h0 hI0 hl hB in
/-- **The Workspace contract for the reclaiming Workspace witness**, on every linked history of its commits
    from an initial state in which a closed channel's ends are not held again and its name is not allocated
    again. -/
theorem satisfies_contract (hrep : W.toolView.ProtocolReplies) (hcl : ReleasingToolWitness.ClosedNotHeld h)
    (hca : ClosedNotAllocated h) : W.service.Contract h where
  tool := by
    rw [service_tool]
    exact (implements (I := I) (τ := τ) hdec).contract hrep h0 hI0.1 hI0.2.1 hl hB hcl
  scopesDecode := by
    intro c hc
    obtain ⟨x, -, -, -, -, -, -, x', Λ', -, hx, hv, hx'⟩ := commit_facts hdec hB hc
    refine ⟨⟨_, (view_states hx).2⟩, fun Λ'' hv' => ?_⟩
    rw [hv] at hv'; cases hv'
    exact ⟨_, by show (W.decode _).map _ = _; rw [hx']; rfl⟩
  kept := by
    intro k c sc sc' hk hs hs'
    obtain ⟨x, wi, Λk, xk, evs, o, d, x', Λ', hp, hx, hv, hx'⟩ := commit_facts hdec hB (List.mem_of_getElem? hk)
    rw [(view_states hx).2] at hs; cases hs
    rw [(final_states hv hx').2] at hs'; cases hs'
    obtain ⟨-, hrec, hsc⟩ := intake_keeps hp.intake
    have same : x'.scopes = x.scopes → (∀ e σ, findKey e x.scopes = some σ → findKey e x'.scopes = some σ ∨
        (findKey e x'.scopes = none ∧ Tool.ClosedBy h k e)) ∧ ∀ e σ, findKey e x.scopes = none → findKey e x'.scopes ≠ some σ :=
      fun he => ⟨fun _ _ h => .inl (he ▸ h), fun _ _ h1 h2 => by rw [he, h1] at h2; cases h2⟩
    rcases hp.transition with ⟨-, rfl⟩ | ht
    · exact ⟨(same hsc).1, fun e σ h1 h2 => absurd h2 ((same hsc).2 e σ h1)⟩
    rcases transition_scopes ht with heq | ⟨p, κ, σ', f, sg, hi, hf, hsc', hd, ho⟩ | ⟨e, hsc', ho⟩
    · exact ⟨(same (heq.trans hsc)).1, fun e σ h1 h2 => absurd h2 ((same (heq.trans hsc)).2 e σ h1)⟩
    · rw [hsc] at hf hsc'
      have hstep := (first_step hp ho).1
      refine ⟨fun e σ he => .inl ?_, fun e σ h1 h2 => ?_⟩
      · show findKey e x'.scopes = some σ
        have hne : (⟨f, sg⟩ : Endpoint E) ≠ e := by rintro rfl; exact hf _ (findKey_mem he) rfl
        rw [hsc', findKey_cons_ne _ _ hne]; exact he
      · change findKey e x'.scopes = some σ at h2
        rw [hsc'] at h2
        by_cases he : (⟨f, sg⟩ : Endpoint E) = e
        · subst he
          rw [findKey_cons_self] at h2; cases h2
          refine ⟨fun i ci hik hi' hcl' => hca i k ci c _ hik hi' hk hcl' ⟨wi.length, .inl ⟨p, sg, hstep⟩⟩,
            wi.length, p, f, sg, κ, hstep, rfl, _, _, (view_states hx).1, (final_states hv hx').1, hd, fun q' r' h' => ?_⟩
          change recordOf p κ x.tool.record = _ at h'
          rw [← hrec, hi] at h'; cases h'
        · rw [findKey_cons_ne _ _ he] at h2
          change findKey e x.scopes = none at h1
          rw [h1] at h2; cases h2
    · rw [hsc] at hsc'
      obtain ⟨hstep, hno⟩ := first_step hp ho
      refine ⟨fun e' σ he => ?_, fun e' σ h1 h2 => ?_⟩
      · by_cases hk' : e'.channel = e
        · subst hk'
          refine .inr ⟨?_, k, c, Nat.le_refl _, hk, wi.length, hstep, fun j hj => hno j hj _⟩
          show findKey e' x'.scopes = none
          rw [hsc', findKey_closeScopes, ite_eq_left rfl]
        · refine .inl ?_
          show findKey e' x'.scopes = some σ
          rw [hsc', findKey_closeScopes, ite_eq_right hk']; exact he
      · change findKey e' x'.scopes = some σ at h2
        change findKey e' x.scopes = none at h1
        rw [hsc', findKey_closeScopes, h1] at h2
        split at h2 <;> cases h2
  narrowing := by
    intro k c hk cb κ σ' eb hI
    have hc := List.mem_of_getElem? hk
    obtain ⟨x, x', hx, ⟨Λ', hv, hx'⟩, hi, hcase⟩ := introduced_facts hdec hB hc hI
    obtain ⟨ro, hlt, hro, hcall, Λr, hvr, hacc⟩ :=
      ((implements (I := I) (τ := τ) hdec).grounded h0 hI0.1 hI0.2.1 hl hB hk hx).1 cb κ (.intent (.narrow σ')) (recordOf_mem hi)
    rcases hcase with ⟨_, _, _, hq, -⟩ | ⟨_, _, _, hq, -⟩ | ⟨σ'', σ, f, sg, hq, hr, hs, hle, hsc', j, hj⟩
    · cases hq
    · cases hq
    cases hq
    cases hr
    refine ⟨⟨j, f, sg, hj, rfl, _, _, σ, (view_states hx).2, (final_states hv hx').2, ?_, hs, hle⟩,
      ro, hro, hcall, Nat.le_of_lt hlt, Λr, hvr, hacc⟩
    show findKey _ x'.scopes = _
    rw [hsc']; exact findKey_cons_self _ _ _
  operations := by
    intro c hc cb κ op r hI
    obtain ⟨x, x', hx, -, -, hcase⟩ := introduced_facts hdec hB hc hI
    rcases hcase with ⟨op', σ, r0, hq, -, hs, hw⟩ | ⟨_, _, _, hq, -⟩ | ⟨_, _, _, _, hq, -⟩
    · cases hq; exact ⟨_, σ, (view_states hx).2, hs, hw⟩
    · cases hq
    · cases hq
  attachment := by
    intro c hc cb κ σ' r hI
    obtain ⟨x, x', hx, -, -, hcase⟩ := introduced_facts hdec hB hc hI
    rcases hcase with ⟨_, _, _, hq, -⟩ | ⟨σ'', σ, k0, hq, hr, hs, hle, hcr⟩ | ⟨_, _, _, _, hq, -⟩
    · cases hq
    · cases hq; exact ⟨_, σ, k0, (view_states hx).2, hs, hle, hr, hcr⟩
    · cases hq

end History

/-! ## Validity -/

/-- The Standard Program Model validity of the witness: the encoding decodes and is typed, and the
    acceptance policy is observable. Its transitions spawn nothing and read nothing. -/
theorem wellFormed (hdec : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p q, W.accepts Λ1 p q → W.accepts Λ2 p q) :
    (W.program I τ).WellFormed where
  dec_enc := hdec
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' (h | ⟨p, μ, κ, q, he, hc, ha, hx⟩ | h)
    · exact .inl h
    · exact .inr (.inl ⟨p, μ, κ, q, he, hc, hobs _ _ hA _ _ ha, hx⟩)
    · exact .inr (.inr h)
  t_agree := by
    intro Λ1 Λ2 hA x o x' h
    cases h with
    | drop a => exact .drop a
    | record a b c d => exact .record a b c ((hA.owned _).1 d)
    | operate a b c d => exact .operate a b c d
    | attach a b c d e => exact .attach a b c d e
    | narrow a b c d => exact .narrow a b c d
    | «repeat» a => exact .repeat a
    | remove a b => exact .remove a b
    | close a => exact .close a
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    intro Λ x o x' v e σ h hs
    cases h <;> simp [ToolWitness.replySteps] at hs
  no_read := by
    intro Λ x o x' p u v h hs
    cases h <;> simp [ToolWitness.replySteps] at hs

end ReclaimingWorkspaceWitness

end Witness

end Entelia.SEL
