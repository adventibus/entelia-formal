/-
  Entelia-SEL — Workspace: resource, service and scopes (`spec/sel.md`: the Workspace contract)

  The Workspace resource is external (identifier `w`, operations, `H_W`); the Workspace
  service is an ordinary executor exposing it: a Tool (the Tool contract) whose requests are `op(o)`,
  `narrow(σ')` and `attach(σ')`, with a partial scope record `scope : Endpoint ⇀ Scope` in its
  data. A service connection is an endpoint whose dual the service owns; scoped access is one
  whose dual has a recorded scope. Scopes are a preorder `⊑` with a predicate `within(o, σ)`,
  compatible: a narrower scope permits no operation its parent excludes (`Scopes.Compatible`).

  The service's Tool relation `𝓕_W` (`Workspace.F`): operations by `Fop`; narrowing is a pure
  result, `(s, narrow(σ'), s, ē)` for every endpoint `ē`; attachment issues a credential by
  `Fissue`. Contract W, on committed results (each clause speaks of the commit that introduces
  a `done` result, result introduction's notion; later commits repeating a recorded reply need nothing more):
  * scope retention (`ScopeRecordKept`): an entry is kept unchanged, or removed once its end's channel is
    closed (record retention's `ClosedBy`); a new entry is set only for an end whose channel no earlier commit
    closed, the service's new end of a dup across one of its ends in that commit, the dup
    introducing a narrowing result;
  * narrowing (`NarrowingIntroduced`): a narrowing result `done(narrow(σ'), ē)` for `(c̄, κ)` is
    introduced exactly in a commit that dups across `c̄`, allocating `e` for the service and
    `ē` for the owner of `c`, and records `scope(e) = σ'`, with `scope(c̄)` defined in its view
    and `σ' ⊑ scope(c̄)`;
  * operations within scope (`OperationsWithinScope`): an operation result for a call read through `c̄` is
    introduced only if `scope(c̄)` is defined in the view and `within(o, scope(c̄))`;
  * attachment within scope (`AttachmentWithinScope`): a credential `k` for `attach(σ')` through `c̄` is
    introduced only if `scope(c̄)` is defined, `σ' ⊑ scope(c̄)` and `k` is a credential for `σ'`.
  An end with no recorded scope gets no result (fail-closed). Who owns `ē` after the
  narrowing commit is Core ownership, not part of the contract.

  `H_scope` (scope-checked invocation), `H_W` and `H_K` are hypotheses about Workers and the
  outside world and have no definition here.
-/

import Entelia.SEL.Tool

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace Workspace

/-- The Workspace contract: scopes, a preorder `⊑`, and `within(o, σ)`: operation `o` lies in scope `σ`. -/
structure Scopes (Scope Op : Type) where
  le : Scope → Scope → Prop
  le_refl : ∀ σ, le σ σ
  le_trans : ∀ σ₁ σ₂ σ₃, le σ₁ σ₂ → le σ₂ σ₃ → le σ₁ σ₃
  within : Op → Scope → Prop

/-- The Workspace contract, scope compatibility: `σ' ⊑ σ ∧ within(o, σ') → within(o, σ)`. A condition on the
    instance's parameters, not on executions. -/
def Scopes.Compatible {Scope Op : Type} (Sc : Scopes Scope Op) : Prop :=
  ∀ o σ' σ, Sc.le σ' σ → Sc.within o σ' → Sc.within o σ

/-- Under compatibility, an operation permitted by a scope is permitted by every scope above
    it: operation-level attenuation along `⊑`. -/
theorem Scopes.within_of_le {Scope Op : Type} {Sc : Scopes Scope Op} (hc : Sc.Compatible)
    {o : Op} {σ' σ : Scope} (hle : Sc.le σ' σ) (hw : Sc.within o σ') : Sc.within o σ :=
  hc o σ' σ hle hw

/-- The Workspace contract: the service's requests. -/
inductive Request (Op Scope : Type) where
  | op (o : Op)
  | narrow (σ : Scope)
  | attach (σ : Scope)

/-- The Workspace contract: the service's results: an operation's outcome, the narrowed end `ē` handed to the
    requester, or a credential. -/
inductive Result (E Out Cred : Type) where
  | outcome (r : Out)
  | narrowed (e : Endpoint E)
  | credential (k : Cred)

end Workspace

/-- The Workspace contract: a Workspace service: its scopes, its operations `Fop`, credential issuance
    `Fissue` with the scope a credential is for (`credentialFor`), its effect class (one per
    Tool, the Tool contract), the decoders of its Tool state and of its scope record, the call protocol and
    its acceptance policy, the release messages it reads and the decoder of its released keys. -/
structure Workspace (E Msg S Key Op Scope Out Cred : Type) where
  scopes : Workspace.Scopes Scope Op
  Fop : S → Op → S → Out → Prop
  Fissue : S → Scope → S → Cred → Prop
  credentialFor : Cred → Scope → Prop
  effectClass : Tool.EffectClass
  decode : MessageMultiset Msg → Option (Tool.State S E Key (Workspace.Request Op Scope) (Workspace.Result E Out Cred))
  scopeRecord : MessageMultiset Msg → Option (Endpoint E → Option Scope)
  protocol : Call.Protocol Msg Key (Workspace.Request Op Scope) (Workspace.Result E Out Cred)
  accepts : Call.AcceptancePolicy E Msg (Workspace.Request Op Scope)
  releases : Call.Release Msg Key
  released : MessageMultiset Msg → Endpoint E → Key → Prop

namespace Workspace

variable {S Key Op Scope Out Cred : Type} (W : Workspace E Msg S Key Op Scope Out Cred)

/-- The Workspace contract `𝓕_W`: operations by `Fop`; narrowing leaves the state unchanged and names an
    endpoint (which one is narrowing's); attachment issues a credential by `Fissue`. -/
def F : S → Request Op Scope → S → Result E Out Cred → Prop
  | s, .op o, s', .outcome r => W.Fop s o s' r
  | s, .narrow _, s', .narrowed _ => s' = s
  | s, .attach σ, s', .credential k => W.Fissue s σ s' k
  | _, _, _, _ => False

/-- Narrowing is a pure result: `(s, narrow(σ'), s, ē) ∈ 𝓕_W` for every endpoint `ē`. -/
theorem F_narrow (s : S) (σ : Scope) (e : Endpoint E) : W.F s (.narrow σ) s (.narrowed e) := rfl

/-- The Workspace service as a Tool (the Tool contract), with `𝓕_T = 𝓕_W`. -/
def tool : Tool E Msg S Key (Request Op Scope) (Result E Out Cred) where
  F := W.F
  effectClass := W.effectClass
  decode := W.decode
  protocol := W.protocol
  accepts := W.accepts
  releases := W.releases
  released := W.released

/-- The scope record of a commit's view. -/
def viewScopes (cm : CommittedExecution E C) : Option (Endpoint E → Option Scope) := W.scopeRecord cm.view.data

/-- The scope record at the end of a commit (`none` if the commit ends the executor). -/
def finalScopes (cm : CommittedExecution E C) : Option (Endpoint E → Option Scope) :=
  (commitFinalView cm).bind fun Λ => W.scopeRecord Λ.data

/-- Every commit's view data decodes to a scope record, and so does its final data unless the
    commit ends the executor. -/
def ScopesDecode (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, (∃ sc, W.viewScopes cm = some sc) ∧
    ∀ Λ', commitFinalView cm = some Λ' → ∃ sc', W.scopeRecord Λ'.data = some sc'

/-- A commit introduces the result `done(q, r)` for `(c̄, κ)`: its final record has it and its
    view's record has no `done` entry for `(c̄, κ)` (result introduction's notion). -/
def Introduces (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) (q : Request Op Scope)
    (r : Result E Out Cred) : Prop :=
  ∃ st st', W.tool.viewState cm = some st ∧ W.tool.finalState cm = some st' ∧
    st'.record cb κ = some (.done q r) ∧ ∀ q' r', st.record cb κ ≠ some (.done q' r')

/-- The Workspace contract, the initial-state condition ("`Init` gives scopes for initial ends only"): the
    scope record of the initial data `v` decodes, and names only endpoints of `ends`, the child's
    initial ends. Decoding is part of the condition, so it is not met vacuously by data with
    no scope record.
    Under configured provisioning `ends` are `q̄`, the access ends and the handover end, linked
    to the allocated names by `InitLinked`. -/
def InitialScopes (v : C) (ends : List (Endpoint E)) : Prop :=
  ∃ sc, W.scopeRecord v = some sc ∧ ∀ e σ, sc e = some σ → e ∈ ends

/-- The Workspace contract's scope retention clause: in commit `k`, a scope entry is kept unchanged, or
    removed once its end's channel is closed, by this commit or an earlier one (as record retention for a
    result: nothing can arrive through a closed end). A new entry `scope(e) = σ` is set only for an end
    whose channel no earlier commit closed, the service's new end `e = ⟨f, sg⟩` of a dup across one of its
    ends `c̄` in that commit, the commit introducing the narrowing result `done(narrow(σ), ⟨f, sg.flip⟩)`
    for some `(c̄, κ)`. -/
def ScopeRecordKept (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat) cm sc sc', h[k]? = some cm → W.viewScopes cm = some sc → W.finalScopes cm = some sc' →
    (∀ e σ, sc e = some σ → sc' e = some σ ∨ (sc' e = none ∧ Tool.ClosedBy h k e)) ∧
    ∀ e σ, sc e = none → sc' e = some σ →
      (∀ (i : Nat) ci, i < k → h[i]? = some ci → ¬ Tool.ClosesChannel ci e) ∧
      ∃ (j : Nat), ∃ cb f sg κ, cm.steps[j]? = some (LocalStep.duplicate cb f sg) ∧ e = ⟨f, sg⟩ ∧
        W.Introduces cm cb κ (.narrow σ) (.narrowed ⟨f, sg.flip⟩)

/-- The Workspace contract's narrowing clause(narrow(σ'), ē)` for `(c̄, κ)` is introduced only by a
    commit that dups across `c̄`, allocating `e` for the service and `ē` for the owner of `c`,
    and records `scope(e) = σ'`, with `scope(c̄) = σ` in its view and `σ' ⊑ σ`, and that rests
    on a read of `call(κ, narrow(σ'))` through `c̄`, in it or earlier, accepted on the view at
    that read. Repeating a recorded narrowing reply needs no dup (grounded replies). -/
def NarrowingIntroduced (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat) cm, h[k]? = some cm → ∀ cb κ σ' eb, W.Introduces cm cb κ (.narrow σ') (.narrowed eb) →
    (∃ (j : Nat), ∃ f sg, cm.steps[j]? = some (LocalStep.duplicate cb f sg) ∧ eb = ⟨f, sg.flip⟩ ∧
      ∃ sc sc' σ, W.viewScopes cm = some sc ∧ W.finalScopes cm = some sc' ∧
        sc' ⟨f, sg⟩ = some σ' ∧ sc cb = some σ ∧ W.scopes.le σ' σ) ∧
    ∃ ro, ReadOccurrence h ro cb ∧ W.protocol.call ro.message = some (κ, .narrow σ') ∧ ro.step.1 ≤ k ∧
      ∃ Λ, viewAt h ro.step = some Λ ∧ W.accepts Λ cb (.narrow σ')

/-- The Workspace contract's operations within scope clause (fail-closed): an operation result for a call
    read through `c̄` is introduced only if `scope(c̄)` is defined in the view and `within(o, scope(c̄))`. -/
def OperationsWithinScope (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ cb κ o r, W.Introduces cm cb κ (.op o) r →
    ∃ sc σ, W.viewScopes cm = some sc ∧ sc cb = some σ ∧ W.scopes.within o σ

/-- The Workspace contract's attachment within scope clause: a credential result for `attach(σ')` through
    `c̄` is introduced only if `scope(c̄) = σ` in the view, `σ' ⊑ σ`, and the credential is for `σ'`. -/
def AttachmentWithinScope (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ cb κ σ' r, W.Introduces cm cb κ (.attach σ') r →
    ∃ sc σ k, W.viewScopes cm = some sc ∧ sc cb = some σ ∧ W.scopes.le σ' σ ∧
      r = .credential k ∧ W.credentialFor k σ'

/-- The Workspace contract: the Tool contract and the Workspace clauses. -/
structure Contract (h : List (CommittedExecution E C)) : Prop where
  tool : W.tool.Contract h
  scopesDecode : W.ScopesDecode h
  kept : W.ScopeRecordKept h
  narrowing : W.NarrowingIntroduced h
  operations : W.OperationsWithinScope h
  attachment : W.AttachmentWithinScope h

end Workspace

end Entelia.SEL
