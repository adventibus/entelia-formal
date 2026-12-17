/-
  Entelia-SEL — Statements of the general theorems (`spec/sel.md`: the theorems of the library), as
  propositions.

  Statements only: the proofs, in `SEL/Proofs/`,
  establish these propositions unchanged. Contracts (`Tool.Contract`, `Workspace.Contract`,
  `KeyedGrounded`) are hypotheses; no conclusion is part of a contract.

  * Tool record correctness `ToolRecordCorrectness`: over a retained history linked from creation data with an
    empty record (`Linked`, as `retained_linked` gives every retained history).
  * call correspondence `CallCorrespondence`: over a Concrete Execution Model run, at trace index `t`, with
    (what the concrete model already decides)–(common executor contracts) over the commits retained at `t`
    (the journal `J_t`).
  * scope attenuation `ScopeAttenuation`: over a retained history linked from creation data with initial
    scope record `scope₀`; item 5 under scope compatibility.
  * resumption from committed state item 1, `ObservableWrite` (parts (a), (b)) and `CallReplyBoundary` (part
    (c)): over a Concrete Execution Model run, for a commit under a right observed at journal length
    `observedAt`. Payloads are multisets: the statements speak of message values written and read (message
    provenance's accounting), not of which equal write a read consumed. "Acquired after the write" is "the
    writing record is at a journal position below `observedAt`": a restore revokes every right, so the
    journal below `observedAt` is the one observed.

  Derived results (authorized Session provisioning, authorized answers, Agent work state, listing
  correctness, Workspace binding, correctness of configured provisioning, resumption from committed state
  items 2–4) get no proposition here: they are applications of Core and Concrete Execution Model statements,
  recorded in the theorems of the library.
-/

import Entelia.SEL.Tool
import Entelia.SEL.Workspace
import Entelia.Core.Contract.Proofs.Linked
import Entelia.Core.StandardProgram.Proofs.Translation
import Entelia.CEM.Proofs.Provenance

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

/-! ## Statement vocabulary on histories -/

section History

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace Tool

variable {S Key Req Res : Type} (T : Tool E Msg S Key Req Res)

/-- A commit introduces the entry `e` for `(c̄, κ)`: none in its view, `e` at its end. -/
def IntroducesEntry (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) (e : Entry Req Res) : Prop :=
  ∃ st st', T.viewState cm = some st ∧ T.finalState cm = some st' ∧ st.record cb κ = none ∧
    st'.record cb κ = some e

/-- A commit introduces the result `done(q, r)` for `(c̄, κ)`: it has it at its end and its
    view has no `done` entry for `(c̄, κ)` (result introduction's notion). -/
def IntroducesResult (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) (q : Req) (r : Res) : Prop :=
  ∃ st st', T.viewState cm = some st ∧ T.finalState cm = some st' ∧ st'.record cb κ = some (.done q r) ∧
    ∀ q' r', st.record cb κ ≠ some (.done q' r')

end Tool

namespace Workspace

variable {S Key Op Scope Out Cred : Type} (W : Workspace E Msg S Key Op Scope Out Cred)

/-- A commit sets the scope entry `scope(e) = σ`: none in its view, `σ` at its end. -/
def SetsScope (cm : CommittedExecution E C) (e : Endpoint E) (σ : Scope) : Prop :=
  ∃ sc sc', W.viewScopes cm = some sc ∧ W.finalScopes cm = some sc' ∧ sc e = none ∧ sc' e = some σ

/-- A narrowing link in the commit `cm`, `(e, σ) ⟶ (e', σ')`, in the sense of scope retention and narrowing:
    `cm` introduces the narrowing result `done(narrow(σ'), ē')` for the parent end `e` (some key),
    sets `scope(e') = σ'`, dups across `e` allocating `e'`, and has `scope(e) = σ` in its view.
    The link is tied to the parent's own narrowing result, so a dup that only reuses the name
    `e'` (possible without canonical names) makes no link. `σ' ⊑ σ` is not part of it: it
    follows from narrowing. -/
def NarrowsIn (cm : CommittedExecution E C) (p p' : Endpoint E × Scope) : Prop :=
  (∃ κ, W.Introduces cm p.1 κ (.narrow p'.2) (.narrowed p'.1.dual)) ∧ W.SetsScope cm p'.1 p'.2 ∧
    (∃ (j : Nat), ∃ f sg, cm.steps[j]? = some (LocalStep.duplicate p.1 f sg) ∧ p'.1 = ⟨f, sg⟩) ∧
    ∃ sc, W.viewScopes cm = some sc ∧ sc p.1 = some p.2

/-- One narrowing link of a history: a narrowing link in some commit of `h` (`NarrowsIn`). Read
    from committed records and steps; no Engine relation. Its reflexive-transitive closure
    gives scope attenuation's narrowing chains. -/
def Narrows (h : List (CommittedExecution E C)) (p p' : Endpoint E × Scope) : Prop :=
  ∃ cm ∈ h, W.NarrowsIn cm p p'

end Workspace

/-! ## Tool record correctness Tool record -/

variable {S Key Req Res : Type}

/-- Tool record correctness (Tool record). For a Tool `T` whose retained history `h` is linked from creation
    data `v` with an empty record and satisfies the Tool contract, for every end `c̄` and key `κ`:
    1. at most one commit introduces an entry for `(c̄, κ)`, and at most one introduces a result;
    2. from the commit `h_d` introducing `done(q, r)`, every commit that does not end the Tool
       has `done(q, r)` at its end, unless `κ` is released for `c̄` at its end or `c̄`'s channel
       was closed by it or an earlier commit;
    3. every ok-reply `reply(κ, ok(r'))` through `c̄` is in or after a commit introducing
       `done(q, r')` (with item 1: one result, so all replies agree);
    4. for the non-repeatable class, the commit introducing `done(q, r)` is preceded by one
       introducing `intent(q)`, with the same `q`;
    5. if the last commit does not end the Tool, its final record has `intent(q)` for `(c̄, κ)`
       iff some commit introduced `intent(q)` and none introduced a result;
    6. once `κ` is released for `c̄` at the end of a commit, no later commit introduces an entry
       for `(c̄, κ)`: a released key takes no new invocation, even after `c̄`'s channel is closed and its
       released keys are dropped;
    7. once a commit closes `c̄`'s channel, no later commit introduces an entry for `c̄`.
    For empty `h` the statement is vacuous. -/
def ToolRecordCorrectness (T : Tool E Msg S Key Req Res) : Prop :=
  ∀ (v : C) (h : List (CommittedExecution E C)), Linked (some v) h →
    (∃ st0, T.decode v = some st0 ∧ Tool.RecordEmpty st0) → T.Contract h →
    ∀ cb κ,
      (∀ (i j : Nat), ∀ cmi cmj ei ej, h[i]? = some cmi → h[j]? = some cmj →
        T.IntroducesEntry cmi cb κ ei → T.IntroducesEntry cmj cb κ ej → i = j) ∧
      (∀ (i j : Nat), ∀ cmi cmj qi ri qj rj, h[i]? = some cmi → h[j]? = some cmj →
        T.IntroducesResult cmi cb κ qi ri → T.IntroducesResult cmj cb κ qj rj → i = j) ∧
      (∀ (d : Nat), ∀ cmd q r, h[d]? = some cmd → T.IntroducesResult cmd cb κ q r →
        ∀ (k : Nat), ∀ cm st', d ≤ k → h[k]? = some cm → T.finalState cm = some st' →
          st'.record cb κ = some (.done q r) ∨ T.FinalReleased cm cb κ ∨
            ∃ (i : Nat), ∃ ci, i ≤ k ∧ h[i]? = some ci ∧ Tool.ClosesChannel ci cb) ∧
      (∀ mo r', WriteOccurrence h mo cb → T.protocol.reply mo.message = some (κ, .ok r') →
        ∃ (d : Nat), ∃ cmd q, h[d]? = some cmd ∧ T.IntroducesResult cmd cb κ q r' ∧ d ≤ mo.step.1) ∧
      (T.effectClass = .nonRepeatable → ∀ (d : Nat), ∀ cmd q r, h[d]? = some cmd →
        T.IntroducesResult cmd cb κ q r →
        ∃ (i : Nat), ∃ cmi, i < d ∧ h[i]? = some cmi ∧ T.IntroducesEntry cmi cb κ (.intent q)) ∧
      (∀ cm st', h.getLast? = some cm → T.finalState cm = some st' → ∀ q,
        (st'.record cb κ = some (.intent q) ↔
          (∃ (i : Nat), ∃ cmi, h[i]? = some cmi ∧ T.IntroducesEntry cmi cb κ (.intent q)) ∧
          ∀ (i : Nat), ∀ cmi q' r, h[i]? = some cmi → ¬ T.IntroducesResult cmi cb κ q' r)) ∧
      (∀ (k : Nat) ck, h[k]? = some ck → T.FinalReleased ck cb κ →
        ∀ (j : Nat) cmj e, k < j → h[j]? = some cmj → ¬ T.IntroducesEntry cmj cb κ e) ∧
      (∀ (k : Nat) ck, h[k]? = some ck → Tool.ClosesChannel ck cb →
        ∀ (j : Nat) cmj e, k < j → h[j]? = some cmj → ¬ T.IntroducesEntry cmj cb κ e)

/-! ## Scope attenuation -/

variable {Op Scope Out Cred : Type}

/-- Scope attenuation. For a Workspace service `W` whose retained history `h` is linked
    from creation data `v` with scope record `scope₀` and satisfies the Tool contract and the Workspace
    clauses, for every commit `h_k`:
    1. (origin) every entry `scope'(e) = σ` at its end is an entry of `scope₀`, or was set by a
       commit `h_i`, `i ≤ k`, through a narrowing link `(c̄, σ_p) ⟶ (e, σ)` in it (`NarrowsIn`:
       the narrowing result for `c̄`, a dup across `c̄` allocating `e`) with `σ ⊑ σ_p`; and a
       scope entry is set by at most one commit;
    2. (attenuation) every recorded scope is `⊑` some initial scope;
    3. (credentials) a credential introduced for `attach(σ')` through `c̄` is for `σ'`, with
       `scope(c̄) = σ` in the view and `σ' ⊑ σ`, and `σ'` is `⊑` some initial scope;
    4. (operations) an operation result introduced for a call through `c̄` has `scope(c̄) = σ` in
       the view, `within(o, σ)`, and `σ` is `⊑` some initial scope;
    5. (operation-level attenuation) under scope compatibility, for such an operation there is
       a narrowing chain from an initial entry `(e₀, σ₀)` to `(c̄, σ)`, and `o` is within every
       scope on every narrowing chain ending at `(c̄, σ)`, `σ₀` included.
    "Set once" (the first conjunct) is about the scope record's names; that the setting commit
    is the only commit of the run allocating that channel is freshness of prescribed names under canonical
    names (derived, the theorems of the library). About committed results; invocations are `H_scope`'s. -/
def ScopeAttenuation (W : Workspace E Msg S Key Op Scope Out Cred) : Prop :=
  ∀ (v : C) (h : List (CommittedExecution E C)) sc0, Linked (some v) h → W.scopeRecord v = some sc0 →
    W.Contract h →
    (∀ (i j : Nat), ∀ cmi cmj e σi σj, h[i]? = some cmi → h[j]? = some cmj →
      W.SetsScope cmi e σi → W.SetsScope cmj e σj → i = j) ∧
    ∀ (k : Nat), ∀ cm, h[k]? = some cm →
      (∀ sc', W.finalScopes cm = some sc' → ∀ e σ, sc' e = some σ →
        (sc0 e = some σ ∨
          ∃ (i : Nat), ∃ cmi, i ≤ k ∧ h[i]? = some cmi ∧
            ∃ cb σp, W.NarrowsIn cmi (cb, σp) (e, σ) ∧ W.scopes.le σ σp) ∧
        ∃ e0 σ0, sc0 e0 = some σ0 ∧ W.scopes.le σ σ0) ∧
      (∀ cb κ σ' r, W.Introduces cm cb κ (.attach σ') r →
        ∃ k', r = .credential k' ∧ W.credentialFor k' σ' ∧
          (∃ sc σ, W.viewScopes cm = some sc ∧ sc cb = some σ ∧ W.scopes.le σ' σ) ∧
          ∃ e0 σ0, sc0 e0 = some σ0 ∧ W.scopes.le σ' σ0) ∧
      (∀ cb κ o r, W.Introduces cm cb κ (.op o) r →
        ∃ sc σ, W.viewScopes cm = some sc ∧ sc cb = some σ ∧ W.scopes.within o σ ∧
          ∃ e0 σ0, sc0 e0 = some σ0 ∧ W.scopes.le σ σ0) ∧
      (W.scopes.Compatible → ∀ cb κ o r, W.Introduces cm cb κ (.op o) r →
        ∃ sc σ, W.viewScopes cm = some sc ∧ sc cb = some σ ∧
          (∃ e0 σ0, sc0 e0 = some σ0 ∧ ReflTransGen (W.Narrows h) (e0, σ0) (cb, σ)) ∧
          ∀ e' σ', ReflTransGen (W.Narrows h) (e', σ') (cb, σ) → W.scopes.within o σ')

end History

/-! ## Statements over the Concrete Execution Model runs -/

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {Key Req Res : Type}

/-- Call correspondence, at trace index `t` of a Concrete Execution Model run with canonical names and empty
    initial payloads. Assume
    (what the concrete model already decides) some commit retained at `t` reads, through `c`, a message
    `reply(κ, ok(r))`; (method and principles) every executor `S` with a commit retained at `t` that writes
         a `reply(κ, ·)` through `c̄` has a retained history at `t` satisfying `KeyedGrounded` on `c̄` with
         its own `Acc_S`, `RS_S` (repliers may differ, for example when `c̄` changes owner);
    (common executor contracts) every call with key `κ` written through `c` by a commit retained at `t` is
    `call(κ, q)`. Then some executor `S` has, in its retained history at `t`, a write occurrence of
    `reply(κ, ok(r))` through `c̄` in a commit `h_k`, a read occurrence of `call(κ, q)` through
    `c̄` at or before it, accepted by `Acc_S` on its view, and `RS_S(κ, q, r, h_k)`. -/
def CallCorrespondence (ℓ : C → C → Prop) (M0 : RawState4 U E C) (P : Call.Protocol Msg Key Req Res) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (t : Nat) (c : Endpoint E) (κ : Key) (q : Req) (r : Res)
    (Acc : ExecutorIdentity U → Call.AcceptancePolicy E Msg Req)
    (RS : ExecutorIdentity U → Call.ResultRelation E Msg Key Req Res),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr → t ≤ tr.length →
    (∃ creA, ∃ cm ∈ retainedHistory creA (tr.take t), ∃ (i : Nat), ∃ u v μ,
      cm.steps[i]? = some (LocalStep.read c u v) ∧ 0 < MessageMultiset.count μ v ∧ P.reply μ = some (κ, .ok r)) →
    (∀ cre, ∀ cm ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ out,
      cm.steps[i]? = some (LocalStep.write c.dual u v) → 0 < MessageMultiset.count μ v →
        P.reply μ = some (κ, out) →
          KeyedGrounded P c.dual (Acc cre) (RS cre) (retainedHistory cre (tr.take t))) →
    (∀ cre, ∀ cm ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ q',
      cm.steps[i]? = some (LocalStep.write c u v) → 0 < MessageMultiset.count μ v →
        P.call μ = some (κ, q') → q' = q) →
    ∃ creS, ∃ mo ro, WriteOccurrence (retainedHistory creS (tr.take t)) mo c.dual ∧
      P.reply mo.message = some (κ, .ok r) ∧
      ReadOccurrence (retainedHistory creS (tr.take t)) ro c.dual ∧ P.call ro.message = some (κ, q) ∧
      ro.step.1 ≤ mo.step.1 ∧
      (∃ Λ, viewAt (retainedHistory creS (tr.take t)) ro.step = some Λ ∧ Acc creS Λ c.dual q) ∧
      ∃ cm, (retainedHistory creS (tr.take t))[mo.step.1]? = some cm ∧ RS creS κ q r cm

/-- The journal at trace index `j`: position `k` holds a record writing `μ` through `e`. -/
def WritesAt (M0 : RawState4 U E C) (tr : List (TraceStep W X U E C)) (j k : Nat) (e : Endpoint E)
    (μ : Msg) (rec : Record U E C) : Prop :=
  (stateAt M0 tr j).k.J[k]? = some rec ∧ 0 < MessageMultiset.count μ (pathWrites e rec.steps)

/-- Resumption from committed state item 1 (a), (b) (observable write). A commit at trace index `j` of `a`,
    under a right observed at journal length `observedAt`, reads a message `μ` through `c`; no commit of `a`
    in the journal `J_j` at `j`, and not the reading commit itself, writes `μ` through `c̄`. Then
    (a) some record of another executor at a journal position below `observedAt` writes `μ`
    through `c̄`; (b) the earliest record of `J_j` writing `μ` through `c̄` is below
    `observedAt`: the activation was acquired after it. No occurrence identity: `μ` is a message
    value. -/
def ObservableWrite (ℓ : C → C → Prop) (M0 : RawState4 U E C) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (j : Nat), ∀ st creA w x n lw, ∀ (rgt : Right W X E C) (c : Endpoint E) (μ : Msg),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr →
    tr[j]? = some st → st.label = .commit creA w x n lw → st.pre.right creA = some rgt →
    (∃ (i : Nat), ∃ u v, lw[i]? = some (LocalStep.read c u v) ∧ 0 < MessageMultiset.count μ v) →
    (∀ (i : Nat), ∀ u v, lw[i]? = some (LocalStep.write c.dual u v) → MessageMultiset.count μ v = 0) →
    (∀ (k : Nat), ∀ rec, WritesAt M0 tr j k c.dual μ rec → rec.actorIdentity ≠ creA) →
    (∃ (k : Nat), ∃ rec, k < rgt.observedAt ∧ WritesAt M0 tr j k c.dual μ rec ∧ rec.actorIdentity ≠ creA) ∧
    ∀ (k₂ : Nat), ∀ rec₂, WritesAt M0 tr j k₂ c.dual μ rec₂ →
      (∀ (k' : Nat), ∀ rec', k' < k₂ → ¬ WritesAt M0 tr j k' c.dual μ rec') → k₂ < rgt.observedAt

/-- Resumption from committed state item 1 (c) (call and reply in different activations). Under (a)'s
    hypotheses with `μ = reply(κ, ok(r))`, assume (method and principles) the earliest record of `J_j`
    writing `μ` through `c̄` is by an executor `S ≠ a` whose retained history at `j` satisfies
    `KeyedGrounded` on `c̄` with its own `Acc_S`, `RS_S`; (common executor contracts), (C3′) every record of
    `J_j` writing a call with key `κ` through `c` writes `call(κ, q)` and is by `a`. Then some record of `a`
    at a position below that earliest write `k₂`, and `k₂` below `observedAt`, writes `call(κ, q)` through
    `c`: the call was committed before the activation reading its reply was acquired. -/
def CallReplyBoundary (ℓ : C → C → Prop) (M0 : RawState4 U E C) (P : Call.Protocol Msg Key Req Res) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (j : Nat), ∀ st creA w x n lw, ∀ (rgt : Right W X E C) (c : Endpoint E)
    (μ : Msg) (κ : Key) (r : Res) (q : Req) (Acc : ExecutorIdentity U → Call.AcceptancePolicy E Msg Req)
    (RS : ExecutorIdentity U → Call.ResultRelation E Msg Key Req Res),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr →
    tr[j]? = some st → st.label = .commit creA w x n lw → st.pre.right creA = some rgt →
    P.reply μ = some (κ, .ok r) →
    (∃ (i : Nat), ∃ u v, lw[i]? = some (LocalStep.read c u v) ∧ 0 < MessageMultiset.count μ v) →
    (∀ (i : Nat), ∀ u v, lw[i]? = some (LocalStep.write c.dual u v) → MessageMultiset.count μ v = 0) →
    (∀ (k : Nat), ∀ rec, WritesAt M0 tr j k c.dual μ rec → rec.actorIdentity ≠ creA) →
    (∀ (k₂ : Nat), ∀ rec₂, WritesAt M0 tr j k₂ c.dual μ rec₂ →
      (∀ (k' : Nat), ∀ rec', k' < k₂ → ¬ WritesAt M0 tr j k' c.dual μ rec') →
      KeyedGrounded P c.dual (Acc rec₂.actorIdentity) (RS rec₂.actorIdentity)
        (retainedHistory rec₂.actorIdentity (tr.take j))) →
    (∀ (k : Nat), ∀ rec μc q', WritesAt M0 tr j k c μc rec → P.call μc = some (κ, q') →
      q' = q ∧ rec.actorIdentity = creA) →
    ∃ (k k₂ : Nat), ∃ rec rec₂ μc, k < k₂ ∧ k₂ < rgt.observedAt ∧
      WritesAt M0 tr j k₂ c.dual μ rec₂ ∧
      (∀ (k' : Nat), ∀ rec', k' < k₂ → ¬ WritesAt M0 tr j k' c.dual μ rec') ∧
      WritesAt M0 tr j k c μc rec ∧ rec.actorIdentity = creA ∧ P.call μc = some (κ, q)

end Run

end Entelia.SEL
