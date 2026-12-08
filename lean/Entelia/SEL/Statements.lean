/-
  Entelia-SEL — Statements of the general theorems (`spec/sel.md` SEL12), as propositions.

  Statements only: the proofs come in `SEL/Proofs/` after the statements are approved, and must
  establish these propositions unchanged. Contracts (`Tool.Contract`, `Workspace.Contract`,
  `KeyedGrounded`) are hypotheses; no conclusion is part of a contract.

  * SEL-3 `ToolRecordCorrectness`: over a retained history linked from creation data with an
    empty record (`Linked`, as `retained_linked` gives every retained history).
  * SEL-4 `CallCorrespondence`: over a CEM run, at trace index `t`, with (C1)–(C3) over the
    commits retained at `t` (the journal `J_t`).
  * SEL-6 `ScopeAttenuation`: over a retained history linked from creation data with initial
    scope record `scope₀`; item 5 under scope compatibility.
  * SEL-10 item 1, `ObservableWrite` (parts (a), (b)) and `CallReplyBoundary` (part (c)): over a
    CEM run, for a commit under a right observed at journal length `observedAt`. Payloads are
    multisets: the statements speak of message values written and read (G5's accounting), not
    of which equal write a read consumed. "Acquired after the write" is "the writing record
    is at a journal position below `observedAt`": a restore revokes every right, so the
    journal below `observedAt` is the one observed.

  Derived results (SEL-1, SEL-2, SEL-5, SEL-7, SEL-8, SEL-9, SEL-10 items 2–4) get no
  proposition here: they are applications of Core and CEM statements, recorded in SEL12.
-/

import Entelia.SEL.Tool
import Entelia.SEL.Workspace
import Entelia.Core.Contract.Proofs.Linked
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
    view has no `done` entry for `(c̄, κ)` (T2's notion). -/
def IntroducesResult (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) (q : Req) (r : Res) : Prop :=
  ∃ st st', T.viewState cm = some st ∧ T.finalState cm = some st' ∧ st'.record cb κ = some (.done q r) ∧
    ∀ q' r', st.record cb κ ≠ some (.done q' r')

end Tool

namespace Workspace

variable {S Key Op Scope Out Cred : Type} (W : Workspace E Msg S Key Op Scope Out Cred)

/-- A commit sets the scope entry `scope(e) = σ`: none in its view, `σ` at its end. -/
def SetsScope (cm : CommittedExecution E C) (e : Endpoint E) (σ : Scope) : Prop :=
  ∃ sc sc', W.viewScopes cm = some sc ∧ W.finalScopes cm = some sc' ∧ sc e = none ∧ sc' e = some σ

end Workspace

/-! ## SEL-3 Tool record -/

variable {S Key Req Res : Type}

/-- SEL-3 (Tool record). For a Tool `T` whose retained history `h` is linked from creation data
    `v` with an empty record and satisfies T0–T3, for every end `c̄` and key `κ`:
    1. at most one commit introduces an entry for `(c̄, κ)`, and at most one introduces a result;
    2. from the commit `h_d` introducing `done(q, r)`, every commit that does not end the Tool
       has `done(q, r)` at its end;
    3. every ok-reply `reply(κ, ok(r'))` through `c̄` is in or after a commit introducing
       `done(q, r')` (with item 1: one result, so all replies agree);
    4. for the non-repeatable class, the commit introducing `done(q, r)` is preceded by one
       introducing `intent(q)`, with the same `q`;
    5. if the last commit does not end the Tool, its final record has `intent(q)` for `(c̄, κ)`
       iff some commit introduced `intent(q)` and none introduced a result.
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
          st'.record cb κ = some (.done q r)) ∧
      (∀ mo r', WriteOccurrence h mo cb → T.protocol.reply mo.message = some (κ, .ok r') →
        ∃ (d : Nat), ∃ cmd q, h[d]? = some cmd ∧ T.IntroducesResult cmd cb κ q r' ∧ d ≤ mo.step.1) ∧
      (T.effectClass = .nonRepeatable → ∀ (d : Nat), ∀ cmd q r, h[d]? = some cmd →
        T.IntroducesResult cmd cb κ q r →
        ∃ (i : Nat), ∃ cmi, i < d ∧ h[i]? = some cmi ∧ T.IntroducesEntry cmi cb κ (.intent q)) ∧
      (∀ cm st', h.getLast? = some cm → T.finalState cm = some st' → ∀ q,
        (st'.record cb κ = some (.intent q) ↔
          (∃ (i : Nat), ∃ cmi, h[i]? = some cmi ∧ T.IntroducesEntry cmi cb κ (.intent q)) ∧
          ∀ (i : Nat), ∀ cmi q' r, h[i]? = some cmi → ¬ T.IntroducesResult cmi cb κ q' r))

/-! ## SEL-6 Scope attenuation -/

variable {Op Scope Out Cred : Type}

/-- SEL-6 (scope attenuation). For a Workspace service `W` whose retained history `h` is linked
    from creation data `v` with scope record `scope₀` and satisfies T0–T3 and W0–W3, for every
    commit `h_k`:
    1. (origin) every entry `scope'(e) = σ` at its end is an entry of `scope₀`, or was set by a
       commit `h_i`, `i ≤ k`, that dups across a service end `c̄` with `scope(c̄) = σ_p` in its
       view and `σ ⊑ σ_p`, allocating `e`; and a scope entry is set by at most one commit;
    2. (attenuation) every recorded scope is `⊑` some initial scope;
    3. (credentials) a credential introduced for `attach(σ')` is for `σ'`, and `σ'` is `⊑` some
       initial scope;
    4. (operations) an operation result introduced for a call through `c̄` has `scope(c̄) = σ` in
       the view, `within(o, σ)`, and `σ` is `⊑` some initial scope;
    5. (operation-level attenuation) under scope compatibility, such an operation is within
       some initial scope.
    About committed results; invocations are `H_scope`'s. -/
def ScopeAttenuation (W : Workspace E Msg S Key Op Scope Out Cred) : Prop :=
  ∀ (v : C) (h : List (CommittedExecution E C)) sc0, Linked (some v) h → W.scopeRecord v = some sc0 →
    W.Contract h →
    (∀ (i j : Nat), ∀ cmi cmj e σi σj, h[i]? = some cmi → h[j]? = some cmj →
      W.SetsScope cmi e σi → W.SetsScope cmj e σj → i = j) ∧
    ∀ (k : Nat), ∀ cm, h[k]? = some cm →
      (∀ sc', W.finalScopes cm = some sc' → ∀ e σ, sc' e = some σ →
        (sc0 e = some σ ∨
          ∃ (i : Nat), ∃ cmi, i ≤ k ∧ h[i]? = some cmi ∧ W.SetsScope cmi e σ ∧
            ∃ (j : Nat), ∃ cb f sg, cmi.steps[j]? = some (LocalStep.duplicate cb f sg) ∧ e = ⟨f, sg⟩ ∧
              ∃ sci σp, W.viewScopes cmi = some sci ∧ sci cb = some σp ∧ W.scopes.le σ σp) ∧
        ∃ e0 σ0, sc0 e0 = some σ0 ∧ W.scopes.le σ σ0) ∧
      (∀ cb κ σ' r, W.Introduces cm cb κ (.attach σ') r →
        ∃ k', r = .credential k' ∧ W.credentialFor k' σ' ∧ ∃ e0 σ0, sc0 e0 = some σ0 ∧ W.scopes.le σ' σ0) ∧
      (∀ cb κ o r, W.Introduces cm cb κ (.op o) r →
        ∃ sc σ, W.viewScopes cm = some sc ∧ sc cb = some σ ∧ W.scopes.within o σ ∧
          ∃ e0 σ0, sc0 e0 = some σ0 ∧ W.scopes.le σ σ0) ∧
      (W.scopes.Compatible → ∀ cb κ o r, W.Introduces cm cb κ (.op o) r →
        ∃ e0 σ0, sc0 e0 = some σ0 ∧ W.scopes.within o σ0)

end History

/-! ## Statements over CEM runs -/

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {Key Req Res : Type}

/-- SEL-4 (call correspondence), at trace index `t` of a CEM run with canonical names and empty
    initial payloads. Assume
    (C1) some commit retained at `t` reads, through `c`, a message `reply(κ, ok(r))`;
    (C2) every commit retained at `t` that writes a `reply(κ, ·)` through `c̄` is of `S`, and the
         retained history of `S` at `t` satisfies `KeyedGrounded` on `c̄` with `Acc`, `RS`;
    (C3) every call with key `κ` written through `c` by a commit retained at `t` is `call(κ, q)`.
    Then the retained history of `S` at `t` has a write occurrence of `reply(κ, ok(r))` through
    `c̄` in a commit `h_k`, a read occurrence of `call(κ, q)` through `c̄` at or before it, accepted
    by `Acc` on its view, and `RS(κ, q, r, h_k)`. -/
def CallCorrespondence (ℓ : C → C → Prop) (M0 : RawState4 U E C) (P : Call.Protocol Msg Key Req Res) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (t : Nat) (c : Endpoint E) (κ : Key) (q : Req) (r : Res)
    (creS : ExecutorIdentity U) (Acc : Call.AcceptancePolicy E Msg Req) (RS : Call.ResultRelation E Msg Key Req Res),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr → t ≤ tr.length →
    (∃ creA, ∃ cm ∈ retainedHistory creA (tr.take t), ∃ (i : Nat), ∃ u v μ,
      cm.steps[i]? = some (LocalStep.read c u v) ∧ 0 < MessageMultiset.count μ v ∧ P.reply μ = some (κ, .ok r)) →
    (∀ cre, ∀ cm ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ out,
      cm.steps[i]? = some (LocalStep.write c.dual u v) → 0 < MessageMultiset.count μ v →
        P.reply μ = some (κ, out) → cre = creS) →
    KeyedGrounded P c.dual Acc RS (retainedHistory creS (tr.take t)) →
    (∀ cre, ∀ cm ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ q',
      cm.steps[i]? = some (LocalStep.write c u v) → 0 < MessageMultiset.count μ v →
        P.call μ = some (κ, q') → q' = q) →
    ∃ mo ro, WriteOccurrence (retainedHistory creS (tr.take t)) mo c.dual ∧
      P.reply mo.message = some (κ, .ok r) ∧
      ReadOccurrence (retainedHistory creS (tr.take t)) ro c.dual ∧ P.call ro.message = some (κ, q) ∧
      ro.step.1 ≤ mo.step.1 ∧
      (∃ Λ, viewAt (retainedHistory creS (tr.take t)) ro.step = some Λ ∧ Acc Λ c.dual q) ∧
      ∃ cm, (retainedHistory creS (tr.take t))[mo.step.1]? = some cm ∧ RS κ q r cm

/-- SEL-10 item 1 (a), (b) (observable write). A commit at trace index `j` of `a`, under a right
    observed at journal length `observedAt`, that reads a message `μ` through `c`, where neither
    that commit nor any record of `a` in the journal at `j` writes `μ` through `c̄`: some record
    of another executor at a journal position below `observedAt` writes `μ` through `c̄`. Hence
    the earliest record writing `μ` through `c̄` is below `observedAt`: the activation was
    acquired after it. No occurrence identity: `μ` is a message value. -/
def ObservableWrite (ℓ : C → C → Prop) (M0 : RawState4 U E C) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (j : Nat), ∀ st creA w x n lw, ∀ (rgt : Right W X E C) (c : Endpoint E) (μ : Msg),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr →
    tr[j]? = some st → st.label = .commit creA w x n lw → st.pre.right creA = some rgt →
    (∃ (i : Nat), ∃ u v, lw[i]? = some (LocalStep.read c u v) ∧ 0 < MessageMultiset.count μ v) →
    (∀ (i : Nat), ∀ u v, lw[i]? = some (LocalStep.write c.dual u v) → MessageMultiset.count μ v = 0) →
    (∀ (k : Nat), ∀ rec, (stateAt M0 tr j).k.J[k]? = some rec → rec.actorIdentity = creA →
      MessageMultiset.count μ (pathWrites c.dual rec.steps) = 0) →
    ∃ (k : Nat), ∃ rec, k < rgt.observedAt ∧ (stateAt M0 tr j).k.J[k]? = some rec ∧
      rec.actorIdentity ≠ creA ∧ 0 < MessageMultiset.count μ (pathWrites c.dual rec.steps)

/-- SEL-10 item 1 (c) (call and reply in different activations). A commit at trace index `j` of
    `a`, under a right observed at journal length `observedAt`, reads `reply(κ, ok(r))` through
    `c`. Assume, over the commits retained at `j + 1`: (C2) every write of a `reply(κ, ·)`
    through `c̄` is by `S ≠ a`, whose retained history satisfies `KeyedGrounded` on `c̄`; (C3),
    (C3′) every call with key `κ` written through `c` is `call(κ, q)` and written by `a`. Then a
    record of `a` below `observedAt` writes `call(κ, q)` through `c`: the call was committed
    before the activation that reads the reply was acquired. -/
def CallReplyBoundary (ℓ : C → C → Prop) (M0 : RawState4 U E C) (P : Call.Protocol Msg Key Req Res) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (j : Nat), ∀ st creA w x n lw, ∀ (rgt : Right W X E C) (c : Endpoint E)
    (κ : Key) (r : Res) (q : Req) (creS : ExecutorIdentity U) (Acc : Call.AcceptancePolicy E Msg Req)
    (RS : Call.ResultRelation E Msg Key Req Res),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr →
    tr[j]? = some st → st.label = .commit creA w x n lw → st.pre.right creA = some rgt →
    (∃ (i : Nat), ∃ u v μ, lw[i]? = some (LocalStep.read c u v) ∧ 0 < MessageMultiset.count μ v ∧
      P.reply μ = some (κ, .ok r)) →
    creS ≠ creA →
    (∀ cre, ∀ cm ∈ retainedHistory cre (tr.take (j + 1)), ∀ (i : Nat), ∀ u v μ out,
      cm.steps[i]? = some (LocalStep.write c.dual u v) → 0 < MessageMultiset.count μ v →
        P.reply μ = some (κ, out) → cre = creS) →
    KeyedGrounded P c.dual Acc RS (retainedHistory creS (tr.take (j + 1))) →
    (∀ cre, ∀ cm ∈ retainedHistory cre (tr.take (j + 1)), ∀ (i : Nat), ∀ u v μ q',
      cm.steps[i]? = some (LocalStep.write c u v) → 0 < MessageMultiset.count μ v →
        P.call μ = some (κ, q') → q' = q ∧ cre = creA) →
    ∃ (k : Nat), ∃ rec μc, k < rgt.observedAt ∧ (stateAt M0 tr j).k.J[k]? = some rec ∧
      rec.actorIdentity = creA ∧ P.call μc = some (κ, q) ∧ 0 < MessageMultiset.count μc (pathWrites c rec.steps)

end Run

end Entelia.SEL
