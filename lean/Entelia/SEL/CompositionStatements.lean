/-
  Entelia-SEL — Statements of the composition theorems
  (`spec/sel.md`: the theorems of the library), as propositions.

  Statements only: the proofs, in `SEL/Proofs/`, establish these
  propositions unchanged. Contracts are hypotheses; no conclusion is part of a contract.

  * admin authority provenance `AdminAuthorityProvenance`, ingress record correctness
    `IngressRecordCorrectness`: over a retained history linked from creation data (`Linked`, as
    `retained_linked` gives every retained history).
  * member record soundness `MemberRecordGrounding`, migration correctness `MigrationTransfer` and
    `AttachGrounding`, conditional delivery `ConditionalDelivery`, response correctness
    `InteractionCorrectness` ((a), (b) at the service, (c)), `DelegatedResponseGrounding` and
    `DelegatedResponseAuthorized` ((b) delegated), conditional capability flow `CapabilityFlow`: over a
    Concrete Execution Model run.
  * `ObservedFactHeld`: what an executor records from messages it read held where it was written.

  Parent and environment use Core's endpoint-based environment relation: `RegistryRefAt` reads
  RegistryRef from the executor's data in a state, `ParentAt` is the structural relation
  (RegistryRef `Endpoint(d)`, `d` owned by the executor, `d̄` by the parent; undefined for
  `Self`, where Core's `reg` is the registry itself; no registry role, which the composition
  results that need it assume), `EnvKept` is environment statements's retention named for SEL.

  Derived results get no proposition here (the theorems of the library): authorized Session provisioning,
  authorized answers (from the Session Provider's and User executor's contracts with provisioned child/V-2),
  resolution correctness (call correspondence with the upstream registry as replier and `ResolveResult` as
  its result relation, with `ForwardRule` for the forwards; the derivation is recorded in the theorems of
  the library), Auth answer soundness and description soundness (call correspondence), Agent purity
  (external input is nondeterminism, external input and boundaries, and is not visible in a committed
  execution: purity and `H_pure` are hypotheses). Acyclic parent links is optional and not stated.
-/

import Entelia.SEL.Session
import Entelia.SEL.Statements
import Entelia.SEL.UserInteraction

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

/-! ## Statements on histories -/

section History

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- Admin authority provenance. For a standard registry whose retained history `h` is linked
    from creation data `v` and satisfies `AdminAdded`: every admin end at the end of a commit
    `h_k` is an initial admin end (of `v`) or was added by `grantAdmin` in a commit `h_i`,
    `i ≤ k` (read through an admin end of its view, the registry's end of a dup across it). -/
def AdminAuthorityProvenance {N K Key Req : Type} (R : StandardRegistry N K E Msg Key Req) : Prop :=
  ∀ (v : C) (h : List (CommittedExecution E C)), Linked (some v) h → R.AdminAdded h →
    ∀ (k : Nat), ∀ cm Λ' e, h[k]? = some cm → commitFinalView cm = some Λ' → R.admin Λ'.data e →
      R.admin v e ∨ ∃ (i : Nat), ∃ cmi, i ≤ k ∧ h[i]? = some cmi ∧ R.GrantsAdmin cmi e

/-- Ingress record correctness (keyed ingress). For a User executor whose retained history `h` is linked from
    creation data `v` with an empty ingress record and satisfies the ingress record clauses, for every key
    `κ`:
    (i) after a commit ending with `accepted(m)`, every later commit ends with `accepted(m)`,
        `dispatched(m, ·)`, or no entry with `κ` retired; after one ending with
        `dispatched(m, r)`, every later one keeps it or ends with no entry and `κ` retired: an
        accepted input is never dropped unretired;
    (ii) at most one dispatch message occurrence for `κ` in the whole history (one logical
         dispatch, not only one commit);
    (iii) the dispatch is for an input `m` authorized for the principal of the view of the
          commit that introduced it (an earlier commit, or the dispatching commit itself when it
          admits the input), carries `m`'s action, and is written through the route recorded for
          `m`'s target. -/
def IngressRecordCorrectness {K Usr Cl Q Key Inp Rcpt Act Tgt : Type}
    (U : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt) : Prop :=
  ∀ (v : C) (h : List (CommittedExecution E C)), Linked (some v) h → U.RecordEmpty v → U.Contract h →
    ∀ κ,
      (∀ (i : Nat), ∀ cmi Λi m, h[i]? = some cmi → commitFinalView cmi = some Λi →
        U.record Λi.data κ = some (.accepted m) →
        ∀ (k : Nat), ∀ cm Λ', i ≤ k → h[k]? = some cm → commitFinalView cm = some Λ' →
          U.record Λ'.data κ = some (.accepted m) ∨ (∃ r, U.record Λ'.data κ = some (.dispatched m r)) ∨
            (U.record Λ'.data κ = none ∧ U.retired Λ'.data κ)) ∧
      (∀ (i : Nat), ∀ cmi Λi m r, h[i]? = some cmi → commitFinalView cmi = some Λi →
        U.record Λi.data κ = some (.dispatched m r) →
        ∀ (k : Nat), ∀ cm Λ', i ≤ k → h[k]? = some cm → commitFinalView cm = some Λ' →
          U.record Λ'.data κ = some (.dispatched m r) ∨ (U.record Λ'.data κ = none ∧ U.retired Λ'.data κ)) ∧
      (∀ (i j : Nat), ∀ cmi cmj moi moj p p' a a', h[i]? = some cmi → h[j]? = some cmj →
        U.DispatchIn cmi κ moi p a → U.DispatchIn cmj κ moj p' a' → i = j ∧ moi = moj) ∧
      (∀ (j : Nat), ∀ cmj mo p a, h[j]? = some cmj → U.DispatchIn cmj κ mo p a →
        ∃ m, a = U.action m ∧ U.route cmj.view.data (U.target m) p ∧
          ∃ (i : Nat), ∃ cmi Λi e, i ≤ j ∧ h[i]? = some cmi ∧ commitFinalView cmi = some Λi ∧
            U.record cmi.view.data κ = none ∧ U.record Λi.data κ = some e ∧ e.input = m ∧
            ∃ u₀, U.principal cmi.view.data = some u₀ ∧
              BoundAuthorized U.authorization U.cred U.dec u₀ (U.delegations cmi.view.data) m)

namespace UserInteractionService

variable {S Key Qn Usr Ans Inp K Cl Q : Type} (UI : UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q)

/-- A commit asks `q` under `ι`: it introduces the call's intent, recorded under `ι`, and
    allocates `ι`. -/
def Asks (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) (ι : E) (q : Qn) : Prop :=
  UI.tool.IntroducesEntry cm cb κ (.intent q) ∧ UI.RecordedAs cm cb κ ι ∧ CommittedExecution.Allocates cm ι

/-- A commit resolves `ι` with `(u, r)`: it introduces the result of the call recorded under `ι`,
    with responder `u`. -/
def Resolves (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) (ι : E) (q : Qn) (u : Usr) (r : Ans) : Prop :=
  UI.tool.IntroducesResult cm cb κ q r ∧ UI.RecordedAs cm cb κ ι ∧
    ∃ st', UI.tool.finalState cm = some st' ∧ UI.responder st'.state cb κ = some u

end UserInteractionService

/-! ### Observation through another executor -/

/-- The writer's side of an observation: a message that tells `f` to a reader of `p`
    (`announce p μ = some f`) is written through `p̄` only in a commit where `f` holds. -/
def Announced {F : Type} (announce : Endpoint E → Msg → Option F) (Holds : CommittedExecution E C → F → Prop)
    (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ p μ f, announce p μ = some f → WritesMessage cm p.dual μ → Holds cm f

/-- The reader's side of an observation: a fact in the data at the end of a commit was in its view
    or is told by a message that commit reads. -/
def Observed {F : Type} (announce : Endpoint E → Msg → Option F) (record : C → F → Prop)
    (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' → ∀ f, record Λ'.data f →
    record cm.view.data f ∨ ∃ p μ, ReadsMessage cm p μ ∧ announce p μ = some f

end History

/-! ## Statements over the Concrete Execution Model runs -/

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- Executor `cre` has data `d` at trace index `j`. -/
def DataAt (M0 : RawState4 U E C) (tr : List (TraceStep W X U E C)) (j : Nat) (cre : ExecutorIdentity U) (d : C) : Prop :=
  ∃ b, (identities M0 (stateAt M0 tr j).k.J).executor b = some cre ∧ (stateAt M0 tr j).k.M.2.lookup b = some d

/-- Executor `cre`'s RegistryRef at trace index `j`, read by `ρE`, is `ref`. -/
def RegistryRefAt (M0 : RawState4 U E C) (ρE : EnvironmentInterpretation E C) (tr : List (TraceStep W X U E C))
    (j : Nat) (cre : ExecutorIdentity U) (ref : RegistryRef E) : Prop :=
  ∃ d, DataAt M0 tr j cre d ∧ ρE.registryRef d = some ref

/-- Parent and membership `parent_j(a) = r` through `d` (the structural, endpoint-based environment relation):
    `a`'s RegistryRef is `Endpoint(d)`, `a` owns `d` and `r` owns `d̄`. -/
def ParentAt (M0 : RawState4 U E C) (ρE : EnvironmentInterpretation E C) (tr : List (TraceStep W X U E C))
    (j : Nat) (a r : ExecutorIdentity U) (d : Endpoint E) : Prop :=
  RegistryRefAt M0 ρE tr j a (.endpoint d) ∧ OwnerIs M0 (stateAt M0 tr j) a d ∧ OwnerIs M0 (stateAt M0 tr j) r d.dual

/-- Parent and membership `EnvKept(a, d, [j₁, j₂])` (environment statements's retention): `a`'s RegistryRef
    is `Endpoint(d)` and `a` owns `d` at every trace index from `j₁` to `j₂`. -/
def EnvKept (M0 : RawState4 U E C) (ρE : EnvironmentInterpretation E C) (tr : List (TraceStep W X U E C))
    (a : ExecutorIdentity U) (d : Endpoint E) (j₁ j₂ : Nat) : Prop :=
  ∀ j, j₁ ≤ j → j ≤ j₂ → RegistryRefAt M0 ρE tr j a (.endpoint d) ∧ OwnerIs M0 (stateAt M0 tr j) a d

variable {N K Key Req : Type}

/-- Member record soundness (member record grounding), at trace index `j` of a Concrete Execution Model run
    with canonical names and empty initial payloads. Let the standard registry `r` have a retained history
    at `j` linked from data with no member records and satisfying `MemberRecord`, whose last commit ends with
    the member record `e`. Then the record was added by an Attach (migration correctness), or some executor
    `w` has a retained commit writing a `member` notice through `ē`, and if `w` keeps to the member
    side (`MemberNotices`, with its own environment interpretation `ρM`), keeps its environment
    `Endpoint(ē)` from that commit to `j`, and `r` keeps `e` over the same interval, then
    `parent_j(w) = r`. -/
def MemberRecordGrounding (ℓ : C → C → Prop) (M0 : RawState4 U E C) (ρM : EnvironmentInterpretation E C)
    (R : StandardRegistry N K E Msg Key Req) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (j : Nat) (creR : ExecutorIdentity U) (cm : CommittedExecution E C)
    (Λ' : LocalView E C) (e : Endpoint E),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr → j ≤ tr.length →
    (∃ v, Linked (some v) (retainedHistory creR (tr.take j)) ∧ ∀ e', ¬ R.members v e') →
    R.MemberRecord (retainedHistory creR (tr.take j)) →
    (retainedHistory creR (tr.take j)).getLast? = some cm → commitFinalView cm = some Λ' → R.members Λ'.data e →
    (∃ cmr ∈ retainedHistory creR (tr.take j), R.Attaches cmr e) ∨
    ∃ creW, ∃ cmw ∈ retainedHistory creW (tr.take j), ∃ μ, R.notice μ = some .member ∧ WritesMessage cmw e.dual μ ∧
      (StandardRegistry.MemberNotices ρM R.notice (retainedHistory creW (tr.take j)) →
        EnvKept M0 ρM tr creW e.dual (cmw.traceIndex + 1) j →
        HoldsDuring M0 tr creR e (cmw.traceIndex + 1) j →
        ParentAt M0 ρM tr j creW creR e.dual)

/-- Migration correctness (a) (member migration: the transfer). A commit of `R₁` at trace index `j` transfers
    `e` over `q`, and no later step of it moves `e`; `R₂ ≠ R₁` owns `q̄` and `a ≠ R₁` owns `ē`
    before the commit. Then after the commit `R₂` owns `e`; every endpoint owned before by an
    executor other than `R₁` keeps its owner (in particular `a` keeps `ē`); and if `a`'s
    RegistryRef is then `Endpoint(ē)`, `parent(a) = R₂`. Other ownership changes among `R₁`'s own
    endpoints in the same commit are not constrained. -/
def MigrationTransfer (ℓ : C → C → Prop) (M0 : RawState4 U E C) (ρM : EnvironmentInterpretation E C) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (j : Nat) (creR1 creR2 creA : ExecutorIdentity U) (Λ : LocalView E C)
    (lw : List (LocalStep E C)) (i : Nat) (e q : Endpoint E),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr →
    CommitsAt tr j creR1 Λ lw → lw[i]? = some (LocalStep.transfer e q) → NoMoveAfter lw i [e] →
    OwnerIs M0 (stateAt M0 tr j) creR2 q.dual → creR2 ≠ creR1 →
    OwnerIs M0 (stateAt M0 tr j) creA e.dual → creA ≠ creR1 →
    OwnerIs M0 (stateAt M0 tr (j + 1)) creR2 e ∧
    (∀ p c, OwnerIs M0 (stateAt M0 tr j) c p → c ≠ creR1 → OwnerIs M0 (stateAt M0 tr (j + 1)) c p) ∧
    (RegistryRefAt M0 ρM tr (j + 1) creA (.endpoint e.dual) → ParentAt M0 ρM tr (j + 1) creA creR2 e.dual)

/-- Migration correctness (d) (member migration: the Attach is grounded in the consented migration). Let a
    retained commit of `R₂` at `j` Attach `e`: it reads `moved(μ, e)` through `q̄` for a consent
    `(μ, e, q̄)` of its view. If every executor with a retained commit writing a `moved` message
    has `MovedInDetach` on its retained history, and `R₂` itself wrote no such `moved` message
    through `q` (source and recipient are distinct executors: message provenance alone does not exclude a
    write and a read of one occurrence inside one commit of an executor holding both ends), then a
    strictly earlier retained commit of some executor `S` is the Detach + Transfer of exactly
    that migration: it transfers `e` over `q`, has `(e, q)` offered under `μ` in its view, and
    `S` read `consent(μ, e)` through `q` in it or before (so, by migration correctness (a), `e` went to the
    owner of `q̄`). -/
def AttachGrounding (ℓ : C → C → Prop) (M0 : RawState4 U E C) (R : StandardRegistry N K E Msg Key Req) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (j : Nat) (creR2 : ExecutorIdentity U) (cm : CommittedExecution E C)
    (e : Endpoint E),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr → j ≤ tr.length →
    cm ∈ retainedHistory creR2 (tr.take j) →
    (∀ creS, ∀ cms ∈ retainedHistory creS (tr.take j), ∀ p μm μ e', R.migration μm = some (.moved μ e') →
      WritesMessage cms p μm → R.MovedInDetach (retainedHistory creS (tr.take j))) →
    ∀ μ qb μm, R.consented cm.view.data μ = some (e, qb) → R.migration μm = some (.moved μ e) →
      ReadsMessage cm qb μm → (∀ cm' ∈ retainedHistory creR2 (tr.take j), ¬ WritesMessage cm' qb.dual μm) →
      ∃ creS, ∃ (k : Nat), ∃ cms, (retainedHistory creS (tr.take j))[k]? = some cms ∧
        cms.traceIndex < cm.traceIndex ∧
        (∃ (i : Nat), cms.steps[i]? = some (LocalStep.transfer e qb.dual)) ∧
        R.offered cms.view.data μ = some (e, qb.dual) ∧
        ∃ ro, ReadOccurrence (retainedHistory creS (tr.take j)) ro qb.dual ∧
          R.migration ro.message = some (.consent μ e) ∧ ro.step.1 ≤ k

/-- Response correctness (b), delegated responses. Let a retained commit of a User Interaction executor at `j`
    read a response message `(ι, u, r)` through `p`. If every executor with a retained commit
    writing a response message has `ResponsesAuthorized` on its retained history (a User
    executor, with the service's decision `respond`), and the User Interaction executor itself
    wrote no such message through `p̄` (distinct source and recipient, as in migration correctness (d)),
    then a strictly earlier retained commit wrote that message through `p̄`, for an input of the
    writer's record that submitted `(ι, r)`, decides `respond ι`, and whose credential verifies
    to `u`, allowed `respond ι`. -/
def DelegatedResponseGrounding {K Usr Cl Q Key Inp Rcpt Act Tgt Ans : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C)
    (Ux : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt) (response : Msg → Option (E × Usr × Ans))
    (responseOf : Inp → Option (E × Ans)) (respond : E → Q) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (j : Nat) (creI : ExecutorIdentity U) (cm : CommittedExecution E C)
    (p : Endpoint E) (μ : Msg) (ι : E) (u : Usr) (r : Ans),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr → j ≤ tr.length →
    cm ∈ retainedHistory creI (tr.take j) → response μ = some (ι, u, r) → ReadsMessage cm p μ →
    (∀ creS, ∀ cms ∈ retainedHistory creS (tr.take j), ∀ p' μ' ι' u' r', response μ' = some (ι', u', r') →
      WritesMessage cms p' μ' → Ux.ResponsesAuthorized response responseOf respond (retainedHistory creS (tr.take j))) →
    (∀ cm' ∈ retainedHistory creI (tr.take j), ¬ WritesMessage cm' p.dual μ) →
    ∃ creS, ∃ cms ∈ retainedHistory creS (tr.take j), cms.traceIndex < cm.traceIndex ∧ WritesMessage cms p.dual μ ∧
      ∃ κ e, (Ux.record cms.view.data κ = some e ∨
          ∃ Λ', commitFinalView cms = some Λ' ∧ Ux.record Λ'.data κ = some e) ∧
        responseOf e.input = some (ι, r) ∧ Ux.dec e.input = respond ι ∧
        ∃ c, Ux.authorization.auth (Ux.cred e.input) = some (u, c) ∧ Ux.authorization.allow u c (respond ι)

/-- Response correctness (b): who admitted a delegated response `(ι, u, r)` that `creI` read in commit `cm`
    as the message `μ` through `p`, when, and for whom. A User executor `creU`, other than the reader,
    * has a commit `cms`, strictly before the read, that wrote `μ` through `p̄`, and owned `p̄`
      there: an executor that owns `p̄` at that commit, as a session's User executor does while
      it keeps the end it was given, is `creU`;
    * has an admission commit `cma`, at or before `cms`, that recorded an input under a key not
      recorded in its view;
    * that input submitted `(ι, r)`, decides `respond ι` and has a credential verifying to `u`,
      allowed that decision, and `u` is the principal `u₀` of the creation data of `creU` or
      held, in the view of `cma`, a delegation for `respond ι`. -/
def ResponseProvenance {K Usr Cl Q Key Inp Rcpt Act Tgt Ans : Type} (M0 : RawState4 U E C)
    (Ux : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt) (responseOf : Inp → Option (E × Ans)) (respond : E → Q)
    (tr : List (TraceStep W X U E C)) (j : Nat) (creI : ExecutorIdentity U) (cm : CommittedExecution E C)
    (p : Endpoint E) (μ : Msg) (ι : E) (u : Usr) (r : Ans) : Prop :=
  ∃ creU, creU ≠ creI ∧ ∃ cms ∈ retainedHistory creU (tr.take j), cms.traceIndex < cm.traceIndex ∧
    WritesMessage cms p.dual μ ∧
    (∀ creO, OwnerIs M0 (stateAt M0 tr cms.traceIndex) creO p.dual → creO = creU) ∧
    ∃ cma ∈ retainedHistory creU (tr.take j), cma.traceIndex ≤ cms.traceIndex ∧
      ∃ κ e Λa, Ux.record cma.view.data κ = none ∧ commitFinalView cma = some Λa ∧ Ux.record Λa.data κ = some e ∧
        responseOf e.input = some (ι, r) ∧ Ux.dec e.input = respond ι ∧
        (∃ c, Ux.authorization.auth (Ux.cred e.input) = some (u, c) ∧ Ux.authorization.allow u c (respond ι)) ∧
        ∃ v u₀, Linked (some v) (retainedHistory creU (tr.take j)) ∧ Ux.principal v = some u₀ ∧
          (u = u₀ ∨ Ux.delegations cma.view.data u (respond ι))

/-- Every executor with a retained commit at `j` that writes a response message is a User
    executor: its retained history satisfies `ResponsesAuthorized` and the User Executor contract, and is
    linked from creation data with an empty record. -/
def RespondersConform {K Usr Cl Q Key Inp Rcpt Act Tgt Ans : Type}
    (Ux : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt) (response : Msg → Option (E × Usr × Ans))
    (responseOf : Inp → Option (E × Ans)) (respond : E → Q) (tr : List (TraceStep W X U E C)) (j : Nat) : Prop :=
  ∀ creS, ∀ cms ∈ retainedHistory creS (tr.take j), ∀ p' μ' ι' u' r', response μ' = some (ι', u', r') →
    WritesMessage cms p' μ' →
      Ux.ResponsesAuthorized response responseOf respond (retainedHistory creS (tr.take j)) ∧
      Ux.Contract (retainedHistory creS (tr.take j)) ∧
      ∃ v, Linked (some v) (retainedHistory creS (tr.take j)) ∧ Ux.RecordEmpty v

/-- Response correctness (b), delegated responses, authorization: under the hypotheses of
    `DelegatedResponseGrounding`, with the writers of response messages User executors
    (`RespondersConform`), a response message read has `ResponseProvenance`. -/
def DelegatedResponseAuthorized {K Usr Cl Q Key Inp Rcpt Act Tgt Ans : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C)
    (Ux : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt) (response : Msg → Option (E × Usr × Ans))
    (responseOf : Inp → Option (E × Ans)) (respond : E → Q) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (j : Nat) (creI : ExecutorIdentity U) (cm : CommittedExecution E C)
    (p : Endpoint E) (μ : Msg) (ι : E) (u : Usr) (r : Ans),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr → j ≤ tr.length →
    cm ∈ retainedHistory creI (tr.take j) → response μ = some (ι, u, r) → ReadsMessage cm p μ →
    RespondersConform Ux response responseOf respond tr j →
    (∀ cm' ∈ retainedHistory creI (tr.take j), ¬ WritesMessage cm' p.dual μ) →
    ResponseProvenance M0 Ux responseOf respond tr j creI cm p μ ι u r

/-- Response correctness (a), (b) at the service, (c), over the whole retained history of a User Interaction
    service at trace index `t`, from creation data with an empty record. For a commit `h_d` that
    resolves `ι` for `(c̄, κ)` with `(u, r)`:
    (a) an earlier commit asked the same question under `ι` and allocated `ι`;
    (b) the question lets `u` answer, and the commit admits the response `(ι, u, r)`;
    (c) `h_d` is the only commit that resolves `ι`, or the call `(c̄, κ)`, and it does so once.
    Nothing is assumed about what is still recorded: (c) holds after record retention removed the entry with
    its identity, so a removed identity is never asked or resolved again. -/
def InteractionCorrectness {S Key Qn Usr Ans Inp K Cl Q : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C)
    (UI : UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (t : Nat) (cre : ExecutorIdentity U) (v : C),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr → t ≤ tr.length →
    Linked (some v) (retainedHistory cre (tr.take t)) →
    (∃ st0, UI.tool.decode v = some st0 ∧ Tool.RecordEmpty st0) → UI.Contract (retainedHistory cre (tr.take t)) →
    ∀ (d : Nat) cd cb κ ι q u r, (retainedHistory cre (tr.take t))[d]? = some cd → UI.Resolves cd cb κ ι q u r →
      (∃ (i : Nat), ∃ ci, i < d ∧ (retainedHistory cre (tr.take t))[i]? = some ci ∧ UI.Asks ci cb κ ι q) ∧
      (UI.mayRespond q u ∧ ∃ st', UI.tool.finalState cd = some st' ∧ UI.Admits cd st'.state cb κ ι u r) ∧
      ∀ (d' : Nat) cd' cb' κ' ι' q' u' r', (retainedHistory cre (tr.take t))[d']? = some cd' →
        UI.Resolves cd' cb' κ' ι' q' u' r' → (ι' = ι ∨ (cb' = cb ∧ κ' = κ)) →
        d' = d ∧ cb' = cb ∧ κ' = κ ∧ ι' = ι ∧ q' = q ∧ u' = u ∧ r' = r

/-- Observation through another executor. Let a retained history of the observer `cre` at trace
    index `t` be linked from data with no recorded fact, record facts only as told (`Observed`),
    and contain no write of a telling message by the observer itself; let every executor write
    telling messages only where what they tell holds (`Announced`). Then a fact `f` in the
    observer's data at the end of a commit `h_k` was told by a message `μ` that some commit
    `cmr` of the observer, at or before `h_k`, read through `p`, and that a strictly earlier
    commit `cw` of another executor `creW`, where `f` held, wrote through `p̄`.

    This is about the history: `f` held at `cw`. It says neither that `f` still holds nor that
    `creW` still records it, and it stays true when `creW` removes it. -/
def ObservedFactHeld {F : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C) (announce : Endpoint E → Msg → Option F)
    (record : C → F → Prop) (Holds : CommittedExecution E C → F → Prop) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (t : Nat) (cre : ExecutorIdentity U) (v : C),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr → t ≤ tr.length →
    Linked (some v) (retainedHistory cre (tr.take t)) → (∀ f, ¬ record v f) →
    Observed announce record (retainedHistory cre (tr.take t)) →
    (∀ cm ∈ retainedHistory cre (tr.take t), ∀ p μ f, announce p μ = some f → ¬ WritesMessage cm p.dual μ) →
    (∀ creW, Announced announce Holds (retainedHistory creW (tr.take t))) →
    ∀ (k : Nat) cm Λ' f, (retainedHistory cre (tr.take t))[k]? = some cm → commitFinalView cm = some Λ' →
      record Λ'.data f →
      ∃ (i : Nat), ∃ cmr p μ, i ≤ k ∧ (retainedHistory cre (tr.take t))[i]? = some cmr ∧ ReadsMessage cmr p μ ∧
        announce p μ = some f ∧
        ∃ creW, creW ≠ cre ∧ ∃ cw ∈ retainedHistory creW (tr.take t), cw.traceIndex < cmr.traceIndex ∧
          WritesMessage cw p.dual μ ∧ Holds cw f

/-- Conditional delivery (delivery, conditional on a read). A commit at `j` writes `μ` through `p`; `b` owns
    `p̄` from `j` to `j₂`; a commit at `j₂ > j` reads a payload containing `μ` through `p̄`. Then
    that commit is `b`'s. Neither that a read happens nor delivery without retention is
    claimed. Local steps name actual endpoints under CanonicalNames (canonical names), as in every other
    statement over runs. -/
def ConditionalDelivery (ℓ : C → C → Prop) (M0 : RawState4 U E C) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (j j₂ : Nat) (creA creB creR : ExecutorIdentity U)
    (Λ Λ₂ : LocalView E C) (lw lw₂ : List (LocalStep E C)) (p : Endpoint E) (μ : Msg),
    RunHypotheses ℓ M0 tr → CanonicalNamesAll tr → j < j₂ →
    CommitsAt tr j creA Λ lw →
    (∃ (i : Nat), ∃ d v, lw[i]? = some (LocalStep.write p d v) ∧ 0 < MessageMultiset.count μ v) →
    HoldsDuring M0 tr creB p.dual j j₂ →
    CommitsAt tr j₂ creR Λ₂ lw₂ →
    (∃ (i : Nat), ∃ u v, lw₂[i]? = some (LocalStep.read p.dual u v) ∧ 0 < MessageMultiset.count μ v) →
    creR = creB

/-- Conditional capability flow. Over a run from an initial state with initial names
    (the Concrete Execution Model's `InitialNames`, the condition of freshness of prescribed names's freshness: an allocated name is
    never an initial one), on a segment from `t₀`, with protected channels `K_j` and permitted holders `H_j`
    (monotone families over the segment) such that:
    * every channel of `K_{t₀}` exists at `t₀`, and every end of it is owned by an `H`-executor;
    * a channel enters `K` only when allocated at that step (stated constructively: a channel of
      `K_{j+1}` is in `K_j` or allocated at step `j`): by a dup across an end of a channel
      of `K_{j+1}` (so chains of dups inside one commit are covered) or by a spawn of an
      `H`-executor; every dup across an end of a `K_{j+1}` channel in the commit is in `K_{j+1}`;
      every owner of an end of a protected spawn channel is in `H`;
    * an executor enters `H` only as the executor created by a spawn step of a commit of an
      `H`-executor (its creation identity `allocated(η, i, n)` from that record and step);
    * every transfer of an end of a `K_{j+1}` channel leaves it with an `H`-executor;
    * every restore in the segment keeps the journal at `t₀`.
    Then at every trace index of the segment every end of a `K`-channel is owned by an
    `H`-executor. The guarantee is about states at trace indices (commit boundaries and the
    states between transitions, restores included); nothing is claimed about intermediate
    states inside a commit's path. `K` and `H` are monotone, so after a restore they may still
    name channels and executors the restore removed; the claim is about the live endpoints
    of the restored state. A conditional statement about capability flow: it does not show
    that a registry's policy achieves confinement, and claims no isolation or secrecy. -/
def CapabilityFlow (ℓ : C → C → Prop) (M0 : RawState4 U E C) : Prop :=
  ∀ (tr : List (TraceStep W X U E C)) (t₀ : Nat) (Kp : Nat → E → Prop) (Hp : Nat → ExecutorIdentity U → Prop),
    RunHypotheses ℓ M0 tr → InitialNames M0 → CanonicalNamesAll tr → t₀ ≤ tr.length →
    (∀ e, Kp t₀ e → ∃ σ c, OwnerIs M0 (stateAt M0 tr t₀) c ⟨e, σ⟩) →
    (∀ e σ c, Kp t₀ e → OwnerIs M0 (stateAt M0 tr t₀) c ⟨e, σ⟩ → Hp t₀ c) →
    (∀ j, t₀ ≤ j → j < tr.length → (∀ e, Kp j e → Kp (j + 1) e) ∧ ∀ c, Hp j c → Hp (j + 1) c) →
    (∀ j, t₀ ≤ j → j < tr.length → ∀ e, Kp (j + 1) e → Kp j e ∨
      ∃ st cre w x n lw, tr[j]? = some st ∧ st.label = .commit cre w x n lw ∧
        ((∃ (i : Nat), ∃ q σ, lw[i]? = some (LocalStep.duplicate q e σ) ∧ Kp (j + 1) q.channel) ∨
          (Hp j cre ∧ ∃ (i : Nat), ∃ v σ, lw[i]? = some (LocalStep.spawn v e σ)))) →
    (∀ j, t₀ ≤ j → j < tr.length → ∀ st cre w x n lw, tr[j]? = some st → st.label = .commit cre w x n lw →
      (∀ (i : Nat), ∀ q f σ, lw[i]? = some (LocalStep.duplicate q f σ) → Kp (j + 1) q.channel → Kp (j + 1) f) ∧
      (∀ (i : Nat), ∀ v f σ, lw[i]? = some (LocalStep.spawn v f σ) → Kp (j + 1) f →
        ∀ σ' c, OwnerIs M0 (stateAt M0 tr (j + 1)) c ⟨f, σ'⟩ → Hp (j + 1) c) ∧
      (∀ (i : Nat), ∀ p q, lw[i]? = some (LocalStep.transfer p q) → Kp (j + 1) p.channel →
        ∀ c, OwnerIs M0 (stateAt M0 tr (j + 1)) c p → Hp (j + 1) c)) →
    (∀ j, t₀ ≤ j → j < tr.length → ∀ c, Hp (j + 1) c → ¬ Hp j c →
      ∃ st cre w x n lw rec, tr[j]? = some st ∧ st.label = .commit cre w x n lw ∧ Hp j cre ∧
        (stateAt M0 tr (j + 1)).k.J[(stateAt M0 tr j).k.J.length]? = some rec ∧
        ∃ (s : Nat), ∃ a b v f σ, rec.steps[s]? = some (GlobalStep.spawn a b v f σ) ∧
          c = .allocated rec.generation ((stateAt M0 tr j).k.J.length + 1) (s + 1)) →
    (∀ j, t₀ ≤ j → j < tr.length → ∀ st (i : Nat), tr[j]? = some st → st.label = .restore i →
      (stateAt M0 tr t₀).k.J.length ≤ i) →
    ∀ j, t₀ ≤ j → j ≤ tr.length → ∀ e σ c, Kp j e → OwnerIs M0 (stateAt M0 tr j) c ⟨e, σ⟩ → Hp j c

end Run

end Entelia.SEL
