# Terminology and naming proposal for the formal repository (2026-12-07)

**Superseded as the glossary (2026-12-17).** The canonical vocabulary is [`TERMINOLOGY.md`](../../TERMINOLOGY.md). The labels that documents and comments used until 0.1.2 (E8, D-T, X4.1, SEL-3, …) are mapped to the present names in [`labels.tsv`](labels.tsv), to read older releases, reports and commits. This document stays as the record of the first renaming.

**Approved 2026-12-07** with two corrections: D8 uses `MessageMultiset`; D10 removes a duplicate only after its equivalence, or its subsumption by the retained theorem, is confirmed, and every removal is recorded (§8). The glossary (§2) is the canonical vocabulary of the formal specification and guides the terminology of the Rust Engine and SDKs; the software's module structure is decided separately. The semantic audit is strengthened (§7). No new mathematical concept, restriction, assumption or theorem requirement is introduced by this refactor.

**Scope.** Mathematical Foundations, EM, DEM, SEM, CEM, Entelia-Core (Lean and specifications). SEL follows the outcome on `docs/sel-spec` after integration. Branch `chore/formal-naming`, from `develop`. **Nothing is renamed before approval.**

**What is fixed.** Every mathematical definition, contract, hypothesis, theorem statement and proof keeps its meaning. Changes are renamings only, plus the few placements and duplicate removals listed as decisions. There are no aliases and no compatibility wrappers. Compatibility with the withdrawn v0.1.0 is not a constraint.

**Record: withdrawal of v0.1.0 (2026-12-07, approved as an exceptional correction).**
- The GitHub release "Entelia Formal Specification v0.1.0" was deleted, and so was the tag `v0.1.0` (tag object `4884bd1`, commit `9d3b2d1`).
- The commit stays in `main`'s history: `35cf887` → `9d3b2d1`. Nothing was force-pushed or rewritten.
- The replacement v0.1.0 is published only after this refactor, its closing review, the four gates, and the user's approval of the release candidate.

**Contents of this folder.**
- `proposal.md`: this document (conventions, glossary, decisions, modules, specifications, procedure, audit).
- `correspondence.tsv`: the complete old→new correspondence, **regenerated after the refactor from the audited name map** (§7): one row for every declaration written in the sources before the refactor, compiler-generated declarations excluded. Columns: layer, kind, old, new (full names), status (renamed, module moved, kept, removed), module before, module after, category, reason (category and reason from the proposal's rows; *namespace* marks a name whose last component is kept and which follows its type or namespace).
- `foundation-notes.md`, `em-notes.md`, `dem-sem-notes.md`, `cem-notes.md`, `core-program-notes.md`, `core-contract-notes.md`: the per-layer reviews (module tables, specification terminology by section, ambiguous concepts, flags).

**After the refactor** (from `correspondence.tsv`):

| Layer | Rows | Renamed | Same name, new module | Kept | Removed |
|---|---|---|---|---|---|
| Foundation | 321 | 98 | 126 | 97 | 0 |
| EM | 257 | 140 | 40 | 76 | 1 |
| DEM | 328 | 170 | 18 | 140 | 0 |
| SEM | 76 | 51 | 3 | 21 | 1 |
| CEM | 571 | 171 | 8 | 389 | 3 |
| Core | 2,007 | 1,759 | 54 | 194 | 0 |
| **Total** | **3,560** | **2,389** | **249** | **917** | **5** |

**At the proposal** (the declaration scan; the categories below are of these rows):

| Layer | Rows | Renamed | Kept |
|---|---|---|---|
| Foundation | 294 | 94 | 200 |
| EM | 254 | 139 | 115 |
| DEM, SEM | 371 | 200 | 171 |
| CEM | 536 | 156 | 380 |
| Core | 1,835 | 899 | 936 |
| **Total** | **3,290** | **1,488** | **1,802** |

Categories of the renamed rows:
- 610 abbreviations spelled out;
- 307 term unifications (the glossary);
- 141 names that were spec labels;
- 109 convention fixes;
- 25 collisions;
- 17 cross-layer decisions;
- 2 duplicates, put up for decision.

Most kept rows are run-local objects and step facts of the concrete runs, or names that are already clear.

## 1. Conventions

| Object | Rule |
|---|---|
| types, structures, inductives, predicates and relations | `UpperCamelCase` |
| functions, fields, constructors | `lowerCamelCase`; **exception:** a field that is a symbol of the specification keeps the symbol (`StandardProgram.X`, `.Init`, `.H`, `.T`; `EMState.M`, `.J`, `.η`; `Instance.ℓ`, `.T`, `.S`, `.dec`, `.Init`) |
| theorems and lemmas | `snake_case`; lowerCamelCase identifiers inside keep their case (`ownerOf_reassign`) |
| namespaces, modules, filenames | meaningful `UpperCamelCase`; no `M0_` prefixes; no opaque names (`Easy`, `Sim`, `Prov`, `Exact`) |
| specification labels (E8, D-T, S-1, K3.1, G5, C8.4, V-2, R-1, P-3, Run A) | in doc comments and correspondence tables only, never an identifier. A proposition and its proof share the name: `RegistrationConsistency` / `registration_consistency` |
| prefixes | none that the namespace already gives (`c_`, `d_`, `e_`, `core_`, `provider_` inside `GenericProvider`). Where several layers are opened together, names stay distinct across them (§3, D-names) |
| local variables and binders | the specification's symbols (`Λ`, `ρ`, `q`, `g`, `h`, `ℓ`, `M0`, `tr`, `lw`) |
| established mathematical notation | kept where it is clearer than words: the Foundations' machine indices (`RawState4`, `Valid4`, `Step2`, `RawStep5`, `m5_refines_m4`); SEM, CEM, M0–M5 |
| concrete runs | run-local abbreviations (`E`, `D`, `S`, `Msg`, `Ty`, `Λa1`, `step3`) stay local to the run; theorems of a run get semantic names |

## 2. Glossary: one term per concept

The ten pairs to be kept apart, then every other term the refactor fixes. "Prose" is the specifications' term; "Lean" is the identifier.

| Concept | Prose | Lean | Replaces | Why |
|---|---|---|---|---|
| logical subject of computation | executor; its **name** $u\in U$ | `U` | Foundations prose "structural occurrence label" | "occurrence" is reserved for step and message occurrences |
| physical realization | Worker | `W` | — | — |
| unit of logical work | **execution**: a legal sequence of steps by one actor | `Execution` (EM) | `Exec` | an execution is a list of steps; it is not a commit |
| the period in which one Worker holds one right | **activation**: acquire; commit…; ended by release, terminating commit, revoke or restore | (no Lean object) | — | DEM D6 already defines it |
| an operation instance | **step** (an M5 rule instance) | `GlobalStep` (with executor names, EM), `LocalStep` (in a local view, DEM) | `TStep`, `LStep`; EM prose "concrete step" | "concrete" is taken by the CEM |
| atomic application | **commit**: an execution applied under a right | label `commit` | — | — |
| state change of a machine | **transition** (labelled: acquire, release, revoke, commit, restore) | `EMStep`, `DEMStep`, `CEMStep` (relations), `Label` | `DStepL`, `CStepL` | one acronym per machine (D1) |
| channel | channel, named $e\in E$ | `E` | foundations.md "*effect*" alias | — |
| endpoint $p=e^\sigma$ | **endpoint** | `Endpoint` (fields `channel`, `sign`; `dual`) | `Ref` (`chan`); Foundations Def 4.3 "References" | CLAUDE.md already says "an endpoint (`Ref E`)" (D2) |
| live endpoint $p\in P_L$ | live endpoint | `LiveEndpoint L` | Foundation `Endpoint L` | frees `Endpoint` (D2) |
| "end" of a channel in a given role | end (spawn end, handover end, the child's end) | `childEnd`, `requesterEnd` | — | kept; core.md C3 gets one sentence saying an end is an endpoint in a role |
| executor identity by replay | **identity** (executor identity, channel identity) | `ExecutorIdentity`, `ChannelIdentity` (ctors `initial`, `allocated`); `Identities` (fields `executor`, `channel`) | `Cre`, `CRef`, `Ids`; EM E4.1 "executor references" | one term: execution.md E4.2 already says "identity" |
| channel names of the CEM, $\mathrm{init}(e)\mid(x,n,i)$ | channel name; allocation name | `ChannelName` (ctors `initial`, `allocated`) | `CName` | name ≠ identity |
| journal $J$ | journal, of **records** | `Record` (fields `generation`, `actorIdentity`, `steps`, `declaredContext`) | `gen`, `cre`, `decl` | `gen` clashed with the constructor `.gen` |
| what the journal keeps of one executor | **retained history** of **committed executions** | `retainedHistory`, `CommittedExecution` | — | kept |
| list of transitions | **trace** of trace steps | `TraceStep` (field `label`) | `l` | kept |
| state validity | **valid**, validity (`Valid4`, `ValidE`) | `Valid…` only for states | Core C9 `Valid` → `WellFormed`; SEM `Instance.Programs` → `Instance.WellFormed` | "valid" means one thing |
| legality of steps and executions | **legal**, legality | `Legal…`, `LegalLocalStep` | `LLegal` | — |
| a commit lies in the program relation $\mathcal B_\tau$ | **conforms**, conformance (a Worker contract, SEM S3) | `ConformingCommit`, `ConformingCommitIn`, `ConformingStep` | `ConfCommit`, `ConfCommitIn`, `SStepL` | D7 |
| a contract holds of a retained history | **satisfies** (a contract), satisfaction | `SatisfiedThroughout`, `satisfies_contract`, `satisfies_contract_throughout` | `ConformsThroughout`, `provider_conforms`, `registry_conforms` | conformance and contract satisfaction were both called "conforms" (D7) |
| actual state | state ($M$, $k$, $e$) | `EMState`, `DEMState` | `EState`, `DState` | D1 |
| executor's accessible part of an actual state, Foundations Def 5.2 = the EM's "context" | **context** | `Context` (field `data`); `contextOf`, `context_sufficiency` | Foundation `LocalView`, `viewOf`, `local_view_sufficiency`; EM `ctx` | the EM already says "context" for this object (D3) |
| an activation's observed view $\Lambda$ (total `incoming`, meaningful on `owned`) | **local view** | `LocalView` (fields `data`, `owned`, `incoming`) | DEM `LView` (`priv`, `inc`) | D3 |
| an executor's private datum $d$ | data (prose "private data" where privacy is the point) | field `data` | field `priv` | `State4.priv` is the whole map Γ: `privateData` |
| role, type, program, witness, instance | **role**: request class + policies (`Provider.Role`, `Registry.Role`); **type** $\tau\in\mathcal T$; **program** $\mathcal B_\tau$ (`Instance.program`); **witness**: a program proved to satisfy a contract (`Witness.GenericProvider`, `Witness.GenericRegistry`); Root is an executor (an instance of the Generic Registry), not a type or role | | `Instance.B`, `Prog`, `ProviderParams`, `RegistryParams` | D9 |
| restore / recovery | **restore**: the EM transition to a journal prefix; **recovery**: continuing after Worker failure, revoke or restore | `restore` | EM E-D2 "prefix recovery" → "prefix restore" | — |
| a journal position the Store can still restore to | **restorable point**; one no longer restorable is a **forgotten point**; the DEM transition that makes it so is **forget** (not "retention", which would clash with *retained history*) | `Restorable`, `DEMState.forgotten`, `Label.forget` | — | added in v0.1.2 (DEM D13) |
| what the forward transitions read of the journal | **summary** | `Summary`, `summarize`, `summaryStep` | — | added in v0.1.2 (EM E13) |
| what the Store keeps in place of the journal | **representation** (of a DEM state); a held right's **accumulated arrivals** | `Representation`, `Represents`, `RepStep`, `arrivalsStep` | — | added in v0.1.2 (DEM D13) |
| the forgetting policy whose forgotten points are exactly those below $H$ | **horizon** $H$; under it the Store keeps the **base summary** at $H$ and the **kept records** after $H$ | `HorizonAt`, `horizonSaved` | — | added in v0.1.2 (DEM D-R5, D-R6); not "retention" (see forget) |
| the part of a state a transition depends on | **frame**; two states **framed** on it | `FrameRel` | — | added in v0.1.2 (DEM D15); not "footprint", which is the EM's per step (E14) |
| a transition label with its party's choices | **event** (of a distributed execution) | `Event`, `applyEvent` | — | added in v0.1.2 (DEM D15); notation, not DEM state |
| what the party of an event has received | **knowledge** (`knows`); the event's **information**, the run of what it knows | `info`, `runOn` | — | added in v0.1.2 (DEM D15); not an observation, which is `observe` |
| events applied by parties on partial information | **segment**: **coherent** (conditions between its events), **valid** (each also a transition on its information) | `CoherentSegment`, `ValidSegment`, `StepOnInformation` | — | added in v0.1.2 (DEM D15) |
| a caller's statement that it needs no further answer for a key | **release** (of a key); the service's **released keys** | `Call.Release`, `Tool.releases`, `Tool.released`, `Tool.FinalReleased` | — | added in v0.1.2 (SEL3, SEL4 T0); not the DEM's release of a right, which is a transition |
| the end of a User executor's obligation to keep a key's ingress entry | **retirement** (of a key); **retired keys** | `UserExecutor.retired` | — | added in v0.1.2 (SEL7.3 I0); distinct from key release, which is the caller's |
| request / answer | request, **answer** (Core); SEL's call and reply are SEL's | `Outcome`, `AnswerOccurrence` | "response" in core.md C3.1 | one Core term |
| acceptance | request acceptance (`accepts`); environment acceptance (`AcceptsEnvironment`) | — | "acceptance run" → "realization run" (D11) | three meanings today |
| payload monoid of the CEM | message multiset | `MessageMultiset` | `Msgs` | D8 |
| normal transition of a Standard Program | normal transition (never bare "transition" where machine transitions are near) | `StandardProgram.T` | — | — |

## 3. Decisions for approval (with recommendation)

- **D1. Machine acronyms for states, transitions and reachability.** `EMState`, `DEMState`; `EMStep`, `DEMStep`, `CEMStep`; `EMReachable`, `DEMReachable`, `CEMReachable`; unlabelled steps `AnyDEMStep` (pattern `Any…Step`). This follows the model names and the specifications ("EM state", "DEM transition"). The alternative, `ExecutionState`/`DistributedState`, reads as "state of an execution". *Recommended: acronyms.*
- **D2. Endpoints.** `Ref` → `Endpoint`, and Foundation's `Endpoint L` → `LiveEndpoint L`. *Recommended.* This is the largest change: about 1,000 lines in 54 files.
- **D3. Context and local view.** Foundations Def 5.2 becomes **context** (`Context`), the EM's existing word. The DEM's $\Lambda$ becomes **local view** (`LocalView`). These are two objects: the exact accessible state, and an observation that may be stale. Each gets its own term. *Recommended.*
- **D4. One vocabulary for rule constructors** across Foundation, EM and DEM: `compute`, `write`, `read`, `spawn`, `duplicate`, `transfer`, `close`, `terminate`. This replaces `privComp`, `comp`, `dup`, `xfer`, `chanReduce`/`redc`/`close`, `execReduce`/`rede`/`term`. The rule titles in the specifications stay; the M2/M3 constructors become verb forms. *Recommended:* otherwise the D5 correspondence between local and global steps reads lopsided.
- **D5. `GlobalStep`** for the EM's step with executor names (was `TStep`; spec "concrete step" → "global step"). *Recommended:* "concrete" belongs to the CEM.
- **D6. `LExecN` → `LocalExecutionAtCount`.** It is a local execution with the right's commit count `n`, `term` only at `n = 0` from a closed view. "Committable" would make D-T at the DEM read as a tautology. *Recommended.*
- **D7. Conformance ≠ contract satisfaction.** "Conforms" means a commit lies in $\mathcal B_\tau$. "Satisfies" means a contract holds of a history. *Recommended.*
- **D8. `Msgs` → `MessageMultiset`** (approved correction): it names the CEM's message representation, not a general mathematical collection.
- **D9. Programs.**
  - `Instance.B` → `program`.
  - The dispatch relation `Prog` → `DispatchedProgram`, to avoid a field and a relation that differ only in case.
  - `SProg.B` → `Translation`: the Standard Program's translation into an SEM program.
  - `SProg` → `StandardProgram`; `Ev` → `InputEvent`; `Graph` → `FollowsGraph`; `Chain` → `Expansion` (the C9.4 term).
  - *Recommended.*
- **D10. Verbatim duplicates.** These go beyond renaming, so they need your approval:
  - remove `CEM.newOwner_flip` (a copy of `Distributed.newOwner_flip`) and `CEM.typeOf_of'` (a copy of `Specialized.typeOf_of`);
  - keep one `agree_symm` of the three;
  - remove `idOK_ids0`, which duplicates `idOK_ids0'` with an unused hypothesis.

  Callers switch to the remaining copy; no statement changes. *Recommended.* If not approved, the copies get distinct names.
- **D11. Runs.**
  - Every concrete run of Core moves to `Core/Runs/`:
    - `ProgramRun` (C-L3) and `BootstrapRun` (C-L7);
    - `Provisioning` (Run A), `RuntimeRegistry` (B), `Composition` (C), `CombinedRoles` (D), `ExternalProvisioning` (E).
  - The labels "Run A–E" stay in records and correspondence tables.
  - In prose, "acceptance run" becomes **realization run**, matching C0's realizability criterion.
  - *Recommended.*
- **D12. Legacy Root.** The C11.2 Root and Root as the initial Generic Registry instance are told apart by namespace (`Core.Bootstrap`) and doc comments, not by a "legacy" token in 20+ identifiers. *Recommended.*
- **D13. Cross-layer clashes resolved.** These layers are opened together:
  - SEM S-1–S-3: `type_stability`, `typed_creation`, `other_executors_preserved`.
  - The CEM's G6 versions, for a set of types $T$, get the existing `…In`/`…For` family: `type_stability_in`, `typed_creation_in`, `others_preserved_in`.
  - The CEM commit condition `TypedCreation` → `CommitCreatesTyped`.
  - DEM D-1's EM projection: `ProjectsToEMReachable` / `projects_to_em_reachable`.
- **D14. Kept notation.** The Foundations' machine indices, the spec-symbol fields (§1), `Label`, `Realize`, `observe`, `NextRight`, `retainedHistory`, `TraceStep`, `Record`. *Recommended.*
- **D15. `Right` fields.** `rid` → `id` (it shadows `id` only inside `namespace Right`, which is harmless), `obs` → `observedAt`.
- **D16. CLAUDE.md naming rules.** The "Kept notation" list (`LExec`, `LView`, `RawState4`, `TStep`, SEM, CEM) changes to D14's list. The one-term-per-concept line takes the glossary above.

## 4. Modules and files

| Layer | Changes |
|---|---|
| Foundation | `M0_StateMachine` … `M5_CapabilityMachine` → `StateMachine`, `ExecutorMachine`, `ConcurrentMachine`, `PrivateMachine`, `ChannelMachine`, `CapabilityMachine`; namespace `Entelia.Foundation` kept |
| EM | `Witness` → `GlobalStep`; `Proofs/Basic` → `StateUpdate`, `Easy` → `Reachability`, `Exec` → `Execution`, `Valid` → `Invariant`, `Prov` → `Provenance` |
| DEM | `View` → `LocalExecution`, `Realize` → `Realization`; `Proofs/Observe` → `Observation`, `External` → `OtherCommits`, `Own` → `OwnCommits`, `Sim` → `Simulation`, `Exact` → `TerminationCondition`, `Closed` → `ClosedViews`, `Empty` → `EmptyCommit` |
| SEM | `Proofs/Path` → `ExecutionPaths`, `Stability` → `Guarantees` |
| CEM | `Names` → `ChannelNames`, `Programs` → `WitnessPrograms`; `Proofs/Fresh` → `Freshness`, `Transport` → `Realizability`, `Preserve` → `NamePreservation`, `Registry` → `RegistrationConsistency`, `Compose` → `Composition`; sections `Priv` → `Data`, `CoreRun` → `CEMRun` |
| Core | `Core/StandardProgram/` (C9; proofs `Translation`, `History`, `Paths`), `Core/Bootstrap/` (C7, C11.1, C11.2; `User`, `Root`, `RootRun`, `UserRoot`), `Core/Contract/` (`ChildHeld` into `Proofs/`; proof files named after their propositions: `CompositionUnit`, `SystemComposition`, `EnvironmentDelivery`, `ObservedOwnership`), `Core/Witness/GenericProvider`, `GenericRegistry`, `Core/Runs/` (D11); `Core/Proofs/` disappears; general list lemmas from `Witness/Provider.lean` move to one utility module |

Module moves are placements, not renamings of declarations. Each is its own commit.

## 5. Specifications and documents

**All specifications.**
- Lean names in prose and tables follow `correspondence.tsv`.
- Labels stay. Each specification gets one **label → Lean** correspondence table where it has none:
  - `execution.md` E8/E10;
  - `distributed.md` D10;
  - `specialized.md` S8.1;
  - `cem.md` K10, with G1–G6 named by meaning beside the label.

  `core.md` C12.3 updates its tables.

**Per document.** The section-by-section changes are in the layer notes. The main ones:

| Document | Change |
|---|---|
| foundations.md | Def 4.3 "References" → "Endpoints"; Def 5.2 "Local view" → "Context"; "structural occurrence labels" → "executor names" (7 places); drop the "*effect*" alias; stale "binding"/"specification types" in §7 |
| execution.md | E4.1 "references" → "identities", and $\mathit{Ref}_E$ dropped; "concrete step" → "global step"; E-E1 "view monotonicity" → "context monotonicity"; E-D2 "prefix recovery" → "prefix restore"; E3's record names its declared context |
| distributed.md, specialized.md | "concrete step" → "global step" (D5); the TermSide operator named as the termination condition; Lean names in D8–D12, S4, S8.1 |
| cem.md | G1–G6 named; K9 witness programs as `RegistryProgram`/`ProviderStep`; Lean names |
| core.md | "response" → "answer"; "acceptance run" → "realization run"; one sentence on "end"; label clashes clarified in prose (contract clauses R1–R3 vs theorems R-1–R-6; contract P vs P-1–P-7; E0–E3); C7's wording about C11.2 being normative corrected; a note above the older renumbering map saying it predates the reorder |
| redesign.md | historical: one line under the title giving the current terms; no rewrite |
| overview.md, README.md | terms and module names; README's v0.1.0 statement is withdrawn until the new release |
| CLAUDE.md | D16 |

**Errors found that the refactor corrects** (comments and text only):
- the `E_E1` doc comment is labelled "E-D1";
- E11 cites `atomicCommits` (the Lean name is `emCommits`);
- DEM doc comments write `→_E`/`Reach_E` where the specification has `→_D`/`Reach_D`.

## 6. Procedure after approval

1. **Lean renames, bottom-up, one mechanical commit per layer:** Foundation, EM, DEM, SEM, CEM, Core.
   - Each commit renames that layer's declarations and updates every caller, `Checks.lean`, doc comments and the specifications' Lean names, so the build passes after every commit.
   - Foundation's `LocalView` → `Context` and the DEM's `LView` → `LocalView` go in one commit, ordered so the two names are never ambiguous.
2. **Module moves**, one commit per layer.
3. **D10 duplicate removals**, one commit, if approved.
4. **Specification terminology and correspondence tables**, one commit per document.
5. **Semantic audit (below)**, four gates, closing review, release candidate. The new v0.1.0 waits for your approval.
6. **Integration:** `chore/formal-naming` → `develop` by pull request, then `develop` merged into `docs/sel-spec`, where SEL takes the new names before its Lean work starts.

## 7. Semantic audit (approved, strengthened)

Equal types alone do not show that a definition is preserved. The audit compares **normalized elaborated expressions under the rename correspondence**, not pretty-printed strings:
- **Normalization.** A Lean metaprogram outside the library loads `Entelia` and serializes every constant's elaborated expressions:
  - binder names are dropped (alpha-equivalence), and metadata is dropped;
  - every constant and projection's structure name is written as a delimited full name;
  - universe levels are written as they are.

  The comparison applies the rename map to the names in the "before" serialization: declaration names, fields, constructors, module components of private names, and generated declarations by prefix.
- **What is compared, declaration by declaration:**
  - elaborated types of every constant;
  - elaborated bodies of every definition, abbreviation and instance, including predicates and relations;
  - inductives and structures: parameters, constructors with their types, and field names;
  - theorem propositions;
  - axiom dependencies of every constant.
- **Generated declarations.** Recursors, `casesOn`, `noConfusion`, `match_`/`proof_` auxiliaries, equation lemmas and derived instances are mapped by prefix, or paired by identical normalized content when their generated name derives from a renamed type (`instDecidableEqRef`). Every pairing is listed.
- **Approved removals (D10)** are listed with their justification. Callers' proofs may then differ; proof terms are not compared.
- **Proof terms need not be identical.** Theorem propositions and definition bodies must be.
- **Gates:** `lake build`; axioms in `Checks.lean`; `lake env leanchecker Entelia`; no `sorry`, `admit` or `axiom`.
- **Specifications:** a diff review that only terms, Lean names and correspondence tables changed.

## 8. Records

**D10 removals** are recorded here as they are made: removed declaration, retained declaration, and why the retained one implies the removed one.

| Removed (name before the refactor) | Retained | Why the retained declaration implies the removed one |
|---|---|---|
| `Entelia.CEM.newOwner_flip` | `Entelia.Distributed.newOwner_flip` | The same statement: `@CEM.newOwner_flip = @Distributed.newOwner_flip` is checked by `rfl`. |
| `Entelia.CEM.typeOf_of'` | `Entelia.Specialized.typeOf_of_dec` (was `typeOf_of`) | The same statement, checked by `rfl` on the constants. |
| `Entelia.Core.agree_symm` (generic, `LocalView E C`) | moved to `Entelia.Distributed.LocalView.Agree.symm`, beside `LocalView.Agree` | The same statement and proof, moved; the audit pairs the two. |
| `Entelia.Specialized.Run.agree_symm` (`LocalView Nat MaxNat`) | `LocalView.Agree.symm` | An instance of the generic statement (checked by `rfl` against its application). |
| `Entelia.CEM.Run.agree_symm'` (`LocalView E D`) | `LocalView.Agree.symm` | An instance of the generic statement (checked by `rfl` against its application). |
| `Entelia.Execution.idOK_ids0` (stage-2 name `identitiesValid_initial_of_valid`) | `Entelia.Execution.identitiesValid_initial` (was `idOK_ids0'`) | The same conclusion without the hypothesis `Valid4 M0`, so it subsumes the removed theorem. It moves from `Proofs/Provenance.lean` to `Proofs/Invariant.lean`, before its first use; its proof is unchanged. |

The checks are in a scratch Lean file run against the tree before the removal. Callers use the retained declaration (`h.symm` for the agreement lemmas). Audit after the removals: 7,519 constants before (7,524 less the five removed) and 7,519 after, with 0 missing, 0 new and 0 differing. All four gates pass.

**Other records.**
- `Distributed.arrivals` is qualified at one site in `Distributed/Proofs/OwnCommits.lean`, because the field `WalkInvariant.arrivals` shadows it there. This is a renaming consequence; no statement changes.
- One leanchecker failure (exit 1) came from stale `.olean` files of moved modules, not from the sources. The gate script now deletes build artifacts that have no source and fails loudly.
- Generic run lemmas went to `Core/Contract/Proofs/RunCorollaries.lean`, not `Contract/Proofs/Trace.lean`. Their binder order follows the run statements, not the trace lemmas.
- `Core/Witness/Lists.lean` keeps the names `Entelia.Core.Witness.*`. Other generic lemmas stay where they are.

**Specification stage (§5), choices made within the approved scope.**
- **EM identities.** $\mathit{Ref}_E$ is dropped: the channel identities are $\mathit{Cre}_E$, beside the executor identities $\mathit{Cre}$. $\mathit{Cre}$, $\mathrm{cre}$, $\mathsf{gen}$ and $\mathsf{at}$ stay as notation, because the DEM, the SEM and the CEM use them. E4 is titled "Identities"; E-D3 is "identity safety", matching `identity_safety`.
- **DEM.** $\operatorname{TermSide}$ is renamed $\operatorname{TermCond}$, after `TerminationCondition`; "Side" was left over from the removed $\operatorname{SideOK}$. $\operatorname{LExec}_n$ is `LocalExecutionAtCount`, the name the Lean has. The step symbols ($\mathsf{comp}$, $\mathsf{dup}$, …) stay as notation, with the `LocalStep` constructors listed once.
- **Core labels.** R1–R3, P and E0–E3 keep their spelling. A label note in C2.3 tells them apart from R-1–R-6, $\mathsf P$, P-1–P-7 and the X4 statements. The X-series name of X4 is kept.
- **Correspondence tables added.** These are new: `execution.md` E8 (Lean names), `distributed.md` D10 (Lean names, with notation), `specialized.md` S8.2, `cem.md` K10 (Lean names, with G1–G6 named by meaning). `core.md` C12.3 already had its table; its names were updated in the rename commits.
- **Comment corrections.**
  - The `ContextMonotonicity` doc comment was labelled E-D1; it is now E-E1.
  - The DEM's `→_E`/`Reach_E` are now `→_D`/`Reach_D`.
  - The EM's `Valid_K` is now `Valid_E`, as the specification writes it.
  - `C_Core`/`ℓ_Core`/`dec_Core`/`E_Core` in the CEM are now `…_CEM`.
  - The SEM's $\mathcal I_{\mathrm{Core}}$ is now $\mathcal I_{\mathrm{CEM}}$.
  - The layers' root-module headers named modules from before the refactor; they now name the current modules.
- **E11 `atomicCommits`** was still in the text, though this record first said it was not. The closing review found it, and it now reads `emCommits`.
- **Release statements.** README now says "release candidate". The documents' "Released in v0.1.0 (2026-12-07)" headers and `docs/releases/0.1.0.md` are left for the release commit: that commit dates the replacement release, after approval.
- **Stale names.** A scan checked the documents' backticked identifiers against the declaration dumps from before and after the refactor. It replaced every name that named a pre-refactor declaration and no current one. It missed names whose short form still exists in another layer; the closing review found those, and they are fixed.

**Closing review (independent, of the text).**
- **Scope.** The review covered the specifications, README, CLAUDE.md's naming section, these records and the Lean doc comments. It checked every correspondence-table entry against the declarations and their labelled doc comments.
- **Blocking issue: one, fixed.** C12.3's definitions table cited `B`; the name is now `Translation`.
- **Minor issues, fixed:**
  - stale names whose short form survives elsewhere: `typed_run`, `initTyped`, the SEM fields `kept`/`children`, `c_…`, `atomicCommits`, `disjoint`, `owns_none`, `valid`;
  - "reference" for identity, and "label" for executor name, in the EM and DEM;
  - "local-view sufficiency" in the README;
  - "validity" for programs in Core, now "well-formedness";
  - "response" in the CEM, now "answer";
  - one wording for recovery, the glossary's;
  - the `Record` field `actorIdentity` in the glossary;
  - the naming example `ownerOf_reassign`;
  - Lean doc comments: `incoming`, "Global steps", `→_E^all`, `RegistryProgram`, `Translation`/`WellFormed`, RegistryRef, "well-formed Standard Program".
- **Left as is.**
  - "Contract conformance" stays: the glossary row (program/contract conformance → *conformance*) allows it.
  - A few Lean identifiers keep old rule tokens: `ownerOf_redc`, `ownerOf_rede`, `execPath_dom_of_no_rede`, `rpath_no_rede`, `path_rede_gone`, and Core's `creData_*` beside the SEM's `creationData`. Renaming them would be a further Lean rename after the audit, outside the approved scope. They are recorded here, not changed.
- **Prose.** The review found no prose edit that changes a statement's meaning.
