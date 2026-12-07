# Entelia-Core contract part: naming notes

Scope: `lean/Entelia/Core/Contract/**`, `Core/Witness/**`, `Core/RunA.lean`–`RunE.lean`, and `spec/core.md` C0–C8, C10, C12. The row-level proposal is in `naming-core-contract.tsv`, next to this file: 1385 decls.tsv rows plus 15 field rows. The table's full names were recomputed with a comment-aware namespace parser. Three decls.tsv rows are not declarations: comment words picked up by the extraction (`Statements.lean:305 finds`, `Request.lean:96 cls`, `RunC.lean:12 and`). They are marked as such.

No proposal changes a statement, hypothesis or proof. Lower-layer names that appear inside identifiers here (`LView`, `LStep`, `TStep`, `CStepL`, `Cre`, `CName`, `Ref`, `LExecPath`, `RPath`, `rInv_step`, `ValidE`, `ConfCommitIn`, the `xfer`/`term`/`rede`/`redc` constructors) follow the glossary or the owning layer's inventory. I flagged each one rather than guess.

## (a) Modules, filenames, namespaces

1. **`Contract/ChildHeld.lean` → `Contract/Proofs/ChildHeld.lean`.** It contains proofs only (`Provider.childFold_owner`, `spawned_child`, `childHeld_owner`). The definitions (`childStep`, `childFold`, `childHeld`) are already in `Contract/Provider.lean`. Keep the namespace `Provider`.
2. **Witness namespaces.** Rename the structure `Witness.ProviderParams` → `Witness.GenericProvider` and `Witness.RegistryParams` → `Witness.GenericRegistry`. The files become `Witness/GenericProvider.lean` and `Witness/GenericRegistry.lean`.
   - The spec names these programs "Generic Provider" and "Generic Registry" (C4.1, C5.1). `Params` says how the object is built, not what it is.
   - Dot notation then reads like the spec: `W.program`, `W.satisfies_contract`, `W.conforms_throughout`, `W.wellFormed`.
   - The prefixes `provider_`/`registry_` in `provider_contract`, `provider_conforms`, `registry_contract` and `registry_conforms` repeat the namespace, so they go (glossary rule).
3. **Misplaced general lemmas in `Witness/Provider.lean`.**
   - The "Run-level corollary" lemmas `historyFrom_all`, `conformsThroughout_of_commits`, `stateFrom_journal` (renamed `stateFrom_journal_prefix`) and `creData_prefix` are general facts about runs and histories. They move to `Contract/Proofs/Trace.lean`, namespace `Entelia.Core`, out of `Witness`.
   - `viewAfterSteps_append` (formerly `lviewAfter_append`) belongs next to `viewAfterSteps` in `Contract/Trace.lean`.
   - Generic list lemmas belong in a shared utility module: `take_append_of_le` (it restates `List.take_append_of_le_length`), `getElem?_mid`, `take_mid`, `findFirst*`, `filter_nil_of`, `mem_drop_index`, `mem_take_index` and `lt_length_of_getElem?_eq_some`.
   - The `Msgs` counting lemmas `count_single_self`/`count_single_pos` belong to the CEM.
   - Moves are placement only. Each one is its own mechanical commit.
4. **Run files `RunA.lean`–`RunE.lean`.** "Run A" … "Run E" are specification labels (C12.3), and labels should not be identifiers. Proposal: `Core/Runs/<Content>.lean`, namespace `Entelia.Core.Runs.<Content>`:
   - A → `Provisioning`: five Standard Programs from the bootstrap; a non-empty grant is used.
   - B → `RuntimeRegistry`: a registry created at run time, a non-empty initial table, R-1, restore.
   - C → `Composition`: a requester that uses its answers; `system_composition`.
   - D → `CombinedRoles`: one executor with both roles.
   - E → `ExternalProvisioning`: external provisioning, return, end.

   Coordinate with the agent for `Core/Run.lean` and `Core/AdminRun.lean` so that all concrete runs share one folder. Dependencies: B imports A (`RunA.I`) and E imports C (`RunC.I`).

   The TSV keeps the `RunX` namespaces in its "new" column so that rows stay one-to-one. The module rename is a separate, purely mechanical step. Open question: the user may want to keep "Run A–E" because approvals and records cite them. The labels would then stay in doc comments and in the C12.3 table.
5. **Proof files named after the proposition they prove**, as most already are: `Composition.lean` → `CompositionUnit.lean`, `System.lean` → `SystemComposition.lean`, `Delivery.lean` → `EnvironmentDelivery.lean`, `Observed.lean` → `ObservedOwnership.lean`, `Roles.lean` → `CombinedRoles.lean`. These are optional, low priority.
6. **`Contract/Trace.lean` and `Contract/Proofs/Trace.lean`.** Keep both names: `TraceStep` is the glossary term, and the definitions/proofs pairing is the pattern. Do not merge `Contract/Trace.lean` with `Core/Proofs/History.lean` (the other agent's file, P-2/P-6 over a run's history). The word "History" would then name two different things, so keep `Trace` here.
7. **`Core/Proofs/` (Program model) and `Core/Contract/Proofs/`.** There are two `Proofs` trees under Core. I suggest the other agent consider `Core/Program/` with `Core/Program/Proofs/`, which would make `Core/` read Program | Contract | Witness | Runs. That is a coordination point, not a change in my scope.
8. **`Contract/Proofs/Origin.lean`** stays where it is. It is outside `Entelia.Core`'s import graph by decision. It cannot move to the CEM because it uses Core's `TraceStep` and `retainedHistory`.

## (b) Terminology changes in `spec/core.md` (C0–C8, C10, C12)

1. **C12.3 correspondence tables and the prose step records (lines about 1085–1300).** Replace every Lean name the TSV renames. The most frequent:
   - `provider_contract` → `GenericProvider.satisfies_contract`; `provider_conforms` → `GenericProvider.conforms_throughout`.
   - `registry_contract` → `GenericRegistry.satisfies_contract`; `registry_conforms` → `GenericRegistry.conforms_throughout`.
   - `ProviderParams.valid`/`RegistryParams.valid` → `….wellFormed`.
   - Effect lemmas: `prov_effect` → `provisioning_effect`, `prov_effect_data` → `provisioningSteps_effect`, `prov_fresh` → `provisioningSteps_fresh`, `ext_effect` → `external_provisioning_effect`, `ext_effect_data`/`ext_fresh` → `externalProvisioningSteps_effect`/`_fresh`.
   - Steps and grants: `hoFrag`/`extFrag` → `handoverSteps`/`externalProvisioningSteps`, `grants_path` → `grantSteps_keep_owned`, `childFold_grants`/`childFold_ho` → `childFold_grantSteps`/`childFold_handoverSteps`.
   - Registry witness: `frag_owned` → `transition_keeps_owned`, `provFrag_owned` → `providerPart_steps_keep_owned`, `QueueReadB` → `isQueueRead`, `Interp` → `InterpretsState`, `Answers` → `ProtocolAnswers`, `Jobs` → `JobsRead`, `invariant` → `queueInvariant`.
   - Contract and trace lemmas: `core_run_reachable` → `coreRun_reachable`, `xfer_owner` → `transfer_by_owner`, `origin_from` → `originFrom_of_run`.
   - Run theorems: `hrun` → `coreRun`, `registry_run`/`provider_run` → `registry_conforms_throughout`/`provider_conforms_throughout`, `registration_Q` → `registration_consistency_Q`, `q_initial` → `Q_initial_owned`, `ext_exact` → `external_child_exact`, `lookupCond` → `lookup_conditions`, `effP`/`effR` → `provisioning_effect_P`/`_R`, `owns_none` → `child_owns_nothing`, `lexecX2` → `committable_X2`.
   - CEM, DEM and Program names cited in C8.3/C12.3 follow those inventories: `c_discovery`, `c_owner_kept`, `c_provision`, `c_registration`, `c_S1`, `c_T_commit`, `d_T_commit`, `d_I`/`D_I`, `SProg`, `Valid`, `programs_of`.
   - Line numbers per name came from a scripted grep and can be regenerated. A few hits are false matches on common words (`ok`, `valid`) and need a manual check.
2. **C12.3 "Definitions" table.** `Core/Program.lean (SProg, Intake, B, Valid)` follows the Program inventory (`StandardProgram`, field `program`, `WellFormed`). Add `Contract/Statements.lean` (the C8.4 propositions) and `Contract/Proofs/*` explicitly.
3. **Label collisions to remove from the prose. The labels stay; their spelling changes.**
   - **"R1/R2/R3"** (the clauses of contract R: consistency, additions, lookup) next to the theorems **"R-1…R-6"**. C2.3's table, C3.6 ("R1 below"), C8.3 ("R1, R2, R3") and C12.7 ("R3 fresh binding") read like theorem labels. Recommend "R(1)–R(3)" or "clause 1–3 of contract R", the form C5.2 already uses ("C5.2 (1)").
   - **"P"** (contract P) next to **P-1–P-7** (Standard Program Model theorems) and the tuple $\mathsf P$. Always write "contract P" and keep "P-n" for C9.
   - **"E0–E3"** (environment-clause cases) next to "the user's E1–E5" (C8.4, environment theorem group). The C8.4 row already warns about the confusion. Recommend dropping "E1–E5" and citing X4.1–X4.4 and EnvironmentAccess.
   - **"EnvironmentAccess 1–3"** (C6.1) and **"X4.1–X4.3"** (C6.2) label the same three statements. Pick one, preferably X4.n since the Lean doc comments use it. C6.2 item 1 even says "(C6.1 EnvironmentAccess 3)".
   - **"X4"** sits in the X-series, which is otherwise the interaction contracts (X1–X3), but X4 is a set of statements, not a contract. Acceptable if C3's heading says the X-series is "interaction statements". Otherwise rename X4 to "ENV-1…ENV-4". This is a question for the user.
4. **Prose terms.**
   - C3.1 "Request and response": use "answer", the protocol's `ans` and the term C3.4 uses. Keep "result" only for $\operatorname{ResultOf}$ (the effects).
   - **"reference"** at line 553 ("keeps its reference") and line 607: say "RegistryRef" when that is meant. After `Ref` → `Endpoint`, "reference" should never mean endpoint.
   - **"acceptance run(s)"**, 14 occurrences: "acceptance" also names request acceptance (`Acceptance`, `accepts`) and environment acceptance (`AcceptsEnvironment`). Recommend "realization runs", matching C0's realizability criterion. If the user keeps "acceptance runs", do not use `Acceptance` as a module name.
   - "end" for a specific endpoint (spawn end, handover end, child's end) is the spec's established usage and matches Lean (`childEnd`, `requesterEnd`, `providerEnds`). Keep it, with one sentence in C3 (Orientation) saying that an "end" is an endpoint in a given role.
5. **C8.4 T2 row** says "a legal $\operatorname{LExec}_n$". Follow the glossary rename (`CommittableExecution`).

## (c) Ambiguous concepts: recommendation and justification

- **Role, program, witness, type, instance.**
  - A **role** is an interface carrying a contract: request class, policies (`Allow`/`accepts`/`Prov`) and interpretations (`ent`, `Res`, `ref`). Lean: `Provider.Role`, `Registry.Role`.
  - A **program** is an SEM program relation $\mathcal B_\tau$. A Standard Program is one presentation of a program.
  - A **witness** is a specific program proved to satisfy a contract. Lean: namespace `Witness`, `GenericProvider`, `GenericRegistry`.
  - A **type** is $\tau\in\mathcal T$, which selects a program.
  - **Root** is an *instance* (the initial Generic Registry executor), not a type or a role.
  - Justification: the spec already states "registry and provider are roles, not types". Keeping `Role` and renaming `*Params` to `Generic*` keeps the four apart in Lean.
- **Contract and conformance.**
  - A **contract** is a predicate on a role's retained history (`Provider.Contract`, `Registry.Contract`, `EnvironmentAcceptanceContract`).
  - **Conformance** is a commit lying in $\mathcal B_\tau$: a Worker contract, SEM S3, `ConfCommitIn`.
  - Core currently says "conforms" for both: `ConformsThroughout` means "a history predicate holds at every prefix", and `provider_conforms`/`registry_conforms` name contract satisfaction.
  - Recommendation (see (d) item 1): "conforms" only for program conformance; "satisfies" for contracts.
  - The TSV follows the glossary as it stands: `ConformsThroughout` kept, `conforms_throughout`, `satisfies_contract`.
- **Request, answer, reply, result.**
  - A **request** is a message of a role's class.
  - An **answer** is a message `v` with `ans v = (m, out)`. Lean: `AnswerOccurrence`, `AnswersGrounded`, `ProtocolAnswers`.
  - A **result** is $\operatorname{ResultOf}$, the effect steps. Lean: `ResultRelation`, `Registry.Result`, `Provider.ProvisioningResult`.
  - "Response" and "reply" should not be used.
- **Occurrence.** The words are **step occurrence** `(k, i)` (`StepOccurrence`), **message occurrence** (`MessageOccurrence`: step occurrence, message, copy) and the CEM's allocation occurrence (`AllocOcc`). Never write "occurrence" alone in a statement. `ReadOccurrence`, `WriteOccurrence` and `AnswerOccurrence` are predicates on message occurrences, which is correct as is.
- **Retained history and journal.**
  - The **journal** is the global list of records.
  - The **retained history** is one executor's committed executions that the journal still keeps, each with the view of its right (`retainedHistory`, `CommittedExecution`).
  - Use "history" alone only where "retained" is clear from context. Contract statements always say "retained history".
- **Acceptance** has three senses:
  - request acceptance by a policy: `AcceptancePolicy`, `Registry.Acceptance`, `accepts`, "acceptance at intake";
  - environment acceptance: the child's side of `Pending`, `AcceptsEnvironment`;
  - "acceptance runs" (C12).

  Keep the first two, which are distinct in Lean, and rename the third (b4).
- **Environment, RegistryRef, Pending.**
  - The **environment** is the registry a program uses.
  - **RegistryRef** (`Self | Endpoint(e) | Pending(h)`) is its representation in program data, read through `EnvironmentInterpretation.ref`. I propose renaming that field to `registryRef`: after `Ref` → `Endpoint`, a bare `ref` revives the withdrawn "reference" sense.
  - **Pending** is a committed RegistryRef value, not a mode.
  - The "environment clause" (E0–E3) is a condition on the child's initial data. "Delivery" (E3) is the requester's commit.
  - All of these names are already consistent in Lean.

## (d) Where the glossary looks wrong or incomplete here

1. **"program/contract conformance → `Conforms…`"** merges two concepts Core keeps apart: a commit in $\mathcal B_\tau$, versus a history predicate. Recommend:
   - `Conforms…` for programs (`ConfCommit` → `ConformingCommit`, `ConfCommitIn` → `ConformingCommitIn`);
   - `ConformsThroughout` → `HoldsThroughout`;
   - the witness theorems → `satisfies_contract` and `satisfies_contract_throughout`.

   If adopted, the rows for `ConformsThroughout`, `GenericProvider.conforms_throughout`, `GenericRegistry.conforms_throughout` and the `*_conforms_throughout` run theorems change accordingly. The C9 program-step theorems `*_conforms_N` in the runs stay.
2. **`LExecPath` has no glossary entry.** I used `localExecutionPath_*` provisionally (`localExecutionPath_viewAfterSteps`, `localExecutionPath_none`, `localExecutionPath_suffix`). The glossary should fix the name.
3. **`TStep` → `GlobalStep`.** The glossary does not list Core's `TMoves`. I propose `GlobalStepMoves`, paired with the local-step predicate `Moves`, which stays.
4. **`Ref` → `Endpoint`.** The glossary renames the type but not the fields and words derived from "ref": `EnvironmentInterpretation.ref`, `refMsg`, `refFrag` (refusal!), `refB0`, `refKept`. I propose renaming all of them (TSV) so that "ref" survives only inside `RegistryRef`.
5. **Theorem naming for `ownerOf`.** The glossary cites `ownerOf_xfer` as already semantic, but the lower layers use `own_xfer` (Foundation). I renamed Core's `own_*` to `ownerOf_*`. The Foundation inventory should do the same, or the glossary should say which form wins.
6. **The glossary's "Kept" list** keeps `TraceStep` but not its field `l`. I proposed `label`.
7. **Glossary alias rule vs `Registry.finalView`.** `finalView Λ lw` is `lviewAfter Λ lw` verbatim, an alias by the glossary's own rule. Removing it is a refactor, not a rename, so it is listed as keep with a flag.

## (e) Counts (`naming-core-contract.tsv`)

| Area | Rows | Renamed (old ≠ new) | keep | abbreviation | convention | term-unification | collision | label-name |
|---|---|---|---|---|---|---|---|---|
| Contract (incl. Proofs), declarations | 212 | 37 | 174 | 13 | 16 | 8 | 0 | 1 |
| Contract fields | 8 | 8 | 0 | 6 | 0 | 1 | 1 | 0 |
| Witness, declarations | 126 | 114 | 36 | 61 | 6 | 11 | 12 | 0 |
| Witness fields | 7 | 7 | 1 | 5 | 1 | 0 | 0 | 0 |
| Runs A–E, declarations | 1047 | 311 | 735 | 212 | 1 | 98 | 1 | 0 |
| **Total** | **1400** | **477** | 946 | 297 | 24 | 118 | 14 | 1 |

Notes on the counts:
- In the Witness area, most "keep" rows still change their full name because the namespace changes (`ProviderParams` → `GenericProvider`, `RegistryParams` → `GenericRegistry`).
- `RunC.countSingle` is a collision flagged for removal (it duplicates `Witness.count_single_pos`), so old = new.
- The 1400 rows include 3 non-declarations.
- In the runs, the `stepN` theorems (transition N is a CEM transition), run-local data definitions and computed facts with semantic names are kept.
- Renamed run theorems follow fixed patterns: `lexecX` → `committable_X`, `execX` → `realized_X`, `<prog>BN` → `<program>_conforms_N`, `<prog>V` → `<program>_wellFormed`, `Λ…_priv` → `Λ…_data`. Opaque one-offs are named from their statement: `hB`, `bu/br/bp/bc/bh`, `cs_*`, `runCS`, `hrun`, `canP`, `effP`, `keep_*`, `*Cond`, and so on.
- Collisions resolved:
  - `Witness.Job` vs `Core.Job` (Admin) → `RegistryJob`;
  - `Witness.Chain` vs `Core.Chain` (Program) → `SequenceChain`;
  - `Witness.lexecPath_append` vs `Core.lexecPath_append` (Proofs/Paths, different statement) → `localExecutionPath_suffix`;
  - the witness `T` vs the type set `I.T` → `Transition`;
  - `GenericRegistry.request` vs `role.request` → `assignedRequest`;
  - `AdditionAssignment.ok` vs `Outcome.ok` → `grounded`.
- Local-variable clashes are flagged only, not renamed: `W` for witness parameters vs the Worker type `W` (the files already use `Wk` for the Worker); `ρ` for an `EnvironmentInterpretation` (Environment.lean) vs the request endpoint `ρ`; `P` for `Provider.Role` vs a generic predicate in `historyFrom_all`.
