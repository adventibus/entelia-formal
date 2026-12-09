# v0.1.1 consolidation — Lean (Entelia-SEL)

Scope: `lean/Entelia/SEL/**`, `lean/Entelia/SEL.lean`, `lean/Checks.lean`. Foundation, EM, DEM, SEM, CEM and Core are byte-identical to v0.1.0. Baseline: `develop` at `476b37d`.

## 1. Audit method

- **Usage graph.** For every SEL constant, the set of `Entelia` constants whose type or value (proofs included) uses it, from the elaborated environment (a metaprogram over `importModules`, kept out of the repository). Compiler-generated names (`injEq`, `sizeOf_spec`, `recOn`, equation lemmas, `match_`, `ctorIdx`, structure projections) are ignored.
- **Duplicate statements.** SEL theorems whose elaborated statement is identical to another `Entelia` theorem, from the normalized dump of `reports/naming/audit/Dump.lean`.
- **Specification correspondence.** Every library module and every declaration named in `spec/sel.md` (SEL12, SEL13, SEL13.5–SEL13.7.2a) or in `Checks.lean` is kept unless another retained declaration has the same statement.
- **Obsolescence.** The modules carried from revision 4 (`Statements`, `Tool`, `Call`, `Workspace`, `Discovery`, `Provisioning`, `Authorization`) and the Session Provider modules (`Witness/SessionProvider.lean`, `Witness/SessionInitialization.lean`, `Proofs/SessionReady.lean`) were checked against revision 5. They are not obsolete. Revision 5 replaced revision 4's SEL2 Session program, but its Session Provider (SEL2.2) is a configured provider that uses `SessionProvider` (`AllowedName`, `prov`, `TableGranted`, `ProvisioningEffect`; SEL-1 restated). Its realizable initialization is `SessionInitialization` and its ready state is `SessionReady`. SEL-1 to SEL-10 keep revision 4's statements.

Result: the library modules (definitions, statements, general proofs, witnesses) have no dead declarations except those listed below. The redundancy is in five lemmas that restate lower-model or sibling lemmas, one run theorem that restates a Core run theorem, and small unused helpers in the runs.

## 2. Removed declarations (commit A)

| Declaration (before) | Class | Reason | Retained declaration |
|---|---|---|---|
| `Entelia.SEL.lt_of_getElem?_some` | redundant | same statement as a Core lemma | `Entelia.Core.lt_length_of_getElem?_eq_some` |
| `Entelia.SEL.ownerIs_unique` | redundant | same statement as a Core lemma | `Entelia.Core.ownerIs_unique` |
| `Entelia.SEL.newOwner_cases` | redundant | same statement as an EM lemma | `Entelia.Execution.newOwner_cases` |
| `Entelia.SEL.Witness.SessionProviderWitness.sign_flip_ne` | redundant | same statement as a Foundation lemma | `Entelia.Foundation.Sign.flip_ne_self` |
| `Entelia.SEL.Witness.StandardRegistryWitness.core_entry` | redundant | same statement as a sibling lemma in the same witness | `Entelia.SEL.Witness.StandardRegistryWitness.entry_of` |
| `Entelia.SEL.Runs.Bootstrap.root_satisfies_contract_throughout` | restatement | the theorem was `:= registry_satisfies_contract_throughout` of Core's run C on the same trace (run S5-A reuses run C unchanged); its statement is identical | `Entelia.Core.Runs.Composition.registry_satisfies_contract_throughout` (SEL13.7.2 S5-A: "contract R for Root") |
| `Entelia.SEL.ExistsAt` | unused helper | defined with `DataAt` in `CompositionStatements`, never used by a statement; no specification item names it | — (`DataAt` kept) |
| `Entelia.SEL.Witness.AgentWitness.readsOf_outSteps`, `…readsOf_transferSteps` | unused helper | the Agent witness's proofs use `writesOf_*` and `outSteps_kinds`; the two read lemmas are never used | — |
| `Entelia.SEL.Runs.AgenticFiles.unitC`, `boolC`, `optC` | unused helper | serialization codes not needed by the run's file and operation types | — (`natC`, `prodC`, `listSer` kept) |
| `Entelia.SEL.Runs.{AgenticResources,Confinement,Environments,Resolution,Routing,Migration,WorkspaceScopes}.e1n`, `e2n`, `e3n`, `e4n` (eight endpoint abbreviations) | unused helper | names of channel ends the runs never use | — |
| `Entelia.SEL.Runs.{Environments,EnvironmentsAdmin,Forwarding,Migration,RegistryCreate,Resolution}.mk` | unused helper | multiset constructor never used (the runs use `sg`) | — |
| `Entelia.SEL.Runs.Confinement.stateAt_8`, `tr1_prefix` | unused helper | definitional facts not used by the run's theorems (`rfl` where needed) | — |
| `Entelia.SEL.Runs.Recovery.enc_of_decM` | unused helper | the decoder converse is not needed by this run's instance | — |
| `Entelia.SEL.Runs.Recovery.arrived1`–`arrived4`, `Entelia.SEL.Runs.Interaction.arrived1`–`arrived4` | unused helper | intermediate arrival facts not used by the run's commits; no specification row cites them | — |
| `Entelia.SEL.Runs.Routing.cl_prog` | unused helper | the run applies the client's translation directly | — |
| `Entelia.SEL.Runs.Environments.messages` | unused helper | the witness hypothesis `Messages` is not needed by the theorems this run applies (`EnvironmentsAdmin.messages` is used and kept) | — |

39 declarations in total (`removed.json`). No statement of a retained declaration changed. The uses of the five redundant lemmas now refer to the retained lemma; only proofs changed, and one import was added (`Proofs/ToolRecord.lean` imports `Entelia.Core.Contract.Proofs.CompositionUnit`).

## 3. Renaming (commit B)

Mechanical; no statement, hypothesis or proof changed.

| Before | After | Reason |
|---|---|---|
| namespace `Entelia.SEL.Runs.Interaction` (module `Runs/UserInteraction.lean`) | `Entelia.SEL.Runs.UserInteraction` | every other run's namespace is its module name; the longest name becomes 74 characters, inside the axiom gate's one-line limit |

The other SEL names were checked against `CLAUDE.md` and `reports/naming/proposal.md` §2. None was changed:
- **Spec labels.** No library identifier carries a specification label. Suffixes such as `committable_A1` or `agent_conforms_R2` in runs number one executor's commits within one run; they are local notation, not labels.
- **Proof names.** `wellFormed`, `coreRun`, `runHypotheses` and `messages` are lowerCamelCase proofs of structure-valued properties. Core and the CEM name the same proofs this way (`GenericProvider.wellFormed`, `Core.Runs.*.coreRun`). Renaming them in SEL alone would give one concept two names across models.
- **Glossary terms.** "conforms" is used only for commit conformance (`client_conforms`, `ConformingStep`) and "satisfies" only for contracts (`satisfies_contract_throughout`). "Valid" is used only for states, and an acceptance policy is `…Accepts` or `AcceptancePolicy`.
