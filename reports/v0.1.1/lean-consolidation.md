# v0.1.1 consolidation — Lean (Entelia-SEL)

Scope: `lean/Entelia/SEL/**`, `lean/Entelia/SEL.lean`, `lean/Checks.lean`. Foundation, EM, DEM, SEM, CEM and Core are byte-identical to v0.1.0. Baseline: `develop` at `476b37d`.

Section numbers of `spec/sel.md` in this report are those of revision 5 as approved (before the v0.1.1 reordering); `spec/sel.md` SEL24 maps them to the current sections.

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

## 4. Proof and realization simplification (commit C)

| Change | Before | After |
|---|---|---|
| Identity renaming in the view after a commit | `updR_id`, a copy in each of 15 runs | `Entelia.SEL.Runs.viewAfterCommit_id`, generic in names, channels and data (`Runs/Support.lean`) |
| Executability of an executor with no empty record | `executable_of`, a copy in each of 15 runs (two in `Forwarding`) | `Entelia.SEL.Runs.executable_of_no_empty_record` (`Runs/Support.lean`) |

The shared statements are the run copies with the run's concrete `Nat`, `E`, `D` and `M0` made implicit parameters. They are plain lemmas, not a framework, and they use the names that the DEM and CEM runs give the same facts (`viewAfterCommit_id`, `executable_of_no_empty_record`). The 31 run copies are removed (`removed.json`).

**Not simplified, deliberately:**
- `conformingStep_of_not_commit` is three lines per run and is stated over the run's own `ConformingStep`. Sharing it would change every use site's shape for no saving.
- The registry runs' encodings (`encW`/`decW`, `encR`/`decR`, `encφ`/`decφ`) are over each run's own message type. Sharing them would need a parametric encoding framework, which is excluded.
- Run proofs are otherwise left as they are, with no wholesale rewriting.

No hypothesis was removed from a retained statement. No declaration was made `private`: the internal lemmas of the witnesses are cited by the witness proofs of other modules, so `private` would not apply.

## 5. Semantic audit

`reports/naming/audit/compare.py` was run against a dump of every `Entelia` constant at `476b37d`, with `name-map.json`, `module-map.json` (empty) and `removed.json`. The full output is in `audit-result.txt`. The tool compares types, definition bodies, inductive data and axioms; it does not compare theorem proofs.

- **Retained constants:** 0 differ.
- **Missing constants:** the 70 removed declarations, plus 23 compiler-generated auxiliaries of removed declarations (`match_1_1`, `_proof_1`, `_f`), each attributed to its removed parent.
- **New constants:** the two shared run facts and one auxiliary.
- **Result:** PASS.

The lower models are byte-identical to v0.1.0: `git diff v0.1.0` on Foundation, EM, DEM, SEM, CEM and Core Lean is empty.

## 6. Counts

| | 476b37d | after |
|---|---|---|
| SEL Lean lines | 35,936 | 35,712 |
| SEL constants in the dump (generated included) | 14,663 | 14,573 |
| user-declared SEL declarations removed | | 70 (5 redundant, 1 restatement, 64 unused helpers or per-run copies) |
| declarations added | | 2 shared run facts |
| renamed | | 1 namespace (`Runs.Interaction` → `Runs.UserInteraction`) |
| retained statements changed | | 0 |

The SEL library is already lean: definitions, statements, general proofs and witnesses. The audit found no dead or obsolete library declaration beyond those removed. The size of the formalization is in the realization runs, roughly 20,000 of the 35,700 lines. They are explicit traces of 7 to 27 CEM transitions with state encodings and contract applications, and they are reduced here only where that needs no abstraction.

## 7. Gates

`reports/naming/audit/gates.sh` (unchanged), on `chore/v0.1.1` after commit C: build succeeds (164 jobs); `Checks.lean` elaborates with 790 axiom reports, none naming an axiom other than `propext` and `Quot.sound` (two reports removed with their declarations, two added for the shared run facts); no `sorry`, `admit` or `axiom`; `leanchecker` exits 0.
