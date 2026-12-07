# EM naming proposal: notes

Scope: `lean/Entelia/Execution/**`, `spec/execution.md`, `spec/redesign.md`, EM names in `lean/Checks.lean`.
Row table: `naming-em.tsv`, next to this file. In that table, names are relative to `Entelia.Execution`, and `Run.` means `Entelia.Execution.Run`.

## (a) Modules, filenames, namespaces

| Current | Proposed | Why |
|---|---|---|
| `Execution/Witness.lean` | `Execution/GlobalStep.lean` | It defines the concrete step type, `apply`, `LegalStep` and `legalStep_rawStep5`. "Witness" is a leftover from the earlier EM: it witnesses nothing. Elsewhere in the repo "witness" means witness programs and runs (Core), so the old name collides with that meaning. |
| `Execution/Execution.lean` | keep | Holds E2 (actor, `ExecutionPath`, `Execution`). The module `Entelia.Execution.Execution` reads oddly, but the name matches its spec section. Alternative: `Actor.lean`. |
| `Execution/History.lean`, `Commit.lean`, `Statements.lean`, `Worker.lean`, `Run.lean` | keep | Already meaningful. |
| `Proofs/Basic.lean` | `Proofs/StateUpdate.lean` | Contents: `ownerOf`/`payloadOf` after `updatePayload`, `reassign`, `addChannelOrient` and `removeChannel`. |
| `Proofs/Step.lean` | keep | Per-step lemmas. This is unambiguous once `Witness.lean` becomes `GlobalStep.lean`. |
| `Proofs/Exec.lean` | `Proofs/Execution.lean` | Lemmas lifted along an execution: E-T2, E-T3, E-T4, E-C, plus the path identity lemmas. |
| `Proofs/Commit.lean` | keep | E-T1, E-E1. |
| `Proofs/Easy.lean` | `Proofs/Reachability.lean` | Contents: E-A1, E-A2, E-P, generation bounds and record stability along runs (E-D3 part 3). "Easy" says nothing. |
| `Proofs/Valid.lean` | `Proofs/Invariant.lean` | Matches E7 "Invariant": `IdentitiesValid`, `AllocatedBefore`, E-S1, E-S2, E-D1, E-D2. |
| `Proofs/Prov.lean` | `Proofs/Provenance.lean` | Allocated identities denote their steps; E-D3; E-T3 provenance. The path differs from `CEM/Proofs/Provenance.lean`, so the two do not clash. |
| `Proofs/Worker.lean` | keep | |

**Namespaces.** Keep `Entelia.Execution` and `Entelia.Execution.Run`. One option is to rename the namespace to `Entelia.ExecutionMachine` so that `Entelia.Execution.Execution` disappears. I do not recommend it: it touches 68 `open` lines in DEM, CEM and Core for a cosmetic gain.

**Cross-layer exposure.** 68 files in Distributed, CEM and Core use `open Entelia.Execution`. The heavily used names are `e_S2` (17 files), `Cre` (44), `ids` (39), `ownerOf` (37), `applyPath` (35), `TStep` (34), `apply` (28), `EState` (20), `ValidE` (18), `ExecPath` (14), `replay` (14) and `actor` (14). All renames must be applied there in the same mechanical commit.

**Generic theorem names leak through `open`.** Names like `isolation` or `replay_correct` could become ambiguous with a same-named DEM or CEM theorem. That is why EM theorem names carry an object (`execution_isolation`, `context_monotonicity`, `restore_correct`). The coordinator should check the union of all layers' new names for duplicates under `open`. The only base-name overlap with other layers' current declarations was `Reachable` (Foundation `StateMachine.Reachable`). I avoided it by keeping `Reach`.

## (b) Terminology changes in `spec/execution.md`

1. **E4.1 "References" becomes "Allocation identities" (or "Identities").**
   - Prose: "executor reference" becomes "executor identity"; "channel reference" becomes "channel identity" (lines 176–187). Also "resolved reference" in E-D3 (l. 282), "references allocated on a discarded branch" (l. 231), "the reference of its last allocating step" (E-T1, l. 270), the E9 rows (l. 308–309), E12.5 E-SP 4 (l. 496) and the E10 E-L2/E-L5 rows.
   - E4.1 and E4.2 then use one term: identity. A *value* is an executor or channel identity; the *maps* are `Id`/`CId`, called "identities" (Lean `Identities`).
   - Symbols: $\mathit{Ref}_E$ must change. It clashes with Foundation `Ref E`, the endpoint (Def 4.3, glossary row "endpoint"). Proposal: $\mathit{XId}$ and $\mathit{CId}$-values, or simply $\mathit{Id}_U$ / $\mathit{Id}_E$. Keep $\mathit{Cre}$ only if the coordinator wants minimal symbol churn; it is opaque ("creation reference"), so I propose $\mathit{Id}_U$.
   - Constructor symbols: $\mathsf{gen}$ becomes initial and $\mathsf{at}$ becomes allocated, to match Lean `initial`/`allocated`. Suggested symbols: $\mathsf{init}(a)$, $\mathsf{alloc}(\eta,i,n)$.
   - "Genesis" in prose may stay as the name of the initial state. Lean `.gen` meant both genesis (Cre) and generation (Record field), which is fixed by `initial`/`generation`.
   - Rename "E-D3 (reference safety)" to "E-D3 (identity safety)". This matches the existing E8 table row "Identity safety | E-T1, E-D3" and the Lean name `identity_safety`.
   - E0 table, row "Identity: a logical reference in the machine" (l. 17): change to "a logical identity derived from the journal".
   - "the synchronous reference machine" (l. 21) means reference *model* and stays.
2. **"view" becomes "context" (EM).**
   - E-E1 is titled "view monotonicity" (E8 table, l. 275). Rename it "context monotonicity". It states that another executor's context $V_c$ is monotone, which is exactly the E12 "context".
   - The Lean doc comment of `E_E1` says "E-D1 (view monotonicity)". The label is wrong; it should be E-E1.
   - E12.3 says "$\bar V$ is the local view the right holds", which is DEM vocabulary and correct there (glossary: DEM `LocalView`). Keep it, with "local view" referring only to the DEM's $\Lambda$.
   - E12 table: "Context: … D-O". After the Foundation rename (Def 5.2 "accessible state"/"local view" becomes `Context`), cite Def 5.2 as the source.
3. **"recovery" becomes "restore" where only the transition is meant (glossary row restore/recovery).**
   - E8 heading "D. History and recovery" (l. 279) becomes "History and restore".
   - "E-D2 (prefix recovery)" (l. 281) becomes "E-D2 (prefix restore)". It is about the restore transition only.
   - Keep "recovery" in E12.4 "not applied twice in recovery" (l. 455): that means Worker replacement plus re-execution, which is real recovery.
4. **"concrete step" becomes "global step"** in E1 (l. 78) and E6.1 references, if the coordinator keeps `GlobalStep` (see (d)). In any case, change "those of `Witness.lean`" (l. 78) to the new module. Step names in the E1 table stay as spec notation ($\mathsf{comp}$, $\mathsf{dup}$, $\mathsf{xfer}$, $\mathsf{redc}$, $\mathsf{rede}$), or become compute, duplicate, transfer, close, terminate to match the constructors. E2.1 and E2.4 already use "Terminate" and "Close" in prose. I recommend the full words in the table and keeping the rule numbers.
5. **E3 record.** $(\eta_j,\mathrm{cre}_j,\varepsilon_j)$ omits the E12.3 declared context. Write $(\eta_j,\iota_j,\varepsilon_j,\bar V_j)$, with $\bar V_j$ defined only for empty records, or add a forward reference. Use prose "actor identity" for $\mathrm{cre}_j$ (Lean field `actorIdentity`).
6. **Empty commit.** The Lean name changes from `CommitEmpty` to `EmptyCommit`. The spec already says "empty commit", so no prose change is needed.
7. **Stale names in the spec.**
   - E11 (l. 341) mentions `atomicCommits`; Lean has `emCommits`.
   - E10 and E1 mention `Witness`. E10's row says "keep `Witness`". As a historical plan it may stay, but annotate it as "(now `GlobalStep.lean`)".
8. **Correspondence tables to update.**
   - E12.6, every Lean name: `Record.decl`, `CommitEmpty`, `EStep`, `ENStep`/`emNE`, `ctx`, `lastDecl`, `CommitEmptyAt`, `e_SP1..3`, `e_X1_*`, `e_X2`, `e_B*`, `not_executable7`/`executable8` (kept).
   - E11, rows 1 and 3: `legalStep_rawStep5` (kept) and the theorem list.
   - E1: `Witness.lean`, `legalStep_rawStep5`.
   - **Missing:** E8 has no label-to-Lean table. Once labels leave identifiers, a correspondence table is required by the glossary ("labels go in doc comments and correspondence tables"). Add one to E8 or E10:
     - E-A1 `initial_validity`, E-A2 `commit_refines_m5`, E-A3 `ReverseRefinement` (statement only)
     - E-T1 `commit_identities`, E-T2 `execution_isolation`, E-T3 `creation_by_spawn`, E-T3 provenance `executor_provenance`, E-T4 `removal_by_actor`
     - E-C `capability_gain`, E-E1 `context_monotonicity`
     - E-S1 `validity_preserved`, E-S2 `reachable_valid`
     - E-D1 `replay_correct`, E-D2 `restore_correct`, E-D3 `identity_safety` (part 3: `record_determined_by_generation`)
     - E-P `restriction_reachable`
     - E-SP 1–3 `existing_steps_preserved`, `emptyCommit_journal_only`, `resource_states_preserved`
     - E-X1 `executable_after_commit`, `executable_after_empty_commit`, `other_declaration_kept`
     - E-X2 `no_silent_removal`
     - E-B `basis_increases`, `transition_bases_distinct`, `applied_at_most_once`
9. **`lean/Checks.lean`, lines 252–300.** These `#print axioms` lines need the new names: `e_T1..e_P`, `a_T3_prov`, `e_SP*`, `e_X*`, `e_B*`, `Run.final_ids`. `legalStep_rawStep5`, `legalPath_steps`, `legalPath_valid`, `Run.run`, `run_valid`, `name_reuse`, `discarded_unresolved`, `run8_valid`, `executable6`, `not_executable7` and `executable8` stay. Line 252 mentions `Entelia.Execution.Statements`, which stays.
10. **`spec/redesign.md`.** It is a historical rationale and should not be rewritten. Add one line under its title: "Historical; terms as of 2026-12-05. Current terms: executor/channel identity (was creation reference `Cre`/`ChanRef`), context, restore vs recovery; see `execution.md`." It uses $\mathit{ChanRef}$, which was never the Lean name (`CRef`). Its D-R/D-Sim/D-4 material is DEM's.

## (c) Ambiguous concepts: recommendations

- **Execution / commit / record / journal / history.** These are already distinct in the Lean, and the glossary keeps them distinct:
  - An *execution* is `Execution` (E2): a list of steps of one actor between two states.
  - A *commit* is `Commit`: an execution applied to the EM state and recorded.
  - A *record* is `Record`: what the journal stores per commit, namely generation, actor identity, steps and declared context.
  - The *journal* is `J`.
  - A *legal history* is `LegalHistory J`, a property of a journal. Keep "history" only in `LegalHistory` and in "history correctness" (E8).
  - "Retained history" is the DEM/Core per-executor notion; the EM must not use it. E11 already notes that the EM's per-executor history projection was removed.
  - Do not rename `LegalHistory` to `LegalJournal`: the spec name is established and unambiguous.
- **Empty execution vs empty commit vs empty record.** Use "empty execution" for the Worker outcome `()`, "empty commit" for the transition (`EmptyCommit`), and "empty record" for the journal entry. These are consistent in E12; keep them.
- **Restore / recovery.** In Lean, `Restore` names only the transition. Rename E-D2 to "prefix restore" and its theorem to `restore_correct`. Reserve "recovery" for Worker replacement and re-execution (E12.4).
- **Executable.** Keep the name. It is a set or predicate read from `k`, not a guard. In prose always pair it with "selection contract" so readers do not mistake it for a commit premise, as E12.3 already does. Its auxiliary `lastDecl` becomes `lastDeclaredContext`, and the record field `decl` becomes `declaredContext`. "Declared done" is the spec's phrase.
- **Worker outcomes (E12.2 table).** There are four: legal execution, empty execution, illegal execution, failure/no result. Only the first two are transitions. No Lean names are needed (not modelled). Recommend the prose keep "outcome" and avoid "result kinds", which is the old EM's term (E0, l. 5).
- **Context.** Use `context` (Lean def) and the type `Context` (glossary) for $V_a(k)$ and the declared $\bar V$. Do not use "view" in the EM.
- **Proposal and basis.** `CommitAt`, `EmptyCommitAt` and `AppliedAt` are kept. "Proposal" is the E12.4 word, and in the EM it has no Lean type of its own; that is correct.

## (d) Where the glossary looks questionable for this layer

1. **`TStep` becomes `GlobalStep`.**
   - In the EM, the defining property of `TStep` (E1, E6.1, the `Witness.lean` header) is that it is a *concrete* step: every choice is fixed, so replay re-applies it.
   - "Global" only means something by contrast with the DEM's local step. The DEM `LStep` is equally concrete; the real difference is that `TStep` carries executor names.
   - `GlobalStep` is acceptable and I applied it. `ConcreteStep` would match the EM spec without prose changes in E1, but would make "concrete" contrast awkwardly with DEM "local".
   - Recommend `GlobalStep`, with E1 prose changed to "global (concrete) step".
2. **`EState` becomes `ExecutionState`, while the transition relation becomes `EMStep`.**
   - Following the glossary's `DistributedStep` pattern would give `ExecutionStep`. That reads as "a step of an execution", which is the `GlobalStep` concept, so it is a real ambiguity in this layer.
   - I proposed `EMStep` (with `EMStepNonEmpty`, `emNonEmpty`), parallel to the glossary's `CEMStep`.
   - For full symmetry the coordinator could choose `EMState` instead of `ExecutionState`. I kept `ExecutionState` as binding. Flagged for decision.
3. **`ExecutorIdentity` constructors `initial`/`allocated`.** These are fine. Note that CEM `ChannelName` uses the same constructor names for a different type. With dot notation this is harmless, but say so in the glossary so that nobody "unifies" the types.
4. **Structure fields `M`, `J`, `η` of `ExecutionState`.** The convention says lowerCamelCase fields. I kept the spec symbols, as kept notation for the EM state $k=(M,J,\eta)$; they are used everywhere as `k.M`, `k.J`, `k.η`. The glossary's "kept" list should name them explicitly.
5. **`ValidE`.** I kept it as index notation alongside `Valid4`. If the DEM renames `ValidD` or similar to a word, the EM should follow (`ValidExecutionState`). I do not recommend that.
6. **`LocalOp` and `Context` from the Foundation.** The EM uses `LocalView E C` (Foundation) as the type of contexts. After the Foundation renames it to `Context`, the EM changes mechanically: `ctx`, `lastDecl`, `Record.decl`, `CommitEmpty` and `Run.V3`. No EM-specific decision is needed.

## (e) Counts

- Rows: **254**. That is 233 declarations (every in-scope entry of `decls.tsv`, checked for complete coverage), plus 21 fields and constructors (TStep 8, Cre 2, CRef 2, Record 4, EState 3, Ids 2).
- Renamed (new ≠ old): **138**. Kept: **116**.
- Rows by category:
  - keep 122. This includes six rows whose qualified name changes only because the parent type is renamed: `GlobalStep.write`/`read`/`spawn` and `ExecutionState.M`/`J`/`η`.
  - label-name 52 (26 statement defs plus 26 theorems)
  - term-unification 41
  - abbreviation 30
  - convention 6
  - collision 3: `Record.gen` vs `Cre.gen`, and the duplicate `idOK_ids0`/`idOK_ids0'`.
- **Flagged non-naming issues** (report only; no change proposed here, because the rules forbid changing statements in a rename):
  - `idOK_ids0` duplicates `idOK_ids0'`, with a needless `Valid4` hypothesis. A later cleanup could merge them.
  - The `E_E1` doc comment carries the wrong label.
  - E11 refers to `atomicCommits`, which does not exist in Lean.
