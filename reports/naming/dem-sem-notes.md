# Naming proposal: DEM (`lean/Entelia/Distributed`, `spec/distributed.md`) and SEM (`lean/Entelia/Specialized`, `spec/specialized.md`)

Companion to `naming-dem-sem.tsv`. Rename only: no statement, hypothesis or proof changes.

## (a) Modules, filenames, namespaces

Namespaces stay as they are: `Entelia.Distributed`, `Entelia.Distributed.Run`, `Entelia.Specialized`, `Entelia.Specialized.Run`.

| Current file | Proposed | Contents / reason |
|---|---|---|
| `Distributed/View.lean` | `Distributed/LocalExecution.lean` | local view, local steps, legality, `LocalExecution`, `LocalExecutionUnderRight`, `Closed`, `Agree`, `AsContext`, `observe`. "View" covers only part of it. |
| `Distributed/Realize.lean` | `Distributed/Realization.lean` | `arrivals`, `ViewRelated`, `RealizationWalk`, `Realize`, `ViewAfterCommit`, `TerminationCondition` |
| `Distributed/Machine.lean` | keep | |
| `Distributed/Statements.lean` | keep | |
| `Distributed/Run.lean` | keep | |
| `Distributed/Proofs/Rights.lean` | keep | D-1, D-2, D-3, D-5 |
| `Distributed/Proofs/Observe.lean` | `Proofs/Observation.lean` | D-O |
| `Distributed/Proofs/External.lean` | `Proofs/OtherCommits.lean` | D-V1 and the Acquire case. "External" collides with external input/ingress (CEM K4, SEM S6). |
| `Distributed/Proofs/Own.lean` | `Proofs/OwnCommits.lean` | D-V2, the walk invariant |
| `Distributed/Proofs/Sim.lean` | `Proofs/Simulation.lean` | D-4. "Sim" is opaque. |
| `Distributed/Proofs/Exact.lean` | `Proofs/TerminationCondition.lean` | D-T exactness. It proves the termination condition necessary. |
| `Distributed/Proofs/Closed.lean` | `Proofs/ClosedViews.lean` | D-I |
| `Distributed/Proofs/Transport.lean` | keep | D-T and the applicable commit ("transport" is the spec's word) |
| `Distributed/Proofs/Empty.lean` | `Proofs/EmptyCommit.lean` | the empty commit and D-W |
| `Specialized/Instance.lean`, `Statements.lean`, `Run.lean` | keep | |
| `Specialized/Proofs/Path.lean` | `Proofs/ExecutionPaths.lean` | lemmas on EM execution paths, realization walks, local execution paths and creation data |
| `Specialized/Proofs/Stability.lean` | `Proofs/Guarantees.lean` | it proves S-1, S-2 and S-3, not only stability |

You also need to update:
- the module doc comments in `lean/Entelia/Distributed.lean` (the chain "View → Realize → Machine → … Proofs (Rights: …; Observe; External; Own; Sim; Exact; Transport)") and `lean/Entelia/Specialized.lean` ("Path", "Stability");
- every file header that cites the old labels or filenames;
- every `import`, including `CEM/` and `Core/` files that import `Entelia.Distributed.Proofs.*` directly. Check with grep: most import only `Entelia.Distributed`.

`lean/Checks.lean`, lines 304–351. These `#print axioms` targets change: `d_O`→`observation_suffices`, `d_1`→`em_projection`, `d_1_reach`→`em_reachable`, `d_2`→`exclusive_rights`, `d_3`→`at_most_once`, `d_5`→`restore_ends_rights`, `d_V1`→`other_commit_keeps_related`, `rel_observe`→`viewRelated_observe`, `d_V2`→`own_commit_keeps_related`, `d_4`→`held_views_related`, `d_T_exact`→`termination_condition_necessary`, `d_T`→`local_execution_realizable`, `d_I`→`closed_observed_view_exact`, `d_T_commit`→`commit_applicable`, `d_T_empty`→`empty_commit_applicable`, `reachD_finInv`→`finiteViewsInvariant_of_reachable`, `d_W`→`held_view_is_context`, `rep_observe`→`asContext_observe`. In `Run`: `term_refused`→`terminate_refused_open_view`, `term_refused1`→`terminate_refused_continued`, `term_ends`→`terminate_ends_right`; the other DEM run names stay. In SEM: `s_1`→`type_stability`, `s_2`→`typed_creation`, `s_3`→`other_executors_preserved`. In `Specialized.Run`: `programs`→`wellFormed`, `sem_run`→`run_conforming`, `typed_run`→`type_stable_after_restore`, `not_conf5`→`executor0_not_conforming`, `changed0`→`executor0_type_changed`, `conf17`→`empty_commit_conforms`; `child_typed`, `child_created` and `others_kept` stay. Line 253 (prose naming `Entelia.Distributed.Statements`) stays.

Dependency order: the DEM's `LView`→`LocalView` is safe only after, or in the same commit as, the Foundation's `LocalView`→`Context`. `Entelia.Distributed` opens `Entelia.Foundation`, so the two names would otherwise be ambiguous.

## (b) Specification text

### `spec/distributed.md`

- **Add a correspondence table to D10** (label → Lean). D-O `ObservationSuffices`/`observation_suffices`; D-V1 `OtherCommitKeepsRelated`; D-V2 `OwnCommitKeepsRelated`; D-T `LocalExecutionRealizable`; D-T exactness `TerminationConditionNecessary`; D-I `ClosedObservedViewExact`; D-T at the DEM `CommitApplicable`; empty commit (D12) `EmptyCommitApplicable`; D-W `HeldViewIsContext`; D-1 `EMProjection`; D-1 corollary `EMReachable`; D-2 `ExclusiveRights`; D-3 `AtMostOnce`; D-4 `HeldViewsRelated`; D-5 `RestoreEndsRights`. Theorems use the snake_case of each.
- **Notation stays.** Keep $\operatorname{LExec}$, $\operatorname{LExec}_n$, $\operatorname{Rel}$, $\operatorname{Arr}$, $\operatorname{Upd}^\rho$, $\operatorname{Observe}$ and $\operatorname{Realize}$ as mathematical notation. Add a notation → Lean column to the same table: `LocalExecution`, `LocalExecutionUnderRight`, `ViewRelated`, `arrivals`, `ViewAfterCommit`, `observe`, `Realize`, plus `RealizationWalk` (the walk) and `LocalView.AsContext` ($\operatorname{Rep}$).
- **$\operatorname{TermSide}$ (D5, D9, D-T, D-T exactness, D12).** Rename the operator to match "the term condition" / `TerminationCondition`, for example $\operatorname{TermCond}$. "Side" is left over from the removed $\operatorname{SideOK}$.
- **D1.** In the component table, $\mathit{Cre}$ means executor identity (glossary: `ExecutorIdentity`). Say "executor identity cre" the first time. The right tuple $(w,x,n,\Lambda,j)$ maps to the fields `holder`, `id`, `count`, `view`, `observedAt`: add this to the table.
- **D2.**
  - The table row "$d$: private data" is the glossary's "data" (field `data`). "Private data" may stay in prose where isolation is the point (S1, Theorem 5.10). See (d).
  - Name the agreement relation: "agree (`LocalView.Agree`)".
- **D3.**
  - "as in Foundation Definition 5.2 (`localOpEnabled_iff_view`)": after the Foundation rename, Definition 5.2 is the *context*. Write "the premises seen from the executor's context" and use the Foundation's new lemma name.
  - The local-step table keeps $\mathsf{comp}$, $\mathsf{dup}$, $\mathsf{xfer}$, $\mathsf{term}$ as notation. State that the Lean constructors are `compute`, `write`, `read`, `spawn`, `duplicate`, `transfer`, `close`, `terminate`.
  - "Local executions under a right": add "(`LocalExecutionUnderRight`)".
  - "closed": add "(`LocalView.Closed`)".
- **D4.** Rename the heading "Local-view relation" to "View relation" (`ViewRelated`), or keep the heading and give the Lean name. Use "arrivals (`arrivals`)".
- **D5.**
  - "A local step $\hat t$ corresponds to a **concrete step** $t$" should read **global step** (glossary `GlobalStep`, ex-`TStep`). Same for "concrete step" in D5 and in the `RealizationWalk` doc comment.
  - "the realization walk" → `RealizationWalk`.
  - "The view after the commit" → `ViewAfterCommit`.
- **D6.** Say "DEM transition (`DistributedStep`)" and $\to_D$ (`AnyDistributedStep`). In $\operatorname{Reach}_D$ (`DistributedReachable`), check the subscript: D6 writes $\operatorname{Reach}_D$ and $\to_D$, but the Lean doc comments write `→_E` and `Reach_E` (Machine.lean lines 208, 220). Use one subscript; D is the right one, since E is the EM's.
- **D8.** The "Empty commit" row cites `d_T_empty`; use `empty_commit_applicable`.
- **D9.** Same notation → Lean pairing. Change "Closed views, $\operatorname{LExec}_n$" only by adding the Lean names.
- **D10 (Lean plan).** It lists `LExec`, `observe`, `Arr`, `Rel`, `UpdR`, `TermSide`, `Closed`, `LExecN`, `ReachD` and the file names `Proofs/Rights`, `External`, `Own`, `Sim`, `Exact`, `Closed`, `Transport`, `Empty`, `Observe`. Update them all to (a).
- **D11.** It cites `Distributed/Statements.lean` and `Distributed/Proofs/` (fine) and the D-labels (fine, as labels).
- **D12.**
  - It cites `NextRight` (kept), `d_T_empty` and `d_W` (renamed), and `Distributed/View.lean` (`lapply`, `Closed`, `LExecN`), `Distributed/Realize.lean`, `Proofs/Closed.lean`, `Proofs/Transport.lean`, `TInv`, `LView.names`, `Foundation/M5_CapabilityMachine.lean` (Foundation agent).
  - `TInv` becomes `TransportInvariant`; `LView.names` becomes `LocalView.KnowsChannel`.
  - `SidePath` is historical (removed), so keep it as history.
  - "Executable_DEM" has no Lean definition: it is written inline as the premises of `acquire` (`right = none`, `Executable`). No rename is needed. Do not introduce a definition (rule 2).

### `spec/specialized.md`

- **Add a correspondence table to S8.1**: S-1 `TypeStability`/`type_stability`; S-2 `TypedCreation`/`typed_creation`; S-3 `OtherExecutorsPreserved`/`other_executors_preserved`. Notation: $\mathcal B_\tau$ → `Instance.program`; $\mathcal B$ → `Program`; clauses 1–4 → `Instance.WellFormed` (fields `observable`, `legal`, `typeKept`, `childrenTyped`); conforming commit → `ConformingCommit`; conforming run → `ConformingStep`, `ConformingReachable`; the initial-state condition → `InitiallyTyped`; "typed initial state" → `TypedInitialData`; creation data → `creationData`.
- **S0.** "$\operatorname{Conforms}_A\Rightarrow\operatorname{Guarantees}_A$" is consistent with the conformance vocabulary. No change.
- **S2.2.** "$\mathcal B_\tau\subseteq\mathit{View}\times\mathit{LocalExecution}$": $\mathit{View}$ is the DEM local view (`LocalView`). Say "local view" once.
- **S2.3.** "SEM's common program relation" → `Program` (dispatch).
- **S2.4, S3.1.** "$\mathrm{Right}(\mathrm{cre})$": cre is an executor identity, as in DEM D1.
- **S4.** The status column cites `s_1`, `s_2`, `s_3`; use the new names.
- **S8.1.** It cites `Instance`, `Instance.Programs`, `SStepL`, `Creates`, `ConfCommit`, `InitTyped`, `creData`, `PInv`; use the new names. In the run paragraph, `not_conf5`, `changed0`, `sem_run` and `typed_run` change; `child_typed`, `child_created` and `others_kept` stay.
- **S8 table.** Files `Specialized/Proofs/` (fine).

## (c) Ambiguous concepts

1. **View / local view / context.**
   - The DEM's $\Lambda=(d,O^\Lambda,h^\Lambda)$ with total $h^\Lambda$ is the *local view* (`LocalView`, held in `Right.view`).
   - The Foundation/EM accessible state with a finite incoming map is the *context* (`Context`).
   - They differ in representation (total vs finite map) and in role (stale observation vs actual state), so two terms are justified.
   - `LocalView.AsContext Λ V` (ex-`Rep`) is the only bridge. Its name says exactly that.
   - In the DEM, "view" alone in prose means local view. In theorem names "view" is used (`held_view_is_context`, `held_views_related`), which is unambiguous inside `Entelia.Distributed`.
2. **Activation / right.**
   - A *right* is state: `Right` in `DistributedState.right`, identified by `Right.id`.
   - An *activation* is a run segment: acquire; commits; ended by release, terminate, revoke or restore. It has no Lean object.
   - Recommendation: "the right's view" and "the right's observation position" whenever state is meant (fields `view`, `observedAt`). Use "activation" only for the segment and in prose about Workers.
   - D-V2 currently says "the activation's own commit". Acceptable, but "own commit (under the held right)" is more exact.
3. **Commit / realization.**
   - A *commit* is the DEM transition label `commit` and the EM `Commit` it projects to.
   - A *realization* is the relation `Realize` between a local execution and a global execution, witnessed by `RealizationWalk`.
   - Keep "realized commit" for the composite. Never call the walk a commit.
   - Theorem names follow this: `local_execution_realizable` (D-T, a statement about realization plus EM commit), `commit_applicable` (DEM transition).
4. **Conformance.**
   - SEM conformance is per commit (`ConformingCommit`), per step for a set A (`ConformingStep`), and per run (`ConformingReachable`).
   - The Core layer's "conforms" (`provider_conforms`, `conformsThroughout_of_commits`) is a program contract along a run, the same idea at a higher level.
   - Keep "Conforming…" as the adjective in every layer, as the glossary says. Do not reintroduce `Conf`.
5. **Type / program / instance.**
   - The *instance* is $(C,\ell,\mathcal T,\operatorname{dec})$ plus the per-type components (`Instance`).
   - A *type* is $\tau\in\mathcal T$ (`I.T`) with its state set `I.S τ`, initial states `I.Init τ` and program `I.program τ`.
   - *The program relation* (dispatch, $\mathcal B$) is `Program I`.
   - *Program well-formedness* (clauses 1–4) is `Instance.WellFormed`, consistent with the glossary's `WellFormed` for Core C9 `Valid`.
   - `TypedInit` and `InitTyped` were two different concepts with permuted words. They become `TypedInitialData` (property of a datum) and `InitiallyTyped` (property of $M_0$ for A).

## (d) Where the glossary looks wrong or incomplete for these layers

1. **`LExecN` → "CommittableExecution" (glossary example). Not adopted; proposed `LocalExecutionUnderRight`.**
   - `LExecN` excludes the empty list (via `LExec`), yet the empty commit is committable (`empty_commit_applicable`). "Committable" would misdescribe it.
   - The D-T-at-the-DEM theorem proves that these executions are committable. Naming the premise "committable" makes `commit_applicable` read as a tautology and hides the result.
   - The spec's own phrase is "local executions under a right", $\operatorname{LExec}_n$.
   - The glossary said "e.g.", so this stays within its latitude. Flagged anyway.
2. **`DStep` (unlabelled $\to_D$) has no glossary entry.** Proposed `AnyDistributedStep`. The EM's `EStep`, the CEM's unlabelled step and the Core run relation should use one pattern. Decide it once across layers: `Any…Step`, or rename the labelled one `…StepL`/`…LabelledStep` and keep `…Step` unlabelled.
3. **`Instance.B` → field `program`, together with `Prog` → `Program`.**
   - The two are told apart only by case (`I.program τ` vs `Program I`).
   - `B` is Prop-valued, so by the stated convention it would be `Program`, which then collides.
   - Acceptable as is. Alternatives: name the dispatch `DispatchedProgram`, or the field `typeProgram`. Open question.
4. **`Right.id`.**
   - Fine for dot notation (`r.id`).
   - Inside `namespace Right`, or under `open Right`, it shadows `_root_.id`. `Realize` uses `id` as the initial renaming, in `Entelia.Distributed`, where it is unaffected.
   - Low risk; `identity` is the fallback.
5. **"private data" → "data".** The glossary maps the *field* to `data`, which is right. In prose, "private data" is the Foundation's term for isolation (Theorem 5.10; SEM S1 rows), so keep that phrase where isolation is meant.
6. **Constructor renames (`term`→`terminate`, `dup`→`duplicate`, `xfer`→`transfer`, `comp`→`compute`) for `LocalStep` only.**
   - The realization table pairs them with `TStep`/`GlobalStep` constructors `comp`, `dup`, `xfer`, `rede`, `redc`.
   - The glossary does not say whether `GlobalStep`'s constructors change. They should change consistently, or the D5 correspondence reads `.compute ↦ .comp`.
   - The theorem names that mention them follow: `realizationWalk_terminate`, `terminate_refused_open_view`. Run names `path_rede_gone` and `idPath_exec_cases` depend on the EM's choice.
7. **Layer words in `DistributedReachable` and `distributedInit`** (not in the glossary). The "no layer prefix" rule targets theorems. These are definitions that sit next to opened `Execution.Reach` and `Execution.init`, so a bare `Reachable`/`init` in `Entelia.Distributed` would be ambiguous in files that open both. The choice also matches `DistributedState`/`DistributedStep`.
8. **`DistributedState.k`.** Kept: the spec symbol, like `ExecutionState`'s `M`, `J`, `η`. If the EM agent renames those fields, revisit for consistency.

## (e) Counts

- In-scope declarations: 350 (DEM 286, SEM 64), counting 3 anonymous `MaxNat` instances not listed in `decls.tsv`.
- Renamed: 179 (DEM 134, SEM 45). Kept: 171, mostly run-local objects and `stepN` facts in `Distributed/Run.lean`.
- By category (declarations only):

  | Category | DEM | SEM |
  |---|---|---|
  | abbreviation | 69 | 29 |
  | label-name | 34 | 6 |
  | term-unification | 26 | 6 |
  | convention | 4 | 1 |
  | collision | 1 | 3 |

- Field and constructor rows: 21 (`LocalView` 2, `LocalStep` 4, `Agree` 2, `Right` 2, `WalkInvariant` 6, `TransportInvariant` 1, `Instance` 1, `Instance.WellFormed` 3).
- Uses outside the scope (CEM + Core, occurrences), so the rename ripples into other layers' inventories:

  | Name | Occurrences |
  |---|---|
  | `LView` | 360 |
  | `LStep` | 487 |
  | `setAt` (kept) | 171 |
  | `DState` | 103 |
  | `observe` | 79 |
  | `DStepL` | 74 |
  | `lapply` | 65 |
  | `LExecN` | 58 |
  | `creData` | 55 |
  | `dinit` | 45 |
  | `RPath` | 44 |
  | `LExecPath` | 42 |
  | `typeOf` (kept) | 41 |
  | `rn` | 35 |
  | `LExec` | 32 |
  | `d_1_reach` | 31 |
  | `ReachD` | 25 |
  | `Agree` | 25 |
  | `TypedInit` | 19 |
  | `UpdR` | 8 |
  | `StepRel` | 8 |
  | `reachD_simInv` | 7 |
  | `d_V2` | 5 |
  | `d_4` | 4 |
  | `ConfCommit` | 4 |
  | `Rel` | 4 |
  | `Realize` | 4 |

- `lean/Checks.lean`: 48 lines cite DEM/SEM names, 30 of which change.
