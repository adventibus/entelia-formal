# Naming proposal: Entelia-Core programming model and bootstrap programs

Scope: `lean/Entelia/Core/Program.lean`, `Core/Proofs/{Program,History,Paths,User,Root,RootRun,Compose}.lean`, `Core/Admin.lean`, `Core/AdminRun.lean`, `Core/Run.lean`, `Core/Core.lean`, and `spec/core.md` C7, C9, C11, the two renumbering maps (and C12.1, which lists these Lean names). Rows: `naming-core-program.tsv`. This is renaming only: no statement, hypothesis or proof changes.

## (a) Modules, filenames, namespaces

The scope holds two things, and today both sit flat in `Entelia.Core`, next to `Contract/` and `Witness/`:
1. the Standard Program Model (C9), which is general;
2. the User and legacy Root programs (C11.1, C11.2), which are bootstrap-specific (C7).

| Now | Proposed | Why |
|---|---|---|
| `Core/Program.lean` (`Entelia.Core`, `SProg` namespace) | `Core/StandardProgram.lean`; structure `Entelia.Core.StandardProgram` | the glossary renames `SProg` to `StandardProgram`; "Program" alone clashes with the SEM program `B_τ` / `Instance.program` |
| `Core/Proofs/Program.lean` | `Core/StandardProgram/Proofs/Translation.lean` | P-1 clauses and per-commit expansion are about the translation |
| `Core/Proofs/History.lean` | `Core/StandardProgram/Proofs/History.lean` | P-2/P-6/P-7 over a run's history |
| `Core/Proofs/Paths.lean` | `Core/StandardProgram/Proofs/Paths.lean` (or `Core/LocalPaths.lean`) | general local-execution path lemmas, used by `Witness/*` too |
| theorems of the three files above, now in `Entelia.Core` | `Entelia.Core.StandardProgram.*` (except the generic path and agreement lemmas, which stay in `Entelia.Core`) | the namespace then supplies context, so `core_`/`sprog_`/`chain_` prefixes can go, and dot notation works (`P.history_expansion`, `P.translation_read_handled`) |
| `Core/Admin.lean` (`Entelia.Core`, `Admin` namespace) | `Core/Bootstrap.lean`, namespace `Entelia.Core.Bootstrap`, parameters `Bootstrap.UserRootParams` | "Admin" means three things today: the structure, `H_admin`, and admin-only configuration. The file is the C7 bootstrap's two programs: User (current, C11.1) and Root (legacy, C11.2) |
| `Core/Proofs/User.lean`, `Root.lean`, `RootRun.lean`, `Compose.lean` | `Core/Bootstrap/Proofs/User.lean`, `Root.lean`, `RootRun.lean`, `UserRoot.lean` | avoids `Compose.lean` sitting next to `Contract/Proofs/Composition.lean` (C6.4), which is a different composition |
| `Core/Run.lean` (`Entelia.Core.Run`) | `Core/ProgramRun.lean` (`Entelia.Core.ProgramRun`) | `Run` vs `RunA`–`RunE` does not say what it runs: this is the C9 run (C-L3) |
| `Core/AdminRun.lean` (`Entelia.Core.AdminRun`) | `Core/BootstrapRun.lean` (`Entelia.Core.BootstrapRun`) | the C11.1/C11.2 run (C-L7), User plus legacy Root |
| `Core/Proofs/` vs `Core/Contract/Proofs/` | after the moves, `Core/Proofs/` is empty and is removed | each subject keeps its own `Proofs/` folder: `StandardProgram/`, `Bootstrap/`, `Contract/` |
| `Entelia/Core.lean` | update the imports only; no declarations | |
| `Checks.lean` | rename the `#print axioms` lines 438–484 to match | Lean gate |

The `Bootstrap` theorems that are not inside `UserRootParams` (`user_retention`, `root_ownership_consistency`, `root_discovery`, `user_live_retains_e0`, `root_configuration_endpoint`, `e0_writes_by_user`, `request_provenance`, `root_names_unique`) go in `Entelia.Core.Bootstrap`. The generic helpers stay in `Entelia.Core`: `ReadOrCompute`, `localExecutionPath_*`, `execPath_*`, `applyPath_*`, `rpath_*`, `steps_mono`, `prefInv_mem`, `wr*/rd*`, `StepConformsTo`.

Dependencies on other inventories. Several of my theorem names contain lower-layer identifiers: `LExecPath`, `RPath`, `ExecPath`, `applyPath`, `PNames`, `Canonical`, `lpriv`, `PrefInv`, `wrP`/`rdP`/`wrJ`/`rdJ`, `GStepL`, `CSStepL`, `TStep`, `rede`.
- I assumed `LExecPath` becomes `LocalExecutionPath`, hence `localExecutionPath_*`.
- I assumed `TStep` becomes `GlobalStep`, hence `GlobalReadOrCompute`.
- Every other lower-layer token is kept as it is today. If another inventory renames one, the matching token in my names follows mechanically.

## (b) `spec/core.md` changes in scope

**C9.**
- Heading and prose: "Standard Program" stays. `SProg` becomes `StandardProgram` wherever Lean is cited.
- C9.2 signature line: `View × X × Event × X` becomes `LocalView × X × InputEvent × X`, and `LStep*` becomes `LocalStep*` (glossary). The symbols X, S, D, Init, Admit, H, T, Rest, R_h, R_t, enc and π stay. In the "control state S" sentence, name the Lean projection `control`.
- "Decoded" (x is decoded from the data) matches the Lean field rename `get → dec`.
- C9.3: "a legal local execution (LExec)" becomes "(LocalExecution)". The clause list cites "`LView.Agree`", which becomes `LocalView.Agree`. The "(step)" case: see (c).
- C9.4 table, Source column:
  - P-1: `programs_of_wellFormed`, `keptFor_of_wellFormed` (`translation_agree_iff`, `translation_legal`, `translation_keeps_type`, `translation_spawns_typed`). Hypothesis `WellFormed`.
  - P-2: `commit_expansion` with `expansion_follows_graph`, `expansion_refines`; over a run `history_follows_graph`, `history_refines` (from `history_expansion`, `history_expansion_cem`). Hypotheses `WellFormed`, `FollowsGraph`, `InitAgree`.
  - P-3: `translation_read_handled`.
  - P-4: `FollowsGraph.h_graph`, `history_follows_graph`.
  - P-6: `expansion_preserves_invariant`, `history_preserves_invariant`.
  - P-7: `history_expansion`.
  - The closing review paragraph: `Graph` becomes `FollowsGraph`, `core_history` becomes `history_expansion`, and `lean/Entelia/Core/Run.lean` becomes `Core/ProgramRun.lean`.
  - Keep `state_follows_graph` / `Phi_restores` as quotations of the earlier model. `history_follows_graph` is its run-level counterpart; say so in the doc comment.
- C9.4's word "expansion" is now the Lean `Expansion` (was `Chain`). The C12.1 text "a chain of handler and transition edges" becomes "an expansion".
- "Private data" in C9.2/C9.3: see (d).

**C11.1 (User).**
- Prose already says "administrative items" (Lean `AdminItem`).
- `regVia(n,p)` can stay as spec notation, with a correspondence-table entry for `AdminItem.registerVia`. Otherwise rename the notation to `registerVia`. Recommend: keep the notation and record the correspondence.
- Retention and request provenance should cite `user_retention`, `user_live_retains_e0`, `user_provenance`, `e0_writes_by_user` and `request_provenance`.

**C11.2 (legacy Root).**
- "`AdminRun` keep their statements" becomes "`BootstrapRun`".
- Guarantees should cite `root_ownership_consistency`, `root_configuration_endpoint`, `root_names_unique`, `root_admin_only_configuration` and `root_discovery`.
- `RegisterAllowed` stays.
- "CEM's `Registry` program" and `c_registration`/`c_discovery` follow the CEM inventory.

**C11.3 (legacy Generic Provider).** No Lean of mine. It cites `c_provision`, `Provider.childHeld_owner` and `provisioning_correctness`, which follow the Contract/CEM inventories. I suggest no prose change beyond those citations: it is a superseded record.

**C7 (bootstrap).**
- No identifiers.
- Stale wording: "C11.1 and C11.2 give their normative programs". C11.2 is now superseded (Root is the initial instance of C5.1), and C11 is titled "Witness programs". Recommend: "C11.1 gives the User's program; Root's is C5.1, with C11.2 kept as the approved legacy program."
- This is a wording correction, not a rename. Report it before changing it.

**C12.1 table** (Lean modules of C-L1–C-L7).
- Replace every identifier in it with the new names from the TSV: `SProg`, `Intake`, `SProg.B`, `Valid`, `Graph`, `sprog_*`, `chain_*`, `core_*`, `userP`, `rootP`, `userValid`, `rootValid`, `RReg`, `AdminStep`, the `*_run` theorems, and `Run.lean`/`Admin.lean`/`AdminRun.lean`.

**Renumbering maps.**
- Both are historical label maps. Leave them unchanged as records.
- The second (older) map is stale against the first: it sends "SEL13 Phase I steps 1–6, SEL-L1–SEL-L7" to "C9 steps 1–6", which is C12.1 after the reorder, and "former Core C4, C5" to "C4", which is C7 after the reorder.
  - Recommend one sentence above it: "labels as of before the reorder; compose with the map above".
  - Do not edit its rows.
- Do not record Lean renames in a renumbering map. Record them in the correspondence tables (C9.4, C12.1) and, if wanted, in the release notes.

## (c) Ambiguous concepts

1. **handler / transition / intake / rest.** The spec terms are consistent with the Lean (`H`, `T`, `Intake`, `Rest`). The ambiguity is "transition":
   - C9's normal transition `T` is a program edge;
   - EM/DEM/CEM transitions are machine transitions (acquire, commit, restore).

   Recommend: in C9/C11 prose always write "normal transition" or "transition edge", never bare "transition", where machine transitions are nearby. Lean names use `Transition` only inside `StandardProgram`/`Bootstrap` (`RootTransition`, `Expansion.transition`), where it is unambiguous. Also, the C9.3 "(step)" case clashes with local step / global step / CEM step. Recommend calling it "a step of the translation" in prose, which matches Lean `Translation`. Label change optional.
2. **program vs type vs Standard Program.**
   - SEM: type τ, program relation `B_τ` (Instance field `program`, glossary).
   - The Standard Program `P` is a structure; `B_τ[P]` is its translation. So `SProg.B` becomes `StandardProgram.Translation`, not `program`. Otherwise `P.program` and `I.program τ` would be two things called "program", equal only under `hB`, now `program_eq`.
   - `userProgram`/`rootProgram` are Standard Programs ("the User program", as the spec says). Acceptable, because the spec uses "program" for both and the type distinguishes them.
   - The run-local def `B` becomes `program`, since it is the instance's program field.
3. **Legacy Root (C11.2) vs Root as the initial Generic Registry instance (C5.1, RunA–E).** Two different programs are both called Root.
   - Recommend: the C11.2 program lives only in `Entelia.Core.Bootstrap`, and every doc comment says "legacy Root (C11.2)".
   - Open question for the user: should the identifiers also say so (`legacyRootProgram`, `LegacyRootRequest`, ...)? The spec heading calls it "the legacy instance", which argues for yes. Against: it lengthens 20+ names, and the namespace plus doc comments already separate the two.
4. **"Admin".** Renamed away from the structure (`UserRootParams`) and from `AdminStep` (`UserRootStep`). It is kept where it means administrative input: `AdminItem`, `root_admin_only_configuration`, `H_admin`.
5. **`FollowsGraph` and P-4.** P-4 is "by definition `Graph.h_graph`". After the rename the C9.4 row reads `FollowsGraph.h_graph`; no separate theorem.
6. **Duplicates kept by this proposal.** Fixing these would change statement forms or layers, so they are flagged for later only:
   - `Star` duplicates `StateMachine.Steps ⟨R⟩` (Foundation M0). Replacing it changes the statement form of P-2, so it is only renamed (`ReflTransGen`).
   - `agree_symm` appears three times: here, as a local in `Specialized/Run.lean`, and as `agree_symm'` in `CEM/Run.lean`. A single `LocalView.Agree.symm` belongs in the DEM; that is a DEM change for the DEM inventory, so only flagged.
   - `steps_mono` is about Foundation `Steps`, and `execPath_append`/`applyPath_append` about EM paths, yet they are defined in Core and used by Core Contract proofs. Their home is lower; moving them is not renaming. Flag only.

## (d) Where the glossary looks wrong or underspecified here

1. **"private data → data" in prose.** The field rename `priv → data` is right. But in C7 ("no other executor can change $u$'s private data (Theorem 5.10)") and C11.1 Limits ("no access to other executors' private data"), "private" is the claim itself (isolation). Recommend the glossary say: the field and the general term are `data`; "private data" stays in prose where privacy is asserted.
2. **SProg fields.** Not decided by the glossary. My decisions:
   - keep the spec's symbols `X`, `Init`, `Admit`, `H`, `T`, `Rest`, `Rt`, `Rh`, `enc`, and `e0`, `init` in the params;
   - rename the non-spec abbreviations `Ctl/ctl → Control/control`, `In → Input`, `get → dec`.
   - `dec` was chosen over `decode` to pair with the spec's `enc` and with `Instance.dec` (the same concept, one level up: one term per concept). The Bootstrap params follow the same scheme: `userEnc/userDec`, `rootEnc/rootDec`, `requestEnc/requestDec`.
3. **Field case.** "Fields: lowerCamelCase" conflicts with Type- and Prop-valued fields that are spec symbols (`X`, `Init`, `H`, `T`, `Admit`, `Rest`). Recommend the glossary allow spec-symbol fields to keep their case. Proof fields of Prop structures (`WellFormed.h_agree`, `FollowsGraph.t_graph`) stay snake_case like theorems; hence `noRead → no_read`.
4. **`Translation` (UpperCamel) vs Instance field `program` (lowerCamel).** Both follow the conventions (Prop-valued def vs field), but `I.program τ = P.Translation` looks asymmetric. Acceptable; noted for the reviewer.
5. **Layer suffixes.** The glossary forbids layer prefixes. `history_expansion_cem` keeps a `_cem` suffix because it distinguishes the run kind (conforming CEM run vs DEM run) inside one namespace. That is consistent with the rule's intent; noted in case the reviewer prefers `history_expansion_of_cemRun`.

## (e) Counts

- Rows: 435 (404 declarations plus 31 fields and constructors). `Entelia/Core.lean` has no declarations.
- Old ≠ new: 421 rows, because of namespace moves. 182 of them change the short name.
- By category:

| Category | Rows |
|---|---|
| keep | 253 (mostly run-local names: 149 in AdminRun, 67 in Run) |
| abbreviation | 58 |
| term-unification | 58 |
| convention | 37 |
| label-name | 27 |
| collision | 2 (`SProg.Fin` shadows Lean `Fin`; `Job` vs `Witness.Job`) |

- Per file (non-keep rows):

| File | Non-keep rows |
|---|---|
| Program | 21 |
| Admin | 18 |
| Proofs/Program | 18 |
| Proofs/History | 13 |
| Proofs/Compose | 13 |
| Proofs/User | 10 |
| Proofs/Root | 10 |
| Proofs/Paths | 8 |
| Proofs/RootRun | 4 |
| Run | 19 |
| AdminRun | 48 |

- Label-name theorems (spec label, then new name):

| Label | New names |
|---|---|
| P-1 | `programs_of_wellFormed`, `keptFor_of_wellFormed`, `translation_agree_iff`, `translation_of_agree`, `translation_legal`, `translation_keeps_type`, `translation_spawns_typed` |
| P-2 | `expansion_follows_graph`, `expansion_refines`, `history_follows_graph`, `history_refines` |
| P-3 | `translation_read_handled` |
| P-6 | `expansion_preserves_invariant`, `history_preserves_invariant`, `root_names_unique` |
| C9.4 / P-7 | `commit_expansion`, `history_expansion`, `history_expansion_cem` |
| C11.1 | `user_retention`, `user_live_retains_e0`, `e0_writes_by_user`, `request_provenance` |
| C11.2 | `root_admin_only_configuration`, `root_ownership_consistency`, `root_configuration_endpoint` |
