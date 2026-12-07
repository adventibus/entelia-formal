# CEM naming proposal: notes

Scope: `lean/Entelia/CEM/**`, `spec/cem.md`, and the CEM names used by callers (`lean/Checks.lean`, `lean/Entelia/Core/**`, `CLAUDE.md`, `README.md`, `spec/core.md`). The rows are in `naming-cem.tsv` next to this file.

## (a) Modules, filenames, namespaces

| Current | Proposed | Reason |
|---|---|---|
| `CEM/Names.lean` | `CEM/ChannelNames.lean` | holds `ChannelName`, prescribed and canonical names (K3.1, K3.2) |
| `CEM/Machine.lean` | keep | `CEMStep`, `CEMReachable` |
| `CEM/Instance.lean` | keep | `Multiset`, `cemInstance` |
| `CEM/Programs.lean` | `CEM/WitnessPrograms.lean` (or keep it) | K9 programs are witnesses, not normative. The new name keeps them apart from Core's `Witness/Registry`, `Witness/Provider` |
| `CEM/Run.lean`, namespace `Entelia.CEM.Run` | keep | same pattern as `Core/Run*.lean` |
| `CEM/Proofs/Fresh.lean` | `CEM/Proofs/Freshness.lean` | G3 |
| `CEM/Proofs/Transport.lean` | `CEM/Proofs/Realizability.lean` | G2 (prescribed-name realizability). "Transport" is the DEM's name for D-T. Here it is opaque |
| `CEM/Proofs/Preserve.lean` | `CEM/Proofs/NamePreservation.lean` | G4 |
| `CEM/Proofs/Stability.lean` | keep | G6. Same name as the SEM's `Proofs/Stability.lean` |
| `CEM/Proofs/Provenance.lean` | keep | G5 |
| `CEM/Proofs/Registry.lean` | `CEM/Proofs/RegistrationConsistency.lean` | proves an invariant, not a registry. Keeps it apart from `Core/Contract/Registry.lean` and `Core/Witness/Registry.lean` |
| `CEM/Proofs/Compose.lean` | `CEM/Proofs/Composition.lean` | discovery, provisioning and access lemmas. The name `Core/Contract/Proofs/Composition.lean` is in a different directory and namespace |
| namespace `Entelia.CEM.Msgs` | `Entelia.CEM.Multiset` | follows `Msgs` → `Multiset` |

Sections inside files (`section Priv`, `section CoreRun`, ...): rename `Priv` → `Data` and `CoreRun` → `CEMRun`. `CoreRun` is a relic of the time when CEM was called Entelia-Core.

Callers to update with the renames:
- `lean/Checks.lean`: 83 `#print axioms Entelia.CEM.*` lines (352–435). 46 name a renamed declaration: 39 CEM-level and 7 in `Run`.
- `lean/Entelia/Core/**`: 34 files use CEM names. The heaviest are `CStepL` (~165 uses), `Msgs` (~300), `CName` (~63), `Canonical` (~50), `PNames` (~47), `allocName` (~41), `lallocName` (~25), `PrefInv` (17), `GStepL` (11), `CSStepL` (10), `KeptFor` (8), `RegAt` (7), `c_S1` (7), `c_registration` (6), `own_xfer` / `own_dup` / `xfer_peer` / `dup_peer` (6–12 each), `wrP` / `wrJ` / `pl`. These counts come from whole-word grep, so the short names (`pl`, `wr`, `only`) are overcounted.
- `lean/Entelia/Core/Contract/Trace.lean` defines `CanonicalNamesFor` and `CanonicalNamesAll` on top of CEM `Canonical`. With `Canonical` → `CanonicalNames` they read consistently. Changing them is for the Core inventory. One option there is `CanonicalNamesOf cre tr` and `AllCanonicalNames tr`, but they can also stay.
- Docs: backticked CEM Lean names appear 37 times in `spec/cem.md`, 31 in `spec/core.md`, 17 in `CLAUDE.md` and 10 in `README.md`.

## (b) Terminology in `spec/cem.md`

1. **Header paragraph.** It says "its definitions keep their names (`CStepL`, `CReach`, `cemInstance`, `c_…`)". Replace this with a pointer to a K10 correspondence table (item 4).
2. **Headings K0–K11.** Keep the labels and titles. "K3.1 Allocation names from rights" is a good title. In the body, say **channel name** for an element of $E_{\mathrm{CEM}}$, **initial name** for $E_0$, and **allocation name** for $(x,n,i)$, matching the constructors `ChannelName.initial` and `ChannelName.allocated`.
3. **Guarantee names.** Keep the labels and state the meaning next to each one everywhere (table K8, K10, Core):
   - G1 structural safety
   - G2 prescribed-name realizability
   - G3 freshness of allocation names
   - G4 name preservation
   - G5 message provenance
   - G6 type stability for a conforming set (S-1–S-3 with clause hypotheses only where used)

   The composition guarantees "Registration consistency, Discovery, Provisioning, Access" share their names with Core's R-1, R-5 and V-1/V-2 contracts, but the statements differ. Qualify them: "registration consistency of the witness registry (entry ownership)", "discovery by the witness lookup", and so on. The Lean names already avoid Core's theorem names.
4. **Correspondence table.** Add one at the end of K10, in the style of the C12.3 table in `core.md`: label → Lean name.

   | Label | Lean name |
   |---|---|
   | G2 | `prescribed_name_realizability` |
   | G3 | `prescribed_names_fresh`, `commit_at_most_once`, `newly_live_name_cases`, `allocated_name_never_reallocated`, `restore_allocates_nothing`, `AllocationOccurrence`, `allocationOccurrence_name`, `allocationOccurrence_same_position`, `allocationOccurrence_unique`, `allocationOccurrence_of_commit` |
   | G4 | `name_preservation` |
   | G5 | `payload_accounting`, `message_provenance`, `read_occurrences_written`, `payload_provenance` |
   | G6 | `type_stability_of_kept_types` (DEM runs), `type_stability`, `spawned_child_typed`, `commit_preserves_other_executors` |
   | K2.3 | `cemInstance_dec_single`, `cemInstance_dec_iff` |
   | K8/K9 composition | `registry_entries_owned`, `registry_program_entries_owned`, `lookup_connects_requester`, `provision_connects_child`, `provisioned_child_reaches_registry`, `owner_kept_step`, `owner_kept_along_segment` |
   | K-L4 | `Run.*` |

   The "Reading the Lean" bullets (K-L1–K-L4) then use the new names. That includes `pl` / `wrJ` / `rdJ`, which become `payloadAt` / `journalWrites` / `journalReads`.
5. **Glossary terms in prose:**
   - "private data" → "data" (K1 row "Private data change only…", K2.1, K4 Ingress).
   - "$\operatorname{LExec}_n$" stays as notation, but the prose calls it a "committable local execution", matching `CommittableExecution`.
   - `ConfCommit` (K3.2, K11.4) → the SEM's new name (`ConformingCommit` if adopted).
   - "local view" in K1 is right for the DEM view.
   - "commit(cre, w, x, n, ŵ)" keeps its symbols. Describe `cre` as an "executor identity", not a "reference".
6. **K9 prose.** Call the programs the **witness registry program** and the **witness provider program**, and say that in Lean they are `RegistryProgram`, `RegistryStep` and `ProviderStep`. The provider's steps are provision, hand back and terminate (`ProviderStep.handBack`, `.terminate`).
7. **Leftovers from the rename.** "Core runs (`CStepL`)" in CLAUDE.md should read "CEM runs (`CEMStep`)". The section name `CoreRun` in Lean should become `CEMRun`. Labels like "C_Core", "ℓ_Core", "dec_Core" and "E_Core" in Lean comments (`Instance.lean`, `Names.lean`) should be "C_CEM" and so on, as the spec already writes them.

## (c) Ambiguous concepts and recommendations

1. **Channel name, allocation name, channel identity, local name.**
   - `ChannelName` is the actual name $e\in E_{\mathrm{CEM}}$ in the state: `initial e0` or `allocated x n i`. The allocation name comes from the right: $x$ is the right identity, $n$ the commit number, $i$ the step. It is never reused, even across restores (G3).
   - `ChannelIdentity` (EM, formerly `CRef`) is the identity by replay, `at(η,i,n)`, computed from the current journal. It is a different object: it is indexed by generation and record, and a restore can make it denote a different channel.
   - A local name is the name inside a local execution, renamed by ρ. The actual name is the realized one.
   - Recommendation: never call $(x,n,i)$ an "identity". Use "allocation name" only for the `allocated` case. Keep "prescribed names" (the realization contract, K3.1, `PrescribedNames`) separate from "canonical names" (the SDK convention on local names, K3.2, `CanonicalNames`). The first constrains actual names and the second local names. Under both, ρ is the identity (`rpath_id_of_canonical`).
2. **Provenance.** Three uses:
   - G5 message provenance: the occurrence-count identity over the replayed history.
   - Core's consequences of it (`Origin.lean`: `origin_from`, `journal_provenance`, `write_owner`).
   - Core C10.8 "delegation provenance" and H1–H3 (environments).

   Recommendation: "message provenance" means only G5 and the Core lemmas derived from it. The general identity is "payload accounting" (`payload_accounting*`), which holds in any monoid. Core's environment use should always be written "delegation provenance". CEM theorems: `message_provenance`, `read_occurrences_written`, `payload_provenance`.
3. **Registry and provider.** Three objects share the words:
   - (i) **Roles**: in Core, a policy plus a request class (`Role`). CEM says only "roles, not types".
   - (ii) **The CEM K9 witness programs**: minimal, with no contract. Proposed `RegistryProgram` (was `Registry`), `RegistryStep`, `RegistryEntry`, `ProviderStep`, `connectSteps`, `provisionSteps`.
   - (iii) **Core's normative Generic Registry and Generic Provider**: contracts `Registry.Contract` and `Provider.Contract`, witnesses `RegistryParams` and `ProviderParams`.

   Recommendation: CEM prose says "witness registry program" every time. CEM theorems describe effects (`registry_entries_owned`, `lookup_connects_requester`, `provision_connects_child`, `provisioned_child_reaches_registry`). This keeps them clear of Core's `registration_consistency`, `discovery_correctness` and `provisioning_correctness`, which Core files that open `Entelia.CEM` would otherwise see twice. Core's inventory could go further, for example `GenericRegistry.Params` instead of `RegistryParams`, but that is out of scope here.
4. **"Kept" has three meanings.** `KeptFor` (the type is kept: clause 3), `RegKeep` (entries stay owned) and `KeepStep` (an endpoint stays with its owner). Renamed to `TypeKeptFor`, `KeepsEntriesOwned` and `OwnerKeepsStep`.
5. **Executor data.** `lpriv` (data after a local execution) → `dataAfterSteps`, matching `viewAfterSteps`. Lemmas named `…_priv` → `…_data`.
6. **The S-1/S-2 words.** `TypedCreation` (a CEM hypothesis: creations of A are typed in T) is not SEM S-2 "typed creation" (a theorem). So `c_S2` is named `spawned_child_typed`, not `typed_creation`. A theorem `typed_creation` would read as the proof of `TypedCreation`, which it is not. Flag for the SEM inventory: if `s_2` becomes `typed_creation`, the CEM hypothesis `TypedCreation` and the SEM theorem would wrongly look like a pair. Possible fix: rename the CEM hypothesis to `TypedCreationIn` (not proposed in the TSV; decide together with the SEM).

## (d) Where the glossary looks wrong or incomplete for CEM

1. **"Namespaces carry context; the namespace distinguishes same-named properties."** This breaks under `open`. 24 Core files open `Entelia.Specialized`, `Entelia.Distributed` and `Entelia.CEM` together, and Core has its own `registration_consistency`. Same-named theorems in opened namespaces become ambiguous overloads: an error, or fragile elaboration. Proposed rule: names must be distinct across namespaces that are commonly opened together, or callers must qualify. Applied here, `registration_consistency` → `registry_entries_owned`. `CReach` → `CEMReachable` keeps the CEM prefix, as the glossary already does for `CEMStep`. One open conflict remains: `c_S1` → `type_stability` clashes if the SEM's `s_1` gets the same name. The fallback is `type_stability_of_kept_types_cem`, or renaming `g_S1`/`c_S1` as a pair, `type_stability_of_kept_types` and `cem_type_stability`.
2. **Global step constructors.** The glossary renames the `LocalStep` constructors (comp→compute, dup→duplicate, xfer→transfer, term→terminate) but says nothing about `TStep`/`GlobalStep` (`comp`, `write`, `read`, `spawn`, `dup`, `xfer`, `redc`, `rede`). The CEM proposals `ownerOf_apply_compute`, `ownerOf_apply_transfer`, `ownerOf_apply_duplicate` and `L_apply_transfer` assume they are renamed the same way. If not, use `…_comp`, `…_xfer` and `…_dup`. The glossary should decide, including `redc`/`rede`.
3. **No entry for `Msgs`, `CReach`, `RPath`, `UpdR`, `build`, `Realize`.** `Msgs` → `Multiset`, which is exact: finite multisets as lists up to permutation, the free commutative monoid. There is no Mathlib dependency, so no clash. The alternative is `MessageMultiset`, but the type is generic in its element. The `rpath_*` and `updR_*` lemma prefixes, and `build_prescribed`, follow whatever the DEM inventory picks for `RPath`, `UpdR` and `build`.
4. **Duplicates.** `CEM.typeOf_of'` is a verbatim copy of `Specialized.typeOf_of`, and `CEM.newOwner_flip` is a verbatim copy of `Distributed.newOwner_flip`. The glossary allows only renaming, so removing a duplicate needs explicit approval. Otherwise rename the CEM copies (`typeOf_of_dec`, `newOwner_flip_cem`). `agree_symm` has three copies (`Core/Program.lean`, `Specialized/Run.lean`, and `CEM/Run.lean` as `agree_symm'`). A shared `LocalView.Agree.symm` in the DEM would remove them. That is a structural change and is not proposed here.
5. **The `B` field → `program`.** `CEM/Run.lean` has a run-local `def B` (the run's program relation) and a policy `Prov`. Both are spec symbols ($\mathcal B_\tau$, Prov), so I kept them as run-local notation. Only `b_congr` → `program_congr`. If the glossary wants no `B` anywhere, rename to `programOf`.
6. **`LExecN` → `CommittableExecution`.** This is fine for CEM: G2's statement is exactly "every committable local execution under a held right is committed by a CEM step".

## (e) Counts

- Rows in `naming-cem.tsv`: 536, which is 530 declarations (all of `decls.tsv` under `Entelia/CEM/`) plus 6 extra rows: 4 constructors (`ChannelName.initial`, `ChannelName.allocated`, `ProviderStep.handBack`, `ProviderStep.terminate`) and 2 anonymous `Multiset` instances.
- Non-run declarations: 151, of which 136 renamed and 15 kept.
- `Run.lean` declarations: 379, of which 13 renamed. The rest are run-local abbreviations, step witnesses, and theorems that are already semantic.
- Categories over all rows:

  | Category | Rows |
  |---|---|
  | keep | 380 |
  | abbreviation | 93 |
  | label-name | 25 |
  | convention | 19 |
  | term-unification | 16 |
  | collision | 3 (`typeOf_of'`, `newOwner_flip`, `Registry`) |

- Label-name rows: 25, which are the 24 theorems `c_…` and `g_S1`, plus `Canonical` → `CanonicalNames` (the K3.2 spec name).
- `Checks.lean`: 83 CEM lines, 46 to update.
