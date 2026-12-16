# Completion audit of 0.1.2

Branch `feature/completion-0.1.2`, against the preliminary release of 0.1.2 (tag `v0.1.2`, commit
`a2ff65c`) and `develop` at `a3ee737`.

## Release

| | Final | Superseded |
|---|---|---|
| Commit | `1912d7b5092e3b8f1e1406d00a2583b0ee87205e` | `a2ff65cb28ded744e371e69137746aaa362ce4da` |
| Tag object of `v0.1.2` | `e0d3e3a800ae4044b23573fad2a21e4f7fe90814` | `587b4ba277a34641a07c9b1e58b3bb786438e290` |
| Tree | `5e96379e9a4043cb78db028c791bd77aafc61ab8` | `05c3e257cf54d042c79d91bf5637cc832384f60e` |
| Paper PDF, SHA-256 | `e4e8271441a3c9f5debcaf3c4bf3bdcda6bcf0c0ebf5d1f3762d2b3c07ef9d3b` | `521332ccbdcfa79cdfd28890c36b3d620a3885d85a41883a019c42e3a0021ba4` |

The final tree is that of the audited revision `72d5bdf`. All gates passed on a fresh clone of the tag.

## 1. Scope

No definition, transition, contract or theorem statement was added to or changed in a model. The Lean
files of the Foundations, EM, DEM, SEM, CEM and Core have no difference from `a2ff65c`. Their
specifications differ in tables only: `foundations.md` gains its table of Lean names, and `core.md`
C8.1 a column with the theorems behind C-1–C-7. The SEL contracts are those merged in `a3ee737`.

## 2. Required theorems (`audit/`)

The required names are those of the specifications' label tables; they are not a list kept apart from
the text. `coverage.py` resolves each to a constant of the library and compares it, with a
fingerprint of its statement, with the approved `required.tsv`. The fingerprint covers the type, the value
of a definition and, transitively, the library's definitions in them, not proofs.

Checked: every name exists; every theorem label has a row; no statement differs from the approved
one; and no constant of the library, listed in `Checks.lean` or not, depends on an axiom other than
`propext` and `Quot.sound`. Before, only the theorems listed in `Checks.lean` were checked for axioms,
and a theorem missing from the list was not noticed.

`mutations.py` applies each of these to a copy and requires the library to build and the check to
fail with the right message: a required theorem removed; renamed; given a hypothesis; a definition
under required theorems rewritten; a property stated without proof weakened; a gap in an unlisted
lemma; `Classical.choice` in an unlisted lemma; a new axiom; a theorem dropped from its table; a
label without a row; a row dropped from the approved list.

Limits: the tables say which theorems are required, and a person decides that they are the right ones.
The fingerprint reports any rewriting of a definition, also an equivalent one.

## 3. Witnesses

| Life | Where | Result |
|---|---|---|
| Question: asked, shown, answered, replied, told, released, removed | `Runs/InteractionLifetime.lean`, `lifetime` | SEL10 contract at every prefix; nothing of the question left before its channel closes; then every channel and the service gone |
| Workspace: narrowed, used, handed back, closed, removed | `Runs/WorkspaceLifetime.lean` | SEL11 contract at every prefix; no channel, entry or scope of the narrowed access left |

Every executor of both runs is a typed Standard Program (`programs`), and each of its commits is a
translation of that program. The contract theorems are general (`ReclaimingInteraction.lean`,
`ReclaimingWorkspace.lean`); the runs apply them. No operation or primitive was added.

## 4. A question nobody answers

The existing contracts suffice, so nothing is proposed.

- **An authorized answer.** `lifetime`: the operator, whom the question allows and the external
  authorization lets respond, submits an answer that means withdrawal. Released and removed as any.
- **The end of the service.** `abandoned`: T0 constrains the record at the end of a commit, and the
  commit that ends an executor has none. The service hands its ends back, closes the channels it
  alone holds, and ends in a new activation; the asker spawns another and asks again.

Intent retention is unchanged: a service that continues keeps every unanswered question. The second
way loses the record of an unsettled intent, which is harmless here because a question has no external
invocation. It is **not** claimed for a Tool with external effects.

## 5. Execution vectors

`lean/Vectors.lean` writes CEM runs in the Engine's run-vector format. Every accepted command is
computed by `State.next` (`next_sound`: it is a CEM transition) and every refused one satisfies
`State.refuses` (`refuses_sound`: no DEM transition has its label). What neither decides is not written.

The reference set (40 runs, 2,744 commands) is the same when generated twice and has the 29 situations
listed in `audit/vectors.py`. A throwaway replay in Python, written from the specification, agreed on
every view, record, refusal and final state of it and of 400 further runs (43,831 commands in all).
JSON printing is not proved; that replay is the evidence for it.

Limits: one spawn per commit, canonical names; no refusals for illegal local steps or executors that
are not executable. The format adds `forget`, `final` and `{"refused": reason}`, where the reason is the
failing premise and not an Engine error code. A repeated commit is refused in the model; an Engine
that answers it with the first receipt must be compared accordingly.

## 6. Assumptions, not proved

Worker behaviour and external effects ($H_{\mathrm{NR}}$, $H_{\mathcal F_T}$, $H_W$, $H_{\mathrm{scope}}$ and
the others of SEL21.6), the genuineness of credentials and acknowledgements, durability of the Store,
liveness, availability. Nothing is claimed about distributed write scalability or replicated storage.

Conformance of the Engine, the SDKs and `entelia-sel` to this specification is not part of this audit
and is open: in particular SEL-03 and the outbox of the Interaction service.

## 7. Verification

`reports/naming/audit/gates.sh` on the final revision:

| Gate | Result |
|---|---|
| Build | 218 jobs, exit 0 |
| `Checks.lean` | 1,065 reports, only `propext` and `Quot.sound` |
| Gaps | none |
| `leanchecker Entelia` | exit 0 |
| Coverage | 982 entries, 885 constants, 0 problems; library of 27,067 constants |
| Comparison with the former SEL contracts | exit 0, the same axioms |
| Vectors | deterministic, 29 of 29 situations |

Mutations: 11 of 11 detected, and the unchanged copy passes. The paper builds with no undefined reference. No hosted CI ran.
