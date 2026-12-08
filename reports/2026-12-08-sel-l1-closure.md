# SEL L1 definition closure and theorem statements

**2026-12-08, `docs/sel-spec`, base `8ffaf0e`.** This record follows the review of `8ffaf0e`. It covers:
- a semantic check of every L1 definition against `spec/sel.md` revision 4;
- the closure items that check produced;
- the Lean statements of the general theorems, in `lean/Entelia/SEL/Statements.lean`.

No proofs. L2 starts only after these definitions and statements are approved. The proofs must then establish the propositions unchanged.

## 1. Definition review

| Item | Finding | Action |
|---|---|---|
| Describing table versus registry table (review 3.1) | `Describing.entry` is a separate function, so a Session's listing table could differ from the table its lookups use | `Describing.TableAgrees entry`: the two tables are equal. It is a condition where the two roles share one program (the Session, SEL-7's hypothesis); Core's registry is unchanged |
| Scope of `ListingContract` (review 3.2) | with a shared call protocol, D1 would require *every* ok-reply through the ends to be a listing | `Describing.listingProtocol`: D1 now applies to the listing class only, meaning ok-replies whose result is a listing. This matches SEL6's text, where D1 is the contract for listing replies |
| Scope compatibility (review 4.1) | it is not part of `Workspace.Contract` | kept out of the contract; an explicit hypothesis of SEL-6 item 5 only |
| Workspace initial state (review 4.2) | SEL7 says "`Init` gives scopes for initial ends only"; L1 had no condition for it | `Workspace.InitialScopes v ends`: the initial scope record names only the given initial ends. With `InitLinked`, those are $\bar q$, the access ends and the handover end. SEL-6 does not need it (§3); L3 and L4 use it |
| Narrowings sharing one allocation (review 4.3) | two keys can be answered with one dup in the same commit. Not across commits: a later dup allocates a fresh name, so it is a different end | **kept** (rule 0). No guarantee needs one channel per request, and attenuation is unaffected. No injectivity condition |
| Requested type versus SEM type (review 5) | `ConfiguredProvider.init` is an arbitrary function, so "Agent" could produce valid Tool data; `TypedInitialData` says only "some type" | `ConfiguredProvider.InitTyped I sem`: each allowed type names an SEM type, and `init` produces data that decodes to that type with an `Init` state. This is SEL9's existing text, "`init_τ(def, N)` a typed initial state of τ" |
| Session data versus Session type (review 5) | `sessionInit` is not linked to the SEM decoder | `SessionProvider.SessionTyped I tS`: a datum that decodes to a Session initial state decodes, in the SEM instance, to the Session type with an `Init` state. This is SEL-1 item 2's existing text |
| Introduction versus repeated replies (review 4.3, closing note) | W0–W3 are stated on `Workspace.Introduces`. Repeated replies are governed by T1 only and need no dup | unchanged (choice (6) of the L1 extension) |
| Contracts versus conclusions (review 6) | no contract contains a theorem conclusion: uniqueness of results (SEL-3), attenuation and origin (SEL-6), and the activation boundary (SEL-10) are statements only | — |
| External hypotheses | $H_{\mathrm{scope}}$, $H_K$, $H_W$, $H_S$, $H_{\mathrm{NR}}$ and the optional patterns have no Lean definition and appear in no statement | — |

**Meaning.**
- `listingProtocol` and `TableAgrees` make SEL6 precise.
- `InitialScopes`, `InitTyped` and `SessionTyped` formalize text the approved specification already has (SEL7 "State", SEL9, SEL-1 item 2).
- No approved definition changes meaning.
- The four answers, briefly:
  - *Why necessary:* without them, the Lean definitions admit the counterexamples in the table.
  - *Why SEL:* each concerns an SEL program's parameters.
  - *Why not derived:* Core's `TypedInitialData` and registry roles do not link SEL's decoders.
  - *What they exclude:* listings of another table; an Agent request that yields another type; initial scopes on foreign names.

## 2. Theorem statements

`lean/Entelia/SEL/Statements.lean` holds propositions only.

| Markdown definition | Lean definition | Markdown theorem | Lean proposition |
|---|---|---|---|
| SEL4 T0–T3, record, empty `Init` | `Tool.Contract`, `Tool.RecordEmpty` | SEL-3 Tool record, items 1–5 | `ToolRecordCorrectness T` (vocabulary: `Tool.IntroducesEntry`, `Tool.IntroducesResult`) |
| SEL3 `KeyedGrounded`, call classes | `KeyedGrounded`, `Call.Protocol` | SEL-4 call correspondence, (C1)–(C3) | `CallCorrespondence ℓ M0 P` |
| SEL7 W0–W3, scopes, compatibility | `Workspace.Contract`, `Workspace.Scopes.Compatible` | SEL-6 scope attenuation, items 1–5 | `ScopeAttenuation W` (vocabulary: `Workspace.SetsScope`) |
| SEL-10 item 1 (a), (b) | — (Core: `RunHypotheses`, `CanonicalNamesAll`; DEM: `Right.observedAt`; CEM: `pathWrites`) | observable write, earliest write | `ObservableWrite ℓ M0` |
| SEL-10 item 1 (c) | `KeyedGrounded` | call and reply in different activations | `CallReplyBoundary ℓ M0 P` |

**Exact form and checks.**
- **History statements (SEL-3, SEL-6)** quantify over every history `h` linked from creation data `v` (`Linked (some v) h`, Core). Every retained history satisfies this (`retained_linked`), restores included, so the statements cover runs without restating them.
  - *Empty histories:* SEL-3 is vacuous, and item 5 requires a last commit; SEL-6 quantifies over commits of `h`.
  - *Ending commits:* conclusions on final states require `finalState`/`finalScopes` to exist, so a commit that ends the executor is excluded, as in the specification.
- **Run statements (SEL-4, SEL-10.1)** assume `RunHypotheses` and `CanonicalNamesAll`, the common setting of SEL0.
  - *Retained commits:* "in $J_t$" is "retained at $t$" (`retainedHistory · (tr.take t)`). The journal at $t$ consists exactly of the retained commits, so commits dropped by a restore play no part.
  - *SEL-10.1, journal positions:* "acquired after the write" is "the writing record is at a journal position below the right's `observedAt`". A restore revokes every right (`DEMStep.restore`), so the journal below `observedAt` is the one observed. The statement uses trace index and journal position, no occurrence identity.
  - *SEL-10.1, message values:* payloads are multisets, and the statements speak of values written and read.
  - *SEL-10.1, own writes:* the reading commit's own writes and the reading executor's records are excluded as writers by hypothesis, as in the specification.
- **Conclusions not assumed.** Each conclusion is absent from the hypotheses:
  - SEL-3: uniqueness, stability and intent first come from T0 and T2 with linkage;
  - SEL-6: origin, attenuation and set-once come from W0, W1 and linkage;
  - SEL-4 and SEL-10.1: the writer and the read call come from G5 and keyed grounding.
- **Non-vacuity.** The hypotheses are satisfiable:
  - an empty history, or a Tool with one call answered;
  - a single run with one call and its reply.

  L3 and L4 must apply each proposition with its hypotheses established.

**One difference from the specification's text, for approval.**
- **SEL-3 and SEL-6 without canonical names.** The specification gives SEL-6 "canonical names for $W$", to make "set once" speak of one channel, and SEL13's L2 note said SEL-3 and SEL-6 assume canonical names. The Lean statements drop that hypothesis: T0 and W0 keep entries, and with linkage the introducing or setting commit is already unique. The statements are history-level, while canonical names are a trace-level condition, needed only to read a key or a scoped name as one channel in a run. Dropping a hypothesis makes the theorems stronger. `spec/sel.md` is updated to match (choice (15)).

## 3. Joint realizability and optionality

- The new conditions are on parameters or on commits:
  - `InitTyped`, `SessionTyped`, `TableAgrees` and `InitialScopes` are parameter conditions;
  - `InitLinked` and `TableGranted` are commit obligations.

  The planned witnesses meet all of them by construction:
  - the configured provider builds `init` from SEM-typed constructors and the allocated names;
  - the Session uses one table for both roles;
  - the Workspace's `init` scopes only its handover end.
- No definition or statement constrains programs that do not claim the contract. Every SEL predicate is a hypothesis of a theorem, and none is a condition of a CEM step.

## 4. Gates and non-interference

The four gates pass on this commit (build; 484 axiom reports, only `propext` and `Quot.sound`; no gaps; leanchecker exit 0). `git diff v0.1.0` over `lean/Entelia/{Foundation,Execution,Distributed,Specialized,CEM,Core}` is empty.

## 5. Decisions requested

1. The definition-closure items of §1: `listingProtocol`, `TableAgrees`, `InitialScopes`, `InitTyped`, `SessionTyped`; narrowings may share one allocation within a commit.
2. The five propositions of §2 as the L2 targets.
3. SEL-3 and SEL-6 without the canonical-names hypothesis.
