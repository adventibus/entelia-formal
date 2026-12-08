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

## 5. Decisions requested (first round; superseded by §6)

1. The definition-closure items of §1: `listingProtocol`, `TableAgrees`, `InitialScopes`, `InitTyped`, `SessionTyped`; narrowings may share one allocation within a commit.
2. The five propositions of §2 as the L2 targets.
3. SEL-3 and SEL-6 without the canonical-names hypothesis.

## 6. Final statement review (second round, on `64fb83a`)

The review of `64fb83a` compared `Statements.lean` with the approved theorems. Each finding was checked against `spec/sel.md`. All of them hold. The corrections follow; each makes the Lean match the approved text and does not change it.

| # | Finding | Check | Correction |
|---|---|---|---|
| 1 | SEL-4 (C2) required every replier to be one `creS` | The spec's (C2) gives each replier $S$ its own $\operatorname{Acc}_S$, $\operatorname{RS}_S$ and lists "replier changes" among what it covers. The Lean narrowed the theorem | `Acc`, `RS` are functions of the executor; (C2) is `KeyedGrounded` for every writer of a `reply(κ, ·)` through `c̄`; the conclusion gives some `S` with `Acc S`, `RS S` |
| 1′ | SEL-10.1 (c) had the same one-replier hypothesis, over $J$ at $j+1$ | The spec puts (C2) on the earliest writer $j_2$ only, over $J_{j_3}$; and concludes $j_1<j_2<\alpha$ | (C2) on the earliest record of $J_j$ writing $\mu$ through $\bar c$, with its own `Acc`, `RS`; (C3), (C3′) over $J_j$; the conclusion gives $k<k_2<$ `observedAt` with $k_2$ the earliest write (`WritesAt`) |
| 2 | SEL-6 item 5 gave only "within some initial scope" | The spec says: within every scope on the narrowing chain from the initial entry | `Workspace.Narrows` (one link: a commit setting $\mathit{scope}(e')$ by a dup across $e$ with $\mathit{scope}(e)$ in its view); item 5: a chain from an initial entry to $(\bar c,\sigma)$ exists, and $o$ is within every scope on every chain ending there. A history relation read from committed records, no Engine relation |
| 2′ | SEL-6 item 3 lacked $\sigma'\sqsubseteq\mathit{scope}(\bar c)$ | In the spec text and in W3 | added to the conclusion |
| 3 | Uniqueness of a scope entry's setting versus a channel's allocation | Different statements | item 1 now says "the unique commit of $h$ that sets $\mathit{scope}(e)$" (history level, no canonical names). A derived CEM statement says that under canonical names that commit is the only one in the run allocating $e$'s name (W0, G3 `allocated_name_never_reallocated`, `commit_at_most_once`) |
| 4 | `InitialScopes` held vacuously when the scope record does not decode | Yes: `∀ sc, scopeRecord v = some sc → …` | `∃ sc, scopeRecord v = some sc ∧ …`: decoding is part of the initial-state condition |
| 5 | `SessionTyped`, `InitTyped`, `TableAgrees`, `InitialScopes` not in any statement | SEL-1 item 2 claims the Session *type* and SEL-9 the type $\tau$, but their derivations had only `TypedInitialData` (some type); SEL-7's Session part reads contract R's table, while D1 reads `Describing.entry` | SEL-1 (H4) `SessionTyped`; SEL-9 (P6) `InitTyped` and the Workspace sentence with `InitialScopes`; SEL-7's Session part with `TableAgrees`. These hypotheses are needed to derive the claims these statements already make |
| 5′ | `InitTyped` quantified over every definition | Over-constrains providers: definitions `Ok` never admits need no typed data | over admitted configurations only (`P.ok Λ τ d G`) |

**One precision found on recheck (point 7), for approval.**
- **SEL-10.1 (a)'s hypothesis.** The spec said "no commit of $a$ in $J_{j_3}$ writes $\mu$ through $\bar c$". The commit $j_3$ itself is not in $J_{j_3}$.
- *Counterexample:* $a$ owns $c$ and $\bar c$, writes $\mu$ through $\bar c$ and reads it through $c$ in one local execution, and no one else writes $\mu$. Then (a)'s conclusion is false.
- The Lean statement has always excluded the reading commit's own writes. The spec text now says so: "and not the commit $j_3$ itself (an activation reads its own writes)".
- This makes the text precise; it adds no requirement on programs.

**Rechecked and unchanged.**
- `ToolRecordCorrectness`: items 1–5 as in SEL-3. Item 3's $r'=r$ follows from item 1 and needs no separate conjunct.
- `ObservableWrite`:
  - (b) is now an explicit conjunct (the earliest record of $J_j$ writing $\mu$ is below `observedAt`);
  - the hypothesis "no commit of $a$ in $J_j$ writes $\mu$" is stated on the journal records.

**Minimality.**
- No contract is strengthened.
- New hypotheses appear only where a statement already claims what they give.
- `InitTyped` is weakened.
- No Core program is constrained, and no Engine state or rule is added.
- Foundations through Core are unchanged since v0.1.0.

**Decisions requested (replacing §5).**
1. The definitions: `listingProtocol`, `TableAgrees`, `InitialScopes` (with decoding), `InitTyped` (admitted configurations), `SessionTyped`, `Workspace.Narrows`, `WritesAt`.
2. The corrected propositions of `Statements.lean`, as the L2 targets.
3. SEL-3 and SEL-6 without canonical names, with the derived channel-allocation statement.
4. The added hypotheses of the derived statements: SEL-1 (H4), SEL-9 (P6), SEL-7 `TableAgrees`.
5. The SEL-10.1 (a) precision.

## 7. Narrowing relation (third round, on `6053ec5`)

**Finding.** The review of `6053ec5` found that `Workspace.Narrows` accepted any dup across the parent that allocates the new end's name, without tying that dup to a narrowing result for the parent.

**Check (counterexample).** The finding holds.
- SEL-6 is stated over every linked history, without canonical names, so one commit may allocate the same name twice.
- In one commit, $W$ dups across $A$ (scope read-only) allocating $e$, and closes $e$. It then dups across $B$ (scope read-write) allocating $e$ again, introduces $\mathsf{done}(\mathsf{narrow}(\mathrm{rw}),\bar e)$ for $B$, and sets $\mathit{scope}(e)=\mathrm{rw}$.
- W0 and W1 hold, through $B$. The old `Narrows` also gave $(A,\mathrm{ro})\to(e,\mathrm{rw})$.
- Item 5 would then claim that a write through $e$ is within $\mathrm{ro}$, which is false.

**Correction.**
- `Workspace.NarrowsIn cm (e, σ) (e', σ')` is a link in commit `cm`:
  - `cm` introduces $\mathsf{done}(\mathsf{narrow}(\sigma'),\bar e')$ for the parent end $e$, for some key (`Introduces`, as in W0 and W1);
  - it sets $\mathit{scope}(e')=\sigma'$;
  - it dups across $e$, allocating $e'$;
  - it has $\mathit{scope}(e)=\sigma$ in its view.
- `Narrows h` is a `NarrowsIn` link in some commit of $h$.
- Item 1 (origin) now uses `NarrowsIn` as well. Its earlier existential was true but weaker than "a narrowing dup".
- $\sigma'\sqsubseteq\sigma$ is not part of the link. W1, applied to the parent's introduction, gives it: the view's $\mathit{scope}(e)$ is $\sigma$, and the final $\mathit{scope}(e')$ is $\sigma'$.

**Rechecked against the counterexample.**
- $A$ has no narrowing result in that commit, so there is no link from $A$.
- With the correction, item 5 is true for every link, since $\sigma'\sqsubseteq\sigma$ follows from W1.
- A chain from an initial entry exists, by induction over $h$. W0 links each new entry to the narrowing result of a parent whose scope is in the view, and that scope is initial or was set earlier, since entries are kept.
- Compatibility (`le σ' σ → within o σ' → within o σ`) carries $\operatorname{within}$ up each chain.

**Kept unchanged:**
- SEL-6 at history level, without canonical names;
- the derived CEM allocation statement;
- scope compatibility as item 5's hypothesis, and item 5's whole-chain conclusion;
- all other propositions, all definitions outside `Statements.lean`, and Foundations through Core.

No contract, Engine relation or execution rule is added. The four gates pass.

**Decision requested.** The corrected `NarrowsIn`/`Narrows`, and SEL-6 items 1 and 5 using them, together with the decisions of §6.

## 8. Approval

The L1 definitions and theorem statements were approved at `7178f84` (2026-12-08), including `NarrowsIn`/`Narrows` and the decisions of §6. L2 proves the five propositions unchanged, in `SEL/Proofs/`. Any counterexample found during the proofs is reported before the specification changes.

## 9. L2 proofs (2026-12-08)

The five approved propositions are proved at `b609ec6`, unchanged. No definition, statement, hypothesis or lower model changed: since `7178f84` the Lean diff touches only `SEL/Proofs/`, `SEL.lean` and `Checks.lean`. No counterexample was found. The four gates are green, with only `propext` and `Quot.sound`.

| Proposition | Theorem | Proof idea |
|---|---|---|
| `ToolRecordCorrectness` | `tool_record_correctness` | linkage makes each commit's final state the next commit's view; T0 keeps entries and `done` forward; a backward search finds the introducing commit |
| `ScopeAttenuation` | `scope_attenuation` | W0 keeps entries forward; each narrowing link narrows (W1); an invariant gives every entry a chain from an initial scope; under compatibility, `within` follows |
| `CallCorrespondence` | `call_correspondence` | a retained read is a journal read (realization under canonical names); G5 and `originFrom_of_run` give a retained writer; (C2) gives the replier's read of the call; the same step traces it back to a write through `c`, and (C3) fixes `q` |
| `ObservableWrite` | `observable_write` | invariant over held rights (`ViewIncomingWritten`): a message in an endpoint's incoming payload was written through the peer below `observedAt` (at acquire, by G5) or by the right's own executor (own commits, by the local-path lemma, with renaming the identity under canonical names). A read with no own write of `μ` reads from the right's view; the hypothesis excludes own records, so the write is below `observedAt`. (b) follows from (a) |
| `CallReplyBoundary` | `call_reply_boundary` | the earliest write `k₂` (constructive minimum); its retained commit (`originFrom_of_run`); (C2) gives a read of the call at or before it in the replier's history, which is in journal order; G5 on the journal just after that read gives a write of the call through `c` before it, by `a` (C3′), so before `k₂` |

Notes for the review. D-4 (`held_views_related`) is not used: SEL-10.1 needs only the positivity of incoming payloads, not their exact accounting, and no name-reuse argument (G3). The journal order of retained histories is re-derived in `Proofs/` from Core's exported `linkedInvariantAt_step`; Core's `retained_linked` keeps that fact internal. `omega` was avoided where it introduced `Classical.choice`.

