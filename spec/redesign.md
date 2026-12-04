# Entelia — Kernel and Engine redesign (proposal)

**Proposal, revised 2026-12-05.** Nothing here is adopted yet. `kernel.md` and `engine.md` stay authoritative until the decisions in R8 are made. Foundation ($\mathsf M_0$–$\mathsf M_5$) is unchanged.

## R0. Diagnosis

The current Kernel defines thirteen result kinds. Seven of them are protocols: $\mathsf{rej}$, $\mathsf{publish}$, $\mathsf{unpublish}$, $\mathsf{endorse}$, $\mathsf{issue}$, $\mathsf{revoke}$, $\mathsf{bind}$. The structural ones ($\mathsf{prov}$, $\mathsf{term}$) are fixed compositions of $\mathsf M_5$ steps. All of them exist because the Kernel had no general notion of an atomic composition: every atomic unit had to be named.

This proposal starts from $\mathsf M_5$ instead. The Kernel adds no operation. It gives meaning to what $\mathsf M_5$ already has:

| Concept | $\mathsf M_5$ | Kernel |
|---|---|---|
| Executor | $a[d]$ with arbitrary data | $a[s,b]$: an immutable type $s$ and changing data $b$ |
| Lifecycle | Spawn copies data; reduction removes a resource | Spawn creates a well-formed executor; termination is the executor's own last step |
| Execution | single reductions | a finite legal path of one executor's steps, taken as one atomic transition |
| History | none | one journal record per execution; replay and prefix restore |

$$D_K\subseteq D_5,\qquad {\to_K}\subseteq{\to_5^{*}}.$$

The Kernel restricts the state space and recognizes certain $\mathsf M_5$ paths as execution units. Root, Providers, requests, registry and authority grants are not Kernel concepts. They are Core protocols, run by executors whose types define them (R5).

## R1. Resource configuration

The state is the $\mathsf M_5$ state $M=(L,o,h,\Gamma)$, with:

- resource coordinates $R_M=A\sqcup P_L$;
- private resources $a[\Gamma(a)]$ and directional resources $p[h(p)]$, all in one commutative monoid $C$.

A channel is notation for its two directional resources, given the topology:

$$e_{ac}[u,v]:=e^+[u]+e^-[v],\qquad o(e^+)=a,\ o(e^-)=c.$$

Two different operations are both written $+$:

- the $+$ between resources is disjoint union of configurations;
- the $+$ inside a resource is the monoid operation.

Access is Foundation Definition 4.7:

$$I_a=\{a\}\sqcup\overline{O_a},\qquad W_a=\{a\}\sqcup O_a.$$

The readable configuration of $a$ is

$$\mathcal R_a(M)=a[\Gamma(a)]+\sum_{p\in O_a}\bar p[h(\bar p)].$$

$a$ appends to its outgoing resources but cannot read them, unless it owns both ends.

## R2. Executor

Fix a set of executor types $S$, a set of creation references $\mathit{Cre}$ (R4.3), and an injective encoding

$$\operatorname{enc}:S\times\mathit{Cre}\times C\hookrightarrow C,\qquad a[s,b]:=a[\operatorname{enc}(s,\mathrm{cre},b)].$$

The creation reference is fixed for the executor's life, like $s$. It is needed because a coordinate $a\in U$ is not an identity: labels may be reused after reduction. History and the Engine's version (R6) are indexed by $\mathrm{cre}$. The notation $a[s,b]$ leaves it implicit.

The Kernel state space is

$$D_K=\{M\in D_5\mid \forall a\in A.\ \exists s,\mathrm{cre},b.\ \Gamma(a)=\operatorname{enc}(s,\mathrm{cre},b)\},$$

with creation references unique among live executors.

**Behaviour.** Each type has one behaviour relation $\mathsf{Beh}_s(b,\varepsilon)$ on its data and an execution $\varepsilon$ (R3). This is the only structure a type has. There is no $B_s$, $I_s$, role or kind.

- **What the Kernel does with it.** It requires the relation at commit and never inspects it otherwise.
- **Default.** $\mathsf{Beh}_s=\top$ gives the pure resource model.
- **Why keep it.** Core needs it: "Root's registry names live executors" or "one outcome per request" are invariants of reachable states only if executors of a type do what the type allows.
- **Selected input.** $\mathsf{Beh}_s$ sees $b$ and the steps, which contain the received values. It does not see unreceived payloads, so selected-input semantics (K1.3) holds by construction.

## R3. Execution

### R3.1 Operations are $\mathsf M_5$ steps

The operations of the Kernel are the concrete $\mathsf M_5$ steps $t$ already in `Witness.lean` (K6.1). Each has an *actor*, determined by the state before the step:

| Step | Kernel name | Actor | Effect |
|---|---|---|---|
| $\mathsf{comp}(a,d')$ | Compute | $a$ | $\ell(\Gamma(a),d')$ |
| $\mathsf{read}(\bar p,u,v)$, $p\in O_a$ | Receive | $o(p)=a$ | $h(\bar p)=u+v\ \to\ u$; $\Gamma(a)\to\Gamma(a)+v$ |
| $\mathsf{write}(p,d,v)$ | Send | $o(p)$ | $\Gamma(a)=d+v\ \to\ d$; $h(p)\to h(p)+v$ |
| $\mathsf{spawn}(a,c,v,e,\sigma)$ | Spawn | $a$ | requires $\Gamma(a)=d+v$; adds $c[v]$ and $e_{ac}[0,0]$ |
| $\mathsf{dup}(a,c,q,f,\sigma)$ | Duplicate | $a$ ($a\sim_q c$) | adds $f_{ac}[0,0]$ |
| $\mathsf{xfer}(p,q,c)$ | Transfer | $o(p)$ ($o(p)\sim_q c$) | $o\to o[p\mapsto c]$ |
| $\mathsf{redc}(e)$ | Close | the owner of both ends | requires both payloads $0$; removes $e$ |
| $\mathsf{rede}(a)$ | Terminate | $a$ | requires $O_a=\varnothing$; removes $a$ |

Receive moves data from a channel into the executor; it is not observation. Observation (R6) changes nothing.

### R3.2 Execution and commit

An execution of $a$ is a finite sequence $\varepsilon=(t_1,\ldots,t_n)$, $n\ge1$, with

$$M_0\xrightarrow{t_1}_5M_1\xrightarrow{t_2}_5\cdots\xrightarrow{t_n}_5M_n,$$

such that:

1. **Single executor.** Every $t_i$ is legal at $M_{i-1}$ and its actor at $M_{i-1}$ is $a$.
2. **Endpoints.** $M_0,M_n\in D_K$, and $\Gamma_0(a)=\operatorname{enc}(s,\mathrm{cre},b)$.
3. **Type and identity preserved.** If $a$ survives, $\Gamma_n(a)=\operatorname{enc}(s,\mathrm{cre},b')$ with the same $s$ and $\mathrm{cre}$.
4. **Birth.** Every executor created by $\varepsilon$ is $c[\operatorname{enc}(t,\mathrm{cre}_c,d)]$ with $t\in S$ and $\mathrm{cre}_c$ the reference this step allocates (R4.3).
5. **Behaviour.** $\mathsf{Beh}_s(b,\varepsilon)$ holds.

$M_1,\ldots,M_{n-1}$ are $\mathsf M_5$ states, not Kernel states. They may hold received values or a staged child, and no other execution starts from them.

$$\frac{\varepsilon\ \text{an execution of}\ a\ \text{from}\ M\ \text{to}\ M'}{(M,J,\eta)\xrightarrow{a,\varepsilon}_K(M',\ J\mathbin\|(\eta,\mathrm{cre}_a,\varepsilon),\ \eta)}$$

The record is the concrete witness, as today; replay re-applies it (K6.4, unchanged).

### R3.3 One actor per commit

A commit fixes its actor. It does not limit the number or kind of steps.

**Why not mix actors.** An $\mathsf M_5$ path may interleave actors ($M_0\xrightarrow{a}M_1\xrightarrow{b}M_2\xrightarrow{a}M_3$), but the Kernel does not accept such a path as one execution.

- **Interaction stays asynchronous.** When $a$ sends to $b$, it changes a resource $b$ can read, but it does not run $b$. Folding $b$'s Receive into $a$'s commit would make $a$ and $b$ one joint actor, and channels would no longer be asynchronous.
- **The Engine can run executors concurrently.** K-T2 (an execution changes the private data of no executor but its actor) holds because of this rule.

A transaction over several executors would be a separate model, with rights to several executors held at once. None is needed now.

**Commit size is a semantic choice.** $\mathsf{Commit}_a([t_1,\ldots,t_4])$ and $\mathsf{Commit}_a([t_1,t_2]);\mathsf{Commit}_a([t_3,t_4])$ are both legal, but they differ:

- the second exposes an intermediate Kernel state to others;
- the second gives a recovery point in between.

The type's behaviour, not the Kernel, decides which one is meant.

### R3.4 What follows without extra rules

Each item below follows from the single-executor condition and step legality alone:

- **Transfer, then Send on the moved endpoint.** Rejected: the actor of that write is the new owner.
- **Spawn, then the child computes.** Rejected: the child is another actor.
- **Terminate, then any step.** Rejected: $a$ no longer exists.
- **Compute by another executor.** Rejected.
- **Order of steps.** The current Kernel's prescribed order (reads, compute, structural steps, cleanup, writes) is no longer prescribed; legality decides.
- **Spawn data.** The data of the new executor must already be in the parent's resource *at the Spawn step*: that is $\mathsf M_5$ rule 5.4. Preparing it (Compute), spawning, then removing the copy (Compute) is one execution. The "strict versus combined" question disappears: any legal order is one execution.
- **Multiple structural steps in one execution.** Allowed: several Duplicates, or Spawn then Transfer then Send.

### R3.5 Compositions that were kinds

| Former kind | Execution of one executor |
|---|---|
| ordinary | Receive*; Compute; Send* |
| provision | Receive*; Compute; Spawn; [Duplicate]; Transfer*; Compute; Send* (the provider's own steps) |
| bind | the intermediary's Duplicate along $a\sim_p c$, then Transfer of the new endpoint along $a\sim_q d$ |
| close | Receive of both directions; Compute; Close |
| termination | Transfer of the last endpoint along itself to its peer; Terminate (the peer later closes the channel in its own execution) |
| reject, publish, issue, … | Receive; Compute; Send (data of Core protocols) |

The atomicity of a binding or a provision comes from the commit, not from a kind.

### R3.6 Units

| Unit | Defined by | Meaning |
|---|---|---|
| Operation | $\mathsf M_5$ | one resource transformation (a concrete step) |
| Execution | Kernel | a legal composition of one executor's operations |
| Commit | Kernel | one execution applied atomically and recorded |
| Activation | Engine implementation | a period during which a Worker holds the right to execute one executor; any number of commits |
| Protocol | Core | an interaction made of executions of several executors |

## R4. Kernel state, history and references

### R4.1 State

$k=(M,J,\eta)$, unchanged. Each record is $(\eta_j,\mathrm{cre}_j,\varepsilon_j)$; the participants are the initiator and the executors it creates.

### R4.2 Restore

Prefix restore with generation increment, $\operatorname{RecoveryAuthorized}$ and $\operatorname{Reach}$ are unchanged (K7.2).

### R4.3 References

An execution can create several executors and channels, and its own data may need to name them, for example a provider storing its child's identity. A reference is therefore

$$(\eta,i,n):\ \text{generation, record index, position of the allocating step in}\ \varepsilon_i.$$

It replaces the eight tags of K2.2.

- **Proposals.** A proposal names the resources it creates by symbolic local names. Commit instantiates them (K1.5): fresh labels and channel names, and the reference of each allocating step.
- **Channel resolution.** $\operatorname{Chan}(k,r)=e$ if step $r$ allocated $e$ and no later step removed it, as K2.3 does now.
- **Creation references.** The creation reference of a spawned executor is the reference of its Spawn step.

## R5. What leaves the Kernel

| Concept | Where it goes |
|---|---|
| Root, $\omega$, control links, registry, binding | Core types. Genesis is any $M_0\in D_K$; Core fixes a genesis with an operator boundary and a Root |
| Provider role, $I_s$ | $\mathsf{Beh}$ of the parent's type decides what it may spawn |
| Requests, outcomes, rejection | Messages; the handler records outcomes in its own data |
| Issuance, revocation, endorsement, $\alpha$, $\mathsf{operate}$ | Capability authority (R7.1); Auth types in Core |
| Recipient acceptance | Dropped: an unwanted endpoint can be handed back along itself |
| Root's participant computation in termination | Gone: no execution changes another executor's private data |

## R6. Engine

The Engine delegates the right to execute and holds the durable state. All of its safety rests on one Kernel theorem (K-E1) and a version.

**Observe.** Observation changes nothing:

$$\operatorname{Observe}(k,\mathrm{cre})=(\mathrm{cre},\operatorname{Ver}(k,\mathrm{cre}),s,b,O_a,\mathcal R_a(M)).$$

**Version.**

$$\operatorname{Ver}(k,\mathrm{cre})=(\eta,\ \text{index of the last record whose participants include }\mathrm{cre}).$$

**Proposal.** A proposal is an execution $\hat\varepsilon$ with symbolic names for what it creates. A Worker builds it with operations on its context (`ctx.receive`, `ctx.spawn`, `ctx.transfer`, `ctx.send`, setting the next state). None of them changes anything until `ctx.commit()`.

**Commit.** If the version still matches and the instantiated $\varepsilon$ is an execution of $a$ from the current state, the Store applies it atomically and durably. Otherwise nothing changes. A successful commit returns the new context, so one activation may commit many times.

**Worker contract.** From a context, a Worker for type $s$ proposes only executions with $\mathsf{Beh}_s(b,\varepsilon)$, whose Receives take values present in the observed payloads.

| ID | Statement |
|---|---|
| E-1 Soundness | Every Engine step is a Kernel commit or restore. |
| E-2 Observation consistency | While the version matches, $b$ is unchanged, observed endpoints are still owned, and observed payloads have only grown (K-E1). A proposal under the Worker contract can fail only on a step whose premise involves another executor's endpoints (the peer of a Duplicate or Transfer). It is then rejected, never misapplied. |
| E-3 Version chain | The commits of one executor form a chain; at most one proposal per context commits. Late and duplicate proposals are rejected. |
| E-4 Restore | Restore increments $\eta$ and invalidates every context. Within one generation, observed endpoints cannot be removed or renamed, so no allocation-identity check is needed. |
| E-5 Store and restart | Atomic conditional apply, durability, and loss of local Engine state at any time; restart reads the Store and takes no recovery action. |

**Implementation choices.** The safety theorems above do not depend on any of the following:

- activations, exclusive execution rights, leases, heartbeats, timeouts, retries and scheduling (exclusive *commit* is E-3; exclusive *computation* saves work);
- whether a Worker runs in process or remotely.

**External effects.** An effectful type commits $\mathsf{Pending}(\mathit{key})$ before the effect and its outcome after it, as two of its own executions. A later activation reconciles a Pending by $\mathit{key}$, as the type's behaviour says. This is the former Start → effect → Done, owned by the type and not by the Engine.

## R7. Theorems

### R7.1 Kernel

| ID | Statement | Proof idea |
|---|---|---|
| K-A1 | A model exists (with $\ell$ admitting every computation) and $M_0\in D_K$ | as now, smaller |
| K-A2 | $k\to_K k'\Rightarrow\pi(k)\to_5^{*}\pi(k')$ | each step is legal: `legalStep_rawStep5` |
| K-T1 Type and identity | a surviving executor keeps $s$ and $\mathrm{cre}$ | commit condition 3 |
| K-T2 Isolation | an execution of $a$ leaves every other existing executor's private data unchanged | per step: only `comp`, `read` and `write` touch $\Gamma$, and only the actor's |
| K-T3 Creation | new executors appear only by Spawn steps of the initiator, well formed | condition 4; provenance back to $M_0$ |
| K-T4 Removal | only the initiator can be removed, and only with no endpoints | `rede` actor and premise |
| K-T5 Preservation | $\operatorname{Valid}_K$ is preserved by commit and restore | far smaller invariant: $D_K$, unique cre, replay, generations, allocation identity |
| K-C Capability | every step uses only endpoints its actor owns at that step; an executor gains an endpoint only by Spawn, Duplicate or Transfer from a connected executor | per step |
| **K-E1** View monotonicity | if $k\to_K k'$ by an initiator other than $a$, then $\Gamma'(a)=\Gamma(a)$, $O_a\subseteq O'_a$, and every $h(\bar p)$ with $p\in O_a$ only grows | per step: only $o(p)$ moves $p$, only the owner of both ends closes, and only $a$ receives on its endpoints |
| K-D1–D3 | replay, prefix recovery, reference safety | as now, with references $(\eta,i,n)$ |

**What becomes trivial.** Realizability (group B) becomes almost empty: an execution *is* its $\mathsf M_5$ path, so no kind-specific witness construction is needed.

**K-E1 in the current Kernel.** It fails only for a child's $\mathsf{term}$ against Root. That case is why `ord_stable` needed extra assumptions.

### R7.2 What is lost

1. **Kernel-atomic authority.** Authority becomes atomic only at an executor that decides and acts in one execution, and through endpoint possession. Revocation that must bind another executor needs a forwarder.
2. **Kernel-level guarantees from Root.** Every executor reachable from Root, registry liveness and one outcome per request become properties of Core types, proved per type under $\mathsf{Beh}$.
3. **Existing proofs.** Every kind-specific proof (K-B1–B4 cases, K-C2, Root and grant clauses of $\operatorname{Valid}_K$) is deleted, not migrated.

## R8. Decisions

| # | Decision | Recommendation |
|---|---|---|
| D1 | Executions are single-executor legal $\mathsf M_5$ paths; no kinds | Yes |
| D2 | Keep one behaviour relation $\mathsf{Beh}_s(b,\varepsilon)$ per type | Yes (default $\top$); without it Core invariants cannot be stated as Kernel facts |
| D3 | $\mathrm{cre}$ inside the encoding, references $(\eta,i,n)$ | Yes; coordinates are not identities |
| D4 | Root, control links, registry and authority leave the Kernel | Yes |
| D5 | Engine: version check only; activations are implementation | Yes |
| D6 | Lean: delete the old Engine, then rebuild the Kernel on `Witness` (most of `Basic`, `Journal`, `Commit`, `Realize*`, `Frame`, `Effect`, `Preserve` is replaced by per-step lemmas), then the Engine | Yes |

Lean stages after the decisions:

| Stage | Work |
|---|---|
| S1 | Delete the old Engine |
| S2 | Actor, execution, commit and record on `Witness`; remove kinds |
| S3 | K-T1–T5, K-C, K-E1 per step, lifted to executions |
| S4 | Replay and restore with new references |
| S5 | Engine (E-1–E-5) |
| S6 | Model and run: a genesis with $\omega$ and a Root type, a provision and a binding as single executions, a Pending/Done tool step, termination, restore rejecting a stale context |
| S7 | Specs, README, axiom audit |
