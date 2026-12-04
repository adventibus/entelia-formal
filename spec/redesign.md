# Entelia — Kernel and Engine redesign (proposal)

**Proposal, 2026-12-05.** Nothing here is adopted yet. `kernel.md` and `engine.md` stay authoritative until the decisions in R7 are made. Foundation ($\mathsf M_5$) is unchanged.

## R0. Diagnosis

The Kernel mixes two kinds of operation:

- **Structural** operations change the shape of the computation: executors, channels and ownership ($\mathsf M_5$ Spawn, Duplicate, Transfer, channel and executor reduction).
- **Protocol** operations give meaning to data: requests and outcomes, rejection, registry, issuance, revocation and endorsement.

Keeping the protocol operations in the Kernel has costs:

- seven of the thirteen kinds exist only for protocols;
- the journal must answer protocol questions (`RequestInfo`, `HasOutcome`, `Registered`, `Issued`, `Revoked`, `Trusted`, `Authorized`);
- the Kernel writes protocol messages ($W_{\mathrm{proto}}$);
- termination needs a second participant (Root's `absorb`).

The Engine then inherits these costs:

- most of the old Engine handled job, attempt and result bookkeeping on top of a Kernel that already decides legality on the current state;
- the Start/Done/Fail model of `engine.md` still adds a durable Running state, which then needs a Fail and a Done/Fail race analysis.

The proposal:

- **Kernel:** keep only the structural operations and the history.
- **Core:** move the protocols there, as specifications of ordinary executors.
- **Engine:** reduce it to observation, a version check and a durable conditional commit.

Each loss of a current Kernel guarantee is named in R6.

## R1. Principle

| Unit | Defined by | Meaning |
|---|---|---|
| Execution | Kernel | One atomic, journaled change: the initiator's own step plus at most one structural operation |
| Activation | Engine implementation | A period during which a Worker computes for one executor; may contain any number of commits |
| Protocol | Core | A pattern of executions among executors: requests, registry, authority, effect intent |

The Kernel defines what one execution may do. The Engine guarantees that every execution it applies is a Kernel execution computed from what is current. A protocol's guarantees belong to the specifications that run it.

## R2. Kernel v2

### R2.1 Data

- **Envelope.** $d=(s,\mathrm{cre},b)$. The authority field $\alpha$ is removed (R2.4).
- **Specification.** $s=(B_s,I_s,\leadsto_s,\mathit{role}_s)$ with $\mathit{role}_s\subseteq\{\mathsf{provider},\mathsf{root}\}$. The $\mathsf{issuer}$ role is removed.
- **Kernel state.** Unchanged: $k=(M,J,\eta)$.
- **Records.** $j=(\eta_j,r_j,w_j,\gamma_j)$, where $\gamma_j$ holds only participants and allocated channels. Records no longer hold request information.
- **Reference tags.** Only $\mathsf{creation}$, $\mathsf{control}$ and $\mathsf{chan}$ remain.
- **Placeholders.** Placeholders and instantiation (K1.5) are unchanged. A specification may name `$creation` or `$chan` in its own outputs, for example in a provider's success message. The Kernel itself writes no protocol message.

### R2.2 Kinds

An execution is $(b,V)\leadsto_s(b',W,\kappa)$. Its witness consists of reads, one computation, at most one structural block, then writes, in that order.

| $\kappa$ | Initiator | Structural block | Footprint |
|---|---|---|---|
| $\mathsf{ord}$ | any live executor | none | $\Gamma(a)$, payloads |
| $\mathsf{spawn}(s',b_0,\beta)$ | role $\mathsf{provider}$ | Spawn $p\to c$ over $e$; if $\beta$, Duplicate $e\to f$ (the parent keeps $f$); if $p\ne\rho$, Transfer $e_p$ to $\rho$ over $p$'s control link | $\Gamma(p)$, new $c$, new channels, moved endpoint, payloads |
| $\mathsf{dup}(q,\sigma)$ | owner of $q$ | Duplicate along $q$ | $\Gamma(a)$, new channel |
| $\mathsf{xfer}(p,q)$ | owner of $p$ | Transfer $p$ along $q$ | $\Gamma(a)$, ownership of $p$ |
| $\mathsf{close}(e)$ | owner of both ends of $e$ | Reduce $e$ after reading both sides empty | $\Gamma(a)$, removed $e$ |
| $\mathsf{term}$ | $c\notin\{\omega,\rho\}$ that owns only its control endpoint | Transfer $q_c$ along $q_c$ to $\rho$; reduce $c$ | $c$, ownership of $q_c$ |

Admissibility rules:

- **`spawn`.** Requires $b_0\in I_{s'}$ and $\mathsf{root}\notin\mathit{role}_{s'}$. Which child specifications a provider may create is decided by its own relation $\leadsto_{s_p}$.
- **Moving endpoints.** Control links and the boundary link of live executors cannot be moved or closed, but they may serve as the connection *along which* something is duplicated or transferred.
- **Removed kinds.** $\mathsf{rej}$, $\mathsf{publish}$, $\mathsf{unpublish}$, $\mathsf{endorse}$, $\mathsf{issue}$, $\mathsf{revoke}$, $\mathsf{bind}$ and $\mathsf{absorb}$.

**Termination.** Termination changes no other executor's data:

- it hands the control endpoint to Root and reduces $c$;
- the control channel is *retired*: both its ends are now Root's, its pending data stay in place, and it is no longer protected;
- Root later reads and closes it with an ordinary $\mathsf{close}$, updating its own data (for example its registry) in that commit.

With this, every commit changes the private data of its initiator only, plus a newly created child.

**Binding** becomes a Root protocol made of two structural commits:

1. Root duplicates along $b$'s control link, creating $f$ between Root and $b$.
2. Root transfers $f_\rho$ along $a$'s control link to $a$.

If Root stops between the two commits, Root holds one more link to $b$, recorded in its own data; nothing else changes.

### R2.3 What stays

- Atomic commit (K1.6), with the prescribed order and a concrete witness.
- Replay, history $H(J,\mathrm{cre})$ and prefix restore with a generation (§6, §7).
- References with allocation identity (K2.2, K2.3), now for three tags.
- Genesis with $\omega$, $\rho$ and the boundary link.
- Control links, so Root reaches every managed executor.
- Selected input (K1.3).
- Provenance: Spawn appears only in $\mathsf{spawn}$.

The obligation groups A, B and D keep their statements. Group B covers six kinds instead of thirteen.

### R2.4 Authority

Authority in v2 is **capability authority**:

- An executor can affect only what it owns or reaches: its own data, its endpoints, and the payloads of those endpoints.
- It gains an endpoint only from a Spawn that creates it, from a Duplicate or Transfer by an executor already connected to it, or from Root's control link at creation.

The Kernel checks ownership atomically at commit. Policy, in the sense of who may create, bind or publish what, is computed by executors: Root, Providers and an Auth executor in Core. Their decisions are enforced by giving or withholding endpoints. Revocation is a forwarder (an executor holding a capability on another's behalf) that stops forwarding; the check-and-act is atomic at the forwarder, because both happen inside one of its executions.

Three theorems replace K-C2:

| ID | Statement |
|---|---|
| K-C2a | **Confinement.** A commit changes only its initiator's data, plus the new child's for $\mathsf{spawn}$; only endpoints its initiator owned at the source; and only the payloads of those endpoints. |
| K-C2b | **Connectivity.** If $a$ owns an endpoint at $k'$ that it did not own at $k$, then a record between $k$ and $k'$ created it for $a$, or moved it to $a$ along a channel $a$ was connected by. |
| K-C2c | **Provenance.** Every executor ever created was spawned by an execution of a provider, back to genesis (K-C1, kept). |

### R2.5 View monotonicity (the theorem the Engine rests on)

The *view* of $a$ is $(\Gamma(a),O_a,\ h(\bar p)\text{ for }p\in O_a)$.

**K-E1.** Let $k\to_K k'$ be a commit whose initiator is not $a$, and let $a$ be live at $k$. Then:

- $\Gamma'(a)=\Gamma(a)$;
- every $p\in O_a$ is still in $O'_a$;
- every incoming payload of $a$ only grows: $h'(\bar p)=h(\bar p)+\delta_p$.

Why: only the owner of $p$ moves $p$; only an owner of both ends closes a channel; only $a$ reads its incoming payloads; and, in v2, termination no longer removes Root's endpoint or rewrites Root's data.

In the current Kernel this fails for exactly one case: a child's $\mathsf{term}$ against Root. That case is why `ord_stable` needed extra assumptions.

Restore can shrink views. It is handled by the generation (R3).

## R3. Engine v2

### R3.1 Observation and version

For an executor with creation reference $\mathrm{cre}$:

$$\operatorname{Ver}(k,\mathrm{cre})=(\eta,\ \max H(J,\mathrm{cre}))\qquad(\text{0 if }H\text{ is empty}),$$

$$\operatorname{Observe}(k,\mathrm{cre})=c=(\mathrm{cre},\operatorname{Ver}(k,\mathrm{cre}),s,b,O_a,(h(\bar p))_{p\in O_a}).$$

The version is the generation together with the index of the executor's last participation in the journal. Neither needs new state: both are read from $k$.

### R3.2 Commit

$$\frac{\operatorname{Ver}(k,\mathrm{cre})=c.\mathit{ver}\qquad \operatorname{CommitOf}_K(k,\hat r,k')}{k\xrightarrow{\ \hat r\ @\ c\ }_E k'}$$

The Store applies this atomically and durably, conditional on the version. A rejected proposal changes nothing.

**Worker contract.** A Worker for specification $s$ returns, from a context $c$, only a proposal $\hat r$ such that:

- $(c.b,V)\leadsto_s(b',W,\kappa)$;
- $\operatorname{dom}V,\operatorname{dom}W\subseteq c.O$;
- each selected $V(p)$ is part of the observed incoming payload of $p$.

### R3.3 Theorems

| ID | Statement | Rests on |
|---|---|---|
| E-1 Soundness | Every Engine step is a Kernel commit or a Kernel restore. | Definition |
| E-2 Observation consistency | If the version still matches, then $b$ is unchanged, every observed endpoint is still owned, and every observed payload has only grown. A proposal that meets the Worker contract therefore satisfies the specification and input premises of K1.6 at commit. It can be rejected only by a premise that depends on another executor's endpoints: the peer of a $\mathsf{dup}$ or $\mathsf{xfer}$, or an endpoint gained before $\mathsf{term}$. It is never misapplied. | K-E1, K1.3 |
| E-3 Version chain | The commits of one executor form a chain, each based on the version the previous one produced. At most one proposal per context commits; a duplicate or late proposal is rejected once anything of that executor has committed. | Ver increases strictly |
| E-4 Restore | A restore increments $\eta$, so it invalidates every outstanding context. Allocation identity of observed endpoints therefore needs no separate check: within one generation, observed endpoints cannot be removed or renamed. | K-E1, K7.2 |
| E-5 Store and restart | Atomic conditional apply; durability of $(k)$; the Engine's local state may be lost at any time, and the Engine restarts from the Store with no recovery action. | Store contract |
| E-6 Stability | An ordinary proposal stays committable while others commit (only its reads grow). The proof generalizes `ord_stable` with the $\mathsf{via}$ and authority assumptions removed, since neither exists in v2. | K-E1 |

### R3.4 What disappears from the Engine

- **Start, Done, Fail, Running, job records, dispatch records, the Done/Fail race.** Safety never needed them: the Kernel judges on the current state, and the version supplies observation consistency.
- **Covers and allocation identity checks.** Replaced by E-2 and E-4.
- **Engine-performed executions and role tables.** Every commit of $a$ is computed by $a$'s Worker. $\omega$'s Worker is the boundary adapter: operator input is $\omega$'s ordinary commits.
- **Activations, leases, exclusivity, heartbeats, timeouts and retries.** These are implementation choices for efficiency. Exclusive *computation* saves work; exclusive *commit* is already E-3. A multi-commit activation is the Worker continuing from the context its last commit returned, so the Store returns $\operatorname{Observe}(k',\mathrm{cre})$ with each successful commit.
- **Synchronous versus asynchronous distinction.** Root's binding computed by an in-process call, and an agent step computed remotely, are the same rule.

### R3.5 External effects: Start/Done as a specification pattern

The reviews' Start → effect → Done is still the right shape where an effect must not be repeated blindly. In v2 it belongs to the effectful executor's specification (Core), as two ordinary commits:

1. $\mathsf{Idle}\to\mathsf{Pending}(\mathit{key},\mathit{req})$, committed before the effect.
2. $\mathsf{Pending}(\mathit{key},\ldots)\to\mathsf{Done}(\mathit{result})$, committed after it.

A later activation that finds $\mathsf{Pending}$ reconciles by $\mathit{key}$: it queries, retries idempotently or records "unknown", as the Tool specification says. An executor with no external effect, such as Root binding, needs no pending state.

This is where the earlier model's job identity, Fail and "the effect between two executions" end up. The Engine stays the same for every executor.

## R4. Core receives

| Moved from the Kernel | Core form | Guarantee, now a property of the specification |
|---|---|---|
| Requests and outcomes ($\mathsf{rej}$, `RequestInfo`, `HasOutcome`) | Messages; the handler records outcomes in its own data | One outcome per request: a local invariant of the handler, since all of its outcomes are its own atomic commits |
| Registry ($\mathsf{publish}$, $\mathsf{unpublish}$, RegisterNew) | Root's data, changed by Root's ordinary commits | Entries name live executors *eventually*; binding a terminated one fails structurally (its control link is retired, so Duplicate has no peer), and Root rejects |
| Binding | Root protocol, two structural commits (R2.2) | Same channels as K4.5 |
| Issuance, revocation, endorsement, operator grants | Auth executor; grants are data whose effect is to give or withhold endpoints and spawn decisions | Atomic at the deciding executor; revocation through forwarders |
| $\mathsf{operate}$ gate | Engine scheduling, or the executor's own data | Not a safety property: not running is always safe |
| Effect intent | R3.5 | Per Tool specification |

## R5. Lean impact

- **Foundation.** Unchanged.
- **Kernel.** Mostly deletion, plus three changed parts:
  - **Deleted:** `Basic` loses `ReqOp`, `Subject`, `Action`, the `issuer` role and seven kinds. `Journal` loses requests, registry and authority. `Commit`, `Realize`, `RealizeKinds`, `Frame`, `Effect` and `Preserve` lose the cases of the removed kinds. Invariant clauses 7–9 go, and clause 6 gains retired control links.
  - **Changed:** the $\mathsf{spawn}$ witness (no service transfer, no grant) and the $\mathsf{term}$ witness (no absorb, no channel reduction).
  - **New:** K-E1 and K-C2a–c.
  - `Model` and `Run` are re-witnessed. Binding in `Run` becomes two Root commits.
- **Old Engine.** Deleted first, so the Kernel can change freely; `c5d5521` preserves it.
- **Engine v2.** One small layer: `Ver`, `Observe`, the commit rule, the Worker contract, the Store, and E-1 to E-6. Most of the work is K-E1, which lives in the Kernel.

Proposed order:

| Stage | Work |
|---|---|
| S1 | Delete the old Engine and get the build green |
| S2 | Reduce the Kernel kinds and journal, and repair the proofs |
| S3 | New spawn and term witnesses; invariant update |
| S4 | K-E1, K-C2a–c |
| S5 | Engine v2 with E-1 to E-6 |
| S6 | Model and run: genesis, provider registration, spawn, binding in two commits, communication, a Pending/Done tool step, termination with a deferred close, restore with a stale context rejected |
| S7 | Specs, README, axiom audit |

## R6. What is lost, stated plainly

1. **Kernel-atomic authority.** Today a provision fails atomically if its grant was revoked a moment earlier. In v2, authority is atomic only at the executor that decides and acts, and through capability possession, which the Kernel still checks atomically. Revocation that must bind another executor's next step needs a forwarder. It is not a journal fact.
2. **Kernel-level request exclusivity, registry liveness and grant attribution.** These become specification properties, proved per Core specification instead of once in the Kernel.
3. **Immediate registry cleanup on termination.** Cleanup is deferred to Root's close of the retired link. Misuse is structurally impossible in the meantime.
4. **Recipient acceptance (`Accepts`).** Dropped: an unwanted endpoint can always be handed back along its own channel. If it is to be kept, it becomes one more premise of $\mathsf{dup}$ and $\mathsf{xfer}$.
5. **Existing proofs.** K-C2 as stated, and every proof case of the seven removed kinds, are deleted, not migrated.

## R7. Decisions needed

| # | Decision | Recommendation | Alternative |
|---|---|---|---|
| D1 | Protocol kinds ($\mathsf{rej}$, registry, $\mathsf{bind}$) leave the Kernel | Yes | Keep $\mathsf{bind}$ as one atomic kind (review 4's "keep") |
| D2 | Authority model | Capability authority (R2.4) | Keep an abstract `Authorized(k, cre, op)` parameter with a non-escalation contract: Kernel-atomic revocation stays, but the contract must be stated without a protocol |
| D3 | Termination | Retire the control link; Root closes it later (no participant computation) | Keep atomic absorb, as reviews 2 and 3 ask |
| D4 | Engine state | None: version check only; Start/Done becomes a Core pattern (R3.5) | Activation records in private data (review 5's Acquire/Release) |
| D5 | Lean | Delete the old Engine first, then reduce the Kernel (R5) | Keep the current Kernel and build Engine v2 only |

D3 and D4 depart from the reviews:

- **D3.** Atomic absorb was needed only because the Kernel owned the registry invariant. Once the registry is Root's data, deferring cleanup is safe, and every commit then has one data-changing participant.
- **D4.** A durable Running or Active state exists only to be cleared by a Fail. A version from the journal gives the same exclusion of late and duplicate results with no state to clear.
