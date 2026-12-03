# Entelia — Engine

**Runtime specification draft** · Depends on [`kernel.md`](kernel.md).

## 0. Role

Engine denotes the entire runtime realization of Kernel: control plane, Worker dispatch, channel I/O realization, validation, commit, persistence and recovery. A Worker is a physical state machine that executes logical executors. Provider is a role of an executor, not a kind of Worker. The Engine protocol is open to local or remote Worker implementations and independent of their implementation language. A Rust Engine and HTTP/OpenAPI Worker interface are intended implementations, not mathematical axioms.

## 1. Engine and Worker states

### E1.1 (Runtime state)

$$S=(k,W,F,V),\qquad \pi_E(S)=k.$$

$k=(M,J,\eta)$ is committed Kernel state, including the Kernel recovery generation $\eta$. $W$ is the finite set of registered Worker implementations and their supported specifications, $F$ the finite map of in-flight or completed execution attempts, and $V$ runtime version information (committed revision; attempts are stamped with the current $\eta$). These are runtime bookkeeping, not new Foundation resources. A worker's own physical state is modeled separately or included in $W$ when verifying a closed runtime.

### E1.2 (Worker)

$$\mathsf W=(D_W,\delta_W).$$

A dispatch supplies context $c$, and the Worker may take finitely many internal transitions before returning a result $r$:

$$w\xRightarrow{c/r}_W w'.$$

The Worker may block, fail, or be nondeterministic. The Worker implementation supports a specification $s$ if its successful results conform to the corresponding local computation contract, under the stated external assumptions. Engine validates all structural/authority constraints independently; verification of arbitrary semantic computations may require a trusted implementation, verified code, or checkable evidence. Do not claim a universal decision procedure for arbitrary specifications.

### E1.3 (Context and result)

For live, eligible executor $a$:

$$c=\bigl(\Gamma(a),O_a,(h(\bar p))_{p\in O_a}\bigr).$$

Context includes its Kernel envelope (or the permitted projection of it) and only authorized incoming values. A trusted Engine may additionally supply an opaque attempt token and version stamps; they convey no extra logical access. Root/Provider context uses the same interface. No outgoing-only payloads, arbitrary global data, or unrelated private data are exposed. Co-located endpoints have both permissions as specified in M4.

A result is a Kernel proposal $\hat r=(\mathrm{cre}_a,V,b',W,\kappa)$ (K1.2, K1.5): selected input values $V$ per owned endpoint, the new specification state $b'$, outputs $W$ per owned endpoint, and the result kind $\kappa$ (ordinary or a control kind). It may contain placeholders for names and references fixed at commit. No result can assign a new global owner directly or change $s,\alpha,\mathrm{cre}$. The Engine chooses the instantiation $\theta$ at commit: fresh occurrence and channel names in the current source state and the commit's event references (K2.2). Protocol messages (Success, Bound, Reject) are added by the commit rule, not computed by the Worker (K1.6). Binding/Provision and other multi-party protocols are orchestrated as Kernel transactions, not as unrestricted writes by one Worker.

## 2. Registration and dispatch

### E2.1 (Registration)

Runtime registration adds a Worker descriptor to $W$ and binds supported specification versions to an available implementation. It need not change $k$. Logical Provider registration is a Kernel Root operation reached through its boundary channel. A single external registration request may orchestrate both steps. It succeeds externally only when the appropriate Worker and committed Provider registration exist. Registration does not give Worker code operator authority. Dispatch targets logical executors, including Provider executors, not Provider types. Spawned executors are discovered from committed Kernel state; Worker-side registration of a child is a proposal, not an independent creation path.

### E2.2 (Semantic readiness)

$$Ready_K(k,a)\iff\exists k':k\xrightarrow{a}_K k'.$$

The label $a$ denotes an initiating occurrence (for a multi-participant protocol, its designated initiator); it is not an additional Foundation identity. Engine uses a computable, specification-specific readiness predicate or advisory hint $\widehat{Ready}_s(c)$. A sound positive readiness certificate implies a permissible local proposal exists under its current context and any required policy premises; otherwise treat the hint as advisory and validate the actual result. A false hint may postpone an enabled execution. No completeness, fairness or absence of deadlock is assumed.

Evaluate readiness after creation, input arrival, ownership changes, internal continuation, a retry or external adapter input. Incoming data alone need not make a particular specification ready; lack of input need not make it idle. No fixed event-driven lifecycle is imposed on all executors. A waiting executor may retain endpoints. Notifications are runtime hints derived from committed changes, never additional logical data or an alternate channel transport.

### E2.3 (Dispatch)

Choose an eligible occurrence and a compatible Worker; snapshot its local context and record a fresh attempt token $t$, current generation $\eta$, the executor's creation reference and context versions in $F$. Dispatch itself does not consume channel data or modify $k$. The minimal verified implementation uses one active attempt per occurrence. Multiple independent executors may be in flight concurrently. A multi-party transaction must obtain a compatible snapshot and reserve/validate all participating state footprints; no partial transaction is exposed.

## 3. Channel execution and commit

### E3.1 (Data effects)

An owned endpoint $p$ grants read access to $h(\bar p)$ and append access to $h(p)$. Context delivery is read-only. For a current authorized decomposition

$$h(\bar p)=k_p+u_p,$$

a committed read installs $k_p$ through M5 Read (the received value enters private data, then the specification may compute on it). A committed write prepares output in private data then installs

$$h'(p)=h(p)+v_p$$

through M5 Write. All unmentioned coordinates are framed. The generic monoid does not provide a unique subtraction; the witness must supply a valid decomposition. A concrete multiset encoding can use exact message occurrences. Structural transfers move access to the buffers without copying them. Empty-channel reduction uses the Foundation's actual emptiness rule, not a forced garbage collection policy.

### E3.2 (Result validation)

For a proposed attempt result, Engine checks:

1. The attempt exists and is not already consumed, cancelled or stamped with an earlier generation $\eta$.
2. The executor with the same creation reference is still live and the specification version matches.
3. Every selected input is still present, $h(\bar p)=u_p+V(p)$ (K1.3); every endpoint in $V,W$ still denotes the same channel lifetime as in the dispatched context (names may be reused, so compare allocation, not names); the private data the result depends on are unchanged; any structural operation's current prerequisites hold.
4. The result conforms to the local specification (or justified Worker contract), current authority, and the Kernel rule for the proposed operation.
5. Under an instantiation $\theta$, the instantiated witness is a legal M5 path and the commit rule K1.6 holds.

For a minimal implementation, use a global committed revision and compare it with the dispatch revision; reject stale results and retry with a new context. This conservative policy serializes commits, not Worker computation, and is sound because it is stricter than selected-input admissibility. More precise read/write footprint validation is an optimization requiring its own simulation proof, especially for endpoint transfer, grant revocation and multi-party operations. A mere comparison of current occurrence or channel names is insufficient under source-state name reuse.

### E3.3 (Commit)

If validation succeeds with witness $k\to_K k'$, atomically install $k'$ (state and journal record together), advance the committed revision, finalize $t$ and notify affected executors. A duplicate completion must return the existing outcome or be rejected, not commit again. A rejected/stale result, dispatch, cancellation or Worker crash before commit leaves $k$ unchanged. The state/log update and attempt finalization form one logical commit; physical persistence has the additional requirements in §5. Engine must not publish the child of a partial provision or consume input before commit.

### E3.4 (Commit rule)

Let $Current(S,t)$ assert that the active attempt token, generation $\eta$, creation reference and revision match the current runtime. Let $ProposalOK(k,t,\hat r,\theta,k')$ be the verified implementation of the checks of E3.2, yielding a Kernel commit $k\to_K k'$ (K1.6). Then

$$\frac{Current(S,t)\quad ProposalOK(k,t,r,k')}{(k,W,F,V)\to_E(k',W,F[t\mapsto done],advance(V))}.$$

For a failed check, reject/finalize the attempt without changing $k$ (a duplicate already finalized attempt may stutter). Use an indivisible compare-and-commit in the runtime state machine. The validation algorithm is an implementation obligation: proving the soundness of its acceptance criterion must not be replaced by assuming that every Worker result is correct.

### E3.5 (Runtime semantics)

Runtime-only transitions satisfy $\pi_E(S)=\pi_E(S')$. A successful forward commit satisfies

$$\pi_E(S)\to_K\pi_E(S').$$

Consequently, a batch of runtime transitions realizes a finite Kernel execution. Concurrent Worker attempts are interpreted by the order of successful commits. This is logical serializability, not a claim of physical parallel execution of conflicting state updates or exactly-once external side effects.

## 4. Open Worker protocol

The following is a minimal protocol contract; endpoint names and JSON schemas are proposed implementation choices, not a frozen OpenAPI document.

| Operation | Input | Output / contract |
|---|---|---|
| Register | Worker descriptor, supported specification versions, Provider descriptor if applicable | Runtime registration outcome; logical Provider registration remains a Root operation |
| Ready | Authorized local context | Readiness hint or certificate; no state mutation |
| Execute | Attempt token, authorized context | Correlated proposal or execution failure |

The protocol may be implemented by HTTP request/response, polling or asynchronous completion. Engine owns authoritative state and Commit; the Worker does not have a privileged API to mutate arbitrary Kernel data or channels. Authenticated transport and Worker identity are runtime security requirements, not substitutes for application authorization. Worker crash or network retry must not mutate committed logical state. External actions requested by Workers are subject to the separate contract in §5.3. Rust/Python/remote implementations must have equivalent observable logical behavior, not identical internal state.

## 5. Robustness and recovery

### E5.1 (Durability)

Persist committed Kernel state, its journal, the generation $\eta$ (never reused after a crash) and enough attempt/revision metadata to distinguish a committed result from an incomplete attempt. An abstract durable store must implement atomic commit or recovery equivalent to it. A write-ahead log or atomic snapshot is one implementation. No claim of physical storage correctness follows without a storage contract. A crash before durable commit restores the preceding committed state; a crash after durable commit restores the committed successor, including the finalized attempt.

### E5.2 (Restore)

Restore a journal prefix under K7.2; this advances the Kernel generation $\eta$. Invalidate all in-flight attempts stamped with an older generation, even if labels or revision numbers are reused. Restore channel payloads, ownership, registry, authority and histories together. Reconstruct scheduling information from restored state; rebind Worker availability without treating it as Kernel state. Old responses must not be applied to the restored state. A persistent operational audit may retain aborted branches independently of the restored logical history. Snapshots or compressed records may replace replay of full witnesses if they provably reconstruct the same states (K6.2). Restore is a separate runtime transition that projects to Kernel Restore, not a forward-only simulation step.

### E5.3 (External effects)

For external Worker or Tool behavior, model the outside environment $z$ and its transition relation separately. Kernel/Engine rollback restores logical data, not arbitrary $z$. If retry may re-execute an external action, the concrete implementation must declare its contract (read-only, idempotent with a durable key, compensatable, or irreversible/unknown). Recovery cannot silently assert exactly-once execution or undo an irreversible action. Record uncertain outcomes and reconcile or report them before retrying when required. The closed-world recovery theorem excludes external side effects. No external protocol is standardized by this draft.

## 6. Verification obligations

| ID | Theorem |
|---|---|
| E-T1 | Engine initialization projects to valid Kernel initialization. |
| E-T2 | Context contains only the permitted local view, plus runtime metadata with no additional resource access. |
| E-T3 | Dispatch and failed/cancelled/stale/duplicate attempts do not alter committed Kernel state. |
| E-T4 | Successful commit is a valid Kernel transition; concurrent attempts serialize by commit order. |
| E-T5 | Input consumption and output append are accounted for by actual M5 rule witnesses; no outgoing-only read. |
| E-T6 | Worker registration cannot bypass logical Provider registration, authority or Spawn. |
| E-T7 | At most one committed transition per attempt; generation and creation-reference checks exclude stale completions after deletion/reuse or recovery. |
| E-T8 | Given the durable store contract, crash recovery restores a committed valid state; explicit rollback simulates Kernel Restore. |
| E-T9 | All reachable Engine states project to valid Kernel states under the Worker/policy and persistence contracts. |

Use explicit raw dispatch/commit/reject/restore transitions, not a rule that assumes the target invariant. Construct witnesses for two competing attempts, stale result after transfer, duplicate completion, pre-commit crash, post-commit crash and checkpoint restoration with an old Worker result. Verify at least the conservative global-revision implementation. Actual Rust, HTTP transport, storage and external services are separate implementation-conformance obligations; a Lean model does not verify them automatically.
