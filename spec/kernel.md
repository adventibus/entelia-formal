# Entelia — Kernel

**Mathematical specification draft** · Depends on the verified Capability Channel Machine (M5).

## 0. Contract

Kernel specializes M5 by restricting admissible computation and structural transitions. It does not add a channel operation. Root and Provider are executors, not new resource types. Kernel defines logical state and execution; Worker, transport and scheduling belong to Engine.

### K0.1 (Notation)

Use the Foundation state $M=(L,o,h;\Gamma)$ and $a\sim_q b$ for $o(q)=a, o(\bar q)=b,a\ne b$. Write $M\Rightarrow_5 N$ for a finite M5 path. All M5 allocations use names absent from the full source state. Let $\ell$ be a compatible common private computation relation for the chosen payload representation.

## 1. Data and specification

### K1.1 (Executor data)

$$d=(s,\alpha,H,b),\quad b\in B_s,$$

where $s$ is a specification, $\alpha$ its authority, $H$ its committed history and $b$ its specification-dependent state. Executable information is data; the occurrence coordinate $a$ is not an executable type or a lifetime identity.

$$B=\coprod_{s\in S}(\mathcal A\times\mathcal H\times B_s).$$

For a concrete model choose a commutative monoid $C$ representing envelopes, protocol data and temporary computation data. A minimal witness is the free commutative monoid on tagged ordinary values. This is a Kernel instantiation, not a stronger Foundation axiom. Use an injective encoding $\operatorname{enc}:B\hookrightarrow C$ with unambiguous envelope decoding. Temporary fragments must not decode as a second active envelope. In a Spawn witness the parent can temporarily hold $\operatorname{enc}(d)+\operatorname{enc}(d_{child})$ as a construction fragment; the child envelope is distinguished by the transaction context, and the parent is restored to a single envelope before commit. A tagged construction value may be converted by $\ell$ before Spawn. Neither an encoded endpoint name nor a copied grant confers structural ownership.

### K1.2 (Specification)

$$s=(B_s,I_s,\mathcal T_s),\qquad I_s\subseteq B_s.$$

$\mathcal T_s$ is a relation on local views and finite local execution proposals. It specifies the permitted computation and communication, including input decompositions and output values. A proposal is a finite witness of existing M5 rule instances, not a new primitive language. Specifications may be nondeterministic or partial. Their interpretation is a single common relation parameterized by the specification data; no independent executor machine is introduced.

A valid ordinary proposal may update $b$; changes of $s,\alpha,H$ are reserved to Kernel rules. It may not read another private coordinate or outgoing-only payload. All topology changes require the contracts below. No decidability or termination of arbitrary $\mathcal T_s$ is assumed.

### K1.3 (Stable state)

$$k=(M,J),$$

where $J$ is the committed execution record (§7). Every managed live executor has exactly one decoded envelope at committed states. Root's registry is its own specification-dependent data, not an additional global registry. Root's logical control channels and the boundary are represented in $M$ itself. A finite transaction is a path of M5 rule instances whose intermediate states are not externally committed Kernel states. Intermediates must be M5-valid; activation and external observation of incomplete creation are prohibited by Engine. If an implementation exposes intermediates, it must instead refine an explicitly staged Kernel with corresponding invariants.

## 2. Authority

### K2.1 (Policy interface)

Let $\mathcal A$ be authority data and $Q$ the data of concrete requests (registration, binding, provision, operation, close). Use an abstract policy

$$\operatorname{Permits}(\alpha,q),\qquad \operatorname{Issued}(J,\alpha),$$
$$\operatorname{GrantOK}(J,\alpha,q,\alpha').$$

These are relations, not a particular authentication system. An approved grant is scoped to its subject, request and intended use, including the intended specification or binding target. Grant evidence must originate at a trusted issuer; ordinary message content claiming approval is not evidence. The minimal verification model uses trusted issuer transitions recorded in $J$, correlated to requests, with an initial operator trust anchor. An implementation may realize this by authenticated channels, verifiable evidence, or a trusted service with equivalent semantics. The policy interface is an explicit parameter with these contracts:

- Initial Root and boundary authority are trusted bootstrap inputs. Registration of a trusted issuer is itself authorized by that trust anchor. No self-issued trust by an unregistered Provider.
- An issued grant permits only the operations approved for its subject and scope. Delegation does not increase permissions except through explicit trusted issuance.
- Authorization is checked for the committed operation, against the current policy/evidence, not merely a previous Worker result. Revocation/expiry are policy specializations; the model must define what validity at commit means if supported.
- Untrusted specifications cannot modify authority fields, issuer records or history, nor mint authority through local computation or by copying a grant to another executor.

This is semantic authorization, distinct from M5 endpoint possession. A grant never substitutes for a live owned endpoint. The grant checker must be justified from trusted state/evidence; it is not an oracle that declares arbitrary results valid. The verification theorem is conditional on the chosen policy/issuer implementation satisfying this interface. The concrete Auth Provider belongs to Core.

### K2.2 (Issuance rule)

A trusted issuer specification exposes an authorization decision relation $Decide_i(c_i,q)\leadsto\alpha'$ on its own authorized local view. Let $Trusted(J,i)$ mean the issuer's current registration was authorized at bootstrap or by an already authorized operator transition. The subject is a logical principal or a creation-request subject resolved to the new occurrence at provision; it is not merely a reusable Foundation coordinate. For a grant tied to an existing executor, use its current creation-record reference.

$$\frac{Trusted(J,i)\quad Decide_i(c_i,q)\leadsto\alpha'\quad IssuerPolicy_i(c_i,q,\alpha')}{\operatorname{Issue}_i(q,\alpha')}.$$

An Issue transaction performs the issuer's permitted computation, records the decision in $J$ and returns evidence via a legal channel write. The initial policy and each issuer's decision contract must be supplied and proved to justify its grants; the rule does not infer authorization from untrusted data. $Issued$ recognizes genesis grants and the applicable committed issuance records, subject to the chosen policy. A grant request correlation is ordinary data whose validity is checked against the protected record. Bind, provision and operation use separate request scopes.

### K2.3 (Protected operation)

For a request $q$ by $a$, require $\operatorname{Issued}(J,\alpha_a)$ and $\operatorname{Permits}(\alpha_a,q)$, together with all relevant M5 ownership premises. Binding/provision may additionally require recipient acceptance or an explicitly authorized acceptance policy. A receiver's grant must be checked for that receiver; transferring a channel never transfers application authority automatically.

## 3. Root and bootstrap

### K3.1 (Initial state)

A distinguished occurrence $\rho$ is the Root, a Provider with an operator-authorized specification. A boundary peer $\omega$ owns the complement of Root's reserved endpoint. The minimal initial topology is

$$\omega[d_\omega]+\rho[d_\rho]+e_{\omega\rho}[0,0].$$

Choose $o(e^-)=\rho$, $o(e^+)=\omega$. Both directional resources exist. The peer represents an external adapter; this is a logical model, not an assumption that the outside world is reversible. $J$ contains the initial trust anchors and a genesis record. Root's registry starts empty. The boundary link is protected for the lifetime of the running system. Normal Kernel execution does not eliminate Root or the boundary peer. Whole-system shutdown is a separate finalization contract, not ordinary executor reduction.

### K3.2 (Registry)

Root holds a finite partial map $R:N\rightharpoonup Ref$ in its own private state. A name denotes a registered, live managed executor (Provider, Session or other published executor), via a Root-owned endpoint on its designated control channel. Each active managed executor other than Root has a designated direct Root channel. A registry entry is usable only while it resolves through that protected live channel. No arbitrary lookup by global occurrence identity is provided. Names may be reused after unregistration; pending requests must be resolved against the intended live registration, not silently retargeted on reuse. A minimal implementation binds requests to the registration's committed creation record in $J$. That is Kernel protocol data, not a Foundation identity.

### K3.3 (Registration)

The boundary sends a request over its Root channel. Root reads it, validates operator authority and the specification/initial-state descriptor, then provisions a Provider (or publishes an already properly provided executor).

For creation, Root prepares the child envelope, invokes M5 Spawn and keeps the parent-side endpoint as the control channel. Root records the name-to-endpoint entry by private computation. A registered Provider must have a realizable specification; Worker availability is an Engine concern. A malformed or unauthorized request returns rejection without registering or spawning. Registry removal precedes release of the designated control link. Root cannot register an arbitrary coordinate without a live protected link.

Root implements registration and binding, not user authentication, tool execution or agent behavior.

## 4. Binding

### K4.1 (Request)

An executor requests $\operatorname{Bind}(n)$ over its control channel. Root resolves $R(n)$ and checks the request's authority, target acceptance and live-registration scope. Root already has a link to requester $a$ and target $b$.

### K4.2 (Construction)

For distinct non-Root $a,b$, with $\rho\sim_p b$ and $\rho\sim_q a$:

$$\operatorname{Bind}(a,b)=\operatorname{Duplicate}(p);\operatorname{Transfer}(f_{\rho},q).$$

Here $f_\rho$ is the fresh Root-side endpoint produced by duplication. After transfer $a$ and $b$ own complementary endpoints of $f$; the original Root links remain. Both new buffers are empty. Requests to bind to Root can use the existing link or duplicate it under the same policy. Self-binding is outside the minimal contract. Binding creates no executor. Binding completion and any corresponding result messages are part of the committed protocol; channel descriptors in messages are ordinary data, not the capabilities themselves.

Reject unresolved, denied or stale requests. No arbitrary remote endpoint reassignment is introduced.

## 5. Provider and provision

### K5.1 (Provider)

A Provider is an executor whose specification admits authorized provision. A provider specialization supplies a relation

$$\operatorname{Provide}_s(v,s',b_0),\qquad b_0\in I_{s'}.$$

It may implement arbitrary internal computation within its specification. Root is a Provider of Providers. All ordinary executors still share the same common machine. The provider must not gain trust merely by selecting a specification or by constructing a new envelope.

### K5.2 (Success contract)

Requester $a$ is bound to Provider $p$. For a successful request $q=(s',v)$, the Provider constructs

$$d_c=(s',\alpha_c,H_0,b_0)$$

with $\operatorname{Provide}_s(v,s',b_0)$, $b_0\in I_{s'}$, and $\operatorname{GrantOK}(J,\alpha_a,q,\alpha_c)$. The Provider itself must have authority to provide $s'$. The child's initial history refers to the creation record, not an inherited copy of the parent's history. Request identity and grant evidence must identify the same operation and subject. Issuance is done by a trusted issuer, not by arbitrary Provider code.

### K5.3 (Realization)

For the generic case $a,p,\rho$ distinct, let $p\sim_u a$, $p\sim_v\rho$. Prepare the child's complete data in $p$; then:

1. Spawn $c$ with a fresh $e$ linking $p$ and $c$.
2. Duplicate that link to obtain $f$ linking $p$ and $c$.
3. Transfer the $p$-side endpoint of $e$ through $u$ to $a$.
4. Transfer the $p$-side endpoint of $f$ through $v$ to $\rho$.
5. Root accepts/records the designated child control link; if requested and authorized, publishes a name. Restore parent scratch data and append commit records by permitted local computations.

The resulting links are $a\leftrightarrow c$ and $\rho\leftrightarrow c$, with the old links unchanged. Root-as-provider and requester-equals-provider cases use the corresponding shorter legal paths (do not transfer through a nonexistent self-link). For a Root-created registered Provider the Root link alone suffices if Root is the requester. Fresh name resolution is machine-managed; a newly received endpoint is matched to the authorized provisioning request before activation. Root/Provider protocol participants may not be made to read one another's private state.

### K5.4 (Rejection)

$$\operatorname{Denied}(q)\Rightarrow \operatorname{Reject}(q,reason).$$

Rejection is ordinary channel data. No failed or unauthorized executor is created to represent pre-creation rejection. A failed tentative construction is aborted before commit. Failure after successful creation is a valid specification-dependent state and may be reported by that executor. Nonresponse is not proof of rejection; timeout is a policy/runtime event.

### K5.5 (Provider conformance)

A conforming Provider must (i) construct a valid initial envelope, (ii) obtain/check authorized authority for the specific request, (iii) realize required connections by legal local transformations, and (iv) produce a correlated success or rejection when it completes. It need not be total, deterministic or terminating. These are the minimum semantic obligations; no fixed Provider algorithm is required.

## 6. Execution and termination

### K6.1 (Ordinary execution)

An accepted proposal satisfies the local specification relation, uses current authority and owned endpoints, and admits a finite M5 realization. It updates only permitted specification data and the data/topology resources in its witness. Private computation prepares output data; M5 Write appends them, and M5 Read consumes a valid incoming decomposition. Local computation cannot replace the entire envelope arbitrarily. Control-plane operations in §§3–5 are governed by their own rules. Only reserved Kernel computations update protected metadata.

Ordinary channels may be duplicated/transferred only under the policy; designated Root/boundary links cannot be transferred or closed except by the specified lifecycle protocol. Pending channel data move with endpoint access; a transfer must authorize the recipient's access to those data. No read/write of unrelated resources is permitted. Root links are not a mechanism for bypassing private isolation.

### K6.2 (Termination)

Completion/failure is specification data, not automatic deletion. The executor stops accepting new application work under its closing contract, reports its final outcome if required, unregisters any published name through Root, and releases ordinary links by authorized endpoint transfer. To close a link, co-locate both endpoints using M5 Transfer, consume the remaining directional data through M5 Read, and reduce the empty channel under M5 4.14. Delivery or deliberate discard of drained data must follow the agreed close policy; no implicit data deletion is assumed. The designated Root link is released last, and the executor is reduced only when $O_a=\varnothing$. The minimal model commits final unregister/control-link release/reduction together, so no live committed executor lacks its designated Root link. Ordinary draining and reporting may take preceding committed steps while that link remains protected. A closing status, if needed, is specification data. No forced remote elimination, no guaranteed termination of an uncooperative peer, and no automatic global normalization.

## 7. History and recovery

### K7.1 (Committed record)

Let $J=(M_0,j_1,\ldots,j_n)$ be a finite sequence with genesis. A simple verification representation uses records $j_i=(q_i,M_{i-1},w_i,M_i,\gamma_i)$, where $w_i$ is the finite M5 path witness and $\gamma_i$ contains the authorized decision/participant information. Require adjacent endpoints to agree and $M=M_n$ (or $M_0$ at genesis). Record indices are known before appending; snapshots contain envelopes with history indices, never the recursively embedded full journal. A compressed implementation may replace snapshots by replayable records with a proof of equivalence. The witness $w_i$ contains the metadata updates, while the participant set for history accounting is derived from the substantive operation, excluding the bookkeeping steps themselves. $H_a$ is the executor's logical history, a projection of the relevant committed records for its current occurrence lifetime. Record positions distinguish repeated names across lifetimes; they are not Foundation identities. $H_a$ need not contain full snapshots, nor recursively include itself. It can contain record indices and local transition summaries. All affected live histories are updated by their own allowed Kernel private computations in the witness, never by direct writes to another executor's private data. A deletion's final record remains in $J$. The protected history update is part of the commit, including for Root and Providers.

### K7.2 (Forward commit)

Write $k\to_K k'$ for the union of the authorized protocols above and their commit/history updates. A rule instance is defined by its source premises and a constructive realization, not by assuming $Valid_K(k')$. Commit appends a record to $J$ and installs the resulting $M$ atomically at the logical boundary. No other Kernel step observes an intermediate witness state. For formalization, define the raw relation by the following common rule schema, with $Op$ a tag for one of §§2–6 (including ordinary execution, issuance and rejection), not an M5 action grammar:

$$\frac{Prem_{Op}(M,J,q)\qquad Realize_{Op}(M,q,w,N)\qquad Record_{Op}(M,J,q,w,N,j)}{(M,J)\xrightarrow{Op}_K(N,J\mathbin{\|}j)}.$$

$Prem$ consists of source-side specification, authority and local ownership conditions. $Realize$ is the corresponding prescribed path of M5 rules with any required protected private computations; $Record$ fixes the history update and request result. None of the premises asserts $Valid_K(N,J\|j)$. Prove that separately by induction/cases. An aborted tentative path leaves committed $k$ unchanged; record unsuccessful attempts separately if desired, not as committed state transitions.

### K7.3 (Checkpoint and recovery)

A checkpoint is a previously committed, valid $(M,J)$ from the same authorized execution lineage. Full logical restoration restores the whole state including ownership, both channel buffers, registry, authority and histories, not only private payloads. Define $\operatorname{Restore}(k,c)$ for a trusted checkpoint $c$ satisfying the recovery authorization and integrity policy. It yields $c$; this is a separate administrative relation, not necessarily an M5 forward path. A retained audit/branch record may live in Engine metadata; restored logical $J$ is the checkpoint prefix. Revalidate current external authority restrictions before resuming if authority is maintained outside the checkpoint. The minimal closed-world theorem assumes authority is internal; external revocation cannot be undone by restoration. No arbitrary per-executor rollback or inverse of an external effect is asserted.

## 8. Verification

### K8.1 (Invariant)

$Valid_K$ is the conjunction of M5 validity, valid decoded envelopes and specifications, trusted/scoped authority and history consistency, Root/boundary protection, live protected registry/control links for active executors, permitted lifecycle states, and conformance of committed provision/binding outcomes. Registry completeness is required for published names, not for every executor. Closing or tentative states are distinguished as above; intermediate M5 witnesses are not automatically stable Kernel states.

### K8.2 (Proof obligations)

| ID | Theorem |
|---|---|
| K-T1 | Bootstrap constructs a valid initial state (given valid trust inputs). |
| K-T2 | Every raw forward rule preserves $Valid_K$; prove by cases before lifting to a valid-state subtype. |
| K-T3 | Every forward rule has an M5 path witness, including protected metadata changes. |
| K-T4 | Only trusted issuance/authorized delegation establishes grant validity; arbitrary ordinary data cannot mint authority. |
| K-T5 | Binding creates only the authorized connection; registry and original control links remain valid. |
| K-T6 | Successful provision satisfies the child specification, grant, initial history and link contract; denial creates no child. |
| K-T7 | Termination removes only endpoint-free executors; no dangling owners/registry entries; Root survives ordinary execution. |
| K-T8 | History corresponds to committed paths; restoration returns a valid checkpoint under stated trust conditions. |
| K-T9 | All reachable committed states from initialization satisfy $Valid_K$; include restore steps using K-T8. |

Prove witness paths for registration, rejection, binding, provision, communication, closing and checkpoint restoration. Trajectory safety is induction on reachability, not termination or liveness. For an arbitrary specification/policy, prove conditional soundness under explicit conformance hypotheses and instantiate at least one concrete model. Do not define conformance by assuming the entire target invariant or refinement theorem. No new user axioms or stronger assumptions on the already-verified generic Foundation are required.
