# Entelia — Kernel

**Mathematical specification draft** · Depends on the verified Capability Channel Machine ($\mathsf M_5$, [`foundations.md`](foundations.md), `lean/Entelia/Foundation/`).

## 0. Role and Foundation interface

### K0.1 (Foundation instance)

Fix one compatible $\mathsf M_5$ instance $(U,E,C,\ell)$: occurrence labels $U$, channel names $E$, a commutative monoid $C$ and one common private computation relation $\ell\subseteq C^2$. Write $M=(L,o,h;\Gamma)$ for a valid $\mathsf M_5$ state, $A=\operatorname{dom}\Gamma$, $O_a=o^{-1}(a)$, $a\sim_q b$ for $o(q)=a,\ o(\bar q)=b,\ a\ne b$, and $M\to_5 N$ for one step of `RawStep5` (rules 4.8–4.10, 4.14–4.15, 5.4–5.6). Every allocation uses names absent from the full source state; names may be reused after deletion. The Kernel adds no $\mathsf M_5$ rule, resource type or action grammar.

### K0.2 (Layer boundary)

| Layer | Owns | Does not own |
|---|---|---|
| Foundation ($\mathsf M_5$) | Structure of state and the legal one-step transitions | Meaning, history, authority |
| Kernel | Meaning of state, which transitions are executions, commit, history, recovery | Storage, scheduling, Workers |
| Engine | Holding the Kernel state, dispatch, validation, atomic commit, durability | The meaning of a commit |
| Worker | Computing data from a local context | Any state change |

An executor *owns* its private data and endpoints logically: ownership is the $\mathsf M_5$ access discipline, not a separate store or process. The Engine physically holds the whole Kernel state, possibly distributed, and must realize one logical state. Root is an ordinary executor inside the Kernel state; it is not the Engine and has no privileged write access. **Workers compute data, Engine commits state, Kernel defines what a commit means.**

### K0.3 (Three pillars)

1. **Provider** — after bootstrap, every executor is created by an authorized Provision commit (§3).
2. **Atomic commit** — a computed result changes nothing; only a commit installs a new state together with its history record (§1, §6).
3. **History** — committed records hold the concrete transition witnesses, so committed states are reconstructed by replay and restored by prefix (§6, §7).

## 1. Executor and execution

### K1.1 (Executor data)

$$d=(s,\alpha,\mathrm{cre},b),\qquad b\in B_s,$$

where $s$ is a specification, $\alpha$ the authority data attributed to the executor, $\mathrm{cre}$ its creation reference (§2) and $b$ its specification state. Executable information is data; the coordinate $a$ is not an identity, $\mathrm{cre}$ is. No history is stored in $d$ (§6.5).

Choose $C$ so that envelopes are decodable: a minimal witness is the free commutative monoid on tagged values, with an injective $\operatorname{enc}:\mathcal D\hookrightarrow C$ whose image is recognizable by an envelope tag. This is a Kernel instantiation, not a Foundation axiom. At committed states every live executor holds exactly its encoded envelope, $\Gamma(a)=\operatorname{enc}(d_a)$: input read during a commit is absorbed into $b'$, and outputs leave by Write, inside the same commit. Other values occur only inside a commit witness: read input, outputs before their Writes, and a child envelope staged in the parent for Spawn (K3.3). Hence no second envelope survives a commit, and decoding needs only injectivity of $\operatorname{enc}$. An encoded endpoint name, reference or grant in data confers no ownership and no authority.

### K1.2 (Specification and roles)

$$s=(B_s,I_s,\leadsto_s,\mathit{role}_s),\qquad I_s\subseteq B_s,\qquad \mathit{role}_s\subseteq\{\mathsf{provider},\mathsf{issuer},\mathsf{root}\}.$$

$\leadsto_s$ is a relation on data, of the form

$$(b,V)\leadsto_s(b',W,\kappa),$$

where $V$ is a finite map from owned endpoints to *selected* input values, $W$ a finite map from owned endpoints to output values, and $\kappa$ the kind of result with its payload (ordinary, or one of the control kinds of §§2–5). A kind other than ordinary may be produced only by a specification whose role admits it; the role and initiator of every kind are fixed once, in K5.0. Specifications may be partial and nondeterministic; no decidability or termination is assumed. One common relation, parameterized by $s$, interprets all specifications: no per-executor machine is introduced.

A result never changes $s$, $\alpha$ or $\mathrm{cre}$ of its executor, reads another private coordinate, or reads an outgoing-only resource. Structural changes happen only through the control kinds and their commit rules.

### K1.3 (Selected input)

An execution reads only what it selected. For each $p\in\operatorname{dom}V$ the commit requires

$$\exists u_p.\quad h(\bar p)=u_p+V(p),$$

consumes $V(p)$ by $\mathsf M_5$ Read and leaves $u_p$ (including anything that arrived after the Worker computed). Consequently:

| Allowed | Not allowed |
|---|---|
| Inspect contents and number of the selected values | Depend on the absence or the total size of an incoming buffer |
| Act on a selected cancel message | Assume that no cancel message exists |
| Compute from own data $b$ | Compute from unselected channel data |

Cancellation, ordering or synchronization needs an explicit protocol. Selected input is a semantic choice of the Kernel, not a necessity of $\mathsf M_5$. An Engine that commits only when the whole view is unchanged is a stricter, still sound policy.

### K1.4 (Kernel state)

$$k=(M,J,\eta),\qquad \pi_K(k)=M,$$

where $J=(j_1,\ldots,j_n)$ is the journal of committed records (§6) and $\eta\in\mathbb N$ the recovery generation (§7). $J$ and $\eta$ are Kernel state, not $\mathsf M_5$ resources, and are not in any executor's view. A genesis parameter $\mathcal G=(M_0,A_0)$ fixes the initial state and trust anchors; $k_0=(M_0,[\,],0)$.

### K1.5 (Placeholders)

A Worker cannot know names and references fixed at commit time. A proposal $\hat r=(\mathrm{cre}_a,V,b',W,\kappa)$ names its executor by creation reference, not by coordinate, and may contain placeholders (`$creation`, `$request`, `$control`, `$service`, `$bind`, `$chan`, `$registration`, `$issuance` and fresh occurrence/channel names). Commit chooses an instantiation

$$\theta:\mathrm{Placeholder}\to\mathrm{Value},\qquad r=\theta(\hat r),$$

written $\operatorname{Inst}(k,\hat r,r)$, such that equal placeholders get equal values, every fresh structural name satisfies the source-state freshness of its $\mathsf M_5$ step, references are those of K2.2 for this commit, and no placeholder remains in $r$, the witness, $M'$ or $J'$. All premises (specification, authority, provider contract) are checked on the instantiated $r$. Replay never re-instantiates.

### K1.6 (Commit)

For an operation tag $Op$ (§5.0):

$$\frac{\operatorname{Inst}(k,\hat r,r)\qquad\operatorname{Adm}_{Op}(k,r)\qquad\operatorname{Realize}_{Op}(k,r,w)\qquad\operatorname{LegalPath}(M,w)\qquad j=\operatorname{Rec}_{Op}(k,r,w)}{(M,J,\eta)\xrightarrow{Op}_K(\operatorname{ApplyPath}(M,w),\ J\mathbin{\|}j,\ \eta)}$$

- $\operatorname{Adm}_{Op}(k,r)$ collects the source-side premises: $a=\operatorname{Live}(k,\mathrm{cre}_a)$ exists with a decodable envelope, every endpoint in $V,W$ is owned by $a$, selected inputs are present (K1.3), $(b_a,V)\leadsto_{s_a}(b',W,\kappa)$, authority (K2.5), lifecycle and operation-specific premises.
- **Participants.** If the witness changes the private data of an executor $x\ne a$ (Root in termination, K5.4), $\operatorname{Adm}_{Op}$ also requires a participant relation of $s_x$ admitting that change. A footprint says which coordinates may change; the participant relation says the change is correct.
- $\operatorname{Realize}_{Op}(k,r,w)$ relates the current state and the instantiated result to a concrete witness of the prescribed shape, in the order: reads, computation, structural steps, cleanup computation, writes. It is a relation on the current state, not a function of the proposal: Read remainders are taken from the current payloads (K1.3), so input that arrived after the Worker computed is left in place, and a decomposition is chosen when $C$ admits several.
- **Outputs.** The values written are $W_{\mathrm{total}}=W+W_{\mathrm{proto}}$: the specification's outputs and the protocol messages the Kernel prescribes for $Op$ (Success, Bound, Reject, with instantiated references). The computation (or cleanup) step produces $\operatorname{enc}(d'_a)+\operatorname{Out}(W_{\mathrm{total}})$ in the private resource, and the writes move $\operatorname{Out}(W_{\mathrm{total}})$ to the channels with fixed remainders $\operatorname{enc}(d'_a)+\operatorname{Out}(\text{rest})$, leaving exactly $\operatorname{enc}(d'_a)$. Remainders are fixed because $C$ need not be cancellative. Read remainders are chosen by the witness among the legal decompositions; in a cancellative model (K-A1) they are unique. Specifications never construct protocol messages or new references themselves.
- $\operatorname{LegalPath}$ and $\operatorname{ApplyPath}$ are defined in K6.1.
- The Kernel judges a result on the current state. Whether the endpoints in $V,W$ are the channels the Worker actually observed (names may be reused) is linked by the Engine (E2.3, allocation identity), not by this rule.

- Producing a result is not a transition. A Worker result that is never committed causes no change; commits of other executors are unaffected (abort).
- The commit is the logical transition. It installs the new $M$ and the record that explains it together: neither $(N,J,\eta)$ nor $(M,J\|j,\eta)$ is a commit result.
- The intermediate states of $w$ are $\mathsf M_5$-valid but are not Kernel states; no other operation starts from them. The Engine need not materialize them: $w$ is the witness that the net change obeys the Foundation.
- No premise asserts $\operatorname{Valid}_K$ of the target. Preservation is a theorem (K-C3).

### K1.7 (Footprint and frame)

The write footprint $F(w)$ is the set of coordinates touched by $w$: private coordinates, directional payloads, ownership entries, and created or removed occurrences and channels. Each operation has an allowed footprint (§5.0), stated in terms of its participants. Frame property: every coordinate of $M$ outside $F(w)$ is unchanged, and $F(w)$ lies within the allowed footprint. In particular, an executor's private data change only in commits where it is a participant whose change the operation allows; revocation, binding or provision by others never rewrite it. Commutation of independent commits is an extension (K7.5).

## 2. References and authority

### K2.1 (Journal skeleton)

A record is $j=(\eta_j,Op_j,a_j,r_j,w_j,\gamma_j)$, where $\eta_j$ is the generation at commit, $a_j$ the initiator's creation reference, $r_j$ the instantiated result, $w_j$ the concrete witness (K6.1) and $\gamma_j$ the semantic data: participants (by creation reference), allocated events, outcome, attribution and channel designations. The record's index $i$ is its position in $J$. The full semantics of records is in §6; this section needs only indices and $\gamma$.

### K2.2 (Event references)

$$\operatorname{Ref}=(\eta,i,\tau),\qquad \tau\in\{\mathsf{creation},\mathsf{registration},\mathsf{request},\mathsf{issuance},\mathsf{control},\mathsf{service},\mathsf{bind},\mathsf{chan}\}.$$

The reference of an event allocated by record $j_i$ is $(\eta_{j_i},i,\tau)$. A commit allocates at most one event of each tag. The genesis executors have references $\mathrm{gen}_\omega,\mathrm{gen}_\rho$. Same index and different tag are different events: an atomic registration produces $(\eta,i,\mathsf{creation})$ and $(\eta,i,\mathsf{registration})$. References are Kernel protocol data, not Foundation identities.

### K2.3 (Resolution)

- **Executors.** $\operatorname{Live}(k,\mathrm{cre})$ is the unique $a\in A$ with $\mathrm{cre}_a=\mathrm{cre}$, if any (uniqueness is part of $\operatorname{Valid}_K$).
- **Channels.** A $\mathsf{control}$, $\mathsf{service}$, $\mathsf{bind}$ or $\mathsf{chan}$ (duplication by $\mathsf{move}$) reference names the channel allocated by that event, recorded in $\gamma$. $\operatorname{Chan}(k,x)=e$ if record $x$ allocated $e$, $e\in L$, and no later record removed $e$. Channel names may be reused by the Foundation; a reference never silently retargets to a new channel with an old name.
- **Requests.** $\operatorname{RequestInfo}(J,\mathrm{rq})=(\mathrm{cre}_a,\mathrm{target},op,v)$ is recorded by the commit that allocated $\mathrm{rq}$ (K2.4). Sender, target and content of a request are always taken from this record, never from data.

### K2.4 (Requests and outcomes)

A request is allocated by an ordinary commit of $a$ that instantiates `$request` (at most one request per commit) and either writes $q=(\mathrm{rq},op,v)$ to an owned endpoint $p$ — the Kernel adds $\operatorname{Request}(\mathrm{rq},op,v)$ to $W_{\mathrm{proto}}$ at $p$, so the record and the written message always agree — then $\mathrm{target}$ is the creation reference of the reader $o(\bar p)$ at that commit — or keeps it in $a$'s own data — then $\mathrm{target}=\mathrm{cre}_a$ (a self-request). The record stores $\operatorname{RequestInfo}(J,\mathrm{rq})=(\mathrm{cre}_a,\mathrm{target},op,v)$. A request reference is a reference to that committed event, not a capability: copying $q$ or altering its data changes nothing, since every premise reads $(op,v)$ and the parties from the record. Only $\operatorname{Live}(k,\mathrm{target})$ may handle the request; the minimal Kernel has no forwarding (a handler that delegates makes its own request). Whether the handler still holds the data, as selected input or kept in its state from an earlier commit, is its own business and not a premise. $\operatorname{Outcome}(J,\mathrm{rq})$ is the terminal outcome (success or rejection) recorded for $\mathrm{rq}$, if any. Exclusivity: at most one terminal outcome per request in a journal; a rejected request cannot later succeed under the same reference; a pending request has no outcome, and nonresponse is not rejection. Exclusivity is scoped to the journal; references from discarded branches are distinguished by generation (§7).

### K2.5 (Authority)

Authority is semantic, separate from endpoint possession. Policy parameters:

$$\operatorname{Permits}(\alpha,x),\qquad \operatorname{Trusted}(J,\mathrm{cre}),\qquad \operatorname{Decide}_i,\qquad \operatorname{Accepts}(s,x),$$

with $x$ ranging over request, provide, bind, publish, operate and endorse actions. Define

A grant is identified by its issuance event, not by its value: $g=(\mathrm{iss},\alpha)$, so two executors holding equal values hold different grants, and revoking one leaves the other. Genesis grants are $(\mathrm{gen},\alpha)$ in $A_0$, each with a genesis holder. Let $\operatorname{Held}(J,\mathrm{cre})$ be the grants *attributed* to $\mathrm{cre}$: genesis grants of that holder, issuances whose subject is $\mathrm{cre}$, and issuances attributed to $\mathrm{cre}$ by its Provision commit (K3.2). Then

$$\operatorname{Authorized}(k,a,x)\iff\exists g\in\operatorname{Held}(J,\mathrm{cre}_a).\ \neg\operatorname{Revoked}(J,g)\land\operatorname{Permits}(g,x).$$

Authority is judged from $J$ at commit, never from a Worker's earlier observation or from data. The envelope field $\alpha_a$ is a copy of the value of $a$'s creation grant, fixed at creation. Granting to or revoking from an existing executor is a journal record and never writes its private data.

**Issuance.** An executor $i$ with role $\mathsf{issuer}$ and $\operatorname{Trusted}(J,\mathrm{cre}_i)$ commits $\kappa=\mathsf{issue}(\mathit{subj},\alpha')$ when $\operatorname{Decide}_i$ and its issuer policy hold on its selected input. The subject is a pending provision request with its specification, $(\mathrm{rq},s')$ with no outcome for $\mathrm{rq}$, or an existing executor's creation reference. The record allocates `$issuance` scoped to subject and grant and writes evidence as ordinary data; the evidence's validity is the record, not the message. $\operatorname{Trusted}$ holds for genesis issuers in $A_0$ and for issuers endorsed by an operator-authorized Root commit. Revocation is a commit $\kappa=\mathsf{revoke}(\mathrm{iss})$ by the issuer that committed $\mathrm{iss}$ while it is still trusted, or by an executor the policy $\operatorname{RevokeOK}(J,\mathrm{cre},\mathrm{iss})$ allows; it marks that one grant revoked. The issuances of $\omega$ are operator decisions, distinct from the ordinary inputs $\omega$ forwards from outside: only an $\mathsf{issue}$ commit of $\omega$ grounds authority.

**Ordering.** A child's grant is issued before the child exists, against the request:

$$\operatorname{Request}(\mathrm{rq})\ \to\ \operatorname{Issue}(\mathrm{rq},s',\alpha_c)\ \to\ \operatorname{ProvisionCommit}(\mathrm{rq})\ \text{with}\ \operatorname{Attribute}(\mathrm{iss},\mathrm{cre}_c).$$

$$\operatorname{GrantOK}(J,\mathrm{rq},s',g)\iff\operatorname{IssuedFor}(J,g,(\mathrm{rq},s'))\land\neg\operatorname{Attributed}(J,g)\land\neg\operatorname{Revoked}(J,g).$$

Attribution is part of the Provision commit; unrelated commits between issuance and provision change nothing, while a revocation in between makes the provision inadmissible.

**Contracts.** Genesis authority is a trusted input. Issued grants permit only their scope; delegation never increases permission except through trusted issuance. Specifications cannot mint authority by computation or by copying grants: a grant counts only if it is held through $A_0$ or an attributed issuance. A transferred channel never carries application authority. The theorems are conditional on the policy parameters satisfying these contracts.

## 3. Provider

### K3.1 (Provider role)

A Provider is an executor whose specification has role $\mathsf{provider}$, so that $\leadsto_s$ may produce

$$(b_p,V)\leadsto_s(b'_p,W,\mathsf{prov}(\mathrm{rq},g,b_0))\quad\text{or}\quad(b_p,V)\leadsto_s(b'_p,W,\mathsf{rej}(\mathrm{rq},\mathit{reason})),$$

where the request's recorded content is $v=(s',v_0,\beta)$, with $\beta\in\{\mathsf{requester},\mathsf{none}\}$ selecting whether a service link to the requester is created, and $g=(\mathrm{iss},\alpha_c)$ is the child's grant. Root is the distinguished Provider. Kernel safety needs only the role and the commit premises below: a wrong child state or grant fails the premises and is not committed. $\operatorname{ConformsProvider}(s)$ — every provision result satisfies the premises that depend only on the provider's data, in particular $b_0\in I_{s'}$ — is a Core obligation for implementations. It does not guarantee commit success: revocation or concurrent change may still reject a conforming result.

### K3.2 (Provision commit)

$Op=\mathsf{prov}$, initiated by provider $p$, with $\operatorname{RequestInfo}(J,\mathrm{rq})=(\mathrm{cre}_a,\mathrm{cre}_p,\mathsf{provide},(s',v_0,\beta))$ and $a=\operatorname{Live}(k,\mathrm{cre}_a)$:

1. $\mathsf{provider}\in\mathit{role}_{s_p}$ and $p$ is the request's target. The request may have been received in an earlier commit (K3.5); a self-request has $a=p$.
2. $\operatorname{Outcome}(J,\mathrm{rq})$ is undefined.
3. $\operatorname{Authorized}(k,a,\mathsf{request}(s'))$ and $\operatorname{Authorized}(k,p,\mathsf{provide}(s'))$.
4. $\operatorname{GrantOK}(J,\mathrm{rq},s',g)$ with $g=(\mathrm{iss},\alpha_c)$, $b_0\in I_{s'}$ and $\mathsf{root}\notin\mathit{role}_{s'}$.
5. $\beta=\mathsf{none}$ only if $p=\rho$ and $\operatorname{Authorized}(k,a,\mathsf{register}(s'))$ (operator registration).
6. If $a\ne p$, $a$ is live and $p\sim_u a$ for some $u$; if $p\ne\rho$, $p$ has its control link $p\sim_v\rho$.

The child is $d_c=(s',\alpha_c,\texttt{\$creation},b_0)$. The record allocates $\mathsf{creation}$, $\mathsf{control}$ and, if $\beta=\mathsf{requester}$, $\mathsf{service}$; marks $\mathrm{rq}$ successful; attributes $\mathrm{iss}$ to $\mathrm{cre}_c$; and adds the protocol output $\operatorname{Success}(\mathrm{rq},\texttt{\$creation},\texttt{\$service})$ for the requester (written over $u$, or kept in $p$'s data if $a=p$). The service reference is data; ownership is formed by the transfers below.

### K3.3 (Uniform realization)

Reads; computation $\operatorname{enc}(d_p)+\ldots\ \to_\ell\ \operatorname{enc}(d'_p)+\operatorname{enc}(d_c)$; then

$$\operatorname{Spawn}(p\to c,\ e);\quad[\operatorname{Duplicate}(e)\to f];\quad[\operatorname{Transfer}(e_p\ \text{via}\ v\ \text{to}\ \rho)];\quad[\operatorname{Transfer}(f_p\ \text{via}\ u\ \text{to}\ a)];$$

then cleanup $\operatorname{enc}(d'_p)+\operatorname{enc}(d_c)\to_\ell\operatorname{enc}(d'_p)+\operatorname{Out}(W_{\mathrm{total}})$, with the instantiated references, and writes of $\operatorname{Out}(W_{\mathrm{total}})$. $e$ becomes the control link ($\rho\leftrightarrow c$) and $f$ the service link ($a\leftrightarrow c$). Bracketed steps are omitted when the two executors coincide, since $\mathsf M_5$ Transfer requires $a\ne b$; with $\beta=\mathsf{none}$, $f$ is not created.

| Case | Control endpoint | Service endpoint |
|---|---|---|
| $a,p,\rho$ distinct | $p\to\rho$ via $v$ | $p\to a$ via $u$ |
| $a=p\ne\rho$ | $p\to\rho$ via $v$ | kept by $p$ |
| $p=\rho\ne a$ | kept by $\rho$ | $\rho\to a$ via $u$ |
| $a=\rho\ne p$ | $p\to\rho$ via $v$ | $p\to\rho$ via $v$ |
| $a=p=\rho$ | kept by $\rho$ | kept by $\rho$ |
| $\beta=\mathsf{none}$ ($p=\rho$) | kept by $\rho$ | none |

Control and service links are always distinct channels. When Root owns two links to $c$, the control link is the one designated by the $\mathsf{control}$ reference in $J$ (K4.2). The allowed footprint is $\Gamma(p)$, the new $c$, the new channels, the ownership of the transferred endpoints and the read/written payloads; Root's private data are not touched.

### K3.4 (Rejection)

$Op=\mathsf{rej}$: the request's target, with no outcome yet for $\mathrm{rq}$, commits $\mathsf{rej}(\mathrm{rq},\mathit{reason})$. The record marks $\mathrm{rq}$ rejected; the protocol output $\operatorname{Reject}(\mathrm{rq},\mathit{reason})$ goes to the requester. Unless the requester is the target itself, it must be live and reachable from an endpoint of the target (admissibility, not a witness assumption). No executor or channel is created. Failure after a successful creation is the child's own specification data.

### K3.5 (Multi-commit protocols)

A provision protocol may take several commits — prepare, request authorization, receive the grant, construct — each an ordinary or issuance commit; the request data may be consumed in the first and kept in the provider's state, since the Provision premises read the request from $J$. Only the final Provision commit is atomic over creation, links, attribution and outcome. Every executor execution is atomic; a protocol among executors need not be.

### K3.6 (Universal creation)

Bootstrap creates $\omega$ and $\rho$. No operation other than $\mathsf{prov}$ has Spawn in its prescribed witness. Hence every creation event in $J$ — including executors already terminated — is an authorized Provision, and every live executor is a genesis executor or has an authorized creation record (K-C1).

## 4. Root

### K4.1 (Bootstrap)

$$M_0=\omega[d_\omega]+\rho[d_\rho]+e_{\omega\rho}[0_C,0_C],\qquad o(e^+)=\omega,\ o(e^-)=\rho,$$

with $\mathsf{provider},\mathsf{root}\in\mathit{role}_{s_\rho}$, $\mathsf{issuer}\in\mathit{role}_{s_\omega}$, $\mathrm{cre}_\omega=\mathrm{gen}_\omega$, $\mathrm{cre}_\rho=\mathrm{gen}_\rho$, $J=[\,]$, $\eta=0$, and Root's registry empty. $A_0$ holds operator authority and makes $\omega$ the genesis trusted issuer. $\omega$ is the boundary peer: its commits are the inputs of the outside world, and its issuances are operator decisions (e.g. the grant of a Provider being registered). Only $\rho$ has role $\mathsf{root}$. Root does not issue grants. Root and $\omega$ are never reduced by Kernel execution; whole-system shutdown is outside the Kernel.

### K4.2 (Control links)

Every *managed* live executor $c\notin\{\omega,\rho\}$ has exactly one control link $\operatorname{Chan}(k,\operatorname{Ctl}(J,\mathrm{cre}_c))$, owned by $\rho$ on one side and $c$ on the other, where $\operatorname{Ctl}(J,\mathrm{cre}_c)$ is the $\mathsf{control}$ reference of $c$'s creation record. The designation lives in $J$, so ordinary provisions do not write Root's data. If Root's specification needs to know it as data, Root must receive it as ordinary input (e.g. the Success message). Control links are not transferred or closed except by termination (K5.4). Root links never give access to private data.

### K4.3 (Registry)

Root's private data contain a finite map $R:N\rightharpoonup(\mathrm{cre}\times\mathrm{reg})$ from names to the published executor's creation reference and the registration reference. It may cache endpoint names as ordinary data. Only publication, unpublication, registration (RegisterNew) and termination change $R$; every other Root commit leaves it unchanged. One executor may be published under several names. Names may be reused after unpublication; binding is registration-specific (K4.5), so a request never silently retargets to a later registration of the same name. A requester learns the current registration reference of a name from Root by an ordinary query.

### K4.4 (Publication and registration)

- $\mathsf{publish}(n,\mathrm{cre}_b)$: Root commit on an authorized request targeting $\rho$; $\operatorname{Live}(k,\mathrm{cre}_b)$ managed; $n\notin\operatorname{dom}R$; allocates $\mathsf{registration}$; updates $R$. This is *RegisterExisting*.
- $\mathsf{unpublish}(n)$: Root commit removing $R(n)$ on an authorized request or as part of termination.
- *RegisterNew* is one atomic commit: a Provision by $\rho$ with $\beta=\mathsf{none}$ requested by $\omega$ under operator authority, together with $\mathsf{publish}(n,\texttt{\$creation})$. Its footprint additionally includes $\Gamma(\rho)$. If publication fails, no executor is created.
- Endorsement of an issuer is an operator-authorized Root commit that records the issuer's creation reference as trusted.

### K4.5 (Binding)

$Op=\mathsf{bind}$ by Root on a request with $\operatorname{RequestInfo}(J,\mathrm{rq})=(\mathrm{cre}_a,\mathrm{gen}_\rho,\mathsf{bind},(n,\mathrm{reg}))$ — the requester names the registration it means — with $R(n)=(\mathrm{cre}_b,\mathrm{reg})$ for that same $\mathrm{reg}$, $a=\operatorname{Live}(k,\mathrm{cre}_a)$, $b=\operatorname{Live}(k,\mathrm{cre}_b)$, $a\ne b$, $a,b\notin\{\rho,\omega\}$, $\operatorname{Authorized}(k,a,\mathsf{bind}(n,\mathrm{reg}))$, $\operatorname{Accepts}(s_b,\ldots)$ and no outcome for $\mathrm{rq}$. With $q_b$ and $q_a$ Root's endpoints of the control links of $b$ and $a$:

$$\operatorname{Duplicate}(q_b)\to f;\qquad\operatorname{Transfer}(f_\rho\ \text{via}\ q_a\ \text{to}\ a).$$

The record allocates $\mathsf{bind}$ and marks $\mathrm{rq}$ successful; the protocol outputs are $\operatorname{Bound}(\mathrm{rq},\texttt{\$bind})$ to $a$ and $\operatorname{Bound}(\mathrm{rq},\texttt{\$bind},\mathrm{cre}_a)$ to $b$, over their control links. Both new buffers are empty; original control links remain; no executor is created; no private data of $a$ or $b$ change. A requester already reaches Root over its control link, so no bind to Root is needed. If $R(n)$ no longer carries $\mathrm{reg}$, or the request is denied, Root rejects it (K3.4). Name-based binding to whatever is currently registered is not part of the minimal Kernel.

## 5. Lifecycle

### K5.0 (Operations)

This table is the single definition of which role may initiate which kind.

| $Op$ | Initiator and role | Authority (K2.5) | Prescribed witness | Allowed footprint |
|---|---|---|---|---|
| $\mathsf{exec}$ | any live executor | $\mathsf{operate}$ if the policy requires | Read, $\ell$, Write | $\Gamma(a)$, selected and written payloads |
| $\mathsf{move}$ | owner of the endpoints | $\mathsf{move}(\ldots)$ | Read, $\ell$, Write, then one Duplicate or Transfer | $\Gamma(a)$, new channel, moved ownership, payloads |
| $\mathsf{close}$ | holder of both endpoints | $\mathsf{operate}$ if the policy requires | Read both sides, $\ell$, 4.14 | $\Gamma(a)$, removed channel |
| $\mathsf{issue}$ | role $\mathsf{issuer}$, trusted | issuer policy | Read, $\ell$, Write | $\Gamma(i)$, payloads |
| $\mathsf{revoke}$ | issuer of that issuance, or $\operatorname{RevokeOK}$ | — | Read, $\ell$, Write | $\Gamma(a)$, payloads |
| $\mathsf{prov}$ | role $\mathsf{provider}$, request target | K3.2 | K3.3 | K3.3 (+ $\Gamma(\rho)$ with publication) |
| $\mathsf{rej}$ | request target | — | Read, $\ell$, Write | $\Gamma(a)$, payloads |
| $\mathsf{publish},\mathsf{unpublish},\mathsf{endorse}$ | $\rho$ (role $\mathsf{root}$), request target | requester's $\mathsf{publish}$, $\mathsf{endorse}$ (operator) | Read, $\ell$, Write | $\Gamma(\rho)$, payloads |
| $\mathsf{bind}$ | $\rho$, request target | K4.5 | K4.5 | $\Gamma(\rho)$, new channel, ownership of $f_\rho$, payloads |
| $\mathsf{term}$ | terminating $c\notin\{\rho,\omega\}$ | $\mathsf{operate}$ if the policy requires | K5.4 | $\Gamma(c)$, $\Gamma(\rho)$, control channel, $c$ |

Every operation also requires the generic premises of K1.6. Only $\mathsf{prov}$ contains Spawn; only $\mathsf{term}$ contains executor reduction.

### K5.1 (Ordinary execution)

$Op=\mathsf{exec}$: $(b_a,V)\leadsto_{s_a}(b',W,\mathsf{ord})$, $\operatorname{Authorized}(k,a,\mathsf{operate})$ where the policy requires it. Witness: Read each $V(p)$; $\ell$ turns the envelope and the read values into $\operatorname{enc}(s_a,\alpha_a,\mathrm{cre}_a,b')+\operatorname{Out}(W)$; Write each $W(p)$. Requests and messages are ordinary outputs. A failure the specification reports is a committed state, not an abort.

### K5.2 (Moving endpoints)

$Op=\mathsf{move}$: an owner performs **one** Duplicate or **one** Transfer of an ordinary endpoint along an existing connection $q$ it owns ($\mathsf M_5$ 5.5–5.6) under $\operatorname{Authorized}(k,a,\mathsf{move}(\ldots))$. The commit's reads and writes come first, while $a$ still owns the endpoints they use; the move is the last step. A duplication allocates a $\mathsf{chan}$ reference so that later protocol data can name the new channel. Pending data move with endpoint access, so the recipient — the reader of $q$, an executor other than $a$ ($\mathsf M_5$ connects distinct executors) — must accept: $\operatorname{Accepts}(s_b,\mathsf{move})$. Several moves take several commits. Control links and the boundary link cannot be moved. Releasing an endpoint to the peer through the same channel ($p=q$) is the first step of closing.

### K5.3 (Closing a channel)

$Op=\mathsf{close}$: when $a$ owns both endpoints of an ordinary channel $e$, read both directions into $a$, let $\ell$ deliver or discard the drained data as the specification states, and reduce $e$ ($\mathsf M_5$ 4.14). Readiness is part of admissibility: $V$ selects exactly the current contents of both directions, and $W$ writes nothing to $e$. No implicit deletion of nonempty data.

### K5.4 (Termination)

$Op=\mathsf{term}$ by $c\notin\{\rho,\omega\}$ whose only owned endpoint is its control link endpoint $q_c$, with no selected inputs and no outputs ($V=W=\varnothing$), one atomic commit:

1. $\operatorname{Transfer}(q_c\ \text{via}\ q_c\ \text{to}\ \rho)$.
2. Root reads the remaining data $D$ of both directions: exactly the current payloads of the control link.
3. Root computes $b_\rho\to b'_\rho$, where $b'_\rho$ handles $D$ and its registry is exactly $R'(n)=\bot$ if $R(n)$ names $\mathrm{cre}_c$, else $R'(n)=R(n)$. This is the participant premise of K1.6: $(b_\rho,D)\leadsto_{s_\rho}(b'_\rho,\varnothing,\mathsf{absorb}(\mathrm{cre}_c))$. Since $D$ is fixed by the current state, the existence of $b'_\rho$ is checked in admissibility.
4. Reduce the control channel (4.14), then $c$ (4.15).

$c$'s own premise is $(b_c,\varnothing)\leadsto_{s_c}(b'_c,\varnothing,\mathsf{term})$; final messages go out in earlier commits.

Completion and failure before this are specification data; draining of ordinary links precedes termination in earlier commits. No live committed executor lacks its control link, and no registry entry outlives its executor. No forced remote elimination and no guaranteed termination of an uncooperative executor.

## 6. Commit and history

### K6.1 (Concrete transition witness)

A concrete step $t$ fixes every choice of one `RawStep5` instance:

| Step | Data in $t$ | $\operatorname{LegalStep}(M,t)$ |
|---|---|---|
| $\mathsf{comp}(a,d')$ | executor, result | $a\in A$, $\ell(\Gamma(a),d')$ |
| $\mathsf{write}(p,d,v)$ | endpoint, remainder, written value | $\Gamma(o(p))=d+v$ |
| $\mathsf{read}(p,u,v)$ | resource, remainder, consumed value | $h(p)=u+v$, $o(\bar p)\in A$ |
| $\mathsf{spawn}(a,b,v,e,\sigma)$ | parent, child, child data, names, orientation | $\exists d.\ \Gamma(a)=d+v$; $b\notin A$; $e\notin L$ |
| $\mathsf{dup}(a,b,q,f,\sigma)$ | connection, new name, orientation | $a\sim_q b$; $f\notin L$ |
| $\mathsf{xfer}(p,q,b)$ | endpoint, connection, target | $o(p)\sim_q b$ |
| $\mathsf{redc}(e)$ | channel | co-located, both payloads $0_C$ |
| $\mathsf{rede}(a)$ | executor | $O_a=\varnothing$ |

$\operatorname{Apply}(M,t)$ is the total, deterministic update on raw states that the corresponding constructor performs; on an illegal step its value is unspecified and never used, since every theorem concerns legal paths. Then

$$\operatorname{LegalStep}(M,t)\implies M\to_5\operatorname{Apply}(M,t),$$

$$\operatorname{ApplyPath}(M,[\,])=M,\qquad\operatorname{ApplyPath}(M,t{::}w)=\operatorname{ApplyPath}(\operatorname{Apply}(M,t),w),$$

and $\operatorname{LegalPath}(M,w)$ requires each step legal in the state reached so far. Legality is a proposition; no decidability of $C$-equations or of $\ell$ is assumed. This represents chosen Foundation steps; it is not an executor action language.

### K6.2 (Record)

$j=(\eta_j,Op_j,a_j,r_j,w_j,\gamma_j)$ as in K2.1, with $w_j$ concrete. The verification model keeps no snapshots in records; an implementation may store snapshots or compressed records if it proves they reconstruct the same states (Engine).

### K6.3 (State–history coupling)

By K1.6, every successful commit appends exactly one record, and every record is exactly one successful commit — including commits that leave $M$ unchanged, such as an issuance whose evidence write is empty. No state change happens without a record. History is not a separate log that can drift from state.

### K6.4 (Replay)

$$\operatorname{Replay}(M_0,[\,])=M_0,\qquad\operatorname{Replay}(M_0,J\mathbin{\|}j)=\operatorname{ApplyPath}(\operatorname{Replay}(M_0,J),w_j).$$

Replay re-applies recorded witnesses; it never re-runs a specification, re-chooses an input or re-allocates a name. $\operatorname{LegalHistory}(J)$ holds when every record $j_i$ is an admissible commit from $(\operatorname{Replay}(M_0,J_{<i}),J_{<i},\eta_{j_i})$, each record read in its own generation. The replay theorem (K-D1) states that every reachable $(M,J,\eta)$ satisfies $\operatorname{LegalHistory}(J)$ and $\operatorname{Replay}(M_0,J)=M$. Its content is the legality of every recorded witness and its semantic contract, not the equation alone.

### K6.5 (Executor history)

$$H(J,\mathrm{cre}):=\operatorname{Project}(J,\mathrm{cre})=\bigl(i\mid \mathrm{cre}\in\operatorname{participants}(\gamma_{j_i})\bigr),\qquad H_a(k):=H(J,\mathrm{cre}_a).$$

Participants are exact and fixed by the kind: $\mathsf{prov}$: provider, requester, child; $\mathsf{bind}$: $\rho$, requester, bound executor; $\mathsf{term}$: $c$, $\rho$; issuance to a holder: issuer, holder; every other kind: the initiator alone.

It is defined, not stored, and is indexed by creation reference, so it remains available after the executor terminates. It is not part of any local view: system history for recovery differs from application history, which a specification keeps in $b$ if it computes on it.

## 7. Failure and recovery

### K7.1 (Failure and abort)

| Situation | Kernel meaning |
|---|---|
| Specification reports failure | Committed ordinary state |
| Provider or Root refuses | Rejection commit (K3.4) |
| Worker crashes, times out or is cancelled | No commit for that result |
| Result fails a premise | No commit for that result |
| System crash | Engine restores the last durable commit boundary |
| Committed logical error | Restore of a journal prefix (K7.2) |
| External side effect | Outside the Kernel; boundary contract (K7.4) |

Failure is data that may be committed; abort is the absence of a commit for that result. Commits of other executors in the meantime stand.

### K7.2 (Restore)

$$\frac{i\le|J|\qquad\operatorname{RecoveryAuthorized}(J,i)}{(M,J,\eta)\xrightarrow{\mathsf{restore}(i)}_K(\operatorname{Replay}(M_0,J_{\le i}),\ J_{\le i},\ \eta+1)}$$

Restore returns the whole state — private data, both payloads of every channel, ownership, registry, authority records and references — to a committed boundary. Records of the prefix keep their own generation; later events get $\eta+1$. Restore is not a forward commit and is not an $\mathsf M_5$ path. Define

$$\to_K^{\mathrm{all}}=\to_K^{\mathrm{commit}}\cup\to_K^{\mathrm{restore}},\qquad\operatorname{Reach}(k)\iff k_0\to_K^{\mathrm{all}\,*}k.$$

The generation never decreases and is never reused. Persisting it across crashes is an Engine durability obligation. External authority restrictions kept outside $J$ must be revalidated before resuming; the closed-world theorem assumes authority is internal.

### K7.3 (Logical atomicity)

By K1.6 no Kernel state lies between the source and target of a commit, so a partial execution is never a Kernel state. This is a definition, not a theorem. That physical crashes preserve it is an Engine theorem.

### K7.4 (Boundary)

References leaving the system through $\omega$ carry their generation. A request whose references do not resolve in the current journal (K2.3) is rejected, so a reference from a discarded branch cannot denote a later event with the same index. Restore restores logical data only, not the outside world; external effects need their own contract (Engine E5.3).

### K7.5 (Extensions)

Not part of the minimal Kernel: commutation of independent commits (equivalence $k_{12}\simeq k_{21}$ up to journal order, needing read footprints, non-conflicting allocation and order-independent policies), causal dependency between records (data, creation, ownership, registry and authority dependencies), and selective causal rollback. Global prefix restore needs none of them, since the journal is totally ordered.

## 8. Verification

### K8.1 (Invariant)

$\operatorname{Valid}_K(M,J,\eta)$ is the conjunction of:

1. $M$ is a valid $\mathsf M_5$ state.
2. Every live executor holds exactly its envelope, $\Gamma(a)=\operatorname{enc}(d_a)$, with $b_a\in B_{s_a}$.
3. $a\mapsto\mathrm{cre}_a$ is injective on live executors; each $\mathrm{cre}_a$ is a genesis reference or a creation event in $J$.
4. $\operatorname{LegalHistory}(J)$, $\operatorname{Replay}(M_0,J)=M$, and $\eta_j\le\eta$ for every record.
5. $\omega,\rho$ live; boundary link intact; only $\rho$ has role $\mathsf{root}$.
6. Control links as in K4.2.
7. Every $R(n)=(\mathrm{cre},\mathrm{reg})$ names a live managed executor and $\operatorname{Registered}(J,\mathrm{reg},n,\mathrm{cre})$: $\mathrm{reg}$ is a publication of $n$ for $\mathrm{cre}$, or a RegisterNew provision of $n$ whose child is $\mathrm{cre}$; no entry names a terminated executor.
8. Every live $\alpha_a$ equals the value of the grant attributed to $\mathrm{cre}_a$ at creation (or of its genesis grant); every issuance was committed by an issuer trusted at that commit; each issuance is attributed at most once.
9. Every request reference has a $\operatorname{RequestInfo}$ record; at most one terminal outcome per request reference, committed by its target.
10. Channel allocations: a channel allocated by a record and not removed by a later record is live; a live channel was allocated by one event only; no record allocated the boundary channel. Hence control links are distinct and the boundary link is not a control link, so a fresh name cannot revive a removed control link, and a termination or move leaves the other control links and the boundary link alone.

### K8.2 (Proof obligations)

| ID | Theorem |
|---|---|
| **A. Model construction** | |
| K-A1 | Model existence: a compatible $\mathsf M_5$ instance (a concrete payload monoid with an injective envelope encoding, finite specification family, concrete policy), genesis of the K4.1 shape (exactly $\omega$ and $\rho$, only the boundary channel with empty payloads, $\rho$ provider and root but not issuer, $\omega$ trusted issuer, empty registry) and $\operatorname{Valid}_K(k_0)$. |
| K-A2 | Foundation simulation: $k\to_K^{\mathrm{commit}}k'\Rightarrow\pi_K(k)\to_5^*\pi_K(k')$. |
| **B. Functional realizability** | |
| K-B1 | Provision: from any valid state meeting the K3.2 premises, a provision commit exists, in all six cases of K3.3. |
| K-B2 | Root: registration (new and existing), unpublication and binding commits exist under their premises. |
| K-B3 | Execution: ordinary execution with selected input, endpoint moves and channel closing commits exist. |
| K-B4 | Lifecycle: rejection and termination commits exist. |
| K-B5 | Composition: a concrete run from $k_0$ registers a Provider, binds, provides, executes, communicates, closes, terminates and restores. |
| **C. Semantic soundness** | |
| K-C1 | Provision soundness: every creation event is an authorized provision satisfying K3.2; universal creation and live provenance (K3.6). |
| K-C2 | Authority soundness: every committed operation is authorized at commit by an unrevoked grant held through $A_0$ or an attributed issuance; no ungrounded authority appears; request content and parties are those of the recorded request. |
| K-C3 | Commit frame and preservation: every commit satisfies K1.7; $\operatorname{Valid}_K$ is preserved by commit and restore; hence $\operatorname{Reach}(k)\Rightarrow\operatorname{Valid}_K(k)$. |
| **D. History and recovery** | |
| K-D1 | History legality and replay: $\operatorname{Reach}(M,J,\eta)\Rightarrow\operatorname{LegalHistory}(J)\land\operatorname{Replay}(M_0,J)=M$. |
| K-D2 | Prefix recovery: a restore yields $\operatorname{Valid}_K$, a legal journal prefix and the exact state committed at that boundary. |
| K-D3 | Reference safety: along any run from one $k_0$, including restores and name reuse, distinct events never share a reference, and a resolved reference denotes the event that allocated it (a channel name is reallocated only after a record removed it; a live executor's creation reference names the record that spawned it). Independently bootstrapped systems are out of scope. |

Logical atomicity is K7.3 (definitional); post-recovery execution follows from K-D2 and group B. Group B starts from a valid state and assumes the model's contracts (an injective $\operatorname{enc}$), that its $\ell$ admits every computation, and that $U$, $E$ are infinite: the Kernel restricts computation through $\operatorname{Adm}$, not through $\ell$. Injectivity is what separates Root from the parties of a binding and a terminating executor from Root, since $\mathsf M_5$ connections join distinct owners.

K-C3 assumes the model's contracts, which decode the envelopes after a commit, and $\operatorname{Valid}_K(k_0)$, which the restore half needs: a restored prefix is valid because every journal prefix is, by induction along its legal history from genesis. K-A1 supplies both, so $\operatorname{Reach}(k)\Rightarrow\operatorname{Valid}_K(k)$ holds in every model that satisfies K-A1.

The definitions and these statements are in `lean/Entelia/Kernel/` (`Witness`, `Basic`, `Journal`, `Commit`, `Invariant`, `Obligations`). Proved so far:

- K-A2 and K6.3, for every model: commits are $\mathsf M_5$ paths and append one record.
- K-B1, for every model (`Realize`): an admissible provision always has a legal witness of the prescribed shape, given fresh names and a total $\ell$.
- K-B2, K-B3 and K-B4, for every model (`RealizeKinds`): every other admissible kind (publication, unpublication, endorsement, binding; ordinary execution with or without a request, Duplicate and Transfer moves, closing, issuance, revocation; rejection, termination) has a legal witness of the prescribed shape and a record. Validity supplies what the premises leave implicit: the envelope of the reader of a request's `via` endpoint, and the two control links Root uses for a binding.
- K-C3, for every model (`Frame`, `Effect`, `Preserve`), with decidable equality on registry names. Kind by kind, a commit changes only the initiator's envelope, plus the child for a provision, or Root's envelope with the initiator removed for a termination. It moves or removes only unprotected or fresh channels, or the terminating initiator's own control link, and it allocates fresh names. Every clause of $\operatorname{Valid}_K$ follows from these facts. Safety (`safety`): $\operatorname{Reach}\Rightarrow\operatorname{Valid}_K$ in every model that satisfies K-A1.
- K-A1, for one concrete model (`Model`): payloads $C=\mathbb N\to\mathbb N$ with pointwise addition, envelopes and protocol messages laid out in fixed slots (so $\operatorname{enc}$ is injective), four specifications ($\omega$, $\rho$, a server, a client) whose relations admit every step, an operator/member policy, and the K4.1 genesis.
- K-B5, in that model (`Run`): one run from $k_0$ — register a server, provide a client, bind them, send data from client to server, hand an endpoint over, close the channel, terminate the server, restore the prefix before termination. The restore brings back the server's data, its control link and Root's registry entry (`restore_recovers`).
- K-C3 and safety in that model (`Model.k_C3_model`, `Model.safety_model`), as instances of the general theorems.

### K8.3 (Discipline)

Define the raw relations first; no premise asserts the target invariant; prove preservation by cases. Specifications, policy and recovery authorization are explicit parameters with stated contracts; theorems are conditional on them and instantiated at least once (K-A1, K-B5). Reuse the Foundation theorems; add no Foundation axiom, `sorry` or user axiom; report `#print axioms`. Liveness, fairness, termination, crash consistency and external effects are not Kernel claims.
