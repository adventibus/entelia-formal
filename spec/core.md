# Entelia-Core

**Scope fixed 2026-12-06 · specification drafted and approved 2026-12-06 (C11), C4.1 added after review** · An instantiation of the SEM ([`specialized.md`](specialized.md)), over the DEM ([`distributed.md`](distributed.md)) and the EM ([`execution.md`](execution.md)), all used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

Items marked **(approved)** carry the four answers of the design rules (why necessary, why this model, why not derived, what it excludes) and were decided on 2026-12-06 (C11). Items marked **(fixed)** were fixed with the scope.

## C0. Purpose (fixed)

The Foundations, the EM, the DEM and the SEM are general mathematical models: none of them assumes how a particular Entelia system is built. The SEM can run arbitrary programs safely. Entelia-Core is the first model that decides how the actual Entelia system is built and how it behaves: its data, its system programs, its initial configuration, and how its Workers behave. It is a formal model and an object of verification of its own, not a standard library and not an implementation.

| Model | Purpose |
|---|---|
| Mathematical Foundations | the structure of computation and resources |
| EM | atomic execution and the persistence of execution state |
| DEM | safe asynchronous, distributed execution |
| SEM | general specialization of programs |
| **Entelia-Core** | a concrete system built with the SEM, and its safety |

$$\underbrace{\mathsf{Foundations},\ \mathsf{EM},\ \mathsf{DEM},\ \mathsf{SEM}}_{\text{general mathematical models}}\ \xrightarrow{\ \text{instantiation}\ }\ \underbrace{\mathsf{Entelia\text{-}Core}}_{\text{formal system model}}\ \xrightarrow{\ \text{implementation}\ }\ \text{Entelia runtime and SDK}$$

Core exists to run and compose arbitrary executors safely, not to run Agents. Agent, Tool and the Agent's environment are standard executors of Entelia-SEL, built with the Core SDK without any special Core privilege or private operation ([`overview.md`](overview.md) §1.2).

## C1. What the lower models already decide

These facts shape every Core definition. Core can use them; it cannot change them (the Foundation is fixed).

| Fact | Source | Consequence for Core |
|---|---|---|
| $h(p)$ is written only by the owner of $p$ and read only by the owner of $\bar p$ | Rules 4.9, 4.10 | Who can have written what an executor reads is a structural fact, not a claim in the data. |
| An endpoint is moved only by its owner (transfer, Rule 5.6), never copied, never taken | Theorems 5.9, 5.11 | The holders of an endpoint over time form a chain, each chosen by the previous holder. |
| A channel is closed only by an executor owning both ends (Rule 4.14) | Rule 4.14 | While an executor holds one end, the channel and its name stay; nobody else can cut it. |
| An executor is ended only by itself, and only when it owns no endpoint (Rule 4.15) | Rule 4.15 | No executor can end another. Termination of an executor is its own program's decision. |
| Private data change only by the executor's own steps | Theorem 5.10 | A system executor's tables (identities, bindings, policies) change only by its own commits. |
| A read takes any decomposition $h(p)=u+v$ | Rule 4.10 | What is read is constrained by what was written only through the payload monoid (C2.1). |
| The Worker observes $(d,O,h\vert_O)$; EM identities and generations are not observable | DEM D2, D-O | Programs cannot name an executor by its EM identity; Core identities are data (C3). |
| Structural safety needs no conformance; SEM guarantees hold for the conforming set $A$ | DEM D6; SEM S3, S4 | Core guarantees are relative to the executors Core trusts (C7). |
| Restore replays a journal prefix; external effects are not undone | EM, DEM D7 | Core state is restored with the journal; what left the model is not (C9). |
| A name allocated by a local execution (spawn, dup) is realized under an actual name chosen at the commit, even when the local name is free; data are not renamed (`write p d v` is realized as `write (rn ρ p) d v`) | DEM D5 (`RPath`, `UpdR`) | A local execution cannot write the actual name of a channel it allocates. The Worker learns it in the right's updated view after the commit. Names a view already knows are actual (C4.1). |

## C2. The instance

$$\mathsf{Core}[\mathcal T_{\mathrm{dev}}]=\mathsf{SEM}[\mathcal I_{\mathrm{Core}}\oplus\mathcal T_{\mathrm{dev}}],\qquad \mathcal I_{\mathrm{Core}}=(C_{\mathrm{Core}},\ \ell_{\mathrm{Core}},\ \mathcal T_{\mathrm{sys}},\ \operatorname{dec}_{\mathrm{Core}}).$$

Core fixes the SEM's parameters, its system types, an initial state $M_0^{\mathrm{Core}}$, and the Core Worker contract (C8). It adds no primitive operation, no state and no transition.

**C2.1 Data: payloads are finite multisets of messages (approved).**

$$C_{\mathrm{Core}}=\mathbb N^{(\mathcal M)},\qquad d+d'=d\uplus d',\qquad 0=\varnothing,$$

for a set $\mathcal M$ of messages, which contains the states $\langle\tau,s\rangle$ of every type (C2.3), principal identities (C3) and the requests and replies of the system programs (C5). Private data are multisets too: a state is the singleton $\{\langle\tau,s\rangle\}$, and an execution may hold other messages in its data between commits.

- **Why necessary.** Authentication soundness (C4) needs that a value read is made of values that were written. A read takes any decomposition (Rule 4.10); in $(\mathbb N,\max,0)$ one write of $5$ lets the reader read $3$, never written (SEM S9, counterexample moved here). In a free commutative monoid every decomposition of a sum of written messages is a sub-multiset: each message read was written, once, by someone.
- **Why Core.** The SEM leaves $C$ open on purpose (S2.1); fixing it is instantiation.
- **Why not derived.** No lower model fixes $C$.
- **What it excludes.** Payload monoids that are not free, such as $\max$ or numeric sums. Developer programs lose nothing: any data can be encoded as messages.

**C2.2 Computation is unrestricted (approved).** $\ell_{\mathrm{Core}}=C\times C$.

- **Why necessary.** External input enters by Compute (SEM S6), and programs are restricted by $\mathcal B_\tau$, not by $\ell$.
- **Why Core.** $\ell$ is an SEM parameter.
- **Why not derived.** $\ell$ must be fixed for the instance.
- **What it excludes.** Nothing. No Core guarantee depends on what an executor computes in its own data: they rest on channel ownership (C4) and on the conformance of trusted executors (C7).

**C2.3 Types and decoding: open types (approved).** $\mathcal T=\mathcal T_{\mathrm{sys}}\sqcup\mathcal T_{\mathrm{dev}}$. The system types $\mathcal T_{\mathrm{sys}}$ are Root and Provider (C5). $\mathcal T_{\mathrm{dev}}$, with its states, initial states and programs, is a parameter: the types of SEL and of applications. $\operatorname{dec}(d)=(\tau,s)$ exactly when $d=\{\langle\tau,s\rangle\}$. Every Core theorem holds for every $\mathcal T_{\mathrm{dev}}$, and assumes nothing of developer programs: not even SEM clauses 1–4.

- **Why necessary.** The scope requires that SEL and applications add types without changing Core, and that Core's guarantees survive any of them (C1 of the scope, `overview.md` §1.2).
- **Why Core.** Which types the system has is the instance.
- **Why not derived.** An SEM instance fixes $\mathcal T$ (S2.1).
- **What it excludes.** Core theorems that depend on what a developer type does.
- **Consequence for the Lean.** The SEM's S-1 assumes clauses 1–4 for every type (`Instance.Programs`). Core needs S-1 with the clauses assumed only for the types of the trusted set. That is a stronger SEM statement with a weaker hypothesis, proved the same way; the SEM is not changed.

## C3. Identity (approved)

A **principal identity** is a message $\iota\in\mathcal P\subseteq\mathcal M$, assigned to an executor by the trusted executor that creates it (C5.2), and recorded in the creator's state together with the creator's end of the executor's first channel. Identities are hierarchical, $\iota=\iota_{\mathrm{creator}}\cdot k$ with $k$ a counter in the creator's state, so no two trusted creators assign the same one. The executors of $M_0^{\mathrm{Core}}$ have identities fixed in $M_0$.

- **Why necessary.** Programs must be able to say who a request comes from (Authorization, Provider policy, the Agent and Workspace contracts of SEL). EM identities are not observable (C1), so they cannot serve.
- **Why Core.** Identity is the first system-specific notion; the general models have only EM identities.
- **Why not derived.** No existing data carry an observable, unique name of an executor.
- **What it excludes.** Identities chosen by the executor itself. An executor may be told its identity in its initial state, but that value is only as good as its creator: a developer executor can write any value in its own data (C2.2), so Core never takes an executor's own data as its identity. Authentication is by channel (C4).

**Identity correctness, statement.** In every state of a Core run, the identities recorded by trusted creators are pairwise distinct, and each denotes the one EM identity it was assigned to. *Restore:* a restore rolls back creators' counters with the executors created after the prefix, so within the model identities stay unique; an identity that left the model before the restore (an external effect) may later denote another executor. This is the DEM's statement about external effects (D7), not a defect, and it is recorded, not hidden.

## C4. Authentication by channel (approved)

Core authenticates senders by channel, with no Auth executor and no credential in the model.

**Delegation chain.** For an endpoint $p$ handed by a trusted creator to an executor with identity $\iota$ (in a transfer, or at Spawn), the *holders of $p$ since the handover* are that executor and every executor $p$ was later transferred to (each by the previous holder, C1).

**Writer and principal.** Core distinguishes two answers to "who sent this":

- the **writer**: the executor that held $p$ when the message was written. It is exact, an EM fact (the actor of the write), but not observable by programs;
- the **principal**: the identity $\iota$ the endpoint was bound to. It is observable, and closed under delegation: the writer is $\iota$'s executor or a holder $\iota$'s executor chose, directly or through later holders.

Core authenticates principals. It does not claim to identify the writer.

**Authentication soundness, statement.** In a Core run, suppose a trusted creator handed $p$ to identity $\iota$ and that, from then on, $b$ holds $\bar p$. Every message $b$ reads from $p$ after the handover was written to $p$ either before the handover by the trusted creator, or by a holder of $p$ since the handover. In particular, if the executor named $\iota$ never transfers $p$, every such message was written by it.

- **Why necessary.** The scope's authentication soundness (correct sender information) must hold whatever developer executors do. A sender field in a message is a claim anyone can write; the endpoint a message arrives on is not (C1).
- **Why Core.** It is stated with Core's payload monoid (C2.1) and Core's trusted creators (C5).
- **Why not derived.** For a general monoid it is false (C2.1). It is not yet stated in any model.
- **What it excludes.** An "original requester only" guarantee: a holder may delegate by transferring $p$, and its delegate is then authenticated as acting for $\iota$. This answers the question left open in the SEM (S5.1, moved here): a Provider's reply over $p$ reaches the current holder, which is the principal or its delegate, exactly the party authenticated. Also excluded: a mandatory Auth intermediary, credentials and tokens in the model. Authenticating an external party at the boundary stays a hypothesis on the boundary executor's Worker (SEM S6).

**How a receiver learns $\iota$.** The trusted creator writes $\mathsf{bound}(e,\iota)$ to $b$ on $b$'s channel to the creator, where $e$ is the channel of $\bar p$, and transfers $\bar p$ to $b$ in the same commit. The name $e$ is one the creator observed (C4.1), so it is the actual name. That message is itself authenticated by the theorem, applied to $b$'s channel to the creator, whose far end a trusted creator never transfers. The name stays valid while $b$ holds $\bar p$ (C1: nobody else can close the channel). Trust is thus anchored in $M_0^{\mathrm{Core}}$.

**C4.1 Names in data, and creation in two commits (approved).** A trusted executor writes into data, its own or a message, only channel names that are in the view its local execution starts from. So creating a channel and binding it take two commits under one right:

1. **allocate:** spawn or duplicate, keeping every new end; record in the creator's state the pending request (requester identity, request), with no channel name;
2. **bind and hand over:** from the updated view, where the new ends have their actual names (DEM D5), write the $\mathsf{bound}$ messages, record the names in the creator's tables, and transfer the ends.

If the activation ends between the two commits (Worker failure, revocation, restore), the allocation is **abandoned**: it is never bound, and the pending request is served again by a new allocation. The abandoned ends stay with the creator and the service or child, unused. A later activation cannot safely recognise them: an endpoint the creator holds but has not recorded may also have been transferred to it by anyone holding a channel to it (Rule 5.6), and a tag written on a channel can be forged by whoever held its other end.

- **Why necessary.** Without it, a binding written in the allocating commit names a channel that may not be the one allocated (C1, last row). The binding would then authenticate the wrong channel, or no channel at all, which breaks authentication soundness and the tables of Root and the Providers.
- **Why Core.** It is a rule of the system programs $\mathcal B_{\mathrm{Root}}$ and $\mathcal B_{\mathrm{Prov}}$. The DEM's renaming is correct for its purpose: a Worker cannot see hidden channels, so the DEM must choose fresh names.
- **Why not derived.** No lower model relates names in data to structural names, and none should: data are opaque below Core.
- **What it excludes.** Binding in the commit that allocates; Foundation and DEM are unchanged. The cost is one more commit per creation, and an unused channel or child when an activation fails between the two commits. Developer programs are not restricted. A developer service that keeps channel names in its data meets the same DEM fact and can use the same pattern (an SDK concern).
- **Intermediate states.** Between the commits nothing is bound and nothing has been handed out, so every Core invariant holds (C9). An abandoned allocation is never bound, so it cannot affect authentication.

**C4.2 External authentication is not Core (scope note, no new definition).** Core fixes no external authentication scheme: OAuth, OIDC, API keys, JWT, mTLS, MCP authorization and the rest are programs of developer types (SEL, applications), using open types (C2.3), unrestricted compute (C2.2) and channels (C4). What Core states about them:

- **Expressible, not guaranteed.** Core guarantees the internal facts of C4 and C3. That an external credential is valid, unforged or still current is the program's concern and a hypothesis on its Worker (SEM S6).
- **Delegation cannot be forbidden by the service.** A service never observes a transfer, so access bound to $\iota$ is always also access for $\iota$'s delegates (C4). "Do not pass this endpoint on" holds only for holders whose programs keep it.
- **Credentials in private data are isolated, not secret.** Other executors cannot read them (Theorem 5.10), but the executor's Workers observe them and the journal records them. Keeping secrets from Workers, journals and backups is implementation (secret stores, encryption), not a model primitive.
- **Credential changes are external effects.** For example, a refresh token rotated by the provider before the Worker commits the new token is lost to the next Worker, and restore brings back tokens the provider may have revoked (DEM D7). Reconciliation and re-authentication belong to the program.
- **Waiting for a callback.** An executor waiting for external input either does not declare $()$ (E12.3), or receives the input as a channel message from a boundary executor, which changes its context and makes it executable again.

## C5. System programs (approved)

Two system types. Everything else (registries of developer services, policies, Workspaces, Agents) is a developer type.

**C5.1 Root.** $M_0^{\mathrm{Core}}$ contains one Root executor with identity $\iota_{\mathrm{Root}}$ and every payload empty ($h=0$). Each executor of $M_0$ other than Root holds a channel to Root. Root's state holds a directory: names of services mapped to Root's endpoints to them. Root's program, with every creation or duplication in two commits (C4.1):

1. *discovery and binding:* on a request $\mathsf{lookup}(n)$ read on a channel to identity $\iota$, if its policy allows $(\iota,n)$, duplicate Root's endpoint to the service named $n$ (Rule 5.5), transfer the new end over the requester's channel, and write $\mathsf{bound}$ to the service for the requester (C4);
2. *registration:* on $\mathsf{register}(n)$ from a channel to $\iota$, if its policy allows, record the channel under $n$;
3. *creation:* forwards creation requests to a Provider, or acts as one (C5.2).

Root never transfers or closes its end of a channel to an executor it manages, except at that executor's request.

**C5.2 Provider.** A Provider's state holds a provision policy $\operatorname{Prov}\subseteq S_{\mathrm{Prov}}\times\mathcal P\times Q\times\sum_{\tau'}\operatorname{Init}_{\tau'}$ and an identity counter. On a request $q$ read on a channel to $\iota$, in two conforming commits under one right (C4.1): choose $(\tau',s_0')$ with $\operatorname{Prov}(s,\iota,q,(\tau',s_0'))$; assign the child the identity $\iota_{\mathrm{Prov}}\cdot k$; spawn the child with $\{\langle\tau',s_0'\rangle\}$ (and, if the policy says so, its identity); keep one end of the new channel as its management channel; and give the requester an endpoint to the child by a duplication across the management channel transferred over $p$, with $\mathsf{bound}$ messages to both sides.

- **Why necessary.** Root and Provider are the scope's creation, connection and discovery (C2 of the scope). Two types suffice: discovery and binding are Root's duplications and transfers, creation is a Provider's spawn; no new operation (rule 6, composition).
- **Why Core.** They are the system's initial configuration and its trusted creators.
- **Why not derived.** No SEM type has a program.
- **What it excludes.** An Auth type (C4 makes it unnecessary), a central registry of every executor, and a control channel imposed on developer executors beyond the one their creator keeps.

**Authorization (approved).** A policy is part of the state of the executor that applies it, and its program answers a request on a channel to $\iota$ only as the policy allows for $\iota$. For Root and Providers this is part of their program; for developer services it is their own program (SEL contracts). No global policy language.

## C6. Management (approved, with the limit of Rule 4.15)

- **Creating:** by a Provider (C5.2), as its policy allows.
- **Connecting:** by Root's or a Provider's duplication across a channel it holds (C5.1).
- **Terminating:** only the executor itself can end itself (C1). Core's contract is a request $\mathsf{stop}$ on the management channel, which a conforming program honours: it gives its endpoints back or closes them and commits $\mathsf{term}$. A developer executor that does not conform cannot be forced to end. What Core does guarantee for it: its creator keeps its management end, so it can stop serving the executor and refuse every request from it; nothing it holds is taken.
- **Why this limit is a fact, not a choice.** Rule 4.15 lets only the actor end itself; changing it would change the Foundation (rule 4), and nothing so far shows that a forced termination is required rather than refusal of service. Accepted (C11).

**Root connectivity, statement (as achievable).** Two different guarantees, kept apart:

- **creator-side connectivity (proved for every executor):** for every executor created and handed out through Root or a Provider in a Core run, its creator holds an endpoint whose peer is held by that executor or one of its delegates (C4), until the creator itself closes it;
- **executor-side reachability (only for conforming executors):** the executor itself holds a channel to its creator, and through it to Root. A developer executor can transfer its own end away (Rule 5.6), so this holds only for executors whose programs keep it; it is a property of those programs (SEL contracts), not a Core theorem.

## C7. Trust scope (approved)

The **trusted set** $A_{\mathrm{sys}}$ is the identities of the system executors of $M_0^{\mathrm{Core}}$ and of every system-typed executor created by a commit of a trusted executor. Every Core theorem assumes that the run conforms for $A_{\mathrm{sys}}$ (SEM S3.2) and nothing else. Developer executors may run any program, conforming or not, and their Workers may behave arbitrarily within the DEM.

- **Why necessary.** The scope requires that the trusted Workers and the tolerated failures are fixed before the theorems (C5 of the scope).
- **Why Core.** Which executors are the system is Core's decision.
- **Why not derived.** The SEM takes $A$ as a parameter.
- **What it excludes.** Trust in a system-typed executor created by a developer executor: anyone can spawn data that decode as a Root (C2.2), but such an executor is outside the trusted lineage, and the `bound` messages it writes are not authenticated as a trusted creator's (C4). Also excluded: guarantees when a Worker running a trusted executor does not conform (SEM S3.3: such a Worker voids them).

**Tolerated failures.** Every Worker may stop at any point; rights may be revoked; restores may occur. None of these is a commit, so none can break a Core invariant (C9).

## C8. The Core Worker (fixed; formal reading approved)

1. acquire the execution right of an executable executor (DEM acquire);
2. observe the local view;
3. decode the executor's type (SEM dispatch);
4. run that type's program;
5. produce a local execution that conforms, $\mathcal B_{\operatorname{type}(d^\Lambda)}(\Lambda,\hat w)$ (SEM S3);
6. propose it to the DEM as a commit;
7. continue or stop according to the commit's result;
8. release the right when the activation ends.

A Worker may fail at any time: during local computation, before proposing, before receiving a result, after its right is revoked (its result can no longer be applied); another Worker may resume from the last committed state. Core defines the normal behaviour of Workers but never assumes that a Worker completes it.

**Formal reading (approved).** For safety, the contract is exactly conformance for $A_{\mathrm{sys}}$ (C7): steps 1–3, 6–8 are DEM transitions and SEM dispatch, and step 5 is the hypothesis. Failure is the absence of a transition. Nothing else about Workers enters a safety theorem; progress needs E12's fairness contracts and is not claimed.

## C9. Validity and theorems

$\operatorname{Valid}_{\mathrm{Core}}(e)$: the trusted executors are typed with their system types (SEM S-1 for $A_{\mathrm{sys}}$); their recorded identities are distinct and each denotes the EM identity it was assigned to (C3); each recorded binding names a channel whose far end the trusted executor holds or handed to the bound identity (C4, C6); every channel name in a trusted executor's data was in a view it observed (C4.1); a pending request names no channel (C4.1). A **Core run** is a DEM run from $M_0^{\mathrm{Core}}$ that conforms for $A_{\mathrm{sys}}$.

| Theorem | Statement | Hypotheses |
|---|---|---|
| Core-V Validity preservation | $\operatorname{Valid}_{\mathrm{Core}}$ holds in every state of a Core run | Core run |
| Core-I Identity correctness | C3 | Core run |
| Core-A Authentication soundness | C4 | Core run; $C_{\mathrm{Core}}$ free (C2.1); $h=0$ in $M_0$ |
| Core-P Provisioning correctness | a Provider's child exists with exactly the data its policy chose (SEM S-2), and the endpoint to it is held by the requester or its delegate | Core run |
| Core-M Management safety | every creation and connection by a trusted executor satisfies its policy | Core run |
| Core-R Root connectivity | C6: creator-side connectivity; executor-side reachability is not claimed for non-conforming executors | Core run |
| Core-S Specialization preservation | SEM S-1–S-3 for $A_{\mathrm{sys}}$, with clauses only for system types (C2.3) | Core run |
| Core-F Worker fault safety | acquire, release and revoke leave $\operatorname{Valid}_{\mathrm{Core}}$; a failed Worker makes no transition | none beyond Core run |
| Core-D Restore safety | $\operatorname{Valid}_{\mathrm{Core}}$ holds after restore | Core run |

Core-D is proved like SEM S-1: the invariant is kept for the replay of every journal prefix.

## C10. Lean plan

| Stage | Work |
|---|---|
| C-L1 | $C_{\mathrm{Core}}$, $\ell_{\mathrm{Core}}$, open types, $\operatorname{dec}_{\mathrm{Core}}$; S-1 with clauses only for the trusted types |
| C-L2 | Message provenance in a free payload monoid (each message read was written by a holder of the written endpoint); Core-A |
| C-L3 | Root and Provider as programs; $A_{\mathrm{sys}}$; $\operatorname{Valid}_{\mathrm{Core}}$; Core-V, Core-I, Core-P, Core-M, Core-R, Core-F, Core-D |
| C-L4 | A concrete Core run: Root, a Provider creating a developer executor, a lookup and binding, a delegated endpoint authenticated as its principal, a non-conforming developer executor that cannot break any Core guarantee, a restore |
| C-L5 | Axiom audit, `leanchecker`, review |

## C11. Decisions (2026-12-06)

1. **Data (C2.1): adopted.** Payloads and private data are finite multisets of messages.
2. **Authentication by channel (C4): adopted.** No Auth executor; the sender is the holder of the bound endpoint or its delegate. The SEM's open Provider question (S5.1) is settled: a reply reaches the current holder, the authenticated party.
3. **Trust scope (C7): adopted.** The trusted set is the lineage of system executors from $M_0$; developer executors and their Workers are arbitrary.
4. **Termination and connectivity (C6): limit accepted.** A non-conforming executor cannot be forced to end (Rule 4.15); termination is by request to conforming executors, refusal of service otherwise; Root connectivity is stated from the creator's side. The Foundation is unchanged.

5. **Names in data, creation in two commits (C4.1): adopted after review (2026-12-06).** A review found that a binding written in the allocating commit can name the wrong channel: the DEM chooses the actual name at the commit and does not rename data. Trusted executors write only names they observed; creation takes two commits under one right; an allocation interrupted between them is abandoned. Foundation and DEM unchanged.

Adopted with these, proposed with no alternative: unrestricted $\ell$ (C2.2), open types (C2.3), hierarchical identities (C3), Root and Provider as the only system types (C5), and the formal reading of the Worker contract (C8). Next: the Core Lean (C10).
