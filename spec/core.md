# Entelia-Core

**Scope fixed 2026-12-06 · specification drafted and approved 2026-12-06 (C11); C4.1 revised after a second review** · An instantiation of the SEM ([`specialized.md`](specialized.md)), over the DEM ([`distributed.md`](distributed.md)) and the EM ([`execution.md`](execution.md)), all used unchanged. Principles: [`../DESIGN_PRINCIPLES.md`](../DESIGN_PRINCIPLES.md).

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

A **principal identity** is a message $\iota\in\mathcal P\subseteq\mathcal M$, assigned to an executor by the trusted executor that creates it (C5.2), and recorded in the creator's state together with the creator's end of the executor's first channel. **With C4.1 (approved):** the identity of a child is the name of the channel allocated with it at its spawn, $\iota=(x,n,i)\in E_{\mathrm{Core}}$, so identities are unique across the whole run, restores included, with no counter. The executors of $M_0^{\mathrm{Core}}$ have identities fixed in $M_0$, distinct from every $(x,n,i)$. (Before C4.1, identities were hierarchical, $\iota_{\mathrm{creator}}\cdot k$ with a counter in the creator's state.)

- **Why necessary.** Programs must be able to say who a request comes from (Authorization, Provider policy, the Agent and Workspace contracts of SEL). EM identities are not observable (C1), so they cannot serve.
- **Why Core.** Identity is the first system-specific notion; the general models have only EM identities.
- **Why not derived.** No existing data carry an observable, unique name of an executor.
- **What it excludes.** Identities chosen by the executor itself. An executor may be told its identity in its initial state, but that value is only as good as its creator: a developer executor can write any value in its own data (C2.2), so Core never takes an executor's own data as its identity. Authentication is by channel (C4).

**Identity correctness, statement.** In every state of a Core run, the identities recorded by trusted creators are pairwise distinct, and each denotes the one EM identity it was assigned to. *Restore:* with C4.1 an identity is never assigned twice along a run, restores included, so an identity that left the model before a restore never denotes another executor later. (With counters, a restore rolled them back and an identity seen outside could be reused; C4.1 removes that limit.)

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

**How a receiver learns $\iota$.** The trusted creator writes $\mathsf{bound}(e,\iota)$ to $b$ on $b$'s channel to the creator, where $e$ is the channel of $\bar p$, and transfers $\bar p$ to $b$ in the same commit. The name $e$ is the actual name: one in the creator's view, or one it allocated in this commit under C4.1. That message is itself authenticated by the theorem, applied to $b$'s channel to the creator, whose far end a trusted creator never transfers. The name stays valid while $b$ holds $\bar p$ (C1: nobody else can close the channel). Trust is thus anchored in $M_0^{\mathrm{Core}}$.

**C4.1 Allocation names from rights (approved after a second review; replaces the two-commit rule).** The actual name of a channel allocated by a commit is determined by the commit itself:

$$E_{\mathrm{Core}}=E_0\ \sqcup\ (X\times\mathbb N\times\mathbb N),\qquad \text{the allocation at step } i \text{ of commit } \mathsf{commit}(\mathrm{cre},w,x,n,\hat w)\ \text{is realized as the channel } (x,n,i).$$

$E_0$ holds the channel names of $M_0^{\mathrm{Core}}$. A **Core run** is a DEM run whose every commit is realized with these names. This is a contract on the Core Runtime, which realizes commits (the Store), not on Workers: it applies to every commit, conforming or not. A Worker knows $x$ and $n$ from its right, so a trusted program uses $(x,n,i)$ as the local name of its $i$-th allocation, the realization renames nothing ($\rho$ is the identity on it), and the program can write that name into data in the same local execution. Creation, binding and handover are then one atomic commit (C5). The program relation does not need $x$ or $n$ (SEM clause 1: it depends on the view only): it relates the name written in the data to the local name of the allocation in $\hat w$, and the Worker chooses that local name.

- **Freshness.** $(x,n,i)$ is fresh in every state of a Core run. A right identity is never issued twice: acquire requires $\neg\mathrm{Issued}(x)$, and restore keeps $\mathrm{Issued}$ (DEM D6). The commit $(x,n)$ is applied at most once along any run, including restores (D-3), and step indices are distinct. Names are never reused, not even after a restore.
- **Applicability.** D-T at the DEM (every local execution under a held right is committable) must still hold with prescribed names. By freshness they meet the only condition the realization places on allocated names. To prove in the Lean (C10).
- **Why necessary.** A name written into data must be the channel's actual name (C1, last row), and Root, Provider and `bound` messages refer to channels they create. Without it, creation and binding cannot be one commit. The two-commit alternative (allocate, then bind from the updated view) adds pending requests and abandoned allocations when a Worker fails between the commits, a failure state that atomic commits exist to avoid.
- **Why Core.** $E$ is a parameter of every lower model, and fixing it is instantiation. Which realization the Store chooses is left open by the DEM (any fresh names); Core needs a particular choice and states it as a contract on its runtime.
- **Why not derived.** The DEM requires only that realized names are fresh (D5).
- **What it excludes.** Realizations of Core commits under other fresh names. No Foundation, EM or DEM state, operation or transition changes. Core runs are DEM runs, so every DEM theorem holds for them. Developer programs are not restricted: they may use any local names, which are then renamed as before.
- **Not a mechanism imposed on Workers.** The name is a function of $(x,n,i)$, and any injective encoding serves; $(x,n,i)$ is the canonical one.

**Rejected alternative (recorded): creation in two commits.** Adopted earlier on 2026-12-06 and superseded. A trusted executor wrote only names already in its view, so it allocated in one commit and bound and handed over in the next, abandoning the allocation if the activation ended in between. Abandoned ends could not be recognised later: anyone holding a channel to the creator can transfer endpoints to it, and a tag on a channel can be forged by whoever held its other end.

**C4.2 External authentication is not Core (scope note, no new definition).** Core fixes no external authentication scheme: OAuth, OIDC, API keys, JWT, mTLS, MCP authorization and the rest are programs of developer types (SEL, applications), using open types (C2.3), unrestricted compute (C2.2) and channels (C4). What Core states about them:

- **Expressible, not guaranteed.** Core guarantees the internal facts of C4 and C3. That an external credential is valid, unforged or still current is the program's concern and a hypothesis on its Worker (SEM S6).
- **Delegation cannot be forbidden by the service.** A service never observes a transfer, so access bound to $\iota$ is always also access for $\iota$'s delegates (C4). "Do not pass this endpoint on" holds only for holders whose programs keep it.
- **Credentials in private data are isolated, not secret.** Other executors cannot read them (Theorem 5.10), but the executor's Workers observe them and the journal records them. Keeping secrets from Workers, journals and backups is implementation (secret stores, encryption), not a model primitive.
- **Credential changes are external effects.** For example, a refresh token rotated by the provider before the Worker commits the new token is lost to the next Worker, and restore brings back tokens the provider may have revoked (DEM D7). Reconciliation and re-authentication belong to the program.
- **Waiting for a callback.** An executor waiting for external input either does not declare $()$ (E12.3), or receives the input as a channel message from a boundary executor, which changes its context and makes it executable again.

## C5. System programs (approved)

Two system types. Everything else (registries of developer services, policies, Workspaces, Agents) is a developer type.

**C5.1 Root.** $M_0^{\mathrm{Core}}$ contains one Root executor with identity $\iota_{\mathrm{Root}}$ and every payload empty ($h=0$). Each executor of $M_0$ other than Root holds a channel to Root. Root's state holds a directory: names of services mapped to Root's endpoints to them. Root's program, each step one commit with names from C4.1:

1. *discovery and binding:* on a request $\mathsf{lookup}(n)$ read on a channel to identity $\iota$, if its policy allows $(\iota,n)$, duplicate Root's endpoint to the service named $n$ (Rule 5.5), transfer the new end over the requester's channel, and write $\mathsf{bound}$ to the service for the requester (C4);
2. *registration:* on $\mathsf{register}(n)$ from a channel to $\iota$, if its policy allows, record the channel under $n$;
3. *creation:* forwards creation requests to a Provider, or acts as one (C5.2).

Root never transfers or closes its end of a channel to an executor it manages, except at that executor's request.

**C5.2 Provider.** A Provider's state holds a provision policy $\operatorname{Prov}\subseteq S_{\mathrm{Prov}}\times\mathcal P\times Q\times\sum_{\tau'}\operatorname{Init}_{\tau'}$. On a request $q$ read on a channel to $\iota$, in one conforming commit, with names from C4.1: choose $(\tau',s_0')$ with $\operatorname{Prov}(s,\iota,q,(\tau',s_0'))$; assign the child the identity $(x,n,i)$, the name of the channel allocated with it (C3); spawn the child with $\{\langle\tau',s_0'\rangle\}$ (and, if the policy says so, its identity); keep one end of the new channel as its management channel; and give the requester an endpoint to the child by a duplication across the management channel transferred over $p$, with $\mathsf{bound}$ messages to both sides.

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

$\operatorname{Valid}_{\mathrm{Core}}(e)$: the trusted executors are typed with their system types (SEM S-1 for $A_{\mathrm{sys}}$); their recorded identities are distinct and each denotes the EM identity it was assigned to (C3); each recorded binding names a channel whose far end the trusted executor holds or handed to the bound identity (C4, C6); every channel name in a trusted executor's data is an initial name or an allocation name $(x,n,i)$ of an applied commit (C4.1). A **Core run** is a DEM run from $M_0^{\mathrm{Core}}$ that conforms for $A_{\mathrm{sys}}$.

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
| C-L1 | $C_{\mathrm{Core}}$, $\ell_{\mathrm{Core}}$, $E_{\mathrm{Core}}$, open types, $\operatorname{dec}_{\mathrm{Core}}$; Core runs with allocation names $(x,n,i)$; their freshness, and D-T at the DEM with prescribed names; S-1 with clauses only for the trusted types |
| C-L2 | Message provenance in a free payload monoid (each message read was written by a holder of the written endpoint); Core-A |
| C-L3 | Root and Provider as programs; $A_{\mathrm{sys}}$; $\operatorname{Valid}_{\mathrm{Core}}$; Core-V, Core-I, Core-P, Core-M, Core-R, Core-F, Core-D |
| C-L4 | A concrete Core run: Root, a Provider creating a developer executor, a lookup and binding, a delegated endpoint authenticated as its principal, a non-conforming developer executor that cannot break any Core guarantee, a restore |
| C-L5 | Axiom audit, `leanchecker`, review |

## C11. Decisions (2026-12-06)

1. **Data (C2.1): adopted.** Payloads and private data are finite multisets of messages.
2. **Authentication by channel (C4): adopted.** No Auth executor; the sender is the holder of the bound endpoint or its delegate. The SEM's open Provider question (S5.1) is settled: a reply reaches the current holder, the authenticated party.
3. **Trust scope (C7): adopted.** The trusted set is the lineage of system executors from $M_0$; developer executors and their Workers are arbitrary.
4. **Termination and connectivity (C6): limit accepted.** A non-conforming executor cannot be forced to end (Rule 4.15); termination is by request to conforming executors, refusal of service otherwise; Root connectivity is stated from the creator's side. The Foundation is unchanged.

5. **Names in data (C4.1).** A review found that a binding written in the allocating commit can name the wrong channel: the DEM chooses the actual name at the commit and does not rename data. Creation in two commits was adopted, then questioned by a second review: it splits an atomic creation and leaves abandoned allocations. **Adopted instead (2026-12-06):** allocation names from rights, $(x,n,i)$, as a contract on the Core Runtime, with creation one commit and identities never reused. To prove in the Lean: D-T at the DEM with prescribed names.

Adopted with these, proposed with no alternative: unrestricted $\ell$ (C2.2), open types (C2.3), identities (C3), Root and Provider as the only system types (C5), and the formal reading of the Worker contract (C8). Next: the Core Lean (C10).

## C12. Proposed restructure (2026-12-06, pending approval)

Not adopted. Recorded so that it can be reviewed; C0–C11 stay in force until it is approved.

**C12.1 A gap in C4.1 and C8 (found by review).** C4.1 says that "the Worker chooses" the local name $(x,n,i)$, and C8 says that the safety contract is "exactly conformance". Conformance cannot express that choice. $\mathcal B_\tau(\Lambda,\hat w)$ depends on the view only (SEM clause 1), and $x$ and $n$ are not in the view; in the Lean, `ConfCommit` reads only `r.view`. Data are not renamed, since `write p d v` is realized as `write (rn ρ p) d v`. So a conforming program that allocates under a local name $f\neq(x,n,i)$ and writes $f$ into data names a channel that does not exist. Proposed fix: a Worker contract
$$\operatorname{CanonicalNames}(x,n,\hat w)\iff \text{every allocation step at position } i \text{ of } \hat w\ (\mathsf{spawn}\ v\ e\ \sigma,\ \mathsf{dup}\ q\ f\ \sigma)\ \text{has local name } (x,n,i).$$
- **Why necessary.** Without it, a name written into data in the allocating commit can be wrong.
- **Why Core.** $E_{\mathrm{Core}}$ and the naming $(x,n,i)$ exist only in Core.
- **Why not derived.** $\mathcal B_\tau$ cannot see $(x,n)$, and the DEM accepts any fresh local names.
- **What it excludes.** Other local names for the allocations of Workers that take on the contract. Nothing else.
- **Two properties, kept apart.** *Prescribed-name realizability:* every legal local execution, canonical or not, can be realized with the names $(x,n,i)$, renaming its local names as before. This keeps the DEM's applicability (D-T) for all of them. *Name preservation:* under $\operatorname{CanonicalNames}$, the realization keeps the program's allocation names ($\rho$ is the identity on them).
- **Scope of each contract.** The Runtime naming is universal: it applies to every commit. $\operatorname{CanonicalNames}$ is proposed as a contract on every Core Worker (the SDK allocates $(x,n,i)$ for every program), not one specific to system types; theorems assume it only for their set $A$.
- **What it does not give.** Matching names do not make a registration or a connection correct; that must follow from the programs and their invariants.

**C12.2 Reduction of Core's scope (from reviews).** Core is the system building itself from Root, not an authentication system. Root and Provider are ordinary executors: they differ from developer executors only by their programs. Their special role comes from the initial state and from the channels they hold, never from an operation or a privilege.

Removed, by design rule 0 (no requirement established at the Core level):
- principal identity (C3);
- authentication by channel, `bound` messages and Core-A (C4);
- the trusted lineage $A_{\mathrm{sys}}$ (C7): each theorem names its conforming set $A$, as in the SEM;
- authorization as a Core concept: it is a policy in a program.

A program that needs authentication can build it from the Foundation facts of C1 (only the owner of an endpoint writes to it; endpoints move only by their owner), as C4.2 already says for external authentication.

Kept, with new reasons:
- **The free payload monoid (C2.1).** Root and Providers act on requests they read; in a non-free monoid a read can return a value nobody wrote. Core must fix $C$ in any case.
- **Allocation names from rights (C4.1), with C12.1.** Root registers a Provider in the same commit that spawns it, and its data can refer to an endpoint only by the channel's name. Registration is then atomic.

No new definition:
- **Engine API.** It is exactly the DEM transitions (acquire, commit, release, revoke, restore). It knows no executor type.
- **Boundary.** External input picks one of the executions $\mathcal B_\tau$ allows and enters by Compute (SEM S6). No boundary contract, executor or primitive is added. A user-proxy executor holding a Foundation channel to Root remains possible, but is not required.

**C12.3 Proposed layout.**

| Section | Content |
|---|---|
| C0 Purpose | bootstrap, registration, composition and execution: the system builds itself from Root |
| C1 Lower-model facts | kept |
| C2 Instance | multisets, unrestricted $\ell$, open types; Root and Provider as ordinary types whose programs Core supplies; $M_0=\{\mathrm{Root}\}$, empty registry $D_0=\varnothing$ |
| C3 Execution contract | Engine API = DEM; Runtime naming $(x,n,i)$ for every commit; Worker contract: conformance and $\operatorname{CanonicalNames}$, the same for every executor |
| C4 Boundary | external input through the program relation; no new definition |
| C5 Root | create and register a Provider (one commit); look up and connect (duplication and transfer); unregister. Registry $D_t:\mathrm{Name}\rightharpoonup E$, changing over the run |
| C6 Provider | provide: spawn a typed child, give it an endpoint to Root, give the requester an endpoint to the child |
| C7 Lifecycle | each executor ends only itself (Rule 4.15); unregistering is not terminating and closes no connection already made; children are independent of their Provider |
| C8 Theorems | bootstrap; registration consistency; discovery; provisioning (S-2); Root accessibility; Worker-fault safety; restore safety |
| C9 Lean plan | C-L1: $E_{\mathrm{Core}}$, prescribed-name realizability for every $\mathrm{LExec}$, name preservation under $\operatorname{CanonicalNames}$, S-1 with clauses only for the types of $A$. Then Root and Provider as programs, the theorems, and a concrete run |
| Rejected (recorded) | authentication, principal identity, trusted lineage, `bound`, creation in two commits |

**Limits to state:**
- **Registry consistency.** $D(n)=e$ guarantees only that Root holds an endpoint of $e$. That the peer is a live Provider is not guaranteed: the peer can move its end away (Rule 5.6), and it must give up its endpoints before it can end (Rule 4.15). The peer is a Provider only if the Provider conforms.
- **Root accessibility has two sides.** A conforming Provider gives each child an endpoint to Root. The child keeps that endpoint only if its own program conforms.
- **Atomicity is not a theorem of its own.** It is DEM commit atomicity together with $\operatorname{CanonicalNames}$.

**Unchanged.** Foundation, EM, DEM and SEM. If approved, `CLAUDE.md`, `README.md` and `overview.md` are updated to the new scope.
