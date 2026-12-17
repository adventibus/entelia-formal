# Entelia — Mathematical Foundations ($\mathsf M_0$–$\mathsf M_5$)

**Mathematical specification**

$$\mathsf M_0\ \longrightarrow\ \mathsf M_1\ \longrightarrow\ \mathsf M_2\ \longrightarrow\ \mathsf M_3\ \longrightarrow\ \mathsf M_4\ \longrightarrow\ \mathsf M_5$$

| Level | Machine | Specialization |
|---|---|---|
| 0 | State Machine | State and transition |
| 1 | Executor Machine | Control plane separation |
| 2 | Concurrent Executor Machine | Independent execution and lifecycle |
| 3 | Private Executor Machine | Private data separation |
| 4 | Channel Machine | Resource-structured shared data |
| 5 | Capability Channel Machine | Ownership-local channel transformations |

The term *channel* denotes a pair of directional data resources with transferable endpoints. It does not imply FIFO ordering.

## 0. State Machine ($\mathsf M_0$)

**Definition 0.1 (Machine).**

$$\mathsf M=(D,\delta),\qquad \delta\subseteq D^2.$$

**Rule 0.2 (Transition).**

$$\frac{(d,d')\in\delta}{d\to d'}.$$

**Definition 0.3 (Specialization).** For machines $B$ and $A$, an embedding $i:D_B\hookrightarrow D_A$ is a one-step refinement when

$$s\to_B t\ \Longrightarrow\ i(s)\to_A i(t).$$

Write $B\preceq_i A$. Refinements compose. An invariant of $A$ pulls back to an invariant of $B$ when its initial states map to admissible initial states of $A$.

The levels below are parametric machine classes. A lower machine determines compatible upper instances. Refinement is not asserted against an arbitrary previously fixed transition relation. Nor does refinement assert that every upper behavior is realizable in the lower machine.

## 1. Executor Machine ($\mathsf M_1$)

**Definition 1.1 (State).** Let $G$ be a data space and $X$ a space of executable data.

$$D_1=G\times X,\qquad (g,x)\equiv g;x.$$

The executor $x$ is data, not an identity paired with a separate execution state. No code/control decomposition is required.

**Definition 1.2 (Common execution relation).**

$$\chi\subseteq (G\times X)^2.$$

**Rule 1.3 (Execution).**

$$\frac{((g,x),(g',x'))\in\chi}{g;x\to_1 g';x'}.$$

**Theorem 1.4 (State-machine realization).** Take $D=D_1$ and $\delta=\chi$. Then $\to_1=\delta$.

## 2. Concurrent Executor Machine ($\mathsf M_2$)

**Definition 2.1 (Configuration).** Let $U$ be an infinite set of executor names.

$$\Gamma:U\rightharpoonup_{\mathrm{fin}} X,\qquad D_2=G\times\mathsf{FinMap}(U,X).$$

Write $a[x]$ for a component of $\Gamma$, and $+$ for disjoint union of components. The executor name $a$ is a structural coordinate in the configuration, not an executor's executable data or a persistent identity (that is the executor identity of the Atomic Execution Model). Equal executor data may occur at distinct coordinates.

All new executor names are distinct from the live names in the full source state. Renaming executor names consistently in all components preserves the intended machine; labeled presentations are used in the formulas. The quotient by renaming may be taken for equivariant instances. No allocation history is part of the state.

**Definition 2.2 (Common relations).** Let

$$\begin{aligned}
\chi&\subseteq(G\times X)^2,\\
\beta_0&\subseteq G\times G\times X,\\
\beta&\subseteq G\times X\times G\times X,\\
\epsilon&\subseteq G\times X\times G.
\end{aligned}$$

These are common relations, not per-executor programs.

**Rule 2.3 (Execution).**

$$\frac{((g,x),(g',x'))\in\chi}{g;\Gamma+a[x]\to_2 g';\Gamma+a[x']}.$$

**Rule 2.4 (Allocation).**

$$\frac{(g,g',y)\in\beta_0}{g;\Gamma\to_2 g';\Gamma+b[y]}.$$

**Rule 2.5 (Executor-initiated allocation).**

$$\frac{(g,x,g',y)\in\beta}{g;\Gamma+a[x]\to_2 g';\Gamma+a[x]+b[y]}.$$

**Rule 2.6 (Elimination).**

$$\frac{(g,x,g')\in\epsilon}{g;\Gamma+a[x]\to_2 g';\Gamma}.$$

**Definition 2.7 (Semantics).** The transition relation is the union of the rule instances. A scheduler chooses an enabled executor or allocation. No fairness, physical parallelism, or scheduling policy is assumed.

**Theorem 2.8 (Single-executor realization).** Instantiate M1 with

$$X_1=\mathsf{FinMap}(U,X),\quad G_1=G,$$

$$((g,\Gamma),(g',\Gamma'))\in\chi_1\iff g;\Gamma\to_2 g';\Gamma'.$$

Under $i_2(g;\Gamma)=(g,\Gamma)$, M2 is realized exactly by the M1 dispatcher. Each M2 step has one M1 step. The single control value is now a finite configuration of executable data.

**Lemma 2.9 (Frame of execution).** Every ordinary execution changes only $g$ and the selected executor value. Allocation adds one component; elimination removes one component. The other existing executor values are unchanged.

## 3. Private Executor Machine ($\mathsf M_3$)

**Definition 3.1 (Private data specialization).** Let $B$ be the complete local data space. A possible presentation is $B=X\times V$, where $X$ is executable data and $V$ is private payload. The product is not required: executable information and private payload may be represented together as a single $d\in B$.

$$D_3=G\times\mathsf{FinMap}(U,B),\qquad M=g;\sum_{a\in A}a[d_a].$$

Ordinary data designated private is stored in $d_a$, not in $g$. Thus the global component does not provide an alias or direct access path to any private component. All accessible data, including executable data, are represented as data values; no independent executor type is introduced.

**Rule 3.2 (Execution).** For a common relation $\chi_3\subseteq(G\times B)^2$,

$$\frac{((g,d),(g',d'))\in\chi_3}{g;\Gamma+a[d]\to_3 g';\Gamma+a[d']}.$$

Rules 2.4–2.6 are inherited with $X:=B$ and the corresponding common relations.

**Theorem 3.3 (Concurrent realization).** Instantiate M2 with $X:=B$ and the M3 relations. The identity on configurations gives $\to_3=\to_2$. In a product presentation, $a[d]$ is simply $a[(x,v)]$ in M2.

**Corollary 3.4 (Private access).** An ordinary execution can depend on $g$ and $d_a$, but not directly on $d_b$ for $b\ne a$. It cannot change $d_b$. This also holds for executor-initiated allocation with respect to existing private components. It is structural access isolation, not information-flow secrecy against deliberate communication through $g$.

M3 extends the existing executor frame discipline to ordinary private payload; it does not require a new computational model or claim greater expressive power than M2.

## 4. Channel Machine ($\mathsf M_4$)

### 4.1 Resource algebra

**Definition 4.1 (Data algebra).** Fix a commutative monoid

$$\mathsf C=(C,+,0_C).$$

Specialize the complete local data space to $B=C$. Executable information is included in these data. This is a model choice, not an assertion that every arbitrary $B$ admits such a representation.

**Definition 4.2 (Resource configuration).** For a resource coordinate set $R$,

$$\mathsf{Res}(R,C)=R\rightharpoonup_{\mathrm{fin}} C.$$

For a finite live set $S\subseteq R$, its payload space is $C^S=\prod_{r\in S}C$. A resource value is denoted $r[d]$. The configuration algebra has partial composition by disjoint union, with unit the empty map.

$$r[0_C]\ne 0,\qquad r[d]+s[v]\text{ defined for }r\ne s.$$

The left $+$ on configurations is disjoint union; the $+$ on payloads is the monoid operation. Resource existence is not determined by nonzero payload. A space is a product of resource coordinates, not an additional runtime object.

### 4.2 Channels and global state

**Definition 4.3 (Endpoints).** Let $E$ be an infinite set of channel names.

$$\Sigma=\{+,-\},\quad P_E=E\times\Sigma,\quad p=e^\sigma,\quad \bar p=e^{-\sigma}.$$

**Definition 4.4 (Shared state).** Let $L\subseteq_{\mathrm{fin}}E$, and let $P_L=L\times\Sigma$ be the live endpoints.

$$g=(L,o,h),\quad o:P_L\to U,\quad h:P_L\to C.$$

A channel consists of two resource coordinates $e^+,e^-$, with data $h(e^+),h(e^-)$. The two signs are symmetric.

**Definition 4.5 (State and validity).**

$$D_4=\{(g,\Gamma)\mid \Gamma\in\mathsf{FinMap}(U,C),\ \operatorname{im}(o)\subseteq\operatorname{dom}(\Gamma)\}.$$

Write $A=\operatorname{dom}(\Gamma)$, $d_a=\Gamma(a)$, and $O_a=o^{-1}(a)$. Each endpoint has exactly one owner. Every live channel has both endpoints and both data resources.

All allocation rules use names absent from the full source state. Deleted names may be reused. The shared state has no private payloads. Endpoint names occurring in ordinary data confer no ownership.

**Definition 4.6 (Payload spaces).** Use disjoint coordinate sets for private and channel resources. For fixed topology $(A,L,o)$, the payload coordinates are

$$R_M=A\sqcup P_L,\qquad D_{\mathrm{payload}}=C^{R_M}.$$

A private resource is $a[d_a]$; a channel resource is $p[h_p]$. Its owner is $o(p)$; its reader is $o(\bar p)$.

For each $a,b\in A$, define the directed endpoints $S_{ab}$ and the block payload space $E_{ab}$

$$S_{ab}=\{p\in P_L\mid o(p)=a,\ o(\bar p)=b\},$$

$$E_{ab}=C^{S_{ab}\sqcup(\{a\}\text{ if }a=b\text{ else }\varnothing)}.$$

The expression for $E_{ab}$ includes the private diagonal resource and any co-located channel resources. Thus for fixed topology,

$$C^{R_M}\cong\prod_{a,b\in A} E_{ab}.$$

### 4.3 Data access

**Definition 4.7 (Access).**

$$I_a=\{a\}\sqcup\{\bar p:p\in O_a\},\qquad W_a=\{a\}\sqcup O_a.$$

$$D_a^{in}=C^{I_a},\qquad D_a^{out}=C^{W_a}.$$

$I_a$ and $W_a$ are the readable and writable coordinates of $a$; $D_a^{in}$ and $D_a^{out}$ are its input and output payload spaces. An endpoint owner may append to its outgoing resource and consume from its complementary resource. It may read and write its own private resource. The outgoing data of a singly owned endpoint are not readable by its owner. If both endpoints are owned by the same executor, that executor holds both read and write permissions. Without co-located endpoints, $I_a\cap W_a=\{a\}$.

**Rule 4.8 (Private computation).** Let $\ell\subseteq C^2$ be a common computation relation.

$$\frac{(d,d')\in\ell}{a[d]\to_4 a[d']}.$$

The relation acts on complete local data. It does not modify channel resources or ownership. This is a subrule of execution, not a prohibition on other kinds of execution changing global data.

**Rule 4.9 (Write).** For $o(p)=a$,

$$a[d+v]+p[u]\to_4 a[d]+p[u+v].$$

**Rule 4.10 (Read).** For $o(\bar p)=b$,

$$p[u+v]+b[d]\to_4 p[u]+b[d+v].$$

All unmentioned components are unchanged. Write is uniform in the old outgoing value $u$; its enabledness and choice of $v$ cannot inspect $u$. Read uses a monoid decomposition of the incoming value. There is no FIFO assumption, no cancellation axiom, and no implicit copy of ownership. Ordinary data may be produced or copied by the private computation relation if it allows that operation.

Thus data movement has the form

$$a\ \longrightarrow\ p\ \longrightarrow\ b.$$

This is a pair of asynchronous transitions, not a joint update of two private resources.

### 4.4 Global structural transformations

At M4, topology transformations are not subject to local initiation permissions. Every rule preserves validity and the payloads not explicitly modified. All conditions refer to the full source state. A rule may update the global state while leaving all existing private data unchanged.

**Rule 4.11 (Allocation).** Add one fresh executor $b[v]$. Optionally allocate a finite set of fresh channels between $b$ and existing executors, with each new channel's two resource values initialized to $0_C$. No old channel or private payload changes. Allocation may be administrative or initiated by a live executor. This is one atomic allocation transition.

**Rule 4.12 (Channel creation).** For any existing executors $a,b$, possibly $a=b$, introduce a fresh channel $e$ with

$$o(e^+)=a,\quad o(e^-)=b,\quad h(e^+)=h(e^-)=0_C.$$

No private payload changes.

**Rule 4.13 (Endpoint reassignment).** For any live $p$ and any existing $b$,

$$o'=o[p\mapsto b],\qquad L'=L,\qquad h'=h.$$

No private payload changes. Access follows current ownership, including access to pending data. This is not copying an endpoint.

**Rule 4.14 (Empty channel reduction).** If

$$o(e^+)=o(e^-),\qquad h(e^+)=h(e^-)=0_C,$$

remove $e$ from $L$ and remove both entries from $o,h$.

**Rule 4.15 (Executor reduction).** If $O_a=\varnothing$, remove $a[d_a]$ from the private configuration. No other component changes.

**Convention 4.16 (Frame and semantics).** The rules above define $\to_4$ by their admissible instances in the complete state. Resource-pattern notation changes precisely the mentioned coordinates, with all other coordinates framed. Allocation, owner existence and reduction conditions are checked globally, not merely in a fragment. Reductions are included in the transition relation and are not automatically scheduled.

### 4.5 Private-executor realization

**Theorem 4.17.** There is a compatible M3 instance with $B=C$ and global space

$$G_3=\coprod_{L\subseteq_{\mathrm{fin}}E}\left(U^{P_L}\times C^{P_L}\right)$$

for which the inclusion $i_4:D_4\hookrightarrow D_3$ is a one-step refinement.

**Proof.** Each private computation, write and read changes the global state and at most the selected private component, so is an instance of 3.2. Channel creation, endpoint reassignment and empty channel reduction change only $g$; choose an existing participant as the selected component and leave its value unchanged. Allocation adds exactly one component and may change $g$, as permitted by 2.4 or 2.5. Executor reduction removes exactly one component, as permitted by 2.6. Choose the M3 common relations to include these rule tuples (or use their unrestricted structural envelopes). The M4 validity and ownership guards restrict these instances. Therefore each M4 transition is a single valid M3 transition. $\square$

The proof is about the structural footprint of the rules. It does not rely on direct access to the private payload of another executor. In particular, moving an endpoint only changes the global ownership map, not the other executor's private data.

## 5. Capability Channel Machine ($\mathsf M_5$)

### 5.1 Ownership as authority

**Definition 5.1 (State).** $D_5=D_4$.

**Definition 5.2 (Context).** The context of $a$ is its private data, its owned endpoints and its incoming resource values:

$$V_M(a)=\left(d_a,O_a,(h(\bar p))_{p\in O_a}\right).$$

No access to unrelated topology, unrelated private data, or the contents of outgoing-only resources is needed for the rules below. The machine resolves endpoints using ownership. Fresh allocations are chosen by the machine, not by inspecting the global name set from executor data.

**Definition 5.3 (Connection).**

$$a\sim_q b\iff o(q)=a\land o(\bar q)=b\land a\ne b.$$

Authority is possession of a live endpoint. This is structural authority, not an application authorization policy. A bare name in $d_a$ is not an endpoint capability.

### 5.2 Local transformation algebra

Inherit Rules 4.8–4.10 and 4.14–4.15. Replace unrestricted allocation, creation and reassignment (4.11–4.13) by the following rules. No action grammar or independent action interpreter is introduced.

**Rule 5.4 (Spawn).**

$$a[d+v]\to_5 a[d+v]+b[v]+e_{ab}[0_C,0_C].$$

Here $b$ and $e$ are new in the full source state, and $e_{ab}[u,w]$ denotes a channel with $o(e^+)=a$, $o(e^-)=b$, $h(e^+)=u$, $h(e^-)=w$. The new private data $v$ include all executable information. The parent payload is preserved. The signs may be exchanged consistently. No old capabilities are copied to the child.

**Rule 5.5 (Duplication).** If $o(q)=a$ and $b=o(\bar q)$, possibly $b=a$,

$$e_{ab}[u,w]\to_5 e_{ab}[u,w]+f_{ab}[0_C,0_C]$$

where the notation for the existing channel may be oriented by $q$ rather than by its original sign. Equivalently, for a new $f$, set $o(f^+)=a$, $o(f^-)=b$ and both new resource values to $0_C$. Old data and ownership are preserved. An owner of either endpoint may initiate duplication. If $a$ owns both ends of $q$'s channel, the new channel has both ends at $a$.

**Rule 5.6 (Endpoint transfer).** If $o(p)=o(q)=a$ and $b=o(\bar q)$, possibly $b=a$,

$$o'=o[p\mapsto b],\qquad h'=h,\qquad L'=L.$$

The transmitting executor need only hold $p$ and $q$. The target is the complementary owner of $q$, resolved by the machine. In particular $p=q$ is allowed. If $b=a$, ownership is unchanged.

**Remark 5.6a (Self-targets).** Rules 5.5 and 5.6 do not require $a\ne b$. The meaning of a duplication or a transfer along $q$ is the same whoever owns $\bar q$: the new end or the endpoint goes to the complementary owner of $q$. With $a\ne b$ required, whether the step is enabled would depend on whether $\bar q$ is $a$'s, which a later model in which executors compute on earlier observations cannot see ([preservation of executability](distributed.md#preserving-executable)). Channels with both ends at one executor already arise by Rule 5.6 with $p=q$ and are reduced by Rule 4.14, so no new kind of state is introduced. Every run of the rules with $a\ne b$ required is also a run of these rules. Both the read and write permissions associated with $p$ move to $b$. The channel payloads are not copied or erased. The rule works in either direction because either endpoint can be $q$.

**Definition 5.7 (Transition).** $\to_5$ consists of the inherited data and reduction rules and 5.4–5.6, applied in the full state. The common execution semantics may further restrict which enabled rule is selected, provided that choice is based on local accessible data; no per-executor transition relation is required.

### 5.3 Refinement and consequences

**Theorem 5.8 (Channel refinement).**

$$D_5=D_4,\qquad \to_5\subseteq\to_4.$$

**Proof.** The inherited rules are identical. Spawn is an instance of linked allocation (4.11) with one new channel and a locally selected initial payload. Duplication is channel creation (4.12) between $a$ and the complementary owner of $q$. Transfer is endpoint reassignment (4.13) constrained by current ownership and an existing connection. Each is one M4 step. $\square$

**Theorem 5.9 (Linear ownership).** Every live endpoint has exactly one owner, and every live channel has exactly two directional resource coordinates.

**Proof.** Creation and allocation add paired fresh entries; reassignment updates one value of the ownership function; reduction deletes paired entries; executor reduction requires no owned endpoints. All other rules leave the relevant maps unchanged. $\square$

**Theorem 5.10 (Private isolation).** An execution of an existing executor never directly reads or modifies another existing executor's private payload. Data cross executor boundaries only through channel resources.

**Proof.** The private computation relation takes one private payload. Write and read each change one private coordinate and one channel coordinate. Spawn creates a new coordinate from parent data without changing another existing one. All topology rules leave existing private coordinates unchanged. $\square$

**Theorem 5.11 (Structural locality).** A new channel connects an executor to its newly allocated child, two already connected executors, or an executor to itself when it owns both ends of an existing channel. An existing endpoint that changes owner moves only to a current neighbor of its owner.

**Proof.** These are exactly the premises of 5.4–5.6: the new end or the endpoint goes to the complementary owner of $q$, which is a neighbor if it differs from $a$. $\square$

**Theorem 5.12 (Component isolation).** Distinct connected components of the undirected ownership graph cannot be merged by M5 transitions. New executors belong to their parent's component.

**Proof.** Spawn adds a vertex and a channel within the parent's extended component. Duplication adds an edge, possibly a loop, inside a component. Reassignment moves an endpoint across an existing edge, hence within the same component. Reduction only deletes vertices or edges. Data rules leave the graph unchanged. Apply induction over finite executions. $\square$

**Corollary 5.13 (Derived connection).** If $a\sim_p b$ and $a\sim_q c$ with $b\ne c$, duplicate the channel selected by $p$ to obtain a fresh endpoint at $a$, then transfer that endpoint through $q$. A channel between $b$ and $c$ is thereby constructed without an arbitrary remote creation primitive.

**Corollary 5.14 (Empty terminal).** The empty M5 configuration has no transition, since standalone allocation is not an M5 rule. The initial state is a parameter, not a mandatory root construction.

## 6. Refinement summary

$$\boxed{\mathsf M_5\preceq\mathsf M_4\preceq\mathsf M_3\preceq\mathsf M_2\preceq\mathsf M_1\preceq\mathsf M_0}$$

| Refinement | State interpretation | Transition interpretation |
|---|---|---|
| M1 → M0 | $G\times X$ as $D$ | Common relation as $\delta$ |
| M2 → M1 | Executor configuration as control data | Dispatcher |
| M3 → M2 | Complete private payload as executable data | Inherited lifecycle and execution |
| M4 → M3 | Ownership and channel resources as global data | One selected private component or lifecycle step |
| M5 → M4 | Identical state space | Restriction of global topology transformations |

For these compatible instances every arrow is a one-step refinement, not merely a multi-step simulation. The invariant-transfer statement of 0.3 therefore applies transitively. This does not transfer arbitrary liveness, fairness or expressiveness theorems.

## 7. Scope and open choices

- Names are fresh relative to the source state only. There is no history, allocation log or lifetime freshness.
- Data are a commutative monoid, not necessarily a free or cancellative monoid. A read or write operates on a monoid decomposition; concrete execution semantics may restrict decompositions.
- Endpoints are paired, symmetric and transferable. Channel names are not capabilities by themselves. There is one bidirectional channel, not two independently owned reverse channels.
- Executor names are structural coordinates, not additional executor data or persistent identities. An implementation that exposes or stores such names needs a corresponding equivariant interpretation.
- Empty co-located channels may be reduced. Disposal or absorption of nonempty co-located channel data, mandatory normalization, and scheduling are intentionally not specified. Consequently, isolated executors are reducible, not automatically absent from all valid states.
- The linked-allocation rule in M4 and the shared-state update in upper lifecycle rules are deliberate choices to obtain single-step refinement of Spawn. Without these choices a multi-step refinement would be needed.
- Capability authority governs only structural ownership and local channel manipulation. Registries, providers, types, application authorization, traces, restore and recovery belong to later models.

The proofs above are mathematical rule arguments; they are mechanized in `lean/Entelia/Foundation/`.

### Lean names

| Statement | Lean |
|---|---|
| 0.3 refinement and invariants | `Refines.trans`, `Refines.pullback_invariant`, `SimulatesStar.pullback_invariant`, `m0_invariant_to_m5` |
| Theorem 1.4 | `m1_realizes_m0`, `m1_refines_m0` |
| Theorem 2.8 | `m2_realizes_m1`, `m2_refines_m1` |
| Lemma 2.9 | `step2_frame_and_lifecycle`, `step2_equivariant` |
| Theorem 3.3 | `m3_realizes_m2`, `m3_refines_m2` |
| Corollary 3.4 | `private_data_isolation`, `private_execution_independence`, `private_allocation_independence` |
| 4.1–4.4 validity, ownership, access | `step4_preserves_valid`, `m4_linear_ownership`, `m4_unique_live_owner`, `m4_paired_channel_endpoints`, `payloadDecomposition`, `readable_inter_writable_eq_self`, `write_uniform_in_outgoing_buffer`, `read_requires_complementary_ownership` |
| Theorem 4.17 | `m4_refines_m3` |
| Theorem 5.8 | `m5_refines_m4`, `step5_preserves_valid` |
| Theorem 5.9 | `m5_linear_ownership`, `m5_paired_channel_endpoints` |
| Theorem 5.10 | `m5_private_isolation`, `context_sufficiency` |
| Theorem 5.11 | `structural_locality_new_channel`, `structural_locality_transfer` |
| Theorem 5.12 | `component_isolation`, `component_isolation_steps` |
| Corollary 5.13 | `derived_connection` |
| Corollary 5.14 | `empty_state5_unique`, `empty_terminal` |
| 6 the refinement chain | `m5_refines_m3`, `m5_refines_m2`, `m5_refines_m1`, `m5_refines_m0`, `simulation_inherits_m5_inductive`, `simulation_inherits_m5_invariant`, `simulation_inherits_component_isolation` |
