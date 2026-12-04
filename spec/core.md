# Entelia — Core

**Standard specialization draft** · Depends on [`kernel.md`](kernel.md) and [`engine.md`](engine.md).

## 0. Role

$$\mathsf{Core}=\mathsf{Engine}+\mathsf{StandardProviders}+\mathsf{ProviderSDK}.$$

Core supplies common execution patterns and implementations. Auth/Session, Agent and Tool are specifications and Provider specializations, not privileged kinds of executor. Core must not introduce a new Kernel transition or bypass channel ownership. The concrete implementations are extensible, not uniquely prescribed by this model.

## 1. Provider development contract

A developer supplies:

- A Provider specification and the specifications it can provide, including initial-state predicates and local transition relations.
- Worker implementations supporting those specifications, implementing the Engine's effect contract (observation, assignment, returned result); registration, readiness and scheduling are implementation choices.
- Provisioning and authorization rules satisfying the Kernel contract, including correlated success/rejection and safe closure.

The SDK may automate encoding, context decoding, request correlation, readiness, generation of legal proposals and error handling. It must not expose an unchecked global state mutation API. A Worker may execute both the Provider and its children; multiple Workers may implement the same specification. All creation is logical Provider-driven Spawn, including when a Worker returns a new executor descriptor to Engine.

For a Provider specialization $s$, define

$$\operatorname{Conforms}(s)\iff\operatorname{ConformsProvider}(s)\land\text{the local specification contracts of K1, K3 and K5 hold}.$$

Kernel safety does not assume this predicate (K3.1): it is the obligation that an implementation produces results the Kernel accepts under the stated conditions. In Lean, unpack it into rule-specific obligations (initial-state validity, policy/issuer evidence, local proposal realization, required links, failure and cleanup). Do not define it as the final Core safety theorem. From these obligations, prove that introducing the specialization preserves Kernel validity and that its execution refines Kernel under the Worker contract.

## 2. Auth Provider and Session

### C2.1 (Auth specification)

Auth is a Provider executor implementing a generalized authentication/authorization state machine:

$$s_A=(B_A,I_A,\mathcal T_A).$$

$B_A$ contains authentication state, user/principal bindings and the authorization policy/evidence required by the chosen implementation. Concrete credentials, token formats and policy languages are specialization parameters. The minimal closed-world witness uses a finite set of principals and explicit grants, with an operator-installed Auth issuer. Auth cannot make itself trusted merely by issuing a message. Its issuer role is endorsed by an operator-authorized Root commit (K2.5, K4.4).

Auth handles two kinds of requests, represented as ordinary data:

$$\operatorname{Authenticate}(v)\leadsto \operatorname{Approve}(\alpha)\;\text{or}\;\operatorname{Reject},$$
$$\operatorname{Authorize}(\alpha,q)\leadsto \operatorname{Grant}(\alpha')\;\text{or}\;\operatorname{Reject}.$$

Approval requires the chosen authentication relation. Issuance/delegation must satisfy K2.5, bind the grant to its subject and scope, and record the decision as trusted evidence. No unapproved authority escalation. Failed authentication does not create a Session. This defines a general state-machine interface, not an assumption that a particular real-world authentication mechanism is secure.

### C2.2 (Session provision)

A boundary client obtains an authorized binding to the Auth Provider through Root (the bootstrap boundary may have narrowly scoped permission to request login without an authenticated user grant). Auth receives the login request over this binding. On successful authentication it provides a Session executor:

$$d_{session}=(s_{session},\alpha_{user},H_0,b_0).$$

The grant scope and subject come from the verified Auth decision. Provision uses Kernel K3; the Session has a Root control link and a service link to its requester/boundary peer. The external Session API maps authenticated user traffic to that logical connection. It must not expose arbitrary executor/private state access. The external adapter is a physical interface realizing the logical boundary peer; it does not rewrite Kernel state on behalf of users. Registration/login routing may be exposed by an initial API, but Root does not implement credential verification or application request handling.

### C2.3 (Session computation)

$$s_{session}=(B_{session},I_{session},\mathcal T_{session}).$$

A Session handles user requests, responses and authorized external connection information within its specification. It may request bindings to Providers or already published executors. An Agent needing user input may request a binding to a Session through Root; Root checks authority and target acceptance, then establishes a direct channel. Subsequent requests flow directly:

$$User\leftrightarrow Session\leftrightarrow Agent.$$

An authenticated user connection must be associated with the correct Session grant; user-supplied session names or endpoint names alone are insufficient. Session closure/revocation behavior belongs to the chosen Auth/Session policy and must obey Kernel lifecycle and current authority checks. Root performs binding and publication only, not ordinary user traffic.

### C2.4 (Proof obligations)

Auth decisions justify all issued grants; rejection produces no Session; Session initialization binds the correct principal and authority; external Session inputs are associated with the authenticated subject; unauthorized Session binding is rejected; user input reaches an Agent through authorized channels only. These are conditional on the authentication/transport trust contract. A concrete finite Auth witness must demonstrate both approval and denial. Do not claim proof of cryptographic security from the abstract state machine.

## 3. Agent Provider

An Agent Provider provides executors satisfying a chosen Agent specification

$$s_{agent}=(B_{agent},I_{agent},\mathcal T_{agent}).$$

The abstract state $B_{agent}$ may contain task state, observations, plans and model outputs. No particular LLM, prompting method, planning algorithm or fixed agent loop is part of the Kernel or this minimal Core contract. A Worker may execute a local model or call a remote implementation under the external-effect contract.

A request from a Session can be bound to the Agent Provider via Root. The Provider validates the requested initialization and obtains scoped authority, then provides an Agent linked to requester and Root. An Agent may execute internal computations, communicate with its Session, request another binding or ask a Provider to create another executor. No direct access to a Tool's workspace or another executor's private state is granted by being an Agent.

For verification, construct a finite deterministic example specification that consumes a task, requests a Tool or a user input, receives a response, produces a result and closes its channels. Prove each rule satisfies the local and authority contracts. More general nondeterministic/LLM implementations must satisfy the same safety contract but are not assumed to produce correct answers, terminate, or meet task goals. This is conformance of execution, not proof of intelligence or output quality.

## 4. Tool Provider and Workspace

### C4.1 (Workspace)

Tool provides a logical executor wrapping an external environment. Let $Z$ be environment state, $Q_T$ external operations and $R_T$ observations/results. A workspace $w$ determines an authorized projection/access relation over $Z$ and a permitted operation set. It is not necessarily a filesystem directory.

$$\operatorname{Access}(w,\alpha,q,z),\qquad q\in Q_T.$$

A concrete workspace can describe files, processes, services or remote resources. Its implementation must enforce this relation at the external boundary, not merely document it. Authority to invoke a Tool is not authority to access all of $Z$. The Tool Provider must configure the initial workspace and scoped grant for the created Tool executor.

### C4.2 (Tool execution)

$$\mathcal T_{ext}\subseteq Z\times Q_T\times Z\times R_T.$$

For an allowed request, the Worker may realize $(z,q,z',r)\in\mathcal T_{ext}$ and return a logical proposal describing the result. Logical computation uses the Tool specification, Kernel grants and owned channels. The external operation is not in general atomic with Kernel commit. The Engine does not interpret external effects: whether an external operation was not performed, completed or has an uncertain outcome is determined by the Tool executor and its Worker, according to the Tool's specification, and so are retries and compensation. An Engine $\mathsf{Fail}$ ends a job logically and says nothing about the external effect. A Tool failure is ordinary result or state data, not a new Machine primitive.

### C4.3 (Workspace conformance)

Prove that every modeled external invocation is authorized and within its workspace, outputs enter the logical system via the legal execution contract, and failures cannot grant new logical capabilities. Instantiate a closed simulated workspace (e.g. a finite key/value store) for mechanical witnesses. For real file systems, network services or command execution, scope enforcement and the external relation require separate implementation evidence. Do not assume unrestricted external effects are reversible. Checkpoint restoration covers logical Tool state; workspace rollback is only guaranteed for a workspace implementation explicitly supporting it.

## 5. Complete execution witness

Construct a concrete finite trace using a single compatible M5 instance, Kernel, Engine and Core specifications:

| Stage | Witness |
|---|---|
| Bootstrap | Operator boundary and Root with valid initial authority |
| Register | Compatible Workers available; Root provides and publishes Auth, Agent and Tool Providers |
| Auth | Authorized login request yields Session; denied request yields rejection without a child |
| Bind | Session requests Agent Provider binding; Root duplicates/transfers a channel |
| Provide | Agent Provider obtains scoped grant, spawns Agent and connects it to Session and Root |
| Execute | Engine starts a job of the Agent (Start, recording its observation); its Worker computes; Engine applies the result (Done) |
| Tool | Root binds Agent to Tool Provider; Tool Provider creates workspace-scoped executor; Agent sends request and reads result |
| User interaction | Agent connects to authorized Session or uses its existing link, obtains a user response without Root relaying ordinary messages |
| Close | Result delivered; relevant ordinary channels drained/closed; unregistration and control-link release; endpoint-free reduction |
| Recover | Restore a valid logical checkpoint; invalidate old attempts; demonstrate no stale/duplicate commit |

The trace is existential, not proof every request eventually completes. Include a separate unauthorized binding/Tool invocation rejection and an external-failure/uncertain-outcome example (no claimed undo). Root, Providers and other persistent services may remain live after a task ends. Verify a task lifecycle through termination rather than requiring the entire machine to become empty.

## 6. Core verification obligations

| ID | Theorem |
|---|---|
| C-T1 | Auth Provider and Session satisfy the common Provider/specification contract. |
| C-T2 | Agent Provider and the example Agent satisfy the same contract. |
| C-T3 | Tool Provider and simulated workspace satisfy the same contract and workspace access policy. |
| C-T4 | Auth issuance and Session binding preserve authority integrity; denial cannot create unauthorized executors. |
| C-T5 | Standard Provider extension preserves Kernel invariants under its explicit conformance hypotheses. |
| C-T6 | Concrete end-to-end trace projects through Engine and Kernel into the verified Foundation, with the restoration boundary stated separately. |
| C-T7 | All modeled reachable committed Core states are valid; explicit negative witnesses reject unauthorized operations and stale results. |

Prove the contracts for concrete minimal instances, not merely by assuming that all Providers conform. Preserve parameterization for alternative implementations. Report Lean build, theorem signatures and axiom dependencies. Provider SDK, production authentication, real Worker code, external APIs and physical environment security are separate implementation work. No additional Foundation axioms, kernel-special Agent rules, queue types or privileged Tool resources are required.
