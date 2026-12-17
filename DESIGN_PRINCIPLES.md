# Entelia — Architectural and Formalization Principles

**Entelia's purpose.** Let developers define arbitrary programs and run them in a safe distributed execution environment: structural safety for every program, $\forall\mathcal B.\ \operatorname{Safe}(\mathsf M_{\mathcal B})$, and program guarantees under conformance, $\operatorname{Conforms}_A\Rightarrow\operatorname{Guarantees}_A$ (`spec/overview.md` §1). Every model serves this purpose; the Typed Program Model is the last general model, and Entelia-Core is its instantiation as the actual system.

## 0. First Question: Is This an Actual Problem?

Before asking whether a definition or mechanism is necessary, establish whether the problem itself is necessary. The working order is:

1. Identify the actual purpose of the current model.
2. Identify the semantic guarantees required to achieve that purpose.
3. Determine whether an actual mathematical deficiency prevents those guarantees.
4. Only then consider additional definitions, assumptions, restrictions or mechanisms.

Do not reverse this order by imagining functionality and then searching for a justification for it. In particular:

- Do not invent requirements.
- Do not anticipate hypothetical Typed Program Model protocols.
- Do not design features for hypothetical future use cases.
- Do not turn speculative functionality into open architectural decisions.
- Do not keep unnecessary features as deferred work or future extensions.
- Do not impose restrictions simply because a feature is not currently supported.
- Do not preserve concepts from an earlier design merely because they already exist.
- Do not introduce additional semantics to make an illustrative example work.

If a feature has no established requirement, discard it without presenting implementation options. The same holds for theorems: a property unrelated to the current model's purpose is not proved, and no definition or assumption is added to prove it.

Do not confuse internal resource identity and allocation safety, which serve history, replay and restore, with application-level addressing or references stored inside data.

## 1. Fundamental Principle

Each model introduces only the concepts it needs to express its own semantics.

A lower model must not anticipate, encode, or solve problems that belong to a higher model.

The objective is not a model that describes every concern of a production system. It is the smallest mathematically sufficient model from which higher-level systems can be built.

Every new definition, restriction, assumption, invariant and theorem must be justified within the model that introduces it.

When something can be expressed with existing definitions and relations, prefer composition and derivation to a new primitive.

The models are mathematical models, not software architecture layers. The Mathematical Foundations ($\mathsf M_0$–$\mathsf M_5$) are a chain of one-step refinements; the Atomic Execution Model, the Distributed Execution Model and the Typed Program Model are models of their own, each built on the one before it, related as described in `spec/overview.md` §2. How an implementation is divided into components is decided separately.

**Each model exists to solve one problem.** It adds only the semantics that problem needs:

| Model | Problem it solves | Main concepts | What it proves |
|---|---|---|---|
| Mathematical Foundations ($\mathsf M_0$–$\mathsf M_5$) | How is computation structured? | Resource, operation | Algebraic properties of the resource model |
| Atomic Execution Model | How is the computation of a logical executor realized by a physical Worker? | The unit execution of one executor, applied atomically; history, replay, restore; Worker semantics: opportunities, outcomes, robustness | Atomicity, commit safety, replay, restore |
| Distributed Execution Model | How are Atomic Execution Model executions realized safely when computation is asynchronous and distributed? | Execution right, activation, local view, durability | Simulation of an activation's local execution against the changing authoritative Atomic Execution Model state; exclusive rights; durability |
| Typed Program Model | How does each executor run a program that a developer defines? | Executor types and their programs, dispatched by type; conformance of Workers to those programs | Interface semantics and their realization through the Distributed Execution Model, for conforming executors |

Nothing beyond these purposes enters the current design without an established requirement. The aim is not a framework that anticipates everything; it is the smallest sufficient mathematical model.

To decide where a concept goes, ask whether the model's own problem needs it:

- Does the Atomic Execution Model's atomic execution or restore need authorization? No, so authorization is not in the Atomic Execution Model.
- Does the Distributed Execution Model's concurrent execution safety need a provider? No, so a provider is not in the Distributed Execution Model.

## 2. Model Boundaries

### Mathematical Foundations (M0–M5) — Resource and Computation Structure

Foundation defines the mathematical structure of computation:

- Executors and private resources.
- Channels and directional payloads.
- Ownership and resource access.
- Data movement and private computation.
- Executor creation and reduction.
- Channel creation, duplication, transfer and reduction.

The existing M0–M5 models are the basis of all later models.

Do not modify or extend Foundation to meet the needs of the Atomic Execution Model, the Distributed Execution Model, the Typed Program Model or an implementation, unless a genuine mathematical deficiency in Foundation has been demonstrated.

Foundation stays independent of executor types, application protocols, execution rights, storage, scheduling and external effects.

### Atomic Execution Model — Executor Lifecycle and Atomic Execution

The Atomic Execution Model makes Foundation computation atomic, traceable and restorable. Its responsibilities are limited to:

- Legal compositions of Foundation operations by one executor.
- Atomic execution and commit.
- Execution history, replay and restore.
- Executor identity, derived from history: the step that created the executor.

The Atomic Execution Model introduces no new primitive resource operation, and it does not interpret executor data. It has the same resource state space as M5, with no executor types, no specifications, no encodings and no type preservation. If a system needs types, the Typed Program Model defines them as a structure of data.

"Robust" in the Atomic Execution Model means logical: executions are atomic, history explains every state, and any committed prefix can be restored. Survival of physical failures is the Distributed Execution Model's durability.

An execution is a finite legal sequence of Foundation operations by one executor:

- the actor stays fixed throughout the execution;
- each operation must be legal in the state immediately before it;
- the number and combination of operations are unrestricted, unless a restriction follows from Foundation legality or from an explicitly stated Atomic Execution Model invariant.

A commit atomically applies and records one execution.

Do not introduce dedicated operation kinds for compositions that existing operations already express. Binding, provisioning, requesting, responding, registration, authentication and authorization are not primitive Atomic Execution Model operations.

The Atomic Execution Model must not define executor behaviours, types, state machines, initial-state predicates or behavioural specifications.

### Distributed Execution Model — Execution Rights and Concurrent Computation

The Distributed Execution Model realizes Atomic Execution Model executions in a system where computations may run concurrently, take arbitrary time and fail. Its responsibilities are limited to:

- Maintaining the authoritative Atomic Execution Model state.
- Providing executor-local observations.
- Delegating, validating, releasing and revoking execution rights.
- Validating and atomically committing Atomic Execution Model executions.
- Preserving committed state durably.
- Recovering from the loss of Distributed Execution Model or Worker local state.

Rules for execution rights:

- **Scope.** An execution right concerns one executor. It grants the right to propose executions for that executor, not direct access to the authoritative state.
- **Several commits.** A Worker may commit several times while it holds an execution right. Each commit remains a separate atomic execution.
- **End of a right.** Releasing or revoking an execution right must prevent further commits under that right.

The Distributed Execution Model's central result is a simulation: a Worker computes from the local view it observed when its activation began, while other executors commit. The execution it builds must be applied to the actual, later Atomic Execution Model state with the same meaning. Changes by others (data and endpoints) stay outside the local view until a later activation.

Creating an executor (a Spawn) and running it (an activation) are independent events. The Distributed Execution Model has no executor types and no providers. Which program runs an executor is an implementation choice.

The Distributed Execution Model must not redefine Atomic Execution Model operations or introduce alternative Atomic Execution Model execution semantics.

What a Worker does outside the model while it computes is not a Distributed Execution Model concern. It is not an Atomic Execution Model transition, and Atomic Execution Model restore does not undo it.

The journal is the logical history, not the Store's content. Which past points stay restorable is a Distributed Execution Model decision over time (forgotten points), not an Atomic Execution Model concept: the Atomic Execution Model may restore any prefix, and the Distributed Execution Model's Store keeps what its forward transitions and its restorable points need ([restorable points](spec/distributed.md#restorable-points-and-the-stores-representation)).

### Typed Program Model — Specialized Executor Semantics

The Typed Program Model defines actual system functionality, using the Atomic Execution Model and the Distributed Execution Model. It is designed when the work reaches that model, from the requirements established then; nothing about it is fixed in advance.

If only a particular executor type or protocol needs a property, define and prove it at this model.

Do not modify the Atomic Execution Model or Distributed Execution Model merely to make a Typed Program Model property easier to prove.

### SDK and Implementation

SDK provides a programming interface for building executor executions. Implementation realizes the mathematical contracts of the lower models.

Neither SDK convenience nor implementation strategy justifies new mathematical primitives in Foundation, the Atomic Execution Model or the Distributed Execution Model.

The following are implementation concerns, unless a specific semantic guarantee requires otherwise: physical processes, threads, databases, network protocols, queues, leases, heartbeats, timeouts, scheduling, serialization and transport.

Specify the guarantee, not a particular mechanism for achieving it.

## 3. Rules for Introducing Definitions

First answer §0: **is this an actual problem that we need to solve?** If not, stop; the questions below are not reached.

Before introducing a new definition, answer these questions:

1. What semantic concept is missing?
2. Why is that concept necessary at this model?
3. Can it be expressed with existing definitions?
4. Can it be derived as a theorem instead of introduced as a primitive?
5. Does it constrain behaviour that should remain available to higher models?
6. What concrete property becomes impossible to state or establish without it?

If there is no satisfactory answer, do not introduce the definition.

None of the following is a reason to introduce a definition:

- It simplifies a proof.
- It resembles an existing software architecture.
- It may be useful in a future implementation.
- It makes an example easier to construct.
- A higher-level protocol currently needs it.

Distinguish semantic necessities from proof auxiliaries. Auxiliary definitions are acceptable when they add no semantic commitment.

**Report before adding.** When work on an established requirement seems to need a new definition, restriction or assumption, report four answers first, before writing it. The rule applies to genuine mathematical or semantic necessities, not to every imaginable feature:

- **Why necessary?** What can be stated or proved with it that cannot be without it.
- **Why this model?** Why it belongs here and not above.
- **Why not derived?** Why existing definitions cannot express it or yield it as a theorem.
- **What does it exclude?** Which computations or behaviours it removes from the model.

## 4. Rules for Restrictions and Assumptions

Every restriction removes behaviour from the model.

Introduce a restriction only when allowing the excluded behaviour would contradict an intended guarantee of the current model.

Prefer the weakest sufficient assumptions.

Do not introduce:

- Global restrictions to solve local problems.
- Permanent restrictions to solve temporary conditions.
- Mandatory protocols to support optional use cases.
- New modes to distinguish implementation strategies.
- Application-specific constraints in general execution semantics.

Do not assume any of the following unless it is explicitly required and justified: determinism, termination, decidability, fairness, eventual progress, bounded execution time, or finite computational representations.

Keep structural validity separate from application correctness. A structurally legal executor execution need not be a correct execution of a particular application.

## 5. Composition Before Specialization

Prefer compositions of existing operations to named compound primitives.

For example:

- Binding is a composition of Duplicate and Transfer.
- Creating and connecting an executor is a composition involving Compute and Spawn, and possibly Transfer and Send.

Their atomicity comes from the commit boundary, not from a dedicated operation kind.

The Atomic Execution Model should not enumerate every meaningful execution pattern. The restriction on an execution is its single actor and the legality of its constituent operations, not a limit on the number of operations.

Introduce a compound primitive only if legal composition cannot give its required semantics.

## 6. Semantic Contracts Before Mechanisms

Define what must hold, not how it must be implemented. For example:

- Specify exclusive valid execution rights, not leases.
- Specify rejection of stale proposals, not a mandatory versioning algorithm.
- Specify atomic durable state changes, not a particular database transaction protocol.
- Specify recoverability, not a recovery manager.
- Specify observation consistency, not a mandatory synchronization mechanism.

A concrete model may use these mechanisms to demonstrate realizability. Using them in one model does not make them part of the general specification.

Do not confuse a witness implementation with the mathematical definition.

## 7. Formalization and Proof Discipline

Lean verifies the intended mathematics. Proof convenience must not determine the architecture.

The dependency runs one way, and must not be reversed:

1. the mathematical specification determines the definitions;
2. the definitions determine the statements;
3. the proofs establish the statements.

When a theorem is difficult to prove:

1. Check whether the theorem is actually true.
2. Check whether it belongs to the current model.
3. Check whether its assumptions are sufficient.
4. Look for counterexamples.
5. Reuse existing lemmas and structural properties.
6. Revise the semantic definition only if a genuine semantic problem has been identified.

Rules:

- Do not strengthen definitions only to make proofs easier.
- Do not assume the desired conclusion under a different name.
- Do not use vacuous predicates, circular contracts, or overly restrictive models to obtain meaningless correctness theorems.
- Keep definitions, assumptions, derived properties and concrete witnesses separate.
- State every theorem's actual scope and assumptions explicitly.

## 8. Refinement and Preservation

Every higher-model model must preserve the semantics of the model below:

- **Atomic Execution Model.** Every committed execution corresponds to a finite legal M5 path.
- **Distributed Execution Model.** Every change to the authoritative logical state is accounted for by the existing Atomic Execution Model semantics, or by explicitly identified Distributed Execution Model metadata that does not alter those semantics.
- **Typed Program Model.** Every logical executor operation is expressed through the Distributed Execution Model and Atomic Execution Model contracts.

Prove preservation from the actual transition relations. Do not establish compatibility by assuming that the resulting state satisfies the desired invariant.

Distinguish mathematical atomicity from its physical realization. A mathematical commit defines a transition with no visible intermediate states; a concrete Store must satisfy the corresponding atomicity contract.

## 9. Safety, Liveness and Recoverability

Do not conflate safety with liveness:

- **Safety** establishes that invalid transitions cannot occur.
- **Recoverability** establishes that committed state survives failures and that execution can resume from an appropriate committed state.
- **Liveness** requires additional progress assumptions. It must not be silently inferred from safety or recoverability.

A Worker may fail, stop responding or never terminate. None of this may invalidate already committed Atomic Execution Model state.

External effects may have occurred even when a Worker fails. The Distributed Execution Model must not infer their outcome from the failure of an execution.

## 10. Concrete Model Requirements

After proving the abstract properties, construct a concrete model showing that the contracts are jointly satisfiable and non-vacuous. The model should exercise:

- Executor creation and identity derived from history.
- Data consumption and production.
- Several structural operations in one commit.
- Channel duplication and endpoint transfer.
- Executor termination.
- Concurrent computation of distinct executors.
- Several commits under one execution right.
- Revocation of an execution right and rejection of a stale proposal.
- Recovery after Worker or Distributed Execution Model failure.
- Restore and reference safety.

It exercises the model's own semantics, not application scenarios.

The concrete model must demonstrate the general semantics without imposing its implementation choices on the abstract model.

A successful example is evidence of realizability. It does not replace a general theorem.

## 11. Working Procedure

For each model, complete this sequence before going on to the next:

1. State the exact semantic contribution of the model.
2. Identify what is inherited unchanged.
3. Define the minimal additional mathematical structure.
4. State the intended guarantees.
5. Examine counterexamples and boundary conditions.
6. Formalize the definitions in Lean.
7. Prove the required properties.
8. Construct and verify a non-vacuous concrete model.
9. Audit dependencies, assumptions and axioms.
10. Confirm that no higher-model semantics have entered the model.

Ordering rules:

- Do not start Distributed Execution Model formalization while Atomic Execution Model semantics remain unresolved.
- Do not introduce Typed Program Model protocols while resolving Distributed Execution Model correctness.
- Do not change the Atomic Execution Model and Distributed Execution Model together to solve each other's problems. The Atomic Execution Model must first stand as a complete mathematical model on its own, and the Distributed Execution Model must then use the finished Atomic Execution Model.

When an architectural change becomes necessary, document the reason and its exact semantic consequences before changing the model.

## 12. Completion Criteria

A model is complete when:

- Its semantic contribution is explicit.
- Its definitions are sufficient and minimal.
- Its boundaries are respected.
- Its intended properties are formally established.
- Its assumptions are explicit and jointly satisfiable.
- Its concrete model is non-vacuous.
- Its relation to the preceding model is proved.
- Its Lean implementation builds successfully.
- Its proofs contain no `sorry`, `admit` or unauthorized axioms.

Completion does not require anticipating every future application or implementation.

## 13. Final Architectural Rule

Each model answers one question:

- **Foundation:** how computation is structured.
- **Atomic Execution Model:** how a Worker realizes the computation of a logical executor: unit executions applied atomically, history and restore, execution opportunities, and robustness against the Worker's behaviour and failure.
- **Distributed Execution Model:** how those executions are realized safely when computation is asynchronous and distributed, and how committed state survives failure.
- **Typed Program Model:** how each executor runs a program that a developer defines; the last general model: type-indexed specialized executor machines over the common executor machine, dispatched by each executor's type.
- **Concrete Execution Model:** the machine the actual system runs on: one Typed Program Model instance with open types, its execution contract and interfaces, and the guarantees proved for it, including on witness registry and provider programs.
- **Entelia-Core:** how the actual system is composed from programs on the Concrete Execution Model: the Standard Program Model, the interaction contracts (policy-conforming answers, stop, provider, registry, environments), the bootstrap, and the system programs User, Root (an instance of the Generic Registry) and Generic Provider.
- **Entelia-SEL:** standard functionality built on Core as ordinary programs and interoperability contracts over unchanged Engine semantics, never a condition for execution: the call protocol and Generic Tool contract, the standard registry and Session, the User executor, Auth Service, User Interaction, Workspace, Agent, and Model, native Tool, Sandbox and MCP as described Tools.

Each model adds only the minimum semantics its purpose needs.

Never move a concept downward merely because doing so makes the current problem easier.

Prefer deriving properties from a small model to constructing a large model that guarantees properties by definition.
