# Entelia — Architectural and Formalization Principles

## 0. First Question: Is This an Actual Problem?

Before asking whether a definition or mechanism is necessary, establish whether the problem itself is necessary. The working order is:

1. Identify the actual purpose of the current layer.
2. Identify the semantic guarantees required to achieve that purpose.
3. Determine whether an actual mathematical deficiency prevents those guarantees.
4. Only then consider additional definitions, assumptions, restrictions or mechanisms.

Do not reverse this order by imagining functionality and then searching for a justification for it. In particular:

- Do not invent requirements.
- Do not anticipate hypothetical Core protocols.
- Do not design features for hypothetical future use cases.
- Do not turn speculative functionality into open architectural decisions.
- Do not keep unnecessary features as deferred work or future extensions.
- Do not impose restrictions simply because a feature is not currently supported.
- Do not preserve concepts from an earlier design merely because they already exist.
- Do not introduce additional semantics to make an illustrative example work.

If a feature has no established requirement, discard it without presenting implementation options. The same holds for theorems: a property unrelated to the current layer's purpose is not proved, and no definition or assumption is added to prove it.

Do not confuse internal resource identity and allocation safety, which serve history, replay and restore, with application-level addressing or references stored inside data.

## 1. Fundamental Principle

Each layer introduces only the concepts it needs to express its own semantics.

A lower layer must not anticipate, encode, or solve problems that belong to a higher layer.

The objective is not a model that describes every concern of a production system. It is the smallest mathematically sufficient model from which higher-level systems can be built.

Every new definition, restriction, assumption, invariant and theorem must be justified within the layer that introduces it.

When something can be expressed with existing definitions and relations, prefer composition and derivation to a new primitive.

**Each layer exists to solve one problem.** It adds only the semantics that problem needs:

| Layer | Problem it solves | Core concepts | What it proves |
|---|---|---|---|
| Foundation | How is computation structured? | Resource, operation | Algebraic properties of the resource model |
| Kernel | How is computation executed atomically, traced and restored? | Atomic single-executor commit, history, replay, restore | Atomicity, commit safety, replay, restore |
| Engine | How are Kernel executions realized safely under concurrent and distributed computation? | Execution right, activation, local view, durability | Simulation of an activation's local execution against the changing authoritative Kernel state; exclusive rights; durability |
| Core | How does the model become a useful system? | Executor types and their programs, dispatched by type; conformance of Workers to those programs | Interface semantics and their realization through the Engine, for conforming executors |

Nothing beyond these purposes enters the current design without an established requirement. The aim is not a framework that anticipates everything; it is the smallest sufficient mathematical model.

To decide where a concept goes, ask whether the layer's own problem needs it:

- Does the Kernel's atomic execution or restore need authorization? No, so authorization is not in the Kernel.
- Does the Engine's concurrent execution safety need a provider? No, so a provider is not in the Engine.

## 2. Layer Boundaries

### Foundation — Resource and Computation Structure

Foundation defines the mathematical structure of computation:

- Executors and private resources.
- Channels and directional payloads.
- Ownership and resource access.
- Data movement and private computation.
- Executor creation and reduction.
- Channel creation, duplication, transfer and reduction.

The existing M0–M5 models are the basis of all later layers.

Do not modify or extend Foundation to meet the needs of Kernel, Engine, Core or an implementation, unless a genuine mathematical deficiency in Foundation has been demonstrated.

Foundation stays independent of executor types, application protocols, execution rights, storage, scheduling and external effects.

### Kernel — Executor Lifecycle and Atomic Execution

Kernel makes Foundation computation atomic, traceable and restorable. Its responsibilities are limited to:

- Legal compositions of Foundation operations by one executor.
- Atomic execution and commit.
- Execution history, replay and restore.
- Executor identity, derived from history: the step that created the executor.

Kernel introduces no new primitive resource operation, and it does not interpret executor data. It has the same resource state space as M5, with no executor types, no specifications, no encodings and no type preservation. If a system needs types, Core defines them as a structure of data.

"Robust" in the Kernel means logical: executions are atomic, history explains every state, and any committed prefix can be restored. Survival of physical failures is the Engine's durability.

An execution is a finite legal sequence of Foundation operations by one executor:

- the actor stays fixed throughout the execution;
- each operation must be legal in the state immediately before it;
- the number and combination of operations are unrestricted, unless a restriction follows from Foundation legality or from an explicitly stated Kernel invariant.

A commit atomically applies and records one execution.

Do not introduce dedicated operation kinds for compositions that existing operations already express. Binding, provisioning, requesting, responding, registration, authentication and authorization are not primitive Kernel operations.

Kernel must not define executor behaviours, types, state machines, initial-state predicates or behavioural specifications.

### Engine — Execution Rights and Concurrent Computation

Engine realizes Kernel executions in a system where computations may run concurrently, take arbitrary time and fail. Its responsibilities are limited to:

- Maintaining the authoritative Kernel state.
- Providing executor-local observations.
- Delegating, validating, releasing and revoking execution rights.
- Validating and atomically committing Kernel executions.
- Preserving committed state durably.
- Recovering from the loss of Engine or Worker local state.

Rules for execution rights:

- **Scope.** An execution right concerns one executor. It grants the right to propose executions for that executor, not direct access to the authoritative state.
- **Several commits.** A Worker may commit several times while it holds an execution right. Each commit remains a separate atomic Kernel execution.
- **End of a right.** Releasing or revoking an execution right must prevent further commits under that right.

The Engine's central result is a simulation: a Worker computes from the local view it observed when its activation began, while other executors commit. The execution it builds must be applied to the actual, later Kernel state with the same meaning. Changes by others (data and endpoints) stay outside the local view until a later activation.

Creating an executor (a Spawn) and running it (an activation) are independent events. The Engine has no executor types and no providers. Which program runs an executor is an implementation choice.

Engine must not redefine Kernel operations or introduce alternative Kernel execution semantics.

What a Worker does outside the model while it computes is not an Engine concern. It is not a Kernel transition, and Kernel restore does not undo it.

### Core — Concrete Executor Semantics

Core defines actual system functionality, using Kernel and Engine. It is designed when the work reaches that layer, from the requirements established then; nothing about it is fixed in advance.

If only a particular executor type or protocol needs a property, define and prove it at this layer.

Do not modify Kernel or Engine merely to make a Core property easier to prove.

### SDK and Implementation

SDK provides a programming interface for building executor executions. Implementation realizes the mathematical contracts of the lower layers.

Neither SDK convenience nor implementation strategy justifies new mathematical primitives in Foundation, Kernel or Engine.

The following are implementation concerns, unless a specific semantic guarantee requires otherwise: physical processes, threads, databases, network protocols, queues, leases, heartbeats, timeouts, scheduling, serialization and transport.

Specify the guarantee, not a particular mechanism for achieving it.

## 3. Rules for Introducing Definitions

First answer §0: **is this an actual problem that we need to solve?** If not, stop; the questions below are not reached.

Before introducing a new definition, answer these questions:

1. What semantic concept is missing?
2. Why is that concept necessary at this layer?
3. Can it be expressed with existing definitions?
4. Can it be derived as a theorem instead of introduced as a primitive?
5. Does it constrain behaviour that should remain available to higher layers?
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
- **Why this layer?** Why it belongs here and not above.
- **Why not derived?** Why existing definitions cannot express it or yield it as a theorem.
- **What does it exclude?** Which computations or behaviours it removes from the model.

## 4. Rules for Restrictions and Assumptions

Every restriction removes behaviour from the model.

Introduce a restriction only when allowing the excluded behaviour would contradict an intended guarantee of the current layer.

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

The Kernel should not enumerate every meaningful execution pattern. The restriction on an execution is its single actor and the legality of its constituent operations, not a limit on the number of operations.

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
2. Check whether it belongs to the current layer.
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

Every higher-layer model must preserve the semantics of the layer below:

- **Kernel.** Every committed execution corresponds to a finite legal M5 path.
- **Engine.** Every change to the authoritative logical state is accounted for by the existing Kernel semantics, or by explicitly identified Engine metadata that does not alter those semantics.
- **Core.** Every logical executor operation is expressed through the Engine and Kernel contracts.

Prove preservation from the actual transition relations. Do not establish compatibility by assuming that the resulting state satisfies the desired invariant.

Distinguish mathematical atomicity from its physical realization. A mathematical commit defines a transition with no visible intermediate states; a concrete Store must satisfy the corresponding atomicity contract.

## 9. Safety, Liveness and Recoverability

Do not conflate safety with liveness:

- **Safety** establishes that invalid transitions cannot occur.
- **Recoverability** establishes that committed state survives failures and that execution can resume from an appropriate committed state.
- **Liveness** requires additional progress assumptions. It must not be silently inferred from safety or recoverability.

A Worker may fail, stop responding or never terminate. None of this may invalidate already committed Kernel state.

External effects may have occurred even when a Worker fails. The Engine must not infer their outcome from the failure of an execution.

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
- Recovery after Worker or Engine failure.
- Restore and reference safety.

It exercises the layer's own semantics, not application scenarios.

The concrete model must demonstrate the general semantics without imposing its implementation choices on the abstract model.

A successful example is evidence of realizability. It does not replace a general theorem.

## 11. Working Procedure

For each layer, complete this sequence before going on to the next:

1. State the exact semantic contribution of the layer.
2. Identify what is inherited unchanged.
3. Define the minimal additional mathematical structure.
4. State the intended guarantees.
5. Examine counterexamples and boundary conditions.
6. Formalize the definitions in Lean.
7. Prove the required properties.
8. Construct and verify a non-vacuous concrete model.
9. Audit dependencies, assumptions and axioms.
10. Confirm that no higher-layer semantics have entered the layer.

Ordering rules:

- Do not start Engine formalization while Kernel semantics remain unresolved.
- Do not introduce Core protocols while resolving Engine correctness.
- Do not change Kernel and Engine together to solve each other's problems. The Kernel must first stand as a complete mathematical model on its own, and the Engine must then use the finished Kernel.

When an architectural change becomes necessary, document the reason and its exact semantic consequences before changing the model.

Current order of work:

| Step | Work | Scope |
|---|---|---|
| 1 | Fix the design principles | All layers |
| 2 | Rewrite the Kernel specification | Executor, lifecycle, composition, history |
| 3 | Complete the Kernel in Lean | Definitions, theorems, concrete witness |
| 4 | Review and settle the Kernel | Semantics, minimality, axiom audit |
| 5 | Rewrite the Engine specification | Execution rights, context, commit, recovery |
| 6 | Complete the Engine in Lean | Contracts, safety, recovery, concrete witness |
| 7 | Verify the whole | Refinement, build, axiom audit |
| 8 | Design Core | From the requirements established then |

## 12. Completion Criteria

A layer is complete when:

- Its semantic contribution is explicit.
- Its definitions are sufficient and minimal.
- Its boundaries are respected.
- Its intended properties are formally established.
- Its assumptions are explicit and jointly satisfiable.
- Its concrete model is non-vacuous.
- Its relation to the preceding layer is proved.
- Its Lean implementation builds successfully.
- Its proofs contain no `sorry`, `admit` or unauthorized axioms.

Completion does not require anticipating every future application or implementation.

## 13. Final Architectural Rule

Each layer answers one question:

- **Foundation:** how computation is structured.
- **Kernel:** how computation is executed atomically, traced and restored.
- **Engine:** how it is executed safely when computation is concurrent and distributed, and how committed state survives failure.
- **Core:** how the model becomes a useful system: type-indexed specialized executor machines over the common executor machine, dispatched by each executor's type.

Each layer adds only the minimum semantics its purpose needs.

Never move a concept downward merely because doing so makes the current problem easier.

Prefer deriving properties from a small model to constructing a large model that guarantees properties by definition.
