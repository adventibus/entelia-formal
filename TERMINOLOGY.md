# Entelia terminology

The common language of the specification, the paper, the Engine, the SDK, the standard executors and
the applications. One concept has one name, and one name has one meaning.

**Rules**
- Text names a concept by its name here and links to its definition. It never asks the reader to know a
  label such as a section or theorem number of another document.
- Symbols ($x$, $n$, $J$, $\Lambda$) belong in formulas and are defined where they are used.
- Every identifier in code is the name here, in the case of its language. Symbols and abbreviations are
  not identifiers in code outside Lean proofs.
- A word used alone has the meaning here. Where two meanings are near, the qualified name is used.
- A new name is added here first. The other repositories refer to this file and define no synonyms.

The definitions are summaries. The specification (`spec/`) decides.

## Models

| Name | What it adds | Formal symbol |
|---|---|---|
| **Mathematical Foundations** | executors, private data, channels, ownership, and the steps on them | $\mathsf M_0$–$\mathsf M_5$ |
| **Atomic Execution Model** | executions applied atomically, the journal, restore, executability | EM |
| **Distributed Execution Model** | execution rights, local views, realization | DEM |
| **Typed Program Model** | programs selected by an executor's type, conformance | SEM |
| **Concrete Execution Model** | messages, channel names and interfaces of the actual system | CEM |
| **System Composition** | providers, registries, environments, bootstrap, the Standard Program Model | Core |
| **Standard Executor Library** | user, session, tool, agent, workspace and their contracts | SEL |

They are mathematical models, not software layers and not machines that run. The **Standard Program
Model** is one way to write programs of the Typed Program Model; the two are not the same.

## Who computes

| Name | Meaning | Not |
|---|---|---|
| **executor** | a logical subject of computation with durable private data, owned endpoints and its own lifetime | a Worker, a process, a program |
| **Worker** | a physical, replaceable party that computes executions of executors | part of the logical state |
| **Engine** | the system that issues execution rights and applies commits atomically and durably | a Worker, an executor |
| **program** | what an executor of a type may commit | a package |
| **executor type** | the value in an executor's data that selects its program | a role |
| **role** | what an executor does under a contract, such as provider or registry. One executor may have several | a type |
| **package** | a distributable unit of programs and their implementation | a program |
| **runtime** | the infrastructure in which Workers and the Engine run | a model |
| **executor name** / **executor identity** | the name is how the current state refers to an executor; the identity is never used again, also after a restore | each other |

## Execution

| Name | Meaning | Not |
|---|---|---|
| **step** | one primitive operation. A **local step** is on a local view, a **global step** on the actual state | a transition |
| **execution** | a finite sequence of legal steps by one executor. It may be empty | a commit, an activation |
| **local execution** | an execution computed on a local view | |
| **commit** | the atomic application of an execution | an execution |
| **empty commit** | a commit of the empty execution. It declares that the program is done on its context | no commit |
| **record** | the journal's entry for one commit | a receipt |
| **activation** | the period in which one Worker holds one right: from acquire to release, revoke, restore or termination. It has any number of commits, also none | one commit |
| **machine transition** | one change of a model's state: acquire, commit, release, revoke, restore, forget | a program transition |
| **program transition** | an internal step of a Standard Program: it determines the next program state and a fragment of the local execution. It may keep or change the control state | a machine transition; a change of control state |
| **handler** | the part of a Standard Program that turns one incoming event into a change of its state. It does no channel operation itself | a program transition |
| **incoming event** | a message read or an external input taken in by a handler. Not bare "event" near distributed executions, where an event is a machine transition chosen by a party | |

**Primitive steps:** **compute** (change the executor's own data), **write** (move a message from its data
into a channel), **read** (move a message from a channel into its data), **spawn** (create an executor
connected to this one), **duplicate** (create another channel between the two owners of a channel),
**transfer** (give an owned endpoint to the owner of the other end of a channel), **close** (end a channel
whose two ends this executor owns), **terminate** (end this executor, which owns no endpoint). An SDK's
`send` is a compute and a write, not another primitive. The steps of a record have the same names.

## Rights and scheduling

| Name | Meaning | Not |
|---|---|---|
| **execution right** (right) | the exclusive permission of one Worker to commit for one executor | ownership of an endpoint |
| **right id** | identifies one right; never issued again | |
| **commit count** | how many commits were applied under a right. A commit request carries the count before it | an index into the journal |
| **acquire**, **release**, **revoke** | obtain a right, with a local view; give it back; end it from the Engine's side | release of a key |
| **lease** | an operational limit on how long a right is kept without renewal. Its expiry is a revoke. It is never a condition of a commit's correctness | the right |
| **heartbeat** | renews leases | |
| **executable** | a live executor that has not declared that it is done on its present context. Independent of whether a right on it is held: after an empty commit it may be not executable while the right is still held | right held; offerable |
| **offerable** | executable, and no right on it is held: a new activation can be given now | eligible |
| **eligible** | offerable, and allowed now by scheduling policy: class, delay | |
| **scheduler** | chooses among eligible executors | part of the model |

"Active" is not used alone. Say executable, offerable, right held, or running activation.

## State and observation

| Name | Meaning | Not |
|---|---|---|
| **actual state** | the present logical state of all executors, channels and ownership | a local view |
| **context** | what an executor can access in the actual state: its data, its endpoints, their incoming payloads | a local view |
| **local view** | what an activation knows: the context observed when the right was acquired, changed since only by its own commits | a context |
| **observation** | taking the local view when a right is acquired | |
| **observation position** | the journal's length at the observation. The activation's own commits do not move it | a checkpoint |
| **arrivals** | messages that others wrote to an endpoint after the observation and that the local view does not show. Endpoints received since are not arrivals; they are hidden until the next activation | |
| **realization** | applying a local execution to the actual state, keeping the arrivals exactly | a replay |

## Channels

| Name | Meaning | Not |
|---|---|---|
| **channel** | a connection with two endpoints. It promises no order | a queue |
| **endpoint** | one end of a channel, owned by exactly one executor | a channel |
| **dual endpoint** | the other end of the same channel | |
| **ownership** | which executor may use an endpoint | an execution right |
| **message**, **payload** | one value sent; the multiset of messages at an endpoint or in data | |
| **channel name** / **channel identity** | as for executors. A **canonical name** is made of the right id, the commit count and the number of the allocation | each other |

## History and durability

| Name | Meaning | Not |
|---|---|---|
| **journal** | the ordered records of all commits | the Store's content |
| **journal position** | a boundary between records | |
| **commit receipt** | durable evidence that the commit (right id, commit count) was applied, and as which record. It exists even when the Engine's answer is lost | a record; the Engine's answer |
| **generation** | counts restores; tells a retained history from an abandoned one | a schema version |
| **replay** | computes a state from records | re-execution of a program |
| **restore** | the machine transition back to a journal position | recovery |
| **recovery** | continuing after a failure, from committed state | restore |
| **restorable point**, **forget**, **forgotten point** | a position a restore may go to; the machine transition that ends this; such a position | "retention" |
| **horizon** | the lower bound of the restorable points: exactly the positions below it are forgotten | a horizon policy |
| **horizon policy** | the rule that decides when the horizon advances, so which earlier points are forgotten | the horizon |
| **retained history** | the commits of one executor that no restore dropped | the records a Store keeps |
| **summary**, **checkpoint** | what later transitions need of the journal; a stored copy of a state, derived and replaceable | each other |

**Three things that are not one "batch":** **intake batching** (several incoming events in one execution),
**several commits in one activation**, and **group commit** (several commits share one disk sync).

## What is guaranteed

| Name | Said of | Meaning |
|---|---|---|
| **valid** | a state | it has the structure its model requires |
| **legal** | a step, an execution | the rules of the operations allow it |
| **conforms** | an execution, a Worker's commits | the program allows it |
| **satisfies** | a retained history | a contract holds of it |
| **invariant** | reachable states | true in all of them |
| **safety** | runs | nothing forbidden happens |
| **durability** | commits | they survive the stated failures |
| **liveness**, **availability** | runs; a deployment | something wanted happens in the end; the service answers. Neither is proved |

## Standard services

The names of the contracts are those of the services: **Tool Contract**, **User Executor Contract**,
**User Interaction Contract**, **Workspace Contract**, **Agent Contract**. Their clauses have names too:

| Clause | Former label |
|---|---|
| Tool: record retention, grounded replies, result introduction, justified uncertainty | T0, T1, T2, T3 |
| User executor: key retention, dispatch from acceptance, retries, keyed lookups, stable principal and delegations | I0, I1, I2, I3, I4 |
| Workspace: scope retention, narrowing, operations within scope, attachment within scope | W0, W1, W2, W3 |
| Agent: advance or stutter, grounded task replies, caller discipline (a hypothesis on its calls, not a clause of the contract) | A1, A2, A3 |

**Key release** (a caller needs no further answer for a key) and **key retirement** (a user ends the
obligation to keep a request) are always said in full: bare "release" is of a right.

## Identifiers in code

Lean already has these names; Rust and Python follow.

| Concept | Lean | Rust, Python | Replaces |
|---|---|---|---|
| executor identity | `ExecutorIdentity` | `ExecutorIdentity` | `Cre`, `cre` |
| channel identity | `ChannelIdentity` | `ChannelIdentity` | `Ref` |
| execution right | `Right` | `ExecutionRight` | `RightRow`, `Right` |
| its id, its commit count | `id`, `count` | `right_id`, `commit_count` | `x`, `n` |
| local view | `LocalView` | `LocalView` | `View` |
| observation position | `observedAt` | `observation_position` | `observed_at`, `j` |
| declared context | `declaredContext` | `declared_context` | `decl` |
| incoming event | `IncomingEvent` | `IncomingEvent` | `InputEvent` |
| primitive steps | `compute`, `duplicate`, `transfer`, `terminate` | `Compute`, `Duplicate`, `Transfer`, `Terminate` | `Comp`, `Dup`, `Xfer`, `Term` |
| steps of a record | `GlobalStep`: `close`, `terminate` | `Close`, `Terminate` | `Redc`, `Rede` |
| channel of an endpoint | `channel` | `channel` | `chan` |

The fields of the public API and of stored data are names of their own version. They change only as a
deliberate change of that version, never through a rename in code.
