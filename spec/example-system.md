# Entelia Example System (design goals)

**Design document; not a formal model and not part of SEL's completion criterion.** The Example System is the target application of Entelia: an actual system built from Core ([`core.md`](core.md)), SEL ([`sel.md`](sel.md)) and developer programs. It shows that the models compose into a useful system, and it keeps application-specific features out of SEL. Its implementation belongs to `entelia` (engine, SDKs) and `entelia-app`. SEL's acceptance runs [the acceptance runs](sel.md#acceptance-runs) ([the acceptance runs](sel.md#acceptance-runs)) are small slices of it.

## 1. Rules

- **No new semantics.** Every component is an ordinary executor, or code a Worker runs, under the Concrete Execution Model's execution contract. The system adds no operation, state or transition.
- **SEL's contracts where they apply.** These are external authorization, the call protocol, Tool, the standard environment, configured provisioning, Session (a standard registry, a User executor and the Session Provider's policy), discovery, the Auth Service, User Interaction, Workspace, Sandbox, Agent and external functionality ([the service interfaces](sel.md#interfaces) to [confinement](sel.md#confinement)). Everything else is a developer program.
- **Not an SEL program ≠ a function call.** A Workflow or a Graph Engineering Agent is not an SEL standard program. Each can be an ordinary executor with its own durable state, lifecycle, recovery and channels, wherever the executor test holds (overview §1.2).
- **Promotion to SEL.** A component's contract moves into SEL only if independently developed programs must agree on it to interoperate ([the purpose and boundary of the library](sel.md#purpose-scope-and-boundary)). Until then it stays here.

## 2. Functional goals

| Component | What it provides | Built from |
|---|---|---|
| Chat Agent | basic conversation with a user | SEL Agent in the user's Session; a Model as a described Tool ([external functionality](sel.md#external-functionality-and-the-workspace-file-interface), [model and Tool patterns](sel.md#model-and-tool-patterns)) |
| Tool Agent | use of external tools and MCP servers | SEL Agent; Tools whose implementations are MCP adapters or APIs ([external functionality](sel.md#external-functionality-and-the-workspace-file-interface)), credentials through the Auth Service ([the Auth Service](sel.md#auth-service-and-credential-mediation)) |
| Workspace Agent | use of files, knowledge and Skills | SEL Agent; an SEL Workspace with scopes and its file interface ([the Workspace contract](sel.md#workspace-resource-service-and-scopes), [external functionality](sel.md#external-functionality-and-the-workspace-file-interface); storage external) |
| Workflow | execution of developer-defined business flows | a Workflow program: an executor whose state is the flow's progress, calling Tools and Agents through the call protocol |
| Agentic Workflow | composition of Agents and Workflows | Workflows calling Agents and Agents calling Workflows, through the call protocol and provisioning |
| Graph Engineering Agent | development, modification and verification of Workflows and programs | SEL Agent with Tools for editing, building and checking program definitions |
| Custom Programs | development, deployment, registration, discovery and use | developer programs provisioned by providers, registered in registries, found by lookup ([provider](core.md#provider) to [environments, composition and decomposition](core.md#environments-composition-and-decomposition)) |
| Collaboration | sharing Workspaces and services | access granted through provisioning and registries; per-user decisions by authorized acceptance ([external authorization](sel.md#external-authorization)) |
| External API | MCP exposure and access by external users | Sessions and services exposed through the External API ([the execution and external interfaces](cem.md#interfaces)); session entry through the Session Provider and the User executor ([Session and User executor](sel.md#session-and-the-user-executor)) |

## 3. Application choices (not SEL)

- **Identity and policy:** the IdP, group claims, the role model and the rules of $\operatorname{Allow}$.
- **Sessions:** sign-out, timeout and ending; the UI over the External API.
- **Agents:** harnesses, prompts, planning, memory, subagent strategies.
- **Tools:** model choice; storage backends; container technology and limits for sandboxes; MCP adapters; when to ask a human for approval, through the User Interaction service ([the User Interaction contract](sel.md#user-interaction-service)).
- **Workflows:** the workflow language, versioning and deployment of program definitions.
- **Collaboration:** sharing policies, conflict handling in shared Workspaces.

## 4. Status

These are design goals, not requirements of any formal model. Each component is specified when it is built. When a component needs a guarantee, the guarantee is stated on its program, over Core and SEL, under hypotheses, as in [the theorems of the library](sel.md#theorems).
