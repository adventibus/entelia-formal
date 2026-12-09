# Entelia Example System (design goals)

**Design document, 2026-12-07; not a formal model and not part of SEL's completion criterion.** The Example System is the target application of Entelia: an actual system built from Core ([`core.md`](core.md), v0.1.0), SEL ([`sel.md`](sel.md), proposal) and developer programs. It shows that the models compose into a useful system, and it keeps application-specific features out of SEL. Its implementation belongs to `entelia` (engine, SDKs) and `entelia-app`. SEL's acceptance runs S1 and S2 are small slices of it.

## 1. Rules

- **No new semantics.** Every component is an ordinary executor, or code a Worker runs, under the CEM's execution contract. The system adds no operation, state or transition.
- **SEL's contracts where they apply.** These are Session Provider and Session, the call protocol, Tool and Agent (`sel.md` SEL1–SEL5). Everything else is a developer program.
- **Not an SEL type ≠ a function call.** A Workspace, a Workflow or a Graph Engineering Agent is not an SEL standard type. Each can be an ordinary executor with its own durable state, lifecycle, recovery and channels, wherever the executor test holds (overview §1.2).
- **Promotion to SEL.** A component's contract moves into SEL only if independently developed programs must agree on it to interoperate (`sel.md` SEL0). Until then it stays here.

## 2. Functional goals

| Component | What it provides | Built from |
|---|---|---|
| Chat Agent | basic conversation with a user | SEL Agent in the user's Session; a Model Tool |
| Tool Agent | use of external tools and MCP servers | SEL Agent; Tools whose implementations are MCP adapters or APIs |
| Workspace Agent | use of files, knowledge and Skills | SEL Agent; a Workspace program (an executor holding resources and an access policy; storage external) |
| Workflow | execution of developer-defined business flows | a Workflow program: an executor whose state is the flow's progress, calling Tools and Agents through the call protocol |
| Agentic Workflow | composition of Agents and Workflows | Workflows calling Agents and Agents calling Workflows, through the call protocol and provisioning |
| Graph Engineering Agent | development, modification and verification of Workflows and programs | SEL Agent with Tools for editing, building and checking program definitions |
| Custom Programs | development, deployment, registration, discovery and use | developer programs provisioned by providers, registered in registries, found by lookup (Core C4–C6) |
| Collaboration | sharing Workspaces and services | access granted through provisioning and registries; per-user decisions by authorized acceptance (`sel.md` SEL1) |
| External API | MCP exposure and access by external users | Sessions and services exposed through the External API (`cem.md` K4); session entry by `sel.md` SEL2 |

## 3. Application choices (not SEL)

- **Identity and policy:** the IdP, group claims, the role model and the rules of $\operatorname{Allow}$.
- **Sessions:** sign-out, timeout and ending; the UI over the External API.
- **Agents:** harnesses, prompts, planning, memory, subagent strategies.
- **Tools:** model choice; storage backends; container technology and limits for sandboxes; MCP adapters; when to ask a human for approval, which is a Tool implemented by the user through their Session.
- **Workflows:** the workflow language, versioning and deployment of program definitions.
- **Collaboration:** sharing policies, conflict handling in shared Workspaces.

## 4. Status

These are design goals, not approved requirements of any formal model. Each component is specified when it is built. When a component needs a guarantee, the guarantee is stated on its program, over Core and SEL, under hypotheses, as in `sel.md` SEL6.
