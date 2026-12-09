# Core C11.3: the Generic Provider of 2026-12-06 (superseded)

Moved out of `spec/core.md` in the v0.1.1 consolidation. Superseded on 2026-12-07 by C4.1 (Generic Provider), C4.2 (contract P) and C6.1 (initial environment); its initial-capabilities statement C11.3.1 is `Provider.childHeld_owner` (structural half) and V-2 (`provisioning_correctness`). Kept verbatim as released in v0.1.0.

### C11.3 Generic Provider of 2026-12-06 (superseded by C4.1)

**Superseded 2026-12-07 by C4.1 and C6.1.**

**Purpose.** Create executors of any type, with an initial environment, as a policy decides.

- **Internal semantics.** State $S_P$. A request comes from one of two sources: read through a channel $p\in O^\Lambda$, or taken in as external input by Compute (SEM S6) when the provider is exposed through the External API (`cem.md` K4). One commit with canonical names:
  1. take the request in, compute, spawn the child;
  2. give access for each $k\in G$: dup across $k$, then xfer of the provider's new end to the child;
  3. for a channel request only, hand the child to the requester: dup across the kept spawn end, then xfer over $p$.
  
  An external requester owns no endpoint (`cem.md` K4), so nothing is handed over. The child is reached from outside through the External API, if the deployment exposes it: a configuration of the interface, not a step of the model. The provider may write messages naming the new channels (C3.3).
- **External semantics.** The creation policy, a parameter:

  $$\operatorname{Prov}(\Lambda,\rho,q,s',\langle\tau,s_0\rangle,G),\qquad \rho\in O^\Lambda\sqcup\{\mathsf{ext}\},\ s_0\in\operatorname{Init}_\tau,\ G\subseteq O^\Lambda,$$

  decided on the provider's local view. It may consult external systems (an IdP, a quota service) through Compute.
- **Interface contract.** The provider handles every request it reads under its program, provisioning or not. Later requests that arrive through channels it gave a child, such as the spawn channel, are decided by the same policy. A channel to the provider carries no authority beyond what the policy grants on it.

**Guarantee (provisioning;** from `provision_connects_child` and SEM S-2, for a conforming provider). For a channel request through $p$, let $a$ be the owner of $\bar p$ at the commit. Then:

$$b\in A',\qquad \Gamma'(b)=\{\langle\tau,s_0\rangle\},\qquad s_0\in\operatorname{Init}_\tau.$$

For a channel request, the requester $a$ holds an endpoint whose dual $b$ owns; $a$ is the holder of the request channel at commit time, not necessarily the executor that wrote the request. For an external request, the first two hold and nothing is handed over.

- **Independent lifecycle.** The child's lifecycle is independent of the provider (`cem.md` K7). Access channels go directly to their targets (`cem.md` K6, `owner_kept_along_segment`).

**C11.3.1 Initial capabilities (superseded with C11.3 by C4.1/C4.2; its structural half is `Provider.childHeld_owner`, its exact set V-2, `provisioning_correctness`).**

*Creation endpoints (structural, to prove; no conformance).* After the commit that creates $b$, $b$ owns exactly the endpoints the commit gave it, minus those it no longer owns at the end of the commit:
1. its end of the spawn channel;
2. the new end of each $\mathsf{dup}$ across an endpoint whose dual $b$ owns at that step;
3. each endpoint transferred to it over a channel whose dual it owns at that step.

This follows from Rules 5.4–5.6 and Theorem 5.10.

*For the provisioning program (conforming provider).* With $e$ the spawn channel, $g_0$ the requester channel and $f_k$ the access channel for $k\in G$:

$$O'_b=\underbrace{\{\langle e,\bar\sigma\rangle\}}_{O_{\mathrm{spawn}}}\cup\underbrace{\{\langle g_0,\bar\sigma_0\rangle\}}_{O_{\mathrm{requester}}}\cup\underbrace{\{\langle f_k,\bar\sigma_k\rangle:k\in G\}}_{O_{\mathrm{access}}},$$

and the far ends are owned as follows:
- of $e$: the provider;
- of $g_0$: $a$;
- of $f_k$: $o(\bar k)$, the owner of the dual of $k$ at the commit.

For an external request, $O_{\mathrm{requester}}=\varnothing$. This generalizes `provision_connects_child` from one access endpoint to a finite set $G$.

- **Why necessary.** A Session's environment is what it holds at creation (`sel.md` SEL3). Sessions with different access come from one program with different $G$.
- **Why Core.** It is the Generic Provider's contract.
- **Why not derived.** CEM's provider gives access through one fixed endpoint. The exact $O'_b$ is a new theorem; its creation-endpoints half is derived.
- **What it excludes.**
  - handing the child the provider's own endpoint at creation; access is by a new channel;
  - access through an endpoint not in the provider's view.
