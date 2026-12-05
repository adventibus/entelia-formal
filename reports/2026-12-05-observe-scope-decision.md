# Decision needed: what `observe` exposes to the Worker

Status: **awaiting the user's decision.** Branch `docs/engine-runtime-spec`, after `2b34500`.
Nothing in the model has been changed for this.

## The question

`observe` (`lean/Entelia/Engine/View.lean`) gives the Worker a total payload function:

```lean
def observe (k : KState U E C) (a : U) : LView E C where
  priv := (k.M.2.lookup a).getD 0
  owned r := ownerOf k.M r = some a
  inc r := (payloadOf k.M r.dual).getD 0
```

`inc` is meaningful only on owned endpoints (approved simplification). But a Worker handed the
whole function could depend on payloads of endpoints it does not own.

## What is already true

- Local legality (`LLegal`) reads `inc` only on owned endpoints (`read`, `close`).
- `lapply` reads `inc p.dual` in a `write` only to compute the new value at the same point.
- Realization and every Engine theorem (E-1 to E-5, E-V1, E-V2, E-T, E-T exactness, E-T at
  the Engine) use `inc` only on owned endpoints.
- So no proved guarantee depends on the values outside the view's endpoints. The issue is
  only what the model hands to the Worker, which chooses its execution freely.
- Changing `observe` alone does not settle it: after an own commit, `Upd^ρ` leaves the
  updated view's values outside its endpoints unconstrained (the off-view constraint was
  removed, as approved).

## Options

**A. Restrict `observe`.** `inc r := 0` outside the executor's own endpoints.
- One-line change, no new state.
- Reintroduces a zeroing rule at observation, which the user said was not needed.
- Covers only the view at acquisition, not views after commits, unless `Upd^ρ` is
  constrained again.

**B. No definition change (recommended).** The spec states that the Worker's input is the
view restricted to its endpoints: data, owned endpoints, `inc` on them. A Lean theorem proves
it: two views that agree on data, on owned endpoints and on `inc` there have the same legal
local executions, and their results agree in the same way.

Rule 2's four answers for B's one new relation ("views agree on their endpoints", used only in
that theorem's statement):
- **Why necessary:** it states the earlier requirement that observation and local
  computation do not depend on values outside the view's endpoints. That requirement is
  currently argued, not proved.
- **Why this layer:** the view and local execution are Engine definitions.
- **Why not derivable:** no existing definition states agreement on the restriction to the
  view's endpoints.
- **What it excludes:** nothing. No state, no step restricted, no existing definition changed.

**C. Neither.** Keep the current wording ("meaningful only on owned endpoints").

## To answer

Reply with A, B or C. After that, the branch can go to `develop` by pull request when the
user asks.
