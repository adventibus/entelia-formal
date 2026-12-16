# Task results of retired keys (SEL7.3 `ResultsGrounded`)

**Status:** approved by the maintainer and applied 2026-12-16, for v0.1.2. The model was otherwise
frozen at `8722ac3`.

**Problem.** I0 lets a User executor remove the entry of a key its principal has retired.
`ResultsGrounded`, stated beside the contract, still kept the key's recorded task result in every
later state. A User executor that removes a result with its key therefore could not satisfy both, and
lost `visible_result_grounded`, whose hypothesis is `ResultsGrounded`. A result kept without its
entry is of no use: `Visible` requires the entry.

**Change.** In `UserExecutor.ResultsGrounded`:
- a recorded result is kept, or is absent with its key retired at the end of the commit;
- a result new at the end of a commit is for a key not retired there, besides being grounded in a
  reply as before.

**The four answers.**
1. *Why it is necessary.* Without it, no User executor that uses I0's retirement to drop results has
   the guarantee that a visible new result came from its dispatch.
2. *Why it belongs to this model.* The predicate is SEL7.3's own, over `TaskResults` and
   `UserExecutor.retired`, both defined there. No lower model mentions task results.
3. *Why it cannot be derived.* The old first clause contradicts the removal, so nothing derives it.
   The second clause's new conjunct does not follow either: I0 forbids a new record entry for a
   retired key, not a new result, and a late or duplicate reply could record one, with another value.
4. *What it excludes.* Removing a result whose key is not retired; changing a recorded result; and
   recording a result for a retired key. It adds no definition, and excludes no User executor that
   satisfied the old statement and records no result for a retired key.

**Evidence.** `UserExecutorWitness.results_grounded` is proved under the new statement (it retires no
key). `Runs/ResultRetirement.lean` is a history in which a result is recorded, then removed with its
retired key, and in which recording it again from a duplicate reply is refused.
