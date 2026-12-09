/-
  Entelia-SEL — Realization runs: two facts every run uses

  Each run commits under the identity renaming and acquires rights for executors with no empty
  record. The two facts are generic in the run's names, channels and data, so they are stated
  once here instead of in every run.
-/

import Entelia.Distributed.Proofs.OwnCommits
import Entelia.Execution.Worker

namespace Entelia.SEL.Runs

open Entelia.Foundation Entelia.Execution Entelia.Distributed

variable {U E C : Type} [DecidableEq U] [DecidableEq E]

/-- `ViewAfterCommit` with the identity renaming. -/
theorem viewAfterCommit_id (Λ : LocalView E C) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

/-- An executor with no empty record is executable. -/
theorem executable_of_no_empty_record {M0 : RawState4 U E C} {k : EMState U E C} {a : U} {cre : ExecutorIdentity U}
    (hd : a ∈ k.M.2.dom) (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

end Entelia.SEL.Runs
