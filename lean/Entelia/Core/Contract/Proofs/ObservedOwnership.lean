/-
  Entelia-Core — Proofs: observed ownership (`spec/core.md`: environment statements observed ownership)

  The view of a held right is related to the actual state by the Distributed Execution Model simulation
  invariant (`ViewRelated`, validity of held views): every endpoint it owns is owned by the right's
  executor. So an executor that observes `d̄` in its view owns `d̄`. Canonical names are not used.
-/

import Entelia.Core.Contract.Statements

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- Environment statements observed ownership (`ObservedOwnership`), from the simulation invariant of the
Distributed Execution Model (`relatedInvariant_of_reachable`). -/
theorem observed_ownership (ℓ : C → C → Prop) (M0 : RawState4 U E C) :
    ObservedOwnership (W := W) ℓ M0 := by
  intro tr creB j r p hrun _ hr hp
  obtain ⟨-, hrel⟩ := relatedInvariant_of_reachable hrun.2.1 (coreRun_reachable_distributed hrun.1 j)
  obtain ⟨-, a, ha, -, hown⟩ := hrel creB r hr
  exact ⟨a, ha, (hown p hp).1⟩

end Entelia.Core
