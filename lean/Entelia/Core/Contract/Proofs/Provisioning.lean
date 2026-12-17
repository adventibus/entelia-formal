/-
  Entelia-Core — Proofs: provisioning correctness (`spec/core.md`: the provider contract, provisioned child
  and its initial capabilities)

  Three facts, kept apart: the child's data was allowed by `Prov` (contract P, through
  `ProvisioningEffect`); it is a typed initial state (clause 4 of the Typed Program Model for the provider's
  type, `ChildrenTypedFor`); and the child is new, has that data and owns exactly `{q̄} ∪ {f_k} ∪ {h}` after
  the commit (`spawned_child`, the structural correspondence of `childHeld` with ownership, and the
  exactness clause of `ProvisioningEffect`).
-/

import Entelia.Core.Contract.Statements
import Entelia.Core.Contract.Proofs.ChildHeld
import Entelia.Core.Contract.Proofs.Trace

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.TypedProgram

set_option linter.unusedSectionVars false

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
  [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- Provisioned child and its initial capabilities (`ProvisioningCorrectness`). -/
theorem provisioning_correctness (I : Instance E C) (T : I.T → Prop) (M0 : RawState4 U E C)
    (env : EnvironmentClause E C) (P : Provider.Role E Msg) :
    ProvisioningCorrectness (W := W) I T M0 env P := by
  intro tr creP j Λ lw m ρ Ns S i q v acc hand hrun hcan hcom heff hch hconf
  obtain ⟨st, w, x, n, r, hj, hl, hr, -⟩ := hcom
  obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hj
  rw [hl] at hstep
  have hi := heff.1
  have hne : lw ≠ [] := fun h0 => by simp [h0] at hi
  obtain ⟨obs, Λ', -, -, -, -, -, hR, -⟩ := cemStep_commit_data hstep hne
  have hc : CanonicalNames x n 1 lw :=
    hcan st (List.mem_of_getElem? hj) w x n lw hl _ hR
  refine ⟨heff.2.1, ?_, ?_⟩
  · obtain ⟨τ, _, -, hT, hB⟩ := hconf r (hpre ▸ hr)
    exact hch τ hT _ lw v q.channel q.sign hB (List.mem_of_getElem? hi)
  · have hV : Valid4 st.pre.k.M := hpre ▸ coreRun_valid hrun.1 hrun.2.1 j
    obtain ⟨b, hbM, hq, hd, hall⟩ := Provider.spawned_child hstep hc hV hi
    rw [← hpre, ← hpost]
    exact ⟨b, hq, hbM, hd, fun r => (hall r).trans (heff.2.2.2.2.2.2 r)⟩

end Entelia.Core
