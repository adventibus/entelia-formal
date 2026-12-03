/-
  Entelia Engine — the main implication (E_Main)
  Source: `spec/engine.md` E8.2.

  Under the Indexer contracts and admission, the Runtime is safe for every Worker program:
  only the Engine changes the Store (`e_T2`), versions answer their Worker's results and
  contexts are the stored ones (`e_T3`), every reachable Store is valid (`e_T6`), no job commits
  twice (`e_T10`), and every step projects to at most one Kernel step (`e_T4`). The Worker
  contract is not needed for safety; it is a hypothesis of `E_Main` only because the trusted mode
  derives admission from it (`E_Trusted`).
-/

import Entelia.Engine.NoDup
import Entelia.Engine.Input

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

section System
variable (KP : KParams Sid Auth) (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId) (cacheOK : Store Sid Auth WId UId → Prop)
  (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop)

/-- Safety of the Runtime under the contracts, for every Worker program. -/
theorem safeRuntime (hC : Contracts KP.model C cacheOK adm) (hA : Admitted C W U adm) :
    SafeRuntime KP C W U cacheOK := by
  refine ⟨e_T2 C W U, e_T3 C W U, fun d hd => ⟨?_, ?_, fun d' hst => ?_⟩⟩
  · exact e_T6 KP C W U cacheOK adm hC hA d hd
  · exact e_T10 KP C W U cacheOK adm hC hA d hd
  · exact (e_T4 KP C W U cacheOK adm hC hA d d' hd hst (e_T6 KP C W U cacheOK adm hC hA d hd)).2

/-- `E_Main`: under the Indexer contracts and admission, Workers that keep their contracts give a
    safe Runtime. -/
theorem e_Main : E_Main KP C W U cacheOK adm :=
  fun hC hA _ => safeRuntime KP C W U cacheOK adm hC hA

end System

end Entelia.Engine
