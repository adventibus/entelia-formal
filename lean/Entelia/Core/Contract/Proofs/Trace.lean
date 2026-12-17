/-
  Entelia-Core — Proofs: positions of a Core run

  A transition at index `j` of a Core run goes from the state after `j` transitions to the state after
  `j + 1`, and is a Concrete Execution Model transition; every state of the run is valid (validity of
  reachable states).
-/

import Entelia.Core.Contract.Trace

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

local notation "E" => ChannelName E0 X

theorem traceFrom_at {ℓ : C → C → Prop} {M0 : RawState4 U E C} :
    ∀ {s : DEMState W X U E C} {tr : List (TraceStep W X U E C)}, TraceFrom ℓ M0 s tr →
      ∀ {j : Nat} {st : TraceStep W X U E C}, tr[j]? = some st →
        st.pre = stateFrom s tr j ∧ st.post = stateFrom s tr (j + 1) ∧
          CEMStep ℓ M0 st.pre st.label st.post
  | _, [], _, _, _, h => by simp at h
  | _, st0 :: tr, ⟨hs, hst, _⟩, 0, st, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; subst hs
    exact ⟨rfl, by cases tr <;> rfl, hst⟩
  | _, _ :: _, ⟨_, _, htr⟩, j + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    exact traceFrom_at htr h

/-- The transition at index `j` of a Core run: from `stateAt j` to `stateAt (j + 1)`, a Concrete Execution
    Model transition. -/
theorem coreRun_at {ℓ : C → C → Prop} {M0 : RawState4 U E C} {tr : List (TraceStep W X U E C)}
    (h : CoreRun ℓ M0 tr) {j : Nat} {st : TraceStep W X U E C} (hj : tr[j]? = some st) :
    st.pre = stateAt M0 tr j ∧ st.post = stateAt M0 tr (j + 1) ∧ CEMStep ℓ M0 st.pre st.label st.post :=
  traceFrom_at h hj

/-- Every state of a Core run from a valid initial state is valid. -/
theorem coreRun_valid {ℓ : C → C → Prop} {M0 : RawState4 U E C} {tr : List (TraceStep W X U E C)}
    (h : CoreRun ℓ M0 tr) (hv : Valid4 M0) (j : Nat) : Valid4 (stateAt M0 tr j).k.M :=
  (reachable_valid (ℓ := ℓ) (M0 := M0) hv _
    (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _ (coreRun_reachable_distributed h j))).1

end Entelia.Core
