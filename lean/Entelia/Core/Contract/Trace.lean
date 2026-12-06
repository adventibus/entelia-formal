/-
  Entelia-Core — Contracts: runs and executor histories (`spec/core.md` C8.4 T1, C12.3
  steps 1–2)

  Core adds no state, transition or check: a Core run is a CEM run (T1). Contracts are
  predicates on an executor's local executions and on its committed history, so this file
  gives the run as a trace of CEM transitions and, for each executor, its *retained* history:
  the local executions it committed, each with the view of the right it committed under,
  minus those a restore removed. Steps of a history are in local names; under
  CanonicalNames they are the actual names (`rpath_id`, `cem.md` K3.2).
-/

import Entelia.Core.Program

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]
variable {E : Type} [DecidableEq E]

/-! ## Runs -/

/-- One transition of a run: its source, label and target. -/
structure TrStep (W X U E C : Type) where
  pre : DState W X U E C
  l : Label W X U E C
  post : DState W X U E C

/-- A trace from `s`: consecutive CEM transitions. -/
def CTrace (ℓ : C → C → Prop) (M0 : RawState4 U (CName E0 X) C) :
    DState W X U (CName E0 X) C → List (TrStep W X U (CName E0 X) C) → Prop
  | _, [] => True
  | s, st :: tr => st.pre = s ∧ CStepL ℓ M0 st.pre st.l st.post ∧ CTrace ℓ M0 st.post tr

/-- T1: a Core run is a CEM run from the initial state. No transition is added or
    restricted: a contract that fails makes a theorem inapplicable, never a step illegal. -/
def CRun (ℓ : C → C → Prop) (M0 : RawState4 U (CName E0 X) C)
    (tr : List (TrStep W X U (CName E0 X) C)) : Prop :=
  CTrace ℓ M0 (dinit M0) tr

/-- The state after the first `j` transitions of a trace from `s`. -/
def stateFrom (s : DState W X U E C) : List (TrStep W X U E C) → Nat → DState W X U E C
  | [], _ => s
  | _, 0 => s
  | st :: tr, j + 1 => stateFrom st.post tr j

/-- The state after the first `j` transitions of a run (`j = 0`: the initial state). -/
def stateAt (M0 : RawState4 U E C) (tr : List (TrStep W X U E C)) (j : Nat) :
    DState W X U E C :=
  stateFrom (dinit M0) tr j

theorem cTrace_steps {ℓ : C → C → Prop} {M0 : RawState4 U (CName E0 X) C} :
    ∀ {s : DState W X U (CName E0 X) C} {tr : List (TrStep W X U (CName E0 X) C)},
      CTrace ℓ M0 s tr → ∀ j, (core ℓ M0).Steps s (stateFrom s tr j)
  | _, [], _, _ => .refl _
  | _, _ :: _, _, 0 => .refl _
  | _, _ :: _, ⟨hs, hst, htr⟩, j + 1 => by
    subst hs
    exact .step ⟨_, hst⟩ (cTrace_steps htr j)

/-- T1: every state of a Core run is reached by a CEM run, hence by a DEM run: every CEM and
    DEM theorem applies to it whatever the contracts say. -/
theorem cRun_reach {ℓ : C → C → Prop} {M0 : RawState4 U (CName E0 X) C}
    {tr : List (TrStep W X U (CName E0 X) C)} (h : CRun ℓ M0 tr) (j : Nat) :
    CReach ℓ M0 (stateAt M0 tr j) :=
  cTrace_steps h j

theorem cRun_reachD {ℓ : C → C → Prop} {M0 : RawState4 U (CName E0 X) C}
    {tr : List (TrStep W X U (CName E0 X) C)} (h : CRun ℓ M0 tr) (j : Nat) :
    ReachD ℓ M0 (stateAt M0 tr j) :=
  (cRun_reach h j).toD

/-! ## Executor histories -/

/-- A committed local execution: its trace index, its journal position (`|J|` before the
    commit), the view of the right it was committed under, and its steps. -/
structure LCommit (E C : Type) where
  idx : Nat
  pos : Nat
  view : LView E C
  steps : List (LStep E C)

/-- The history of executor `cre`, updated by one transition at trace index `j`: a commit of
    `cre` appends its local execution; a restore to `i` keeps the commits at journal
    positions below `i` (the retained prefix, `Restore`). -/
def histStep (cre : Cre U) (j : Nat) (h : List (LCommit E C)) (st : TrStep W X U E C) :
    List (LCommit E C) :=
  match st.l with
  | .commit c _ _ _ lw =>
    if c = cre then
      match st.pre.right cre with
      | some r => h ++ [⟨j, st.pre.k.J.length, r.view, lw⟩]
      | none => h
    else h
  | .restore i => h.filter (fun c => decide (c.pos < i))
  | _ => h

/-- The retained history of `cre` along a trace, from trace index `j`. -/
def histFrom (cre : Cre U) : Nat → List (LCommit E C) → List (TrStep W X U E C) →
    List (LCommit E C)
  | _, h, [] => h
  | j, h, st :: tr => histFrom cre (j + 1) (histStep cre j h st) tr

/-- The retained history of executor `cre` in run `tr`: the committed local executions the
    journal still contains, in commit order. An executor created at run time has its
    creation identity `cre = alloc …`; nothing restricts it to `M0`. -/
def hist (cre : Cre U) (tr : List (TrStep W X U E C)) : List (LCommit E C) :=
  histFrom cre 0 [] tr

/-! ## Positions in a history -/

/-- The view after the steps `w`, if none ends the executor. -/
def lviewAfter : LView E C → List (LStep E C) → Option (LView E C)
  | Λ, [] => some Λ
  | Λ, t :: w => (lapply Λ t).bind fun Λ' => lviewAfter Λ' w

/-- A step occurrence `(k, i)`: step `i` of commit `k`, both from 0. -/
abbrev Occ := Nat × Nat

/-- The step at an occurrence. -/
def stepAt (h : List (LCommit E C)) (o : Occ) : Option (LStep E C) :=
  (h[o.1]?).bind fun c => c.steps[o.2]?

/-- The view just before the step at an occurrence. -/
def viewAt (h : List (LCommit E C)) (o : Occ) : Option (LView E C) :=
  (h[o.1]?).bind fun c => lviewAfter c.view (c.steps.take o.2)

/-- The step at index `i` of a commit, and the view just before it. -/
def cstep (c : LCommit E C) (i : Nat) : Option (LStep E C) := c.steps[i]?

def cview (c : LCommit E C) (i : Nat) : Option (LView E C) := lviewAfter c.view (c.steps.take i)

/-- The view at the end of a commit, if it does not end the executor. -/
def cfinal (c : LCommit E C) : Option (LView E C) := lviewAfter c.view c.steps

/-! ## Ownership along a run -/

/-- In state `s`, executor `cre` owns endpoint `p` (actual names). -/
def OwnerIs (M0 : RawState4 U E C) (s : DState W X U E C) (cre : Cre U) (p : Ref E) : Prop :=
  ∃ a, (ids M0 s.k.J).exec a = some cre ∧ ownerOf s.k.M p = some a

/-- `cre` owns `p` in every state from trace index `j1` to `j2`. -/
def HoldsOn (M0 : RawState4 U E C) (tr : List (TrStep W X U E C)) (cre : Cre U) (p : Ref E)
    (j1 j2 : Nat) : Prop :=
  ∀ j, j1 ≤ j → j ≤ j2 → OwnerIs M0 (stateAt M0 tr j) cre p

/-- CanonicalNames (`cem.md` K3.2) for the commits of `cre` in `tr`: each allocates
    `(x, n, i)` in its local names. A hypothesis of the theorems that read names from data,
    never a conformance condition. -/
def CanonOf (cre : Cre U) (tr : List (TrStep W X U (CName E0 X) C)) : Prop :=
  ∀ st ∈ tr, ∀ w x n lw, st.l = .commit cre w x n lw → ∀ r, st.pre.right cre = some r →
    Canonical r.rid r.count 1 lw

/-- CanonicalNames for every commit of `tr`. -/
def CanonAll (tr : List (TrStep W X U (CName E0 X) C)) : Prop := ∀ cre, CanonOf cre tr

end Entelia.Core
