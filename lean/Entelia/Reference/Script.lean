/-
  Entelia reference — scripts and the programs of their executors

  Not part of the specification. A script is a list of commands (`Executable.lean`). `views` names the
  view of each commit by its position in the script, so that "every commit of this executor is a
  translation of its Standard Program" is one computed check per commit (`history_conforms`).
-/

import Entelia.Reference.Executable

namespace Entelia.Reference

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.TypedProgram Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {W X U E0 Msg : Type} [DecidableEq W] [DecidableEq X] [DecidableEq U] [DecidableEq E0] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- The states after each command, `[]` if some command has no computed transition. -/
def states (M0 : RawState4 U E C) (names0 : List E) (cs : List (Command W X U E C)) : List (State W X U E C) :=
  (run M0 names0 (initial M0) cs).getD []

/-- Whether every command of the script has a computed transition. -/
def runs (M0 : RawState4 U E C) (names0 : List E) (cs : List (Command W X U E C)) : Bool :=
  (run M0 names0 (initial M0) cs).isSome

/-- The Core trace of a script. -/
def trace (M0 : RawState4 U E C) (names0 : List E) (cs : List (Command W X U E C)) : List (TraceStep W X U E C) :=
  traceOf (initial M0) cs (states M0 names0 cs)

theorem run_states {M0 : RawState4 U E C} {names0 : List E} {cs : List (Command W X U E C)} (h : runs M0 names0 cs = true) :
    run M0 names0 (initial M0) cs = some (states M0 names0 cs) := by
  obtain ⟨ss, hs⟩ := Option.isSome_iff_exists.1 h
  rw [states, hs]; rfl

/-- The state before command `j`. -/
def stateBefore (M0 : RawState4 U E C) (names0 : List E) (cs : List (Command W X U E C)) (j : Nat) : State W X U E C :=
  ((initial M0 :: states M0 names0 cs)[j]?).getD (initial M0)

/-- The view of the right `cre` holds before command `j`. -/
def viewBefore (M0 : RawState4 U E C) (names0 : List E) (cs : List (Command W X U E C)) (cre : ExecutorIdentity U)
    (j : Nat) : View E C :=
  (((stateBefore M0 names0 cs j).right cre).map (·.view)).getD ⟨0, [], fun _ => 0⟩

/-- The positions and local executions of the commits of `cre`, from position `j`. -/
def commitsOf (cre : ExecutorIdentity U) : Nat → List (Command W X U E C) → List (Nat × List (LocalStep E C))
  | _, [] => []
  | j, .commit c _ _ _ _ lw _ _ :: cs => if c = cre then (j, lw) :: commitsOf cre (j + 1) cs else commitsOf cre (j + 1) cs
  | j, .commitEmpty c _ _ _ _ :: cs => if c = cre then (j, []) :: commitsOf cre (j + 1) cs else commitsOf cre (j + 1) cs
  | j, _ :: cs => commitsOf cre (j + 1) cs

theorem mem_commitsOf {cre : ExecutorIdentity U} : ∀ {cs : List (Command W X U E C)} {i j : Nat} {c : Command W X U E C},
    cs[j]? = some c → ∀ {w x n lw}, c.label = .commit cre w x n lw → (i + j, lw) ∈ commitsOf cre i cs
  | [], _, _, _, h, _, _, _, _, _ => by simp at h
  | c0 :: cs, i, 0, c, h, w, x, n, lw, hl => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    cases c0 with
    | commit => cases hl; simp only [commitsOf, ite_true]; exact List.mem_cons_self
    | commitEmpty => cases hl; simp only [commitsOf, ite_true]; exact List.mem_cons_self
    | _ => cases hl
  | c0 :: cs, i, j + 1, c, h, w, x, n, lw, hl => by
    have := mem_commitsOf (cs := cs) (i := i + 1) (j := j) (by simpa using h) hl
    rw [show i + 1 + j = i + (j + 1) from Nat.add_right_comm i 1 j] at this
    cases c0 with
    | commit c' =>
      simp only [commitsOf]; split
      · exact List.mem_cons_of_mem _ this
      · exact this
    | commitEmpty c' =>
      simp only [commitsOf]; split
      · exact List.mem_cons_of_mem _ this
      · exact this
    | _ => exact this

theorem traceOf_getElem? : ∀ {cs : List (Command W X U E C)} {s : State W X U E C} {ss : List (State W X U E C)} {j : Nat}
    {st : TraceStep W X U E C}, (traceOf s cs ss)[j]? = some st →
      ∃ c s0, cs[j]? = some c ∧ (s :: ss)[j]? = some s0 ∧ st.label = c.label ∧ st.pre = s0.toDEM
  | [], _, _, _, _, h => by simp [traceOf] at h
  | _ :: _, _, [], _, _, h => by simp [traceOf] at h
  | c :: cs, s, s' :: ss, 0, st, h => by
    simp only [traceOf, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact ⟨c, s, rfl, rfl, rfl, rfl⟩
  | c :: cs, s, s' :: ss, j + 1, st, h => by
    simp only [traceOf, List.getElem?_cons_succ] at h
    simpa using traceOf_getElem? h

/-- Every retained commit of `cre` is a commit of the script with the view before it. So a property of
    these holds for the whole history. -/
theorem history_conforms {M0 : RawState4 U E C} {names0 : List E} {cs : List (Command W X U E C)} {cre : ExecutorIdentity U}
    {B : LocalView E C → List (LocalStep E C) → Prop}
    (h : ∀ c ∈ commitsOf cre 0 cs, B (viewBefore M0 names0 cs cre c.1).toLocal c.2) {t : Nat} :
    ∀ c ∈ retainedHistory cre ((trace M0 names0 cs).take t), B c.view c.steps := by
  intro c hc
  obtain ⟨⟨st, w, x, n, r, hst, hl, hr, hv⟩, -⟩ := retained_commitsAt t hc
  obtain ⟨cmd, s0, hcmd, hs0, hlab, hpre⟩ := traceOf_getElem? hst
  have hm := mem_commitsOf (i := 0) hcmd (hlab.symm.trans hl)
  rw [Nat.zero_add] at hm
  have hB := h _ hm
  obtain ⟨r0, hr0, he⟩ := right_of_toDEM (hpre ▸ hr)
  have : viewBefore M0 names0 cs cre c.traceIndex = r0.view := by
    show (((((initial M0 :: states M0 names0 cs)[c.traceIndex]?).getD (initial M0)).right cre).map (·.view)).getD _ = _
    rw [hs0]
    show ((s0.right cre).map (·.view)).getD _ = _
    rw [hr0]; rfl
  simp only [this] at hB
  rw [← hv, ← he]
  exact hB

/-- A computed local execution is one. -/
theorem localExecution_of_runs {ℓ : C → C → Prop} (hℓ : ∀ d d', ℓ d d') {rest : C} {v : View E C} {lw : List (LocalStep E C)}
    (hne : lw ≠ []) (h : (runLocal rest v lw).isSome = true) : ∃ r, LocalExecution ℓ v.toLocal lw r := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  exact ⟨_, hne, runLocal_sound hℓ hr⟩

/-- A commit of a Standard Program from its parts: the decoded state, the intake, the transition or
    none, the final fragment, and the computed legality. -/
theorem translation_of_parts {I : Instance E C} {τ : I.T} {P : StandardProgram I τ} (hℓ : ∀ d d', I.ℓ d d') {rest : C}
    {v : View E C} {x xk x' : P.X} {wi o f lw : List (LocalStep E C)} {Λk : LocalView E C} {evs : List (IncomingEvent E C P.Input)}
    (hx : P.dec v.data = some x) (hi : P.Intake v.toLocal x wi Λk xk evs)
    (ht : (o = [] ∧ x' = xk ∧ evs ≠ []) ∨ P.T Λk xk o x') (hf : P.FinalFragment o x' f) (hw : lw = wi ++ o ++ f)
    (hl : (runLocal rest v lw).isSome = true) : P.Translation v.toLocal lw := by
  refine ⟨x, hx, .inr ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, localExecution_of_runs hℓ ?_ hl⟩⟩
  rintro rfl
  have h := hw.symm
  rw [List.append_eq_nil_iff, List.append_eq_nil_iff] at h
  rcases hf with ⟨rfl, -⟩ | ⟨-, o', rfl⟩
  · exact absurd h.2 (List.cons_ne_nil _ _)
  · simp at h

end Entelia.Reference
