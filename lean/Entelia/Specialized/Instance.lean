/-
  Entelia Typed Program Model — Instance, types, dispatch, conformance (`spec/specialized.md`: typed
  executors, conformance)

  The Typed Program Model adds no state and no transition. An instance fixes `ℓ`, the types and the decoding
  of private data. A type's program `B_τ` is a relation between a view and a local
  execution; the empty execution `()` is the empty list (the empty execution of a program). Conformance is a
  hypothesis on the commits of a set `A` of executor identities (conformance), stated here as a restriction of
  Distributed Execution Model steps that the Distributed Execution Model itself does not check.
-/

import Entelia.Distributed

namespace Entelia.Specialized

open Entelia.Foundation Entelia.Execution Entelia.Distributed

/-- The typed instance, executor type: `𝓘 = (C, ℓ, 𝒯, dec)` with types `τ = (S_τ, Init_τ, B_τ)`. `dec` reads
    private data as a type and a state; data that do not decode are untyped. `B τ Λ []` is the
    program's empty execution `()`. -/
structure Instance (E C : Type) where
  ℓ : C → C → Prop
  T : Type
  S : T → Type
  dec : C → Option (Σ τ : T, S τ)
  Init : (τ : T) → S τ → Prop
  program : T → LocalView E C → List (LocalStep E C) → Prop

variable {E C : Type} [DecidableEq E] [CommMonoid C]

/-- Program dispatch: `type(d)`. -/
def typeOf (I : Instance E C) (d : C) : Option I.T := (I.dec d).map Sigma.fst

/-- Executor type, clause 4: `d` decodes as a typed initial state. -/
def TypedInitialData (I : Instance E C) (d : C) : Prop :=
  ∃ τ s0, I.dec d = some ⟨τ, s0⟩ ∧ I.Init τ s0

/-- Executor type: the clauses every type's program satisfies. Clause 3 speaks of a local execution
    that does not end with `terminate`; for the empty execution clauses 2–4 hold trivially
    (the empty execution of a program). -/
structure Instance.WellFormed (I : Instance E C) : Prop where
  /-- Clause 1: observable input only. -/
  observable : ∀ τ (Λ1 Λ2 : LocalView E C) w, Λ1.Agree Λ2 → (I.program τ Λ1 w ↔ I.program τ Λ2 w)
  /-- Clause 2: locally legal. -/
  legal : ∀ τ (Λ : LocalView E C) w, I.program τ Λ w → w ≠ [] → ∃ r, LocalExecution I.ℓ Λ w r
  /-- Clause 3: the type is kept at the commit boundary. -/
  typeKept : ∀ τ (Λ Λ' : LocalView E C) w, I.program τ Λ w → LocalExecution I.ℓ Λ w (some Λ') →
    typeOf I Λ'.data = some τ
  /-- Clause 4: children are typed. -/
  childrenTyped : ∀ τ (Λ : LocalView E C) w v e σ, I.program τ Λ w → LocalStep.spawn v e σ ∈ w → TypedInitialData I v

/-- Program dispatch (dispatch): `B(Λ, ŵ) ⟺ ∃ τ. type(d^Λ) = τ ∧ B_τ(Λ, ŵ)`. -/
def DispatchedProgram (I : Instance E C) (Λ : LocalView E C) (w : List (LocalStep E C)) : Prop :=
  ∃ τ s, I.dec Λ.data = some ⟨τ, s⟩ ∧ I.program τ Λ w

variable {W X U : Type} [DecidableEq U]

/-- Conforming commit: the commit `commit(cre, w, x, n, ŵ)` conforms in `s`: the right's view and `ŵ` are
    in the program relation (for `ŵ = []`, the empty commit, the empty execution of a program). -/
def ConformingCommit (I : Instance E C) (s : DEMState W X U E C) (cre : ExecutorIdentity U) (lw : List (LocalStep E C)) :
    Prop :=
  ∀ r, s.right cre = some r → DispatchedProgram I r.view lw

/-- The transition `s → s'` creates an executor whose identity is in `A`: a live executor
    of `s'` has an identity allocated by the record this transition appends. -/
def Creates (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) (s s' : DEMState W X U E C) : Prop :=
  ∃ b m, (identities M0 s'.k.J).executor b = some (.allocated s.k.η (s.k.J.length + 1) m) ∧
    A (.allocated s.k.η (s.k.J.length + 1) m)

/-- Conforming run: a Distributed Execution Model step that conforms for `A`: every commit of an executor of
    `A`, and every commit that creates an executor of `A`, conforms. Nothing is required of other
    commits. -/
def ConformingStep (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop)
    (s : DEMState W X U E C) (l : Label W X U E C) (s' : DEMState W X U E C) : Prop :=
  DEMStep I.ℓ M0 s l s' ∧
    ∀ cre w x n lw, l = .commit cre w x n lw → (A cre ∨ Creates M0 A s s') →
      ConformingCommit I s cre lw

/-- Conforming run: The Distributed Execution Model runs that conform for `A`, as a state machine. -/
def sem (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) :
    StateMachine (DEMState W X U E C) where
  δ s s' := ∃ l, ConformingStep I M0 A s l s'

/-- Conforming run: `s` is reached by a run that conforms for `A`. -/
def ConformingReachable (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop)
    (s : DEMState W X U E C) : Prop :=
  (sem I M0 A).Steps (distributedInit M0) s

/-- Conforming run: every executor of `A` in `M0` starts in a typed initial state. -/
def InitiallyTyped (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) : Prop :=
  ∀ a d, M0.2.lookup a = some d → A (.initial a) → TypedInitialData I d

/-- The data an executor was created with, read from the journal: its data in `M0`, or the
    data of the spawn step that allocated its identity. -/
def creationData (M0 : RawState4 U E C) (J : List (Record U E C)) : ExecutorIdentity U → Option C
  | .initial a => M0.2.lookup a
  | .allocated g i n =>
      match J[i - 1]? with
      | some j =>
          if j.generation = g then
            match j.steps[n - 1]? with
            | some (.spawn _ _ v _ _) => some v
            | _ => none
          else none
      | none => none

end Entelia.Specialized
