/-
  Entelia Engine — abstract semantics: Worker computation is independent (A-T5)
  Source: `spec/engine.md` E10.5 (A-T5), E10.8 (S4).

  For any system of §1 (`Machine`), a local step of machine `i` changes only `i`'s state
  (`local_frame`), and commutes with every step that is not a step of `i` (`StepNot`): a step of
  another machine, a Store step, a network fault, a crash or restart of another machine
  (`local_diamond`). In the abstract Runtime this is A-T5 (`a_T5_frame`, `a_T5_commute`):
  - a Worker's internal computation never changes the Store, the network, the Engine or any
    other Worker;
  - it can be moved past any Engine step, Store step or fault, so the Engine's and the Store's
    behaviour does not depend on when or how long a Worker computes;
  - any number of attempts may run on different Workers at once: their steps commute with each
    other.
  No Worker contract is used.
-/

import Entelia.Engine.Semantics.Arrival

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

section General
variable {I Msg Tag Key' Val' : Type} [DecidableEq I] [DecidableEq Key']

theorem upd_comm {F : I → Type} (f : (i : I) → F i) {i j : I} (a : F i) (b : F j) (h : i ≠ j) :
    upd (upd f i a) j b = upd (upd f j b) i a := by
  funext m
  by_cases hi : m = i
  · subst hi
    rw [upd_ne _ _ h, upd_same, upd_same]
  · by_cases hj : m = j
    · subst hj; rw [upd_same, upd_ne _ _ hi, upd_same]
    · rw [upd_ne _ _ hj, upd_ne _ _ hi, upd_ne _ _ hi, upd_ne _ _ hj]

/-- A step that is not a step of machine `i`: every constructor of `Step`, with the acting
    machine different from `i`. -/
inductive StepNot (D : System I Msg Tag Key' Val') (i : I) : SysState D → SysState D → Prop where
  | «local» {d : SysState D} {j : I} {x x' : (D.P j).X} :
      j ≠ i → d.p j = some x → (D.P j).tau x x' →
      StepNot D i d { d with p := upd d.p j (some x') }
  | send {d : SysState D} {j : I} {x x' : (D.P j).X} {a : Addr I} {c : Content Msg Tag Key' Val'} :
      j ≠ i → d.p j = some x → (D.P j).snd x a c x' →
      StepNot D i d { d with p := upd d.p j (some x'), n := ⟨.mach j, a, c⟩ :: d.n }
  | recv {d : SysState D} {j : I} {y y' : (D.P j).X} {a : Addr I} {c : Content Msg Tag Key' Val'}
      {n₁ n₂ : List (Packet I Msg Tag Key' Val')} :
      j ≠ i → d.n = n₁ ++ ⟨a, .mach j, c⟩ :: n₂ → d.p j = some y → (D.P j).rcv y a c y' →
      StepNot D i d { d with p := upd d.p j (some y'), n := n₁ ++ n₂ }
  | store {d : SysState D} {j : I} {t : Tag} {T : Txn Key' Val'}
      {n₁ n₂ : List (Packet I Msg Tag Key' Val')} :
      d.n = n₁ ++ ⟨.mach j, .store, .req t T⟩ :: n₂ → D.allowed j T →
      StepNot D i d { d with s := T.apply d.s,
                             n := ⟨.store, .mach j, .resp t (T.resp d.s)⟩ :: (n₁ ++ n₂) }
  | denied {d : SysState D} {j : I} {t : Tag} {T : Txn Key' Val'}
      {n₁ n₂ : List (Packet I Msg Tag Key' Val')} :
      d.n = n₁ ++ ⟨.mach j, .store, .req t T⟩ :: n₂ → ¬ D.allowed j T →
      StepNot D i d { d with n := ⟨.store, .mach j, .resp t .denied⟩ :: (n₁ ++ n₂) }
  | loss {d : SysState D} {m : Packet I Msg Tag Key' Val'} {n₁ n₂ : List (Packet I Msg Tag Key' Val')} :
      d.n = n₁ ++ m :: n₂ → StepNot D i d { d with n := n₁ ++ n₂ }
  | dup {d : SysState D} {m : Packet I Msg Tag Key' Val'} {n₁ n₂ : List (Packet I Msg Tag Key' Val')} :
      d.n = n₁ ++ m :: n₂ → StepNot D i d { d with n := m :: d.n }
  | crash {d : SysState D} {j : I} {x : (D.P j).X} :
      j ≠ i → d.p j = some x → StepNot D i d { d with p := upd d.p j none }
  | restart {d : SysState D} {j : I} :
      j ≠ i → d.p j = none →
      StepNot D i d { d with p := upd d.p j (some ((D.P j).init (d.inc j + 1))),
                             inc := upd' d.inc j (d.inc j + 1) }

variable {D : System I Msg Tag Key' Val'}

theorem StepNot.step {i : I} {d d' : SysState D} (h : StepNot D i d d') : Step D d d' := by
  cases h with
  | «local» _ hx ht => exact .local hx ht
  | send _ hx ht => exact .send hx ht
  | recv _ hn hy ht => exact .recv hn hy ht
  | store hn ha => exact .store hn ha
  | denied hn ha => exact .denied hn ha
  | loss hn => exact .loss hn
  | dup hn => exact .dup hn
  | crash _ hx => exact .crash hx
  | restart _ hx => exact .restart hx

/-- A step that is not `i`'s leaves `i`'s state unchanged. -/
theorem StepNot.p_eq {i : I} {d d' : SysState D} (h : StepNot D i d d') : d'.p i = d.p i := by
  cases h with
  | «local» hj => exact upd_ne _ _ (Ne.symm hj)
  | send hj => exact upd_ne _ _ (Ne.symm hj)
  | recv hj => exact upd_ne _ _ (Ne.symm hj)
  | crash hj => exact upd_ne _ _ (Ne.symm hj)
  | restart hj => exact upd_ne _ _ (Ne.symm hj)
  | _ => rfl

/-- A local step of `i` changes only `i`'s state: the Store, the network, incarnations and every
    other machine are unchanged. -/
theorem local_frame {i : I} {d : SysState D} {x' : (D.P i).X} (j : I) (hj : j ≠ i) :
    ({ d with p := upd d.p i (some x') } : SysState D).p j = d.p j ∧
    ({ d with p := upd d.p i (some x') } : SysState D).s = d.s ∧
    ({ d with p := upd d.p i (some x') } : SysState D).n = d.n :=
  ⟨upd_ne _ _ hj, rfl, rfl⟩

/-- A local step of `i` commutes with every step that is not `i`'s: from `d`, doing the local
    step and then the other step reaches the same state as doing them in the other order. -/
theorem local_diamond {i : I} {d d₂ : SysState D} {x x' : (D.P i).X} (hx : d.p i = some x)
    (ht : (D.P i).tau x x') (h : StepNot D i d d₂) :
    Step D { d with p := upd d.p i (some x') } { d₂ with p := upd d₂.p i (some x') } ∧
    Step D d₂ { d₂ with p := upd d₂.p i (some x') } := by
  refine ⟨?_, .local (by rw [h.p_eq]; exact hx) ht⟩
  cases h with
  | @«local» j y y' hj hy hτ =>
    have h1 := Step.local (D := D) (d := { d with p := upd d.p i (some x') }) (i := j)
      (by show upd d.p i (some x') j = some y; rw [upd_ne _ _ hj]; exact hy) hτ
    simp only at h1 ⊢
    rw [upd_comm _ _ _ (Ne.symm hj)] at h1
    exact h1
  | @send j y y' a c hj hy hs =>
    have h1 := Step.send (D := D) (d := { d with p := upd d.p i (some x') }) (i := j)
      (by show upd d.p i (some x') j = some y; rw [upd_ne _ _ hj]; exact hy) hs
    simp only at h1 ⊢
    rw [upd_comm _ _ _ (Ne.symm hj)] at h1
    exact h1
  | @recv j y y' a c n₁ n₂ hj hn hy hr =>
    have h1 := Step.recv (D := D) (d := { d with p := upd d.p i (some x') }) (j := j) hn
      (by show upd d.p i (some x') j = some y; rw [upd_ne _ _ hj]; exact hy) hr
    simp only at h1 ⊢
    rw [upd_comm _ _ _ (Ne.symm hj)] at h1
    exact h1
  | store hn ha => exact Step.store (d := { d with p := upd d.p i (some x') }) hn ha
  | denied hn ha => exact Step.denied (d := { d with p := upd d.p i (some x') }) hn ha
  | loss hn => exact Step.loss (d := { d with p := upd d.p i (some x') }) hn
  | dup hn => exact Step.dup (d := { d with p := upd d.p i (some x') }) hn
  | @crash j y hj hy =>
    have h1 := Step.crash (D := D) (d := { d with p := upd d.p i (some x') }) (i := j)
      (by show upd d.p i (some x') j = some y; rw [upd_ne _ _ hj]; exact hy)
    simp only at h1 ⊢
    rw [upd_comm _ _ _ (Ne.symm hj)] at h1
    exact h1
  | @restart j hj hy =>
    have h1 := Step.restart (D := D) (d := { d with p := upd d.p i (some x') }) (i := j)
      (by show upd d.p i (some x') j = none; rw [upd_ne _ _ hj]; exact hy)
    simp only at h1 ⊢
    rw [upd_comm _ _ _ (Ne.symm hj)] at h1
    exact h1

end General

/-! ## A-T5 in the abstract Runtime -/

section Runtime
variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- A-T5, frame: a Worker's internal step changes neither the Store, nor the network, nor the
    Engine, nor any other machine. -/
theorem a_T5_frame {d : SysState (runtime C W U)} (k : WId) {x' : (W k).X} :
    let d' : SysState (runtime C W U) := { d with p := upd d.p (Mid.worker k) (some x') }
    d'.s = d.s ∧ d'.n = d.n ∧ d'.p .engine = d.p .engine ∧
    ∀ j, j ≠ Mid.worker k → d'.p j = d.p j :=
  ⟨rfl, rfl, by
    show upd d.p (Mid.worker k) (some x') Mid.engine = d.p Mid.engine
    exact upd_ne d.p _ (fun h => by cases h),
   fun j hj => by
    show upd d.p (Mid.worker k) (some x') j = d.p j
    exact upd_ne d.p _ hj⟩

/-- A-T5, commutation: a Worker's internal step commutes with every Engine step, Store step,
    network fault, and step of another Worker or User. -/
theorem a_T5_commute {d d₂ : SysState (runtime C W U)} {k : WId} {x x' : (W k).X}
    (hx : d.p (Mid.worker k) = some x) (ht : (W k).tau x x')
    (h : StepNot (runtime C W U) (Mid.worker k) d d₂) :
    Step (runtime C W U) { d with p := upd d.p (Mid.worker k) (some x') }
      { d₂ with p := upd d₂.p (Mid.worker k) (some x') } ∧
    Step (runtime C W U) d₂ { d₂ with p := upd d₂.p (Mid.worker k) (some x') } :=
  local_diamond (D := runtime C W U) hx ht h

end Runtime

end Entelia.Engine.Semantics
