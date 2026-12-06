/-
  Entelia-Core — Contracts: requests, results, Stop, resources (`spec/core.md` C3.4–C3.6)

  * X1 (C3.4): a protocol fixes a shared answer function `ans`. On the responder's retained
    history, an injective assignment maps each answer occurrence written through `c̄` to a
    read occurrence of its request through `c̄`, in the same commit or an earlier one. An
    ok-answer's read was accepted by the role's policy on the view at that read, and some
    commit between them contains a step set `S` with `ResultOf`; the step sets of different
    answers are disjoint, several may lie in one commit. A refusal needs nothing. Order inside
    a commit is free.
  * X2 (C3.5): one protocol-fixed class `Stop`; no role gives it another meaning. No
    obligation.
  * X3 (C3.6): derived; the release lemma is about the step `xfer e e`.

  The contracts constrain only answer messages and the steps assigned to them (operation
  scope): every other step of the executor is free. They are predicates on a history, never
  premises of a transition.

  Occurrences are steps: a request occurrence is a read step consuming exactly the request,
  an answer occurrence a write step writing exactly the answer. A read of several messages at
  once is legal; its messages are not request occurrences. Rule 4.10 reads any sub-multiset,
  so a responder can always read requests one per step.
-/

import Entelia.Core.Contract.Trace

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-! ## The protocol -/

/-- C3.4: the outcome of an answer: the endpoints `N` it reports, or a refusal. -/
inductive Out (E : Type) where
  | ok (N : List (Ref E))
  | refused

/-- C3.4, C3.5, C6.1: what a protocol fixes once for every program that interoperates
    through it: the answer function `ans(v) = (m, out)`, the class `Stop`, and the
    environment message `env(d)`. Their encodings are the protocol's. -/
structure Protocol (E C : Type) where
  ans : C → Option (C × Out E)
  stop : C → Prop
  env : C → Option (Ref E)

/-- C3.5: the protocol gives `Stop` no other meaning of its own: a `Stop` message is neither
    an answer nor an environment message. -/
def Protocol.StopOnly (π : Protocol E C) : Prop :=
  ∀ v, π.stop v → π.ans v = none ∧ π.env v = none

/-- C3.5 (X2) for a role: the messages the role interprets (`cls`, for example its requests)
    contain no `Stop` message. Acting on `Stop` is the receiver's policy; there is no
    obligation and no required ending state. -/
def X2 (π : Protocol E C) (cls : C → Prop) : Prop := ∀ v, π.stop v → ¬ cls v

/-! ## Occurrences -/

/-- An answer occurrence: a write through `cb` of a message `v` with `ans(v) = (m, out)`. -/
def AnsOcc (π : Protocol E C) (h : List (LCommit E C)) (o : Occ) (cb : Ref E) (m : C)
    (out : Out E) : Prop :=
  ∃ d v, stepAt h o = some (.write cb d v) ∧ π.ans v = some (m, out)

/-- A read occurrence of `m` through `cb`. -/
def ReadOcc (h : List (LCommit E C)) (o : Occ) (cb : Ref E) (m : C) : Prop :=
  ∃ u, stepAt h o = some (.read cb u m)

/-- A write occurrence of `v` through `p`. -/
def WriteOcc (h : List (LCommit E C)) (o : Occ) (p : Ref E) (v : C) : Prop :=
  ∃ d, stepAt h o = some (.write p d v)

/-- A role's acceptance policy: request `m`, read through `cb`, on the view at the read. -/
abbrev Policy (E C : Type) := LView E C → Ref E → C → Prop

/-- A role's effects: `ResultOf(m, c, N, S)`, with `cb = c̄` the responder's end: the steps
    `S` (indices) of a commit with view `Λ` and steps `lw` execute request `m` received
    through `cb`, produce the endpoints `N` and transfer them over `cb`. -/
abbrev Effects (E C : Type) :=
  C → Ref E → List (Ref E) → LView E C → List (LStep E C) → List Nat → Prop

/-! ## X1 -/

/-- C3.4: the assignment of X1 on a history `h`: `asg` sends an answer occurrence to the read
    occurrence of its request; `eff` gives an ok-answer its commit and step set. -/
structure X1Asg (π : Protocol E C) (Acc : Policy E C) (RO : Effects E C)
    (h : List (LCommit E C)) where
  asg : Occ → Occ
  eff : Occ → Nat × List Nat
  read : ∀ o cb m out, AnsOcc π h o cb m out → ReadOcc h (asg o) cb m ∧ (asg o).1 ≤ o.1
  ok : ∀ o cb m N, AnsOcc π h o cb m (.ok N) →
    (∃ Λ, viewAt h (asg o) = some Λ ∧ Acc Λ cb m) ∧
    (asg o).1 ≤ (eff o).1 ∧ (eff o).1 ≤ o.1 ∧
    ∃ c, h[(eff o).1]? = some c ∧ RO m cb N c.view c.steps (eff o).2
  inj : ∀ o o' cb cb' m m' out out', AnsOcc π h o cb m out → AnsOcc π h o' cb' m' out' →
    o ≠ o' → asg o ≠ asg o'
  disj : ∀ o o' cb cb' m m' N N', AnsOcc π h o cb m (.ok N) → AnsOcc π h o' cb' m' (.ok N') →
    o ≠ o' → (eff o).1 = (eff o').1 → ∀ i, i ∈ (eff o).2 → i ∉ (eff o').2

/-- C3.4 (X1): the executor contract on the responder's retained history. -/
def X1 (π : Protocol E C) (Acc : Policy E C) (RO : Effects E C) (h : List (LCommit E C)) :
    Prop :=
  Nonempty (X1Asg π Acc RO h)

/-- X1 constrains only answers: a history with no answer occurrence conforms, whatever else
    it contains (operation scope). -/
theorem x1_of_noAnswer {π : Protocol E C} {Acc : Policy E C} {RO : Effects E C}
    {h : List (LCommit E C)} (hn : ∀ o cb m out, ¬ AnsOcc π h o cb m out) : X1 π Acc RO h :=
  ⟨⟨id, fun _ => (0, []), fun o cb m out ha => absurd ha (hn o cb m out),
    fun o cb m _N ha => absurd ha (hn o cb m _),
    fun o _ cb _ m _ out _ ha => absurd ha (hn o cb m out),
    fun o _ cb _ m _ _N _ ha => absurd ha (hn o cb m _)⟩⟩

/-! ## X3: the release lemma (about the step) -/

/-- C3.6: the step `xfer e e` moves `e` to the owner of `ē`, which already holds the other end
    of that channel, and changes the owner of no other endpoint. It says nothing about the
    other steps of a commit. -/
theorem release_step {ℓ : C → C → Prop} {M : RawState4 U E C} {e : Ref E} {b : U}
    (hl : LegalStep ℓ M (.xfer e e b)) :
    ownerOf (apply M (.xfer e e b)) e = ownerOf M e.dual ∧
      ∀ r, r ≠ e → ownerOf (apply M (.xfer e e b)) r = ownerOf M r := by
  obtain ⟨hp, _, _, hb⟩ := hl
  refine ⟨?_, fun r hr => ?_⟩
  · rw [own_xfer hp, if_pos rfl, ← hb]
    have hd : e.dual.chan ∈ M.1.L := hp
    simp only [ownerOf, dif_pos hd]
    rfl
  · rw [own_xfer hp, if_neg hr]

end Entelia.Core
