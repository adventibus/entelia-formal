/-
  Entelia-Core — Contracts: requests, results, Stop, resources (`spec/core.md` C3.4–C3.6)

  * X1 (C3.4): a protocol fixes a shared answer function `ans`. On the responder's retained
    history, an injective assignment maps each answer occurrence written through `c̄` to a
    read occurrence of its request through `c̄`, in the same commit or an earlier one. An
    ok-answer's read was accepted by the role's policy on the view at that read, and some
    commit between them contains a step set `S` with `ResultOf`; different answers share no
    channel operation (`ChanOp`) of their step sets, while data steps may be shared, so one
    computation may apply several requests. Several answers may lie in one commit. A refusal
    needs nothing. Order inside
    a commit is free.
  * X2 (C3.5): one protocol-fixed class `Stop`; no role gives it another meaning. No
    obligation.
  * X3 (C3.6): derived; the release lemma is about the step `xfer e e`.

  The contracts constrain only answer messages and the steps assigned to them (operation
  scope): every other step of the executor is free. They are predicates on a history, never
  premises of a transition.

  Occurrences are message occurrences, as in G5 (`c_provenance`): payloads are multisets in the
  free payload monoid `Msgs Msg`, and a read or write step carries every message occurrence of
  its payload. A message occurrence is a step occurrence, a message `μ`, and a copy index
  `n < count μ v` of the step's payload `v`. So one read may take in several requests, and one
  write may carry several answers; each is an occurrence of its own.
-/
import Entelia.Core.Contract.Trace

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {Msg : Type} [DecidableEq Msg]

/-! ## The protocol -/

/-- C3.4: the outcome of an answer: the endpoints `N` it reports, or a refusal. -/
inductive Out (E : Type) where
  | ok (N : List (Ref E))
  | refused

/-- C3.4, C3.5, C6.1: what a protocol fixes once for every program that interoperates
    through it, on single messages: the answer function `ans(v) = (m, out)`, the class
    `Stop`, and the environment message `env(d)`. Their encodings are the protocol's. -/
structure Protocol (E Msg : Type) where
  ans : Msg → Option (Msg × Out E)
  stop : Msg → Prop
  env : Msg → Option (Ref E)

/-- C3.5: the protocol gives `Stop` no other meaning of its own: a `Stop` message is neither
    an answer nor an environment message. -/
def Protocol.StopOnly (π : Protocol E Msg) : Prop :=
  ∀ v, π.stop v → π.ans v = none ∧ π.env v = none

/-- C3.5 (X2) for a role: the messages the role interprets (`cls`, for example its requests)
    contain no `Stop` message. Acting on `Stop` is the receiver's policy; there is no
    obligation and no required ending state. -/
def X2 (π : Protocol E Msg) (cls : Msg → Prop) : Prop := ∀ v, π.stop v → ¬ cls v

/-! ## Message occurrences (G5) -/

/-- A message occurrence: copy `n` of message `msg` in the payload of the step at `o`. -/
structure MOcc (Msg : Type) where
  o : Occ
  msg : Msg
  n : Nat

/-- A read occurrence through `cb`: the step at `mo.o` reads through `cb` a payload with more
    than `mo.n` copies of `mo.msg`. -/
def ReadOcc (h : List (LCommit E (Msgs Msg))) (mo : MOcc Msg) (cb : Ref E) : Prop :=
  ∃ u v, stepAt h mo.o = some (.read cb u v) ∧ mo.n < Msgs.count mo.msg v

/-- A write occurrence through `p`. -/
def WriteOcc (h : List (LCommit E (Msgs Msg))) (mo : MOcc Msg) (p : Ref E) : Prop :=
  ∃ d v, stepAt h mo.o = some (.write p d v) ∧ mo.n < Msgs.count mo.msg v

/-- An answer occurrence through `cb`: a write occurrence of a message `μ` with
    `ans(μ) = (m, out)`. -/
def AnsOcc (π : Protocol E Msg) (h : List (LCommit E (Msgs Msg))) (mo : MOcc Msg) (cb : Ref E)
    (m : Msg) (out : Out E) : Prop :=
  WriteOcc h mo cb ∧ π.ans mo.msg = some (m, out)

/-- A role's acceptance policy: request `m`, read through `cb`, on the view at the read. -/
abbrev Policy (E Msg : Type) := LView E (Msgs Msg) → Ref E → Msg → Prop

/-- A role's effects: `ResultOf(m, c, N, S)`, with `cb = c̄` the responder's end: the steps
    `S` (indices) of a commit with view `Λ` and steps `lw` execute request `m` received
    through `cb` and produce the endpoints `N`. What the steps are is the role's (R, P); X1
    only associates them with answers. -/
abbrev Effects (E Msg : Type) :=
  Msg → Ref E → List (Ref E) → LView E (Msgs Msg) → List (LStep E (Msgs Msg)) → List Nat → Prop

/-- A property of a role's effects, not of X1: every reported endpoint is transferred over
    `cb` by a step of `S`. The effects of R (lookup) and P (handover) have it. -/
def Effects.Transfers (RO : Effects E Msg) : Prop :=
  ∀ m cb N Λ lw S, RO m cb N Λ lw S → ∀ g ∈ N, ∃ j ∈ S, lw[j]? = some (LStep.xfer g cb)

/-! ## X1 -/

/-- A channel operation: a step that creates an executor or a channel, or moves or removes an
    endpoint. One such step is one semantic object (a child, a new channel, a delivered
    endpoint), so two answers cannot both claim it (counterexample #2). Data steps (`comp`,
    `read`, `write`) are not: one computation may apply several requests at once. -/
def ChanOp : LStep E C → Prop
  | .spawn .. | .dup .. | .xfer .. | .close .. => True
  | _ => False

/-- C3.4: the assignment of X1 on a history `h`: `asg` sends an answer occurrence to the read
    occurrence of its request; `eff` gives an ok-answer its commit and step set. -/
structure X1Asg (π : Protocol E Msg) (Acc : Policy E Msg) (RO : Effects E Msg)
    (h : List (LCommit E (Msgs Msg))) where
  asg : MOcc Msg → MOcc Msg
  eff : MOcc Msg → Nat × List Nat
  read : ∀ mo cb m out, AnsOcc π h mo cb m out →
    ReadOcc h (asg mo) cb ∧ (asg mo).msg = m ∧ (asg mo).o.1 ≤ mo.o.1
  ok : ∀ mo cb m N, AnsOcc π h mo cb m (.ok N) →
    (∃ Λ, viewAt h (asg mo).o = some Λ ∧ Acc Λ cb m) ∧
    (asg mo).o.1 ≤ (eff mo).1 ∧ (eff mo).1 ≤ mo.o.1 ∧
    ∃ c, h[(eff mo).1]? = some c ∧ RO m cb N c.view c.steps (eff mo).2
  inj : ∀ mo mo' cb cb' m m' out out', AnsOcc π h mo cb m out → AnsOcc π h mo' cb' m' out' →
    mo ≠ mo' → asg mo ≠ asg mo'
  disj : ∀ mo mo' cb cb' m m' N N', AnsOcc π h mo cb m (.ok N) →
    AnsOcc π h mo' cb' m' (.ok N') → mo ≠ mo' → (eff mo).1 = (eff mo').1 →
    ∀ c, h[(eff mo).1]? = some c → ∀ (i : Nat), ∀ t, c.steps[i]? = some t → ChanOp t →
      i ∈ (eff mo).2 → i ∉ (eff mo').2

/-- C3.4 (X1): the executor contract on the responder's retained history. -/
def X1 (π : Protocol E Msg) (Acc : Policy E Msg) (RO : Effects E Msg)
    (h : List (LCommit E (Msgs Msg))) : Prop :=
  Nonempty (X1Asg π Acc RO h)

/-- X1 constrains only answers: a history with no answer occurrence conforms, whatever else
    it contains (operation scope). -/
theorem x1_of_noAnswer {π : Protocol E Msg} {Acc : Policy E Msg} {RO : Effects E Msg}
    {h : List (LCommit E (Msgs Msg))} (hn : ∀ mo cb m out, ¬ AnsOcc π h mo cb m out) :
    X1 π Acc RO h :=
  ⟨⟨id, fun _ => (0, []), fun mo cb m out ha => absurd ha (hn mo cb m out),
    fun mo cb m _N ha => absurd ha (hn mo cb m _),
    fun mo _ cb _ m _ out _ ha => absurd ha (hn mo cb m out),
    fun mo _ cb _ m _ _N _ ha => absurd ha (hn mo cb m _)⟩⟩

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
