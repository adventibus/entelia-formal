/-
  Entelia-Core — Contracts: requests, results, Stop, resources (`spec/core.md`: policy-conforming answers to
  resources)

  * policy-conforming answers: policy conformance of request-driven operations. On a role's retained
    history, an ok-answer to a request of the role's own class is grounded in a read of that
    request accepted by the role's policy and in a commit with the role's effects. Only these
    answers are constrained; no assignment, exclusivity, provenance or answer tracking.
  * the stop contract: one protocol-fixed class `Stop`; no role gives it another meaning. No
    obligation.
  * the release of resources: derived; the release lemma is about the step `transfer e e`.

  The contracts constrain only a role's ok-answers to its own requests (operation scope):
  every other step and message of the executor is free, and roles with disjoint request
  classes compose in one executor without constraining each other. They are predicates on a history, never
  premises of a transition.

  Occurrences are message occurrences, as in message provenance (`message_provenance`): payloads are
  multisets in the free payload monoid `MessageMultiset Msg`, and a read or write step carries every message
  occurrence of its payload. A message occurrence is a step occurrence, a message `μ`, and a copy index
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

/-- Policy-conforming answers: the outcome of an answer: the endpoints `N` it reports, or a refusal. -/
inductive Outcome (E : Type) where
  | ok (N : List (Endpoint E))
  | refused

/-- Policy-conforming answers, the stop contract, the initial environment contract: what a protocol fixes
    once for every program that interoperates through it, on single messages: the answer function
    `ans(v) = (m, out)`, the class `Stop`, and the environment message `env(d)`. Their encodings are the
    protocol's. -/
structure Protocol (E Msg : Type) where
  ans : Msg → Option (Msg × Outcome E)
  stop : Msg → Prop
  env : Msg → Option (Endpoint E)

/-- The stop contract: the protocol gives `Stop` no other meaning of its own: a `Stop` message is neither
    an answer nor an environment message. -/
def Protocol.StopDistinct (π : Protocol E Msg) : Prop :=
  ∀ v, π.stop v → π.ans v = none ∧ π.env v = none

/-- The stop contract for a role: the messages the role interprets (`cls`, for example its requests)
    contain no `Stop` message. Acting on `Stop` is the receiver's policy; there is no
    obligation and no required ending state. -/
def StopReserved (π : Protocol E Msg) (cls : Msg → Prop) : Prop := ∀ v, π.stop v → ¬ cls v

/-! ## Message occurrences (message provenance) -/

/-- A message occurrence: copy `n` of message `requestEnc` in the payload of the step at `o`. -/
structure MessageOccurrence (Msg : Type) where
  step : StepOccurrence
  message : Msg
  copy : Nat

/-- A read occurrence through `cb`: the step at `mo.step` reads through `cb` a payload with more
    than `mo.copy` copies of `mo.message`. -/
def ReadOccurrence (h : List (CommittedExecution E (MessageMultiset Msg))) (mo : MessageOccurrence Msg) (cb : Endpoint E) : Prop :=
  ∃ u v, stepAt h mo.step = some (.read cb u v) ∧ mo.copy < MessageMultiset.count mo.message v

/-- A write occurrence through `p`. -/
def WriteOccurrence (h : List (CommittedExecution E (MessageMultiset Msg))) (mo : MessageOccurrence Msg) (p : Endpoint E) : Prop :=
  ∃ d v, stepAt h mo.step = some (.write p d v) ∧ mo.copy < MessageMultiset.count mo.message v

/-- An answer occurrence through `cb`: a write occurrence of a message `μ` with
    `ans(μ) = (m, out)`. -/
def AnswerOccurrence (π : Protocol E Msg) (h : List (CommittedExecution E (MessageMultiset Msg))) (mo : MessageOccurrence Msg) (cb : Endpoint E)
    (m : Msg) (out : Outcome E) : Prop :=
  WriteOccurrence h mo cb ∧ π.ans mo.message = some (m, out)

/-- A role's acceptance policy: request `m`, read through `cb`, on the view at the read. -/
abbrev AcceptancePolicy (E Msg : Type) := LocalView E (MessageMultiset Msg) → Endpoint E → Msg → Prop

/-- A role's effects: `ResultOf(m, c, N, S)`, with `cb = c̄` the responder's end: the steps
    `S` (indices) of a commit with view `Λ` and steps `lw` execute request `m` received
    through `cb` and produce the endpoints `N`. What the steps are is the role's (R, P); policy-conforming
    answers only associates them with answers. -/
abbrev ResultRelation (E Msg : Type) :=
  Msg → Endpoint E → List (Endpoint E) → LocalView E (MessageMultiset Msg) → List (LocalStep E (MessageMultiset Msg)) → List Nat → Prop

/-! ## Policy-conforming answers -/

/-- Policy-conforming answers, policy conformance: on a
    role's retained history, every ok-answer it writes through `cb` to a request `m` of its own
    class `cls` is grounded: some read occurrence of `m` through `cb`, in the same commit or an
    earlier one, was accepted by the role's policy `Acc` on the view at that read, and some
    commit between them (inclusive) contains steps `S` with `RO m cb N`.

    The ok-answer is the role's own declaration, in its own history, that it executed `m`; it
    is what tells a request-driven operation apart from the same steps done for the role's own
    purposes. So internal spawns and channel operations, self-directed work and externally
    initiated provisioning (no answer) are unconstrained, and so is every other message.

    `Acc` is an arbitrary developer-defined policy (resources, names, anything), not an
    authorization scheme: identity, credentials and access control are SEL's.

    Nothing more: no assignment of answers to distinct requests, no exclusive effects (one
    table update may ground two identical `register` answers), no tracking of who wrote the
    request or who reads the answer. The order is by commit index only; inside a commit the
    steps are in any legal order, so the correspondence is semantic, in the committed history,
    not a claim that the read caused the effects. -/
def AnswersGrounded (π : Protocol E Msg) (cls : Msg → Prop) (Acc : AcceptancePolicy E Msg)
    (RO : ResultRelation E Msg) (h : List (CommittedExecution E (MessageMultiset Msg))) : Prop :=
  ∀ mo cb m N, AnswerOccurrence π h mo cb m (.ok N) → cls m →
    ∃ ro, ReadOccurrence h ro cb ∧ ro.message = m ∧ ro.step.1 ≤ mo.step.1 ∧
      (∃ Λ, viewAt h ro.step = some Λ ∧ Acc Λ cb m) ∧
      ∃ (k : Nat), ∃ c S, ro.step.1 ≤ k ∧ k ≤ mo.step.1 ∧ h[k]? = some c ∧
        RO m cb N c.view c.steps S

/-- Policy-conforming answers constrains only ok-answers to the role's requests: a history with none conforms,
    whatever else it contains (operation scope). -/
theorem answers_grounded_of_no_answer {π : Protocol E Msg} {cls : Msg → Prop} {Acc : AcceptancePolicy E Msg}
    {RO : ResultRelation E Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}
    (hn : ∀ mo cb m N, cls m → ¬ AnswerOccurrence π h mo cb m (.ok N)) :
    AnswersGrounded π cls Acc RO h :=
  fun mo cb m N ha hc => absurd ha (hn mo cb m N hc)

/-- Accepted additions shape for every request-driven operation (lookup, provisioning, Create, Register): an
    ok-answer of the role to one of its requests comes from a read of that request through the
    same end, no later, accepted by the role's policy on the view at the read. -/
theorem answer_accepted {π : Protocol E Msg} {cls : Msg → Prop} {Acc : AcceptancePolicy E Msg}
    {RO : ResultRelation E Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}
    (hg : AnswersGrounded π cls Acc RO h) {mo : MessageOccurrence Msg} {cb : Endpoint E} {m : Msg}
    {N : List (Endpoint E)} (ha : AnswerOccurrence π h mo cb m (.ok N)) (hc : cls m) :
    ∃ ro Λ, ReadOccurrence h ro cb ∧ ro.message = m ∧ ro.step.1 ≤ mo.step.1 ∧
      viewAt h ro.step = some Λ ∧ Acc Λ cb m := by
  obtain ⟨ro, hr, hm, hle, ⟨Λ, hv, hacc⟩, -⟩ := hg mo cb m N ha hc
  exact ⟨ro, Λ, hr, hm, hle, hv, hacc⟩

/-! ## The release of resources: the release lemma (about the step) -/

/-- Resources: the step `transfer e e` moves `e` to the owner of `ē`, which already holds the other end
    of that channel, and changes the owner of no other endpoint. It says nothing about the
    other steps of a commit. -/
theorem release_step {ℓ : C → C → Prop} {M : RawState4 U E C} {e : Endpoint E} {b : U}
    (hl : LegalStep ℓ M (.transfer e e b)) :
    ownerOf (apply M (.transfer e e b)) e = ownerOf M e.dual ∧
      ∀ r, r ≠ e → ownerOf (apply M (.transfer e e b)) r = ownerOf M r := by
  obtain ⟨hp, _, _, hb⟩ := hl
  refine ⟨?_, fun r hr => ?_⟩
  · rw [ownerOf_apply_transfer hp, if_pos rfl, ← hb]
    have hd : e.dual.channel ∈ M.1.L := hp
    simp only [ownerOf, dif_pos hd]
    rfl
  · rw [ownerOf_apply_transfer hp, if_neg hr]

end Entelia.Core
