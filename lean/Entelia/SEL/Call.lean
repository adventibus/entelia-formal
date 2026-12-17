/-
  Entelia-SEL — The call protocol and keyed grounding (`spec/sel.md`: the call protocol)

  One shared pair of message classes, fixed once by the protocol (like Core's `Stop`): `call(κ, q)`,
  written through the caller's end `c`, and `reply(κ, out)`, written through the service's end `c̄`,
  with `out ∈ {ok(r), uncertain}`. A caller may also write a release of a key it no longer needs an
  answer for (`Release`); what a service does with it is its own contract (for a Tool, record
  retention). The protocol is given, as Core's `Protocol`, by decoders of single messages; their
  encodings are the protocol's.

  Core's answer function is stateless and its outcome carries endpoints; a reply carrying a key and
  a result determines its call only relative to a history. SEL therefore defines the association
  itself, relative to the retained history of the service end (`KeyedGrounded`), and does not
  instantiate Core's `ans`. Occurrences are message occurrences (`MessageOccurrence`, message
  provenance).
-/

import Entelia.SEL.Authorization

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace Call

/-- The call protocol: the outcome a reply carries. -/
inductive Outcome (Res : Type) where
  | ok (r : Res)
  | uncertain

/-- The call protocol on single messages: `call μ = some (κ, q)` when `μ` is `call(κ, q)`, and
    `reply μ = some (κ, out)` when `μ` is `reply(κ, out)`. -/
structure Protocol (Msg Key Req Res : Type) where
  call : Msg → Option (Key × Req)
  reply : Msg → Option (Key × Outcome Res)

/-- The call protocol: release messages. `releases μ κ` holds when `μ`, written by the caller
    through `c`, releases the key `κ`: the caller no longer needs an answer for it. A message may
    release one key, or every key below a bound when keys are ordered; the protocol fixes which. -/
abbrev Release (Msg Key : Type) := Msg → Key → Prop

/-- The call protocol: a service's acceptance policy `Acc(Λ, c̄, q)`: request `q`, read through
    `c̄`, on the view at the read. -/
abbrev AcceptancePolicy (E Msg Req : Type) := LocalView E (MessageMultiset Msg) → Endpoint E → Req → Prop

/-- The call protocol: a result relation `RS(κ, q, r, cm)` on a key, a request, a result and the
    committed execution that writes the reply. -/
abbrev ResultRelation (E Msg Key Req Res : Type) :=
  Key → Req → Res → CommittedExecution E (MessageMultiset Msg) → Prop

end Call

variable {Key Req Res : Type}

/-- The call protocol: keyed grounding of the service end `c̄` in a retained history `h`. Every
    write occurrence of `reply(κ, ok(r))` through `c̄`, in commit `h_k`, is grounded in a read
    occurrence of some `call(κ, q)` through `c̄` in a commit `h_k'` with `k' ≤ k`, accepted by `Acc`
    on the view at that read, with `RS(κ, q, r, h_k)`.

    Only ok-replies are constrained, as in policy-conforming answers; `uncertain` is constrained by
    the Tool's justified uncertainty. Nothing says which caller wrote the call; that is call
    correspondence, over the journal. -/
def KeyedGrounded (P : Call.Protocol Msg Key Req Res) (cb : Endpoint E) (Acc : Call.AcceptancePolicy E Msg Req)
    (RS : Call.ResultRelation E Msg Key Req Res) (h : List (CommittedExecution E C)) : Prop :=
  ∀ mo κ r, WriteOccurrence h mo cb → P.reply mo.message = some (κ, .ok r) →
    ∃ ro q, ReadOccurrence h ro cb ∧ P.call ro.message = some (κ, q) ∧ ro.step.1 ≤ mo.step.1 ∧
      (∃ Λ, viewAt h ro.step = some Λ ∧ Acc Λ cb q) ∧
      ∃ cm, h[mo.step.1]? = some cm ∧ RS κ q r cm

/-- Keyed grounding constrains only ok-replies: a history with none through `c̄` conforms,
    whatever else it contains. -/
theorem keyedGrounded_of_no_reply {P : Call.Protocol Msg Key Req Res} {cb : Endpoint E}
    {Acc : Call.AcceptancePolicy E Msg Req} {RS : Call.ResultRelation E Msg Key Req Res}
    {h : List (CommittedExecution E C)}
    (hn : ∀ mo κ r, WriteOccurrence h mo cb → P.reply mo.message ≠ some (κ, .ok r)) :
    KeyedGrounded P cb Acc RS h :=
  fun mo κ r hw hr => absurd hr (hn mo κ r hw)

end Entelia.SEL
