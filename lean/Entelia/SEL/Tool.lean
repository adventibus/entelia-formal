/-
  Entelia-SEL — Tool (`spec/sel.md`: the Tool contract)

  An executor offering a function supplied by an external implementation, with external
  semantics `𝓕_T ⊆ S_T × Q_T × S_T × R_T` and an effect class (its assumption `H_𝓕T` is about
  the outside world and is not modelled). Its state is `(s, rec)`: `s ∈ S_T` and a record
  `rec : Endpoint × κ ⇀ {intent(q), done(q, r)}`, empty in `Init`. The record is read from the
  executor's data by a decoder, as a Standard Program reads its state.

  The contract, on every commit of the Tool's retained history, with view state `(s, rec)`
  and final state `(s', rec')`:
  * record retention (`RecordMonotone`): while a service end's channel is open its released keys only grow,
    and a key becomes released only in a commit that reads a release of it through `c̄`; a
    `done` entry is kept, or removed once its key is released or the end's channel is closed;
    an `intent` is kept or completed, never removed; a new entry needs a channel no earlier
    commit closed, an unreleased key and a read of `call(κ, q)` through `c̄` in that commit or
    an earlier one;
  * grounded replies (`RepliesGrounded`): keyed grounding of every service end with `RS_T`: the final record
    of the replying commit has `done(q, r)` for `(c̄, κ)`;
  * result introduction (`ResultIntroduced`): a commit makes `rec(c̄, κ)` a `done(q, r)` that was not `done`
    in its view only with `(s, q, s', r) ∈ 𝓕_T`, and for the non-repeatable class only from
    `intent(q)`;
  * justified uncertainty (`UncertainJustified`): `reply(κ, uncertain)` through `c̄` only if the view's
    record has `intent(q)` for `(c̄, κ)`.
  The released keys are read from the data by a second decoder (`released`); a Tool that honours
  no release has none, and record retention then keeps every entry of an end whose channel is open.
  The states exist (`StatesDecode`): every commit's view data decodes to a Tool state, and so
  does its final data unless the commit ends the executor; the Tool contract are stated on these states.

  `H_NR` (when a Worker invokes a non-repeatable implementation) is a hypothesis about Workers
  outside the model, like VerifiedAuth, and has no definition here.
-/

import Entelia.SEL.Call

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace Tool

/-- The Tool contract: the effect classes. Only the non-repeatable class changes the contract (result
introduction). -/
inductive EffectClass where
  | readOnly
  | idempotent
  | deduplicated
  | nonRepeatable
  deriving DecidableEq

/-- The Tool contract: a record entry: an intent for request `q`, or its result `r`. -/
inductive Entry (Req Res : Type) where
  | intent (q : Req)
  | done (q : Req) (r : Res)

/-- The request of an entry. -/
def Entry.request {Req Res : Type} : Entry Req Res → Req
  | .intent q => q
  | .done q _ => q

/-- The Tool contract: the Tool state `(s, rec)`. -/
structure State (S E Key Req Res : Type) where
  state : S
  record : Endpoint E → Key → Option (Entry Req Res)

end Tool

/-- The Tool contract: a Tool: its external semantics `𝓕_T`, its effect class, the decoder of its state
    from data, the call protocol and its acceptance policy, the release messages it reads and
    the decoder of its released keys `released(d, c̄, κ)`. -/
structure Tool (E Msg S Key Req Res : Type) where
  F : S → Req → S → Res → Prop
  effectClass : Tool.EffectClass
  decode : MessageMultiset Msg → Option (Tool.State S E Key Req Res)
  protocol : Call.Protocol Msg Key Req Res
  accepts : Call.AcceptancePolicy E Msg Req
  releases : Call.Release Msg Key
  released : MessageMultiset Msg → Endpoint E → Key → Prop

namespace Tool

variable {S Key Req Res : Type} (T : Tool E Msg S Key Req Res)

/-- The Tool state of a commit's view. -/
def viewState (cm : CommittedExecution E C) : Option (State S E Key Req Res) := T.decode cm.view.data

/-- The Tool state at the end of a commit (`none` if the commit ends the executor). -/
def finalState (cm : CommittedExecution E C) : Option (State S E Key Req Res) :=
  (commitFinalView cm).bind fun Λ => T.decode Λ.data

/-- The record is empty: `Init`. -/
def RecordEmpty (st : State S E Key Req Res) : Prop := ∀ cb κ, st.record cb κ = none

/-- Every commit's view decodes to a Tool state, and so does its final data unless the
    commit ends the executor. -/
def StatesDecode (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, (∃ st, T.viewState cm = some st) ∧
    ∀ Λ', commitFinalView cm = some Λ' → ∃ st', T.decode Λ'.data = some st'

/-- The key `κ` is released for `c̄` at the end of a commit (never, if the commit ends the
    executor). -/
def FinalReleased (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) : Prop :=
  ∃ Λ, commitFinalView cm = some Λ ∧ T.released Λ.data cb κ

/-- The commit closes the channel of `c̄`: one of its local steps is `close` of that channel's
    name, and no earlier step of the commit allocates that name (`spawn` or `duplicate`). Up to
    its allocation in the commit, a local name is the actual channel's name (realization: the
    realization renames a local name only from its allocation on), so the commit closes `c̄`'s
    actual channel (`close_realized_actual`). -/
def ClosesChannel (cm : CommittedExecution E C) (cb : Endpoint E) : Prop :=
  ∃ (i : Nat), cm.steps[i]? = some (LocalStep.close cb.channel) ∧
    ∀ (j : Nat), j < i → (∀ v σ, cm.steps[j]? ≠ some (LocalStep.spawn v cb.channel σ)) ∧
      ∀ q σ, cm.steps[j]? ≠ some (LocalStep.duplicate q cb.channel σ)

theorem ClosesChannel.mem {cm : CommittedExecution E C} {cb : Endpoint E} (h : ClosesChannel cm cb) :
    LocalStep.close cb.channel ∈ cm.steps :=
  let ⟨_, hi, _⟩ := h
  List.mem_of_getElem? hi

/-- `c̄`'s channel is closed by commit `k` of the history or by an earlier one. -/
def ClosedBy (h : List (CommittedExecution E C)) (k : Nat) (cb : Endpoint E) : Prop :=
  ∃ (i : Nat), ∃ ci, i ≤ k ∧ h[i]? = some ci ∧ ClosesChannel ci cb

/-- The Tool contract's record retention clause: the record. The released keys of `c̄` only grow while its
    channel is open, and `κ` becomes released only in a commit that reads a release of `κ` through `c̄`. A
    `done` entry is kept unchanged, or removed once its key is released or once `c̄`'s channel is closed (by
    this commit or an earlier one of the history), which may also drop the released keys of `c̄`; an
    `intent(q)` is kept or becomes `done(q, r)` for the same `q`, and is never removed; a new entry for
    `(c̄, κ)` with request `q` needs that no earlier commit of the history closed `c̄`'s channel, `κ`
    unreleased in the view and at the end, and a read of `call(κ, q)` through `c̄` in that commit or an
    earlier one of the history. -/
def RecordMonotone (h : List (CommittedExecution E C)) : Prop :=
  ∀ (k : Nat) cm st st', h[k]? = some cm → T.viewState cm = some st → T.finalState cm = some st' →
    ∀ cb κ,
      (T.released cm.view.data cb κ → T.FinalReleased cm cb κ ∨ ClosedBy h k cb) ∧
      (T.FinalReleased cm cb κ → T.released cm.view.data cb κ ∨
        ∃ ro, ReadOccurrence h ro cb ∧ T.releases ro.message κ ∧ ro.step.1 = k) ∧
      (∀ q r, st.record cb κ = some (.done q r) →
        st'.record cb κ = some (.done q r) ∨
          (st'.record cb κ = none ∧ (T.FinalReleased cm cb κ ∨ ClosedBy h k cb))) ∧
      (∀ q, st.record cb κ = some (.intent q) →
        st'.record cb κ = some (.intent q) ∨ ∃ r, st'.record cb κ = some (.done q r)) ∧
      (st.record cb κ = none → ∀ e, st'.record cb κ = some e →
        (∀ (i : Nat) ci, i < k → h[i]? = some ci → ¬ ClosesChannel ci cb) ∧
        ¬ T.released cm.view.data cb κ ∧ ¬ T.FinalReleased cm cb κ ∧
        ∃ ro, ReadOccurrence h ro cb ∧ T.protocol.call ro.message = some (κ, e.request) ∧ ro.step.1 ≤ k)

/-- Record retention for a Tool that never releases and never closes a channel: it is the law that keeps every
    entry. -/
theorem recordMonotone_of_unreleased (hn : ∀ d cb κ, ¬ T.released d cb κ) (h : List (CommittedExecution E C))
    (hnc : ∀ (i : Nat) ci cb, h[i]? = some ci → ¬ ClosesChannel ci cb)
    (hkeep : ∀ (k : Nat) cm st st', h[k]? = some cm → T.viewState cm = some st →
      T.finalState cm = some st' → ∀ cb κ,
        (∀ q r, st.record cb κ = some (.done q r) → st'.record cb κ = some (.done q r)) ∧
        (∀ q, st.record cb κ = some (.intent q) →
          st'.record cb κ = some (.intent q) ∨ ∃ r, st'.record cb κ = some (.done q r)) ∧
        (st.record cb κ = none → ∀ e, st'.record cb κ = some e →
          ∃ ro, ReadOccurrence h ro cb ∧ T.protocol.call ro.message = some (κ, e.request) ∧ ro.step.1 ≤ k)) :
    T.RecordMonotone h := by
  intro k cm st st' hk hv hf cb κ
  obtain ⟨hd, hi, hc⟩ := hkeep k cm st st' hk hv hf cb κ
  have hnf : ¬ T.FinalReleased cm cb κ := fun ⟨_, _, hr⟩ => hn _ _ _ hr
  exact ⟨fun hr => absurd hr (hn _ _ _), fun hr => absurd hr hnf, fun q r hq => .inl (hd q r hq), hi,
    fun h0 e he => ⟨fun i ci _ hi => hnc i ci cb hi, hn _ _ _, hnf, hc h0 e he⟩⟩

/-- The Tool contract `RS_T(κ, q, r, cm)` for the service end `c̄`: the final record of `cm` has
    `done(q, r)` for `(c̄, κ)`. -/
def RecordedResult (cb : Endpoint E) : Call.ResultRelation E Msg Key Req Res :=
  fun κ q r cm => ∃ st', T.finalState cm = some st' ∧ st'.record cb κ = some (.done q r)

/-- The Tool contract's grounded replies clause: every service end's ok-replies are grounded, with the
    recorded result. A reply may be repeated in a later commit, always with the recorded `r`. -/
def RepliesGrounded (h : List (CommittedExecution E C)) : Prop :=
  ∀ cb, KeyedGrounded T.protocol cb T.accepts (T.RecordedResult cb) h

/-- The Tool contract's result introduction clause: a commit makes `rec(c̄, κ)` a `done(q, r)` that was not
    `done` in its view only if `(s, q, s', r) ∈ 𝓕_T` for its state change and, for the non-repeatable class,
    `rec(c̄, κ) = intent(q)` in its view. -/
def ResultIntroduced (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', T.viewState cm = some st → T.finalState cm = some st' →
    ∀ cb κ q r, st'.record cb κ = some (.done q r) → (∀ q' r', st.record cb κ ≠ some (.done q' r')) →
      T.F st.state q st'.state r ∧
        (T.effectClass = .nonRepeatable → st.record cb κ = some (.intent q))

/-- The Tool contract's justified uncertainty clause: `reply(κ, uncertain)` through `c̄` only if the view's
    record has an intent for `(c̄, κ)`. -/
def UncertainJustified (h : List (CommittedExecution E C)) : Prop :=
  ∀ mo cb κ, WriteOccurrence h mo cb → T.protocol.reply mo.message = some (κ, .uncertain) →
    ∃ cm st q, h[mo.step.1]? = some cm ∧ T.viewState cm = some st ∧ st.record cb κ = some (.intent q)

/-- The Tool contract. -/
structure Contract (h : List (CommittedExecution E C)) : Prop where
  decode : T.StatesDecode h
  monotone : T.RecordMonotone h
  grounded : T.RepliesGrounded h
  introduced : T.ResultIntroduced h
  uncertain : T.UncertainJustified h

end Tool

end Entelia.SEL
