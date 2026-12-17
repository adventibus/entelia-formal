/-
  Entelia-Core — Proofs: run-level corollaries

  Facts along a Core run used by the witnesses' conformance theorems (the provider contract, the registry
  contract): a property of every commit of an executor holds of its retained history at every point of the
  trace; satisfaction throughout a trace from each commit; journal prefixes along a trace with no
  restore; creation data stay in every extension of a journal.
-/

import Entelia.Core.StandardProgram.Proofs.Translation
import Entelia.Core.Contract.Proofs.Linked

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- A property of every commit of `cre` under its right holds of every retained commit, at
    every point of the trace (restores only drop commits). -/
theorem historyFrom_all {E1 Cc : Type} [CommMonoid Cc] {P : LocalView E1 Cc → List (LocalStep E1 Cc) → Prop} {cre : ExecutorIdentity U} :
    ∀ (tr : List (TraceStep Wk X U E1 Cc)) (j : Nat) (h : List (CommittedExecution E1 Cc)),
      (∀ c ∈ h, P c.view c.steps) →
      (∀ st ∈ tr, ∀ a rid n lw r, st.label = .commit cre a rid n lw → st.pre.right cre = some r →
        P r.view lw) →
      ∀ c ∈ historyFrom cre j h tr, P c.view c.steps
  | [], _, _, hh, _ => hh
  | st :: tr, j, h, hh, hc => by
    refine historyFrom_all tr (j + 1) _ ?_ (fun st' hs => hc st' (List.mem_cons_of_mem _ hs))
    unfold historyStep
    split
    · rename_i c a rid n lw hl
      by_cases hce : c = cre
      · subst hce
        rw [if_pos rfl]
        cases hr : st.pre.right c with
        | none => exact hh
        | some r =>
          intro c' hc'
          rcases List.mem_append.1 hc' with hc' | hc'
          · exact hh c' hc'
          · rw [List.mem_singleton] at hc'; subst hc'
            exact hc st List.mem_cons_self a rid n lw r hl hr
      · rw [if_neg hce]; exact hh
    · intro c' hc'; exact hh c' (List.mem_filter.1 hc').1
    · exact hh

/-- Conformance throughout a trace, from conformance of each commit of `cre` under its right. -/
theorem satisfiedThroughout_of_commits {P : LocalView (ChannelName E0 X) (MessageMultiset Msg) → List (LocalStep (ChannelName E0 X) (MessageMultiset Msg)) → Prop}
    {cre : ExecutorIdentity U} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hc : ∀ st ∈ tr, ∀ a rid n lw r, st.label = .commit cre a rid n lw → st.pre.right cre = some r →
      P r.view lw) :
    SatisfiedThroughout (fun h => ∀ c ∈ h, P c.view c.steps) cre tr := fun t _ =>
  historyFrom_all (tr.take t) 0 [] (fun _ h => absurd h List.not_mem_nil)
    (fun st hs => hc st (List.mem_of_mem_take hs))

/-- Along a trace whose transitions only extend the journal (no restore), the journal at an
    earlier point is a prefix of the journal at a later one. -/
theorem stateFrom_journal_prefix {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} :
    ∀ (s : DEMState Wk X U (ChannelName E0 X) (MessageMultiset Msg)) (tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))),
      TraceFrom ℓ M0 s tr → (∀ st ∈ tr, st.pre.k.J <+: st.post.k.J) →
      ∀ t t', t ≤ t' → (stateFrom s tr t).k.J <+: (stateFrom s tr t').k.J
  | _, [], _, _, _, _, _ => List.prefix_refl _
  | s, st :: tr, _, hp, 0, 0, _ => List.prefix_refl _
  | s, st :: tr, ⟨h0, _, htr⟩, hp, 0, t' + 1, _ => by
    have ih := stateFrom_journal_prefix st.post tr htr (fun st' hs => hp st' (List.mem_cons_of_mem _ hs))
      0 t' (Nat.zero_le _)
    show s.k.J <+: (stateFrom st.post tr t').k.J
    rw [← h0]
    exact (hp st List.mem_cons_self).trans (by cases tr <;> exact ih)
  | s, st :: tr, ⟨_, _, htr⟩, hp, t + 1, t' + 1, h =>
    stateFrom_journal_prefix st.post tr htr (fun st' hs => hp st' (List.mem_cons_of_mem _ hs))
      t t' (Nat.le_of_succ_le_succ h)

/-- Creation data read from a journal stays in every extension of it. -/
theorem creData_prefix {E1 Cc : Type} [CommMonoid Cc] {M0 : RawState4 U E1 Cc} {J J' : List (Record U E1 Cc)}
    (hp : J <+: J') {c : ExecutorIdentity U} {d : Cc} (h : creationData M0 J c = some d) : creationData M0 J' c = some d := by
  obtain ⟨L, rfl⟩ := hp
  cases c with
  | initial a => exact h
  | allocated g i n =>
    simp only [creationData] at h ⊢
    cases hj : J[i - 1]? with
    | none => rw [hj] at h; cases h
    | some j =>
      rw [hj] at h
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]
      exact h

end Run

end Entelia.Core
