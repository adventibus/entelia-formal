/-
  Entelia-SEL — run: releasing a Tool result (`spec/sel.md`: the call protocol, the Tool contract's record
  retention clause, Tool record correctness item 6)

  A Tool with one service end `c̄ = 0⁺` and one key. Its data holds a `done` token while the
  result is recorded and a `release` token once the key is released.
  - Commit 0 reads `call` through `c̄` and records `done`.
  - Commit 1 reads `release` through `c̄`: the key becomes released and the `done` entry is
    removed.
  The two commits satisfy the Tool contract, with the entry removed. A third commit that
  reads `call` again and records `done` for the released key violates record retention: a released key takes
  no new invocation.
-/

import Entelia.SEL.Proofs.ToolRecord

namespace Entelia.SEL.Runs.ToolRelease

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core Entelia.SEL

/-- The messages: a call, a release, and the token that records a result in the data. -/
inductive RMsg where
  | call
  | release
  | done
  deriving DecidableEq

abbrev D := MessageMultiset RMsg

/-- The service end. -/
def cb : Endpoint Nat := ⟨0, .pos⟩

/-- The record read from data `d`: `done` for `(c̄, ·)` while `d` holds a `done` token. -/
def recOf (d : D) (p : Endpoint Nat) (_ : Unit) : Option (Tool.Entry Unit Unit) :=
  if p = cb ∧ 0 < MessageMultiset.count RMsg.done d then some (.done () ()) else none

/-- The Tool: any result is in `𝓕_T`; the record is `recOf`; the key is released while the data
    holds a `release` token. -/
def T : Tool Nat RMsg Unit Unit Unit Unit where
  F := fun _ _ _ _ => True
  effectClass := .readOnly
  decode d := some ⟨(), recOf d⟩
  protocol := ⟨fun μ => if μ = .call then some ((), ()) else none, fun _ => none⟩
  accepts := fun _ _ _ => True
  releases := fun μ _ => μ = .release
  released := fun d p _ => p = cb ∧ 0 < MessageMultiset.count RMsg.release d

theorem count_done_zero : MessageMultiset.count RMsg.done (0 : D) = 0 := rfl
theorem count_release_zero : MessageMultiset.count RMsg.release (0 : D) = 0 := rfl
theorem count_done_done : MessageMultiset.count RMsg.done (MessageMultiset.single RMsg.done) = 1 := rfl
theorem count_release_done : MessageMultiset.count RMsg.release (MessageMultiset.single RMsg.done) = 0 := rfl
theorem count_done_release : MessageMultiset.count RMsg.done (MessageMultiset.single RMsg.release) = 0 := rfl
theorem count_release_release : MessageMultiset.count RMsg.release (MessageMultiset.single RMsg.release) = 1 := rfl
theorem count_call_call : MessageMultiset.count RMsg.call (MessageMultiset.single RMsg.call) = 1 := rfl

theorem recOf_other {d : D} {p : Endpoint Nat} (hp : p ≠ cb) (κ : Unit) : recOf d p κ = none := by
  simp [recOf, hp]

theorem recOf_none {d : D} (hd : MessageMultiset.count RMsg.done d = 0) (p : Endpoint Nat) (κ : Unit) :
    recOf d p κ = none := by
  simp [recOf, hd]

theorem recOf_done {d : D} (hd : MessageMultiset.count RMsg.done d = 1) (κ : Unit) :
    recOf d cb κ = some (.done () ()) := by
  simp [recOf, hd]

/-- The initial view: empty data, the service end owned. -/
def Λ0 : LocalView Nat D := ⟨0, fun p => p = cb, fun _ => 0⟩

/-- Commit 0: read `call`, record `done`. -/
def c0 : CommittedExecution Nat D :=
  ⟨0, 0, Λ0, [.read cb 0 (MessageMultiset.single .call), .compute (MessageMultiset.single .done)]⟩

def Λ1 : LocalView Nat D :=
  ⟨MessageMultiset.single .done, fun p => p = cb, setAt (fun _ => 0) cb 0⟩

/-- Commit 1: read `release`, keep only the release token: the entry is removed. -/
def c1 : CommittedExecution Nat D :=
  ⟨1, 1, Λ1, [.read cb 0 (MessageMultiset.single .release), .compute (MessageMultiset.single .release)]⟩

def Λ2 : LocalView Nat D :=
  ⟨MessageMultiset.single .release, fun p => p = cb, setAt (setAt (fun _ => 0) cb 0) cb 0⟩

/-- A third commit that reads `call` again and records `done` for the released key. -/
def c2 : CommittedExecution Nat D :=
  ⟨2, 2, Λ2, [.read cb 0 (MessageMultiset.single .call),
    .compute (MessageMultiset.single .release + MessageMultiset.single .done)]⟩

def h : List (CommittedExecution Nat D) := [c0, c1]

theorem final0 : commitFinalView c0 = some Λ1 := rfl
theorem final1 : commitFinalView c1 = some Λ2 := rfl

theorem linked : Linked (some (0 : D)) h := ⟨rfl, rfl, trivial⟩

theorem initial_empty : ∃ st0, T.decode 0 = some st0 ∧ Tool.RecordEmpty st0 :=
  ⟨_, rfl, fun p κ => recOf_none count_done_zero p κ⟩

/-- No step of the history writes. -/
theorem no_write (mo : MessageOccurrence RMsg) (p : Endpoint Nat) : ¬ WriteOccurrence h mo p := by
  rintro ⟨d, v, hst, -⟩
  rcases mo with ⟨⟨k, i⟩, _, _⟩
  match k, i with
  | 0, 0 => cases hst
  | 0, 1 => cases hst
  | 0, n + 2 => cases hst
  | 1, 0 => cases hst
  | 1, 1 => cases hst
  | 1, n + 2 => cases hst
  | n + 2, _ => cases hst

/-- The read of `call` in commit 0. -/
theorem read_call : ReadOccurrence h ⟨(0, 0), .call, 0⟩ cb := ⟨0, _, rfl, by decide⟩

/-- The read of `release` in commit 1. -/
theorem read_release : ReadOccurrence h ⟨(1, 0), .release, 0⟩ cb := ⟨0, _, rfl, by decide⟩

/-- **The Tool contract holds**, with the `done` entry removed once its key is released. -/
theorem contract : T.Contract h where
  decode cm hm := by
    refine ⟨⟨_, rfl⟩, fun Λ' _ => ⟨_, rfl⟩⟩
  monotone := by
    intro k cm st st' hk hv hf p κ
    match k, hk with
    | 0, hk =>
      cases hk; cases hv; cases hf
      have hv0 : recOf (0 : D) p κ = none := recOf_none count_done_zero p κ
      have hnr : ¬ T.FinalReleased c0 p κ := fun ⟨_, hΛ, hr⟩ => by
        cases hΛ; exact Nat.lt_irrefl 0 hr.2
      refine ⟨fun hr => absurd hr.2 (Nat.lt_irrefl 0), fun hr => absurd hr hnr, fun _ _ hd => ?_, fun _ hi => ?_, fun _ e he => ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun hr => Nat.lt_irrefl 0 hr.2, hnr, ?_⟩⟩
      · change recOf 0 p κ = _ at hd; rw [hv0] at hd; cases hd
      · change recOf 0 p κ = _ at hi; rw [hv0] at hi; cases hi
      · by_cases hp : p = cb
        · subst hp
          change recOf (MessageMultiset.single RMsg.done) cb κ = some e at he
          rw [recOf_done count_done_done] at he; cases he
          exact ⟨⟨(0, 0), .call, 0⟩, read_call, rfl, Nat.le_refl _⟩
        · change recOf (MessageMultiset.single RMsg.done) p κ = some e at he
          rw [recOf_other hp] at he; cases he
    | 1, hk =>
      cases hk; cases hv; cases hf
      have hv1 : T.released c1.view.data p κ → False := fun hr => Nat.lt_irrefl 0 hr.2
      have hf1 : recOf (MessageMultiset.single RMsg.release) p κ = none := recOf_none count_done_release p κ
      refine ⟨fun hr => (hv1 hr).elim, fun ⟨_, hΛ, hr⟩ => ?_, fun _ _ hd => ?_, fun _ hi => ?_, fun _ e he => ?_⟩
      · cases hΛ
        have hp : p = cb := hr.1
        subst hp
        exact .inr ⟨⟨(1, 0), .release, 0⟩, read_release, rfl, rfl⟩
      · refine .inr ⟨hf1, .inl ?_⟩
        by_cases hp : p = cb
        · subst hp; exact ⟨Λ2, rfl, rfl, Nat.zero_lt_one⟩
        · change recOf (MessageMultiset.single RMsg.done) p κ = _ at hd
          rw [recOf_other hp] at hd; cases hd
      · by_cases hp : p = cb
        · subst hp
          change recOf (MessageMultiset.single RMsg.done) cb κ = _ at hi
          rw [recOf_done count_done_done] at hi; cases hi
        · change recOf (MessageMultiset.single RMsg.done) p κ = _ at hi
          rw [recOf_other hp] at hi; cases hi
      · change recOf (MessageMultiset.single RMsg.release) p κ = some e at he
        rw [hf1] at he; cases he
    | n + 2, hk => cases hk
  grounded p mo κ r hw _ := absurd hw (no_write mo p)
  introduced cm _ _ _ _ _ _ _ _ _ _ _ := ⟨trivial, fun h => by cases h⟩
  uncertain mo p _ hw _ := absurd hw (no_write mo p)

/-- The entry is removed: `done` at the end of commit 0, none at the end of commit 1, where the
    key is released. -/
theorem entry_removed :
    (∃ st, T.finalState c0 = some st ∧ st.record cb () = some (.done () ())) ∧
    (∃ st, T.finalState c1 = some st ∧ st.record cb () = none) ∧ T.FinalReleased c1 cb () :=
  ⟨⟨_, rfl, recOf_done count_done_done ()⟩, ⟨_, rfl, recOf_none count_done_release cb ()⟩,
    Λ2, rfl, rfl, Nat.zero_lt_one⟩

/-- **A released key takes no new invocation.** Adding a commit that reads `call` again and records
    `done` for the released key violates the contract (record retention). -/
theorem rerun_refused : ¬ T.Contract (h ++ [c2]) := by
  intro hc
  have hcount : MessageMultiset.count RMsg.done
      (MessageMultiset.single RMsg.release + MessageMultiset.single RMsg.done) = 1 := by
    rw [MessageMultiset.count_add, count_done_release, count_done_done]
  have hrel : MessageMultiset.count RMsg.release
      (MessageMultiset.single RMsg.release + MessageMultiset.single RMsg.done) = 1 := by
    rw [MessageMultiset.count_add, count_release_release, count_release_done]
  have hm := hc.monotone 2 c2 _ _ rfl rfl rfl cb ()
  exact (hm.2.2.2.2 (recOf_none count_done_release cb ()) _ (recOf_done hcount ())).2.2.1
    ⟨_, rfl, rfl, by rw [hrel]; exact Nat.zero_lt_one⟩

/-- Tool record correctness on the run: its item 6, for the released key. -/
theorem released_never_reintroduced :
    ∀ (j : Nat) cmj e, 1 < j → h[j]? = some cmj → ¬ T.IntroducesEntry cmj cb () e :=
  ((tool_record_correctness T 0 h linked initial_empty contract cb ()).2.2.2.2.2.2.1) 1 c1 rfl entry_removed.2.2

end Entelia.SEL.Runs.ToolRelease
