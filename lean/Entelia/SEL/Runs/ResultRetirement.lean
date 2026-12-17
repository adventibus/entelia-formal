/-
  Entelia-SEL — run: the task result of a retired key (`spec/sel.md`: the User Executor contract's key
  retention clause, egress)

  A User executor with one key, as in `Runs/IngressRetirement.lean`, that also records the task's
  result. Its data holds a `done` token while the entry is `dispatched`, a `result` token while the
  result is recorded, and a `retire` token once the key is retired.
  - Commit 0 admits the input and dispatches it through `p`.
  - Commit 1 reads the reply through `p` and records the result.
  - Commit 2 records the principal's acknowledgement, which retires the key: the entry and the
    result are removed.
  The three commits satisfy the User Executor contract (`contract`) and `ResultsGrounded`
  (`results_grounded`), with the result removed. A fourth commit that reads a duplicate of the reply and
  records the result again violates `ResultsGrounded` (`late_result_refused`).
-/

import Entelia.SEL.Session
import Entelia.SEL.Proofs.IngressRecord

namespace Entelia.SEL.Runs.ResultRetirement

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core Entelia.SEL

/-- The messages: the dispatch, its reply, and the tokens of the data. -/
inductive UMsg where
  | dispatch
  | reply
  | done
  | result
  | retire
  deriving DecidableEq

abbrev D := MessageMultiset UMsg

abbrev tok (μ : UMsg) : D := MessageMultiset.single μ

/-- The end the dispatch is written and the reply read through. -/
def p : Endpoint Nat := ⟨0, .neg⟩

/-- The User executor: every credential verifies and is allowed, the principal and the route are
    fixed; the entry is `dispatched` while the data holds `done`; the key is retired, by the
    recorded acknowledgement, while it holds `retire`. -/
def U : UserExecutor Nat UMsg Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  authorization := ⟨fun _ => some ((), ()), fun _ _ _ => True⟩
  cred _ := ()
  dec _ := ()
  action _ := ()
  target _ := ()
  principal _ := some ()
  delegations _ _ _ := False
  delegate _ _ := ()
  record d _ := if 0 < MessageMultiset.count UMsg.done d then some (.dispatched () ()) else none
  retired d _ := 0 < MessageMultiset.count UMsg.retire d
  acknowledged d _ := 0 < MessageMultiset.count UMsg.retire d
  acknowledges _ _ := True
  route _ _ _ := True
  lookups _ _ := none
  binding _ := none
  dispatch μ := if μ = .dispatch then some ((), ()) else none

/-- The task results: recorded while the data holds `result`; `reply` answers the dispatch. -/
def R : UserExecutor.TaskResults UMsg Unit Unit where
  result d _ := if 0 < MessageMultiset.count UMsg.result d then some () else none
  reply μ := if μ = .reply then some ((), ()) else none

/-! ## The history -/

def dataDone : D := tok .done
def dataResult : D := tok .done + tok .result
def dataRetired : D := tok .retire
def dataLate : D := tok .retire + tok .result

/-- A view with data `d` that owns `p` and holds the payload `v` there. -/
def view (d v : D) : LocalView Nat D := ⟨d, fun q => q = p, fun q => if q = p then v else 0⟩

def c0 : CommittedExecution Nat D := ⟨0, 0, view 0 0, [.write p dataDone (tok .dispatch)]⟩
def c1 : CommittedExecution Nat D := ⟨1, 1, view dataDone (tok .reply), [.read p 0 (tok .reply), .compute dataResult]⟩
def c2 : CommittedExecution Nat D := ⟨2, 2, view dataResult 0, [.compute dataRetired]⟩

/-- A commit that reads a duplicate of the reply and records the result of the retired key. -/
def c3 : CommittedExecution Nat D := ⟨3, 3, view dataRetired (tok .reply), [.read p 0 (tok .reply), .compute dataLate]⟩

def h : List (CommittedExecution Nat D) := [c0, c1, c2]

theorem mem_h {cm : CommittedExecution Nat D} (hm : cm ∈ h) : cm = c0 ∨ cm = c1 ∨ cm = c2 := by
  simpa [h] using hm

/-- The data at the end of each commit. -/
theorem final0 {Λ' : LocalView Nat D} (hf : commitFinalView c0 = some Λ') : Λ'.data = dataDone := by cases hf; rfl
theorem final1 {Λ' : LocalView Nat D} (hf : commitFinalView c1 = some Λ') : Λ'.data = dataResult := by cases hf; rfl
theorem final2 {Λ' : LocalView Nat D} (hf : commitFinalView c2 = some Λ') : Λ'.data = dataRetired := by cases hf; rfl
theorem final3 {Λ' : LocalView Nat D} (hf : commitFinalView c3 = some Λ') : Λ'.data = dataLate := by cases hf; rfl

theorem linked : Linked (some (0 : D)) h := ⟨rfl, rfl, rfl, trivial⟩

/-! What each data records. -/

theorem rec_0 : U.record (0 : D) () = none := by decide
theorem rec_done : U.record dataDone () = some (.dispatched () ()) := rfl
theorem rec_result : U.record dataResult () = some (.dispatched () ()) := rfl
theorem rec_retired : U.record dataRetired () = none := rfl
theorem res_0 : R.result (0 : D) () = none := rfl
theorem res_done : R.result dataDone () = none := rfl
theorem res_result : R.result dataResult () = some () := rfl
theorem res_retired : R.result dataRetired () = none := rfl
theorem res_late : R.result dataLate () = some () := rfl
theorem live_0 : ¬ U.retired (0 : D) () := Nat.lt_irrefl 0
theorem live_done : ¬ U.retired dataDone () := Nat.lt_irrefl 0
theorem live_result : ¬ U.retired dataResult () := Nat.lt_irrefl 0
theorem retired : U.retired dataRetired () := Nat.zero_lt_one
theorem retired_late : U.retired dataLate () := Nat.zero_lt_one

/-- The only dispatch occurrence of commit 0 is its write of `dispatch`, copy 0. -/
theorem dispatch_c0 {κ : Unit} {mo : MessageOccurrence UMsg} {q : Endpoint Nat} {a : Unit}
    (hd : U.DispatchIn c0 κ mo q a) : mo = ⟨(0, 0), .dispatch, 0⟩ := by
  obtain ⟨⟨h0, d, v, hst, hcount⟩, hdisp⟩ := hd
  rcases mo with ⟨⟨k, i⟩, μ, n⟩
  simp only at h0
  subst h0
  match i, hst with
  | 0, hst =>
    cases hst
    cases μ with
    | dispatch =>
      have hn : n = 0 := Nat.lt_one_iff.1 hcount
      subst hn
      rfl
    | _ => exact absurd hcount (Nat.not_lt_zero _)

theorem dispatched_c0 : U.DispatchIn c0 () ⟨(0, 0), .dispatch, 0⟩ p () := ⟨⟨rfl, _, _, rfl, Nat.zero_lt_one⟩, rfl⟩

/-- Commits 1 and 2 write nothing. -/
theorem no_dispatch {cm : CommittedExecution Nat D} (hc : cm = c1 ∨ cm = c2) {κ : Unit} {mo : MessageOccurrence UMsg}
    {q : Endpoint Nat} {a : Unit} : ¬ U.DispatchIn cm κ mo q a := by
  rintro ⟨⟨h0, d, v, hst, -⟩, -⟩
  rcases mo with ⟨⟨k, i⟩, μ, n⟩
  rcases hc with rfl | rfl
  · simp only at h0
    subst h0
    match i, hst with
    | 0, hst => cases hst
    | 1, hst => cases hst
  · simp only at h0
    subst h0
    match i, hst with
    | 0, hst => cases hst

theorem authorized : ∃ u₀, some () = some u₀ ∧
    BoundAuthorized U.authorization U.cred U.dec u₀ (fun _ _ => False) () :=
  ⟨(), rfl, (), (), rfl, trivial, .inl rfl⟩

/-- **The User Executor contract hold** on the history, with the entry removed once its key is retired. -/
theorem contract : U.Contract h where
  monotone := by
    intro cm hm Λ' hf κ
    rcases mem_h hm with rfl | rfl | rfl
    · rw [final0 hf]
      exact ⟨fun _ _ hd => (by cases rec_0.symm.trans hd), fun _ hd => (by cases rec_0.symm.trans hd),
        fun _ _ _ => ⟨live_done, authorized⟩, fun hr => absurd hr live_0, fun hr => absurd hr live_done⟩
    · rw [final1 hf]
      exact ⟨fun _ _ _ => .inl rfl, fun _ hd => (by cases rec_done.symm.trans hd),
        fun hn => (by cases rec_done.symm.trans hn), fun hr => absurd hr live_done, fun hr => absurd hr live_result⟩
    · rw [final2 hf]
      exact ⟨fun _ _ _ => .inr ⟨rec_retired, retired⟩, fun _ hd => (by cases rec_result.symm.trans hd),
        fun hn => (by cases rec_result.symm.trans hn), fun _ => retired,
        fun _ _ => ⟨(), retired, live_result, trivial, authorized⟩⟩
  dispatch := by
    intro cm hm κ
    rcases mem_h hm with rfl | rfl | rfl
    · exact ⟨fun mo q a hd => ⟨(), .inr rec_0, rfl, trivial, ⟨_, rfl, (), rec_done⟩,
          fun mo' q' a' hd' => (dispatch_c0 hd').trans (dispatch_c0 hd).symm⟩,
        fun _ _ _ _ _ _ => ⟨_, p, (), dispatched_c0⟩⟩
    · exact ⟨fun _ _ _ hd => absurd hd (no_dispatch (.inl rfl)), fun _ _ _ _ _ hn => absurd rec_done hn⟩
    · exact ⟨fun _ _ _ hd => absurd hd (no_dispatch (.inr rfl)),
        fun _ _ _ hf hd _ => by rw [final2 hf] at hd; cases rec_retired.symm.trans hd⟩
  principal _ _ _ _ := rfl
  delegation _ _ _ _ _ _ hd := hd.elim
  routes _ _ _ _ _ _ _ hn := (hn trivial).elim

/-- **`ResultsGrounded` holds** on the history: the result recorded by commit 1 is grounded in the
    reply it reads through the end of commit 0's dispatch, and commit 2 removes it with its key. -/
theorem results_grounded : U.ResultsGrounded R h := by
  intro k cm hk Λ' hf κ r
  match k, hk with
  | 0, hk =>
    cases hk
    rw [final0 hf]
    exact ⟨fun hr => (by cases res_0.symm.trans hr), fun hr => (by cases res_done.symm.trans hr)⟩
  | 1, hk =>
    cases hk
    rw [final1 hf]
    exact ⟨fun hr => (by cases res_done.symm.trans hr), fun _ _ =>
      ⟨live_result, p, .reply, ⟨0, _, _, rfl, Nat.zero_lt_one⟩, rfl, 0, Nat.zero_lt_one, c0, _, (), rfl, dispatched_c0⟩⟩
  | 2, hk =>
    cases hk
    rw [final2 hf]
    exact ⟨fun _ => .inr ⟨res_retired, retired⟩, fun hr => (by cases res_retired.symm.trans hr)⟩

/-- Computed: the result is recorded at the end of commit 1 and absent at the end of commit 2,
    where its key is retired. -/
theorem result_retired :
    R.result dataResult () = some () ∧ R.result dataRetired () = none ∧ U.retired dataRetired () :=
  ⟨res_result, res_retired, retired⟩

/-- `visible_result_grounded` on the history: what the principal sees at the end of commit 1 was
    read there as a reply to commit 0's dispatch. -/
theorem visible_grounded {Λ' : LocalView Nat D} (hf : commitFinalView c1 = some Λ') :
    ∃ q μ, ReadsMessage c1 q μ ∧ R.reply μ = some ((), ()) ∧
      ∃ j < 1, ∃ cm' mo a, h[j]? = some cm' ∧ U.DispatchIn cm' () mo q a :=
  U.visible_result_grounded (policy := fun _ _ _ => False) (u := ()) results_grounded (k := 1) rfl hf
    (by rw [final1 hf]; exact ⟨res_result, _, (), rec_result, rfl, .inl rfl⟩)
    (fun hr => (by cases res_done.symm.trans hr))

/-- **A retired key takes no new result.** Adding a commit that reads a duplicate of the reply and
    records the result again violates `ResultsGrounded`. -/
theorem late_result_refused : ¬ U.ResultsGrounded R (h ++ [c3]) := by
  intro hR
  have h3 := (hR 3 c3 rfl _ rfl () ()).2 res_late (fun hr => (by cases res_retired.symm.trans hr))
  exact h3.1 retired_late

end Entelia.SEL.Runs.ResultRetirement
