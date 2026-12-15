/-
  Entelia-SEL — run: retiring an ingress key (`spec/sel.md` SEL7.3 I0, SEL-16)

  A User executor with one key. Its data holds a `done` token while the key's entry is
  `dispatched` and a `retire` token once the key is retired.
  - Commit 0 admits the input and dispatches it: it writes `dispatch` and ends with
    `dispatched`.
  - Commit 1 records the principal's acknowledgement (a `retire` token), which retires the key:
    the entry is removed.
  The two commits satisfy the User executor contract I0–I4, with the entry removed. A third
  commit that admits and dispatches the retired key again violates I0: a retired key admits no
  new input, so its input is never dispatched twice.
-/

import Entelia.SEL.Proofs.IngressRecord

namespace Entelia.SEL.Runs.IngressRetirement

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core Entelia.SEL

/-- The messages: a dispatch, and the tokens that record a dispatched entry and a retired key. -/
inductive UMsg where
  | dispatch
  | done
  | retire
  deriving DecidableEq

abbrev D := MessageMultiset UMsg

/-- The dispatch end. -/
def p : Endpoint Nat := ⟨0, .neg⟩

/-- The ingress record read from data `d`: `dispatched` while `d` holds a `done` token. -/
def recOf (d : D) (_ : Unit) : Option (Ingress.Entry Unit Unit) :=
  if 0 < MessageMultiset.count UMsg.done d then some (.dispatched () ()) else none

/-- The last acknowledgement recorded in data `d`: present while `d` holds a `retire` token. -/
def ackOf (d : D) : Option Unit :=
  if 0 < MessageMultiset.count UMsg.retire d then some () else none

/-- The User executor: every credential verifies and is allowed; the principal is fixed; no
    delegations; the route of the only target is every endpoint (set at creation); the key is
    retired while the data holds a `retire` token, the recorded acknowledgement, which
    acknowledges every key. -/
def U : UserExecutor Nat UMsg Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  authorization := ⟨fun _ => some ((), ()), fun _ _ _ => True⟩
  cred _ := ()
  dec _ := ()
  action _ := ()
  target _ := ()
  principal _ := some ()
  delegations _ _ _ := False
  delegate _ _ := ()
  record := recOf
  retired d _ := 0 < MessageMultiset.count UMsg.retire d
  acknowledgement := ackOf
  acknowledges _ _ := True
  route _ _ _ := True
  lookups _ _ := none
  binding _ := none
  dispatch μ := if μ = .dispatch then some ((), ()) else none

theorem ackOf_none {d : D} (hd : MessageMultiset.count UMsg.retire d = 0) : U.acknowledgement d = none := by
  simp [U, ackOf, hd]

theorem ackOf_some {d : D} (hd : MessageMultiset.count UMsg.retire d = 1) : U.acknowledgement d = some () := by
  simp [U, ackOf, hd]

theorem recOf_none {d : D} (hd : MessageMultiset.count UMsg.done d = 0) (κ : Unit) : U.record d κ = none := by
  simp [U, recOf, hd]

theorem recOf_done {d : D} (hd : MessageMultiset.count UMsg.done d = 1) (κ : Unit) :
    U.record d κ = some (.dispatched () ()) := by
  simp [U, recOf, hd]

/-- The initial view: empty data, the dispatch end owned. -/
def Λ0 : LocalView Nat D := ⟨0, fun q => q = p, fun _ => 0⟩

/-- Commit 0: accept the input and dispatch it. -/
def c0 : CommittedExecution Nat D :=
  ⟨0, 0, Λ0, [.write p (MessageMultiset.single .done) (MessageMultiset.single .dispatch)]⟩

def Λ1 : LocalView Nat D :=
  ⟨MessageMultiset.single .done, fun q => q = p, setAt (fun _ => 0) p.dual (0 + MessageMultiset.single .dispatch)⟩

/-- Commit 1: retire the key; the entry is removed. -/
def c1 : CommittedExecution Nat D := ⟨1, 1, Λ1, [.compute (MessageMultiset.single .retire)]⟩

def Λ2 : LocalView Nat D := { Λ1 with data := MessageMultiset.single .retire }

/-- A third commit that admits and dispatches the retired key again. -/
def c2 : CommittedExecution Nat D :=
  ⟨2, 2, Λ2, [.write p (MessageMultiset.single .retire + MessageMultiset.single .done)
    (MessageMultiset.single .dispatch)]⟩

def h : List (CommittedExecution Nat D) := [c0, c1]

theorem final0 : commitFinalView c0 = some Λ1 := rfl
theorem final1 : commitFinalView c1 = some Λ2 := rfl

theorem linked : Linked (some (0 : D)) h := ⟨rfl, rfl, trivial⟩

theorem initial_empty : U.RecordEmpty (0 : D) := fun κ => recOf_none rfl κ

/-- The only dispatch occurrence of commit 0 is its write of `dispatch`, copy 0. -/
theorem dispatch_c0 {κ : Unit} {mo : MessageOccurrence UMsg} {q : Endpoint Nat} {a : Unit}
    (hd : U.DispatchIn c0 κ mo q a) : mo = ⟨(0, 0), .dispatch, 0⟩ ∧ q = p := by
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
      exact ⟨rfl, rfl⟩
    | done => exact absurd hcount (Nat.not_lt_zero _)
    | retire => exact absurd hcount (Nat.not_lt_zero _)

/-- Commit 1 writes nothing. -/
theorem no_dispatch_c1 {κ : Unit} {mo : MessageOccurrence UMsg} {q : Endpoint Nat} {a : Unit} :
    ¬ U.DispatchIn c1 κ mo q a := by
  rintro ⟨⟨h0, d, v, hst, -⟩, -⟩
  rcases mo with ⟨⟨k, i⟩, μ, n⟩
  simp only at h0
  subst h0
  match i, hst with
  | 0, hst => cases hst

theorem mem_h {cm : CommittedExecution Nat D} (hm : cm ∈ h) : cm = c0 ∨ cm = c1 := by
  simpa [h] using hm

/-- **The User executor contract holds**, with the `dispatched` entry removed once its key is
    retired. -/
theorem contract : U.Contract h where
  monotone := by
    intro cm hm Λ' hf κ
    rcases mem_h hm with rfl | rfl
    · rw [final0] at hf; cases hf
      refine ⟨fun _ _ hd => ?_, fun _ hd => ?_, fun _ e he => ⟨Nat.lt_irrefl 0, (), rfl, (), (), rfl, trivial, .inl rfl⟩,
        fun hr => absurd hr (Nat.lt_irrefl 0), fun hr => absurd hr (Nat.lt_irrefl 0)⟩
      · rw [show U.record c0.view.data κ = none from recOf_none (d := c0.view.data) rfl κ] at hd; cases hd
      · rw [show U.record c0.view.data κ = none from recOf_none (d := c0.view.data) rfl κ] at hd; cases hd
    · rw [final1] at hf; cases hf
      have hfin : U.record Λ2.data κ = none := recOf_none rfl κ
      refine ⟨fun _ _ _ => .inr ⟨hfin, Nat.zero_lt_one⟩, fun _ hd => ?_, fun hn => ?_, fun _ => Nat.zero_lt_one,
        fun _ _ => ⟨(), ackOf_some (d := Λ2.data) rfl, fun he => ?_, trivial, (), rfl, (), (), rfl, trivial, .inl rfl⟩⟩
      · rw [show U.record c1.view.data κ = some (.dispatched () ()) from recOf_done rfl κ] at hd; cases hd
      · rw [show U.record c1.view.data κ = some (.dispatched () ()) from recOf_done rfl κ] at hn; cases hn
      · rw [show U.acknowledgement c1.view.data = none from ackOf_none (d := c1.view.data) rfl] at he; cases he
  dispatch := by
    intro cm hm κ
    rcases mem_h hm with rfl | rfl
    · refine ⟨fun mo q a hd => ?_, fun _ _ _ _ _ _ => ⟨⟨(0, 0), .dispatch, 0⟩, p, (), ⟨⟨rfl, _, _, rfl, Nat.zero_lt_one⟩, rfl⟩⟩⟩
      obtain ⟨rfl, rfl⟩ := dispatch_c0 hd
      have ha : a = () := rfl
      subst ha
      refine ⟨(), .inr (recOf_none rfl κ), rfl, trivial, ⟨Λ1, rfl, (), recOf_done rfl κ⟩, fun mo' q' a' hd' => ?_⟩
      exact (dispatch_c0 hd').1
    · refine ⟨fun mo q a hd => absurd hd no_dispatch_c1, fun Λ' m r hf hd _ => ?_⟩
      rw [final1] at hf; cases hf
      rw [show U.record Λ2.data κ = none from recOf_none rfl κ] at hd; cases hd
  principal _ _ _ _ := rfl
  delegation _ _ _ _ _ _ hd := hd.elim
  routes _ _ _ _ _ _ _ hn := (hn trivial).elim

/-- The entry is removed: `dispatched` at the end of commit 0, none at the end of commit 1, where
    the key is retired. -/
theorem entry_retired :
    U.record Λ1.data () = some (.dispatched () ()) ∧ U.record Λ2.data () = none ∧ U.retired Λ2.data () :=
  ⟨recOf_done rfl (), recOf_none rfl (), Nat.zero_lt_one⟩

/-- **Retirement is the principal's.** The key becomes retired in commit 1, which records a new
    acknowledgement input authorized for the principal. -/
theorem retirement_acknowledged :
    U.acknowledgement c1.view.data = none ∧ U.acknowledgement Λ2.data = some () ∧ U.retired Λ2.data () :=
  ⟨ackOf_none (d := c1.view.data) rfl, ackOf_some (d := Λ2.data) rfl, Nat.zero_lt_one⟩

/-- **A retired key admits no new input.** Adding a commit that admits and dispatches the
    retired key again violates the contract (I0): the input is never dispatched twice. -/
theorem readmission_refused : ¬ U.Contract (h ++ [c2]) := by
  intro hc
  have hcount : MessageMultiset.count UMsg.done
      (MessageMultiset.single UMsg.retire + MessageMultiset.single UMsg.done) = 1 := by
    rw [MessageMultiset.count_add]; rfl
  have hm := hc.monotone c2 (by simp [h]) _ rfl ()
  exact (hm.2.2.1 (recOf_none rfl ()) _ (recOf_done hcount ())).1 (hm.2.2.2.1 Nat.zero_lt_one)

/-- SEL-16 on the run: the dispatched entry of commit 0 is, at the end of commit 1, removed with
    its key retired, and the history has one dispatch occurrence. -/
theorem retired_after_dispatch :
    (U.record Λ2.data () = some (.dispatched () ()) ∨ (U.record Λ2.data () = none ∧ U.retired Λ2.data ())) ∧
    ∀ (i j : Nat), ∀ cmi cmj moi moj q q' a a', h[i]? = some cmi → h[j]? = some cmj →
      U.DispatchIn cmi () moi q a → U.DispatchIn cmj () moj q' a' → i = j ∧ moi = moj := by
  have hsel := ingress_record_correctness U 0 h linked initial_empty contract ()
  exact ⟨hsel.2.1 0 c0 Λ1 () () rfl rfl (recOf_done rfl ()) 1 c1 Λ2 (Nat.zero_le _) rfl rfl, hsel.2.2.1⟩

end Entelia.SEL.Runs.IngressRetirement
