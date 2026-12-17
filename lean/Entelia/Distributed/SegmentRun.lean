/-
  Entelia Distributed Execution Model — A concrete distributed segment (`spec/distributed.md`: locality of
  transitions and distributed executions)

  The first events of the concrete run (`Run`), with `C = (ℕ, max, 0)`, as a distributed
  execution of two parties, Worker `1` (right `1`) and Worker `0` (right `0`):
  0. `1` acquires right `1`;
  1. `1` commits a write of `5` on `0⁻`;
  2. `0` acquires right `0`, having received 0 and 1: its view holds `5` on `0⁺`;
  3. `1` commits a write of `3` on `0⁻`, not having received 2;
  4. `0` commits a read of `5` from `0⁺`, not having received 3.
  Each event is a Distributed Execution Model transition on what its party received (`valid`). The segment
  refines (`refines`): in the selected order, event 4 reads with the remainder `3`, the arrival its party
  never received, while on its information the remainder is `0` (`unknown_arrival`).

  Without the absorption of what an acquire does not know (`CoherentSegment.neutral`), the
  conclusion fails: an acquire that has not received the write of `5` observes `0` on `0⁺`, and
  the run's state holds `5` (`unabsorbed_disagrees`). Two acquires of one right, each a transition
  on an information without the other, are not both transitions of a run: they must be related by
  knowledge (`competing_acquires`).

  The segment's run restored to position `2` keeps the writes of party `1` and rolls back the
  read of party `0` (`restored`): no right is held, a commit under right `0` is rejected, Worker
  `1`'s issue is not reused, and Worker `2` replaces Worker `0` with a fresh right. The segments
  after it start there (`segment_restore`).
-/

import Entelia.Distributed.Run
import Entelia.Distributed.Proofs.SegmentRepresentation

namespace Entelia.Distributed.SegmentRun

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Distributed.Run

abbrev Ev := Event Nat Nat Nat Nat MaxNat

def e0 : Ev := .acquire cre1 1 1 1
def e1 : Ev := .commit cre1 1 1 0 1 lw1a t1a (some Λ1a)
def e2 : Ev := .acquire cre0 0 0 0
def e3 : Ev := .commit cre1 1 1 1 1 lw1b t1b (some Λ1b)
def e4 : Ev := .commit cre0 0 0 0 0 lw0a t0a (some Λ0')

def es : List Ev := [e0, e1, e2, e3, e4]

/-- Each party has received every earlier event, except: `3` has not received `2`, and `4` has
    not received `3`. -/
def knows (i j : Nat) : Bool := decide (i < j) && !(i == 2 && j == 3) && !(i == 3 && j == 4)

theorem es_cases {j : Nat} {e : Ev} (h : es[j]? = some e) :
    j = 0 ∧ e = e0 ∨ j = 1 ∧ e = e1 ∨ j = 2 ∧ e = e2 ∨ j = 3 ∧ e = e3 ∨ j = 4 ∧ e = e4 := by
  match j, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩))
  | 3, h => exact .inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)))
  | 4, h => exact .inr (.inr (.inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)))
  | n + 5, h => simp [es] at h

/-! ### The information of each event -/

theorem info0 : info M0 s0 es knows 0 = s0 := rfl
theorem info1 : info M0 s0 es knows 1 = s1 := rfl
theorem info2 : info M0 s0 es knows 2 = s2 := rfl
/-- `3` has not received `2`: its information is `s2`, without right `0`. -/
theorem info3 : info M0 s0 es knows 3 = s2 := rfl
/-- `4` has not received `3`: its information is `s3`, without the write of `3`. -/
theorem info4 : info M0 s0 es knows 4 = s3 := rfl

/-! ### Each event on its information -/

theorem apply0 : applyEvent M0 s0 e0 = s1 := rfl
theorem apply1 : applyEvent M0 s1 e1 = s2 := rfl
theorem apply2 : applyEvent M0 s2 e2 = s3 := rfl

/-- The state after `3` on its information. -/
def s3' : S := { s2 with k := k2, right := setAt s2.right cre1 (some ⟨1, 1, 2, Λ1b, 0⟩) }

theorem apply3 : applyEvent M0 s2 e3 = s3' := rfl

theorem step3' : DEMStep ℓ M0 s2 (.commit cre1 1 1 1 lw1b) s3' :=
  DEMStep.commit (a := 1) (ρ := id) (t := t1b) (r := some Λ1b) rfl rfl ⟨localExecution1b, fun h => by simp [lw1b] at h⟩
    ⟨⟨rfl, rfl⟩, exec1b⟩ ⟨cre1, exec1b, by decide, rfl, rfl⟩ ⟨Λ1b, viewAfterCommit_id _, rfl⟩

/-- `4`'s record on its information: the read leaves `0`. -/
def tI : List (GlobalStep Nat Nat MaxNat) := [.read ⟨0, .neg⟩ 0 5, .compute 0 6]
def kI : EMState Nat Nat MaxNat := ⟨applyPath k1.M tI, k1.J ++ [⟨0, cre0, tI, none⟩], 0⟩
def s4' : S := { s3 with k := kI, right := setAt s3.right cre0 (some ⟨0, 0, 1, Λ0', 1⟩) }

theorem arrivals_info : arrivals k1.J 1 cre0 (identities M0 k1.J).channel ⟨0, .pos⟩ = 0 := by decide

theorem record4_info : recordAt M0 s3 cre0 lw0a t0a = tI := by
  show [GlobalStep.read ⟨0, .neg⟩ (0 + arrivals k1.J 1 cre0 (identities M0 k1.J).channel ⟨0, .pos⟩) 5,
    GlobalStep.compute 0 6] = tI
  rw [arrivals_info]; rfl

theorem apply4 : applyEvent M0 s3 e4 = s4' := by
  show applyEvent M0 s3 (.commit cre0 0 0 0 0 lw0a t0a (some Λ0')) = s4'
  simp only [applyEvent, record4_info]; rfl

theorem execI : Execution ℓ k1.M 0 tI (applyPath k1.M tI) := by
  refine ⟨by simp [tI], ⟨⟨by decide, rfl, 5, rfl⟩, rfl, ?_⟩, rfl⟩
  exact ⟨⟨5, rfl, rfl⟩, rfl, trivial⟩

theorem step4' : DEMStep ℓ M0 s3 (.commit cre0 0 0 0 lw0a) s4' :=
  DEMStep.commit (a := 0) (ρ := id) (t := tI) (r := some Λ0') rfl (by decide)
    ⟨localExecution0a, fun h => by simp [lw0a] at h⟩
    ⟨⟨by
        show GlobalStep.read ⟨0, .neg⟩ 0 5 =
          GlobalStep.read ⟨0, .neg⟩ (0 + arrivals k1.J 1 cre0 (identities M0 k1.J).channel ⟨0, .pos⟩) 5
        rw [arrivals_info]; rfl, rfl, rfl⟩, execI⟩
    ⟨cre0, execI, by decide, rfl, rfl⟩ ⟨Λ0', viewAfterCommit_id _, rfl⟩

/-! ### The segment is valid -/

theorem steps_e3 : e3.steps = [.write ⟨0, .neg⟩ 7 3] := rfl
theorem steps_e4 : e4.steps = [.read ⟨0, .neg⟩ 0 5, .compute 0 6] := rfl

theorem no_creates {i : Nat} {ei : Ev} (hi : es[i]? = some ei) : ∀ t ∈ ei.steps, ∀ y, ¬ CreatesOrEnds t y := by
  intro t ht y hc
  rcases es_cases hi with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact (List.not_mem_nil ht).elim
  · have : e1.steps = [.write ⟨0, .neg⟩ 7 5] := rfl
    rw [this, List.mem_singleton] at ht; subst ht; exact hc
  · exact (List.not_mem_nil ht).elim
  · rw [steps_e3, List.mem_singleton] at ht; subst ht; exact hc
  · rw [steps_e4] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hc
    · rw [List.mem_singleton] at ht; subst ht; exact hc

theorem compatible23 : Compatible (info M0 s0 es knows 3) e2 e3 where
  right c h1 h2 := absurd (h1.trans h2.symm) (by decide)
  executors y h1 h2 := by
    rcases h2 with h2 | ⟨t, ht, hc⟩
    · rcases h1 with h1 | ⟨t, ht, _⟩
      · exact absurd (h1.trans h2.symm) (by decide)
      · exact List.not_mem_nil ht
    · exact no_creates (i := 3) rfl t ht y hc
  issue x _ h2 := by cases h2
  channels c h1 _ := by obtain ⟨t, ht, _⟩ := h1; exact (List.not_mem_nil ht).elim

theorem compatible34 : Compatible (info M0 s0 es knows 4) e3 e4 where
  right c h1 h2 := absurd (h1.trans h2.symm) (by decide)
  executors y h1 h2 := by
    rcases h1 with h1 | ⟨t, ht, hc⟩
    · rcases h2 with h2 | ⟨t, ht, hc⟩
      · exact absurd (h1.trans h2.symm) (by decide)
      · exact no_creates (i := 4) rfl t ht y hc
    · exact no_creates (i := 3) rfl t ht y hc
  issue x h1 _ := by cases h1
  channels c _ _ := by
    refine ⟨fun t ht _ => ?_, fun t ht hsc => ?_⟩
    · rw [steps_e3, List.mem_singleton] at ht; subst ht; trivial
    · rw [steps_e4] at ht
      rcases List.mem_cons.1 ht with rfl | ht
      · trivial
      · rw [List.mem_singleton] at ht; subst ht; exact hsc.elim

theorem valid : ValidSegment ℓ M0 s0 es knows where
  trans i j k hij hjk := by
    simp only [knows, Bool.and_eq_true, decide_eq_true_eq] at hij hjk ⊢
    have hik : i < k := by omega
    refine ⟨⟨hik, ?_⟩, ?_⟩
    · cases ha : (i == 2) <;> cases hb : (k == 3) <;> try rfl
      have := Nat.eq_of_beq_eq_true ha; have := Nat.eq_of_beq_eq_true hb; omega
    · cases ha : (i == 3) <;> cases hb : (k == 4) <;> try rfl
      have := Nat.eq_of_beq_eq_true ha; have := Nat.eq_of_beq_eq_true hb; omega
  compatible i j ei ej hij hi hj hk := by
    rcases es_cases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases es_cases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact absurd hij (by decide) | exact absurd rfl hk | skip
    · exact compatible23
    · exact compatible34
  neutral j cre w x a hj i ei hij hi hk := by
    rcases es_cases hj with ⟨rfl, -⟩ | ⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · omega
    · cases h
    · rcases es_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        first | omega | exact absurd rfl hk
    · cases h
    · cases h
  identity i j ei ej y hi _ _ _ hc := by
    obtain ⟨t, ht, hct⟩ := hc
    exact (no_creates hi t ht y hct).elim
  local_step j e hj := by
    rcases es_cases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [info0, apply0]; exact step1
    · rw [info1, apply1]; exact step2
    · rw [info2, apply2]; exact step3
    · rw [info3, apply3]; exact step3'
    · rw [info4, apply4]; exact step4'
  actor_identity j e cre a hj hc ha := by
    rcases es_cases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases hc <;> cases ha
    · rw [info0]; decide
    · rw [info1]; decide
    · rw [info2]; decide
    · rw [info3]; decide
    · rw [info4]; decide

/-! ### The segment refines -/

/-- **The segment is a Distributed Execution Model run.** -/
theorem refines :
    (∀ m e, es[m]? = some e →
      DEMStep ℓ M0 (runOn M0 s0 es (fun _ => true) m) e.label (runOn M0 s0 es (fun _ => true) (m + 1)) ∧
        AcquireAgrees (runOn M0 s0 es (fun _ => true) m) (info M0 s0 es knows m) e) ∧
      DEMReachable ℓ M0 (runOn M0 s0 es (fun _ => true) es.length) :=
  segment_refines valid valid_M0 (.refl _)

/-- **The unknown arrival.** `4` has not received `3`; on its information its read leaves `0`.
    In the run it reads with the remainder `3`, the arrival its party never received, and its
    view agrees with the run's state. -/
theorem unknown_arrival :
    knows 3 4 = false ∧ recordAt M0 (info M0 s0 es knows 4) cre0 lw0a t0a = tI ∧
      runOn M0 s0 es (fun _ => true) 4 = s4 ∧ recordAt M0 s4 cre0 lw0a t0a = t0a ∧
      runOn M0 s0 es (fun _ => true) 5 = s5 := by
  refine ⟨rfl, by rw [info4]; exact record4_info, rfl, ?_, ?_⟩
  · show [GlobalStep.read ⟨0, .neg⟩ (0 + arrivals k2.J 1 cre0 (identities M0 k2.J).channel ⟨0, .pos⟩) 5,
      GlobalStep.compute 0 6] = t0a
    rw [arrival_hidden.2.2.2]; rfl
  · have : recordAt M0 s4 cre0 lw0a t0a = t0a := by
      show [GlobalStep.read ⟨0, .neg⟩ (0 + arrivals k2.J 1 cre0 (identities M0 k2.J).channel ⟨0, .pos⟩) 5,
        GlobalStep.compute 0 6] = t0a
      rw [arrival_hidden.2.2.2]; rfl
    show applyEvent M0 s4 (.commit cre0 0 0 0 0 lw0a t0a (some Λ0')) = s5
    simp only [applyEvent, this]; rfl

/-- `3` and `2` are concurrent: neither party has received the other's event. -/
theorem concurrent : knows 2 3 = false ∧ knows 3 2 = false := ⟨rfl, rfl⟩

/-! ### Without absorption -/

/-- `2` without having received `1`. -/
def knowsU (i j : Nat) : Bool := decide (i < j) && !(i == 1 && j == 2)

/-- **An unabsorbed unknown write.** If `2` has not received the write of `5`, it observes `0`
    on `0⁺` (`5` is not absorbed: `0 + 5 ≠ 0`); in the run its executor's state holds `5`, and
    the views disagree. -/
theorem unabsorbed_disagrees :
    knowsU 1 2 = false ∧
      (observe (info M0 s0 es knowsU 2).k 0).incoming ⟨0, .pos⟩ + writesTo (⟨0, .pos⟩ : Endpoint Nat).dual e1.steps ≠
        (observe (info M0 s0 es knowsU 2).k 0).incoming ⟨0, .pos⟩ ∧
      ¬ AcquireAgrees (runOn M0 s0 es (fun _ => true) 2) (info M0 s0 es knowsU 2) e2 := by
  refine ⟨rfl, by decide, fun h => ?_⟩
  have := h.incoming ⟨0, .pos⟩ (show ownerOf k1.M ⟨0, .pos⟩ = some 0 by decide)
  revert this; decide

/-! ### Competition for a right -/

/-- A second acquire of right `1`, by Worker `2`. -/
def e0b : Ev := .acquire cre1 2 2 1

/-- **Competing acquires must be ordered.** Each of two acquires of right `1` is a transition on
    an information without the other (`s0`), but once one is applied, the other is no transition:
    two events on one right must be related by knowledge (`Compatible.right`). -/
theorem competing_acquires :
    EventStep ℓ M0 s0 e0 ∧ EventStep ℓ M0 s0 e0b ∧ ∀ s', ¬ DEMStep ℓ M0 (applyEvent M0 s0 e0) e0b.label s' := by
  refine ⟨⟨rfl, rfl, executable_of_no_empty_record (by decide) rfl rfl, fun h => h⟩,
    ⟨rfl, rfl, executable_of_no_empty_record (by decide) rfl rfl, fun h => h⟩, fun s' h => ?_⟩
  cases h with
  | acquire hR => exact nomatch hR

/-! ### Restore, stale rights and replacement -/

/-- The run of the segment restored to position `2`: party `1`'s writes are kept, party `0`'s
    read is rolled back. -/
def kR : EMState Nat Nat MaxNat := ⟨replay M0 (k3.J.take 2), k3.J.take 2, 0 + 1⟩
def sR : S := { k := kR, right := fun _ => none, issued := s5.issued, forgotten := fun f => s5.forgotten f ∧ f < 2 }

theorem restore_step : DEMStep ℓ M0 (runOn M0 s0 es (fun _ => true) es.length) (.restore 2) sR := by
  rw [show runOn M0 s0 es (fun _ => true) es.length = s5 from unknown_arrival.2.2.2.2]
  exact DEMStep.restore ⟨by decide, rfl⟩ id

/-- **Restore after the segment.** The restored state is reachable and holds no right; a commit
    under right `0`, acquired before the restore, is rejected; the issue `1` of Worker `1` is not
    reused; Worker `2` replaces Worker `0` with a fresh right. -/
theorem restored :
    DEMReachable ℓ M0 sR ∧ (∀ cre, sR.right cre = none) ∧
      (∀ lw s', ¬ DEMStep ℓ M0 sR (.commit cre0 0 0 1 lw) s') ∧
      (∀ s', ¬ DEMStep ℓ M0 sR (.acquire cre1 3 1) s') ∧
      DEMStep ℓ M0 sR (.acquire cre0 2 2)
        { sR with right := setAt sR.right cre0 (some ⟨2, 2, 0, observe sR.k 0, sR.k.J.length⟩),
                  issued := fun y => sR.issued y ∨ y = 2 } := by
  obtain ⟨hr, hn⟩ := segment_restore valid valid_M0 (.refl _) restore_step
  refine ⟨hr, hn, fun lw s' h => ?_, fun s' h => ?_, ?_⟩
  · cases h with
    | commit hR => exact nomatch hR
    | commitEmpty hR => exact nomatch hR
  · cases h with
    | acquire _ _ _ hx => exact hx (.inl (.inr rfl))
  · refine DEMStep.acquire (a := 0) rfl (by decide)
      (executable_of_no_empty_record (cre := cre0) (by decide) (by decide) (by decide)) ?_
    rintro ((h | h) | h) <;> first | exact h | cases h

end Entelia.Distributed.SegmentRun
