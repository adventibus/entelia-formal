/-
  Entelia Distributed Execution Model — Proofs: arrivals are additive, and positions only grow
  (`spec/distributed.md`: additivity and commutation of commits)

  Facts of the existing Distributed Execution Model that a distributed execution relies on. The arrivals of
  a right are a sum over the records counted after its observation and after the channel's allocation, so
  they do not depend on the order of those records (`arrivals_perm`). Appending a record adds to each held
  right's arrivals exactly what the record writes to the dual of the endpoint, unless the record allocates
  the channel, which starts its arrivals at zero (`representationAppend_arrivals`). Without restore the
  length never decreases, so a forget that is legal stays legal after any further transition
  (`forget_after`).
-/

import Entelia.Distributed.Proofs.Representation
import Entelia.Distributed.Proofs.OtherCommits
import Entelia.Execution.Proofs.Provenance

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem add_left_comm' (a b c : C) : a + (b + c) = b + (a + c) := by
  rw [← CommMonoid.add_assoc, CommMonoid.add_comm a b, CommMonoid.add_assoc]

/-- A sum in a commutative monoid does not depend on the order of its terms. -/
theorem foldr_add_perm {l1 l2 : List C} (h : l1.Perm l2) :
    l1.foldr (· + ·) 0 = l2.foldr (· + ·) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l => simp only [List.foldr_cons]; exact add_left_comm' _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Order independence of arrivals: the arrivals of a right are invariant under any permutation (with
    multiplicity) of the records counted after its observation and after the channel's allocation. -/
theorem arrivals_perm {J1 J2 : List (Record U E C)} {obs : Nat} {cre : ExecutorIdentity U}
    {κ : E → Option (ChannelIdentity E)} {p : Endpoint E}
    (h : (J1.drop (max obs (allocIndex (κ p.channel)))).Perm (J2.drop (max obs (allocIndex (κ p.channel))))) :
    arrivals J1 obs cre κ p = arrivals J2 obs cre κ p := by
  unfold arrivals
  exact foldr_add_perm (h.map _)

/-- The amount a record adds to the arrivals of the right of identity `cre` at `p`: what it
    writes to the dual of `p`, unless it is the right's own record. -/
def increment (rec : Record U E C) (cre : ExecutorIdentity U) (p : Endpoint E) : C :=
  if rec.actorIdentity = cre then 0 else writesTo p.dual rec.steps

/-- Additivity of recorded arrivals: appending a record to a representation whose rights were observed, and
    whose channels were allocated, no later than its length adds to each held right's arrivals at `p` the
    record's increment, unless the record itself allocates `p`'s channel, where they start at zero. -/
theorem representationAppend_arrivals {r : Representation W X U E C} {rec : Record U E C}
    {right' : ExecutorIdentity U → Option (Right W X E C)} {cre : ExecutorIdentity U} {rt : Right W X E C}
    (hcre : r.right cre = some rt) (hobs : rt.observedAt ≤ r.current.length)
    (halloc : ∀ e, allocIndex (r.current.identities.channel e) ≤ r.current.length) (p : Endpoint E) :
    (representationAppend r rec right').arrivals cre p = r.arrivals cre p + increment rec cre p ∨
      ∃ n, (summaryStep r.current rec).identities.channel p.channel =
          some (.allocated rec.generation (r.current.length + 1) n) ∧
        (representationAppend r rec right').arrivals cre p = 0 := by
  have happ : (representationAppend r rec right').arrivals cre p =
      arrivalsStep (r.arrivals cre) rt.observedAt r.current.length cre
        (summaryStep r.current rec).identities.channel rec p := by
    simp only [representationAppend, hcre]
  rw [happ]
  -- The guard holds unless the record allocates the channel.
  have guard : allocIndex ((summaryStep r.current rec).identities.channel p.channel) ≤ r.current.length ∨
      ∃ n, (summaryStep r.current rec).identities.channel p.channel =
        some (.allocated rec.generation (r.current.length + 1) n) := by
    cases hk : (summaryStep r.current rec).identities.channel p.channel with
    | none => exact Or.inl (Nat.zero_le _)
    | some c =>
      cases c with
      | initial => exact Or.inl (Nat.zero_le _)
      | allocated g i n =>
        rcases identitiesPath_channel_allocated (w := rec.steps) (n := 1) hk with hold | ⟨hg, hi, _⟩
        · have := halloc p.channel
          rw [hold] at this
          exact Or.inl this
        · subst hg; subst hi; exact Or.inr ⟨n, rfl⟩
  rcases guard with hle | ⟨n, hn⟩
  · left
    simp only [arrivalsStep, increment]
    rw [if_pos (Nat.max_le.2 ⟨hobs, hle⟩)]
  · right
    refine ⟨n, hn, ?_⟩
    simp only [arrivalsStep, hn, allocIndex]
    rw [if_neg (by omega)]

/-- Appending a record leaves the arrivals of an identity with no right unchanged. -/
theorem representationAppend_arrivals_unheld {r : Representation W X U E C} {rec : Record U E C}
    {right' : ExecutorIdentity U → Option (Right W X E C)} {cre : ExecutorIdentity U}
    (hcre : r.right cre = none) (p : Endpoint E) :
    (representationAppend r rec right').arrivals cre p = r.arrivals cre p := by
  simp only [representationAppend, hcre]

/-- The bounds that additivity of recorded arrivals assumes hold in every reachable state. -/
theorem represented_positions (hv : Valid4 M0) {r : Representation W X U E C} {s : DEMState W X U E C}
    (hs : DEMReachable ℓ M0 s) (hR : Represents M0 r s) :
    (∀ cre rt, r.right cre = some rt → rt.observedAt ≤ r.current.length) ∧
      ∀ e, allocIndex (r.current.identities.channel e) ≤ r.current.length := by
  have hcur := hR.current
  refine ⟨fun cre rt h => ?_, fun e => ?_⟩
  · rw [hR.right] at h
    have := ((reachableFacts hv hs).related.2 cre rt h).1
    rw [hcur]; simpa [summarize] using this
  · rw [hcur]; simpa [summarize] using allocIndex_le (M0 := M0) (J := s.k.J) (e := e)

/-- Positions under transitions: without restore, a transition never shortens the history. -/
theorem repStep_length_le {r r' : Representation W X U E C} {l : Label W X U E C} {o : Option (Record U E C)}
    (h : RepStep ℓ r l o r') (hl : ∀ i, l ≠ .restore i) : r.current.length ≤ r'.current.length := by
  cases h with
  | acquire => exact Nat.le_refl _
  | release => exact Nat.le_refl _
  | revoke => exact Nat.le_refl _
  | commit => exact Nat.le_succ _
  | commitEmpty => exact Nat.le_succ _
  | forget => exact Nat.le_refl _
  | restore => exact absurd rfl (hl _)

/-- Positions under transitions: a forget legal on a representation is legal on any representation at least
    as long. -/
theorem forget_after {r r1 r' : Representation W X U E C} {i : Nat}
    (hf : RepStep ℓ r (.forget i) none r1) (hle : r.current.length ≤ r'.current.length) :
    RepStep ℓ r' (.forget i) none { r' with saved := setAt r'.saved i none } := by
  cases hf with
  | forget hi => exact .forget (Nat.le_trans hi hle)

end Entelia.Distributed
