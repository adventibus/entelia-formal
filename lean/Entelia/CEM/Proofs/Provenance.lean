/-
  Concrete Execution Model — Proofs: message provenance (`spec/cem.md` the guarantees of the concrete model)

  The accounting identity over the history the journal replays: for every endpoint `p`,
  `h(p) + reads(p) = h₀(p) + writes(p)`, where `writes(p)` is the sum of the values the
  replayed steps wrote at `p` and `reads(p)` the sum of the values they read from `p`. It
  holds in every commutative monoid, for every legal journal, so for every reachable state,
  restores included (a restored journal is a legal prefix). A removed channel had empty
  payloads (Rule 4.14), so the identity also holds for a channel name that is no longer live,
  with `h(p) = 0`.

  In the free payload monoid `MessageMultiset` with `h = 0` in `M₀`, counting occurrences gives message
  provenance: every occurrence read from `p` was written at `p`, and it was written before it was read, since
  the identity holds at every journal prefix. Who wrote it is the write step's legality: the
  owner of `p` at that step (`LegalStep`).
-/

import Entelia.CEM.Proofs.Stability
import Entelia.CEM.Instance

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

set_option linter.unusedSectionVars false

section Accounting

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- The payload at `p`, and `0` when `p` is not live. A new channel starts with empty
    payloads, so adding one changes no `payloadAt`. -/
def payloadAt (M : RawState4 U E C) (p : Endpoint E) : C :=
  if hp : p.channel ∈ M.1.L then M.1.h ⟨p, hp⟩ else 0

/-- The value a step writes at `p`. -/
def stepWrites (p : Endpoint E) : GlobalStep U E C → C
  | .write q _ v => if q = p then v else 0
  | _ => 0

/-- The value a step reads from `p`. -/
def stepReads (p : Endpoint E) : GlobalStep U E C → C
  | .read q _ v => if q = p then v else 0
  | _ => 0

/-- The values a path writes at `p`. -/
def pathWrites (p : Endpoint E) : List (GlobalStep U E C) → C
  | [] => 0
  | t :: w => stepWrites p t + pathWrites p w

/-- The values a path reads from `p`. -/
def pathReads (p : Endpoint E) : List (GlobalStep U E C) → C
  | [] => 0
  | t :: w => stepReads p t + pathReads p w

/-- `writes(p)`: the values the records of a journal write at `p`. -/
def journalWrites (p : Endpoint E) : List (Record U E C) → C
  | [] => 0
  | j :: J => pathWrites p j.steps + journalWrites p J

/-- `reads(p)`: the values the records of a journal read from `p`. -/
def journalReads (p : Endpoint E) : List (Record U E C) → C
  | [] => 0
  | j :: J => pathReads p j.steps + journalReads p J

theorem payloadAt_addChannel {M : RawState4 U E C} {m' : FinMap U C} {e : E} {a b : U}
    (p : Endpoint E) : payloadAt (M.1.addChannel e a b, m') p = payloadAt M p := by
  unfold payloadAt
  by_cases hp : p.channel ∈ M.1.L
  · have hp' : p.channel ∈ (M.1.addChannel e a b).L := FinSet.mem_insert.2 (Or.inr hp)
    rw [dif_pos hp', dif_pos hp]
    show (if hOld : p.channel ∈ M.1.L then M.1.h ⟨p, hOld⟩ else 0) = _
    rw [dif_pos hp]
  · rw [dif_neg hp]
    by_cases hp' : p.channel ∈ (M.1.addChannel e a b).L
    · rw [dif_pos hp']
      show (if hOld : p.channel ∈ M.1.L then M.1.h ⟨p, hOld⟩ else 0) = _
      rw [dif_neg hp]
    · rw [dif_neg hp']

theorem payloadAt_addChannelOrient {M : RawState4 U E C} {m' : FinMap U C} {σ : Sign} {e : E}
    {a b : U} (p : Endpoint E) :
    payloadAt (M.1.addChannelOrient σ e a b, m') p = payloadAt M p := by
  cases σ
  · exact payloadAt_addChannel p
  · exact payloadAt_addChannel p

/-- One legal step keeps `h(p) + reads(p) = h₀(p) + writes(p)`. -/
theorem payload_accounting_step {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C}
    (h : LegalStep ℓ M t) (p : Endpoint E) : payloadAt (apply M t) p + stepReads p t = payloadAt M p + stepWrites p t := by
  cases t with
  | compute a d' =>
    show payloadAt (M.1, M.2.insert a d') p + 0 = payloadAt M p + 0
    rfl
  | write q d v =>
    obtain ⟨hq, _⟩ := h
    show payloadAt (apply M (.write q d v)) p + 0 = payloadAt M p + (if q = p then v else 0)
    simp only [apply, dif_pos hq]
    unfold payloadAt
    show (if hp : p.channel ∈ M.1.L then
        (if (⟨p, hp⟩ : LiveEndpoint M.1.L) = ⟨q, hq⟩ then M.1.h ⟨q, hq⟩ + v else M.1.h ⟨p, hp⟩)
        else 0) + 0 = _
    by_cases hpq : q = p
    · subst hpq
      rw [dif_pos hq, dif_pos hq, if_pos rfl, if_pos rfl, CommMonoid.add_zero]
    · rw [if_neg hpq, CommMonoid.add_zero, CommMonoid.add_zero]
      by_cases hp : p.channel ∈ M.1.L
      · rw [dif_pos hp, dif_pos hp, if_neg (fun h => hpq (congrArg Subtype.val h).symm)]
      · rw [dif_neg hp, dif_neg hp]
  | read q u v =>
    obtain ⟨hq, hh, d, hd⟩ := h
    show payloadAt (apply M (.read q u v)) p + (if q = p then v else 0) = payloadAt M p + 0
    simp only [apply, dif_pos hq, hd]
    unfold payloadAt
    show (if hp : p.channel ∈ M.1.L then
        (if (⟨p, hp⟩ : LiveEndpoint M.1.L) = ⟨q, hq⟩ then u else M.1.h ⟨p, hp⟩)
        else 0) + _ = _
    by_cases hpq : q = p
    · subst hpq
      rw [dif_pos hq, dif_pos hq, if_pos rfl, if_pos rfl, CommMonoid.add_zero, hh]
    · rw [if_neg hpq, CommMonoid.add_zero, CommMonoid.add_zero]
      by_cases hp : p.channel ∈ M.1.L
      · rw [dif_pos hp, dif_pos hp, if_neg (fun h => hpq (congrArg Subtype.val h).symm)]
      · rw [dif_neg hp, dif_neg hp]
  | spawn a b v e σ =>
    show payloadAt (M.1.addChannelOrient σ e a b, M.2.insert b v) p + 0 = payloadAt M p + 0
    rw [payloadAt_addChannelOrient]
  | duplicate a b q f σ =>
    show payloadAt (M.1.addChannelOrient σ f a b, M.2) p + 0 = payloadAt M p + 0
    rw [payloadAt_addChannelOrient]
  | transfer q q' b =>
    obtain ⟨hq, _⟩ := h
    show payloadAt (apply M (.transfer q q' b)) p + 0 = payloadAt M p + 0
    simp only [apply, dif_pos hq]
    rfl
  | close e =>
    obtain ⟨he, _, h1, h2⟩ := h
    show payloadAt (M.1.removeChannel e, M.2) p + 0 = payloadAt M p + 0
    congr 1
    unfold payloadAt
    by_cases hpe : p.channel = e
    · have hn : p.channel ∉ (M.1.removeChannel e).L := fun h => (FinSet.mem_erase.1 h).1 hpe
      have hp : p.channel ∈ M.1.L := hpe ▸ he
      rw [dif_neg hn, dif_pos hp]
      obtain ⟨c, s⟩ := p
      dsimp only at hpe
      subst hpe
      cases s
      · exact h1.symm
      · exact h2.symm
    · by_cases hp : p.channel ∈ M.1.L
      · have hp' : p.channel ∈ (M.1.removeChannel e).L := FinSet.mem_erase.2 ⟨hpe, hp⟩
        rw [dif_pos hp', dif_pos hp]
        rfl
      · have hn : p.channel ∉ (M.1.removeChannel e).L := fun h => hp (FinSet.mem_of_mem_erase h)
        rw [dif_neg hn, dif_neg hp]
  | terminate a =>
    show payloadAt (M.1, M.2.erase a) p + 0 = payloadAt M p + 0
    rfl

/-- A legal path keeps the identity. -/
theorem payload_accounting_path {ℓ : C → C → Prop} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, LegalPath ℓ M w → ∀ p,
      payloadAt (applyPath M w) p + pathReads p w = payloadAt M p + pathWrites p w
  | _, [], _, p => rfl
  | M, t :: w, ⟨ht, hw⟩, p => by
    show payloadAt (applyPath (apply M t) w) p + (stepReads p t + pathReads p w) = payloadAt M p + (stepWrites p t + pathWrites p w)
    have h1 := payload_accounting_path hw p
    have h2 := payload_accounting_step ht p
    calc payloadAt (applyPath (apply M t) w) p + (stepReads p t + pathReads p w)
        = (payloadAt (applyPath (apply M t) w) p + pathReads p w) + stepReads p t := by
          rw [CommMonoid.add_comm (stepReads p t), CommMonoid.add_assoc]
      _ = (payloadAt (apply M t) p + stepReads p t) + pathWrites p w := by
          rw [h1, CommMonoid.add_assoc, CommMonoid.add_comm (pathWrites p w), ← CommMonoid.add_assoc]
      _ = payloadAt M p + (stepWrites p t + pathWrites p w) := by rw [h2, CommMonoid.add_assoc]

/-- A legal journal keeps the identity. -/
theorem payload_accounting_journal {ℓ : C → C → Prop} :
    ∀ {M : RawState4 U E C} {ι : Identities U E} {i g : Nat} {J : List (Record U E C)},
      LegalFrom ℓ M ι i g J → ∀ p, payloadAt (replayFrom M J) p + journalReads p J = payloadAt M p + journalWrites p J
  | _, _, _, _, [], _, p => rfl
  | M, _, _, _, j :: J, ⟨_, _, ⟨_, _, hex, _⟩, hrest⟩, p => by
    show payloadAt (replayFrom (applyPath M j.steps) J) p + (pathReads p j.steps + journalReads p J) =
      payloadAt M p + (pathWrites p j.steps + journalWrites p J)
    have h1 := payload_accounting_journal hrest p
    have h2 := payload_accounting_path (executionPath_legalPath hex) p
    calc payloadAt (replayFrom (applyPath M j.steps) J) p + (pathReads p j.steps + journalReads p J)
        = (payloadAt (replayFrom (applyPath M j.steps) J) p + journalReads p J) + pathReads p j.steps := by
          rw [CommMonoid.add_comm (pathReads p j.steps), CommMonoid.add_assoc]
      _ = (payloadAt (applyPath M j.steps) p + pathReads p j.steps) + journalWrites p J := by
          rw [h1, CommMonoid.add_assoc, CommMonoid.add_comm (journalWrites p J), ← CommMonoid.add_assoc]
      _ = payloadAt M p + (pathWrites p j.steps + journalWrites p J) := by rw [h2, CommMonoid.add_assoc]

/-- The identity for every Atomic Execution Model state reachable by a Distributed Execution Model run, at
    every prefix of its journal: `h(p) + reads(p) = h₀(p) + writes(p)` over the replayed history. -/
theorem payload_accounting {W X : Type} [DecidableEq X] {ℓ : C → C → Prop} {M0 : RawState4 U E C}
    (hv : Valid4 M0) {s : DEMState W X U E C} (h : DEMReachable ℓ M0 s) (m : Nat) (p : Endpoint E) :
    payloadAt (replay M0 (s.k.J.take m)) p + journalReads p (s.k.J.take m) = payloadAt M0 p + journalWrites p (s.k.J.take m) := by
  have hV : ValidE ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s h)
  exact payload_accounting_journal (legalFrom_take m hV.2.1) p

end Accounting

/-! ## Message provenance in the free payload monoid -/

section Provenance

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable [DecidableEq Msg]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}

/-- Message provenance: in every state of a Concrete Execution Model run from an initial state with empty
    payloads, and at every prefix of its journal, the payload at `p` and the occurrences read
    from `p` together are exactly the occurrences written at `p`: for every message `m`,
    `count m (h(p)) + count m (reads(p)) = count m (writes(p))`. -/
theorem message_provenance (hv : Valid4 M0) (h0 : ∀ p, payloadAt M0 p = 0)
    {s : DEMState W X U (ChannelName E0 X) (MessageMultiset Msg)} (h : CEMReachable ℓ M0 s) (n : Nat)
    (p : Endpoint (ChannelName E0 X)) (m : Msg) :
    MessageMultiset.count m (payloadAt (replay M0 (s.k.J.take n)) p) + MessageMultiset.count m (journalReads p (s.k.J.take n)) =
      MessageMultiset.count m (journalWrites p (s.k.J.take n)) := by
  have := payload_accounting hv h.toDistributed n p
  rw [h0, CommMonoid.zero_add] at this
  rw [← MessageMultiset.count_add, this]

/-- Message provenance: every occurrence read from `p` was written at `p`, before it was read: at every
    prefix of the journal, the occurrences of `m` read from `p` are at most those written at
    `p`. -/
theorem read_occurrences_written (hv : Valid4 M0) (h0 : ∀ p, payloadAt M0 p = 0)
    {s : DEMState W X U (ChannelName E0 X) (MessageMultiset Msg)} (h : CEMReachable ℓ M0 s) (n : Nat)
    (p : Endpoint (ChannelName E0 X)) (m : Msg) :
    MessageMultiset.count m (journalReads p (s.k.J.take n)) ≤ MessageMultiset.count m (journalWrites p (s.k.J.take n)) := by
  rw [← message_provenance hv h0 h n p m]
  exact Nat.le_add_left _ _

/-- Message provenance in the current state: the payload at `p` is what was written at `p` and not read. -/
theorem payload_provenance (hv : Valid4 M0) (h0 : ∀ p, payloadAt M0 p = 0)
    {s : DEMState W X U (ChannelName E0 X) (MessageMultiset Msg)} (h : CEMReachable ℓ M0 s) (p : Endpoint (ChannelName E0 X))
    (m : Msg) :
    MessageMultiset.count m (payloadAt s.k.M p) + MessageMultiset.count m (journalReads p s.k.J) = MessageMultiset.count m (journalWrites p s.k.J) := by
  have hV : ValidE ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s h.toDistributed)
  have := message_provenance hv h0 h s.k.J.length p m
  rw [List.take_length] at this
  rw [← hV.2.2.1]
  exact this

end Provenance

end Entelia.CEM
