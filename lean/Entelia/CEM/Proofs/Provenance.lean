/-
  CEM — Proofs: message provenance (G5, `spec/cem.md` K8)

  The accounting identity over the history the journal replays: for every endpoint `p`,
  `h(p) + reads(p) = h₀(p) + writes(p)`, where `writes(p)` is the sum of the values the
  replayed steps wrote at `p` and `reads(p)` the sum of the values they read from `p`. It
  holds in every commutative monoid, for every legal journal, so for every reachable state,
  restores included (a restored journal is a legal prefix). A removed channel had empty
  payloads (Rule 4.14), so the identity also holds for a channel name that is no longer live,
  with `h(p) = 0`.

  In the free payload monoid `Msgs` with `h = 0` in `M₀`, counting occurrences gives G5: every
  occurrence read from `p` was written at `p`, and it was written before it was read, since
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
    payloads, so adding one changes no `pl`. -/
def pl (M : RawState4 U E C) (p : Endpoint E) : C :=
  if hp : p.channel ∈ M.1.L then M.1.h ⟨p, hp⟩ else 0

/-- The value a step writes at `p`. -/
def wr (p : Endpoint E) : GlobalStep U E C → C
  | .write q _ v => if q = p then v else 0
  | _ => 0

/-- The value a step reads from `p`. -/
def rd (p : Endpoint E) : GlobalStep U E C → C
  | .read q _ v => if q = p then v else 0
  | _ => 0

/-- The values a path writes at `p`. -/
def wrP (p : Endpoint E) : List (GlobalStep U E C) → C
  | [] => 0
  | t :: w => wr p t + wrP p w

/-- The values a path reads from `p`. -/
def rdP (p : Endpoint E) : List (GlobalStep U E C) → C
  | [] => 0
  | t :: w => rd p t + rdP p w

/-- `writes(p)`: the values the records of a journal write at `p`. -/
def wrJ (p : Endpoint E) : List (Record U E C) → C
  | [] => 0
  | j :: J => wrP p j.steps + wrJ p J

/-- `reads(p)`: the values the records of a journal read from `p`. -/
def rdJ (p : Endpoint E) : List (Record U E C) → C
  | [] => 0
  | j :: J => rdP p j.steps + rdJ p J

theorem pl_addChannel {M : RawState4 U E C} {m' : FinMap U C} {e : E} {a b : U}
    (p : Endpoint E) : pl (M.1.addChannel e a b, m') p = pl M p := by
  unfold pl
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

theorem pl_addChannelOrient {M : RawState4 U E C} {m' : FinMap U C} {σ : Sign} {e : E}
    {a b : U} (p : Endpoint E) :
    pl (M.1.addChannelOrient σ e a b, m') p = pl M p := by
  cases σ
  · exact pl_addChannel p
  · exact pl_addChannel p

/-- One legal step keeps `h(p) + reads(p) = h₀(p) + writes(p)`. -/
theorem pl_step {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C}
    (h : LegalStep ℓ M t) (p : Endpoint E) : pl (apply M t) p + rd p t = pl M p + wr p t := by
  cases t with
  | compute a d' =>
    show pl (M.1, M.2.insert a d') p + 0 = pl M p + 0
    rfl
  | write q d v =>
    obtain ⟨hq, _⟩ := h
    show pl (apply M (.write q d v)) p + 0 = pl M p + (if q = p then v else 0)
    simp only [apply, dif_pos hq]
    unfold pl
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
    show pl (apply M (.read q u v)) p + (if q = p then v else 0) = pl M p + 0
    simp only [apply, dif_pos hq, hd]
    unfold pl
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
    show pl (M.1.addChannelOrient σ e a b, M.2.insert b v) p + 0 = pl M p + 0
    rw [pl_addChannelOrient]
  | duplicate a b q f σ =>
    show pl (M.1.addChannelOrient σ f a b, M.2) p + 0 = pl M p + 0
    rw [pl_addChannelOrient]
  | transfer q q' b =>
    obtain ⟨hq, _⟩ := h
    show pl (apply M (.transfer q q' b)) p + 0 = pl M p + 0
    simp only [apply, dif_pos hq]
    rfl
  | close e =>
    obtain ⟨he, _, h1, h2⟩ := h
    show pl (M.1.removeChannel e, M.2) p + 0 = pl M p + 0
    congr 1
    unfold pl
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
    show pl (M.1, M.2.erase a) p + 0 = pl M p + 0
    rfl

/-- A legal path keeps the identity. -/
theorem pl_path {ℓ : C → C → Prop} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, LegalPath ℓ M w → ∀ p,
      pl (applyPath M w) p + rdP p w = pl M p + wrP p w
  | _, [], _, p => rfl
  | M, t :: w, ⟨ht, hw⟩, p => by
    show pl (applyPath (apply M t) w) p + (rd p t + rdP p w) = pl M p + (wr p t + wrP p w)
    have h1 := pl_path hw p
    have h2 := pl_step ht p
    calc pl (applyPath (apply M t) w) p + (rd p t + rdP p w)
        = (pl (applyPath (apply M t) w) p + rdP p w) + rd p t := by
          rw [CommMonoid.add_comm (rd p t), CommMonoid.add_assoc]
      _ = (pl (apply M t) p + rd p t) + wrP p w := by
          rw [h1, CommMonoid.add_assoc, CommMonoid.add_comm (wrP p w), ← CommMonoid.add_assoc]
      _ = pl M p + (wr p t + wrP p w) := by rw [h2, CommMonoid.add_assoc]

/-- A legal journal keeps the identity. -/
theorem pl_journal {ℓ : C → C → Prop} :
    ∀ {M : RawState4 U E C} {ι : Identities U E} {i g : Nat} {J : List (Record U E C)},
      LegalFrom ℓ M ι i g J → ∀ p, pl (replayFrom M J) p + rdJ p J = pl M p + wrJ p J
  | _, _, _, _, [], _, p => rfl
  | M, _, _, _, j :: J, ⟨_, _, ⟨_, _, hex, _⟩, hrest⟩, p => by
    show pl (replayFrom (applyPath M j.steps) J) p + (rdP p j.steps + rdJ p J) =
      pl M p + (wrP p j.steps + wrJ p J)
    have h1 := pl_journal hrest p
    have h2 := pl_path (executionPath_legalPath hex) p
    calc pl (replayFrom (applyPath M j.steps) J) p + (rdP p j.steps + rdJ p J)
        = (pl (replayFrom (applyPath M j.steps) J) p + rdJ p J) + rdP p j.steps := by
          rw [CommMonoid.add_comm (rdP p j.steps), CommMonoid.add_assoc]
      _ = (pl (applyPath M j.steps) p + rdP p j.steps) + wrJ p J := by
          rw [h1, CommMonoid.add_assoc, CommMonoid.add_comm (wrJ p J), ← CommMonoid.add_assoc]
      _ = pl M p + (wrP p j.steps + wrJ p J) := by rw [h2, CommMonoid.add_assoc]

/-- The identity for every EM state reachable by a DEM run, at every prefix of its journal:
    `h(p) + reads(p) = h₀(p) + writes(p)` over the replayed history. -/
theorem d_accounting {W X : Type} [DecidableEq X] {ℓ : C → C → Prop} {M0 : RawState4 U E C}
    (hv : Valid4 M0) {s : DEMState W X U E C} (h : DEMReachable ℓ M0 s) (m : Nat) (p : Endpoint E) :
    pl (replay M0 (s.k.J.take m)) p + rdJ p (s.k.J.take m) = pl M0 p + wrJ p (s.k.J.take m) := by
  have hV : ValidE ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s h)
  exact pl_journal (legalFrom_take m hV.2.1) p

end Accounting

/-! ## G5 in the free payload monoid -/

section Provenance

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable [DecidableEq Msg]
variable {ℓ : Msgs Msg → Msgs Msg → Prop} {M0 : RawState4 U (CName E0 X) (Msgs Msg)}

/-- G5 (message provenance): in every state of a CEM run from an initial state with empty
    payloads, and at every prefix of its journal, the payload at `p` and the occurrences read
    from `p` together are exactly the occurrences written at `p`: for every message `m`,
    `count m (h(p)) + count m (reads(p)) = count m (writes(p))`. -/
theorem c_provenance (hv : Valid4 M0) (h0 : ∀ p, pl M0 p = 0)
    {s : DEMState W X U (CName E0 X) (Msgs Msg)} (h : CReach ℓ M0 s) (n : Nat)
    (p : Endpoint (CName E0 X)) (m : Msg) :
    Msgs.count m (pl (replay M0 (s.k.J.take n)) p) + Msgs.count m (rdJ p (s.k.J.take n)) =
      Msgs.count m (wrJ p (s.k.J.take n)) := by
  have := d_accounting hv h.toD n p
  rw [h0, CommMonoid.zero_add] at this
  rw [← Msgs.count_add, this]

/-- G5: every occurrence read from `p` was written at `p`, before it was read: at every
    prefix of the journal, the occurrences of `m` read from `p` are at most those written at
    `p`. -/
theorem c_read_written (hv : Valid4 M0) (h0 : ∀ p, pl M0 p = 0)
    {s : DEMState W X U (CName E0 X) (Msgs Msg)} (h : CReach ℓ M0 s) (n : Nat)
    (p : Endpoint (CName E0 X)) (m : Msg) :
    Msgs.count m (rdJ p (s.k.J.take n)) ≤ Msgs.count m (wrJ p (s.k.J.take n)) := by
  rw [← c_provenance hv h0 h n p m]
  exact Nat.le_add_left _ _

/-- G5 in the current state: the payload at `p` is what was written at `p` and not read. -/
theorem c_payload (hv : Valid4 M0) (h0 : ∀ p, pl M0 p = 0)
    {s : DEMState W X U (CName E0 X) (Msgs Msg)} (h : CReach ℓ M0 s) (p : Endpoint (CName E0 X))
    (m : Msg) :
    Msgs.count m (pl s.k.M p) + Msgs.count m (rdJ p s.k.J) = Msgs.count m (wrJ p s.k.J) := by
  have hV : ValidE ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s h.toD)
  have := c_provenance hv h0 h s.k.J.length p m
  rw [List.take_length] at this
  rw [← hV.2.2.1]
  exact this

end Provenance

end Entelia.CEM
