/-
  Entelia Distributed Execution Model — Proofs: arrivals without the journal (`spec/distributed.md`:
  restorable points and the Store's representation)

  The accumulated arrivals are exactly the view relation's after every appended record, for every endpoint
  whose channel is live; and a realization reads arrivals only on the endpoints the local
  execution knows, so accumulated arrivals that agree with the view relation's on the view give the same
  realizations.
-/

import Entelia.Distributed.Arrivals
import Entelia.Distributed.Proofs.OwnCommits

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-! ## The accumulated arrivals are the view relation's -/

theorem identitiesPath_channel_initial {g i : Nat} {f e0 : E} :
    ∀ {n : Nat} {ι : Identities U E} {w : List (GlobalStep U E C)},
      (identitiesPath g i n ι w).channel f = some (.initial e0) → ι.channel f = some (.initial e0)
  | _, _, [], h => h
  | n, ι, t :: w, h => by
    have h1 := identitiesPath_channel_initial (w := w) h
    cases t with
    | spawn a b v e σ =>
      simp only [identitiesStep, updateAt] at h1; split at h1
      · cases h1
      · exact h1
    | duplicate a b q e σ =>
      simp only [identitiesStep, updateAt] at h1; split at h1
      · cases h1
      · exact h1
    | close e =>
      simp only [identitiesStep, updateAt] at h1; split at h1
      · cases h1
      · exact h1
    | compute => exact h1
    | write => exact h1
    | read => exact h1
    | transfer => exact h1
    | terminate b =>
      simp only [identitiesStep] at h1; exact h1

/-- A live channel whose allocation is no later than the journal before `r` had the same
    allocation before `r`. -/
theorem allocIndex_append_single {J : List (Record U E C)} {r : Record U E C} {e : E} {c : ChannelIdentity E}
    (h : (identities M0 (J ++ [r])).channel e = some c) (hle : allocIndex (some c) ≤ J.length) :
    allocIndex ((identities M0 J).channel e) = allocIndex (some c) := by
  rw [identities_append_single] at h
  cases c with
  | initial e0 => rw [identitiesPath_channel_initial h]
  | allocated g' i' n' =>
    rcases identitiesPath_channel_allocated h with h1 | ⟨_, rfl, _⟩
    · rw [h1]
    · exact absurd hle (Nat.not_succ_le_self _)

/-- Restorable points and the Store's representation: the accumulated arrivals of an endpoint whose channel
is live after `r` are the view relation's. -/
theorem arrivals_append_single {J : List (Record U E C)} (r : Record U E C) (obs : Nat) (cre : ExecutorIdentity U)
    {p : Endpoint E} (hlive : ((identities M0 (J ++ [r])).channel p.channel).isSome) :
    arrivals (J ++ [r]) obs cre (identities M0 (J ++ [r])).channel p =
      arrivalsStep (fun q => arrivals J obs cre (identities M0 J).channel q) obs J.length cre
        (identities M0 (J ++ [r])).channel r p := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hlive
  unfold arrivalsStep
  split
  · next hle =>
    rw [hc] at hle
    have hκ := allocIndex_append_single hc (Nat.le_trans (Nat.le_max_right _ _) hle)
    rw [arrivals_snoc _ _ _ _ _ _ (by rw [hc]; exact hle)]
    congr 1
    unfold arrivals; rw [hc, ← hκ]
  · next hgt =>
    unfold arrivals
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl

/-! ## A realization reads arrivals only on the view -/

/-- The realization walk depends on the arrivals only at the endpoints of the local view
    reached so far. -/
theorem realizationWalk_congr {a : U} :
    ∀ {Λ : LocalView E C} {lw : List (LocalStep E C)} {res : Option (LocalView E C)} {ρ ρn : E → E}
      {α1 α2 : Endpoint E → C} {w : List (GlobalStep U E C)},
      LocalExecutionPath ℓ Λ lw res → (∀ p, Λ.owned p → α1 p = α2 p) →
      RealizationWalk a ρ α1 lw w ρn → RealizationWalk a ρ α2 lw w ρn
  | _, [], _, _, _, _, _, w, _, _, h => by cases w <;> exact h
  | _, _ :: _, _, _, _, _, _, [], _, _, h => absurd h (by simp [RealizationWalk])
  | Λ, s :: lw, res, ρ, ρn, α1, α2, t :: w, hp, hα, h => by
    obtain ⟨hl, hrest⟩ := hp
    obtain ⟨ρ1, α1', hs, hw⟩ := realizationWalk_cons.1 h
    refine realizationWalk_cons.2 ?_
    cases s with
    | compute d' =>
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, realizationWalk_congr hrest hα hw⟩
    | write p d v =>
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, realizationWalk_congr hrest hα hw⟩
    | read p u v =>
      obtain ⟨rfl, rfl, rfl⟩ := hs
      refine ⟨_, _, ⟨by rw [hα p hl.1], rfl, rfl⟩, realizationWalk_congr hrest hα hw⟩
    | spawn v e σ =>
      obtain ⟨c, e', rfl, rfl, rfl⟩ := hs
      refine ⟨_, _, ⟨c, e', rfl, rfl, rfl⟩, realizationWalk_congr hrest ?_ hw⟩
      intro r hr
      simp only [zeroAt]; split
      · rfl
      · next hne =>
        rcases hr with hr | rfl
        · exact hα r hr
        · exact absurd rfl hne
    | duplicate q f σ =>
      obtain ⟨c, f', rfl, rfl, rfl⟩ := hs
      refine ⟨_, _, ⟨c, f', rfl, rfl, rfl⟩, realizationWalk_congr hrest ?_ hw⟩
      intro r hr
      simp only [zeroAt]; split
      · rfl
      · next hne =>
        rcases hr with (hr | rfl) | ⟨rfl, _⟩
        · exact hα r hr
        · exact absurd rfl hne
        · exact absurd rfl hne
    | transfer p q =>
      obtain ⟨c, rfl, rfl, rfl⟩ := hs
      exact ⟨_, _, ⟨c, rfl, rfl, rfl⟩, realizationWalk_congr hrest (fun r hr => hα r hr.1) hw⟩
    | close e =>
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, realizationWalk_congr hrest (fun r hr => hα r hr.1) hw⟩
    | terminate =>
      obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain ⟨rfl, _⟩ := hrest
      refine ⟨_, _, ⟨rfl, rfl, rfl⟩, ?_⟩
      cases w <;> exact hw

/-- Restorable points and the Store's representation: with accumulated arrivals that agree with the view
    relation's on the view, a realization is exactly a realization read from them and the current state. -/
theorem realize_iff_with {k : EMState U E C} {a : U} {cre : ExecutorIdentity U} {obs : Nat}
    {Λ : LocalView E C} {lw : List (LocalStep E C)} {res : Option (LocalView E C)}
    {A : Endpoint E → C} {w : List (GlobalStep U E C)} {ρ : E → E}
    (hp : LocalExecutionPath ℓ Λ lw res)
    (hA : ∀ p, Λ.owned p → A p = arrivals k.J obs cre (identities M0 k.J).channel p) :
    Realize ℓ M0 k a cre obs lw w ρ ↔ RealizeWith ℓ k.M A a lw w ρ :=
  ⟨fun ⟨hw, hx⟩ => ⟨realizationWalk_congr hp (fun p hq => (hA p hq).symm) hw, hx⟩,
   fun ⟨hw, hx⟩ => ⟨realizationWalk_congr hp hA hw, hx⟩⟩

end Entelia.Distributed
