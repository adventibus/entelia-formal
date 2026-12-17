/-
  Entelia Distributed Execution Model — Proofs: the Store's representation realizes the Distributed
  Execution Model (`spec/distributed.md`: restorable points and the Store's representation: exactness of the
  representation)

  For a reachable Distributed Execution Model state `s` represented by `r`:
  - completeness: every Distributed Execution Model transition of `s` is a `RepStep` of `r` with the same
    label, to a representation of its target, appending the same record;
  - soundness: every `RepStep` of `r` is a Distributed Execution Model transition of `s` with the same
    label, to a state its target represents, appending the same record.
  `RepStep` reads no journal, so the Distributed Execution Model is realized by a Store that keeps the
  representation and not the journal. Two reachable states with one representation have the same
  transitions, observable results and target representations (sufficiency).
-/

import Entelia.Distributed.Representation
import Entelia.Distributed.Proofs.Arrivals
import Entelia.Distributed.Proofs.Restorable
import Entelia.Distributed.Proofs.Simulation
import Entelia.Execution.Proofs.Summary

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-! ## Lemmas -/

/-- A channel identity after `r` allocated no later than the journal before `r` is the one
    before `r`. -/
theorem channel_append_single_old {J : List (Record U E C)} {r : Record U E C} {e : E} {c : ChannelIdentity E}
    (h : (identities M0 (J ++ [r])).channel e = some c) (hle : allocIndex (some c) ≤ J.length) :
    (identities M0 J).channel e = some c := by
  rw [identities_append_single] at h
  cases c with
  | initial e0 => exact identitiesPath_channel_initial h
  | allocated g' i' n' =>
    rcases identitiesPath_channel_allocated h with h1 | ⟨_, rfl, _⟩
    · exact h1
    · exact absurd hle (Nat.not_succ_le_self _)

/-- The facts of a reachable state used below. -/
structure ReachableFacts (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s : DEMState W X U E C) : Prop where
  legal : LegalHistory ℓ M0 s.k.J
  replay : replay M0 s.k.J = s.k.M
  related : RelatedInvariant ℓ M0 s
  forgotten : ForgottenWithin s

theorem reachableFacts (hv : Valid4 M0) {s : DEMState W X U E C} (hs : DEMReachable ℓ M0 s) :
    ReachableFacts ℓ M0 s :=
  have hk := reach_legalHistory (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) s hs)
  ⟨hk.1, hk.2.1, relatedInvariant_of_reachable hv hs, forgottenWithin_of_reachable hs⟩

/-- The endpoints of a held view have live channels. -/
theorem held_view_live {s : DEMState W X U E C} (hRI : RelatedInvariant ℓ M0 s) {cre : ExecutorIdentity U}
    {rt : Right W X E C} (hr : s.right cre = some rt) {p : Endpoint E} (hp : rt.view.owned p) :
    ((identities M0 s.k.J).channel p.channel).isSome := by
  obtain ⟨hV, hR⟩ := hRI
  obtain ⟨_, ⟨a, _, _, hown⟩⟩ := hR cre rt hr
  have hL : p.channel ∈ s.k.M.1.L := ownerOf_isSome.1 (by rw [(hown p hp).1]; rfl)
  exact (hV.2.2.2.2.2.2.1 p.channel).2 hL

/-- The represented arrivals agree with the view relation's on a held view. -/
theorem represented_arrivals_view {r : Representation W X U E C} {s : DEMState W X U E C}
    (hR : Represents M0 r s) (hRI : RelatedInvariant ℓ M0 s) {cre : ExecutorIdentity U} {rt : Right W X E C}
    (hr : s.right cre = some rt) :
    ∀ p, rt.view.owned p → r.arrivals cre p = arrivals s.k.J rt.observedAt cre (identities M0 s.k.J).channel p :=
  fun p hp => hR.arrivals cre rt hr p (held_view_live hRI hr hp)

/-! ## Appending a record -/

/-- The representation of a state whose journal is extended by `rec`. -/
theorem represents_append {r : Representation W X U E C} {s s' : DEMState W X U E C} {rec : Record U E C}
    {right' : ExecutorIdentity U → Option (Right W X E C)}
    (hR : Represents M0 r s) (hJ : LegalHistory ℓ M0 s.k.J) (hF : ForgottenWithin s)
    (hJ' : s'.k.J = s.k.J ++ [rec]) (hη : s'.k.η = s.k.η) (hfor : s'.forgotten = s.forgotten)
    (hiss : s'.issued = s.issued) (hright : s'.right = right')
    (hobs : ∀ c rt', right' c = some rt' → ∃ rt, s.right c = some rt ∧ rt.observedAt = rt'.observedAt) :
    Represents M0 (representationAppend r rec right') s' := by
  have hcur : summaryStep r.current rec = summarize M0 s'.k.J := by
    rw [hR.current, hJ', summarize_append_single hJ]
  have hlen : r.current.length = s.k.J.length := by rw [hR.current]; rfl
  refine ⟨hcur, by simp only [representationAppend]; rw [hR.generation, hη], fun i => ?_, hright.symm,
    by simp only [representationAppend]; rw [hR.issued, hiss], ?_⟩
  · -- saved
    simp only [representationAppend, hlen, hfor, hJ', List.length_append, List.length_singleton]
    by_cases hi : i = s.k.J.length + 1
    · subst hi
      simp only [setAt_self]
      refine ⟨fun _ => ?_, fun hn => absurd ⟨Nat.le_refl _, fun hf => absurd (hF _ hf) (by omega)⟩ hn⟩
      rw [List.take_of_length_le (by simp), ← hJ', ← hcur]
    · simp only [setAt_ne _ _ hi]
      have hiff : (i ≤ s.k.J.length + 1 ∧ ¬ s.forgotten i) ↔ (i ≤ s.k.J.length ∧ ¬ s.forgotten i) :=
        ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨Nat.le_succ_of_le h1, h2⟩⟩
      refine ⟨fun h => ?_, fun h => (hR.saved i).2 (fun h' => h (hiff.2 h'))⟩
      rw [(hR.saved i).1 (hiff.1 h), List.take_append_of_le_length (hiff.1 h).1]
  · -- arrivals
    intro c rt' hrt' p hlive
    rw [hright] at hrt'
    obtain ⟨rt, hrt, hob⟩ := hobs c rt' hrt'
    have hrr : r.right c = some rt := by rw [hR.right]; exact hrt
    have hid : (summaryStep r.current rec).identities = identities M0 s'.k.J := by rw [hcur]; rfl
    simp only [representationAppend, hrr, hid, hlen]
    rw [hJ'] at hlive ⊢
    rw [hJ'] at hid
    rw [arrivals_append_single rec _ c hlive, ← hob]
    unfold arrivalsStep
    split
    · next hle =>
      obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 hlive
      rw [hc0] at hle
      have hold := channel_append_single_old hc0 (Nat.le_trans (Nat.le_max_right _ _) hle)
      rw [hR.arrivals c rt hrt p (by rw [hold]; rfl)]
    · rfl

/-! ## The other transitions -/

theorem represents_acquire {r : Representation W X U E C} {s : DEMState W X U E C} (hR : Represents M0 r s)
    (hMs : r.current.M = s.k.M) (hlen : r.current.length = s.k.J.length)
    (cre : ExecutorIdentity U) (w : W) (x : X) (a : U) :
    Represents M0
      { r with right := setAt r.right cre (some ⟨w, x, 0, observe ⟨r.current.M, [], r.generation⟩ a, r.current.length⟩),
               issued := fun y => r.issued y ∨ y = x,
               arrivals := setAt r.arrivals cre (fun _ => 0) }
      { s with right := setAt s.right cre (some ⟨w, x, 0, observe s.k a, s.k.J.length⟩),
               issued := fun y => s.issued y ∨ y = x } := by
  refine ⟨hR.current, hR.generation, hR.saved, ?_, by simp only [hR.issued], ?_⟩
  · have : observe ⟨r.current.M, [], r.generation⟩ a = observe s.k a := by simp only [observe, hMs]
    simp only [hR.right, hlen, this]
  · intro c rt hrt p hlive
    by_cases hc : c = cre
    · subst hc
      simp only [setAt_self, Option.some.injEq] at hrt; subst hrt
      simp only [setAt_self]; exact (arrivals_from_length _ _ _ _).symm
    · simp only [setAt_ne _ _ hc] at hrt ⊢; exact hR.arrivals c rt hrt p hlive

theorem represents_end {r : Representation W X U E C} {s : DEMState W X U E C} (hR : Represents M0 r s)
    (cre : ExecutorIdentity U) :
    Represents M0 { r with right := setAt r.right cre none } { s with right := setAt s.right cre none } := by
  refine ⟨hR.current, hR.generation, hR.saved, by simp only [hR.right], hR.issued, ?_⟩
  intro c rt hrt p hlive
  by_cases hc : c = cre
  · subst hc; simp [setAt_self] at hrt
  · simp only [setAt_ne _ _ hc] at hrt; exact hR.arrivals c rt hrt p hlive

theorem represents_restore {r : Representation W X U E C} {s : DEMState W X U E C} (hR : Represents M0 r s)
    {i : Nat} (hi : i ≤ s.k.J.length) (hnf : ¬ s.forgotten i) {σ : Summary U E C} (hsv : r.saved i = some σ) :
    Represents M0
      ({ current := σ, generation := r.generation + 1,
         saved := fun j => if j ≤ i then r.saved j else none,
         right := fun _ => none, issued := r.issued, arrivals := r.arrivals } : Representation W X U E C)
      ({ k := ⟨replay M0 (s.k.J.take i), s.k.J.take i, s.k.η + 1⟩, right := fun _ => none,
         issued := s.issued, forgotten := fun f => s.forgotten f ∧ f < i } : DEMState W X U E C) := by
  have hσ : σ = summarize M0 (s.k.J.take i) := by
    rw [(hR.saved i).1 ⟨hi, hnf⟩] at hsv; exact (Option.some.inj hsv).symm
  refine ⟨hσ, by simp only [hR.generation], fun j => ?_, rfl, hR.issued, fun _ _ hr => by simp at hr⟩
  simp only [List.length_take, Nat.le_min]
  by_cases hji : j ≤ i
  · simp only [hji, if_true, true_and]
    have hjJ : j ≤ s.k.J.length := Nat.le_trans hji hi
    refine ⟨fun ⟨_, hn⟩ => ?_, fun hn => (hR.saved j).2 fun ⟨_, hf'⟩ => hn ⟨hjJ, fun ⟨hfj, _⟩ => hf' hfj⟩⟩
    have hnf' : ¬ s.forgotten j := by
      intro hfj
      rcases Nat.lt_or_ge j i with hlt | hge
      · exact hn ⟨hfj, hlt⟩
      · have hij : j = i := by omega
        exact hnf (hij ▸ hfj)
    rw [(hR.saved j).1 ⟨hjJ, hnf'⟩, List.take_take, Nat.min_eq_left hji]
  · simp only [hji, if_false, false_and, not_false_eq_true, implies_true, and_true]
    exact False.elim

theorem represents_forget {r : Representation W X U E C} {s : DEMState W X U E C} (hR : Represents M0 r s) (i : Nat) :
    Represents M0 { r with saved := setAt r.saved i none }
      { s with forgotten := fun f => s.forgotten f ∨ f = i } := by
  refine ⟨hR.current, hR.generation, fun j => ?_, hR.right, hR.issued, hR.arrivals⟩
  by_cases hji : j = i
  · subst hji
    exact ⟨fun ⟨_, hn⟩ => absurd (Or.inr rfl) hn, fun _ => setAt_self _ _ _⟩
  · simp only [setAt_ne _ _ hji, not_or]
    exact ⟨fun ⟨hj, hn, _⟩ => (hR.saved j).1 ⟨hj, hn⟩,
      fun h => (hR.saved j).2 fun ⟨hj, hn⟩ => h ⟨hj, hn, hji⟩⟩

/-- The rights after a commit keep the observation positions of the rights before it. -/
theorem nextRight_observed {s : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
    {Λ : LocalView E C} {ρ : E → E} {rv : Option (LocalView E C)} {r' : Option (Right W X E C)}
    (hown : s.right cre = some ⟨w, x, n, Λ, obs⟩) (hN : NextRight w x n obs ρ rv r') :
    ∀ c rt', setAt s.right cre r' c = some rt' → ∃ rt, s.right c = some rt ∧ rt.observedAt = rt'.observedAt := by
  intro c rt' hrt'
  by_cases hcc : c = cre
  · subst hcc; simp only [setAt_self] at hrt'
    rcases nextRight_cases hN with h0 | ⟨Λ'', h1⟩
    · rw [h0] at hrt'; cases hrt'
    · rw [h1] at hrt'; cases hrt'; exact ⟨_, hown, rfl⟩
  · simp only [setAt_ne _ _ hcc] at hrt'; exact ⟨rt', hrt', rfl⟩

theorem emptyRight_observed {s : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
    {Λ : LocalView E C} (hown : s.right cre = some ⟨w, x, n, Λ, obs⟩) :
    ∀ c rt', setAt s.right cre (some ⟨w, x, n + 1, Λ, obs⟩) c = some rt' →
      ∃ rt, s.right c = some rt ∧ rt.observedAt = rt'.observedAt := by
  intro c rt' hrt'
  by_cases hcc : c = cre
  · subst hcc; simp only [setAt_self, Option.some.injEq] at hrt'; subst hrt'; exact ⟨_, hown, rfl⟩
  · simp only [setAt_ne _ _ hcc] at hrt'; exact ⟨rt', hrt', rfl⟩

/-! ## Completeness -/

/-- Exactness of the representation (completeness): every Distributed Execution Model transition of a
    reachable represented state is a `RepStep` of its representation, with the same label and appended
    record, to a representation of the target. -/
theorem representation_complete (hv : Valid4 M0) {s s' : DEMState W X U E C} {l : Label W X U E C}
    {r : Representation W X U E C} (hs : DEMReachable ℓ M0 s) (hR : Represents M0 r s)
    (h : DEMStep ℓ M0 s l s') :
    ∃ o r', RepStep ℓ r l o r' ∧ Represents M0 r' s' ∧ ((∀ i, l ≠ .restore i) → s'.k.J = s.k.J ++ o.toList) := by
  have hf := reachableFacts hv hs
  have hids : r.current.identities = identities M0 s.k.J := by rw [hR.current]; rfl
  have hMs : r.current.M = s.k.M := by rw [hR.current]; exact hf.replay
  have hlen : r.current.length = s.k.J.length := by rw [hR.current]; rfl
  cases h with
  | @acquire cre w x a hnone ha hex hx =>
    exact ⟨none, _, RepStep.acquire (a := a) (by rw [hR.right]; exact hnone) (by rw [hids]; exact ha)
      (by rw [hR.current]; exact (executable_iff_summary hf.replay).1 hex) (by rw [hR.issued]; exact hx),
      represents_acquire hR hMs hlen cre w x a, fun _ => by simp⟩
  | @release cre w x n obs Λ hown =>
    exact ⟨none, _, RepStep.release (by rw [hR.right]; exact hown), represents_end hR cre, fun _ => by simp⟩
  | @revoke cre =>
    exact ⟨none, _, RepStep.revoke, represents_end hR cre, fun _ => by simp⟩
  | @commit cre w x n obs Λ lw a ρ t rv k' r' hown ha hlx hreal hc hN =>
    obtain ⟨rec, hsc, rfl⟩ := (commit_iff_summary hf.replay).1 hc
    have hreal' := (realize_iff_with hlx.1.2 (represented_arrivals_view hR hf.related hown)).1 hreal
    refine ⟨some rec, _, RepStep.commit (by rw [hR.right]; exact hown) (by rw [hids]; exact ha) hlx
      (by rw [hMs]; exact hreal') (by rw [hR.current, hR.generation]; exact hsc) hN, ?_, fun _ => rfl⟩
    exact represents_append hR hf.legal hf.forgotten rfl rfl rfl rfl (by simp only [hR.right])
      (by rw [hR.right]; exact nextRight_observed hown hN)
  | @commitEmpty cre w x n obs Λ a V k' hown ha hrep hce =>
    obtain ⟨rec, hsc, rfl⟩ := (emptyCommit_iff_summary hf.replay).1 hce
    refine ⟨some rec, _, RepStep.commitEmpty (by rw [hR.right]; exact hown) (by rw [hids]; exact ha) hrep
      (by rw [hR.current, hR.generation]; exact hsc), ?_, fun _ => rfl⟩
    exact represents_append hR hf.legal hf.forgotten rfl rfl rfl rfl (by simp only [hR.right])
      (by rw [hR.right]; exact emptyRight_observed hown)
  | @restore i k' hres hnf =>
    have hsv := (hR.saved i).1 ⟨hres.1, hnf⟩
    obtain ⟨hi, rfl⟩ := hres
    exact ⟨none, _, RepStep.restore hsv, represents_restore hR hi hnf hsv, fun hl => absurd rfl (hl i)⟩
  | @forget i hi =>
    exact ⟨none, _, RepStep.forget (by rw [hlen]; exact hi), represents_forget hR i, fun _ => by simp⟩

/-! ## Soundness -/

/-- Exactness of the representation (soundness): every `RepStep` of the representation of a reachable state
    is a Distributed Execution Model transition of the state, with the same label and appended record, to a
    state the target represents. -/
theorem representation_sound (hv : Valid4 M0) {s : DEMState W X U E C} {l : Label W X U E C}
    {r r' : Representation W X U E C} {o : Option (Record U E C)} (hs : DEMReachable ℓ M0 s)
    (hR : Represents M0 r s) (h : RepStep ℓ r l o r') :
    ∃ s', DEMStep ℓ M0 s l s' ∧ Represents M0 r' s' ∧ ((∀ i, l ≠ .restore i) → s'.k.J = s.k.J ++ o.toList) := by
  have hf := reachableFacts hv hs
  have hids : r.current.identities = identities M0 s.k.J := by rw [hR.current]; rfl
  have hMs : r.current.M = s.k.M := by rw [hR.current]; exact hf.replay
  have hlen : r.current.length = s.k.J.length := by rw [hR.current]; rfl
  cases h with
  | @acquire cre w x a hnone ha hex hx =>
    refine ⟨_, DEMStep.acquire (a := a) (by rw [← hR.right]; exact hnone) (by rw [← hids]; exact ha)
      ((executable_iff_summary hf.replay).2 (by rw [← hR.current]; exact hex)) (by rw [← hR.issued]; exact hx),
      represents_acquire hR hMs hlen cre w x a, fun _ => by simp⟩
  | @release cre w x n obs Λ hown =>
    exact ⟨_, DEMStep.release (by rw [← hR.right]; exact hown), represents_end hR cre, fun _ => by simp⟩
  | @revoke cre =>
    exact ⟨_, DEMStep.revoke, represents_end hR cre, fun _ => by simp⟩
  | @commit cre w x n obs Λ lw a ρ t rv rec r' hown ha hlx hreal hsc hN =>
    have hown' : s.right cre = some ⟨w, x, n, Λ, obs⟩ := by rw [← hR.right]; exact hown
    have hreal' := (realize_iff_with hlx.1.2 (represented_arrivals_view hR hf.related hown')).2
      (by rw [← hMs]; exact hreal)
    have hc := (commit_iff_summary (k' := ⟨applyPath s.k.M t, s.k.J ++ [rec], s.k.η⟩) hf.replay).2
      ⟨rec, by rw [← hR.current, ← hR.generation]; exact hsc, rfl⟩
    refine ⟨_, DEMStep.commit hown' (by rw [← hids]; exact ha) hlx hreal' hc hN, ?_, fun _ => rfl⟩
    exact represents_append hR hf.legal hf.forgotten rfl rfl rfl rfl (by simp only [hR.right])
      (by rw [hR.right]; exact nextRight_observed hown' hN)
  | @commitEmpty cre w x n obs Λ a V rec hown ha hrep hsc =>
    have hown' : s.right cre = some ⟨w, x, n, Λ, obs⟩ := by rw [← hR.right]; exact hown
    have hce := (emptyCommit_iff_summary (k' := ⟨s.k.M, s.k.J ++ [rec], s.k.η⟩) (V := V) hf.replay).2
      ⟨rec, by rw [← hR.current, ← hR.generation]; exact hsc, rfl⟩
    refine ⟨_, DEMStep.commitEmpty hown' (by rw [← hids]; exact ha) hrep hce, ?_, fun _ => rfl⟩
    exact represents_append hR hf.legal hf.forgotten rfl rfl rfl rfl (by simp only [hR.right])
      (by rw [hR.right]; exact emptyRight_observed hown')
  | @restore i σ hsv =>
    have hi : i ≤ s.k.J.length := by
      refine Decidable.byContradiction fun hn => ?_
      rw [(hR.saved i).2 (fun h => hn h.1)] at hsv; cases hsv
    have hnf : ¬ s.forgotten i := by
      intro hfi
      rw [(hR.saved i).2 (fun h => h.2 hfi)] at hsv; cases hsv
    exact ⟨_, DEMStep.restore ⟨hi, rfl⟩ hnf, represents_restore hR hi hnf hsv, fun hl => absurd rfl (hl i)⟩
  | @forget i hi =>
    exact ⟨_, DEMStep.forget (by rw [← hlen]; exact hi), represents_forget hR i, fun _ => by simp⟩

/-! ## Sufficiency -/

/-- Exactness of the representation (sufficiency): two reachable states with one representation have the same
    transitions, with the same appended records, to states with one representation. -/
theorem representation_sufficient (hv : Valid4 M0) {s1 s2 s1' : DEMState W X U E C} {l : Label W X U E C}
    {r : Representation W X U E C} (hs1 : DEMReachable ℓ M0 s1) (hs2 : DEMReachable ℓ M0 s2)
    (hR1 : Represents M0 r s1) (hR2 : Represents M0 r s2) (h : DEMStep ℓ M0 s1 l s1') :
    ∃ (s2' : DEMState W X U E C) (r' : Representation W X U E C) (o : Option (Record U E C)), DEMStep ℓ M0 s2 l s2' ∧ Represents M0 r' s1' ∧ Represents M0 r' s2' ∧
      ((∀ i, l ≠ .restore i) → s1'.k.J = s1.k.J ++ o.toList ∧ s2'.k.J = s2.k.J ++ o.toList) := by
  obtain ⟨o, r', hst, hR1', hJ1⟩ := representation_complete hv hs1 hR1 h
  obtain ⟨s2', h2, hR2', hJ2⟩ := representation_sound hv hs2 hR2 hst
  exact ⟨s2', r', o, h2, hR1', hR2', fun hl => ⟨hJ1 hl, hJ2 hl⟩⟩

/-- Restorable points and the Store's representation: the initial state is represented. -/
theorem represents_init : Represents M0 (representationInit (W := W) (X := X) M0) (distributedInit M0) := by
  refine ⟨rfl, rfl, fun i => ?_, rfl, rfl, fun _ _ hr => by simp [distributedInit] at hr⟩
  simp only [representationInit, distributedInit, init, List.length_nil, Nat.le_zero, not_false_eq_true,
    and_true, List.take_nil]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

/-- Restorable points and the Store's representation: `Executable_DEM` read from the representation. -/
theorem executable_dem_iff_representation {r : Representation W X U E C} {s : DEMState W X U E C}
    (hR : Represents M0 r s) (hM : replay M0 s.k.J = s.k.M) {a : U} {cre : ExecutorIdentity U} :
    (Executable M0 s.k a ∧ s.right cre = none) ↔ (SummaryExecutable r.current a ∧ r.right cre = none) := by
  rw [executable_iff_summary hM, hR.current, hR.right]

/-- Restorable points and the Store's representation: every reachable state is represented. -/
theorem represented_of_reachable (hv : Valid4 M0) {s : DEMState W X U E C} (hs : DEMReachable ℓ M0 s) :
    ∃ r : Representation W X U E C, Represents M0 r s := by
  suffices h : ∀ s1 s2 : DEMState W X U E C, (distributed ℓ M0).Steps s1 s2 → DEMReachable ℓ M0 s1 →
      (∃ r : Representation W X U E C, Represents M0 r s1) → ∃ r : Representation W X U E C, Represents M0 r s2 from
    h _ _ hs (.refl _) ⟨_, represents_init⟩
  intro s1 s2 hst
  induction hst with
  | refl => exact fun _ h => h
  | step hst _ ih =>
    intro hr1 ⟨r1, hR1⟩
    obtain ⟨l, hst⟩ := hst
    obtain ⟨_, r2, _, hR2, _⟩ := representation_complete hv hr1 hR1 hst
    exact ih (StateMachine.Steps.trans hr1 (.single ⟨l, hst⟩)) ⟨r2, hR2⟩

/-- What the Store keeps: when every point below the current one is forgotten, the representation keeps
    one saved summary, the current one. -/
theorem saved_only_current {r : Representation W X U E C} {s : DEMState W X U E C} (hR : Represents M0 r s)
    (hF : ∀ i, i < s.k.J.length → s.forgotten i) (hn : ¬ s.forgotten s.k.J.length) (i : Nat) :
    r.saved i = if i = s.k.J.length then some (summarize M0 s.k.J) else none := by
  split
  · next h => subst h; rw [(hR.saved _).1 ⟨Nat.le_refl _, hn⟩, List.take_length]
  · next h =>
    refine (hR.saved i).2 fun ⟨hi, hni⟩ => hni (hF i ?_)
    omega

end Entelia.Distributed
