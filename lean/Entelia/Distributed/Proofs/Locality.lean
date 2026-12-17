/-
  Entelia Distributed Execution Model — Proofs: arrivals only on views (`spec/distributed.md`: restorable
  points and the Store's representation, exactness of the representation on views)

  A Store need keep the arrivals of a held right only at the endpoints of its view, and none
  for an ended right. Representations that agree on views have the same transitions, with
  the same appended records, to representations that agree on views; so a representation on
  views realizes the Distributed Execution Model exactly as a full one does.
-/

import Entelia.Distributed.Proofs.Representation
import Entelia.Distributed.Proofs.ViewOrigin

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

namespace Representation.AgreeOnViews

theorem refl (r : Representation W X U E C) : r.AgreeOnViews r :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩

theorem symm {r1 r2 : Representation W X U E C} (h : r1.AgreeOnViews r2) : r2.AgreeOnViews r1 :=
  ⟨h.current.symm, h.generation.symm, h.saved.symm, h.right.symm, h.issued.symm,
    fun c rt hr p hp => (h.arrivals c rt (by rw [h.right]; exact hr) p hp).symm⟩

theorem trans {r1 r2 r3 : Representation W X U E C} (h12 : r1.AgreeOnViews r2) (h23 : r2.AgreeOnViews r3) :
    r1.AgreeOnViews r3 :=
  ⟨h12.current.trans h23.current, h12.generation.trans h23.generation, h12.saved.trans h23.saved,
    h12.right.trans h23.right, h12.issued.trans h23.issued,
    fun c rt hr p hp => (h12.arrivals c rt hr p hp).trans (h23.arrivals c rt (by rw [← h12.right]; exact hr) p hp)⟩

end Representation.AgreeOnViews

/-- The full representation with the arrivals of the view relation at every endpoint. -/
def withJournalArrivals (M0 : RawState4 U E C) (r : Representation W X U E C) (s : DEMState W X U E C) :
    Representation W X U E C :=
  { r with arrivals := fun c p => match s.right c with
      | some rt => arrivals s.k.J rt.observedAt c (identities M0 s.k.J).channel p
      | none => 0 }

theorem represents_withJournalArrivals {r : Representation W X U E C} {s : DEMState W X U E C}
    (h : RepresentsOnViews M0 r s) : Represents M0 (withJournalArrivals M0 r s) s :=
  ⟨h.current, h.generation, h.saved, h.right, h.issued, fun c rt hr p _ => by
    simp only [withJournalArrivals, hr]⟩

theorem agree_withJournalArrivals {r : Representation W X U E C} {s : DEMState W X U E C}
    (h : RepresentsOnViews M0 r s) : r.AgreeOnViews (withJournalArrivals M0 r s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun c rt hr p hp => by
    have hs : s.right c = some rt := by rw [← h.right]; exact hr
    simp only [withJournalArrivals, hs]; exact h.arrivals c rt hs p hp⟩

theorem representsOnViews_of_agree {r rF : Representation W X U E C} {s : DEMState W X U E C}
    (hRI : RelatedInvariant ℓ M0 s) (hR : Represents M0 rF s) (hA : r.AgreeOnViews rF) :
    RepresentsOnViews M0 r s :=
  ⟨hA.current.trans hR.current, hA.generation.trans hR.generation, by rw [hA.saved]; exact hR.saved,
    hA.right.trans hR.right, hA.issued.trans hR.issued, fun c rt hr p hp => by
    rw [hA.arrivals c rt (by rw [hA.right, hR.right]; exact hr) p hp]
    exact hR.arrivals c rt hr p (held_view_live hRI hr hp)⟩

/-- A full representation of a reachable state represents it on views. -/
theorem representsOnViews_of_represents (hv : Valid4 M0) {r : Representation W X U E C} {s : DEMState W X U E C}
    (hs : DEMReachable ℓ M0 s) (hR : Represents M0 r s) : RepresentsOnViews M0 r s :=
  representsOnViews_of_agree (relatedInvariant_of_reachable hv hs) hR (.refl r)

/-! ## Representations that agree on views step together -/

/-- Arrivals extended by one record at an endpoint of a channel the record allocated: none. -/
theorem arrivalsStep_late {A : Endpoint E → C} {obs len : Nat} {cre : ExecutorIdentity U}
    {κ' : E → Option (ChannelIdentity E)} {r : Record U E C} {p : Endpoint E} {g i n : Nat}
    (h : κ' p.channel = some (.allocated g i n)) (hi : len < i) : arrivalsStep A obs len cre κ' r p = 0 := by
  unfold arrivalsStep
  rw [h]
  have : ¬ max obs (allocIndex (some (ChannelIdentity.allocated g i n) : Option (ChannelIdentity E))) ≤ len :=
    fun hle => absurd (Nat.le_trans (Nat.le_max_right _ _) hle) (by simp only [allocIndex]; omega)
  simp only [this, ite_false]

/-- Two representations that agree on views with a full representation of a reachable state
    have the same transitions, with the same appended records, to representations that
    agree on views. -/
theorem repStep_agree (hv : Valid4 M0) {s : DEMState W X U E C} {rF r1 r2 r1' : Representation W X U E C}
    {l : Label W X U E C} {o : Option (Record U E C)} (hs : DEMReachable ℓ M0 s) (hR : Represents M0 rF s)
    (h1 : r1.AgreeOnViews rF) (h2 : r2.AgreeOnViews rF) (h : RepStep ℓ r1 l o r1') :
    ∃ r2', RepStep ℓ r2 l o r2' ∧ r1'.AgreeOnViews r2' := by
  have hf := reachableFacts hv hs
  have h12 := h1.trans h2.symm
  have hcur : r1.current = summarize M0 s.k.J := h1.current.trans hR.current
  have hgen : r1.generation = s.k.η := h1.generation.trans hR.generation
  have hrs : r1.right = s.right := h1.right.trans hR.right
  have hlen : r1.current.length = s.k.J.length := by rw [hcur]; rfl
  -- agreement after a record is appended, given agreement of each new right's view
  have append : ∀ (rec : Record U E C) (right' : ExecutorIdentity U → Option (Right W X E C)),
      (∀ c rt', right' c = some rt' → ∀ p, rt'.view.owned p →
        match r1.right c with
        | some rt => arrivalsStep (r1.arrivals c) rt.observedAt r1.current.length c
            (summaryStep r1.current rec).identities.channel rec p = arrivalsStep (r2.arrivals c) rt.observedAt
            r1.current.length c (summaryStep r1.current rec).identities.channel rec p
        | none => r1.arrivals c p = r2.arrivals c p) →
      (representationAppend r1 rec right').AgreeOnViews (representationAppend r2 rec right') := by
    intro rec right' hA
    refine ⟨by simp only [representationAppend, h12.current], h12.generation,
      by simp only [representationAppend, h12.saved, h12.current], rfl, by simp only [representationAppend, h12.issued],
      fun c rt' hrt' p hp => ?_⟩
    have := hA c rt' hrt' p hp
    simp only [representationAppend, ← h12.right, ← h12.current]
    split
    · next rt hrt => simp only [hrt] at this; exact this
    · next hrt => simp only [hrt] at this; exact this
  cases h with
  | @acquire cre w x a hnone ha hex hx =>
    refine ⟨_, RepStep.acquire (a := a) (by rw [← h12.right]; exact hnone) (by rw [← h12.current]; exact ha)
      (by rw [← h12.current]; exact hex) (by rw [← h12.issued]; exact hx), ⟨h12.current, h12.generation, h12.saved, ?_, ?_, ?_⟩⟩
    · simp only [h12.right, h12.current, h12.generation]
    · simp only [h12.issued]
    · intro c rt hrt p hp
      by_cases hc : c = cre
      · subst hc; simp only [setAt_self]
      · simp only [setAt_ne _ _ hc] at hrt ⊢; exact h12.arrivals c rt hrt p hp
  | @release cre w x n obs Λ hown =>
    refine ⟨_, RepStep.release (by rw [← h12.right]; exact hown),
      ⟨h12.current, h12.generation, h12.saved, by simp only [h12.right], h12.issued, fun c rt hrt p hp => ?_⟩⟩
    by_cases hc : c = cre
    · subst hc; simp [setAt_self] at hrt
    · simp only [setAt_ne _ _ hc] at hrt; exact h12.arrivals c rt hrt p hp
  | @revoke cre =>
    refine ⟨_, RepStep.revoke,
      ⟨h12.current, h12.generation, h12.saved, by simp only [h12.right], h12.issued, fun c rt hrt p hp => ?_⟩⟩
    by_cases hc : c = cre
    · subst hc; simp [setAt_self] at hrt
    · simp only [setAt_ne _ _ hc] at hrt; exact h12.arrivals c rt hrt p hp
  | @restore i σ hsv =>
    exact ⟨_, RepStep.restore (by rw [← h12.saved]; exact hsv),
      ⟨rfl, by simp only [h12.generation], by simp only [h12.saved], rfl, h12.issued,
        fun _ _ hr => by simp at hr⟩⟩
  | @forget i hi =>
    exact ⟨_, RepStep.forget (by rw [← h12.current]; exact hi),
      ⟨h12.current, h12.generation, by simp only [h12.saved], h12.right, h12.issued, h12.arrivals⟩⟩
  | @commitEmpty cre w x n obs Λ a V rec hown ha hrep hsc =>
    refine ⟨_, RepStep.commitEmpty (by rw [← h12.right]; exact hown) (by rw [← h12.current]; exact ha) hrep
      (by rw [← h12.current, ← h12.generation]; exact hsc), ?_⟩
    rw [h12.right]
    refine append rec _ fun c rt' hrt' p hp => ?_
    by_cases hc : c = cre
    · subst hc
      simp only [setAt_self, Option.some.injEq] at hrt'; subst hrt'
      simp only [hown]
      simp only [arrivalsStep, h12.arrivals c _ hown p hp]
    · rw [setAt_ne _ _ hc, ← h12.right] at hrt'
      simp only [hrt', arrivalsStep, h12.arrivals c rt' hrt' p hp]
  | @commit cre w x n obs Λ lw a ρ t rv rec r' hown ha hlx hreal hsc hN =>
    have hagree : ∀ p, Λ.owned p → r1.arrivals cre p = r2.arrivals cre p := h12.arrivals cre _ hown
    refine ⟨_, RepStep.commit (by rw [← h12.right]; exact hown) (by rw [← h12.current]; exact ha) hlx
      (by rw [← h12.current]; exact ⟨realizationWalk_congr hlx.1.2 hagree hreal.1, hreal.2⟩)
      (by rw [← h12.current, ← h12.generation]; exact hsc) hN, ?_⟩
    rw [h12.right]
    refine append rec _ fun c rt' hrt' p hp => ?_
    by_cases hc : c = cre
    · subst hc
      rw [setAt_self] at hrt'
      simp only [hown]
      cases rv with
      | none => rw [show r' = none from hN] at hrt'; cases hrt'
      | some Λ' =>
        obtain ⟨Λ'', hupd, rfl⟩ := hN
        cases hrt'
        -- The Distributed Execution Model's view of this commit
        have hownS : s.right c = some ⟨w, x, n, Λ, obs⟩ := by rw [← hrs]; exact hown
        obtain ⟨hobs, hrel⟩ := hf.related.2 c _ hownS
        have hMs : r1.current.M = s.k.M := by rw [hcur]; exact hf.replay
        have hA : ∀ q, Λ.owned q → r1.arrivals c q = arrivals s.k.J obs c (identities M0 s.k.J).channel q :=
          fun q hq => (h1.arrivals c _ hown q hq).trans (represented_arrivals_view hR hf.related hownS q hq)
        have hReal : Realize ℓ M0 s.k a c obs lw t ρ :=
          (realize_iff_with hlx.1.2 hA).2 (by rw [← hMs]; exact hreal)
        have hCom : Commit ℓ M0 s.k a t ⟨applyPath s.k.M t, s.k.J ++ [rec], s.k.η⟩ :=
          (commit_iff_summary hf.replay).2 ⟨rec, by rw [← hcur, ← hgen]; exact hsc, rfl⟩
        have hid : (summaryStep r1.current rec).identities = identities M0 (s.k.J ++ [rec]) := by
          rw [hcur, ← summarize_append_single hf.legal]; rfl
        have ha' : (identities M0 s.k.J).executor a = some c := by
          have := ha; rw [hcur] at this; exact this
        rcases own_commit_view_origin hf.related.1 hobs hrel ha' hlx.1 hReal hCom
          hupd p hp with hp0 | ⟨g, i, m, hc', hi⟩
        · simp only [arrivalsStep, hagree p hp0]
        · rw [hid, arrivalsStep_late hc' (by rw [hlen]; exact hi), arrivalsStep_late hc' (by rw [hlen]; exact hi)]
    · rw [setAt_ne _ _ hc, ← h12.right] at hrt'
      simp only [hrt', arrivalsStep, h12.arrivals c rt' hrt' p hp]

/-! ## Exactness of the representation on views -/

/-- Exactness of the representation on views (completeness): every Distributed Execution Model transition of
    a reachable state represented on views is a `RepStep` of its representation, with the same appended
    record, to a representation on views of the target. -/
theorem representationOnViews_complete (hv : Valid4 M0) {s s' : DEMState W X U E C} {l : Label W X U E C}
    {r : Representation W X U E C} (hs : DEMReachable ℓ M0 s) (hR : RepresentsOnViews M0 r s)
    (h : DEMStep ℓ M0 s l s') :
    ∃ o r', RepStep ℓ r l o r' ∧ RepresentsOnViews M0 r' s' ∧
      ((∀ i, l ≠ .restore i) → s'.k.J = s.k.J ++ o.toList) := by
  have hRF := represents_withJournalArrivals hR
  obtain ⟨o, rF', hst, hRF', hJ⟩ := representation_complete hv hs hRF h
  obtain ⟨r', hst', hA⟩ := repStep_agree hv hs hRF (.refl _) (agree_withJournalArrivals hR) hst
  have hs' : DEMReachable ℓ M0 s' := StateMachine.Steps.trans hs (.single ⟨l, h⟩)
  exact ⟨o, r', hst', representsOnViews_of_agree (relatedInvariant_of_reachable hv hs') hRF' hA.symm, hJ⟩

/-- Exactness of the representation on views (soundness): every `RepStep` of a representation on views of a
    reachable state is a Distributed Execution Model transition of the state, with the same appended record,
    to a state the target represents on views. -/
theorem representationOnViews_sound (hv : Valid4 M0) {s : DEMState W X U E C} {l : Label W X U E C}
    {r r' : Representation W X U E C} {o : Option (Record U E C)} (hs : DEMReachable ℓ M0 s)
    (hR : RepresentsOnViews M0 r s) (h : RepStep ℓ r l o r') :
    ∃ s', DEMStep ℓ M0 s l s' ∧ RepresentsOnViews M0 r' s' ∧
      ((∀ i, l ≠ .restore i) → s'.k.J = s.k.J ++ o.toList) := by
  have hRF := represents_withJournalArrivals hR
  obtain ⟨rF', hst, hA⟩ := repStep_agree hv hs hRF (agree_withJournalArrivals hR) (.refl _) h
  obtain ⟨s', h', hRF', hJ⟩ := representation_sound hv hs hRF hst
  have hs' : DEMReachable ℓ M0 s' := StateMachine.Steps.trans hs (.single ⟨l, h'⟩)
  exact ⟨s', h', representsOnViews_of_agree (relatedInvariant_of_reachable hv hs') hRF' hA, hJ⟩

/-- Exactness of the representation on views (sufficiency): two reachable states with one representation on
    views have the same transitions, with the same appended records, to states with one representation
    on views. -/
theorem representationOnViews_sufficient (hv : Valid4 M0) {s1 s2 s1' : DEMState W X U E C}
    {l : Label W X U E C} {r : Representation W X U E C} (hs1 : DEMReachable ℓ M0 s1)
    (hs2 : DEMReachable ℓ M0 s2) (hR1 : RepresentsOnViews M0 r s1) (hR2 : RepresentsOnViews M0 r s2)
    (h : DEMStep ℓ M0 s1 l s1') :
    ∃ (s2' : DEMState W X U E C) (r' : Representation W X U E C) (o : Option (Record U E C)),
      DEMStep ℓ M0 s2 l s2' ∧ RepresentsOnViews M0 r' s1' ∧ RepresentsOnViews M0 r' s2' ∧
      ((∀ i, l ≠ .restore i) → s1'.k.J = s1.k.J ++ o.toList ∧ s2'.k.J = s2.k.J ++ o.toList) := by
  obtain ⟨o, r', hst, hR1', hJ1⟩ := representationOnViews_complete hv hs1 hR1 h
  obtain ⟨s2', h2, hR2', hJ2⟩ := representationOnViews_sound hv hs2 hR2 hst
  exact ⟨s2', r', o, h2, hR1', hR2', fun hl => ⟨hJ1 hl, hJ2 hl⟩⟩

/-- Every reachable state is represented on views. -/
theorem representedOnViews_of_reachable (hv : Valid4 M0) {s : DEMState W X U E C} (hs : DEMReachable ℓ M0 s) :
    ∃ r : Representation W X U E C, RepresentsOnViews M0 r s :=
  let ⟨r, hR⟩ := represented_of_reachable hv hs
  ⟨r, representsOnViews_of_represents hv hs hR⟩

/-- An ended right's arrivals are not needed: a representation on views of a state where
    `cre` holds no right stays one when the arrivals of `cre` are replaced. -/
theorem representsOnViews_drop_arrivals {r : Representation W X U E C} {s : DEMState W X U E C}
    (hR : RepresentsOnViews M0 r s) {cre : ExecutorIdentity U} (hn : s.right cre = none) (A : Endpoint E → C) :
    RepresentsOnViews M0 { r with arrivals := setAt r.arrivals cre A } s :=
  ⟨hR.current, hR.generation, hR.saved, hR.right, hR.issued, fun c rt hr p hp => by
    by_cases hc : c = cre
    · subst hc; rw [hn] at hr; cases hr
    · simp only [setAt_ne _ _ hc]; exact hR.arrivals c rt hr p hp⟩

end Entelia.Distributed
