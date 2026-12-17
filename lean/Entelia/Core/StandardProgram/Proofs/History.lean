/-
  Entelia-Core — Proofs: the Standard Program Model over a run's history (`spec/core.md`: the program
  guarantees)

  For an executor of the conforming set `A` created with a state of the Standard Program's
  type `τ`: in every state of a run, restores included, its data decodes to a state reached
  from its initial state by the expansion of its history, a path of handler and transition
  edges (`history_expansion`). Program transition integrity over the run (`history_follows_graph`,
  `history_refines`) and program invariant preservation (`history_preserves_invariant`) follow. The proof is
  stability and preservation of types's (`CEM/Proofs/Stability.lean`), with the expansion of each commit
  (`commit_expansion`) in place of clause 3, and the right's view holding the executor's data (Distributed
  Execution Model `ViewRelated`).
-/

import Entelia.Core.StandardProgram.Proofs.Translation

namespace Entelia.Core

namespace StandardProgram

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized Entelia.CEM

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {I : Instance E C} {M0 : RawState4 U E C} {T : I.T → Prop} {τ : I.T} {P : StandardProgram I τ}

/-- The history invariant at the replay of a journal. -/
def ExpansionAt (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) (τ : I.T) (P : StandardProgram I τ)
    (J : List (Record U E C)) : Prop :=
  ∀ b c d, (identities M0 J).executor b = some c → A c → (replay M0 J).2.lookup b = some d →
    ∃ d0, creationData M0 J c = some d0 ∧ (typeOf I d0 = some τ →
      ∃ x0 x, P.dec d0 = some x0 ∧ P.Init x0 ∧ P.dec d = some x ∧ P.Expansion x0 x ∧
        typeOf I d = some τ)

/-- The history invariant at the replay of every prefix of the journal. -/
def ExpansionAtPrefixes (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) (τ : I.T) (P : StandardProgram I τ)
    (J : List (Record U E C)) : Prop :=
  ∀ i ≤ J.length, ExpansionAt I M0 A τ P (J.take i)

theorem expansionAtPrefixes_take {A : ExecutorIdentity U → Prop} {J : List (Record U E C)} (h : ExpansionAtPrefixes I M0 A τ P J) (m : Nat) :
    ExpansionAtPrefixes I M0 A τ P (J.take m) := by
  intro i hi
  rw [List.take_take]
  have : min i m = i := by simp [List.length_take] at hi; omega
  rw [this]
  exact h i (by simp [List.length_take] at hi; omega)

theorem expansionAtPrefixes_append {A : ExecutorIdentity U → Prop} {J : List (Record U E C)} {r : Record U E C}
    (h : ExpansionAtPrefixes I M0 A τ P J) (h' : ExpansionAt I M0 A τ P (J ++ [r])) : ExpansionAtPrefixes I M0 A τ P (J ++ [r]) := by
  intro i hi
  by_cases hle : i ≤ J.length
  · rw [List.take_append_of_le_length hle]; exact h i hle
  · have : i = J.length + 1 := by simp at hi; omega
    subst this
    rw [List.take_of_length_le (by simp)]
    exact h'

theorem expansionAt_of_prefixes {A : ExecutorIdentity U → Prop} {J : List (Record U E C)} (h : ExpansionAtPrefixes I M0 A τ P J) :
    ExpansionAt I M0 A τ P J := by
  have := h J.length (Nat.le_refl _)
  rwa [List.take_length] at this

/-- The Standard Program's initial states are those of its type. -/
def InitAgree (I : Instance E C) (τ : I.T) (P : StandardProgram I τ) : Prop :=
  ∀ d0 s0, I.dec d0 = some ⟨τ, s0⟩ → I.Init τ s0 → ∃ x0, P.dec d0 = some x0 ∧ P.Init x0

/-- A typed initial state of type `τ` is an initial state of the program. -/
theorem init_of_typed (hIA : InitAgree I τ P) {d0 : C} (hT : TypedInitIn I T d0) (hty : typeOf I d0 = some τ) :
    ∃ x0, P.dec d0 = some x0 ∧ P.Init x0 := by
  obtain ⟨τ', s0, hdec, _, hIn⟩ := hT
  have hτ : τ' = τ := by rw [typeOf_of_dec hdec] at hty; exact Option.some.inj hty
  subst hτ
  exact hIA d0 s0 hdec hIn

theorem expansionAtPrefixes_nil (hIA : InitAgree I τ P) {A : ExecutorIdentity U → Prop} (hinit : InitTypedIn I T M0 A) :
    ExpansionAtPrefixes I M0 A τ P [] := by
  intro i _
  simp only [List.take_nil]
  intro b c d hb hA hd
  have hb' : (if b ∈ M0.2.dom then some (ExecutorIdentity.initial b) else none) = some c := hb
  split at hb'
  · cases hb'
    refine ⟨d, hd, fun hty => ?_⟩
    obtain ⟨x0, hx0, hI0⟩ := init_of_typed hIA (hinit b d hd hA) hty
    exact ⟨x0, x0, hx0, hI0, hx0, .refl x0, hty⟩
  · cases hb'

/-- The invariant across one conforming transition. -/
theorem expansionAtPrefixes_step (hv : Valid4 M0) (hB : I.program τ = P.Translation) (hVal : P.WellFormed) (hIA : InitAgree I τ P)
    {A : ExecutorIdentity U → Prop} {s s' : DEMState W X U E C} {l : Label W X U E C} (hs : DEMReachable I.ℓ M0 s)
    (hst : ConformingDEMStep I M0 A T s l s') (hI : ExpansionAtPrefixes I M0 A τ P s.k.J) : ExpansionAtPrefixes I M0 A τ P s'.k.J := by
  obtain ⟨hst, hconf⟩ := hst
  have hs' : DEMReachable I.ℓ M0 s' := distributedReachable_step hs ⟨l, hst⟩
  have hV : ValidE I.ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) s hs)
  have hV' : ValidE I.ℓ M0 s'.k := reachable_valid hv s'.k (projects_to_em_reachable (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) s' hs')
  have hHJ := expansionAt_of_prefixes hI
  cases hst with
  | forget => assumption
  | acquire => exact hI
  | release => exact hI
  | revoke => exact hI
  | restore hr =>
    obtain ⟨_, rfl⟩ := hr
    exact expansionAtPrefixes_take hI _
  | @commitEmpty cre w x n obs Λ a V k' hR hid hrep hce =>
    have hids := identities_emptyCommit hce
    obtain ⟨cre', _, _, hM, hJ, _⟩ := hce
    show ExpansionAtPrefixes I M0 A τ P k'.J
    rw [hJ] at hids ⊢
    refine expansionAtPrefixes_append hI ?_
    intro b c d hb hA hd
    have hr' : replay M0 (s.k.J ++ [⟨s.k.η, cre', [], some V⟩]) = replay M0 s.k.J := by
      have h1 := hV'.2.2.1; have h2 := hV.2.2.1
      rw [hJ] at h1; rw [h1, hM, h2]
    rw [hids] at hb; rw [hr'] at hd
    obtain ⟨d0, hc, hrest⟩ := hHJ b c d hb hA hd
    exact ⟨d0, creationData_append _ hc, hrest⟩
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR hid hlx hreal hcom hnext =>
    have hcom0 := hcom
    obtain ⟨cre', ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
    have hids := identities_commit (M0 := M0) hJ
    show ExpansionAtPrefixes I M0 A τ P k'.J
    have hrep' : replay M0 k'.J = k'.M := hV'.2.2.1
    have hrep : replay M0 s.k.J = s.k.M := hV.2.2.1
    rw [hJ] at hids hrep' ⊢
    refine expansionAtPrefixes_append hI ?_
    intro b c d hb hA hd
    rw [hrep', hM] at hd
    rw [hids] at hb
    have hb' : b ∈ (applyPath s.k.M t).2.dom := FinMap.mem_dom_iff_exists.2 ⟨d, hd⟩
    by_cases hbd : b ∈ s.k.M.2.dom
    · rw [path_identities_executor hw hbd hb'] at hb
      by_cases hba : b = a
      · subst hba
        have hcc : c = cre := by rw [hid] at hb; exact (Option.some.inj hb).symm
        subst hcc
        obtain ⟨τ1, st, hdec, hB1⟩ := (hconf _ _ _ _ _ rfl).1 hA _ hR
        obtain ⟨hobs, a0, ha0, hpriv, _⟩ := held_views_related (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) hv s hs
          c _ hR
        have ha0b : a0 = b := hV.2.2.2.2.2.1 a0 b c ha0 hid
        subst ha0b
        obtain ⟨d0, hc0, hrest⟩ := hHJ a0 c Λ.data hid hA (by rw [hrep]; exact hpriv)
        refine ⟨d0, creationData_append _ hc0, fun hty => ?_⟩
        obtain ⟨x0, x, hx0, hI0, hx, hch, hty1⟩ := hrest hty
        have hτ : τ1 = τ := by rw [typeOf_of_dec hdec] at hty1; exact Option.some.inj hty1
        rw [hτ, hB] at hB1
        cases r with
        | none =>
          have hterm := localExecutionPath_none_terminate hlx.1.2
          exact absurd hb' (path_rede_gone hw (realizationWalk_terminate hreal.1 hterm))
        | some Λ' =>
          obtain ⟨Λ'', hupd, _⟩ := hnext
          have hrel := own_commit_keeps_related (ℓ := I.ℓ) (M0 := M0) Λ Λ' Λ'' obs s.k k' c a0 lw t ρ hV hobs
            ⟨a0, ha0, hpriv, ‹_›⟩ hid hlx.1 hreal hcom0 hupd
          obtain ⟨a1, ha1, hpriv1, _⟩ := hrel
          have hb1 : (identities M0 k'.J).executor a0 = some c := by
            rw [hJ, hids, path_identities_executor hw hbd hb']; exact hb
          have ha1b : a1 = a0 := hV'.2.2.2.2.2.1 a1 a0 c ha1 hb1
          subst ha1b
          rw [hM] at hpriv1
          rw [hpriv1] at hd
          cases hd
          rw [hupd.1]
          obtain ⟨y0, y', hy0, hy', hch'⟩ := commit_expansion hVal hB1 hlx.1
          rw [hx] at hy0
          cases hy0
          exact ⟨x0, y', hx0, hI0, hy', Expansion.trans hch hch', translation_keeps_type hVal hB1 hlx.1⟩
      · rw [path_lookup_other hw hba hbd] at hd
        obtain ⟨d0, hc0, hrest⟩ := hHJ b c d hb hA (by rw [hrep]; exact hd)
        exact ⟨d0, creationData_append _ hc0, hrest⟩
    · have hnone : (identities M0 s.k.J).executor b = none := by
        cases h : (identities M0 s.k.J).executor b with
        | none => rfl
        | some _ => exact absurd ((hV.2.2.2.2.1 b).1 (by rw [h]; rfl)) hbd
      rcases idPath_exec_cases hb with h1 | ⟨m, rfl⟩
      · rw [hnone] at h1; cases h1
      rcases identitiesPath_executor_allocated hb with h1 | ⟨_, _, _, a', v, e, σ, ht⟩
      · rw [hnone] at h1; cases h1
      have hdv : d = v := by rw [path_lookup_spawn hw ht] at hd; exact (Option.some.inj hd).symm
      subst hdv
      have hcd : creationData M0 (s.k.J ++ [⟨s.k.η, cre', t, none⟩])
          (.allocated s.k.η (s.k.J.length + 1) m) = some d := by
        simp only [creationData, Nat.add_sub_cancel, List.getElem?_concat_length, ↓reduceIte]
        rw [show m - 1 = m - 1 from rfl, ht]
      refine ⟨d, hcd, fun hty => ?_⟩
      obtain ⟨e', hs⟩ := rpath_getElem_spawn hreal.1 ht
      have hTI := (hconf _ _ _ _ _ rfl).2 b m
        (by show (identities M0 k'.J).executor b = _; rw [hJ, hids]; exact hb) hA d e' σ
        (by simpa using hs)
      obtain ⟨x0, hx0, hI0⟩ := init_of_typed hIA hTI hty
      exact ⟨x0, x0, hx0, hI0, hx0, .refl x0, hty⟩

/-- The program guarantees over a run: in every state of a Distributed Execution Model run conforming for
    `A` with typed creation in `T`, restores included, every live executor of `A` created with a state of
    type `τ` has a state reached from its initial state by its expansion, and keeps type `τ`. -/
theorem history_expansion (hv : Valid4 M0) (hB : I.program τ = P.Translation) (hVal : P.WellFormed) (hIA : InitAgree I τ P)
    {A : ExecutorIdentity U → Prop} (hinit : InitTypedIn I T M0 A) {s : DEMState W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A T s l s'⟩ (distributedInit M0) s) :
    ∀ b c d d0, (identities M0 s.k.J).executor b = some c → A c → s.k.M.2.lookup b = some d →
      creationData M0 s.k.J c = some d0 → typeOf I d0 = some τ →
      ∃ x0 x, P.dec d0 = some x0 ∧ P.Init x0 ∧ P.dec d = some x ∧ P.Expansion x0 x ∧
        typeOf I d = some τ := by
  intro b c d d0 hb hA hd hc hty
  have hinv : ∀ s1 s2 : DEMState W X U E C,
      StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A T s l s'⟩ s1 s2 → DEMReachable I.ℓ M0 s1 →
      ExpansionAtPrefixes I M0 A τ P s1.k.J → DEMReachable I.ℓ M0 s2 ∧ ExpansionAtPrefixes I M0 A τ P s2.k.J := by
    intro s1 s2 h
    induction h with
    | refl => exact fun h1 hI => ⟨h1, hI⟩
    | step hst _ ih =>
      obtain ⟨l, hst⟩ := hst
      exact fun h1 hI => ih (distributedReachable_step h1 ⟨l, hst.1⟩) (expansionAtPrefixes_step hv hB hVal hIA h1 hst hI)
  obtain ⟨hsr, hI⟩ := hinv _ _ hs (.refl _) (expansionAtPrefixes_nil hIA hinit)
  have hV : ValidE I.ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) s hsr)
  obtain ⟨d1, hc1, hrest⟩ := expansionAt_of_prefixes hI b c d hb hA (by rw [hV.2.2.1]; exact hd)
  rw [hc] at hc1
  cases hc1
  exact hrest hty

/-- Program transition integrity over a run (state transition integrity): the control state of such an
    executor has moved from its initial one along `R_h` and `R_t` edges. -/
theorem history_follows_graph (hv : Valid4 M0) (hB : I.program τ = P.Translation) (hVal : P.WellFormed) (hIA : InitAgree I τ P)
    (hG : P.FollowsGraph) {A : ExecutorIdentity U → Prop} (hinit : InitTypedIn I T M0 A) {s : DEMState W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A T s l s'⟩ (distributedInit M0) s)
    {b : U} {c : ExecutorIdentity U} {d d0 : C} (hb : (identities M0 s.k.J).executor b = some c) (hA : A c)
    (hd : s.k.M.2.lookup b = some d) (hc : creationData M0 s.k.J c = some d0)
    (hty : typeOf I d0 = some τ) :
    ∃ x0 x, P.dec d0 = some x0 ∧ P.Init x0 ∧ P.dec d = some x ∧
      ReflTransGen (fun a b => P.Rh a b ∨ P.Rt a b) (P.control x0) (P.control x) := by
  obtain ⟨x0, x, h0, hI0, hx, hch, _⟩ := history_expansion hv hB hVal hIA hinit hs b c d d0 hb hA hd hc hty
  exact ⟨x0, x, h0, hI0, hx, expansion_follows_graph hG hch⟩

/-- Program transition integrity over a run (refinement): through a projection under which every edge
    stutters or takes a base step, the executor's history projects to a run of the base machine up to
    stuttering. -/
theorem history_refines (hv : Valid4 M0) (hB : I.program τ = P.Translation) (hVal : P.WellFormed) (hIA : InitAgree I τ P)
    {Xb : Type} (π : P.X → Xb) (Rb : Xb → Xb → Prop)
    (hH : ∀ Λ x e x', P.H Λ x e x' → π x' = π x ∨ Rb (π x) (π x'))
    (hT : ∀ Λ x o x', P.T Λ x o x' → π x' = π x ∨ Rb (π x) (π x'))
    {A : ExecutorIdentity U → Prop} (hinit : InitTypedIn I T M0 A) {s : DEMState W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A T s l s'⟩ (distributedInit M0) s)
    {b : U} {c : ExecutorIdentity U} {d d0 : C} (hb : (identities M0 s.k.J).executor b = some c) (hA : A c)
    (hd : s.k.M.2.lookup b = some d) (hc : creationData M0 s.k.J c = some d0)
    (hty : typeOf I d0 = some τ) :
    ∃ x0 x, P.dec d0 = some x0 ∧ P.dec d = some x ∧ ReflTransGen Rb (π x0) (π x) := by
  obtain ⟨x0, x, h0, _, hx, hch, _⟩ := history_expansion hv hB hVal hIA hinit hs b c d d0 hb hA hd hc hty
  exact ⟨x0, x, h0, hx, expansion_refines π Rb hH hT hch⟩

/-- Program invariant preservation over a run (invariant preservation): an invariant of the initial states
    preserved by every handler and transition holds in every state of such an executor, restores
    included. -/
theorem history_preserves_invariant (hv : Valid4 M0) (hB : I.program τ = P.Translation) (hVal : P.WellFormed) (hIA : InitAgree I τ P)
    (Inv : P.X → Prop) (h0 : ∀ x, P.Init x → Inv x)
    (hH : ∀ Λ x e x', P.H Λ x e x' → Inv x → Inv x')
    (hT : ∀ Λ x o x', P.T Λ x o x' → Inv x → Inv x')
    {A : ExecutorIdentity U → Prop} (hinit : InitTypedIn I T M0 A) {s : DEMState W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A T s l s'⟩ (distributedInit M0) s)
    {b : U} {c : ExecutorIdentity U} {d d0 : C} (hb : (identities M0 s.k.J).executor b = some c) (hA : A c)
    (hd : s.k.M.2.lookup b = some d) (hc : creationData M0 s.k.J c = some d0)
    (hty : typeOf I d0 = some τ) :
    ∃ x, P.dec d = some x ∧ Inv x := by
  obtain ⟨x0, x, _, hI0, hx, hch, _⟩ := history_expansion hv hB hVal hIA hinit hs b c d d0 hb hA hd hc hty
  exact ⟨x, hx, expansion_preserves_invariant Inv hH hT hch (h0 x0 hI0)⟩

section CoreRun

variable {E0 X' : Type} [DecidableEq E0] [DecidableEq X']
variable {I : Instance (ChannelName E0 X') C} {M0 : RawState4 U (ChannelName E0 X') C} {T : I.T → Prop}
variable {τ : I.T} {P : StandardProgram I τ}

/-- The program guarantees over a Concrete Execution Model run (`spec/cem.md`: the guarantees of the
    concrete model): the history theorem for every Concrete Execution Model run that conforms for `A` with
    typed creation in `T`. -/
theorem history_expansion_cem (hv : Valid4 M0) (hB : I.program τ = P.Translation) (hVal : P.WellFormed)
    (hIA : InitAgree I τ P) {A : ExecutorIdentity U → Prop} (hinit : InitTypedIn I T M0 A)
    {s : DEMState W X' U (ChannelName E0 X') C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, ConformingCEMStep I M0 A T s l s'⟩ (distributedInit M0) s) :
    ∀ b c d d0, (identities M0 s.k.J).executor b = some c → A c → s.k.M.2.lookup b = some d →
      creationData M0 s.k.J c = some d0 → typeOf I d0 = some τ →
      ∃ x0 x, P.dec d0 = some x0 ∧ P.Init x0 ∧ P.dec d = some x ∧ P.Expansion x0 x ∧
        typeOf I d = some τ := by
  have hmap : ∀ s1 s2 : DEMState W X' U (ChannelName E0 X') C,
      StateMachine.Steps ⟨fun s s' => ∃ l, ConformingCEMStep I M0 A T s l s'⟩ s1 s2 →
      StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A T s l s'⟩ s1 s2 := by
    intro s1 s2 h
    induction h with
    | refl => exact .refl _
    | step hst _ ih => obtain ⟨l, h1, h2⟩ := hst; exact .step ⟨l, h1.toDEMStep, h2⟩ ih
  exact history_expansion hv hB hVal hIA hinit (hmap _ _ hs)

end CoreRun

end StandardProgram

end Entelia.Core
