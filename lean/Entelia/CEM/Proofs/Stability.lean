/-
  Concrete Execution Model — Proofs: type stability with the program clauses only where used (stability and
  preservation of types, `spec/cem.md` the guarantees of the concrete model)

  The type stability assumes clauses 1–4 for every type (`Instance.WellFormed`). Its proof uses
  only clause 3 (the type is kept) for the executors of `A`, and clause 4 (children are
  typed) for the spawns that create executors of `A`. Here clause 3 is assumed for a set `T`
  of types, the types of `A`, and the creation of an executor of `A`, by whatever creator,
  is required to give a typed initial state of a type in `T`. Nothing is assumed of other
  types: Concrete Execution Model's types are open. The proof is the Typed Program Model's, with these
  hypotheses. A stronger Typed Program Model statement with a weaker hypothesis; the Typed Program Model is
  not changed.
-/

import Entelia.CEM.Proofs.NamePreservation

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {I : Instance E C} {M0 : RawState4 U E C}

/-- Clause 3 for the types of `T`. -/
def TypeKeptFor (I : Instance E C) (T : I.T → Prop) : Prop :=
  ∀ τ, T τ → ∀ (Λ Λ' : LocalView E C) w, I.program τ Λ w → LocalExecution I.ℓ Λ w (some Λ') →
    typeOf I Λ'.data = some τ

/-- A typed initial state of a type in `T`. -/
def TypedInitIn (I : Instance E C) (T : I.T → Prop) (v : C) : Prop :=
  ∃ τ s0, I.dec v = some ⟨τ, s0⟩ ∧ T τ ∧ I.Init τ s0

/-- Every executor of `A` in `M0` starts in a typed initial state of a type in `T`. -/
def InitTypedIn (I : Instance E C) (T : I.T → Prop) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) :
    Prop :=
  ∀ a d, M0.2.lookup a = some d → A (.initial a) → TypedInitIn I T d

/-- The commit `s → s'` with local execution `lw` creates executors of `A` only with typed
    initial states of types in `T`: the spawn at step `m` that allocates an identity of `A`
    has such data. -/
def CommitCreatesTyped (I : Instance E C) (T : I.T → Prop) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop)
    (s : DEMState W X U E C) (lw : List (LocalStep E C)) (s' : DEMState W X U E C) : Prop :=
  ∀ b m, (identities M0 s'.k.J).executor b = some (.allocated s.k.η (s.k.J.length + 1) m) →
    A (.allocated s.k.η (s.k.J.length + 1) m) →
    ∀ v e σ, lw[m - 1]? = some (.spawn v e σ) → TypedInitIn I T v

/-- A Distributed Execution Model step conforming for `A` with typed creation in `T`: every commit of an
    executor of `A` conforms, and every commit creates executors of `A` typed. -/
def ConformingDEMStep (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) (T : I.T → Prop)
    (s : DEMState W X U E C) (l : Label W X U E C) (s' : DEMState W X U E C) : Prop :=
  DEMStep I.ℓ M0 s l s' ∧
    ∀ cre w x n lw, l = .commit cre w x n lw →
      (A cre → ConformingCommit I s cre lw) ∧ CommitCreatesTyped I T M0 A s lw s'

/-- A realized spawn at a position is a local spawn at the same position, with the same
    data. -/
theorem rpath_getElem_spawn {a a' b : U} {v : C} {e : E} {σ : Sign} :
    ∀ {ρ : E → E} {α : Endpoint E → C} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)}
      {ρn : E → E} {k : Nat}, RealizationWalk a ρ α lw t ρn → t[k]? = some (.spawn a' b v e σ) →
      ∃ e', lw[k]? = some (.spawn v e' σ)
  | _, _, [], [], _, _, _, h => by simp at h
  | _, _, [], _ :: _, _, _, h, _ => by simp [RealizationWalk] at h
  | _, _, _ :: _, [], _, _, h, _ => by cases ‹LocalStep E C› <;> simp [RealizationWalk] at h
  | ρ, α, s :: lw, t0 :: w, ρn, k, h, hm => by
    cases k with
    | succ k =>
      simp only [List.getElem?_cons_succ] at hm ⊢
      cases s with
      | spawn => obtain ⟨_, _, _, hr⟩ := h; exact rpath_getElem_spawn hr hm
      | duplicate => obtain ⟨_, _, _, hr⟩ := h; exact rpath_getElem_spawn hr hm
      | transfer => obtain ⟨_, _, hr⟩ := h; exact rpath_getElem_spawn hr hm
      | compute => exact rpath_getElem_spawn h.2 hm
      | write => exact rpath_getElem_spawn h.2 hm
      | read => exact rpath_getElem_spawn h.2 hm
      | close => exact rpath_getElem_spawn h.2 hm
      | terminate => exact rpath_getElem_spawn h.2 hm
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm ⊢
      subst hm
      cases s with
      | spawn v' e0 σ' =>
        obtain ⟨c, e1, ht, _⟩ := h
        cases ht
        exact ⟨e0, rfl⟩
      | compute => obtain ⟨ht, _⟩ := h; cases ht
      | write => obtain ⟨ht, _⟩ := h; cases ht
      | read => obtain ⟨ht, _⟩ := h; cases ht
      | duplicate => obtain ⟨_, _, ht, _⟩ := h; cases ht
      | transfer => obtain ⟨_, ht, _⟩ := h; cases ht
      | close => obtain ⟨ht, _⟩ := h; cases ht
      | terminate => obtain ⟨ht, _⟩ := h; cases ht

variable {T : I.T → Prop}

/-- Type stability at the replay of a journal. -/
def TypeStabilityAt (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) (T : I.T → Prop)
    (J : List (Record U E C)) : Prop :=
  ∀ b c d, (identities M0 J).executor b = some c → A c → (replay M0 J).2.lookup b = some d →
    ∃ d0 τ s0, creationData M0 J c = some d0 ∧ I.dec d0 = some ⟨τ, s0⟩ ∧ T τ ∧ I.Init τ s0 ∧
      typeOf I d = some τ

/-- Type stability at the replay of every prefix of the journal. -/
def TypeStabilityInvariant (I : Instance E C) (M0 : RawState4 U E C) (A : ExecutorIdentity U → Prop) (T : I.T → Prop)
    (J : List (Record U E C)) : Prop :=
  ∀ i ≤ J.length, TypeStabilityAt I M0 A T (J.take i)

theorem typeStabilityInvariant_take {A : ExecutorIdentity U → Prop} {J : List (Record U E C)} (h : TypeStabilityInvariant I M0 A T J) (m : Nat) :
    TypeStabilityInvariant I M0 A T (J.take m) := by
  intro i hi
  rw [List.take_take]
  have : min i m = i := by simp [List.length_take] at hi; omega
  rw [this]
  exact h i (by simp [List.length_take] at hi; omega)

theorem typeStabilityInvariant_append {A : ExecutorIdentity U → Prop} {J : List (Record U E C)} {r : Record U E C}
    (h : TypeStabilityInvariant I M0 A T J) (h' : TypeStabilityAt I M0 A T (J ++ [r])) : TypeStabilityInvariant I M0 A T (J ++ [r]) := by
  intro i hi
  by_cases hle : i ≤ J.length
  · rw [List.take_append_of_le_length hle]; exact h i hle
  · have : i = J.length + 1 := by simp at hi; omega
    subst this
    rw [List.take_of_length_le (by simp)]
    exact h'

theorem typeStabilityAt_of_invariant {A : ExecutorIdentity U → Prop} {J : List (Record U E C)} (h : TypeStabilityInvariant I M0 A T J) : TypeStabilityAt I M0 A T J := by
  have := h J.length (Nat.le_refl _)
  rwa [List.take_length] at this

theorem typeStabilityInvariant_init {A : ExecutorIdentity U → Prop} (hinit : InitTypedIn I T M0 A) : TypeStabilityInvariant I M0 A T [] := by
  intro i _
  simp only [List.take_nil]
  intro b c d hb hA hd
  have hb' : (if b ∈ M0.2.dom then some (ExecutorIdentity.initial b) else none) = some c := hb
  split at hb'
  · cases hb'
    obtain ⟨τ, s0, hdec, hT, hI⟩ := hinit b d hd hA
    exact ⟨d, τ, s0, hd, hdec, hT, hI, typeOf_of_dec hdec⟩
  · cases hb'

/-- The invariant across one conforming transition. -/
theorem typeStabilityInvariant_step (hv : Valid4 M0) {A : ExecutorIdentity U → Prop} (hk : TypeKeptFor I T)
    {s s' : DEMState W X U E C} {l : Label W X U E C} (hs : DEMReachable I.ℓ M0 s)
    (hst : ConformingDEMStep I M0 A T s l s') (hI : TypeStabilityInvariant I M0 A T s.k.J) : TypeStabilityInvariant I M0 A T s'.k.J := by
  obtain ⟨hst, hconf⟩ := hst
  have hs' : DEMReachable I.ℓ M0 s' := distributedReachable_step hs ⟨l, hst⟩
  have hV : ValidE I.ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) s hs)
  have hV' : ValidE I.ℓ M0 s'.k := reachable_valid hv s'.k (projects_to_em_reachable (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) s' hs')
  have hGJ := typeStabilityAt_of_invariant hI
  cases hst with
  | forget => assumption
  | acquire => exact hI
  | release => exact hI
  | revoke => exact hI
  | restore hr =>
    obtain ⟨_, rfl⟩ := hr
    exact typeStabilityInvariant_take hI _
  | @commitEmpty cre w x n obs Λ a V k' hR hid hrep hce =>
    have hids := identities_emptyCommit hce
    obtain ⟨cre', _, _, hM, hJ, _⟩ := hce
    show TypeStabilityInvariant I M0 A T k'.J
    rw [hJ] at hids ⊢
    refine typeStabilityInvariant_append hI ?_
    intro b c d hb hA hd
    have hr' : replay M0 (s.k.J ++ [⟨s.k.η, cre', [], some V⟩]) = replay M0 s.k.J := by
      have h1 := hV'.2.2.1; have h2 := hV.2.2.1
      rw [hJ] at h1; rw [h1, hM, h2]
    rw [hids] at hb; rw [hr'] at hd
    obtain ⟨d0, τ, s0, hc, h1, h2, h3, h4⟩ := hGJ b c d hb hA hd
    exact ⟨d0, τ, s0, creationData_append _ hc, h1, h2, h3, h4⟩
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR hid hlx hreal hcom hnext =>
    have hcom0 := hcom
    obtain ⟨_, ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
    have hids := identities_commit (M0 := M0) hJ
    show TypeStabilityInvariant I M0 A T k'.J
    have hrep' : replay M0 k'.J = k'.M := hV'.2.2.1
    have hrep : replay M0 s.k.J = s.k.M := hV.2.2.1
    rw [hJ] at hids hrep' ⊢
    refine typeStabilityInvariant_append hI ?_
    intro b c d hb hA hd
    rw [hrep', hM] at hd
    rw [hids] at hb
    have hb' : b ∈ (applyPath s.k.M t).2.dom := FinMap.mem_dom_iff_exists.2 ⟨d, hd⟩
    by_cases hbd : b ∈ s.k.M.2.dom
    · rw [path_identities_executor hw hbd hb'] at hb
      by_cases hba : b = a
      · subst hba
        have hc : c = cre := by rw [hid] at hb; exact (Option.some.inj hb).symm
        subst hc
        obtain ⟨τ, st, hdec, hB⟩ := (hconf _ _ _ _ _ rfl).1 hA _ hR
        obtain ⟨hobs, a0, ha0, hpriv, _⟩ := held_views_related (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) hv s hs
          c _ hR
        have ha0b : a0 = b := hV.2.2.2.2.2.1 a0 b c ha0 hid
        subst ha0b
        obtain ⟨d0, τ0, s0, hc0, h1, hT0, h2, h3⟩ :=
          hGJ a0 c Λ.data hid hA (by rw [hrep]; exact hpriv)
        have hτ : τ0 = τ := by rw [typeOf_of_dec hdec] at h3; exact (Option.some.inj h3).symm
        subst hτ
        refine ⟨d0, τ0, s0, creationData_append _ hc0, h1, hT0, h2, ?_⟩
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
          exact hk τ0 hT0 Λ Λ' lw hB hlx.1
      · rw [path_lookup_other hw hba hbd] at hd
        obtain ⟨d0, τ, s0, hc, h1, h2, h3, h4⟩ := hGJ b c d hb hA (by rw [hrep]; exact hd)
        exact ⟨d0, τ, s0, creationData_append _ hc, h1, h2, h3, h4⟩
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
      obtain ⟨e', hs⟩ := rpath_getElem_spawn hreal.1 ht
      obtain ⟨τ', s0, hdec, hT', hIn⟩ := (hconf _ _ _ _ _ rfl).2 b m
        (by show (identities M0 k'.J).executor b = _; rw [hJ, hids]; exact hb) hA d e' σ
        (by simpa using hs)
      refine ⟨d, τ', s0, ?_, hdec, hT', hIn, typeOf_of_dec hdec⟩
      simp only [creationData, Nat.add_sub_cancel, List.getElem?_concat_length, ↓reduceIte]
      rw [show m - 1 = m - 1 from rfl, ht]


/-- Stability and preservation of types (type stability with the clauses only where used), for every
    Distributed Execution Model run that conforms for `A` with typed creation in `T`: an executor of `A`
    decodes, in every reached state, restores included, with the type of its creation, a type of `T`. -/
theorem type_stability_of_kept_types (hv : Valid4 M0) {A : ExecutorIdentity U → Prop} (hk : TypeKeptFor I T) (hinit : InitTypedIn I T M0 A)
    {s0 s : DEMState W X U E C} (hs0 : s0 = distributedInit M0)
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A T s l s'⟩ s0 s) :
    ∀ b c d, (identities M0 s.k.J).executor b = some c → A c → s.k.M.2.lookup b = some d →
      ∃ d0 τ st, creationData M0 s.k.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ T τ ∧
        I.Init τ st ∧ typeOf I d = some τ := by
  intro b c d hb hA hd
  have hinv : ∀ s1 s2 : DEMState W X U E C,
      StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A T s l s'⟩ s1 s2 → DEMReachable I.ℓ M0 s1 →
      TypeStabilityInvariant I M0 A T s1.k.J → DEMReachable I.ℓ M0 s2 ∧ TypeStabilityInvariant I M0 A T s2.k.J := by
    intro s1 s2 h
    induction h with
    | refl => exact fun h1 hI => ⟨h1, hI⟩
    | step hst _ ih =>
      obtain ⟨l, hst⟩ := hst
      exact fun h1 hI => ih (distributedReachable_step h1 ⟨l, hst.1⟩) (typeStabilityInvariant_step hv hk h1 hst hI)
  subst hs0
  obtain ⟨hsr, hI⟩ := hinv _ _ hs (.refl _) (typeStabilityInvariant_init hinit)
  have hV : ValidE I.ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) (ℓ := I.ℓ) (M0 := M0) s hsr)
  exact typeStabilityAt_of_invariant hI b c d hb hA (by rw [hV.2.2.1]; exact hd)

section CEMRun

variable {E0 X : Type} [DecidableEq E0] [DecidableEq X]
variable {I : Instance (ChannelName E0 X) C} {M0 : RawState4 U (ChannelName E0 X) C} {T : I.T → Prop}

/-- A Concrete Execution Model step conforming for `A` with typed creation in `T`. -/
def ConformingCEMStep (I : Instance (ChannelName E0 X) C) (M0 : RawState4 U (ChannelName E0 X) C) (A : ExecutorIdentity U → Prop)
    (T : I.T → Prop) (s : DEMState W X U (ChannelName E0 X) C) (l : Label W X U (ChannelName E0 X) C)
    (s' : DEMState W X U (ChannelName E0 X) C) : Prop :=
  CEMStep I.ℓ M0 s l s' ∧
    ∀ cre w x n lw, l = .commit cre w x n lw →
      (A cre → ConformingCommit I s cre lw) ∧ CommitCreatesTyped I T M0 A s lw s'

/-- Stability and preservation of types for the Concrete Execution Model runs: an executor of `A` decodes,
    in every state of a Concrete Execution Model run that conforms for `A` with typed creation in `T`,
    restores included, with the type of its creation, a type of `T`. Clause 3 is assumed only for `T`;
    nothing of other types. -/
theorem type_stability_in (hv : Valid4 M0) {A : ExecutorIdentity U → Prop} (hk : TypeKeptFor I T) (hinit : InitTypedIn I T M0 A)
    {s : DEMState W X U (ChannelName E0 X) C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, ConformingCEMStep I M0 A T s l s'⟩ (distributedInit M0) s) :
    ∀ b c d, (identities M0 s.k.J).executor b = some c → A c → s.k.M.2.lookup b = some d →
      ∃ d0 τ st, creationData M0 s.k.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ T τ ∧
        I.Init τ st ∧ typeOf I d = some τ := by
  have hmap : ∀ s1 s2 : DEMState W X U (ChannelName E0 X) C,
      StateMachine.Steps ⟨fun s s' => ∃ l, ConformingCEMStep I M0 A T s l s'⟩ s1 s2 →
      StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 A T s l s'⟩ s1 s2 := by
    intro s1 s2 h
    induction h with
    | refl => exact .refl _
    | step hst _ ih => obtain ⟨l, h1, h2⟩ := hst; exact .step ⟨l, h1.toDEMStep, h2⟩ ih
  exact type_stability_of_kept_types hv hk hinit rfl (hmap _ _ hs)

/-- Clause 4 for the types of `T`. -/
def ChildrenTypedFor (I : Instance (ChannelName E0 X) C) (T : I.T → Prop) : Prop :=
  ∀ τ, T τ → ∀ (Λ : LocalView (ChannelName E0 X) C) w v e σ, I.program τ Λ w → LocalStep.spawn v e σ ∈ w →
    TypedInitialData I v

/-- The commit conforms, with a type of `T`. -/
def ConformingCommitIn (I : Instance (ChannelName E0 X) C) (T : I.T → Prop)
    (s : DEMState W X U (ChannelName E0 X) C) (cre : ExecutorIdentity U) (lw : List (LocalStep (ChannelName E0 X) C)) : Prop :=
  ∀ r, s.right cre = some r → ∃ τ st, I.dec r.view.data = some ⟨τ, st⟩ ∧ T τ ∧ I.program τ r.view lw

/-- Stability and preservation of types, typed creation for Concrete Execution Model steps: a child spawned
    by a commit that conforms with a type of `T` starts with the data its creator's local execution gave it,
    a typed initial state. Clause 4 is assumed only for `T`. -/
theorem typed_creation_in (hch : ChildrenTypedFor I T) {s s' : DEMState W X U (ChannelName E0 X) C} {cre : ExecutorIdentity U} {w : W}
    {x : X} {n : Nat} {lw : List (LocalStep (ChannelName E0 X) C)}
    (hst : CEMStep I.ℓ M0 s (.commit cre w x n lw) s') (hconf : ConformingCommitIn I T s cre lw) :
    ∀ b, b ∈ s'.k.M.2.dom → b ∉ s.k.M.2.dom →
      ∃ v e σ, LocalStep.spawn v e σ ∈ lw ∧ s'.k.M.2.lookup b = some v ∧ TypedInitialData I v := by
  intro b hb' hb
  cases hst.toDEMStep with
  | commit hR hid hlx hreal hcom hnext =>
    obtain ⟨_, ⟨_, hw, hM⟩, _, _, _⟩ := hcom
    simp only [hM] at hb' ⊢
    obtain ⟨v, e, σ, hm⟩ := path_dom_new hw hb' hb
    obtain ⟨m, ht⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨e', hs⟩ := realizationWalk_spawn hreal.1 hm
    obtain ⟨τ, st, _, hT, hB⟩ := hconf _ hR
    exact ⟨v, e', σ, hs, path_lookup_spawn hw ht, hch τ hT _ lw v e' σ hB hs⟩
  | commitEmpty hR hid hrep hce =>
    obtain ⟨_, _, _, hM, _, _⟩ := hce
    exact absurd (by rw [← hM]; exact hb') hb

/-- Stability and preservation of types, preservation of other executors for Concrete Execution Model steps:
    a commit of one executor leaves every other live executor live, with the same identity and data. No
    conformance. -/
theorem others_preserved_in {s s' : DEMState W X U (ChannelName E0 X) C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {lw : List (LocalStep (ChannelName E0 X) C)} (hst : CEMStep I.ℓ M0 s (.commit cre w x n lw) s') :
    ∀ b c d, (identities M0 s.k.J).executor b = some c → c ≠ cre → s.k.M.2.lookup b = some d →
      (identities M0 s'.k.J).executor b = some c ∧ s'.k.M.2.lookup b = some d :=
  other_executors_preserved (I := I) (M0 := M0) s s' cre w x n lw hst.toDEMStep

end CEMRun

end Entelia.CEM
