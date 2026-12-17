/-
  Concrete Execution Model — Proofs: registration consistency (`spec/cem.md`: the guarantees of the concrete
  model, concrete programs)

  A registry is an ordinary executor whose data name a set of endpoints, its entries
  (`Reg d q`: data `d` register `q`). Registration consistency: in every state, every entry
  of the registry's data is an endpoint the registry owns. It is proved for every Concrete Execution Model
  run in which the registry's commits conform to a program that keeps its entries among its own
  endpoints on its view (`KeepsEntriesOwned`) and use canonical names. Nothing is assumed of
  any other executor. The invariant is kept by every transition: Worker faults (acquire,
  release, revoke; a failed Worker makes no transition) and restore included, since it holds
  at the replay of every prefix of the journal.

  Two facts carry the proof. Under canonical names the realization renames nothing
  (`rpath_id_of_canonical`), so the registry's view after its commit is its local result. And no other
  executor can take an endpoint the registry owns, or change its data (`path_owner_keep`,
  `path_lookup_other`).
-/

import Entelia.CEM.Proofs.Provenance

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized

set_option linter.unusedSectionVars false

/-! ## Invariants over every prefix of a journal -/

section Prefix

variable {U E C : Type}

/-- `P` holds at every prefix of `J`. -/
def AtEveryPrefix (P : List (Record U E C) → Prop) (J : List (Record U E C)) : Prop :=
  ∀ i ≤ J.length, P (J.take i)

theorem atEveryPrefix_take {P : List (Record U E C) → Prop} {J : List (Record U E C)}
    (h : AtEveryPrefix P J) (m : Nat) : AtEveryPrefix P (J.take m) := by
  intro i hi
  rw [List.take_take]
  have : min i m = i := by simp [List.length_take] at hi; omega
  rw [this]
  exact h i (by simp [List.length_take] at hi; omega)

theorem atEveryPrefix_append {P : List (Record U E C) → Prop} {J : List (Record U E C)}
    {r : Record U E C} (h : AtEveryPrefix P J) (h' : P (J ++ [r])) : AtEveryPrefix P (J ++ [r]) := by
  intro i hi
  by_cases hle : i ≤ J.length
  · rw [List.take_append_of_le_length hle]; exact h i hle
  · have : i = J.length + 1 := by simp at hi; omega
    subst this
    rw [List.take_of_length_le (by simp)]
    exact h'

theorem atEveryPrefix_full {P : List (Record U E C) → Prop} {J : List (Record U E C)}
    (h : AtEveryPrefix P J) : P J := by
  have := h J.length (Nat.le_refl _)
  rwa [List.take_length] at this

end Prefix

/-! ## No renaming under canonical names -/

section Rename

variable {U E0 X C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

theorem setAt_id_self {α : Type} [DecidableEq α] (e : α) : setAt id e e = id := by
  funext y
  unfold setAt
  split
  · next h => subst h; rfl
  · rfl

/-- A realization from the identity renaming, with canonical local names and the prescribed
    actual names, ends with the identity renaming. -/
theorem rpath_id_of_canonical {a : U} {x : X} {n : Nat} :
    ∀ {i : Nat} {α : Endpoint (ChannelName E0 X) → C} {lw : List (LocalStep (ChannelName E0 X) C)}
      {t : List (GlobalStep U (ChannelName E0 X) C)} {ρn : ChannelName E0 X → ChannelName E0 X},
      RealizationWalk a id α lw t ρn → CanonicalNames x n i lw → PrescribedNames x n i t → ρn = id
  | _, _, [], [], _, h, _, _ => h
  | _, _, [], _ :: _, _, h, _, _ => absurd h id
  | _, _, _ :: _, [], _, h, _, _ => by cases ‹LocalStep (ChannelName E0 X) C› <;> simp [RealizationWalk] at h
  | i, α, s0 :: lw, t0 :: w, ρn, h, ⟨hc0, hc⟩, ⟨hp0, hp⟩ => by
    cases s0 with
    | spawn v e σ =>
      obtain ⟨c, e', ht, hr⟩ := h
      subst ht
      have h1 : e = .allocated x n i := hc0 e rfl
      have h2 : e' = .allocated x n i := hp0 e' rfl
      rw [h1, h2, setAt_id_self] at hr
      exact rpath_id_of_canonical hr hc hp
    | duplicate q f σ =>
      obtain ⟨c, f', ht, hr⟩ := h
      subst ht
      have h1 : f = .allocated x n i := hc0 f rfl
      have h2 : f' = .allocated x n i := hp0 f' rfl
      rw [h1, h2, setAt_id_self] at hr
      exact rpath_id_of_canonical hr hc hp
    | transfer => obtain ⟨_, _, hr⟩ := h; exact rpath_id_of_canonical hr hc hp
    | compute => exact rpath_id_of_canonical h.2 hc hp
    | write => exact rpath_id_of_canonical h.2 hc hp
    | read => exact rpath_id_of_canonical h.2 hc hp
    | close => exact rpath_id_of_canonical h.2 hc hp
    | terminate => exact rpath_id_of_canonical h.2 hc hp

/-- Under the identity renaming, the updated view is the local result. -/
theorem updR_id_eq {Λ' Λ'' : LocalView (ChannelName E0 X) C} (h : ViewAfterCommit id Λ' Λ'') :
    Λ''.data = Λ'.data ∧ ∀ r, Λ''.owned r ↔ Λ'.owned r := by
  refine ⟨h.1, fun r => ?_⟩
  rw [h.2.1 r]
  constructor
  · rintro ⟨r0, h0, rfl⟩; rw [renameEndpoint_id]; exact h0
  · intro hr; exact ⟨r, hr, renameEndpoint_id r⟩

end Rename

/-! ## Registration consistency -/

section Registry

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

local notation "E" => ChannelName E0 X

variable {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}

/-- At the replay of `J`: every entry of the registry `creR`'s data is an endpoint it
    owns. -/
def RegistrationConsistentAt (M0 : RawState4 U (ChannelName E0 X) C) (Reg : C → Endpoint (ChannelName E0 X) → Prop) (creR : ExecutorIdentity U)
    (J : List (Record U (ChannelName E0 X) C)) : Prop :=
  ∀ b d q, (identities M0 J).executor b = some creR → (replay M0 J).2.lookup b = some d → Reg d q →
    ownerOf (replay M0 J) q = some b

/-- The registry's program keeps its entries among its endpoints, on its view. -/
def KeepsEntriesOwned (ℓ : C → C → Prop) (Reg : C → Endpoint (ChannelName E0 X) → Prop)
    (Λ : LocalView (ChannelName E0 X) C) (lw : List (LocalStep (ChannelName E0 X) C)) : Prop :=
  ∀ Λ', LocalExecution ℓ Λ lw (some Λ') → (∀ q, Reg Λ.data q → Λ.owned q) →
    ∀ q, Reg Λ'.data q → Λ'.owned q

/-- A Concrete Execution Model step in which a commit of the registry keeps its entries and has canonical
    names. -/
def RegistryKeepingStep (ℓ : C → C → Prop) (M0 : RawState4 U (ChannelName E0 X) C)
    (Reg : C → Endpoint (ChannelName E0 X) → Prop) (creR : ExecutorIdentity U) (s : DEMState W X U (ChannelName E0 X) C)
    (l : Label W X U (ChannelName E0 X) C) (s' : DEMState W X U (ChannelName E0 X) C) : Prop :=
  CEMStep ℓ M0 s l s' ∧
    ∀ w x n lw, l = .commit creR w x n lw → ∀ r, s.right creR = some r →
      KeepsEntriesOwned ℓ Reg r.view lw ∧ CanonicalNames r.id r.count 1 lw

/-- The invariant: registration consistency at every journal prefix, and on the view of a
    held right of the registry. -/
def RegistrationInvariant (M0 : RawState4 U (ChannelName E0 X) C) (Reg : C → Endpoint (ChannelName E0 X) → Prop) (creR : ExecutorIdentity U)
    (s : DEMState W X U (ChannelName E0 X) C) : Prop :=
  AtEveryPrefix (RegistrationConsistentAt M0 Reg creR) s.k.J ∧
    ∀ r, s.right creR = some r → ∀ q, Reg r.view.data q → r.view.owned q

theorem registrationInvariant_init {Reg : C → Endpoint E → Prop} {creR : ExecutorIdentity U} (h0 : RegistrationConsistentAt M0 Reg creR []) :
    RegistrationInvariant (W := W) M0 Reg creR (distributedInit M0) := by
  refine ⟨fun i _ => by
    show RegistrationConsistentAt M0 Reg creR (List.take i [])
    rw [List.take_nil]; exact h0, fun r hr => ?_⟩
  simp [distributedInit] at hr

theorem registrationConsistentAt_current {Reg : C → Endpoint E → Prop} {creR : ExecutorIdentity U} {k : EMState U E C}
    (hV : ValidE ℓ M0 k) (h : RegistrationConsistentAt M0 Reg creR k.J) :
    ∀ b d q, (identities M0 k.J).executor b = some creR → k.M.2.lookup b = some d → Reg d q →
      ownerOf k.M q = some b := by
  intro b d q hb hd hq
  have := h b d q hb (by rw [hV.2.2.1]; exact hd) hq
  rwa [hV.2.2.1] at this

/-- The invariant across one transition. -/
theorem registrationInvariant_step (hv : Valid4 M0) {Reg : C → Endpoint E → Prop} {r0 : U}
    {s s' : DEMState W X U E C} {l : Label W X U E C} (hs : DEMReachable ℓ M0 s)
    (hst : RegistryKeepingStep ℓ M0 Reg (.initial r0) s l s') (hI : RegistrationInvariant M0 Reg (.initial r0) s) :
    RegistrationInvariant M0 Reg (.initial r0) s' := by
  obtain ⟨hst, hconf⟩ := hst
  obtain ⟨hP, hW⟩ := hI
  have hs' : DEMReachable ℓ M0 s' := distributedReachable_step hs ⟨l, hst.toDEMStep⟩
  have hV : ValidE ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s hs)
  have hV' : ValidE ℓ M0 s'.k := reachable_valid hv s'.k (projects_to_em_reachable (W := W) (X := X) s' hs')
  have hreg := registrationConsistentAt_current hV (atEveryPrefix_full hP)
  cases hst with
  | other h hne =>
    cases h with
    | forget => exact ⟨hP, hW⟩
    | @acquire cre w x a hnone ha hex _ =>
      refine ⟨hP, fun r hr q hq => ?_⟩
      dsimp only at hr
      by_cases hc : ExecutorIdentity.initial r0 = cre
      · subst hc
        rw [setAt_self] at hr
        cases hr
        obtain ⟨cre', hd, hcre', _⟩ := hex
        obtain ⟨d, hdd⟩ := FinMap.mem_dom_iff_exists.1 hd
        have hq' : Reg d q := by
          have : (observe s.k a).data = d := by simp [observe, hdd]
          rw [← this]; exact hq
        exact hreg a d q ha hdd hq'
      · rw [setAt_ne _ _ hc] at hr; exact hW r hr q hq
    | @release cre =>
      refine ⟨hP, fun r hr q hq => ?_⟩
      dsimp only at hr
      by_cases hc : ExecutorIdentity.initial r0 = cre
      · subst hc; simp [setAt_self] at hr
      · rw [setAt_ne _ _ hc] at hr; exact hW r hr q hq
    | @revoke cre =>
      refine ⟨hP, fun r hr q hq => ?_⟩
      dsimp only at hr
      by_cases hc : ExecutorIdentity.initial r0 = cre
      · subst hc; simp [setAt_self] at hr
      · rw [setAt_ne _ _ hc] at hr; exact hW r hr q hq
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n obs Λ a V k' hR hid hrep hce =>
      have hids := identities_emptyCommit hce
      obtain ⟨cre', _, _, hM, hJ, _⟩ := hce
      refine ⟨?_, fun r hr q hq => ?_⟩
      · show AtEveryPrefix (RegistrationConsistentAt M0 Reg (.initial r0)) k'.J
        rw [hJ] at hids ⊢
        refine atEveryPrefix_append hP ?_
        have hr' : replay M0 (s.k.J ++ [⟨s.k.η, cre', [], some V⟩]) = replay M0 s.k.J := by
          have h1 := hV'.2.2.1; have h2 := hV.2.2.1
          change replay M0 k'.J = k'.M at h1
          rw [hJ] at h1; rw [h1, hM, h2]
        intro b d q hb hd hq
        rw [hids] at hb; rw [hr'] at hd ⊢
        exact atEveryPrefix_full hP b d q hb hd hq
      · dsimp only at hr
        by_cases hc : ExecutorIdentity.initial r0 = cre
        · subst hc
          rw [setAt_self] at hr
          cases hr
          exact hW _ hR q hq
        · rw [setAt_ne _ _ hc] at hr; exact hW r hr q hq
    | @restore i k' hr =>
      obtain ⟨_, rfl⟩ := hr
      exact ⟨atEveryPrefix_take hP _, fun r hr => by simp at hr⟩
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR hid hlx hreal hcom hnext hPN =>
    have hcom0 := hcom
    obtain ⟨_, ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
    have hids := identities_commit (M0 := M0) hJ
    have hrep' : replay M0 k'.J = k'.M := hV'.2.2.1
    by_cases hc : ExecutorIdentity.initial r0 = cre
    · -- the registry's own commit
      subst hc
      obtain ⟨hkeep, hcan⟩ := hconf w x n lw rfl _ hR
      have hρ : ρ = id := rpath_id_of_canonical hreal.1 hcan hPN
      subst hρ
      cases r with
      | none =>
        have hterm := localExecutionPath_none_terminate hlx.1.2
        have hgone : a ∉ (applyPath s.k.M t).2.dom := path_rede_gone hw (realizationWalk_terminate hreal.1 hterm)
        have hr0 : r' = none := hnext
        subst hr0
        refine ⟨?_, fun r hr => by simp [setAt_self] at hr⟩
        show AtEveryPrefix (RegistrationConsistentAt M0 Reg (.initial r0)) k'.J
        rw [hJ] at hids hrep' ⊢
        refine atEveryPrefix_append hP ?_
        intro b d q hb hd hq
        rw [hrep', hM] at hd
        rw [hids] at hb
        have hb' : b ∈ (applyPath s.k.M t).2.dom := FinMap.mem_dom_iff_exists.2 ⟨d, hd⟩
        by_cases hbd : b ∈ s.k.M.2.dom
        · rw [path_identities_executor hw hbd hb'] at hb
          have hba : b = a := hV.2.2.2.2.2.1 b a _ hb hid
          subst hba
          exact absurd hb' hgone
        · rcases idPath_exec_cases hb with h1 | ⟨m, h1⟩
          · exact absurd ((hV.2.2.2.2.1 b).1 (by rw [h1]; rfl)) hbd
          · cases h1
      | some Λ' =>
        obtain ⟨Λ'', hupd, hr'⟩ := hnext
        subst hr'
        obtain ⟨hpriv, hown⟩ := updR_id_eq hupd
        obtain ⟨hobs, hrel⟩ := (relatedInvariant_of_reachable hv hs).2 _ _ hR
        have hrel' := own_commit_keeps_related (ℓ := ℓ) (M0 := M0) Λ Λ' Λ'' obs s.k k' (.initial r0) a lw t id hV hobs
          hrel hid hlx.1 hreal hcom0 hupd
        have hkeep' := hkeep Λ' hlx.1 (hW _ hR)
        refine ⟨?_, fun r hr q hq => ?_⟩
        · show AtEveryPrefix (RegistrationConsistentAt M0 Reg (.initial r0)) k'.J
          have hk' : RegistrationConsistentAt M0 Reg (.initial r0) k'.J := by
            intro b d q hb hd hq
            obtain ⟨a1, ha1, hpriv1, hown1⟩ := hrel'
            have hba : b = a1 := hV'.2.2.2.2.2.1 b a1 _ hb ha1
            subst hba
            rw [hrep'] at hd ⊢
            rw [hpriv1] at hd
            cases hd
            rw [hpriv] at hq
            exact (hown1 q ((hown q).2 (hkeep' q hq))).1
          rw [hJ] at hk' ⊢
          exact atEveryPrefix_append hP hk'
        · dsimp only at hr
          rw [setAt_self] at hr
          cases hr
          rw [hpriv] at hq
          exact (hown q).2 (hkeep' q hq)
    · -- another executor's commit
      refine ⟨?_, fun r0' hr q hq => ?_⟩
      · show AtEveryPrefix (RegistrationConsistentAt M0 Reg (.initial r0)) k'.J
        rw [hJ] at hids hrep' ⊢
        refine atEveryPrefix_append hP ?_
        intro b d q hb hd hq
        rw [hrep', hM] at hd ⊢
        rw [hids] at hb
        have hb' : b ∈ (applyPath s.k.M t).2.dom := FinMap.mem_dom_iff_exists.2 ⟨d, hd⟩
        by_cases hbd : b ∈ s.k.M.2.dom
        · rw [path_identities_executor hw hbd hb'] at hb
          have hba : b ≠ a := fun h => hc (by subst h; rw [hb] at hid; exact Option.some.inj hid)
          rw [path_lookup_other hw hba hbd] at hd
          exact path_owner_keep hw hba (hreg b d q hb hd hq)
        · rcases idPath_exec_cases hb with h1 | ⟨m, h1⟩
          · exact absurd ((hV.2.2.2.2.1 b).1 (by rw [h1]; rfl)) hbd
          · cases h1
      · dsimp only at hr
        rw [setAt_ne _ _ hc] at hr
        exact hW r0' hr q hq

/-- Registration consistency: in every state of a Concrete Execution Model run in which the registry
    `initial r0` keeps its entries and uses canonical names, from an initial state where it holds, every
    entry of the registry's data is an endpoint the registry owns. Worker faults and
    restores included; nothing is assumed of other executors. -/
theorem registry_entries_owned (hv : Valid4 M0) {Reg : C → Endpoint E → Prop} {r0 : U}
    (h0 : RegistrationConsistentAt M0 Reg (.initial r0) []) {s : DEMState W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, RegistryKeepingStep ℓ M0 Reg (.initial r0) s l s'⟩ (distributedInit M0) s) :
    ∀ b d q, (identities M0 s.k.J).executor b = some (.initial r0) → s.k.M.2.lookup b = some d → Reg d q →
      ownerOf s.k.M q = some b := by
  have hinv : ∀ s1 s2 : DEMState W X U E C,
      StateMachine.Steps ⟨fun s s' => ∃ l, RegistryKeepingStep ℓ M0 Reg (.initial r0) s l s'⟩ s1 s2 →
      DEMReachable ℓ M0 s1 → RegistrationInvariant M0 Reg (.initial r0) s1 →
      DEMReachable ℓ M0 s2 ∧ RegistrationInvariant M0 Reg (.initial r0) s2 := by
    intro s1 s2 h
    induction h with
    | refl => exact fun h1 hI => ⟨h1, hI⟩
    | step hst _ ih =>
      obtain ⟨l, hst⟩ := hst
      exact fun h1 hI => ih (distributedReachable_step h1 ⟨l, hst.1.toDEMStep⟩) (registrationInvariant_step hv h1 hst hI)
  obtain ⟨hsr, hI⟩ := hinv _ _ hs (.refl _) (registrationInvariant_init h0)
  have hV : ValidE ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s hsr)
  exact registrationConsistentAt_current hV (atEveryPrefix_full hI.1)

end Registry

end Entelia.CEM
