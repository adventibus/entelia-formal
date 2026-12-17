/-
  Entelia-Core — Proofs: Root over a Concrete Execution Model run (`spec/core.md`: the Root program)

  * `root_ownership_consistency`: in every state of a Concrete Execution Model run in which Root conforms
    with canonical names, restores included, Root owns every endpoint of `RootHolds` of its data: its entries
    (ownership consistency), `e₀⁻` (Root keeps its configuration endpoint), and `e₀⁺`
    whenever `e₀⁻` is an entry. From Concrete Execution Model's `registry_entries_owned` with
    `root_keeps_held`.
  * `root_discovery`: a Concrete Execution Model commit whose local execution is an intake of reads and
    Computes, then `duplicate q f σ`, `transfer ⟨f, σ⟩ p` and a Compute, with canonical names, gives the
    requester (the owner of `p̄`) the end `⟨f, σ⟩` of a new channel and the owner of `q̄` the other end:
    Concrete Execution Model's `lookup_connects_requester` with an intake in front, the shape of Root's
    connect transition.
-/

import Entelia.Core.Bootstrap.Proofs.Root

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM

set_option linter.unusedSectionVars false

variable {N K C : Type} [DecidableEq N] [CommMonoid C]
variable {W X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {I : Instance (ChannelName E0 X) C} {M0 : RawState4 U (ChannelName E0 X) C}

local notation "E" => ChannelName E0 X

/-- Root over a run (the Root program): Root owns every endpoint of `RootHolds` of its data. -/
theorem Bootstrap.root_ownership_consistency (A : Bootstrap.UserRootParams N E K C) {τ : I.T} (hv : Valid4 M0)
    (hge : ∀ x, A.rootDec (A.rootEnc x) = some x) {r0 : U} {d0 : C}
    (hd0 : M0.2.lookup r0 = some d0) (hx0 : A.rootDec d0 = some ([], []))
    (he0 : ownerOf M0 A.e0.dual = some r0) {s : DEMState W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, CEMStep I.ℓ M0 s l s' ∧
      StepConformsTo (A.rootProgram I τ) (.initial r0) s l⟩ (distributedInit M0) s) :
    ∀ b d, (identities M0 s.k.J).executor b = some (.initial r0) → s.k.M.2.lookup b = some d →
      ∀ q, A.RootHolds d q → ownerOf s.k.M q = some b := by
  have hmap : ∀ s1 s2 : DEMState W X U E C,
      StateMachine.Steps ⟨fun s s' => ∃ l, CEMStep I.ℓ M0 s l s' ∧
        StepConformsTo (A.rootProgram I τ) (.initial r0) s l⟩ s1 s2 →
      StateMachine.Steps ⟨fun s s' => ∃ l, RegistryKeepingStep I.ℓ M0 A.RootHolds (.initial r0) s l s'⟩ s1 s2 := by
    intro s1 s2 h
    induction h with
    | refl => exact .refl _
    | step hst _ ih =>
      obtain ⟨l, h1, h2⟩ := hst
      refine .step ⟨l, h1, fun w x n lw hl r hr => ?_⟩ ih
      obtain ⟨hp, hc⟩ := h2 w x n lw hl r hr
      refine ⟨?_, hc⟩
      rcases hp with rfl | hp
      · intro Λ' hlx; exact absurd rfl hlx.1
      · intro Λ' hlx hown; exact A.root_keeps_held hge hp hlx hown
  have hinit : RegistrationConsistentAt M0 A.RootHolds (.initial r0) [] := by
    intro b d q hb hd hq
    have hb' : (if b ∈ M0.2.dom then some (ExecutorIdentity.initial b) else none) = some (ExecutorIdentity.initial r0) := hb
    split at hb'
    · injection hb' with h; injection h with h; subst h
      have hd' : M0.2.lookup b = some d := hd
      rw [hd0] at hd'; cases hd'
      rcases hq with rfl | ⟨x, hx, ⟨n, hn⟩ | ⟨_, n, hn⟩⟩
      · exact he0
      · rw [hx0] at hx; cases hx; cases hn
      · rw [hx0] at hx; cases hx; cases hn
    · cases hb'
  intro b d hb hd q hq
  exact registry_entries_owned hv hinit (hmap _ _ hs) b d q hb hd hq

/-! ## Discovery -/

section Discovery

variable {ℓ : C → C → Prop}

/-- A realized read or Compute. -/
def GlobalReadOrCompute : GlobalStep U E C → Prop
  | .read _ _ _ => True
  | .compute _ _ => True
  | _ => False

/-- A realization splits after an intake of reads and Computes, with the renaming and the
    arrivals unchanged. -/
theorem rpath_readOrCompute_split {a : U} :
    ∀ {ρ : E → E} {α : Endpoint E → C} {wi rest : List (LocalStep E C)} {t : List (GlobalStep U E C)}
      {ρn : E → E}, RealizationWalk a ρ α (wi ++ rest) t ρn → (∀ s ∈ wi, ReadOrCompute s) →
      ∃ ti tr, t = ti ++ tr ∧ ti.length = wi.length ∧ (∀ s ∈ ti, GlobalReadOrCompute s) ∧ RealizationWalk a ρ α rest tr ρn
  | _, _, [], _, t, _, h, _ => ⟨[], t, rfl, rfl, fun _ h => absurd h List.not_mem_nil, h⟩
  | ρ, α, s :: wi, rest, [], ρn, h, hrc => by
    have hs := hrc s List.mem_cons_self
    cases s <;> first | exact hs.elim | simp [RealizationWalk] at h
  | ρ, α, s :: wi, rest, t0 :: t, ρn, h, hrc => by
    have hs := hrc s List.mem_cons_self
    have hw : ∀ s ∈ wi, ReadOrCompute s := fun s' hm => hrc s' (List.mem_cons_of_mem _ hm)
    cases s with
    | read p u v =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨ti, tr, rfl, hl, hti, hr⟩ := rpath_readOrCompute_split h hw
      refine ⟨_ :: ti, tr, rfl, by simp [hl], fun s hm => ?_, hr⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · trivial
      · exact hti s hm
    | compute d =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨ti, tr, rfl, hl, hti, hr⟩ := rpath_readOrCompute_split h hw
      refine ⟨_ :: ti, tr, rfl, by simp [hl], fun s hm => ?_, hr⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · trivial
      · exact hti s hm
    | _ => exact hs.elim

theorem execPath_append {a : U} :
    ∀ {M : RawState4 U E C} {t1 t2 : List (GlobalStep U E C)}, ExecutionPath ℓ a M (t1 ++ t2) →
      ExecutionPath ℓ a M t1 ∧ ExecutionPath ℓ a (applyPath M t1) t2
  | _, [], _, h => ⟨trivial, h⟩
  | _, _ :: _, _, ⟨hl, ha, h⟩ => by
    obtain ⟨h1, h2⟩ := execPath_append h
    exact ⟨⟨hl, ha, h1⟩, h2⟩

theorem applyPath_append :
    ∀ (M : RawState4 U E C) (t1 t2 : List (GlobalStep U E C)),
      applyPath M (t1 ++ t2) = applyPath (applyPath M t1) t2
  | _, [], _ => rfl
  | M, t :: t1, t2 => applyPath_append (apply M t) t1 t2

/-- Reads and Computes keep owners and channels. -/
theorem applyPath_readOrCompute :
    ∀ (M : RawState4 U E C) (t : List (GlobalStep U E C)), (∀ s ∈ t, GlobalReadOrCompute s) →
      (∀ r, ownerOf (applyPath M t) r = ownerOf M r) ∧ (applyPath M t).1.L = M.1.L
  | _, [], _ => ⟨fun _ => rfl, rfl⟩
  | M, s :: t, h => by
    have hs := h s List.mem_cons_self
    have ht : ∀ s ∈ t, GlobalReadOrCompute s := fun s' hm => h s' (List.mem_cons_of_mem _ hm)
    obtain ⟨h1, h2⟩ := applyPath_readOrCompute (apply M s) t ht
    cases s with
    | read p u v => exact ⟨fun r => (h1 r).trans (ownerOf_apply_read M p u v r), h2.trans (L_apply_read M p u v)⟩
    | compute a d => exact ⟨fun r => (h1 r).trans (ownerOf_apply_compute M a d r), h2.trans (L_apply_compute M a d)⟩
    | _ => exact hs.elim

theorem pNames_drop {x : X} {n : Nat} :
    ∀ {i : Nat} {t1 t2 : List (GlobalStep U E C)}, PrescribedNames x n i (t1 ++ t2) →
      PrescribedNames x n (i + t1.length) t2
  | _, [], _, h => h
  | i, _ :: t1, t2, ⟨_, h⟩ => by
    have := pNames_drop (i := i + 1) (t1 := t1) (t2 := t2) h
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem canonical_drop {x : X} {n : Nat} :
    ∀ {i : Nat} {w1 w2 : List (LocalStep E C)}, CanonicalNames x n i (w1 ++ w2) →
      CanonicalNames x n (i + w1.length) w2
  | _, [], _, h => h
  | i, _ :: w1, w2, ⟨_, h⟩ => by
    have := canonical_drop (i := i + 1) (w1 := w1) (w2 := w2) h
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- Discovery (the Root program): a Concrete Execution Model commit of Root's connect transition after an
    intake, with canonical names and a request endpoint `p` that exists before the commit, gives the
    requester (the owner of `p̄`) one end of a new channel `f`, and the owner of `q̄` the other. -/
theorem Bootstrap.root_discovery {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {wi : List (LocalStep E C)} {p q : Endpoint E} {d' : C} {f : E} {σ : Sign}
    (h : CEMStep ℓ M0 s (.commit cre w x n (wi ++ [.duplicate q f σ, .transfer ⟨f, σ⟩ p, .compute d'])) s')
    (hrc : ∀ s ∈ wi, ReadOrCompute s) (hc : CanonicalNames x n 1 (wi ++ [.duplicate q f σ, .transfer ⟨f, σ⟩ p, .compute d']))
    (hpL : p.channel ∈ s.k.M.1.L) :
    ∃ creq cq, ownerOf s.k.M p.dual = some creq ∧ ownerOf s.k.M q.dual = some cq ∧
      f ∉ s.k.M.1.L ∧ ownerOf s'.k.M ⟨f, σ⟩ = some creq ∧
      ownerOf s'.k.M ⟨f, σ.flip⟩ = some cq := by
  obtain ⟨obs, Λ, a, α, t, ρ, k', hR, hid, hr, hw, hM, hP, _⟩ := cemStep_commit_data h (by simp)
  obtain ⟨ti, tr, rfl, hlen, hti, hr⟩ := rpath_readOrCompute_split hr hrc
  obtain ⟨_, hw⟩ := execPath_append hw
  rw [applyPath_append] at hM
  have hP' := pNames_drop hP
  have hc' := canonical_drop hc
  rw [hlen] at hP'
  obtain ⟨hown1, hL1⟩ := applyPath_readOrCompute s.k.M ti hti
  generalize hM1 : applyPath s.k.M ti = M1 at hM hw hown1 hL1
  have hf : f = .allocated x n (1 + wi.length) := hc'.1 f rfl
  rcases tr with _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, rest⟩⟩⟩
  · simp [RealizationWalk] at hr
  · simp [RealizationWalk] at hr
  · simp [RealizationWalk] at hr
  simp only [RealizationWalk] at hr
  obtain ⟨c, f', rfl, c', rfl, rfl, hrest⟩ := hr
  have hnil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons _ _ => simp [RealizationWalk] at hrest
  subst hnil
  have hf' : f' = .allocated x n (1 + wi.length) := hP'.1 f' rfl
  have hff : f' = f := hf'.trans hf.symm
  rw [hff] at hrest hw hM
  simp only [setAt_id_self, renameEndpoint_id] at hw hM hrest
  obtain ⟨hl2, _, hl3, _, hl4, _, _⟩ := hw
  have hM' : s'.k.M = apply (apply (apply M1 (.duplicate a c q f σ)) (.transfer ⟨f, σ⟩ p c'))
      (.compute a d') := hM
  obtain ⟨hqL, _, hq2, hfL⟩ := duplicate_legal_owners hl2
  obtain ⟨_, hp3⟩ := transfer_legal_target hl3
  have hfL2 : f ∈ (apply M1 (.duplicate a c q f σ)).1.L := (mem_L_apply _ _ f).2 (Or.inl rfl)
  have hpL1 : p.channel ∈ M1.1.L := by rw [hL1]; exact hpL
  have hreq : ownerOf M1 p.dual = some c' := by
    rw [ownerOf_apply_duplicate, if_pos (by exact hpL1)] at hp3
    exact hp3
  refine ⟨c', c, by rw [← hown1]; exact hreq, by rw [← hown1]; exact hq2,
    by rw [← hL1]; exact hfL, ?_, ?_⟩
  · rw [hM', ownerOf_apply_compute, ownerOf_apply_transfer hfL2, if_pos rfl]
  · rw [hM', ownerOf_apply_compute, ownerOf_apply_transfer hfL2, if_neg (endpoint_ne_flip f σ), ownerOf_apply_duplicate, if_neg hfL, if_pos rfl,
      newOwner_flip]

end Discovery

end Entelia.Core
