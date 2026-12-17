/-
  Concrete Execution Model — Proofs: discovery, provisioning and access (`spec/cem.md`: guarantees, concrete
  programs)

  The commits of the witness registry and provider programs, each one atomic Concrete Execution Model commit
  with canonical names, and what they do in the actual state. Under canonical names the realization renames
  nothing, so each local step is realized on the same endpoints, and the targets of dup and xfer are the
  owners of the peers at that point (Rules 5.5, 5.6).

  - *Lookup and connect* (registry): read the request on `p`, duplicate the registered
    connection `q` into a new channel `f`, transfer the registry's end of `f` across `p`,
    update the state. Discovery: the requester (owner of `p̄`) gets one end of the new `f`,
    and the owner of `q̄` at that commit the other.
  - *Provision* (provider): read the request on `p`, put the child's data in, duplicate its
    registry connection `qR` into `f`, spawn the child on `e`, transfer its end of `f` to
    the child across `e`, duplicate `e` into `g`, transfer its end of `g` across `p`, update
    the state. Provisioning: the child exists with the data the program chose, and the
    requester holds an end of `g` whose other end the child owns. Access: the child holds an
    end of `f` whose other end is owned by the owner of `q̄R` at that commit, which is the
    registry when `qR` is a connection to the registry. The child's access channel does not
    run through the provider.
-/

import Entelia.CEM.Proofs.RegistrationConsistency

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.TypedProgram

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Owners after one step -/

section Owners

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

theorem ownerOf_apply_compute (M : RawState4 U E C) (a : U) (d : C) (r : Endpoint E) :
    ownerOf (apply M (.compute a d)) r = ownerOf M r := rfl

theorem ownerOf_apply_read (M : RawState4 U E C) (p : Endpoint E) (u v : C) (r : Endpoint E) :
    ownerOf (apply M (.read p u v)) r = ownerOf M r := by
  simp only [apply]
  split
  · split
    · rfl
    · rfl
  · rfl

theorem ownerOf_apply_transfer {M : RawState4 U E C} {p q : Endpoint E} {b : U} (hp : p.channel ∈ M.1.L) (r : Endpoint E) :
    ownerOf (apply M (.transfer p q b)) r = if r = p then some b else ownerOf M r := by
  simp only [apply, dif_pos hp]
  exact ownerOf_reassign M.1 M.2 ⟨p, hp⟩ b r

theorem ownerOf_apply_duplicate (M : RawState4 U E C) (a b : U) (q : Endpoint E) (f : E) (σ : Sign) (r : Endpoint E) :
    ownerOf (apply M (.duplicate a b q f σ)) r =
      if r.channel ∈ M.1.L then ownerOf M r
      else if r.channel = f then some (newOwner σ a b r.sign) else none :=
  ownerOf_addChannelOrient M.1 M.2 σ f a b r

theorem ownerOf_apply_spawn (M : RawState4 U E C) (a b : U) (v : C) (e : E) (σ : Sign) (r : Endpoint E) :
    ownerOf (apply M (.spawn a b v e σ)) r =
      if r.channel ∈ M.1.L then ownerOf M r
      else if r.channel = e then some (newOwner σ a b r.sign) else none :=
  ownerOf_addChannelOrient M.1 (M.2.insert b v) σ e a b r

theorem liveChannels_apply_read (M : RawState4 U E C) (p : Endpoint E) (u v : C) : (apply M (.read p u v)).1.L = M.1.L := by
  simp only [apply]
  split
  · split
    · rfl
    · rfl
  · rfl

theorem liveChannels_apply_compute (M : RawState4 U E C) (a : U) (d : C) : (apply M (.compute a d)).1.L = M.1.L := rfl

theorem liveChannels_apply_transfer (M : RawState4 U E C) (p q : Endpoint E) (b : U) : (apply M (.transfer p q b)).1.L = M.1.L := by
  simp only [apply]
  split
  · rfl
  · rfl

theorem newOwner_self (σ : Sign) (a b : U) : newOwner σ a b σ = a := by cases σ <;> rfl

theorem endpoint_ne_flip (f : E) (σ : Sign) : (⟨f, σ.flip⟩ : Endpoint E) ≠ ⟨f, σ⟩ := by
  intro h; cases σ <;> cases h

theorem endpoint_ne_of_channel_ne {r p : Endpoint E} (h : r.channel ≠ p.channel) : r ≠ p := fun h' => h (by rw [h'])

/-- The owner of the peer of `q`, from the legality of a dup across `q`. -/
theorem duplicate_legal_owners {ℓ : C → C → Prop} {M : RawState4 U E C} {a b : U} {q : Endpoint E} {f : E}
    {σ : Sign} (h : LegalStep ℓ M (.duplicate a b q f σ)) :
    q.channel ∈ M.1.L ∧ ownerOf M q = some a ∧ ownerOf M q.dual = some b ∧ f ∉ M.1.L := by
  obtain ⟨hq, h1, h2, hf⟩ := h
  exact ⟨hq, ownerOf_eq_some.2 ⟨hq, h1⟩, ownerOf_eq_some.2 ⟨hq, h2⟩, hf⟩

/-- The target of an xfer across `q`, from its legality. -/
theorem transfer_legal_target {ℓ : C → C → Prop} {M : RawState4 U E C} {p q : Endpoint E} {b : U}
    (h : LegalStep ℓ M (.transfer p q b)) : p.channel ∈ M.1.L ∧ ownerOf M q.dual = some b := by
  obtain ⟨hp, hq, _, h2⟩ := h
  exact ⟨hp, ownerOf_eq_some.2 ⟨hq, h2⟩⟩

/-- A step that is not `terminate` removes no executor. -/
theorem apply_keeps_executor {ℓ : C → C → Prop} {M : RawState4 U E C} {t : GlobalStep U E C} {a c : U}
    (hl : LegalStep ℓ M t) (ha : actor M t = some a) (hne : ∀ b, t ≠ .terminate b)
    (h : c ∈ M.2.dom) : c ∈ (apply M t).2.dom :=
  Decidable.byContradiction fun h' => hne a (step_dom_removed hl ha h h').1

end Owners

/-! ## The commits -/

section Commits

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

local notation "E" => ChannelName E0 X

variable {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}

/-- The registry's lookup-and-connect commit. -/
def connectSteps (p : Endpoint E) (u v : C) (q : Endpoint E) (f : E) (σ : Sign) (d' : C) :
    List (LocalStep E C) :=
  [.read p u v, .duplicate q f σ, .transfer ⟨f, σ⟩ p, .compute d']

/-- The provider's provisioning commit. -/
def provisionSteps (p : Endpoint E) (u v d1 : C) (qR : Endpoint E) (f : E) (σ1 : Sign) (v0 : C) (e : E)
    (σ : Sign) (g : E) (σ2 : Sign) (d2 : C) : List (LocalStep E C) :=
  [.read p u v, .compute d1, .duplicate qR f σ1, .spawn v0 e σ, .transfer ⟨f, σ1⟩ ⟨e, σ⟩, .duplicate ⟨e, σ⟩ g σ2,
    .transfer ⟨g, σ2⟩ p, .compute d2]

/-- A non-empty Concrete Execution Model commit is a Distributed Execution Model commit with prescribed
    names. -/
theorem cemStep_commit_data {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {lw : List (LocalStep E C)} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s') (hne : lw ≠ []) :
    ∃ obs Λ a α t ρ k', s.right cre = some ⟨w, x, n, Λ, obs⟩ ∧ (identities M0 s.k.J).executor a = some cre ∧
      RealizationWalk a id α lw t ρ ∧ ExecutionPath ℓ a s.k.M t ∧ s'.k.M = applyPath s.k.M t ∧
      PrescribedNames x n 1 t ∧ s'.k = k' := by
  cases h with
  | other h hl => exact absurd (hl _ _ _ _ _ rfl) hne
  | @commit _ _ _ _ obs Λ _ a ρ t _ k' _ hR hid _ hreal hcom _ hP =>
    obtain ⟨_, ⟨_, hw, hM⟩, _, _, _⟩ := hcom
    exact ⟨obs, Λ, a, _, t, ρ, k', hR, hid, hreal.1, hw, hM, hP, rfl⟩

/-- Discovery: a Concrete Execution Model commit of the registry's lookup-and-connect step, with canonical
    names, gives the requester (the owner of `p̄`) one end of a new channel `f`, and the owner of `q̄` at
    that commit the other. -/
theorem lookup_connects_requester {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {p q : Endpoint E} {u v d' : C} {f : E} {σ : Sign}
    (h : CEMStep ℓ M0 s (.commit cre w x n (connectSteps p u v q f σ d')) s')
    (hc : CanonicalNames x n 1 (connectSteps p u v q f σ d')) :
    ∃ creq cq, ownerOf s.k.M p.dual = some creq ∧ ownerOf s.k.M q.dual = some cq ∧
      f ∉ s.k.M.1.L ∧ ownerOf s'.k.M ⟨f, σ⟩ = some creq ∧ ownerOf s'.k.M ⟨f, σ.flip⟩ = some cq := by
  obtain ⟨obs, Λ, a, α, t, ρ, k', hR, hid, hr, hw, hM, hP, _⟩ :=
    cemStep_commit_data h (by simp [connectSteps])
  have hf : f = .allocated x n 2 := hc.2.1 f rfl
  -- the realized steps
  rcases t with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, rest⟩⟩⟩⟩
  · simp [connectSteps, RealizationWalk] at hr
  · simp [connectSteps, RealizationWalk] at hr
  · simp [connectSteps, RealizationWalk] at hr
  · simp [connectSteps, RealizationWalk] at hr
  simp only [connectSteps, RealizationWalk] at hr
  obtain ⟨rfl, c, f', rfl, c', rfl, rfl, hrest⟩ := hr
  have hnil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons _ _ => simp [RealizationWalk] at hrest
  subst hnil
  have hf' : f' = .allocated x n 2 := hP.2.1 f' rfl
  have hff : f' = f := hf'.trans hf.symm
  rw [hff] at hrest hw hM
  simp only [setAt_id_self, renameEndpoint_id] at hw hM hrest
  obtain ⟨hl1, _, hl2, _, hl3, _, hl4, _, _⟩ := hw
  have hM' : s'.k.M = apply (apply (apply (apply s.k.M (.read p.dual (u + α p) v))
      (.duplicate a c q f σ)) (.transfer ⟨f, σ⟩ p c')) (.compute a d') := hM
  -- legality
  obtain ⟨hpL, _⟩ := hl1
  obtain ⟨hqL, _, hq2, hfL⟩ := duplicate_legal_owners hl2
  obtain ⟨_, hp3⟩ := transfer_legal_target hl3
  rw [liveChannels_apply_read] at hfL hqL
  have hfL2 : f ∈ (apply (apply s.k.M (.read p.dual (u + α p) v)) (.duplicate a c q f σ)).1.L :=
    (mem_L_apply _ _ f).2 (Or.inl rfl)
  have hpL1 : p.channel ∈ (apply s.k.M (.read p.dual (u + α p) v)).1.L := by
    rw [liveChannels_apply_read]; exact hpL
  have hreq : ownerOf s.k.M p.dual = some c' := by
    rw [ownerOf_apply_duplicate, if_pos (by exact hpL1), ownerOf_apply_read] at hp3
    exact hp3
  rw [ownerOf_apply_read] at hq2
  refine ⟨c', c, hreq, hq2, hfL, ?_, ?_⟩
  · rw [hM', ownerOf_apply_compute, ownerOf_apply_transfer hfL2, if_pos rfl]
  · rw [hM', ownerOf_apply_compute, ownerOf_apply_transfer hfL2, if_neg (endpoint_ne_flip f σ), ownerOf_apply_duplicate,
      if_neg (by rw [liveChannels_apply_read]; exact hfL), if_pos rfl, newOwner_flip]

/-- Provisioning and access: a Concrete Execution Model commit of the provider's provisioning step, with
    canonical names, creates a child with the data `v0` the program chose; the requester (the owner of `p̄`)
    holds an end of the new channel `g` whose other end the child owns; the child holds an end of the new
    channel `f` whose other end is owned by the owner of `q̄R` at that commit; the provider keeps its end of
    the child's channel `e`. -/
theorem provision_connects_child {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {p qR : Endpoint E} {u v d1 v0 d2 : C} {f e g : E} {σ1 σ σ2 : Sign}
    (h : CEMStep ℓ M0 s (.commit cre w x n (provisionSteps p u v d1 qR f σ1 v0 e σ g σ2 d2)) s')
    (hc : CanonicalNames x n 1 (provisionSteps p u v d1 qR f σ1 v0 e σ g σ2 d2)) :
    ∃ a ch creq cR, (identities M0 s.k.J).executor a = some cre ∧
      ch ∉ s.k.M.2.dom ∧ s'.k.M.2.lookup ch = some v0 ∧
      ownerOf s.k.M p.dual = some creq ∧ ownerOf s.k.M qR.dual = some cR ∧
      ownerOf s'.k.M ⟨g, σ2⟩ = some creq ∧ ownerOf s'.k.M ⟨g, σ2.flip⟩ = some ch ∧
      ownerOf s'.k.M ⟨f, σ1⟩ = some ch ∧ ownerOf s'.k.M ⟨f, σ1.flip⟩ = some cR ∧
      ownerOf s'.k.M ⟨e, σ⟩ = some a ∧ ownerOf s'.k.M ⟨e, σ.flip⟩ = some ch := by
  obtain ⟨obs, Λ, a, α, t, ρ, k', hR, hid, hr, hw, hM, hP, _⟩ :=
    cemStep_commit_data h (by simp [provisionSteps])
  have hf : f = .allocated x n 3 := hc.2.2.1 f rfl
  have he : e = .allocated x n 4 := hc.2.2.2.1 e rfl
  have hg : g = .allocated x n 6 := hc.2.2.2.2.2.1 g rfl
  have hfe : f ≠ e := by rw [hf, he]; intro h; cases h
  have hfg : f ≠ g := by rw [hf, hg]; intro h; cases h
  have heg : e ≠ g := by rw [he, hg]; intro h; cases h
  rcases t with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | ⟨t8, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [provisionSteps, RealizationWalk] at hr; done)
  simp only [provisionSteps, RealizationWalk] at hr
  obtain ⟨rfl, rfl, cR, f', rfl, ch, e', rfl, c5, rfl, c6, g', rfl, c7, rfl, rfl, hrest⟩ := hr
  have hnil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons _ _ => simp [RealizationWalk] at hrest
  subst hnil
  have hff : f' = f := (hP.2.2.1 f' rfl).trans hf.symm
  have hee : e' = e := (hP.2.2.2.1 e' rfl).trans he.symm
  have hgg : g' = g := (hP.2.2.2.2.2.1 g' rfl).trans hg.symm
  rw [hff, hee, hgg] at hw hM
  simp only [setAt_id_self, renameEndpoint_id] at hw hM
  have hw0 := hw
  obtain ⟨hl1, ha1, hl2, ha2, hl3, ha3, hl4, ha4, hl5, _, hl6, _, hl7, _, hl8, _, _⟩ := hw
  -- the intermediate states
  have hL1 := liveChannels_apply_read s.k.M p.dual (u + α p) v
  have hL2 := liveChannels_apply_compute (apply s.k.M (.read p.dual (u + α p) v)) a d1
  obtain ⟨hpL, _⟩ := id hl1
  obtain ⟨hqL, _, hq3, hfL⟩ := duplicate_legal_owners hl3
  rw [hL2, hL1] at hfL hqL
  rw [ownerOf_apply_compute, ownerOf_apply_read] at hq3
  obtain ⟨_, _, hch, heL⟩ := hl4
  have hL3 : ∀ y, y ∈ (apply (apply (apply s.k.M (.read p.dual (u + α p) v)) (.compute a d1))
      (.duplicate a cR qR f σ1)).1.L ↔ y = f ∨ y ∈ s.k.M.1.L := fun y => by
    have := mem_L_apply (apply (apply s.k.M (.read p.dual (u + α p) v)) (.compute a d1))
      (.duplicate a cR qR f σ1) y
    rw [hL2, hL1] at this
    exact this
  have heL' : e ∉ s.k.M.1.L := fun h => heL ((hL3 e).2 (Or.inr h))
  -- the child's channel
  obtain ⟨hfL4, hp5⟩ := transfer_legal_target hl5
  rw [ownerOf_apply_spawn] at hp5
  simp only [Endpoint.dual_channel, Endpoint.dual_sign, if_neg heL, ↓reduceIte, newOwner_flip,
    Option.some.injEq] at hp5
  subst hp5
  obtain ⟨heL5, _, hp6, hgL⟩ := duplicate_legal_owners hl6
  rw [ownerOf_apply_transfer hfL4, if_neg (endpoint_ne_of_channel_ne (by exact hfe.symm)), ownerOf_apply_spawn] at hp6
  simp only [Endpoint.dual_channel, Endpoint.dual_sign, if_neg heL, ↓reduceIte, newOwner_flip,
    Option.some.injEq] at hp6
  subst hp6
  obtain ⟨hgL6, hp7⟩ := transfer_legal_target hl7
  have hpne : p.channel ≠ f ∧ p.channel ≠ e := ⟨fun h => hfL (h ▸ hpL), fun h => heL' (h ▸ hpL)⟩
  have hpL3 : p.channel ∈ (apply (apply (apply s.k.M (.read p.dual (u + α p) v)) (.compute a d1))
      (.duplicate a cR qR f σ1)).1.L := (hL3 _).2 (Or.inr hpL)
  have hpL4 : p.channel ∈ (apply (apply (apply (apply s.k.M (.read p.dual (u + α p) v))
      (.compute a d1)) (.duplicate a cR qR f σ1)) (.spawn a ch v0 e σ)).1.L :=
    (mem_L_apply _ (.spawn a ch v0 e σ) _).2 (Or.inr hpL3)
  have hpL5 : p.channel ∈ (apply (apply (apply (apply (apply s.k.M (.read p.dual (u + α p) v))
      (.compute a d1)) (.duplicate a cR qR f σ1)) (.spawn a ch v0 e σ)) (.transfer ⟨f, σ1⟩ ⟨e, σ⟩ ch)).1.L := by
    rw [liveChannels_apply_transfer]; exact hpL4
  have hpL2 : p.channel ∈ (apply (apply s.k.M (.read p.dual (u + α p) v)) (.compute a d1)).1.L := by
    rw [hL2, hL1]; exact hpL
  simp only [ownerOf_apply_duplicate, ownerOf_apply_transfer hfL4, ownerOf_apply_spawn, ownerOf_apply_compute, ownerOf_apply_read, Endpoint.dual_channel,
    if_pos hpL5, if_neg (endpoint_ne_of_channel_ne (r := p.dual) (p := ⟨f, σ1⟩) hpne.1), if_pos hpL3,
    if_pos hpL2] at hp7
  -- membership facts for the final state
  have hfL3 : f ∈ (apply (apply (apply s.k.M (.read p.dual (u + α p) v))
      (.compute a d1)) (.duplicate a cR qR f σ1)).1.L := (hL3 f).2 (Or.inl rfl)
  have hfL5 : f ∈ (apply (apply (apply (apply (apply s.k.M (.read p.dual (u + α p) v))
      (.compute a d1)) (.duplicate a cR qR f σ1)) (.spawn a ch v0 e σ)) (.transfer ⟨f, σ1⟩ ⟨e, σ⟩ ch)).1.L := by
    rw [liveChannels_apply_transfer]; exact (mem_L_apply _ (.spawn a ch v0 e σ) _).2 (Or.inr hfL3)
  have heL5' : e ∈ (apply (apply (apply (apply (apply s.k.M (.read p.dual (u + α p) v))
      (.compute a d1)) (.duplicate a cR qR f σ1)) (.spawn a ch v0 e σ)) (.transfer ⟨f, σ1⟩ ⟨e, σ⟩ ch)).1.L := by
    rw [liveChannels_apply_transfer]; exact (mem_L_apply _ (.spawn a ch v0 e σ) _).2 (Or.inl rfl)
  have hfL2 : f ∉ (apply (apply s.k.M (.read p.dual (u + α p) v)) (.compute a d1)).1.L := by
    rw [hL2, hL1]; exact hfL
  have heL3 : e ∉ (apply (apply (apply s.k.M (.read p.dual (u + α p) v))
      (.compute a d1)) (.duplicate a cR qR f σ1)).1.L := heL
  have hM' : s'.k.M = apply (apply (apply (apply (apply (apply (apply (apply s.k.M
      (.read p.dual (u + α p) v)) (.compute a d1)) (.duplicate a cR qR f σ1)) (.spawn a ch v0 e σ))
      (.transfer ⟨f, σ1⟩ ⟨e, σ⟩ ch)) (.duplicate a ch ⟨e, σ⟩ g σ2)) (.transfer ⟨g, σ2⟩ p c7)) (.compute a d2) := hM
  -- the child is new
  have hchM : ch ∉ s.k.M.2.dom := fun h => by
    have h1 := apply_keeps_executor hl1 ha1 (fun _ h => by cases h) h
    have h2 := apply_keeps_executor hl2 ha2 (fun _ h => by cases h) h1
    exact hch (apply_keeps_executor hl3 ha3 (fun _ h => by cases h) h2)
  refine ⟨a, ch, c7, cR, hid, hchM, ?_, hp7, hq3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    exact path_lookup_spawn (m := 3) hw0 rfl
  · rw [hM', ownerOf_apply_compute, ownerOf_apply_transfer hgL6, if_pos rfl]
  · rw [hM', ownerOf_apply_compute, ownerOf_apply_transfer hgL6, if_neg (endpoint_ne_flip g σ2), ownerOf_apply_duplicate, if_neg hgL, if_pos rfl,
      newOwner_flip]
  · rw [hM', ownerOf_apply_compute, ownerOf_apply_transfer hgL6, if_neg (endpoint_ne_of_channel_ne hfg), ownerOf_apply_duplicate, if_pos hfL5,
      ownerOf_apply_transfer hfL4, if_pos rfl]
  · rw [hM', ownerOf_apply_compute, ownerOf_apply_transfer hgL6, if_neg (endpoint_ne_of_channel_ne hfg), ownerOf_apply_duplicate, if_pos hfL5,
      ownerOf_apply_transfer hfL4, if_neg (endpoint_ne_flip f σ1), ownerOf_apply_spawn, if_pos hfL3, ownerOf_apply_duplicate, if_neg hfL2,
      if_pos rfl, newOwner_flip]
  · rw [hM', ownerOf_apply_compute, ownerOf_apply_transfer hgL6, if_neg (endpoint_ne_of_channel_ne heg), ownerOf_apply_duplicate, if_pos heL5',
      ownerOf_apply_transfer hfL4, if_neg (endpoint_ne_of_channel_ne hfe.symm), ownerOf_apply_spawn, if_neg heL3, if_pos rfl,
      newOwner_self]
  · rw [hM', ownerOf_apply_compute, ownerOf_apply_transfer hgL6, if_neg (endpoint_ne_of_channel_ne heg), ownerOf_apply_duplicate, if_pos heL5',
      ownerOf_apply_transfer hfL4, if_neg (endpoint_ne_of_channel_ne hfe.symm), ownerOf_apply_spawn, if_neg heL3, if_pos rfl,
      newOwner_flip]

/-- Access: when the far end `q̄R` of the provider's registry connection is owned by `rR` (the actual
    registry, in the intended use) at the commit, the new child owns an end of the new channel `f` whose
    other end `rR` owns. That `q̄R` is not the provider's is not enough: access to the registry needs its
    owner to be the registry. -/
theorem provisioned_child_reaches_registry {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {p qR : Endpoint E} {u v d1 v0 d2 : C} {f e g : E} {σ1 σ σ2 : Sign} {rR : U}
    (h : CEMStep ℓ M0 s (.commit cre w x n (provisionSteps p u v d1 qR f σ1 v0 e σ g σ2 d2)) s')
    (hc : CanonicalNames x n 1 (provisionSteps p u v d1 qR f σ1 v0 e σ g σ2 d2))
    (hreg : ownerOf s.k.M qR.dual = some rR) :
    ∃ ch, ch ∉ s.k.M.2.dom ∧ s'.k.M.2.lookup ch = some v0 ∧
      ownerOf s'.k.M ⟨f, σ1⟩ = some ch ∧ ownerOf s'.k.M ⟨f, σ1.flip⟩ = some rR := by
  obtain ⟨_, ch, _, cR, _, hch, hv0, _, hq, _, _, hf1, hf2, _, _⟩ := provision_connects_child h hc
  rw [hreg] at hq
  cases hq
  exact ⟨ch, hch, hv0, hf1, hf2⟩

end Commits

/-! ## Endpoints kept along a run

Only its owner gives an endpoint away (or ends its channel, or ends), and only a restore
rolls the state back: a commit of any other executor, a right transition and an empty
commit leave it where it is (`path_owner_keep`, Rule 4.12). So once the child and the
registry share a channel, the provider's later steps, its hand-back and its `terminate`
included, do not remove it; it stays as long as the child and the registry keep their ends
and no restore rolls the state back before it. -/

section Kept

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

local notation "E" => ChannelName E0 X

variable {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}

theorem owner_mem_dom {M : RawState4 U E C} (hv : Valid4 M) {p : Endpoint E} {c : U}
    (h : ownerOf M p = some c) : c ∈ M.2.dom := by
  obtain ⟨hp, ho⟩ := ownerOf_eq_some.1 h
  rw [← ho]; exact hv ⟨p, hp⟩

theorem commit_owner_keep {k k' : EMState U E C} {a c : U} {t : List (GlobalStep U E C)}
    {cre crc : ExecutorIdentity U} {p : Endpoint E} (hV : ValidE ℓ M0 k) (hV' : ValidE ℓ M0 k')
    (ha : (identities M0 k.J).executor a = some cre) (hcom : Commit ℓ M0 k a t k')
    (hc : (identities M0 k.J).executor c = some crc) (hown : cre = crc → ownerOf k'.M p = some c)
    (hp : ownerOf k.M p = some c) :
    ownerOf k'.M p = some c ∧ (identities M0 k'.J).executor c = some crc := by
  have hcd : c ∈ k.M.2.dom := (hV.2.2.2.2.1 c).1 (by rw [hc]; rfl)
  obtain ⟨_, ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
  by_cases hca : c = a
  · subst hca
    rw [hc] at ha
    cases ha
    have ho := hown rfl
    refine ⟨ho, ?_⟩
    have hcd' : c ∈ (applyPath k.M t).2.dom := by
      rw [← hM]; exact owner_mem_dom hV'.1 ho
    rw [identities_commit hJ, path_identities_executor hw hcd hcd', hc]
  · refine ⟨?_, ?_⟩
    · rw [hM]; exact path_owner_keep hw hca hp
    · have hcd' : c ∈ (applyPath k.M t).2.dom :=
        Decidable.byContradiction fun h' => hca (path_dom_removed hw hcd h')
      rw [identities_commit hJ, path_identities_executor hw hcd hcd', hc]

/-- One Concrete Execution Model step that is not a restore keeps an endpoint `p` with its owner `c` and `c`
    with its creation `crc`, when every commit of `crc` it is keeps `p` with `c` (the owner retains its
    endpoint). Nothing is assumed of the other executors. -/
theorem owner_kept_step {s s' : DEMState W X U E C} {l : Label W X U E C}
    (hV : ValidE ℓ M0 s.k) (hV' : ValidE ℓ M0 s'.k) (h : CEMStep ℓ M0 s l s')
    (hnr : ∀ i, l ≠ .restore i) {c : U} {crc : ExecutorIdentity U} {p : Endpoint E}
    (hc : (identities M0 s.k.J).executor c = some crc)
    (hown : ∀ w x n lw, l = .commit crc w x n lw → ownerOf s'.k.M p = some c)
    (hp : ownerOf s.k.M p = some c) :
    ownerOf s'.k.M p = some c ∧ (identities M0 s'.k.J).executor c = some crc := by
  cases h.toDEMStep with
  | forget => exact ⟨hp, hc⟩
  | acquire => exact ⟨hp, hc⟩
  | release => exact ⟨hp, hc⟩
  | revoke => exact ⟨hp, hc⟩
  | restore => exact absurd rfl (hnr _)
  | commitEmpty _ _ _ hce =>
    obtain ⟨_, _, _, hM, hJ, _⟩ := id hce
    exact ⟨hM ▸ hp, (identities_emptyCommit hce).symm ▸ hc⟩
  | commit _ ha _ _ hcom _ =>
    exact commit_owner_keep hV hV' ha hcom hc (fun he => by subst he; exact hown _ _ _ _ rfl) hp

/-- The Concrete Execution Model steps of a segment in which the owner `c` (of creation `crc`) of `p`
    retains it and no restore happens. -/
def OwnerKeepsStep (ℓ : C → C → Prop) (M0 : RawState4 U E C) (crc : ExecutorIdentity U) (c : U) (p : Endpoint E)
    (s s' : DEMState W X U E C) : Prop :=
  ∃ l, CEMStep ℓ M0 s l s' ∧ (∀ i, l ≠ .restore i) ∧
    ∀ w x n lw, l = .commit crc w x n lw → ownerOf s'.k.M p = some c

/-- An endpoint stays with its owner along a segment of a Concrete Execution Model run in which the owner
    retains it and no restore happens, whatever the other executors do. -/
theorem owner_kept_along_segment (hv : Valid4 M0) {s1 s2 : DEMState W X U E C} (h0 : CEMReachable ℓ M0 s1)
    {crc : ExecutorIdentity U} {c : U} {p : Endpoint E}
    (hs : StateMachine.Steps ⟨OwnerKeepsStep ℓ M0 crc c p⟩ s1 s2)
    (hc : (identities M0 s1.k.J).executor c = some crc) (hp : ownerOf s1.k.M p = some c) :
    ownerOf s2.k.M p = some c ∧ (identities M0 s2.k.J).executor c = some crc := by
  induction hs with
  | refl => exact ⟨hp, hc⟩
  | step hst _ ih =>
    obtain ⟨l, h1, hnr, hown⟩ := hst
    have h0' : CEMReachable ℓ M0 _ := StateMachine.Steps.trans h0 (.single ⟨l, h1⟩)
    have hV := reachable_valid hv _ (projects_to_em_reachable (W := W) (X := X) _ h0.toDistributed)
    have hV' := reachable_valid hv _ (projects_to_em_reachable (W := W) (X := X) _ h0'.toDistributed)
    obtain ⟨hp', hc'⟩ := owner_kept_step hV hV' h1 hnr hc hown hp
    exact ih h0' hc' hp'

end Kept

end Entelia.CEM
