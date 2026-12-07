/-
  Entelia DEM — Proofs: arrivals, the Acquire case and external commits (D-V1)
-/

import Entelia.Distributed.Proofs.Rights

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem writesTo_cons (q : Endpoint E) (t : GlobalStep U E C) (w : List (GlobalStep U E C)) :
    writesTo q (t :: w) = writesTo q [t] + writesTo q w := by
  cases t <;> simp [writesTo]

theorem foldr_add_snoc (xs : List C) (y : C) :
    (xs ++ [y]).foldr (· + ·) 0 = xs.foldr (· + ·) 0 + y := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih, CommMonoid.add_assoc]

/-- Arrivals after appending a record, when the counting start is within the journal. -/
theorem arrivals_snoc (J : List (Record U E C)) (j : Record U E C) (obs : Nat) (cre : ExecutorIdentity U)
    (κ : E → Option (ChannelIdentity E)) (p : Endpoint E) (h : max obs (allocIndex (κ p.channel)) ≤ J.length) :
    arrivals (J ++ [j]) obs cre κ p =
      arrivals J obs cre κ p + (if j.actorIdentity = cre then 0 else writesTo p.dual j.steps) := by
  unfold arrivals
  rw [List.drop_append_of_le_length h, List.map_append, List.map_singleton, foldr_add_snoc]

theorem arrivals_from_length (J : List (Record U E C)) (cre : ExecutorIdentity U) (κ : E → Option (ChannelIdentity E))
    (p : Endpoint E) : arrivals J J.length cre κ p = 0 := by
  unfold arrivals
  rw [List.drop_eq_nil_of_le (Nat.le_max_left _ _)]
  rfl

/-- A known channel's allocation index is within the journal. -/
theorem allocIndex_le {J : List (Record U E C)} {e : E} :
    allocIndex ((identities M0 J).channel e) ≤ J.length := by
  cases h : (identities M0 J).channel e with
  | none => exact Nat.zero_le _
  | some r =>
    cases r with
    | initial => exact Nat.zero_le _
    | allocated g i n =>
      obtain ⟨j, hj, _⟩ := identities_channel_allocated h
      have := (List.getElem?_eq_some_iff.1 hj).1
      show i ≤ J.length; omega

/-- One step of another actor adds to `h(p̄)` exactly what it writes there. -/
theorem step_payload_exact {M : RawState4 U E C} {t : GlobalStep U E C} {a c : U}
    {p : Endpoint E} {u : C} (hl : LegalStep ℓ M t) (ha : actor M t = some c) (hc : a ≠ c)
    (hp : ownerOf M p = some a) (hu : payloadOf M p.dual = some u) :
    payloadOf (apply M t) p.dual = some (u + writesTo p.dual [t]) := by
  have hL : p.channel ∈ M.1.L := ownerOf_isSome.1 (by rw [hp]; rfl)
  obtain ⟨g, m⟩ := M
  cases t with
  | compute => simp [apply, writesTo]; exact hu
  | write p' d v =>
    obtain ⟨hp', _⟩ := hl
    simp only [apply, hp', ↓reduceDIte]; rw [payloadOf_updatePayload]
    split
    · next he =>
      have he' : p' = p.dual := by simp only at he; exact he.symm
      subst he'
      simp only [payloadOf, hp', ↓reduceDIte, Option.some.injEq] at hu
      simp [writesTo, hu]
    · next he =>
      have hne : p' ≠ p.dual := fun h => he (by simp only; exact h.symm)
      simp [writesTo, hne]; exact (payloadOf_data g m _ _).trans hu
  | read p' u' v =>
    obtain ⟨hp', _, d, hd⟩ := hl
    have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨p', hp'⟩ : LiveEndpoint g.L))) = some d := hd
    simp only [apply, hp', ↓reduceDIte, hd']; rw [payloadOf_updatePayload]
    split
    · next he =>
      exfalso
      have hpe : p = p'.dual := by rw [← Endpoint.dual_dual p]; exact congrArg Endpoint.dual he
      subst hpe
      simp only [actor] at ha; rw [ha] at hp; simp at hp; exact hc hp.symm
    · simp [writesTo]; exact (payloadOf_data g m _ _).trans hu
  | spawn =>
    simp only [apply]; rw [payloadOf_addChannelOrient]; simp only at hL; simp [hL, writesTo]
    exact hu
  | duplicate =>
    simp only [apply]; rw [payloadOf_addChannelOrient]; simp only at hL; simp [hL, writesTo]
    exact hu
  | transfer p' q b =>
    simp only [apply, writesTo]; split
    · rw [payloadOf_reassign]; simp; exact hu
    · simp; exact hu
  | close e =>
    simp only [apply, writesTo]; rw [payloadOf_removeChannel]
    have : p.channel ≠ e := fun h => by
      rw [close_owner hl ha p h] at hp; simp at hp; exact hc hp.symm
    simp [this]; exact hu
  | terminate => simp [apply, writesTo]; exact hu

theorem path_payload_exact {a c : U} {p : Endpoint E} (hc : a ≠ c) :
    ∀ {M : RawState4 U E C} {w} {u : C}, ExecutionPath ℓ c M w → ownerOf M p = some a →
      payloadOf M p.dual = some u → payloadOf (applyPath M w) p.dual = some (u + writesTo p.dual w)
  | _, [], u, _, _, hu => by simp [applyPath, writesTo]; exact hu
  | _, t :: _, u, ⟨hl, ha, hw⟩, hp, hu => by
    have h1 := step_payload_exact hl ha hc hp hu
    have h2 := path_payload_exact hc hw (step_owner_keep hl ha (Ne.symm (Ne.symm hc)) hp) h1
    simp only [applyPath]; rw [h2, CommMonoid.add_assoc, ← writesTo_cons]

/-- Another actor writes nothing to an endpoint `a` owns. -/
theorem path_writes_zero {a c : U} {q : Endpoint E} (hc : a ≠ c) :
    ∀ {M : RawState4 U E C} {w}, ExecutionPath ℓ c M w → ownerOf M q = some a → writesTo q w = 0
  | _, [], _, _ => rfl
  | _, t :: _, ⟨hl, ha, hw⟩, hq => by
    have h2 := path_writes_zero hc hw (step_owner_keep hl ha hc hq)
    rw [writesTo_cons, h2, CommMonoid.add_zero]
    cases t with
    | write q' d v =>
      by_cases he : q' = q
      · subst he; simp only [actor] at ha; rw [ha] at hq; cases hq; exact absurd rfl hc
      · simp [writesTo, he]
    | _ => rfl

theorem arrivals_congr {J : List (Record U E C)} {obs : Nat} {cre : ExecutorIdentity U}
    {κ κ' : E → Option (ChannelIdentity E)} {p : Endpoint E} (h : κ p.channel = κ' p.channel) :
    arrivals J obs cre κ p = arrivals J obs cre κ' p := by
  unfold arrivals; rw [h]

/-- The Acquire case: the observed view is related, with no arrivals yet. -/
theorem viewRelated_observe {k : EMState U E C} {a : U} {cre : ExecutorIdentity U} (hV : ValidE ℓ M0 k)
    (ha : (identities M0 k.J).executor a = some cre) : ViewRelated M0 (observe k a) k.J.length k cre := by
  have hdom : a ∈ k.M.2.dom := (hV.2.2.2.2.1 a).1 (by rw [ha]; rfl)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (FinMap.mem_dom.1 hdom)
  refine ⟨a, ha, by simp [observe, hd], fun p hp => ?_⟩
  have hp' : ownerOf k.M p = some a := hp
  have hL : p.channel ∈ k.M.1.L := ownerOf_isSome.1 (by rw [hp']; rfl)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1
    (payloadOf_isSome (p := p.dual) |>.2 (by rw [Endpoint.dual_channel]; exact hL))
  have hinc : (observe k a).incoming p = u := by simp [observe, hu]
  refine ⟨hp', ?_, fun _ => arrivals_from_length _ _ _ _⟩
  rw [arrivals_from_length, hinc, hu, CommMonoid.add_zero]

/-- D-V1 (external commits). -/
theorem other_commit_keeps_related : OtherCommitKeepsRelated ℓ M0 := by
  intro Λ obs k k' cre c t hV hobs ⟨a, ha, hpriv, hown⟩ hc hcom
  obtain ⟨crec, ⟨_, hw, hM⟩, hcrec, hJ, _⟩ := hcom
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hdom : a ∈ k.M.2.dom := FinMap.mem_dom.2 (by rw [hpriv]; rfl)
  have hE := context_monotonicity (ℓ := ℓ) (M0 := M0) k k' c t ⟨crec, ⟨‹_›, hw, hM⟩, hcrec, hJ, ‹_›⟩ a hac hdom
  have hT := commit_identities (ℓ := ℓ) (M0 := M0) k k' c t ⟨crec, ⟨‹_›, hw, hM⟩, hcrec, hJ, ‹_›⟩
  have hdom' : a ∈ k'.M.2.dom := FinMap.mem_dom.2 (by rw [hE.1, hpriv]; rfl)
  have hcre : crec ≠ cre := fun h => hc (h ▸ hcrec)
  refine ⟨a, (hT.1 a hdom hdom').trans ha, hE.1.trans hpriv, fun p hp => ?_⟩
  obtain ⟨ho, hpay, hboth⟩ := hown p hp
  obtain ⟨ho', hκ', _, _⟩ := hE.2 p ho
  have hle : max obs (allocIndex ((identities M0 k.J).channel p.channel)) ≤ k.J.length :=
    Nat.max_le.2 ⟨hobs, allocIndex_le⟩
  have hA : arrivals k'.J obs cre (identities M0 k'.J).channel p =
      arrivals k.J obs cre (identities M0 k.J).channel p + writesTo p.dual t := by
    rw [arrivals_congr hκ', hJ, arrivals_snoc _ _ _ _ _ _ hle]
    simp only [hcre, ite_false]
  refine ⟨ho', ?_, fun hpd => ?_⟩
  · rw [hM, path_payload_exact hac hw ho hpay, hA, CommMonoid.add_assoc]
  · rw [hA, hboth hpd, CommMonoid.zero_add]
    exact path_writes_zero hac hw (hown p.dual hpd).1

/-- An empty commit keeps every view related: it changes only the journal, by a record
    with no steps. -/
theorem viewRelated_commitEmpty {Λ : LocalView E C} {obs : Nat} {k k' : EMState U E C} {cre : ExecutorIdentity U}
    {a : U} {V : Context E C} (hobs : obs ≤ k.J.length) (h : ViewRelated M0 Λ obs k cre)
    (hce : EmptyCommit M0 k a V k') : ViewRelated M0 Λ obs k' cre := by
  have hids := identities_emptyCommit hce
  obtain ⟨_, _, _, hM, hJ, _⟩ := hce
  have hA : ∀ p, arrivals k'.J obs cre (identities M0 k'.J).channel p = arrivals k.J obs cre (identities M0 k.J).channel p := by
    intro p
    have hle : max obs (allocIndex ((identities M0 k.J).channel p.channel)) ≤ k.J.length :=
      Nat.max_le.2 ⟨hobs, allocIndex_le⟩
    rw [hids, hJ, arrivals_snoc _ _ _ _ _ _ hle]
    split <;> simp [writesTo, CommMonoid.add_zero]
  obtain ⟨b, hb, hpriv, hown⟩ := h
  refine ⟨b, by rw [hids]; exact hb, by rw [hM]; exact hpriv, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hown p hp
  exact ⟨by rw [hM]; exact h1, by rw [hM, hA]; exact h2, fun hd => by rw [hA]; exact h3 hd⟩

end Entelia.Distributed
