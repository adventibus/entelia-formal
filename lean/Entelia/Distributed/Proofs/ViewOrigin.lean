/-
  Entelia Distributed Execution Model — Proofs: where the endpoints of a view after its own commit come from
  (`spec/distributed.md`: restorable points and the Store's representation, arrival locality)

  After an activation's own commit, every endpoint of the updated view is an endpoint of the
  view before it, or an endpoint of a channel the commit allocated. So the arrivals of a held
  right are needed only at the endpoints of its view: those of the earlier view are carried,
  and a new channel has none.
-/

import Entelia.Distributed.Proofs.OwnCommits

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-- Every endpoint of `Λ`, renamed by `ρ`, is an endpoint of `Λ0`, or of a channel allocated
    by a record numbered above `n0`. -/
def ViewOrigin (Λ0 : LocalView E C) (n0 : Nat) (ρ : E → E) (Λ : LocalView E C) (ι : Identities U E) : Prop :=
  ∀ r, Λ.owned r → Λ0.owned (renameEndpoint ρ r) ∨
    ∃ g i n, ι.channel (ρ r.channel) = some (.allocated g i n) ∧ n0 < i

section Walk

variable {Jf : List (Record U E C)} {obs : Nat} {cre : ExecutorIdentity U} {a : U}

theorem viewOrigin_step {Λ0 : LocalView E C} {n0 gi i n : Nat} (hn0 : n0 < i) {s : LocalStep E C}
    {t : GlobalStep U E C} {Λ Λ1 : LocalView E C} {M : RawState4 U E C} {ρ ρ1 : E → E}
    {α α1 : Endpoint E → C} {ι : Identities U E}
    (h : WalkInvariant Jf obs cre a Λ M ρ α ι) (ho : ViewOrigin Λ0 n0 ρ Λ ι) (hll : LegalLocalStep ℓ Λ s)
    (hap : applyLocalStep Λ s = some Λ1) (hs : RealizationWalkStep a ρ α s t ρ1 α1) (hlt : LegalStep ℓ M t) :
    ViewOrigin Λ0 n0 ρ1 Λ1 (identitiesStep gi i n ι t) := by
  obtain ⟨g, m⟩ := M
  have hold : ∀ f, ¬ Λ.KnowsChannel f → ∀ r, Λ.owned r → r.channel ≠ f := fun f hf r hr he =>
    hf ⟨r.sign, by have : r = ⟨f, r.sign⟩ := endpoint_eq he rfl; rw [← this]; exact hr⟩
  -- an endpoint kept from `Λ` across an allocation of local `f` at actual `f'`
  have keep : ∀ f f', ¬ Λ.KnowsChannel f → f' ∉ g.L → ∀ r, Λ.owned r →
      Λ0.owned (renameEndpoint (setAt ρ f f') r) ∨
        ∃ g' i' n', updateAt ι.channel f' (some (.allocated gi i n)) (setAt ρ f f' r.channel) =
          some (.allocated g' i' n') ∧ n0 < i' := by
    intro f f' hf hf' r hr
    have hrf : r.channel ≠ f := hold f hf r hr
    have hρ : setAt ρ f f' r.channel = ρ r.channel := setAt_ne _ _ hrf
    have hρf : ρ r.channel ≠ f' := fun he => hf' (he ▸ h.mem_L hr)
    have hre : renameEndpoint (setAt ρ f f') r = renameEndpoint ρ r := by
      simp only [renameEndpoint, hρ]
    rw [hre, hρ, upd_ne _ _ hρf]
    exact ho r hr
  have fresh : ∀ f f', setAt ρ f f' f = f' ∧
      updateAt ι.channel f' (some (.allocated gi i n)) f' = some (.allocated gi i n) :=
    fun f f' => ⟨setAt_self _ _ _, upd_self _ _ _⟩
  cases s with
  | compute d' =>
    obtain ⟨rfl, h1, h2⟩ := hs; subst ρ1 α1
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap; exact ho
  | write p d v =>
    obtain ⟨rfl, h1, h2⟩ := hs; subst ρ1 α1
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap; exact ho
  | read p u v =>
    obtain ⟨rfl, h1, h2⟩ := hs; subst ρ1 α1
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap; exact ho
  | spawn v e σ =>
    obtain ⟨c, e', rfl, rfl, rfl⟩ := hs
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    obtain ⟨_, hne⟩ := hll
    obtain ⟨_, _, _, he'⟩ := hlt
    rintro r (hr | rfl)
    · exact keep e e' hne he' r hr
    · exact Or.inr ⟨gi, i, n, by simp only [identitiesStep, (fresh e e').1, (fresh e e').2], hn0⟩
  | duplicate q f σ =>
    obtain ⟨c, f', rfl, rfl, rfl⟩ := hs
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    obtain ⟨_, hne⟩ := hll
    obtain ⟨_, _, _, hf'⟩ := hlt
    rintro r ((hr | rfl) | ⟨rfl, _⟩)
    · exact keep f f' hne hf' r hr
    · exact Or.inr ⟨gi, i, n, by simp only [identitiesStep, (fresh f f').1, (fresh f f').2], hn0⟩
    · exact Or.inr ⟨gi, i, n, by simp only [identitiesStep, (fresh f f').1, (fresh f f').2], hn0⟩
  | transfer p q =>
    obtain ⟨c, rfl, h1, h2⟩ := hs; subst ρ1 α1
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    exact fun r ⟨hr, _⟩ => ho r hr
  | close e =>
    obtain ⟨rfl, h1, h2⟩ := hs; subst ρ1 α1
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    obtain ⟨hpos, _, _, _⟩ := hll
    intro r ⟨hr, hre⟩
    have hne : ρ r.channel ≠ ρ e := fun he => hre (h.channelInjective r ⟨e, .pos⟩ hr hpos he)
    show _ ∨ ∃ g' i' n', updateAt ι.channel (ρ e) none (ρ r.channel) = _ ∧ _
    rw [upd_ne _ _ hne]; exact ho r hr
  | terminate => simp [applyLocalStep] at hap

theorem viewOrigin_path {Λ0 : LocalView E C} {n0 gi i : Nat} (hi : Jf.length ≤ i) (hn0 : n0 < i) :
    ∀ (lw : List (LocalStep E C)) (t : List (GlobalStep U E C)) (Λ Λ' : LocalView E C)
      (M : RawState4 U E C) (ρ ρf : E → E) (α : Endpoint E → C) (ι : Identities U E) (n : Nat),
      WalkInvariant Jf obs cre a Λ M ρ α ι → ViewOrigin Λ0 n0 ρ Λ ι → LocalExecutionPath ℓ Λ lw (some Λ') →
      RealizationWalk a ρ α lw t ρf → ExecutionPath ℓ a M t →
      ViewOrigin Λ0 n0 ρf Λ' (identitiesPath gi i n ι t)
  | [], [], Λ, Λ', M, ρ, ρf, α, ι, n, _, ho, hl, hr, _ => by
    simp only [LocalExecutionPath, Option.some.injEq] at hl; subst hl
    simp only [RealizationWalk] at hr; subst hr
    exact ho
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, hr, _ => by simp [RealizationWalk] at hr
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, hr, _ => by cases ‹LocalStep E C› <;> simp [RealizationWalk] at hr
  | s :: lw, t :: w, Λ, Λ', M, ρ, ρf, α, ι, n, h, ho, hl, hr, ⟨hlt, hat, hw⟩ => by
    obtain ⟨hll, hrest⟩ := hl
    obtain ⟨ρ1, α1, hs, hr⟩ := realizationWalk_cons.1 hr
    cases hap : applyLocalStep Λ s with
    | none => cases s <;> simp [applyLocalStep] at hap; exact absurd ⟨hll, hrest⟩ localExecutionPath_terminate_ne_some
    | some Λ1 =>
      rw [hap] at hrest
      exact viewOrigin_path hi hn0 lw w Λ1 Λ' _ ρ1 ρf α1 _ (n + 1)
        (walkInvariant_step hi h hll hap hs hlt hat) (viewOrigin_step hn0 h ho hll hap hs hlt) hrest hr hw

end Walk

/-- After an activation's own commit, every endpoint of the updated view is an endpoint of
    the view before it, or of a channel the commit allocated (record `|J| + 1`). -/
theorem own_commit_view_origin {Λ Λ' Λ'' : LocalView E C} {obs : Nat} {k k' : EMState U E C}
    {cre : ExecutorIdentity U} {a : U} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)} {ρ : E → E}
    (hV : ValidE ℓ M0 k) (hobs : obs ≤ k.J.length) (hrel : ViewRelated M0 Λ obs k cre)
    (ha : (identities M0 k.J).executor a = some cre) (hlx : LocalExecution ℓ Λ lw (some Λ'))
    (hreal : Realize ℓ M0 k a cre obs lw t ρ) (hcom : Commit ℓ M0 k a t k') (hupd : ViewAfterCommit ρ Λ' Λ'') :
    ∀ p, Λ''.owned p → Λ.owned p ∨
      ∃ g i n, (identities M0 k'.J).channel p.channel = some (.allocated g i n) ∧ k.J.length < i := by
  obtain ⟨a0, ha0, hpriv, hown⟩ := hrel
  have ha0a : a0 = a := hV.2.2.2.2.2.1 a0 a cre ha0 ha
  subst ha0a
  obtain ⟨hrp, _⟩ := hreal
  obtain ⟨crec, ⟨_, hw, hM⟩, hcrec, hJ, _⟩ := hcom
  have hcc : crec = cre := Option.some.inj (hcrec.symm.trans ha)
  subst hcc
  have hlen : k'.J.length ≤ k.J.length + 1 := by rw [hJ]; simp
  have h0 : WalkInvariant k'.J obs crec a0 Λ k.M id (arrivals k.J obs crec (identities M0 k.J).channel)
      (identities M0 k.J) := by
    refine ⟨hpriv, fun r hr => by rw [renameEndpoint_id]; exact (hown r hr).1,
      fun r hr => by rw [renameEndpoint_id]; exact (hown r hr).2.1,
      fun r hr hd => (hown r hr).2.2 hd, fun r hr => ?_, fun r r' _ _ he => he⟩
    have hle : max obs (allocIndex ((identities M0 k.J).channel r.channel)) ≤ k.J.length :=
      Nat.max_le.2 ⟨hobs, allocIndex_le⟩
    rw [renameEndpoint_id, hJ, arrivals_snoc _ _ _ _ _ _ hle]
    simp only [ite_true, CommMonoid.add_zero]
  have ho0 : ViewOrigin Λ k.J.length id Λ (identities M0 k.J) :=
    fun r hr => Or.inl (by rw [renameEndpoint_id]; exact hr)
  have hf := viewOrigin_path (ℓ := ℓ) (gi := k.η) hlen (Nat.lt_succ_self _) lw t Λ Λ' k.M id ρ _ _ 1 h0 ho0
    hlx.2 hrp hw
  rw [← identities_commit (M0 := M0) hJ] at hf
  intro p hp
  obtain ⟨r0, hr0, rfl⟩ := (hupd.2.1 p).1 hp
  exact hf r0 hr0

end Entelia.Distributed
