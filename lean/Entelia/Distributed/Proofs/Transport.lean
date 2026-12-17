/-
  Entelia Distributed Execution Model — Proofs: transport (realizability of local executions) and the
  applicable Distributed Execution Model commit

  The realization is built step by step from the local execution: fresh names for spawn
  and allocation, the actual peer of a connection for dup and xfer. The target of a dup or
  xfer is the actual owner of `q̄`, which may be the executor itself (Rules 5.5, 5.6); the
  walk invariant of view advancement by own commits covers both. Besides it:
  - if a `terminate` is still to come, every endpoint of the executor is the image of a known
    endpoint (exactness; at the start it is the `terminate` condition, completeness of closed views under a
    right);
  - `τ` is a left inverse of `ρ` on the known channels.
  `ρ` and `τ` are proof witnesses: their properties hold only on the known channels.
-/

import Entelia.Distributed.Proofs.ClosedViews

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem ownerOf_of_mem_ownedRefs {M : RawState4 U E C} {p : Endpoint E} {a : U}
    (h : p ∈ M.1.ownedEndpoints a) : ownerOf M p = some a := by
  have h' : (if hp : p.channel ∈ M.1.L then decide (M.1.o ⟨p, hp⟩ = a) else false) = true := h
  unfold ownerOf
  by_cases hp : p.channel ∈ M.1.L
  · simp only [hp, ↓reduceDIte, decide_eq_true_eq] at h' ⊢; rw [h']
  · simp [hp] at h'

theorem payloadOf_of_mem {g : SharedState U E C} {m : FinMap U C} {x : Endpoint E}
    (hx : x.channel ∈ g.L) : payloadOf (g, m) x = some (g.h ⟨x, hx⟩) := by simp [payloadOf, hx]

theorem newOwner_flip (s : Sign) (a b : U) : newOwner s a b s.flip = b := by cases s <;> rfl

/-- The transport invariant. `Xc` holds when a `terminate` is still to come. -/
structure TransportInvariant (a : U) (Λi : LocalView E C) (M : RawState4 U E C) (ρ τ : E → E) (Xc : Prop) :
    Prop where
  exact : Xc → ∀ p, ownerOf M p = some a → ∃ r, Λi.owned r ∧ renameEndpoint ρ r = p
  leftInverse : ∀ r, Λi.owned r → τ (ρ r.channel) = r.channel

section

variable {a : U}

theorem TransportInvariant.agree {Λi Λi' : LocalView E C} {M : RawState4 U E C} {ρ τ : E → E} {Xc : Prop}
    (h : TransportInvariant a Λi M ρ τ Xc) (ho : ∀ r, Λi.owned r ↔ Λi'.owned r) : TransportInvariant a Λi' M ρ τ Xc :=
  ⟨fun hx p hp => by
    obtain ⟨r, hr, he⟩ := h.exact hx p hp; exact ⟨r, (ho r).1 hr, he⟩,
   fun r hr => h.leftInverse r ((ho r).2 hr)⟩

/-- An allocation: the end of sign `s` is `a`'s; the other end is `c`'s, and is in the view
    when `P`, which holds whenever `c = a` while exactness is required. -/
theorem TransportInvariant.alloc {Λi : LocalView E C} {g : SharedState U E C} {m m' : FinMap U C}
    {ρ τ : E → E} {f f' : E} {s : Sign} {c : U} {P Xc Xc' : Prop}
    (h : TransportInvariant a Λi (g, m) ρ τ Xc) (hL : ∀ r, Λi.owned r → ρ r.channel ∈ g.L)
    (hf : ¬ Λi.KnowsChannel f) (hf' : f' ∉ g.L) (hX : Xc' → Xc) (hc : Xc' → c = a → P) :
    TransportInvariant a
      { Λi with owned := fun r => (Λi.owned r ∨ r = ⟨f, s⟩) ∨ (r = ⟨f, s.flip⟩ ∧ P),
                incoming := setAt (setAt Λi.incoming ⟨f, s⟩ 0) ⟨f, s.flip⟩ 0 }
      ((g.addChannelOrient s f' a c : SharedState U E C), m') (setAt ρ f f') (setAt τ f' f)
      Xc' := by
  have hold : ∀ r, Λi.owned r → r.channel ≠ f := fun r hr he => hf ⟨r.sign, by
    have : r = ⟨f, r.sign⟩ := endpoint_eq he rfl
    rw [← this]; exact hr⟩
  have hρ : ∀ r, Λi.owned r → renameEndpoint (setAt ρ f f') r = renameEndpoint ρ r := fun r hr => by
    simp [renameEndpoint, setAt, hold r hr]
  have hne' : ∀ r, Λi.owned r → ρ r.channel ≠ f' := fun r hr he => hf' (he ▸ hL r hr)
  refine ⟨fun hx p hp => ?_, ?_⟩
  · rw [ownerOf_addChannelOrient] at hp
    by_cases hpL : p.channel ∈ g.L
    · simp only [hpL, ite_true] at hp
      obtain ⟨r, hr, rfl⟩ := h.exact (hX hx) p hp
      exact ⟨r, Or.inl (Or.inl hr), hρ r hr⟩
    · simp only [hpL, ite_false] at hp
      by_cases hpf : p.channel = f'
      · simp only [hpf, ite_true, Option.some.injEq] at hp
        obtain ⟨pc, ps⟩ := p
        simp only at hpf hp; subst hpf
        by_cases hs : ps = s
        · subst hs
          exact ⟨⟨f, ps⟩, Or.inl (Or.inr rfl), by simp [renameEndpoint, setAt]⟩
        · have hs' : ps = s.flip := by cases s <;> cases ps <;> first | rfl | exact absurd rfl hs
          subst hs'
          rw [newOwner_flip] at hp
          exact ⟨⟨f, s.flip⟩, Or.inr ⟨rfl, hc hx hp⟩, by simp [renameEndpoint, setAt]⟩
      · simp [hpf] at hp
  · rintro r ((hr | rfl) | ⟨rfl, _⟩)
    · have : setAt ρ f f' r.channel = ρ r.channel := by simp [setAt, hold r hr]
      rw [this]; simp only [setAt, hne' r hr, ite_false]; exact h.leftInverse r hr
    · simp [setAt]
    · simp [setAt]

end

/-- A local execution realizable step by step, with its updated view. -/
theorem exists_realization [Infinite U] [Infinite E] {a : U}
    {Jf : List (Record U E C)} {obs : Nat} {cre : ExecutorIdentity U} {gi i : Nat} (hi : Jf.length ≤ i) :
    ∀ (lw : List (LocalStep E C)) (Λi : LocalView E C) (M : RawState4 U E C) (ρ τ : E → E)
      (α : Endpoint E → C) (ι : Identities U E) (_n : Nat) (r : Option (LocalView E C)),
      WalkInvariant Jf obs cre a Λi M ρ α ι → TransportInvariant a Λi M ρ τ (LocalStep.terminate ∈ lw) →
      LocalExecutionPath ℓ Λi lw r →
      ∃ t ρf, RealizationWalk a ρ α lw t ρf ∧ ExecutionPath ℓ a M t ∧
        ∀ Λ', r = some Λ' → ∃ Λ'', ViewAfterCommit ρf Λ' Λ''
  | [], Λi, M, ρ, τ, α, ι, n, r, _, hT, hl => by
    simp only [LocalExecutionPath] at hl; subst hl
    refine ⟨[], ρ, rfl, trivial, fun Λ' hr => ?_⟩
    cases hr
    refine ⟨⟨Λi.data, fun x => ∃ r0, Λi.owned r0 ∧ renameEndpoint ρ r0 = x, fun x => Λi.incoming (renameEndpoint τ x)⟩,
      rfl, fun _ => Iff.rfl, fun r0 hr0 => ?_⟩
    show Λi.incoming (renameEndpoint τ (renameEndpoint ρ r0)) = Λi.incoming r0
    rw [show renameEndpoint τ (renameEndpoint ρ r0) = r0 from endpoint_eq (hT.leftInverse r0 hr0) rfl]
  | s :: lw, Λi, ⟨g, m⟩, ρ, τ, α, ι, n, r, hW, hT, hl => by
    obtain ⟨hll, hrest⟩ := hl
    have hpL : ∀ p, Λi.owned p → (renameEndpoint ρ p).channel ∈ g.L := fun p hp => hW.mem_L hp
    have hown : ∀ p (hp : Λi.owned p), g.o ⟨renameEndpoint ρ p, hpL p hp⟩ = a := fun p hp => by
      have := hW.owner p hp; rw [ownerOf_of_mem (hpL p hp)] at this; exact Option.some.inj this
    have hX : LocalStep.terminate ∈ lw → LocalStep.terminate ∈ s :: lw := List.mem_cons_of_mem _
    -- while exactness is required, the actual peer of a known `q` is `a` only if `q̄` is known
    have hself : ∀ q (hq : Λi.owned q), LocalStep.terminate ∈ lw →
        g.o (LiveEndpoint.dual ⟨renameEndpoint ρ q, hpL q hq⟩) = a → Λi.owned q.dual := by
      intro q hq hx hc
      have ho : ownerOf (g, m) (renameEndpoint ρ q).dual = some a := by
        rw [← hc]; exact ownerOf_of_mem (x := (renameEndpoint ρ q).dual) (hpL q hq)
      obtain ⟨r0, hr0, he⟩ := hT.exact (hX hx) _ ho
      have : r0 = q.dual := hW.renameEndpoint_inj_dual hr0 hq (by rw [he]; rfl)
      exact this ▸ hr0
    cases s with
    | compute d' =>
      simp only [applyLocalStep] at hrest
      have hlt : LegalStep ℓ (g, m) (.compute a d') := ⟨_, hW.data, hll⟩
      have hat : actor (g, m) (.compute a d') = some a := rfl
      have hsr : RealizationWalkStep a ρ α (.compute d') (.compute a d') ρ α := ⟨rfl, rfl, rfl⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := exists_realization (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat)
        ⟨fun hx => hT.exact (hX hx), hT.leftInverse⟩ hrest
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | write p d v =>
      simp only [applyLocalStep] at hrest
      obtain ⟨hp, hd⟩ := id hll
      have hlt : LegalStep ℓ (g, m) (.write (renameEndpoint ρ p) d v) :=
        ⟨hpL p hp, by rw [hown p hp, ← hd]; exact hW.data⟩
      have hat : actor (g, m) (.write (renameEndpoint ρ p) d v) = some a := hW.owner p hp
      have hsr : RealizationWalkStep a ρ α (.write p d v) (.write (renameEndpoint ρ p) d v) ρ α := ⟨rfl, rfl, rfl⟩
      have hT1 : TransportInvariant a { Λi with data := d, incoming := setAt Λi.incoming p.dual (Λi.incoming p.dual + v) }
          (apply (g, m) (.write (renameEndpoint ρ p) d v)) ρ τ (LocalStep.terminate ∈ lw) := by
        simp only [apply, hpL p hp, ↓reduceDIte]
        exact ⟨fun hx => hT.exact (hX hx), hT.leftInverse⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := exists_realization (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | read p u v =>
      simp only [applyLocalStep] at hrest
      obtain ⟨hp, hu⟩ := id hll
      have hq : (renameEndpoint ρ p).dual.channel ∈ g.L := hpL p hp
      have hod : ownerOf (g, m) (renameEndpoint ρ p).dual.dual = some a := by
        rw [Endpoint.dual_dual]; exact hW.owner p hp
      have hoa : g.o (LiveEndpoint.dual (⟨(renameEndpoint ρ p).dual, hq⟩ : LiveEndpoint g.L)) = a := by
        have := hod; rw [ownerOf_of_mem (x := (renameEndpoint ρ p).dual.dual) hq] at this
        exact Option.some.inj this
      have hh : g.h ⟨(renameEndpoint ρ p).dual, hq⟩ = u + α p + v := by
        have := hW.payload p hp; rw [payloadOf_of_mem hq, hu] at this
        rw [Option.some.inj this, CommMonoid.add_assoc, CommMonoid.add_comm v,
          ← CommMonoid.add_assoc]
      have hlt : LegalStep ℓ (g, m) (.read (renameEndpoint ρ p).dual (u + α p) v) :=
        ⟨hq, hh, Λi.data, by rw [hoa]; exact hW.data⟩
      have hat : actor (g, m) (.read (renameEndpoint ρ p).dual (u + α p) v) = some a := hod
      have hsr : RealizationWalkStep a ρ α (.read p u v) (.read (renameEndpoint ρ p).dual (u + α p) v) ρ α :=
        ⟨rfl, rfl, rfl⟩
      have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨(renameEndpoint ρ p).dual, hq⟩ : LiveEndpoint g.L))) =
          some Λi.data := by rw [hoa]; exact hW.data
      have hT1 : TransportInvariant a { Λi with data := Λi.data + v, incoming := setAt Λi.incoming p u }
          (apply (g, m) (.read (renameEndpoint ρ p).dual (u + α p) v)) ρ τ (LocalStep.terminate ∈ lw) := by
        simp only [apply, hq, ↓reduceDIte, hd']
        exact ⟨fun hx => hT.exact (hX hx), hT.leftInverse⟩
      obtain ⟨t, ρf, hr, hw, hu'⟩ := exists_realization (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu'⟩
    | spawn v e σ =>
      simp only [applyLocalStep] at hrest
      obtain ⟨⟨d, hd⟩, hne⟩ := id hll
      obtain ⟨c, hc⟩ := FinMap.exists_fresh m
      obtain ⟨e', he'⟩ := FinSet.exists_fresh g.L
      have hdom : a ∈ m.dom := FinMap.mem_dom.2 (by rw [hW.data]; rfl)
      have hca : a ≠ c := fun h' => hc (h' ▸ hdom)
      have hlt : LegalStep ℓ (g, m) (.spawn a c v e' σ) := ⟨d, by rw [← hd]; exact hW.data, hc, he'⟩
      have hat : actor (g, m) (.spawn a c v e' σ) = some a := rfl
      have hsr : RealizationWalkStep a ρ α (.spawn v e σ) (.spawn a c v e' σ) (setAt ρ e e') (zeroAt α e) :=
        ⟨c, e', rfl, rfl, rfl⟩
      have hT1 := (hT.alloc (m' := m.insert c v) (s := σ) (P := False) hpL hne he' hX
        (fun _ h' => hca h'.symm)).agree
        (Λi' := { Λi with owned := fun r => Λi.owned r ∨ r = ⟨e, σ⟩,
                          incoming := setAt Λi.incoming ⟨e, σ⟩ 0 })
        (fun _ => ⟨fun h' => h'.elim id (fun h'' => h''.2.elim), Or.inl⟩)
      obtain ⟨t, ρf, hr, hw, hu⟩ := exists_realization (gi := gi) hi lw _ _ _ (setAt τ e' e) _ _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | duplicate q f σ =>
      simp only [applyLocalStep] at hrest
      obtain ⟨hq, hne⟩ := id hll
      obtain ⟨f', hf'⟩ := FinSet.exists_fresh g.L
      let c := g.o (LiveEndpoint.dual ⟨renameEndpoint ρ q, hpL q hq⟩)
      have hlt : LegalStep ℓ (g, m) (.duplicate a c (renameEndpoint ρ q) f' σ) :=
        ⟨hpL q hq, hown q hq, rfl, hf'⟩
      have hat : actor (g, m) (.duplicate a c (renameEndpoint ρ q) f' σ) = some a := rfl
      have hsr : RealizationWalkStep a ρ α (.duplicate q f σ) (.duplicate a c (renameEndpoint ρ q) f' σ) (setAt ρ f f')
          (zeroAt α f) := ⟨c, f', rfl, rfl, rfl⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := exists_realization (gi := gi) hi lw _ _ _ (setAt τ f' f) _ _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat)
        (hT.alloc (m' := m) (s := σ) hpL hne hf' hX (hself q hq)) hrest
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | transfer p q =>
      simp only [applyLocalStep] at hrest
      obtain ⟨hp, hq⟩ := id hll
      let c := g.o (LiveEndpoint.dual ⟨renameEndpoint ρ q, hpL q hq⟩)
      have hlt : LegalStep ℓ (g, m) (.transfer (renameEndpoint ρ p) (renameEndpoint ρ q) c) :=
        ⟨hpL p hp, hpL q hq, by rw [hown q hq, hown p hp], rfl⟩
      have hat : actor (g, m) (.transfer (renameEndpoint ρ p) (renameEndpoint ρ q) c) = some a := hW.owner p hp
      have hsr : RealizationWalkStep a ρ α (.transfer p q) (.transfer (renameEndpoint ρ p) (renameEndpoint ρ q) c) ρ α := ⟨c, rfl, rfl, rfl⟩
      have hT1 : TransportInvariant a { Λi with owned := fun r => Λi.owned r ∧ (r ≠ p ∨ Λi.owned q.dual) }
          (apply (g, m) (.transfer (renameEndpoint ρ p) (renameEndpoint ρ q) c)) ρ τ (LocalStep.terminate ∈ lw) := by
        simp only [apply, hpL p hp, ↓reduceDIte]
        refine ⟨fun hx x hxo => ?_, fun r ⟨hr, _⟩ => hT.leftInverse r hr⟩
        have hx' : ownerOf (g.reassign ⟨renameEndpoint ρ p, hpL p hp⟩ c, m) x = some a := hxo
        rw [ownerOf_reassign] at hx'
        split at hx'
        · next hxp =>
          have hca : c = a := Option.some.inj hx'
          refine ⟨p, ⟨hp, Or.inr (hself q hq hx hca)⟩, ?_⟩
          rw [hxp]
        · next hxp =>
          obtain ⟨r0, hr0, rfl⟩ := hT.exact (hX hx) _ hx'
          exact ⟨r0, ⟨hr0, Or.inl fun h' => hxp (by rw [h'])⟩, rfl⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := exists_realization (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | close e =>
      simp only [applyLocalStep] at hrest
      obtain ⟨hpos, hneg, h0p, h0n⟩ := id hll
      have hL : ρ e ∈ g.L := hpL _ hpos
      have hpp := hW.payload ⟨e, .neg⟩ hneg
      have hpn := hW.payload ⟨e, .pos⟩ hpos
      rw [h0n, hW.bothEnds _ hneg hpos, CommMonoid.add_zero] at hpp
      rw [h0p, hW.bothEnds _ hpos hneg, CommMonoid.add_zero] at hpn
      have hlt : LegalStep ℓ (g, m) (.close (ρ e)) := by
        refine ⟨hL, ?_, ?_, ?_⟩
        · exact (hown _ hpos).trans (hown _ hneg).symm
        · have h1 : payloadOf (g, m) ⟨ρ e, .pos⟩ = some 0 := hpp
          rw [payloadOf_of_mem (x := ⟨ρ e, .pos⟩) hL] at h1; exact Option.some.inj h1
        · have h1 : payloadOf (g, m) ⟨ρ e, .neg⟩ = some 0 := hpn
          rw [payloadOf_of_mem (x := ⟨ρ e, .neg⟩) hL] at h1; exact Option.some.inj h1
      have hat : actor (g, m) (.close (ρ e)) = some a := hW.owner _ hpos
      have hsr : RealizationWalkStep a ρ α (.close e) (.close (ρ e)) ρ α := ⟨rfl, rfl, rfl⟩
      have hT1 : TransportInvariant a { Λi with owned := fun r => Λi.owned r ∧ r.channel ≠ e }
          (apply (g, m) (.close (ρ e))) ρ τ (LocalStep.terminate ∈ lw) := by
        refine ⟨fun hx x hxo => ?_, fun r ⟨hr, _⟩ => hT.leftInverse r hr⟩
        have hx' : ownerOf (g.removeChannel (ρ e), m) x = some a := hxo
        rw [ownerOf_removeChannel] at hx'
        split at hx'
        · cases hx'
        · next hxe =>
          obtain ⟨r0, hr0, rfl⟩ := hT.exact (hX hx) _ hx'
          exact ⟨r0, ⟨hr0, fun h' => hxe (by simp [renameEndpoint, h'])⟩, rfl⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := exists_realization (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | terminate =>
      simp only [applyLocalStep] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      have hdom : a ∈ m.dom := FinMap.mem_dom.2 (by rw [hW.data]; rfl)
      have hempty : g.ownedEndpoints a = ∅ := by
        ext p
        refine ⟨fun hp => ?_, fun hp => absurd hp (FinSet.not_mem_empty _)⟩
        exfalso
        obtain ⟨r0, hr0, _⟩ := hT.exact (List.mem_cons.2 (Or.inl rfl)) p
          (ownerOf_of_mem_ownedRefs (M := (g, m)) hp)
        exact hll r0 hr0
      have hsr : RealizationWalkStep a ρ α .terminate (.terminate a) ρ α := ⟨rfl, rfl, rfl⟩
      exact ⟨[.terminate a], ρ, realizationWalk_cons.2 ⟨_, _, hsr, rfl⟩, ⟨⟨hdom, hempty⟩, rfl, trivial⟩,
        fun _ h' => by cases h'⟩

/-- The `terminate` condition as one statement. -/
theorem terminationCondition_owned {k : EMState U E C} {a : U} {Λ : LocalView E C} :
    ∀ lw : List (LocalStep E C), TerminationCondition k a Λ lw → LocalStep.terminate ∈ lw →
      ∀ p, ownerOf k.M p = some a → Λ.owned p
  | [], _, hm => absurd hm List.not_mem_nil
  | s :: lw, h, hm => by
    cases s with
    | terminate => exact h.1
    | _ => exact terminationCondition_owned lw h ((List.mem_cons.1 hm).resolve_left (fun h' => by cases h'))

theorem terminationCondition_of_forall {k : EMState U E C} {a : U} {Λ : LocalView E C} :
    ∀ lw : List (LocalStep E C), (LocalStep.terminate ∈ lw → ∀ p, ownerOf k.M p = some a → Λ.owned p) →
      TerminationCondition k a Λ lw
  | [], _ => trivial
  | s :: lw, h => by
    cases s with
    | terminate => exact ⟨h (List.mem_cons.2 (Or.inl rfl)), terminationCondition_of_forall lw (fun hm => h (List.mem_cons_of_mem _ hm))⟩
    | _ => exact terminationCondition_of_forall lw (fun hm => h (List.mem_cons_of_mem _ hm))

theorem realizationWalk_ne_nil {a : U} {ρ ρf : E → E} {α : Endpoint E → C} {lw : List (LocalStep E C)}
    {t : List (GlobalStep U E C)} (h : RealizationWalk a ρ α lw t ρf) (hl : lw ≠ []) : t ≠ [] := by
  rintro rfl
  cases lw with
  | nil => exact hl rfl
  | cons s _ => cases s <;> simp [RealizationWalk] at h

/-- Realizability of local executions (transport). -/
theorem local_execution_realizable [Infinite U] [Infinite E] : LocalExecutionRealizable ℓ M0 := by
  intro Λ obs k cre a lw r hV hobs ⟨a0, ha0, hpriv, hown⟩ ha hlx hside
  have ha0a : a0 = a := hV.2.2.2.2.2.1 a0 a cre ha0 ha
  subst ha0a
  let Jf : List (Record U E C) := k.J ++ [⟨k.η, cre, [], none⟩]
  have hlen : Jf.length ≤ k.J.length + 1 := by simp [Jf]
  have h0 : WalkInvariant Jf obs cre a0 Λ k.M id (arrivals k.J obs cre (identities M0 k.J).channel) (identities M0 k.J) := by
    refine ⟨hpriv, fun r hr => by rw [renameEndpoint_id]; exact (hown r hr).1,
      fun r hr => by rw [renameEndpoint_id]; exact (hown r hr).2.1,
      fun r hr hd => (hown r hr).2.2 hd, fun r hr => ?_, fun r r' _ _ he => he⟩
    have hle : max obs (allocIndex ((identities M0 k.J).channel r.channel)) ≤ k.J.length :=
      Nat.max_le.2 ⟨hobs, allocIndex_le⟩
    rw [renameEndpoint_id, arrivals_snoc _ _ _ _ _ _ hle]
    simp only [ite_true, CommMonoid.add_zero]
  have hT0 : TransportInvariant a0 Λ k.M id id (LocalStep.terminate ∈ lw) :=
    ⟨fun hm p hp => ⟨p, terminationCondition_owned lw hside hm p hp, renameEndpoint_id p⟩, fun _ _ => rfl⟩
  obtain ⟨t, ρ, hr, hw, hu⟩ := exists_realization (ℓ := ℓ) (gi := k.η) hlen lw Λ k.M id id _ _ 1
    r h0 hT0 hlx.2
  refine ⟨t, ρ, ⟨k.M |> fun M => applyPath M t, k.J ++ [⟨k.η, cre, t, none⟩], k.η⟩,
    ⟨hr, realizationWalk_ne_nil hr hlx.1, hw, rfl⟩, ⟨cre, ⟨realizationWalk_ne_nil hr hlx.1, hw, rfl⟩, ha, rfl, rfl⟩, hu⟩

/-- Realizability under a held right: the applicable commit. -/
theorem commit_applicable [Infinite U] [Infinite E] : CommitApplicable (W := W) (X := X) ℓ M0 := by
  intro hv s hs cre w x n Λ obs a lw r hR ha hlx
  obtain ⟨hV, hI⟩ := relatedInvariant_of_reachable hv hs
  obtain ⟨hobs, hrel⟩ := hI cre _ hR
  have hside : TerminationCondition s.k a Λ lw := terminationCondition_of_forall lw fun hm => by
    obtain ⟨rfl, hcl⟩ := hlx.2 hm
    exact closed_observed_view_exact hv s hs cre w x Λ obs a hR hcl ha
  obtain ⟨t, ρ, k', hreal, hc, hu⟩ := local_execution_realizable Λ obs s.k cre a lw r hV hobs hrel ha hlx.1 hside
  cases r with
  | none => exact ⟨_, DEMStep.commit (r' := none) hR ha hlx hreal hc rfl⟩
  | some Λ' =>
    obtain ⟨Λ'', hupd⟩ := hu Λ' rfl
    exact ⟨_, DEMStep.commit (r' := some ⟨w, x, n + 1, Λ'', obs⟩) hR ha hlx hreal hc
      ⟨Λ'', hupd, rfl⟩⟩

end Entelia.Distributed
