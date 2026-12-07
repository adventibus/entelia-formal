/-
  Entelia DEM — Proofs: transport (D-T) and the applicable DEM commit

  The realization is built step by step from the local execution: fresh names for spawn
  and allocation, the actual peer of a connection for dup and xfer. The target of a dup or
  xfer is the actual owner of `q̄`, which may be the executor itself (Rules 5.5, 5.6); the
  walk invariant of D-V2 covers both. Besides it:
  - if a `term` is still to come, every endpoint of the executor is the image of a known
    endpoint (exactness; at the start it is the `term` condition, D-I under a right);
  - `τ` is a left inverse of `ρ` on the known channels.
  `ρ` and `τ` are proof witnesses: their properties hold only on the known channels.
-/

import Entelia.Distributed.Proofs.Closed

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

/-- The transport invariant. `Xc` holds when a `term` is still to come. -/
structure TInv (a : U) (Λi : LView E C) (M : RawState4 U E C) (ρ τ : E → E) (Xc : Prop) :
    Prop where
  exact : Xc → ∀ p, ownerOf M p = some a → ∃ r, Λi.owned r ∧ rn ρ r = p
  inv : ∀ r, Λi.owned r → τ (ρ r.channel) = r.channel

section

variable {a : U}

theorem TInv.agree {Λi Λi' : LView E C} {M : RawState4 U E C} {ρ τ : E → E} {Xc : Prop}
    (h : TInv a Λi M ρ τ Xc) (ho : ∀ r, Λi.owned r ↔ Λi'.owned r) : TInv a Λi' M ρ τ Xc :=
  ⟨fun hx p hp => by
    obtain ⟨r, hr, he⟩ := h.exact hx p hp; exact ⟨r, (ho r).1 hr, he⟩,
   fun r hr => h.inv r ((ho r).2 hr)⟩

/-- An allocation: the end of sign `s` is `a`'s; the other end is `c`'s, and is in the view
    when `P`, which holds whenever `c = a` while exactness is required. -/
theorem TInv.alloc {Λi : LView E C} {g : SharedState U E C} {m m' : FinMap U C}
    {ρ τ : E → E} {f f' : E} {s : Sign} {c : U} {P Xc Xc' : Prop}
    (h : TInv a Λi (g, m) ρ τ Xc) (hL : ∀ r, Λi.owned r → ρ r.channel ∈ g.L)
    (hf : ¬ Λi.names f) (hf' : f' ∉ g.L) (hX : Xc' → Xc) (hc : Xc' → c = a → P) :
    TInv a
      { Λi with owned := fun r => (Λi.owned r ∨ r = ⟨f, s⟩) ∨ (r = ⟨f, s.flip⟩ ∧ P),
                inc := setAt (setAt Λi.inc ⟨f, s⟩ 0) ⟨f, s.flip⟩ 0 }
      ((g.addChannelOrient s f' a c : SharedState U E C), m') (setAt ρ f f') (setAt τ f' f)
      Xc' := by
  have hold : ∀ r, Λi.owned r → r.channel ≠ f := fun r hr he => hf ⟨r.sign, by
    have : r = ⟨f, r.sign⟩ := ref_eq he rfl
    rw [← this]; exact hr⟩
  have hρ : ∀ r, Λi.owned r → rn (setAt ρ f f') r = rn ρ r := fun r hr => by
    simp [rn, setAt, hold r hr]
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
          exact ⟨⟨f, ps⟩, Or.inl (Or.inr rfl), by simp [rn, setAt]⟩
        · have hs' : ps = s.flip := by cases s <;> cases ps <;> first | rfl | exact absurd rfl hs
          subst hs'
          rw [newOwner_flip] at hp
          exact ⟨⟨f, s.flip⟩, Or.inr ⟨rfl, hc hx hp⟩, by simp [rn, setAt]⟩
      · simp [hpf] at hp
  · rintro r ((hr | rfl) | ⟨rfl, _⟩)
    · have : setAt ρ f f' r.channel = ρ r.channel := by simp [setAt, hold r hr]
      rw [this]; simp only [setAt, hne' r hr, ite_false]; exact h.inv r hr
    · simp [setAt]
    · simp [setAt]

end

/-- A local execution realizable step by step, with its updated view. -/
theorem build [Infinite U] [Infinite E] {a : U}
    {Jf : List (Record U E C)} {obs : Nat} {cre : ExecutorIdentity U} {gi i : Nat} (hi : Jf.length ≤ i) :
    ∀ (lw : List (LStep E C)) (Λi : LView E C) (M : RawState4 U E C) (ρ τ : E → E)
      (α : Endpoint E → C) (ι : Identities U E) (_n : Nat) (r : Option (LView E C)),
      WInv Jf obs cre a Λi M ρ α ι → TInv a Λi M ρ τ (LStep.term ∈ lw) →
      LExecPath ℓ Λi lw r →
      ∃ t ρf, RPath a ρ α lw t ρf ∧ ExecutionPath ℓ a M t ∧
        ∀ Λ', r = some Λ' → ∃ Λ'', UpdR ρf Λ' Λ''
  | [], Λi, M, ρ, τ, α, ι, n, r, _, hT, hl => by
    simp only [LExecPath] at hl; subst hl
    refine ⟨[], ρ, rfl, trivial, fun Λ' hr => ?_⟩
    cases hr
    refine ⟨⟨Λi.priv, fun x => ∃ r0, Λi.owned r0 ∧ rn ρ r0 = x, fun x => Λi.inc (rn τ x)⟩,
      rfl, fun _ => Iff.rfl, fun r0 hr0 => ?_⟩
    show Λi.inc (rn τ (rn ρ r0)) = Λi.inc r0
    rw [show rn τ (rn ρ r0) = r0 from ref_eq (hT.inv r0 hr0) rfl]
  | s :: lw, Λi, ⟨g, m⟩, ρ, τ, α, ι, n, r, hW, hT, hl => by
    obtain ⟨hll, hrest⟩ := hl
    have hpL : ∀ p, Λi.owned p → (rn ρ p).channel ∈ g.L := fun p hp => hW.mem_L hp
    have hown : ∀ p (hp : Λi.owned p), g.o ⟨rn ρ p, hpL p hp⟩ = a := fun p hp => by
      have := hW.own p hp; rw [ownerOf_of_mem (hpL p hp)] at this; exact Option.some.inj this
    have hX : LStep.term ∈ lw → LStep.term ∈ s :: lw := List.mem_cons_of_mem _
    -- while exactness is required, the actual peer of a known `q` is `a` only if `q̄` is known
    have hself : ∀ q (hq : Λi.owned q), LStep.term ∈ lw →
        g.o (LiveEndpoint.dual ⟨rn ρ q, hpL q hq⟩) = a → Λi.owned q.dual := by
      intro q hq hx hc
      have ho : ownerOf (g, m) (rn ρ q).dual = some a := by
        rw [← hc]; exact ownerOf_of_mem (x := (rn ρ q).dual) (hpL q hq)
      obtain ⟨r0, hr0, he⟩ := hT.exact (hX hx) _ ho
      have : r0 = q.dual := hW.rn_inj_dual hr0 hq (by rw [he]; rfl)
      exact this ▸ hr0
    cases s with
    | comp d' =>
      simp only [lapply] at hrest
      have hlt : LegalStep ℓ (g, m) (.compute a d') := ⟨_, hW.priv, hll⟩
      have hat : actor (g, m) (.compute a d') = some a := rfl
      have hsr : StepRel a ρ α (.comp d') (.compute a d') ρ α := ⟨rfl, rfl, rfl⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat)
        ⟨fun hx => hT.exact (hX hx), hT.inv⟩ hrest
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | write p d v =>
      simp only [lapply] at hrest
      obtain ⟨hp, hd⟩ := id hll
      have hlt : LegalStep ℓ (g, m) (.write (rn ρ p) d v) :=
        ⟨hpL p hp, by rw [hown p hp, ← hd]; exact hW.priv⟩
      have hat : actor (g, m) (.write (rn ρ p) d v) = some a := hW.own p hp
      have hsr : StepRel a ρ α (.write p d v) (.write (rn ρ p) d v) ρ α := ⟨rfl, rfl, rfl⟩
      have hT1 : TInv a { Λi with priv := d, inc := setAt Λi.inc p.dual (Λi.inc p.dual + v) }
          (apply (g, m) (.write (rn ρ p) d v)) ρ τ (LStep.term ∈ lw) := by
        simp only [apply, hpL p hp, ↓reduceDIte]
        exact ⟨fun hx => hT.exact (hX hx), hT.inv⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | read p u v =>
      simp only [lapply] at hrest
      obtain ⟨hp, hu⟩ := id hll
      have hq : (rn ρ p).dual.channel ∈ g.L := hpL p hp
      have hod : ownerOf (g, m) (rn ρ p).dual.dual = some a := by
        rw [Endpoint.dual_dual]; exact hW.own p hp
      have hoa : g.o (LiveEndpoint.dual (⟨(rn ρ p).dual, hq⟩ : LiveEndpoint g.L)) = a := by
        have := hod; rw [ownerOf_of_mem (x := (rn ρ p).dual.dual) hq] at this
        exact Option.some.inj this
      have hh : g.h ⟨(rn ρ p).dual, hq⟩ = u + α p + v := by
        have := hW.pay p hp; rw [payloadOf_of_mem hq, hu] at this
        rw [Option.some.inj this, CommMonoid.add_assoc, CommMonoid.add_comm v,
          ← CommMonoid.add_assoc]
      have hlt : LegalStep ℓ (g, m) (.read (rn ρ p).dual (u + α p) v) :=
        ⟨hq, hh, Λi.priv, by rw [hoa]; exact hW.priv⟩
      have hat : actor (g, m) (.read (rn ρ p).dual (u + α p) v) = some a := hod
      have hsr : StepRel a ρ α (.read p u v) (.read (rn ρ p).dual (u + α p) v) ρ α :=
        ⟨rfl, rfl, rfl⟩
      have hd' : m.lookup (g.o (LiveEndpoint.dual (⟨(rn ρ p).dual, hq⟩ : LiveEndpoint g.L))) =
          some Λi.priv := by rw [hoa]; exact hW.priv
      have hT1 : TInv a { Λi with priv := Λi.priv + v, inc := setAt Λi.inc p u }
          (apply (g, m) (.read (rn ρ p).dual (u + α p) v)) ρ τ (LStep.term ∈ lw) := by
        simp only [apply, hq, ↓reduceDIte, hd']
        exact ⟨fun hx => hT.exact (hX hx), hT.inv⟩
      obtain ⟨t, ρf, hr, hw, hu'⟩ := build (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu'⟩
    | spawn v e σ =>
      simp only [lapply] at hrest
      obtain ⟨⟨d, hd⟩, hne⟩ := id hll
      obtain ⟨c, hc⟩ := FinMap.exists_fresh m
      obtain ⟨e', he'⟩ := FinSet.exists_fresh g.L
      have hdom : a ∈ m.dom := FinMap.mem_dom.2 (by rw [hW.priv]; rfl)
      have hca : a ≠ c := fun h' => hc (h' ▸ hdom)
      have hlt : LegalStep ℓ (g, m) (.spawn a c v e' σ) := ⟨d, by rw [← hd]; exact hW.priv, hc, he'⟩
      have hat : actor (g, m) (.spawn a c v e' σ) = some a := rfl
      have hsr : StepRel a ρ α (.spawn v e σ) (.spawn a c v e' σ) (setAt ρ e e') (zeroAt α e) :=
        ⟨c, e', rfl, rfl, rfl⟩
      have hT1 := (hT.alloc (m' := m.insert c v) (s := σ) (P := False) hpL hne he' hX
        (fun _ h' => hca h'.symm)).agree
        (Λi' := { Λi with owned := fun r => Λi.owned r ∨ r = ⟨e, σ⟩,
                          inc := setAt Λi.inc ⟨e, σ⟩ 0 })
        (fun _ => ⟨fun h' => h'.elim id (fun h'' => h''.2.elim), Or.inl⟩)
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ _ (setAt τ e' e) _ _ (n + 1) r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | dup q f σ =>
      simp only [lapply] at hrest
      obtain ⟨hq, hne⟩ := id hll
      obtain ⟨f', hf'⟩ := FinSet.exists_fresh g.L
      let c := g.o (LiveEndpoint.dual ⟨rn ρ q, hpL q hq⟩)
      have hlt : LegalStep ℓ (g, m) (.duplicate a c (rn ρ q) f' σ) :=
        ⟨hpL q hq, hown q hq, rfl, hf'⟩
      have hat : actor (g, m) (.duplicate a c (rn ρ q) f' σ) = some a := rfl
      have hsr : StepRel a ρ α (.dup q f σ) (.duplicate a c (rn ρ q) f' σ) (setAt ρ f f')
          (zeroAt α f) := ⟨c, f', rfl, rfl, rfl⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ _ (setAt τ f' f) _ _ (n + 1) r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat)
        (hT.alloc (m' := m) (s := σ) hpL hne hf' hX (hself q hq)) hrest
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | xfer p q =>
      simp only [lapply] at hrest
      obtain ⟨hp, hq⟩ := id hll
      let c := g.o (LiveEndpoint.dual ⟨rn ρ q, hpL q hq⟩)
      have hlt : LegalStep ℓ (g, m) (.transfer (rn ρ p) (rn ρ q) c) :=
        ⟨hpL p hp, hpL q hq, by rw [hown q hq, hown p hp], rfl⟩
      have hat : actor (g, m) (.transfer (rn ρ p) (rn ρ q) c) = some a := hW.own p hp
      have hsr : StepRel a ρ α (.xfer p q) (.transfer (rn ρ p) (rn ρ q) c) ρ α := ⟨c, rfl, rfl, rfl⟩
      have hT1 : TInv a { Λi with owned := fun r => Λi.owned r ∧ (r ≠ p ∨ Λi.owned q.dual) }
          (apply (g, m) (.transfer (rn ρ p) (rn ρ q) c)) ρ τ (LStep.term ∈ lw) := by
        simp only [apply, hpL p hp, ↓reduceDIte]
        refine ⟨fun hx x hxo => ?_, fun r ⟨hr, _⟩ => hT.inv r hr⟩
        have hx' : ownerOf (g.reassign ⟨rn ρ p, hpL p hp⟩ c, m) x = some a := hxo
        rw [ownerOf_reassign] at hx'
        split at hx'
        · next hxp =>
          have hca : c = a := Option.some.inj hx'
          refine ⟨p, ⟨hp, Or.inr (hself q hq hx hca)⟩, ?_⟩
          rw [hxp]
        · next hxp =>
          obtain ⟨r0, hr0, rfl⟩ := hT.exact (hX hx) _ hx'
          exact ⟨r0, ⟨hr0, Or.inl fun h' => hxp (by rw [h'])⟩, rfl⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | close e =>
      simp only [lapply] at hrest
      obtain ⟨hpos, hneg, h0p, h0n⟩ := id hll
      have hL : ρ e ∈ g.L := hpL _ hpos
      have hpp := hW.pay ⟨e, .neg⟩ hneg
      have hpn := hW.pay ⟨e, .pos⟩ hpos
      rw [h0n, hW.both _ hneg hpos, CommMonoid.add_zero] at hpp
      rw [h0p, hW.both _ hpos hneg, CommMonoid.add_zero] at hpn
      have hlt : LegalStep ℓ (g, m) (.close (ρ e)) := by
        refine ⟨hL, ?_, ?_, ?_⟩
        · exact (hown _ hpos).trans (hown _ hneg).symm
        · have h1 : payloadOf (g, m) ⟨ρ e, .pos⟩ = some 0 := hpp
          rw [payloadOf_of_mem (x := ⟨ρ e, .pos⟩) hL] at h1; exact Option.some.inj h1
        · have h1 : payloadOf (g, m) ⟨ρ e, .neg⟩ = some 0 := hpn
          rw [payloadOf_of_mem (x := ⟨ρ e, .neg⟩) hL] at h1; exact Option.some.inj h1
      have hat : actor (g, m) (.close (ρ e)) = some a := hW.own _ hpos
      have hsr : StepRel a ρ α (.close e) (.close (ρ e)) ρ α := ⟨rfl, rfl, rfl⟩
      have hT1 : TInv a { Λi with owned := fun r => Λi.owned r ∧ r.channel ≠ e }
          (apply (g, m) (.close (ρ e))) ρ τ (LStep.term ∈ lw) := by
        refine ⟨fun hx x hxo => ?_, fun r ⟨hr, _⟩ => hT.inv r hr⟩
        have hx' : ownerOf (g.removeChannel (ρ e), m) x = some a := hxo
        rw [ownerOf_removeChannel] at hx'
        split at hx'
        · cases hx'
        · next hxe =>
          obtain ⟨r0, hr0, rfl⟩ := hT.exact (hX hx) _ hx'
          exact ⟨r0, ⟨hr0, fun h' => hxe (by simp [rn, h'])⟩, rfl⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | term =>
      simp only [lapply] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      have hdom : a ∈ m.dom := FinMap.mem_dom.2 (by rw [hW.priv]; rfl)
      have hempty : g.ownedEndpoints a = ∅ := by
        ext p
        refine ⟨fun hp => ?_, fun hp => absurd hp (FinSet.not_mem_empty _)⟩
        exfalso
        obtain ⟨r0, hr0, _⟩ := hT.exact (List.mem_cons.2 (Or.inl rfl)) p
          (ownerOf_of_mem_ownedRefs (M := (g, m)) hp)
        exact hll r0 hr0
      have hsr : StepRel a ρ α .term (.terminate a) ρ α := ⟨rfl, rfl, rfl⟩
      exact ⟨[.terminate a], ρ, rpath_cons.2 ⟨_, _, hsr, rfl⟩, ⟨⟨hdom, hempty⟩, rfl, trivial⟩,
        fun _ h' => by cases h'⟩

/-- The `term` condition as one statement. -/
theorem termSide_mem {k : EMState U E C} {a : U} {Λ : LView E C} :
    ∀ lw : List (LStep E C), TermSide k a Λ lw → LStep.term ∈ lw →
      ∀ p, ownerOf k.M p = some a → Λ.owned p
  | [], _, hm => absurd hm List.not_mem_nil
  | s :: lw, h, hm => by
    cases s with
    | term => exact h.1
    | _ => exact termSide_mem lw h ((List.mem_cons.1 hm).resolve_left (fun h' => by cases h'))

theorem termSide_of {k : EMState U E C} {a : U} {Λ : LView E C} :
    ∀ lw : List (LStep E C), (LStep.term ∈ lw → ∀ p, ownerOf k.M p = some a → Λ.owned p) →
      TermSide k a Λ lw
  | [], _ => trivial
  | s :: lw, h => by
    cases s with
    | term => exact ⟨h (List.mem_cons.2 (Or.inl rfl)), termSide_of lw (fun hm => h (List.mem_cons_of_mem _ hm))⟩
    | _ => exact termSide_of lw (fun hm => h (List.mem_cons_of_mem _ hm))

theorem rpath_ne_nil {a : U} {ρ ρf : E → E} {α : Endpoint E → C} {lw : List (LStep E C)}
    {t : List (GlobalStep U E C)} (h : RPath a ρ α lw t ρf) (hl : lw ≠ []) : t ≠ [] := by
  rintro rfl
  cases lw with
  | nil => exact hl rfl
  | cons s _ => cases s <;> simp [RPath] at h

/-- D-T (transport). -/
theorem d_T [Infinite U] [Infinite E] : D_T ℓ M0 := by
  intro Λ obs k cre a lw r hV hobs ⟨a0, ha0, hpriv, hown⟩ ha hlx hside
  have ha0a : a0 = a := hV.2.2.2.2.2.1 a0 a cre ha0 ha
  subst ha0a
  let Jf : List (Record U E C) := k.J ++ [⟨k.η, cre, [], none⟩]
  have hlen : Jf.length ≤ k.J.length + 1 := by simp [Jf]
  have h0 : WInv Jf obs cre a0 Λ k.M id (Arr k.J obs cre (identities M0 k.J).channel) (identities M0 k.J) := by
    refine ⟨hpriv, fun r hr => by rw [rn_id]; exact (hown r hr).1,
      fun r hr => by rw [rn_id]; exact (hown r hr).2.1,
      fun r hr hd => (hown r hr).2.2 hd, fun r hr => ?_, fun r r' _ _ he => he⟩
    have hle : max obs (allocIndex ((identities M0 k.J).channel r.channel)) ≤ k.J.length :=
      Nat.max_le.2 ⟨hobs, allocIndex_le⟩
    rw [rn_id, Arr_snoc _ _ _ _ _ _ hle]
    simp only [ite_true, CommMonoid.add_zero]
  have hT0 : TInv a0 Λ k.M id id (LStep.term ∈ lw) :=
    ⟨fun hm p hp => ⟨p, termSide_mem lw hside hm p hp, rn_id p⟩, fun _ _ => rfl⟩
  obtain ⟨t, ρ, hr, hw, hu⟩ := build (ℓ := ℓ) (gi := k.η) hlen lw Λ k.M id id _ _ 1
    r h0 hT0 hlx.2
  refine ⟨t, ρ, ⟨k.M |> fun M => applyPath M t, k.J ++ [⟨k.η, cre, t, none⟩], k.η⟩,
    ⟨hr, rpath_ne_nil hr hlx.1, hw, rfl⟩, ⟨cre, ⟨rpath_ne_nil hr hlx.1, hw, rfl⟩, ha, rfl, rfl⟩, hu⟩

/-- D-T at the DEM: the applicable commit. -/
theorem d_T_commit [Infinite U] [Infinite E] : D_T_commit (W := W) (X := X) ℓ M0 := by
  intro hv s hs cre w x n Λ obs a lw r hR ha hlx
  obtain ⟨hV, hI⟩ := reachD_simInv hv hs
  obtain ⟨hobs, hrel⟩ := hI cre _ hR
  have hside : TermSide s.k a Λ lw := termSide_of lw fun hm => by
    obtain ⟨rfl, hcl⟩ := hlx.2 hm
    exact d_I hv s hs cre w x Λ obs a hR hcl ha
  obtain ⟨t, ρ, k', hreal, hc, hu⟩ := d_T Λ obs s.k cre a lw r hV hobs hrel ha hlx.1 hside
  cases r with
  | none => exact ⟨_, DStepL.commit (r' := none) hR ha hlx hreal hc rfl⟩
  | some Λ' =>
    obtain ⟨Λ'', hupd⟩ := hu Λ' rfl
    exact ⟨_, DStepL.commit (r' := some ⟨w, x, n + 1, Λ'', obs⟩) hR ha hlx hreal hc
      ⟨Λ'', hupd, rfl⟩⟩

end Entelia.Distributed
