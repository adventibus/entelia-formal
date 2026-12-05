/-
  Entelia DEM — Proofs: transport (D-T) and the applicable DEM commit

  The realization is built step by step from the local execution: fresh names for spawn
  and allocation, the actual peer of a connection for dup and xfer. Along the way, besides
  the walk invariant of D-V2:
  - a local name not yet allocated is its own actual name;
  - the actual peer of an endpoint allocated in the execution is not the executor;
  - every endpoint of the executor is the image of a known endpoint, or was the executor's
    at `k`, and if it was in the view it is still known under its own name;
  - `τ` is a left inverse of `ρ` on the known channels.
  `ρ` and `τ` are proof witnesses: their properties hold only on the known channels.
-/

import Entelia.Distributed.Proofs.Exact

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem ownerOf_of_mem_ownedRefs {M : RawState4 U E C} {p : Ref E} {a : U}
    (h : p ∈ M.1.ownedRefs a) : ownerOf M p = some a := by
  have h' : (if hp : p.chan ∈ M.1.L then decide (M.1.o ⟨p, hp⟩ = a) else false) = true := h
  unfold ownerOf
  by_cases hp : p.chan ∈ M.1.L
  · simp only [hp, ↓reduceDIte, decide_eq_true_eq] at h' ⊢; rw [h']
  · simp [hp] at h'

theorem payloadOf_of_mem {g : SharedState U E C} {m : FinMap U C} {x : Ref E}
    (hx : x.chan ∈ g.L) : payloadOf (g, m) x = some (g.h ⟨x, hx⟩) := by simp [payloadOf, hx]

theorem newOwner_flip (s : Sign) (a b : U) : newOwner s a b s.flip = b := by cases s <;> rfl

theorem newOwner_eq {s s' : Sign} {a b : U} (hab : a ≠ b) (h : newOwner s a b s' = a) :
    s' = s := by
  cases s <;> cases s' <;> first | rfl | exact absurd h.symm hab

/-- The transport invariant, relative to the state `k` and view `Λ` at the start. -/
structure TInv (k : EState U E C) (a : U) (Λ Λi : LView E C) (M : RawState4 U E C)
    (ρ τ : E → E) (N : E → Prop) : Prop where
  fix : ∀ e, ¬ N e → ρ e = e
  peer : ∀ r, Λi.owned r → N r.chan → ownerOf M (rn ρ r).dual ≠ some a
  mine : ∀ p, ownerOf M p = some a → (∃ r, Λi.owned r ∧ rn ρ r = p) ∨
    (ownerOf k.M p = some a ∧ (Λ.owned p → Λi.owned p ∧ ρ p.chan = p.chan))
  inv : ∀ r, Λi.owned r → τ (ρ r.chan) = r.chan

section

variable {k : EState U E C} {a : U} {Λ : LView E C}

theorem TInv.alloc {Λi : LView E C} {g : SharedState U E C} {m m' : FinMap U C}
    {ρ τ : E → E} {N : E → Prop} {f f' : E} {s : Sign} {c : U}
    (h : TInv k a Λ Λi (g, m) ρ τ N) (hL : ∀ r, Λi.owned r → ρ r.chan ∈ g.L)
    (hf : ¬ Λi.names f) (hf' : f' ∉ g.L) (hca : a ≠ c) :
    TInv k a Λ
      { Λi with owned := fun r => Λi.owned r ∨ r = ⟨f, s⟩, inc := setAt Λi.inc ⟨f, s⟩ 0 }
      ((g.addChannelOrient s f' a c : SharedState U E C), m') (setAt ρ f f') (setAt τ f' f)
      (fun x => N x ∨ x = f) := by
  have hold : ∀ r, Λi.owned r → r.chan ≠ f := fun r hr he => hf ⟨r.sign, by
    have : r = ⟨f, r.sign⟩ := ref_eq he rfl
    rw [← this]; exact hr⟩
  have hρ : ∀ r, Λi.owned r → rn (setAt ρ f f') r = rn ρ r := fun r hr => by
    simp [rn, setAt, hold r hr]
  have hne' : ∀ r, Λi.owned r → ρ r.chan ≠ f' := fun r hr he => hf' (he ▸ hL r hr)
  have hnew : rn (setAt ρ f f') ⟨f, s⟩ = ⟨f', s⟩ := by simp [rn, setAt]
  refine ⟨fun e he => ?_, ?_, fun p hp => ?_, ?_⟩
  · have hef : e ≠ f := fun h' => he (Or.inr h')
    simp only [setAt, hef, ite_false]; exact h.fix e (fun h' => he (Or.inl h'))
  · rintro r (hr | rfl) hN
    · have hN' : N r.chan := hN.resolve_right (hold r hr)
      rw [hρ r hr, ownerOf_addChannelOrient]
      have hl : (rn ρ r).dual.chan ∈ g.L := hL r hr
      simp only [hl, ite_true]
      exact h.peer r hr hN'
    · rw [hnew, ownerOf_addChannelOrient]
      simp only [Ref.dual_chan, hf', ite_false, ite_true, Ref.dual_sign, newOwner_flip]
      exact fun he => hca (Option.some.inj he).symm
  · rw [ownerOf_addChannelOrient] at hp
    by_cases hpL : p.chan ∈ g.L
    · simp only [hpL, ite_true] at hp
      rcases h.mine p hp with ⟨r, hr, rfl⟩ | ⟨hk, hv⟩
      · exact Or.inl ⟨r, Or.inl hr, hρ r hr⟩
      · refine Or.inr ⟨hk, fun hΛ => ?_⟩
        obtain ⟨h1, h2⟩ := hv hΛ
        exact ⟨Or.inl h1, by simp [setAt, hold p h1, h2]⟩
    · simp only [hpL, ite_false] at hp
      by_cases hpf : p.chan = f'
      · simp only [hpf, ite_true, Option.some.injEq] at hp
        have hs := newOwner_eq hca hp
        exact Or.inl ⟨⟨f, s⟩, Or.inr rfl, by rw [hnew]; exact ref_eq hpf.symm hs.symm⟩
      · simp [hpf] at hp
  · rintro r (hr | rfl)
    · have : setAt ρ f f' r.chan = ρ r.chan := by simp [setAt, hold r hr]
      rw [this]; simp only [setAt, hne' r hr, ite_false]; exact h.inv r hr
    · simp [setAt]

end

/-- A local execution realizable step by step, with its updated view. -/
theorem build [Infinite U] [Infinite E] {k : EState U E C} {a : U} {Λ : LView E C}
    {Jf : List (Record U E C)} {obs : Nat} {cre : Cre U} {gi i : Nat} (hi : Jf.length ≤ i) :
    ∀ (lw : List (LStep E C)) (Λi : LView E C) (M : RawState4 U E C) (ρ τ : E → E)
      (α : Ref E → C) (ι : Ids U E) (_n : Nat) (N : E → Prop) [DecidablePred N]
      (r : Option (LView E C)),
      WInv Jf obs cre a Λi M ρ α ι → TInv k a Λ Λi M ρ τ N → LExecPath ℓ Λi lw r →
      SidePath k a Λ N lw →
      ∃ t ρf, RPath a ρ α lw t ρf ∧ ExecPath ℓ a M t ∧
        ∀ Λ', r = some Λ' → ∃ Λ'', UpdR ρf Λ' Λ''
  | [], Λi, M, ρ, τ, α, ι, n, N, _, r, _, hT, hl, _ => by
    simp only [LExecPath] at hl; subst hl
    refine ⟨[], ρ, rfl, trivial, fun Λ' hr => ?_⟩
    cases hr
    refine ⟨⟨Λi.priv, fun x => ∃ r0, Λi.owned r0 ∧ rn ρ r0 = x, fun x => Λi.inc (rn τ x)⟩,
      rfl, fun _ => Iff.rfl, fun r0 hr0 => ?_⟩
    show Λi.inc (rn τ (rn ρ r0)) = Λi.inc r0
    rw [show rn τ (rn ρ r0) = r0 from ref_eq (hT.inv r0 hr0) rfl]
  | s :: lw, Λi, ⟨g, m⟩, ρ, τ, α, ι, n, N, _, r, hW, hT, hl, hs => by
    obtain ⟨hll, hrest⟩ := hl
    have hpL : ∀ p, Λi.owned p → (rn ρ p).chan ∈ g.L := fun p hp => hW.mem_L hp
    have hown : ∀ p (hp : Λi.owned p), g.o ⟨rn ρ p, hpL p hp⟩ = a := fun p hp => by
      have := hW.own p hp; rw [ownerOf_of_mem (hpL p hp)] at this; exact Option.some.inj this
    -- the actual peer of a known endpoint `q` whose peer is not known is not `a`
    have hpeer : ∀ q (hq : Λi.owned q), ¬ Λi.owned q.dual →
        (N q.chan ∨ Λ.owned q.dual ∨ ownerOf k.M q.dual ≠ some a) →
        g.o (Endpoint.dual ⟨rn ρ q, hpL q hq⟩) ≠ a := by
      intro q hq hnd hside hc
      have ho : ownerOf (g, m) (rn ρ q).dual = some a := by
        rw [← hc]; exact ownerOf_of_mem (x := (rn ρ q).dual) (hpL q hq)
      by_cases hN : N q.chan
      · exact hT.peer q hq hN ho
      · have hfix : rn ρ q = q := ref_eq (hT.fix _ hN) rfl
        rw [hfix] at ho
        rcases hT.mine q.dual ho with ⟨r0, hr0, he⟩ | ⟨hk, hv⟩
        · have : r0 = q.dual := hW.rn_inj_dual hr0 hq (by rw [he, ← rn_dual, hfix])
          exact hnd (this ▸ hr0)
        · rcases hside with h1 | h1 | h1
          · exact hN h1
          · exact hnd (hv h1).1
          · exact h1 hk
    cases s with
    | comp d' =>
      simp only [lapply] at hrest
      have hlt : LegalStep ℓ (g, m) (.comp a d') := ⟨_, hW.priv, hll⟩
      have hat : actor (g, m) (.comp a d') = some a := rfl
      have hsr : StepRel a ρ α (.comp d') (.comp a d') ρ α := ⟨rfl, rfl, rfl⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ ρ τ α _ (n + 1) N r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat)
        ⟨hT.fix, hT.peer, hT.mine, hT.inv⟩ hrest hs
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | write p d v =>
      simp only [lapply] at hrest
      obtain ⟨hp, hd⟩ := id hll
      have hlt : LegalStep ℓ (g, m) (.write (rn ρ p) d v) :=
        ⟨hpL p hp, by rw [hown p hp, ← hd]; exact hW.priv⟩
      have hat : actor (g, m) (.write (rn ρ p) d v) = some a := hW.own p hp
      have hsr : StepRel a ρ α (.write p d v) (.write (rn ρ p) d v) ρ α := ⟨rfl, rfl, rfl⟩
      have hT1 : TInv k a Λ { Λi with priv := d, inc := setAt Λi.inc p.dual (Λi.inc p.dual + v) }
          (apply (g, m) (.write (rn ρ p) d v)) ρ τ N := by
        simp only [apply, hpL p hp, ↓reduceDIte]
        exact ⟨hT.fix, hT.peer, hT.mine, hT.inv⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ ρ τ α _ (n + 1) N r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest hs
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | read p u v =>
      simp only [lapply] at hrest
      obtain ⟨hp, hu⟩ := id hll
      have hq : (rn ρ p).dual.chan ∈ g.L := hpL p hp
      have hod : ownerOf (g, m) (rn ρ p).dual.dual = some a := by
        rw [Ref.dual_dual]; exact hW.own p hp
      have hoa : g.o (Endpoint.dual (⟨(rn ρ p).dual, hq⟩ : Endpoint g.L)) = a := by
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
      have hd' : m.lookup (g.o (Endpoint.dual (⟨(rn ρ p).dual, hq⟩ : Endpoint g.L))) =
          some Λi.priv := by rw [hoa]; exact hW.priv
      have hT1 : TInv k a Λ { Λi with priv := Λi.priv + v, inc := setAt Λi.inc p u }
          (apply (g, m) (.read (rn ρ p).dual (u + α p) v)) ρ τ N := by
        simp only [apply, hq, ↓reduceDIte, hd']
        exact ⟨hT.fix, hT.peer, hT.mine, hT.inv⟩
      obtain ⟨t, ρf, hr, hw, hu'⟩ := build (gi := gi) hi lw _ _ ρ τ α _ (n + 1) N r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest hs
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
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ _ (setAt τ e' e) _ _ (n + 1) _ r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat)
        (hT.alloc (m' := m.insert c v) hpL hne he' hca) hrest hs
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | dup q f σ =>
      simp only [lapply] at hrest
      obtain ⟨hq, hnd, hne⟩ := id hll
      obtain ⟨hside, hs⟩ := hs
      obtain ⟨f', hf'⟩ := FinSet.exists_fresh g.L
      let c := g.o (Endpoint.dual ⟨rn ρ q, hpL q hq⟩)
      have hca : a ≠ c := fun h' => hpeer q hq hnd hside h'.symm
      have hlt : LegalStep ℓ (g, m) (.dup a c (rn ρ q) f' σ) :=
        ⟨hpL q hq, ⟨hown q hq, rfl, hca⟩, hf'⟩
      have hat : actor (g, m) (.dup a c (rn ρ q) f' σ) = some a := rfl
      have hsr : StepRel a ρ α (.dup q f σ) (.dup a c (rn ρ q) f' σ) (setAt ρ f f')
          (zeroAt α f) := ⟨c, f', rfl, rfl, rfl⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ _ (setAt τ f' f) _ _ (n + 1) _ r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat)
        (hT.alloc (m' := m) hpL hne hf' hca) hrest hs
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | xfer p q =>
      simp only [lapply] at hrest
      obtain ⟨hp, hq, hnd⟩ := id hll
      obtain ⟨hside, hs⟩ := hs
      let c := g.o (Endpoint.dual ⟨rn ρ q, hpL q hq⟩)
      have hca : a ≠ c := fun h' => hpeer q hq hnd hside h'.symm
      have hlt : LegalStep ℓ (g, m) (.xfer (rn ρ p) (rn ρ q) c) :=
        ⟨hpL p hp, hpL q hq, ⟨by rw [hown q hq, hown p hp], rfl, by rw [hown p hp]; exact hca⟩⟩
      have hat : actor (g, m) (.xfer (rn ρ p) (rn ρ q) c) = some a := hW.own p hp
      have hsr : StepRel a ρ α (.xfer p q) (.xfer (rn ρ p) (rn ρ q) c) ρ α := ⟨c, rfl, rfl, rfl⟩
      have hT1 : TInv k a Λ { Λi with owned := fun r => Λi.owned r ∧ r ≠ p }
          (apply (g, m) (.xfer (rn ρ p) (rn ρ q) c)) ρ τ N := by
        simp only [apply, hpL p hp, ↓reduceDIte]
        refine ⟨hT.fix, fun r ⟨hr, _⟩ hN => ?_, fun x hx => ?_, fun r ⟨hr, _⟩ => hT.inv r hr⟩
        · show ownerOf (g.reassign _ _, m) _ ≠ _
          rw [ownerOf_reassign]
          split
          · exact fun he => hca (Option.some.inj he).symm
          · exact hT.peer r hr hN
        · have hx' : ownerOf (g.reassign ⟨rn ρ p, hpL p hp⟩ c, m) x = some a := hx
          rw [ownerOf_reassign] at hx'
          split at hx'
          · exact absurd (Option.some.inj hx').symm hca
          · next hxp =>
            rcases hT.mine x hx' with ⟨r0, hr0, rfl⟩ | ⟨hk, hv⟩
            · exact Or.inl ⟨r0, ⟨hr0, fun h' => hxp (by rw [h'])⟩, rfl⟩
            · refine Or.inr ⟨hk, fun hΛ => ?_⟩
              obtain ⟨h1, h2⟩ := hv hΛ
              exact ⟨⟨h1, fun h' => hxp (by
                show x = rn ρ p; rw [← h']; exact (ref_eq (r := rn ρ x) (p := x) h2 rfl).symm)⟩, h2⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ ρ τ α _ (n + 1) N r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest hs
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | close e =>
      simp only [lapply] at hrest
      obtain ⟨hpos, hneg, h0p, h0n⟩ := id hll
      have hL : ρ e ∈ g.L := hpL _ hpos
      have hpp := hW.pay ⟨e, .neg⟩ hneg
      have hpn := hW.pay ⟨e, .pos⟩ hpos
      rw [h0n, hW.both _ hneg hpos, CommMonoid.add_zero] at hpp
      rw [h0p, hW.both _ hpos hneg, CommMonoid.add_zero] at hpn
      have hlt : LegalStep ℓ (g, m) (.redc (ρ e)) := by
        refine ⟨hL, ?_, ?_, ?_⟩
        · exact (hown _ hpos).trans (hown _ hneg).symm
        · have h1 : payloadOf (g, m) ⟨ρ e, .pos⟩ = some 0 := hpp
          rw [payloadOf_of_mem (x := ⟨ρ e, .pos⟩) hL] at h1; exact Option.some.inj h1
        · have h1 : payloadOf (g, m) ⟨ρ e, .neg⟩ = some 0 := hpn
          rw [payloadOf_of_mem (x := ⟨ρ e, .neg⟩) hL] at h1; exact Option.some.inj h1
      have hat : actor (g, m) (.redc (ρ e)) = some a := hW.own _ hpos
      have hsr : StepRel a ρ α (.close e) (.redc (ρ e)) ρ α := ⟨rfl, rfl, rfl⟩
      have hne : ∀ r, Λi.owned r → r.chan ≠ e → ρ r.chan ≠ ρ e := fun r hr hre he =>
        hre (hW.inj r ⟨e, .pos⟩ hr hpos he)
      have hT1 : TInv k a Λ { Λi with owned := fun r => Λi.owned r ∧ r.chan ≠ e }
          (apply (g, m) (.redc (ρ e))) ρ τ N := by
        refine ⟨hT.fix, fun r ⟨hr, hre⟩ hN => ?_, fun x hx => ?_, fun r ⟨hr, _⟩ => hT.inv r hr⟩
        · show ownerOf (g.removeChannel _, m) _ ≠ _
          rw [ownerOf_removeChannel]
          simp only [rn, Ref.dual_chan, hne r hr hre, ite_false]
          exact hT.peer r hr hN
        · have hx' : ownerOf (g.removeChannel (ρ e), m) x = some a := hx
          rw [ownerOf_removeChannel] at hx'
          split at hx'
          · cases hx'
          · next hxe =>
            rcases hT.mine x hx' with ⟨r0, hr0, rfl⟩ | ⟨hk, hv⟩
            · exact Or.inl ⟨r0, ⟨hr0, fun h' => hxe (by simp [rn, h'])⟩, rfl⟩
            · refine Or.inr ⟨hk, fun hΛ => ?_⟩
              obtain ⟨h1, h2⟩ := hv hΛ
              exact ⟨⟨h1, fun h' => hxe (by rw [← h2, h'])⟩, h2⟩
      obtain ⟨t, ρf, hr, hw, hu⟩ := build (gi := gi) hi lw _ _ ρ τ α _ (n + 1) N r
        (winv_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest hs
      exact ⟨_ :: t, ρf, rpath_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩, hu⟩
    | term =>
      simp only [lapply] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      obtain ⟨hside, _⟩ := hs
      have hdom : a ∈ m.dom := FinMap.mem_dom.2 (by rw [hW.priv]; rfl)
      have hempty : g.ownedRefs a = ∅ := by
        ext p
        refine ⟨fun hp => ?_, fun hp => absurd hp (FinSet.not_mem_empty _)⟩
        exfalso
        rcases hT.mine p (ownerOf_of_mem_ownedRefs (M := (g, m)) hp) with ⟨r0, hr0, _⟩ | ⟨hk, hv⟩
        · exact hll r0 hr0
        · exact hll p (hv (hside p hk)).1
      have hsr : StepRel a ρ α .term (.rede a) ρ α := ⟨rfl, rfl, rfl⟩
      exact ⟨[.rede a], ρ, rpath_cons.2 ⟨_, _, hsr, rfl⟩, ⟨⟨hdom, hempty⟩, rfl, trivial⟩,
        fun _ h' => by cases h'⟩

theorem rpath_ne_nil {a : U} {ρ ρf : E → E} {α : Ref E → C} {lw : List (LStep E C)}
    {t : List (TStep U E C)} (h : RPath a ρ α lw t ρf) (hl : lw ≠ []) : t ≠ [] := by
  rintro rfl
  cases lw with
  | nil => exact hl rfl
  | cons s _ => cases s <;> simp [RPath] at h

/-- D-T (transport). -/
theorem d_T [Infinite U] [Infinite E] : D_T ℓ M0 := by
  intro Λ obs k cre a lw r hV hobs ⟨a0, ha0, hpriv, hown⟩ ha hlx hside
  have ha0a : a0 = a := hV.2.2.2.2.2.1 a0 a cre ha0 ha
  subst ha0a
  let Jf : List (Record U E C) := k.J ++ [⟨k.η, cre, []⟩]
  have hlen : Jf.length ≤ k.J.length + 1 := by simp [Jf]
  have h0 : WInv Jf obs cre a0 Λ k.M id (Arr k.J obs cre (ids M0 k.J).chan) (ids M0 k.J) := by
    refine ⟨hpriv, fun r hr => by rw [rn_id]; exact (hown r hr).1,
      fun r hr => by rw [rn_id]; exact (hown r hr).2.1,
      fun r hr hd => (hown r hr).2.2 hd, fun r hr => ?_, fun r r' _ _ he => he⟩
    have hle : max obs (allocIndex ((ids M0 k.J).chan r.chan)) ≤ k.J.length :=
      Nat.max_le.2 ⟨hobs, allocIndex_le⟩
    rw [rn_id, Arr_snoc _ _ _ _ _ _ hle]
    simp only [ite_true, CommMonoid.add_zero]
  have hT0 : TInv k a0 Λ Λ k.M id id (fun _ => False) :=
    ⟨fun _ _ => rfl, fun _ _ h' => h'.elim, fun _ hp => Or.inr ⟨hp, fun h' => ⟨h', rfl⟩⟩,
      fun _ _ => rfl⟩
  obtain ⟨t, ρ, hr, hw, hu⟩ := build (ℓ := ℓ) (gi := k.η) hlen lw Λ k.M id id _ _ 1
    (fun _ => False) r h0 hT0 hlx.2 hside
  refine ⟨t, ρ, ⟨k.M |> fun M => applyPath M t, k.J ++ [⟨k.η, cre, t⟩], k.η⟩,
    ⟨hr, rpath_ne_nil hr hlx.1, hw, rfl⟩, ⟨cre, ⟨rpath_ne_nil hr hlx.1, hw, rfl⟩, ha, rfl, rfl⟩, hu⟩

/-- D-T at the DEM: the applicable commit. -/
theorem d_T_commit [Infinite U] [Infinite E] : D_T_commit (W := W) (X := X) ℓ M0 := by
  intro hv s hs cre w x n Λ obs a lw r hR ha hlx hside
  obtain ⟨hV, hI⟩ := reachD_simInv hv hs
  obtain ⟨hobs, hrel⟩ := hI cre _ hR
  obtain ⟨t, ρ, k', hreal, hc, hu⟩ := d_T Λ obs s.k cre a lw r hV hobs hrel ha hlx hside
  cases r with
  | none => exact ⟨_, DStepL.commit (r' := none) hR ha hlx hreal hc rfl⟩
  | some Λ' =>
    obtain ⟨Λ'', hupd⟩ := hu Λ' rfl
    exact ⟨_, DStepL.commit (r' := some ⟨w, x, n + 1, Λ'', obs⟩) hR ha hlx hreal hc
      ⟨Λ'', hupd, rfl⟩⟩

end Entelia.Distributed
