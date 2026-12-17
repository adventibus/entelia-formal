/-
  Concrete Execution Model — Proofs: prescribed-name realizability (realizability of prescribed names,
  `spec/cem.md` allocation names from rights)

  The Distributed Execution Model's realization (`Distributed/Proofs/Transport.lean`, `exists_realization`)
  chooses any fresh name for each allocation. Here the allocation at step `i` of a commit under the right
  `(x, n)` is named `(x, n, i)`; by freshness of prescribed names these names are fresh, and each step keeps
  the later ones fresh (`prescribed_fresh_step`). The walk is otherwise the Distributed Execution Model's,
  unchanged. So every local execution under a held right is committed by a Concrete Execution Model
  transition, canonical or not.
-/

import Entelia.CEM.Proofs.Freshness

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]
variable {ℓ : C → C → Prop}

local notation "E" => ChannelName E0 X

/-- A local execution realizable step by step with the prescribed names `(x, cn, n)`, with its
    updated view: `exists_realization` of the Distributed Execution Model, with the allocation at step `n`
    named `(x, cn, n)`. -/
theorem build_prescribed [Infinite U] {a : U} {x : X} {cn : Nat}
    {Jf : List (Record U E C)} {obs : Nat} {cre : ExecutorIdentity U} {gi i : Nat} (hi : Jf.length ≤ i) :
    ∀ (lw : List (LocalStep E C)) (Λi : LocalView E C) (M : RawState4 U E C) (ρ τ : E → E)
      (α : Endpoint E → C) (ι : Identities U E) (n : Nat) (r : Option (LocalView E C)),
      WalkInvariant Jf obs cre a Λi M ρ α ι → TransportInvariant a Λi M ρ τ (LocalStep.terminate ∈ lw) →
      LocalExecutionPath ℓ Λi lw r → (∀ j, n ≤ j → ChannelName.allocated x cn j ∉ M.1.L) →
      ∃ t ρf, RealizationWalk a ρ α lw t ρf ∧ ExecutionPath ℓ a M t ∧ PrescribedNames x cn n t ∧
        ∀ Λ', r = some Λ' → ∃ Λ'', ViewAfterCommit ρf Λ' Λ''
  | [], Λi, M, ρ, τ, α, ι, n, r, _, hT, hl, _ => by
    simp only [LocalExecutionPath] at hl; subst hl
    refine ⟨[], ρ, rfl, trivial, trivial, fun Λ' hr => ?_⟩
    cases hr
    refine ⟨⟨Λi.data, fun x => ∃ r0, Λi.owned r0 ∧ renameEndpoint ρ r0 = x, fun x => Λi.incoming (renameEndpoint τ x)⟩,
      rfl, fun _ => Iff.rfl, fun r0 hr0 => ?_⟩
    show Λi.incoming (renameEndpoint τ (renameEndpoint ρ r0)) = Λi.incoming r0
    rw [show renameEndpoint τ (renameEndpoint ρ r0) = r0 from endpoint_eq (hT.leftInverse r0 hr0) rfl]
  | s :: lw, Λi, ⟨g, m⟩, ρ, τ, α, ι, n, r, hW, hT, hl, hF => by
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
      obtain ⟨t, ρf, hr, hw, hpn, hu⟩ := build_prescribed (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat)
        ⟨fun hx => hT.exact (hX hx), hT.leftInverse⟩ hrest (prescribed_fresh_step hF (fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm))
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩,
        ⟨(fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm), hpn⟩, hu⟩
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
      obtain ⟨t, ρf, hr, hw, hpn, hu⟩ := build_prescribed (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest (prescribed_fresh_step hF (fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm))
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩,
        ⟨(fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm), hpn⟩, hu⟩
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
      obtain ⟨t, ρf, hr, hw, hpn, hu'⟩ := build_prescribed (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest (prescribed_fresh_step hF (fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm))
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩,
        ⟨(fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm), hpn⟩, hu'⟩
    | spawn v e σ =>
      simp only [applyLocalStep] at hrest
      obtain ⟨⟨d, hd⟩, hne⟩ := id hll
      obtain ⟨c, hc⟩ := FinMap.exists_fresh m
      let e' : E := ChannelName.allocated x cn n
      have he' : e' ∉ g.L := hF n (Nat.le_refl n)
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
      obtain ⟨t, ρf, hr, hw, hpn, hu⟩ := build_prescribed (gi := gi) hi lw _ _ _ (setAt τ e' e) _ _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest (prescribed_fresh_step hF (fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm))
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩,
        ⟨(fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm), hpn⟩, hu⟩
    | duplicate q f σ =>
      simp only [applyLocalStep] at hrest
      obtain ⟨hq, hne⟩ := id hll
      let f' : E := ChannelName.allocated x cn n
      have hf' : f' ∉ g.L := hF n (Nat.le_refl n)
      let c := g.o (LiveEndpoint.dual ⟨renameEndpoint ρ q, hpL q hq⟩)
      have hlt : LegalStep ℓ (g, m) (.duplicate a c (renameEndpoint ρ q) f' σ) :=
        ⟨hpL q hq, hown q hq, rfl, hf'⟩
      have hat : actor (g, m) (.duplicate a c (renameEndpoint ρ q) f' σ) = some a := rfl
      have hsr : RealizationWalkStep a ρ α (.duplicate q f σ) (.duplicate a c (renameEndpoint ρ q) f' σ) (setAt ρ f f')
          (zeroAt α f) := ⟨c, f', rfl, rfl, rfl⟩
      obtain ⟨t, ρf, hr, hw, hpn, hu⟩ := build_prescribed (gi := gi) hi lw _ _ _ (setAt τ f' f) _ _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat)
        (hT.alloc (m' := m) (s := σ) hpL hne hf' hX (hself q hq)) hrest (prescribed_fresh_step hF (fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm))
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩,
        ⟨(fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm), hpn⟩, hu⟩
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
      obtain ⟨t, ρf, hr, hw, hpn, hu⟩ := build_prescribed (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest (prescribed_fresh_step hF (fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm))
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩,
        ⟨(fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm), hpn⟩, hu⟩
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
      obtain ⟨t, ρf, hr, hw, hpn, hu⟩ := build_prescribed (gi := gi) hi lw _ _ ρ τ α _ (n + 1) r
        (walkInvariant_step (n := n) (gi := gi) hi hW hll rfl hsr hlt hat) hT1 hrest (prescribed_fresh_step hF (fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm))
      exact ⟨_ :: t, ρf, realizationWalk_cons.2 ⟨_, _, hsr, hr⟩, ⟨hlt, hat, hw⟩,
        ⟨(fun e he => by simp only [allocatedName, Option.some.injEq, reduceCtorEq] at he <;> exact he.symm), hpn⟩, hu⟩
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
        ⟨fun e he => by simp [allocatedName] at he, trivial⟩, fun _ h' => by cases h'⟩


variable {M0 : RawState4 U (ChannelName E0 X) C}

/-- Realizability of prescribed names (prescribed-name realizability): in every state of a Concrete
    Execution Model run from a valid initial state with initial names, every local execution under a held
    right (locally legal on its view, and ending the executor only from a closed observed view) is committed
    by a Concrete Execution Model transition, realized with the names `(x, n, i)`. Canonical or not: its
    local names are renamed as in the Distributed Execution Model. -/
theorem prescribed_name_realizability [Infinite U] (hv : Valid4 M0) (hN : InitialNames M0)
    {s : DEMState W X U E C} (hs : CEMReachable ℓ M0 s) {cre : ExecutorIdentity U} {w : W} {x : X} {n obs : Nat}
    {Λ : LocalView E C} {a : U} {lw : List (LocalStep E C)} {r : Option (LocalView E C)}
    (hR : s.right cre = some ⟨w, x, n, Λ, obs⟩) (ha : (identities M0 s.k.J).executor a = some cre)
    (hlx : LocalExecutionAtCount ℓ n Λ lw r) : ∃ s', CEMStep ℓ M0 s (.commit cre w x n lw) s' := by
  have hsD := hs.toDistributed
  obtain ⟨hV, hI⟩ := relatedInvariant_of_reachable hv hsD
  obtain ⟨hobs, hrel⟩ := hI cre _ hR
  have hside : TerminationCondition s.k a Λ lw := terminationCondition_of_forall lw fun hm => by
    obtain ⟨rfl, hcl⟩ := hlx.2 hm
    exact closed_observed_view_exact hv s hsD cre w x Λ obs a hR hcl ha
  have hF : ∀ j, 1 ≤ j → ChannelName.allocated x n j ∉ s.k.M.1.L := fun j _ => prescribed_names_fresh hv hN hs hR j
  -- The Distributed Execution Model's transport (`local_execution_realizable`), with `build_prescribed`
  obtain ⟨a0, ha0, hpriv, hown⟩ := hrel
  have ha0a : a0 = a := hV.2.2.2.2.2.1 a0 a cre ha0 ha
  subst ha0a
  let Jf : List (Record U E C) := s.k.J ++ [⟨s.k.η, cre, [], none⟩]
  have hlen : Jf.length ≤ s.k.J.length + 1 := by simp [Jf]
  have h0 : WalkInvariant Jf obs cre a0 Λ s.k.M id (arrivals s.k.J obs cre (identities M0 s.k.J).channel)
      (identities M0 s.k.J) := by
    refine ⟨hpriv, fun r hr => by rw [renameEndpoint_id]; exact (hown r hr).1,
      fun r hr => by rw [renameEndpoint_id]; exact (hown r hr).2.1,
      fun r hr hd => (hown r hr).2.2 hd, fun r hr => ?_, fun r r' _ _ he => he⟩
    have hle : max obs (allocIndex ((identities M0 s.k.J).channel r.channel)) ≤ s.k.J.length :=
      Nat.max_le.2 ⟨hobs, allocIndex_le⟩
    rw [renameEndpoint_id, arrivals_snoc _ _ _ _ _ _ hle]
    simp only [ite_true, CommMonoid.add_zero]
  have hT0 : TransportInvariant a0 Λ s.k.M id id (LocalStep.terminate ∈ lw) :=
    ⟨fun hm p hp => ⟨p, terminationCondition_owned lw hside hm p hp, renameEndpoint_id p⟩, fun _ _ => rfl⟩
  obtain ⟨t, ρ, hr, hw, hpn, hu⟩ := build_prescribed (ℓ := ℓ) (gi := s.k.η) (x := x) (cn := n) hlen lw Λ
    s.k.M id id _ _ 1 r h0 hT0 hlx.1.2 hF
  have hreal : Realize ℓ M0 s.k a0 cre obs lw t ρ := ⟨hr, realizationWalk_ne_nil hr hlx.1.1, hw, rfl⟩
  have hc : Commit ℓ M0 s.k a0 t ⟨applyPath s.k.M t, s.k.J ++ [⟨s.k.η, cre, t, none⟩], s.k.η⟩ :=
    ⟨cre, ⟨realizationWalk_ne_nil hr hlx.1.1, hw, rfl⟩, ha, rfl, rfl⟩
  cases r with
  | none => exact ⟨_, CEMStep.commit (r' := none) hR ha hlx hreal hc rfl hpn⟩
  | some Λ' =>
    obtain ⟨Λ'', hupd⟩ := hu Λ' rfl
    exact ⟨_, CEMStep.commit (r' := some ⟨w, x, n + 1, Λ'', obs⟩) hR ha hlx hreal hc
      ⟨Λ'', hupd, rfl⟩ hpn⟩

end Entelia.CEM
