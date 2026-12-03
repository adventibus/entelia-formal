/-
  Entelia Kernel — realizability (group B obligations)
  Source: `spec/kernel.md` K3.3 (provision), K8.2 (K-B1).

  K-B1 holds for every Kernel model: an admissible provision always has a legal witness of the
  prescribed shape, given fresh names (`Infinite U`, `Infinite E`) and a total `ℓ`.
-/

import Entelia.Kernel.Obligations

namespace Entelia.Kernel

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C Sid Auth Name : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

local notation "KSt" => KState U E C Sid Auth Name
local notation "KM" => KernelModel U E C Sid Auth Name
local notation "Res" => Result E Sid Auth Name C
local notation "Env" => Envelope Sid Auth C
local notation "Step" => TStep U E C

/-! ## Step lemmas -/

section StepLemmas

variable {ℓ : C → C → Prop}

theorem readerOf_iff {M : RawState4 U E C} {p : Ref E} {b : U} :
    ReaderOf M p b ↔ Owns M b p.dual := Iff.rfl

theorem Owns.mem {M : RawState4 U E C} {a : U} {p : Ref E} (h : Owns M a p) : p.chan ∈ M.1.L :=
  h.1

theorem owner_congr {g : SharedState U E C} {p q : Ref E} (h : p = q)
    (hp : p.chan ∈ g.L) (hq : q.chan ∈ g.L) : g.o ⟨p, hp⟩ = g.o ⟨q, hq⟩ := by
  subst h; rfl

theorem apply_write {M : RawState4 U E C} {p : Ref E} {d v : C} (hp : p.chan ∈ M.1.L) :
    apply M (.write p d v) =
      (M.1.updatePayload ⟨p, hp⟩ (M.1.h ⟨p, hp⟩ + v), M.2.insert (M.1.o ⟨p, hp⟩) d) := by
  simp only [apply, hp, ↓reduceDIte]

theorem apply_read {M : RawState4 U E C} {p : Ref E} {u v d : C} (hp : p.chan ∈ M.1.L)
    (hd : M.2.lookup (M.1.o (Endpoint.dual (⟨p, hp⟩ : Endpoint M.1.L))) = some d) :
    apply M (.read p u v) =
      (M.1.updatePayload ⟨p, hp⟩ u,
       M.2.insert (M.1.o (Endpoint.dual (⟨p, hp⟩ : Endpoint M.1.L))) (d + v)) := by
  simp only [apply, hp, ↓reduceDIte, hd]

theorem apply_xfer {M : RawState4 U E C} {p q : Ref E} {b : U} (hp : p.chan ∈ M.1.L) :
    apply M (.xfer p q b) = (M.1.reassign ⟨p, hp⟩ b, M.2) := by
  simp only [apply, hp, ↓reduceDIte]

/-- Ownership depends only on the shared state. -/
theorem owns_congr {g : SharedState U E C} {m m' : FinMap U C} {a : U} {p : Ref E} :
    Owns (g, m) a p ↔ Owns (g, m') a p := Iff.rfl

theorem owns_updatePayload {g : SharedState U E C} {m m' : FinMap U C} {x : Endpoint g.L}
    {c : C} {a : U} {p : Ref E} :
    Owns (g, m) a p → Owns (g.updatePayload x c, m') a p := fun h => h

theorem owns_addChannel_old {g : SharedState U E C} {m m' : FinMap U C} {e : E} {x y b : U}
    {q : Ref E} (h : Owns (g, m) b q) : Owns (g.addChannel e x y, m') b q := by
  obtain ⟨hq, ho⟩ := h
  refine ⟨FinSet.mem_insert.mpr (Or.inr hq), ?_⟩
  simp only [SharedState.addChannel, hq, ↓reduceDIte]
  exact ho

theorem owns_addChannel_pos {g : SharedState U E C} {m : FinMap U C} {e : E} {x y : U}
    (he : e ∉ g.L) : Owns (g.addChannel e x y, m) x ⟨e, .pos⟩ := by
  refine ⟨FinSet.mem_insert.mpr (Or.inl rfl), ?_⟩
  simp only [SharedState.addChannel, he, ↓reduceDIte]

theorem owns_addChannel_neg {g : SharedState U E C} {m : FinMap U C} {e : E} {x y : U}
    (he : e ∉ g.L) : Owns (g.addChannel e x y, m) y ⟨e, .neg⟩ := by
  refine ⟨FinSet.mem_insert.mpr (Or.inl rfl), ?_⟩
  simp only [SharedState.addChannel, he, ↓reduceDIte]

theorem owns_reassign_other {g : SharedState U E C} {m m' : FinMap U C} {x : Endpoint g.L}
    {c b : U} {q : Ref E} (h : Owns (g, m) b q) (hne : q ≠ x.val) :
    Owns (g.reassign x c, m') b q := by
  obtain ⟨hq, ho⟩ := h
  refine ⟨hq, ?_⟩
  have : (⟨q, hq⟩ : Endpoint g.L) ≠ x := fun h' => hne (congrArg Subtype.val h')
  simp only [SharedState.reassign, this, ↓reduceIte]
  exact ho

theorem legalPath_append {M : RawState4 U E C} {w₁ w₂ : List (TStep U E C)}
    (h₁ : LegalPath ℓ M w₁) (h₂ : LegalPath ℓ (applyPath M w₁) w₂) :
    LegalPath ℓ M (w₁ ++ w₂) := by
  induction w₁ generalizing M with
  | nil => exact h₂
  | cons t w ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

theorem applyPath_append (M : RawState4 U E C) (w₁ w₂ : List (TStep U E C)) :
    applyPath M (w₁ ++ w₂) = applyPath (applyPath M w₁) w₂ := by
  induction w₁ generalizing M with
  | nil => rfl
  | cons t w ih => exact ih (apply M t)

/-- K1.3: the reads of a selection with distinct endpoints, all owned by `a` and present, form a
    legal path. They keep the channel set, every owner, and every private coordinate but `a`'s. -/
theorem reads_path {a : U} : ∀ (V : IO E C) (M : RawState4 U E C),
    (V.map Prod.fst).Nodup → (∃ y, M.2.lookup a = some y) →
    (∀ x ∈ V, Owns M a x.1 ∧ Present M x.1 x.2) →
    ∃ reads, ReadsFor V reads ∧ LegalPath ℓ M reads ∧
      (applyPath M reads).1.L = M.1.L ∧
      (∀ q b, Owns M b q → Owns (applyPath M reads) b q) ∧
      (∀ x, x ≠ a → (applyPath M reads).2.lookup x = M.2.lookup x) ∧
      (∃ y, (applyPath M reads).2.lookup a = some y)
  | [], M, _, ha, _ => ⟨[], .nil, trivial, rfl, fun _ _ h => h, fun _ _ => rfl, ha⟩
  | x :: V, M, hnd, ⟨y, hy⟩, hV => by
    obtain ⟨⟨hp, ho⟩, ⟨_, u, hu⟩⟩ := hV x (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    -- the reader of `x.1.dual` is the owner of `x.1`, that is `a`
    have hown : M.1.o (Endpoint.dual (⟨x.1.dual, hp⟩ : Endpoint M.1.L)) = a := by
      rw [← ho]; exact owner_congr (Ref.dual_dual x.1) _ _
    have hd : M.2.lookup (M.1.o (Endpoint.dual (⟨x.1.dual, hp⟩ : Endpoint M.1.L))) = some y := by
      rw [hown]; exact hy
    have hstep : LegalStep ℓ M (.read x.1.dual u x.2) := ⟨hp, hu, y, hd⟩
    have hM : apply M (.read x.1.dual u x.2) =
        (M.1.updatePayload ⟨x.1.dual, hp⟩ u, M.2.insert a (y + x.2)) := by
      rw [apply_read (p := x.1.dual) hp hd, hown]
    -- the remaining selections are still owned and present
    have hV' : ∀ z ∈ V, Owns (apply M (.read x.1.dual u x.2)) a z.1 ∧
        Present (apply M (.read x.1.dual u x.2)) z.1 z.2 := by
      intro z hz
      obtain ⟨hzo, ⟨hz', u', hu'⟩⟩ := hV z (List.mem_cons_of_mem _ hz)
      have hne : z.1 ≠ x.1 := fun h => hnd'.1 (h ▸ List.mem_map_of_mem hz)
      have hne' : (⟨z.1.dual, hz'⟩ : Endpoint M.1.L) ≠ ⟨x.1.dual, hp⟩ :=
        fun h => hne (Ref.dual_injective (congrArg Subtype.val h))
      rw [hM]
      refine ⟨hzo, hz', u', ?_⟩
      have hne'' : Endpoint.dual (⟨z.1, hz'⟩ : Endpoint M.1.L) ≠ ⟨x.1.dual, hp⟩ := hne'
      simp only [SharedState.updatePayload, hne'', ↓reduceIte]
      exact hu'
    have hlook : ∃ y', (apply M (.read x.1.dual u x.2)).2.lookup a = some y' :=
      ⟨y + x.2, by rw [hM]; simp⟩
    obtain ⟨reads, hR, hL, hLeq, hOwn, hLook, hA⟩ := reads_path V _ hnd'.2 hlook hV'
    refine ⟨.read x.1.dual u x.2 :: reads, .cons ⟨u, rfl⟩ hR, ⟨hstep, hL⟩, ?_, ?_, ?_, hA⟩
    · show (applyPath (apply M _) reads).1.L = M.1.L
      rw [hLeq, hM]; rfl
    · intro q b hq
      exact hOwn q b (by rw [hM]; exact hq)
    · intro z hz
      show (applyPath (apply M _) reads).2.lookup z = M.2.lookup z
      rw [hLook z hz, hM]; simp [hz]

/-- K1.6: the writes of `W` with fixed remainders from `base + Out(W)` form a legal path. -/
theorem writes_path {a : U} (base : C) : ∀ (W : IO E C) (M : RawState4 U E C),
    (∀ x ∈ W, Owns M a x.1) → M.2.lookup a = some (base + outSum W) →
    LegalPath ℓ M (writesFrom base W)
  | [], _, _, _ => trivial
  | (p, v) :: rest, M, hW, hlook => by
    obtain ⟨hp, ho⟩ := hW (p, v) (List.mem_cons_self ..)
    have hsum : base + outSum ((p, v) :: rest) = (base + outSum rest) + v := by
      show base + (v + outSum rest) = (base + outSum rest) + v
      rw [CommMonoid.add_comm v, CommMonoid.add_assoc]
    have hM : apply M (.write p (base + outSum rest) v) =
        (M.1.updatePayload ⟨p, hp⟩ (M.1.h ⟨p, hp⟩ + v), M.2.insert a (base + outSum rest)) := by
      rw [apply_write hp, ho]
    refine ⟨⟨hp, by rw [ho, hlook, hsum]⟩, ?_⟩
    apply writes_path base rest
    · intro x hx
      rw [hM]; exact hW x (List.mem_cons_of_mem _ hx)
    · rw [hM]; simp

end StepLemmas

/-! ## K-B1: provision -/

/-- K3.3: an admissible provision has a witness of the prescribed shape that is a legal path,
    and a record. Fresh names come from `Infinite U` and `Infinite E`; `ℓ` is total. -/
theorem prov_witness [Infinite U] [Infinite E] {K : KM} (hℓ : EllTotal K)
    {k : KSt} {r : Res} {a : U} {d : Env} {rq g : EventRef} {b0 : C}
    (hgen : GenAdm K k r a d) (hadm : AdmKind K k r a d) (hk : r.kind = .prov rq g b0) :
    ∃ w γ, Realize K k r a d w ∧ LegalPath K.ℓ k.M w ∧ RecOK K k r d w γ := by
  obtain ⟨hEnv, -, hnd, hV, hW, -, -, -⟩ := hgen
  unfold AdmKind at hadm
  rw [hk] at hadm
  obtain ⟨-, -, info, s', v0, svc, nm, α, hinfo, -, hop, -, -, hgrant, -, -, -, -, -, -,
    ⟨ρc, hρ, hroute⟩, areq, hareq, hureq⟩ := hadm
  -- fresh child occurrence and channel names
  obtain ⟨c, hc⟩ := FinSet.exists_fresh k.M.2.dom
  obtain ⟨e, he⟩ := FinSet.exists_fresh k.M.1.L
  obtain ⟨f, hf⟩ := FinSet.exists_fresh (k.M.1.L.insert e)
  have hfe : f ≠ e := fun h => hf (FinSet.mem_insert.mpr (Or.inl h))
  have hfL : f ∉ k.M.1.L := fun h => hf (FinSet.mem_insert.mpr (Or.inr h))
  have hac : a ≠ c := by
    rintro rfl; exact hc (FinMap.mem_dom_iff_exists.mpr ⟨_, hEnv⟩)
  -- endpoints owned at `k` lie on old channels, so they are neither `e` nor `f`
  have old_ne : ∀ q b, Owns k.M b q → ∀ x, x ∉ k.M.1.L → q.chan ≠ x :=
    fun q b hq x hx h => hx (h ▸ hq.mem)
  -- the reads of the selected inputs
  obtain ⟨reads, hR, hRL, hRLeq, hROwn, hRLook, ⟨y, hy⟩⟩ :=
    reads_path (ℓ := K.ℓ) r.V k.M hnd ⟨_, hEnv⟩ hV
  generalize hM1 : applyPath k.M reads = M1 at hRLeq hROwn hRLook hy
  -- computation and Spawn
  let d' : Env := { d with b := r.b' }
  let dc : Env := ⟨s', α, .event (k.nextRef .creation), b0⟩
  have hcM1 : c ∉ M1.2.dom := by
    rw [FinMap.not_mem_dom_iff, hRLook c (Ne.symm hac)]
    exact FinMap.not_mem_dom_iff.mp hc
  have heM1 : e ∉ M1.1.L := by rw [hRLeq]; exact he
  have hCS : LegalPath K.ℓ M1
      [.comp a (K.enc d' + K.enc dc), .spawn a c (K.enc dc) e .pos] := by
    refine ⟨⟨y, hy, hℓ _ _⟩, ⟨K.enc d', ?_, ?_, heM1⟩, trivial⟩
    · show (M1.2.insert a (K.enc d' + K.enc dc)).lookup a = _
      simp
    show c ∉ (M1.2.insert a _).dom
    rw [FinMap.not_mem_dom_iff, FinMap.lookup_insert]
    simp only [Ne.symm hac, ↓reduceIte]
    exact FinMap.not_mem_dom_iff.mp hcM1
  obtain ⟨M3, hM3⟩ : ∃ M3,
      applyPath M1 [.comp a (K.enc d' + K.enc dc), .spawn a c (K.enc dc) e .pos] = M3 :=
    ⟨_, rfl⟩
  have hM3' : M3 = (M1.1.addChannel e a c,
      (M1.2.insert a (K.enc d' + K.enc dc)).insert c (K.enc dc)) := hM3.symm
  have h3own : ∀ q b, Owns k.M b q → Owns M3 b q := by
    intro q b hq; rw [hM3']; exact owns_addChannel_old (hROwn q b hq)
  have h3e : Owns M3 a ⟨e, .pos⟩ := by rw [hM3']; exact owns_addChannel_pos heM1
  have h3c : Owns M3 c ⟨e, .neg⟩ := by rw [hM3']; exact owns_addChannel_neg heM1
  have h3f : f ∉ M3.1.L := by
    rw [hM3']; intro h
    rcases FinSet.mem_insert.mp h with h | h
    · exact hfe h
    · exact hfL (hRLeq ▸ h)
  have h3look : M3.2.lookup a = some (K.enc d' + K.enc dc) := by
    rw [hM3']; simp [hac]
  -- choose the optional steps of K3.3
  obtain ⟨ctlS, hctl⟩ : ∃ ctlS : List Step, (a = ρc ∧ ctlS = []) ∨
      (∃ v, a ≠ ρc ∧ Owns k.M a v ∧ ReaderOf k.M v ρc ∧ ctlS = [.xfer ⟨e, .pos⟩ v ρc]) := by
    by_cases h : a = ρc
    · exact ⟨[], Or.inl ⟨h, rfl⟩⟩
    · rcases hroute with h' | ⟨v, hv, hvr⟩
      · exact absurd h' h
      · exact ⟨_, Or.inr ⟨v, h, hv, hvr, rfl⟩⟩
  obtain ⟨dupS, svcS, hsvc⟩ : ∃ dupS svcS : List Step,
      (svc = false ∧ dupS = [] ∧ svcS = []) ∨
      (svc = true ∧ dupS = [.dup a c ⟨e, .pos⟩ f .pos] ∧
        ((areq = a ∧ svcS = []) ∨
         (∃ u, areq ≠ a ∧ Owns k.M a u ∧ ReaderOf k.M u areq ∧
            svcS = [.xfer ⟨f, .pos⟩ u areq]))) := by
    cases svc
    · exact ⟨[], [], Or.inl ⟨rfl, rfl, rfl⟩⟩
    · by_cases h : areq = a
      · exact ⟨_, [], Or.inr ⟨rfl, rfl, Or.inl ⟨h, rfl⟩⟩⟩
      · obtain ⟨u, hu, hur⟩ := hureq h
        exact ⟨_, _, Or.inr ⟨rfl, rfl, Or.inr ⟨u, h, hu, hur, rfl⟩⟩⟩
  let msg := K.msgSuccess rq (.event (k.nextRef .creation))
    (if svc then some (k.nextRef .service) else none)
  obtain ⟨W', hW'⟩ : ∃ W' : IO E C, (areq = a ∧ W' = r.W) ∨
      (∃ u, areq ≠ a ∧ Owns k.M a u ∧ ReaderOf k.M u areq ∧ W' = r.W ++ [(u, msg)]) := by
    by_cases h : areq = a
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · obtain ⟨u, hu, hur⟩ := hureq h
      exact ⟨_, Or.inr ⟨u, h, hu, hur, rfl⟩⟩
  -- Duplicate (service link), when `β ≠ none`
  have seg1 : LegalPath K.ℓ M3 dupS ∧
      (∀ q b, Owns k.M b q → Owns (applyPath M3 dupS) b q) ∧ (applyPath M3 dupS).2 = M3.2 ∧
      Owns (applyPath M3 dupS) a ⟨e, .pos⟩ ∧
      (svc = true → Owns (applyPath M3 dupS) a ⟨f, .pos⟩) := by
    rcases hsvc with ⟨hs, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact ⟨trivial, h3own, rfl, h3e, fun h => by rw [hs] at h; cases h⟩
    · obtain ⟨hpe, hpo⟩ := h3e
      obtain ⟨_, hco⟩ := h3c
      have hM4 : applyPath M3 [.dup a c ⟨e, .pos⟩ f .pos] = (M3.1.addChannel f a c, M3.2) := rfl
      refine ⟨⟨⟨hpe, ⟨hpo, hco, hac⟩, h3f⟩, trivial⟩, ?_, ?_, ?_, ?_⟩ <;> rw [hM4]
      · intro q b hq; exact owns_addChannel_old (h3own q b hq)
      · exact owns_addChannel_old ⟨hpe, hpo⟩
      · exact fun _ => owns_addChannel_pos h3f
  -- Transfer of the control endpoint to Root, unless the provider is Root
  have seg2 : ∀ N : RawState4 U E C,
      (∀ q b, Owns k.M b q → Owns N b q) → N.2 = M3.2 → Owns N a ⟨e, .pos⟩ →
      (svc = true → Owns N a ⟨f, .pos⟩) →
      LegalPath K.ℓ N ctlS ∧
      (∀ q b, Owns k.M b q → Owns (applyPath N ctlS) b q) ∧ (applyPath N ctlS).2 = M3.2 ∧
      (svc = true → Owns (applyPath N ctlS) a ⟨f, .pos⟩) := by
    intro N hN hN2 hNe hNf
    rcases hctl with ⟨-, rfl⟩ | ⟨v, hρa, hv, hvr, rfl⟩
    · exact ⟨trivial, hN, hN2, hNf⟩
    · obtain ⟨hpe, hpo⟩ := hNe
      obtain ⟨hq, hqo⟩ := hN v a hv
      obtain ⟨_, hqo'⟩ := hN v.dual ρc hvr
      have hM : applyPath N [.xfer ⟨e, .pos⟩ v ρc] = (N.1.reassign ⟨⟨e, .pos⟩, hpe⟩ ρc, N.2) :=
        apply_xfer (q := v) hpe
      refine ⟨⟨⟨hpe, hq, by rw [hpo]; exact ⟨hqo, hqo', hρa⟩⟩, trivial⟩, ?_, ?_, ?_⟩ <;> rw [hM]
      · intro q b hq'
        exact owns_reassign_other (hN q b hq') fun h => old_ne q b hq' e he (congrArg Ref.chan h)
      · exact hN2
      · intro hs
        exact owns_reassign_other (hNf hs) fun h => hfe (congrArg Ref.chan h)
  -- Transfer of the service endpoint to the requester, unless the requester is the provider
  have seg3 : ∀ N : RawState4 U E C,
      (∀ q b, Owns k.M b q → Owns N b q) → N.2 = M3.2 → (svc = true → Owns N a ⟨f, .pos⟩) →
      LegalPath K.ℓ N svcS ∧
      (∀ q b, Owns k.M b q → Owns (applyPath N svcS) b q) ∧ (applyPath N svcS).2 = M3.2 := by
    intro N hN hN2 hNf
    rcases hsvc with ⟨-, -, rfl⟩ | ⟨hs, -, ⟨-, rfl⟩ | ⟨u, hra, hu, hur, rfl⟩⟩
    · exact ⟨trivial, hN, hN2⟩
    · exact ⟨trivial, hN, hN2⟩
    · obtain ⟨hpf, hpo⟩ := hNf hs
      obtain ⟨hq, hqo⟩ := hN u a hu
      obtain ⟨_, hqo'⟩ := hN u.dual areq hur
      have hM : applyPath N [.xfer ⟨f, .pos⟩ u areq] =
          (N.1.reassign ⟨⟨f, .pos⟩, hpf⟩ areq, N.2) := apply_xfer (q := u) hpf
      refine ⟨⟨⟨hpf, hq, by rw [hpo]; exact ⟨hqo, hqo', Ne.symm hra⟩⟩, trivial⟩, ?_, ?_⟩ <;>
        rw [hM]
      · intro q b hq'
        exact owns_reassign_other (hN q b hq') fun h => old_ne q b hq' f hfL (congrArg Ref.chan h)
      · exact hN2
  -- the whole witness
  obtain ⟨w, hw⟩ : ∃ w : List Step, w =
      reads ++ [.comp a (K.enc d' + K.enc dc), .spawn a c (K.enc dc) e .pos] ++
        dupS ++ ctlS ++ svcS ++ [.comp a (K.enc d' + outSum W')] ++
        writesFrom (K.enc d') W' := ⟨_, rfl⟩
  refine ⟨w, ⟨[r.cre, info.requester, .event (k.nextRef .creation)], allocChans r.kind w, none⟩,
    ?_, ?_, ?_⟩
  · -- Realize
    unfold Realize
    rw [hk]
    exact ⟨info, s', v0, svc, nm, α, areq, ρc, c, e, .pos, reads, W', dupS, ctlS, svcS,
      hinfo, hop, hgrant.1, hareq, hρ, hR, hctl, hsvc.imp_right fun h => ⟨f, .pos, h⟩, hW', hw⟩
  · -- LegalPath
    rw [hw]
    simp only [List.append_assoc]
    refine legalPath_append hRL ?_
    rw [hM1]
    refine legalPath_append hCS ?_
    rw [hM3]
    obtain ⟨hL1, hN1, hN1', hN1e, hN1f⟩ := seg1
    refine legalPath_append hL1 ?_
    obtain ⟨hL2, hN2, hN2', hN2f⟩ := seg2 _ hN1 hN1' hN1e hN1f
    refine legalPath_append hL2 ?_
    obtain ⟨hL3, hN3, hN3'⟩ := seg3 _ hN2 hN2' hN2f
    refine legalPath_append hL3 ?_
    generalize applyPath (applyPath (applyPath M3 dupS) ctlS) svcS = N at hN3 hN3'
    refine ⟨⟨_, by rw [hN3']; exact h3look, hℓ _ _⟩, ?_⟩
    apply writes_path
    · intro x hx
      rcases hW' with ⟨-, rfl⟩ | ⟨u, -, hu, -, rfl⟩
      · exact hN3 _ _ (hW x hx)
      · rcases List.mem_append.mp hx with hx | hx
        · exact hN3 _ _ (hW x hx)
        · rw [List.mem_singleton.mp hx]; exact hN3 _ _ hu
    · show (N.2.insert a (K.enc d' + outSum W')).lookup a = _
      simp
  · -- RecOK
    unfold RecOK
    rw [hk]
    exact ⟨rfl, rfl, info, hinfo, rfl⟩

/-- K-B1 holds for every Kernel model. -/
theorem k_B1 [Infinite U] [Infinite E] (K : KM) : K_B1 K := by
  intro _ hℓ k rp a d _ hgen hadm hprov
  cases hk : (inst K k rp).kind with
  | prov rq g b0 =>
    obtain ⟨w, γ, hR, hL, hRec⟩ := prov_witness hℓ hgen hadm hk
    exact ⟨_, CommitOf.mk hgen hadm hR hL hRec⟩
  | _ => rw [hk] at hprov; exact hprov.elim

end Entelia.Kernel
