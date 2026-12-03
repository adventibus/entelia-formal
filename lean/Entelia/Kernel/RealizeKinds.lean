/-
  Entelia Kernel — realizability of the other kinds (K-B2, K-B3, K-B4)
  Source: `spec/kernel.md` K1.6, K4.4–K4.5, K5.0–K5.4, K8.2.

  For every Kernel model whose contracts hold and whose `ℓ` is total, every admissible proposal
  from a valid state has a legal witness of the prescribed shape and a record:
  - K-B2: publication, unpublication, endorsement, binding;
  - K-B3: ordinary execution, endpoint moves, closing, issuance, revocation;
  - K-B4: rejection and termination.

  Validity is used where the premises name an executor without giving its envelope or its
  control link: the reader of a request's `via` endpoint (ordinary execution) and the control
  links Root uses for binding. The injective encoding separates Root from the parties of a
  binding and the terminating executor from Root, as `M5` connections require distinct owners.
-/

import Entelia.Kernel.Realize

namespace Entelia.Kernel

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C Sid Auth Name : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

local notation "KSt" => KState U E C Sid Auth Name
local notation "KM" => KernelModel U E C Sid Auth Name
local notation "Kd" => Kind E Sid Auth Name C
local notation "Res" => Result E Sid Auth Name C
local notation "Env" => Envelope Sid Auth C
local notation "Step" => TStep U E C

/-! ## More step lemmas -/

section StepLemmas

variable {ℓ : C → C → Prop}

/-- Writes keep the channel set and every owner. -/
theorem writes_keep (base : C) : ∀ (W : IO E C) (M : RawState4 U E C),
    (applyPath M (writesFrom base W)).1.L = M.1.L ∧
    ∀ q b, Owns M b q → Owns (applyPath M (writesFrom base W)) b q
  | [], _ => ⟨rfl, fun _ _ h => h⟩
  | (p, v) :: rest, M => by
    have hk : (apply M (.write p (base + outSum rest) v)).1.L = M.1.L ∧
        ∀ q b, Owns M b q → Owns (apply M (.write p (base + outSum rest) v)) b q := by
      by_cases hp : p.chan ∈ M.1.L
      · rw [apply_write hp]; exact ⟨rfl, fun _ _ h => h⟩
      · have : apply M (.write p (base + outSum rest) v) = M := by
          simp only [apply, hp, ↓reduceDIte]
        rw [this]; exact ⟨rfl, fun _ _ h => h⟩
    obtain ⟨hL, hO⟩ := writes_keep base rest (apply M (.write p (base + outSum rest) v))
    exact ⟨hL.trans hk.1, fun q b h => hO q b (hk.2 q b h)⟩

theorem apply_read' {M : RawState4 U E C} {p : Ref E} {u v d : C} {b : U}
    (hp : p.chan ∈ M.1.L) (hb : M.1.o (Endpoint.dual (⟨p, hp⟩ : Endpoint M.1.L)) = b)
    (hd : M.2.lookup b = some d) :
    apply M (.read p u v) = (M.1.updatePayload ⟨p, hp⟩ u, M.2.insert b (d + v)) := by
  have hd' : M.2.lookup (M.1.o (Endpoint.dual (⟨p, hp⟩ : Endpoint M.1.L))) = some d := by
    rw [hb]; exact hd
  rw [apply_read hp hd', hb]

theorem owns_removeChannel {g : SharedState U E C} {m m' : FinMap U C} {e : E} {b : U}
    {q : Ref E} (h : Owns (g, m) b q) (hne : q.chan ≠ e) : Owns (g.removeChannel e, m') b q := by
  obtain ⟨hq, ho⟩ := h
  exact ⟨FinSet.mem_erase.mpr ⟨hne, hq⟩, ho⟩

theorem owns_flip_dual {M : RawState4 U E C} {b : U} {e : E} {σ : Sign}
    (h : Owns M b ⟨e, σ⟩) : Owns M b (Ref.dual ⟨e, σ.flip⟩) := by
  have : Ref.dual (⟨e, σ.flip⟩ : Ref E) = ⟨e, σ⟩ := by simp [Ref.dual]
  rw [this]; exact h

theorem owned_append {M : RawState4 U E C} {a : U} {W : IO E C} {p : Ref E} {v : C}
    (hW : ∀ x ∈ W, Owns M a x.1) (hp : Owns M a p) : ∀ x ∈ W ++ [(p, v)], Owns M a x.1 := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hW x hx
  · rw [List.mem_singleton.mp hx]; exact hp

/-- K1.6: reads of the selection, one computation, writes of `W`. The path keeps the channel set
    and every owner. -/
theorem plain_path (hℓ : ∀ x y, ℓ x y) {M : RawState4 U E C} {a : U} {V : IO E C}
    (W : IO E C) (base : C) (hnd : (V.map Prod.fst).Nodup) (ha : ∃ y, M.2.lookup a = some y)
    (hV : ∀ x ∈ V, Owns M a x.1 ∧ Present M x.1 x.2) (hW : ∀ x ∈ W, Owns M a x.1) :
    ∃ reads, ReadsFor V reads ∧
      LegalPath ℓ M (reads ++ [.comp a (base + outSum W)] ++ writesFrom base W) ∧
      (applyPath M (reads ++ [.comp a (base + outSum W)] ++ writesFrom base W)).1.L = M.1.L ∧
      ∀ q b, Owns M b q →
        Owns (applyPath M (reads ++ [.comp a (base + outSum W)] ++ writesFrom base W)) b q := by
  obtain ⟨reads, hR, hRL, hRLeq, hROwn, -, ⟨y, hy⟩⟩ := reads_path (ℓ := ℓ) V M hnd ha hV
  refine ⟨reads, hR, ?_, ?_, ?_⟩
  · refine legalPath_append (legalPath_append hRL ⟨⟨y, hy, hℓ _ _⟩, trivial⟩) ?_
    rw [applyPath_append]
    apply writes_path
    · intro x hx; exact hROwn _ _ (hW x hx)
    · show ((applyPath M reads).2.insert a _).lookup a = _
      simp
  · rw [applyPath_append, applyPath_append]
    exact (writes_keep _ _ _).1.trans hRLeq
  · intro q b h
    rw [applyPath_append, applyPath_append]
    exact (writes_keep _ _ _).2 q b (hROwn q b h)

/-- K5.3: drain both directions of `e`, compute, remove `e`, write the outputs. -/
theorem close_path (hℓ : ∀ x y, ℓ x y) {M : RawState4 U E C} {a : U} {e : E}
    {v₁ v₂ y base : C} {W : IO E C}
    (hpos : Owns M a ⟨e, .pos⟩) (hneg : Owns M a ⟨e, .neg⟩)
    (h₁ : Payload M ⟨e, .pos⟩ v₁) (h₂ : Payload M ⟨e, .neg⟩ v₂) (ha : M.2.lookup a = some y)
    (hW : ∀ x ∈ W, Owns M a x.1) (hWe : ∀ x ∈ W, x.1.chan ≠ e) :
    LegalPath ℓ M ([.read ⟨e, .pos⟩ 0 v₁, .read ⟨e, .neg⟩ 0 v₂,
      .comp a (base + outSum W), .redc e] ++ writesFrom base W) := by
  obtain ⟨g, m⟩ := M
  obtain ⟨hp, hPo⟩ := hpos
  obtain ⟨_, hNo⟩ := hneg
  obtain ⟨_, hPh⟩ := h₁
  obtain ⟨_, hNh⟩ := h₂
  let P : Endpoint g.L := ⟨⟨e, .pos⟩, hp⟩
  let N : Endpoint g.L := ⟨⟨e, .neg⟩, hp⟩
  have hNP : N ≠ P := fun h => by
    have := congrArg (fun z : Endpoint g.L => z.val.sign) h; cases this
  have hPN : P ≠ N := fun h => hNP h.symm
  have hd1 : m.lookup (g.o (Endpoint.dual P)) = some y := by
    rw [show g.o (Endpoint.dual P) = a from hNo]; exact ha
  let g1 := g.updatePayload P 0
  let m1 := m.insert a (y + v₁)
  have hM1 : apply (g, m) (.read ⟨e, .pos⟩ 0 v₁) = (g1, m1) :=
    apply_read' (M := (g, m)) (p := ⟨e, .pos⟩) hp hNo ha
  have hl1 : m1.lookup a = some (y + v₁) := by simp [m1]
  have hd2 : m1.lookup (g1.o (Endpoint.dual N)) = some (y + v₁) := by
    rw [show g1.o (Endpoint.dual N) = a from hPo]; exact hl1
  let g2 := g1.updatePayload N 0
  let m2 := m1.insert a (y + v₁ + v₂)
  have hM2 : apply (g1, m1) (.read ⟨e, .neg⟩ 0 v₂) = (g2, m2) :=
    apply_read' (M := (g1, m1)) (p := ⟨e, .neg⟩) hp hPo hl1
  show LegalPath ℓ (g, m) (.read ⟨e, .pos⟩ 0 v₁ :: .read ⟨e, .neg⟩ 0 v₂ ::
    .comp a (base + outSum W) :: .redc e :: writesFrom base W)
  refine ⟨⟨hp, by rw [CommMonoid.zero_add]; exact hPh, y, hd1⟩, ?_⟩
  rw [hM1]
  refine ⟨⟨hp, ?_, y + v₁, hd2⟩, ?_⟩
  · show (if N = P then (0 : C) else g.h N) = 0 + v₂
    simp only [hNP, ↓reduceIte, CommMonoid.zero_add]; exact hNh
  rw [hM2]
  refine ⟨⟨y + v₁ + v₂, by simp [m2], hℓ _ _⟩, ?_⟩
  refine ⟨⟨hp, hPo.trans hNo.symm, ?_, ?_⟩, ?_⟩
  · show (if P = N then (0 : C) else if P = P then 0 else g.h P) = 0
    simp only [hPN, ↓reduceIte]
  · show (if N = N then (0 : C) else g1.h N) = 0
    simp only [↓reduceIte]
  apply writes_path
  · intro x hx
    exact owns_removeChannel (m := m) (hW x hx) (hWe x hx)
  · show ((m2.insert a (base + outSum W))).lookup a = _
    simp

/-- K5.4: hand the last endpoint of `e` to Root, Root drains both directions and computes,
    `e` is removed, then the executor. -/
theorem term_path (hℓ : ∀ x y, ℓ x y) {M : RawState4 U E C} {a ρc : U} {e : E} {σ : Sign}
    {v₁ v₂ yρ x : C}
    (ho : Owns M a ⟨e, σ⟩) (hoρ : Owns M ρc ⟨e, σ.flip⟩) (hne : a ≠ ρc)
    (h₁ : Payload M ⟨e, .pos⟩ v₁) (h₂ : Payload M ⟨e, .neg⟩ v₂)
    (ha : a ∈ M.2.dom) (hρ : M.2.lookup ρc = some yρ)
    (honly : ∀ p, p ∈ M.1.ownedRefs a ↔ p = ⟨e, σ⟩) :
    LegalPath ℓ M [.xfer ⟨e, σ⟩ ⟨e, σ⟩ ρc, .read ⟨e, .pos⟩ 0 v₁, .read ⟨e, .neg⟩ 0 v₂,
      .comp ρc x, .redc e, .rede a] := by
  obtain ⟨g, m⟩ := M
  obtain ⟨hp, hSo⟩ := ho
  obtain ⟨_, hSo'⟩ := hoρ
  obtain ⟨_, hPh⟩ := h₁
  obtain ⟨_, hNh⟩ := h₂
  let S : Endpoint g.L := ⟨⟨e, σ⟩, hp⟩
  let P : Endpoint g.L := ⟨⟨e, .pos⟩, hp⟩
  let N : Endpoint g.L := ⟨⟨e, .neg⟩, hp⟩
  have hNP : N ≠ P := fun h => by
    have := congrArg (fun z : Endpoint g.L => z.val.sign) h; cases this
  have hPN : P ≠ N := fun h => hNP h.symm
  let g1 := g.reassign S ρc
  have hM1 : apply (g, m) (.xfer ⟨e, σ⟩ ⟨e, σ⟩ ρc) = (g1, m) := apply_xfer hp
  -- after the transfer Root owns both endpoints of `e`
  have hown : ∀ s : Sign, g1.o ⟨⟨e, s⟩, hp⟩ = ρc := by
    intro s
    show (if (⟨⟨e, s⟩, hp⟩ : Endpoint g.L) = S then ρc else g.o ⟨⟨e, s⟩, hp⟩) = ρc
    split
    · rfl
    · next hne' =>
      have : s = σ.flip := by
        cases s <;> cases σ <;> first | rfl | exact absurd rfl hne'
      subst this; exact hSo'
  have hd1 : m.lookup (g1.o (Endpoint.dual P)) = some yρ := by
    rw [show g1.o (Endpoint.dual P) = ρc from hown .neg]; exact hρ
  let g2 := g1.updatePayload P 0
  let m2 := m.insert ρc (yρ + v₁)
  have hM2 : apply (g1, m) (.read ⟨e, .pos⟩ 0 v₁) = (g2, m2) :=
    apply_read' (M := (g1, m)) (p := ⟨e, .pos⟩) hp (hown .neg) hρ
  have hl2 : m2.lookup ρc = some (yρ + v₁) := by simp [m2]
  have hd2 : m2.lookup (g2.o (Endpoint.dual N)) = some (yρ + v₁) := by
    rw [show g2.o (Endpoint.dual N) = ρc from hown .pos]; exact hl2
  let g3 := g2.updatePayload N 0
  let m3 := m2.insert ρc (yρ + v₁ + v₂)
  have hM3 : apply (g2, m2) (.read ⟨e, .neg⟩ 0 v₂) = (g3, m3) :=
    apply_read' (M := (g2, m2)) (p := ⟨e, .neg⟩) hp (hown .pos) hl2
  refine ⟨⟨hp, hp, rfl, hSo', by rw [show g.o S = a from hSo]; exact hne⟩, ?_⟩
  rw [hM1]
  refine ⟨⟨hp, by rw [CommMonoid.zero_add]; exact hPh, yρ, hd1⟩, ?_⟩
  rw [hM2]
  refine ⟨⟨hp, ?_, yρ + v₁, hd2⟩, ?_⟩
  · show (if N = P then (0 : C) else g.h N) = 0 + v₂
    simp only [hNP, ↓reduceIte, CommMonoid.zero_add]; exact hNh
  rw [hM3]
  refine ⟨⟨yρ + v₁ + v₂, by simp [m3], hℓ _ _⟩, ?_⟩
  refine ⟨⟨hp, (hown .pos).trans (hown .neg).symm, ?_, ?_⟩, ?_⟩
  · show (if P = N then (0 : C) else if P = P then 0 else g.h P) = 0
    simp only [hPN, ↓reduceIte]
  · show (if N = N then (0 : C) else g2.h N) = 0
    simp only [↓reduceIte]
  refine ⟨⟨?_, ?_⟩, trivial⟩
  · show a ∈ ((m3.insert ρc x)).dom
    obtain ⟨y, hy⟩ := FinMap.mem_dom_iff_exists.mp ha
    exact FinMap.mem_dom_iff_exists.mpr ⟨y, by simp only [m3, m2, FinMap.lookup_insert, hne, ↓reduceIte]; exact hy⟩
  · apply FinSet.ext
    intro p
    refine ⟨fun hpm => ?_, fun h => absurd h (FinSet.not_mem_empty _)⟩
    obtain ⟨hpL, hpo⟩ := SharedState.mem_ownedRefs_iff.mp hpm
    have hpe : p.chan ≠ e ∧ p.chan ∈ g.L := FinSet.mem_erase.mp hpL
    have hpS : (⟨p, hpe.2⟩ : Endpoint g.L) ≠ S :=
      fun h => hpe.1 (congrArg (fun z : Endpoint g.L => z.val.chan) h)
    have h' : (if (⟨p, hpe.2⟩ : Endpoint g.L) = S then ρc else g.o ⟨p, hpe.2⟩) = a := hpo
    simp only [hpS, ↓reduceIte] at h'
    have := (honly p).mp (SharedState.mem_ownedRefs_iff.mpr ⟨hpe.2, h'⟩)
    exact absurd (congrArg Ref.chan this) hpe.1

end StepLemmas

/-! ## Witnesses by kind -/

/-- An admissible result has a legal witness of its prescribed shape and a record. -/
def Witnessed (K : KM) (k : KSt) (r : Res) (a : U) (d : Env) : Prop :=
  ∃ w γ, Realize K k r a d w ∧ LegalPath K.ℓ k.M w ∧ RecOK K k r d w γ

/-- Realizability from witnesses: the commit rule then applies. -/
theorem realizable_of [Infinite U] [Infinite E] {K : KM} {P : Kd → Prop}
    (h : ModelContracts K → EllTotal K → ∀ k r a d, Valid K k → GenAdm K k r a d →
      AdmKind K k r a d → P r.kind → Witnessed K k r a d) :
    RealizableFor K P := by
  intro hc hℓ k rp a d hv hgen hadm hP
  obtain ⟨w, γ, hR, hL, hRec⟩ := h hc hℓ k _ a d hv hgen hadm hP
  exact ⟨_, CommitOf.mk hgen hadm hR hL hRec⟩

/-- With an injective encoding, executors with different creation references are different. -/
theorem ne_of_cre {K : KM} (hc : ModelContracts K) {M : RawState4 U E C} {a b : U} {da db : Env}
    (ha : EnvAt K M a da) (hb : EnvAt K M b db) (h : da.cre ≠ db.cre) : a ≠ b := by
  rintro rfl
  have : K.enc da = K.enc db := Option.some.inj (ha.symm.trans hb)
  exact h (congrArg Envelope.cre (hc this))

section Kinds

/-- The plain witness (reads, one computation, writes of `W'`) of an admissible result. -/
theorem plain_witness {K : KM} {k : KSt} {r : Res} {a : U} {d : Env}
    (hℓ : EllTotal K) (hgen : GenAdm K k r a d) (W' : IO E C)
    (hW' : ∀ x ∈ W', Owns k.M a x.1) : ∃ w, Plain K r a d W' w ∧ LegalPath K.ℓ k.M w := by
  obtain ⟨hEnv, -, hnd, hV, -, -, -, -⟩ := hgen
  obtain ⟨reads, hR, hL, -, -⟩ := plain_path hℓ W' (K.enc { d with b := r.b' }) hnd ⟨_, hEnv⟩ hV hW'
  exact ⟨_, ⟨reads, hR, rfl⟩, hL⟩

/-- Issuance, revocation, publication, unpublication, endorsement: the plain witness. -/
theorem plainKind_witness {K : KM} {k : KSt} {r : Res} {a : U} {d : Env}
    (hℓ : EllTotal K) (hgen : GenAdm K k r a d)
    (hreal : ∀ w, Plain K r a d r.W w → Realize K k r a d w)
    (hrec : ∀ w, ∃ γ, RecOK K k r d w γ) : Witnessed K k r a d := by
  obtain ⟨w, hP, hL⟩ := plain_witness hℓ hgen r.W hgen.2.2.2.2.1
  obtain ⟨γ, hγ⟩ := hrec w
  exact ⟨w, γ, hreal w hP, hL, hγ⟩

/-- K2.4: ordinary execution; a request sent through `via` is one more output. The recorded
    target is the creation reference of the reader of `via` (validity gives its envelope). -/
theorem ord_witness {K : KM} {k : KSt} {r : Res} {a : U} {d : Env}
    (hℓ : EllTotal K) (hv : Valid K k) (hgen : GenAdm K k r a d)
    (hadm : AdmKind K k r a d) {req} (hk : r.kind = .ord req) : Witnessed K k r a d := by
  have hW := hgen.2.2.2.2.1
  have hvia : ∀ decl, req = some decl → ∀ p, decl.via = some p → Owns k.M a p := by
    unfold AdmKind at hadm; rw [hk] at hadm; exact hadm.2
  match req, hk, hvia with
  | none, hk, _ =>
    obtain ⟨w, hP, hL⟩ := plain_witness hℓ hgen r.W hW
    refine ⟨w, ⟨[r.cre], allocChans r.kind w, none⟩, ?_, hL, ?_⟩
    · unfold Realize; rw [hk]; exact ⟨r.W, hP, rfl⟩
    · unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩
  | some ⟨none, op⟩, hk, _ =>
    obtain ⟨w, hP, hL⟩ := plain_witness hℓ hgen r.W hW
    refine ⟨w, ⟨[r.cre], allocChans r.kind w, some ⟨r.cre, r.cre, op⟩⟩, ?_, hL, ?_⟩
    · unfold Realize; rw [hk]; exact ⟨r.W, hP, rfl⟩
    · unfold RecOK; rw [hk]; exact ⟨rfl, ⟨r.cre, rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
  | some ⟨some p, op⟩, hk, hvia =>
    have hp := hvia _ rfl p rfl
    obtain ⟨w, hP, hL⟩ := plain_witness hℓ hgen
      (r.W ++ [(p, K.msgRequest (k.nextRef .request) op)]) (owned_append hW hp)
    obtain ⟨hpL, -⟩ := hp
    obtain ⟨db, hdb, -⟩ := hv.2.1 _ (hv.1 (Endpoint.dual ⟨p, hpL⟩))
    refine ⟨w, ⟨[r.cre], allocChans r.kind w, some ⟨r.cre, db.cre, op⟩⟩, ?_, hL, ?_⟩
    · unfold Realize; rw [hk]; exact ⟨_, hP, rfl⟩
    · unfold RecOK; rw [hk]
      exact ⟨rfl, ⟨db.cre, rfl, Or.inr ⟨p, _, rfl, ⟨hpL, rfl⟩, db, hdb, rfl⟩⟩, rfl⟩

/-- K5.1: rejection; the Reject message goes to the requester unless it is the target. -/
theorem rej_witness {K : KM} {k : KSt} {r : Res} {a : U} {d : Env}
    (hℓ : EllTotal K) (hgen : GenAdm K k r a d) (hadm : AdmKind K k r a d)
    {rq reason} (hk : r.kind = .rej rq reason) : Witnessed K k r a d := by
  have hW := hgen.2.2.2.2.1
  unfold AdmKind at hadm; rw [hk] at hadm
  obtain ⟨-, info, hinfo, -, hreq⟩ := hadm
  by_cases h : info.requester = r.cre
  · obtain ⟨w, hP, hL⟩ := plain_witness hℓ hgen r.W hW
    refine ⟨w, ⟨[r.cre], allocChans r.kind w, none⟩, ?_, hL, ?_⟩
    · unfold Realize; rw [hk]; exact ⟨info, r.W, hinfo, hP, Or.inl ⟨h, rfl⟩⟩
    · unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨areq, u, hareq, hu, hur⟩ := hreq h
    obtain ⟨w, hP, hL⟩ := plain_witness hℓ hgen _ (owned_append (v := K.msgReject rq reason) hW hu)
    refine ⟨w, ⟨[r.cre], allocChans r.kind w, none⟩, ?_, hL, ?_⟩
    · unfold Realize; rw [hk]; exact ⟨info, _, hinfo, hP, Or.inr ⟨areq, u, h, hareq, hu, hur, rfl⟩⟩
    · unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩

/-- K5.2: an endpoint move; the plain part, then one Duplicate or one Transfer to the reader. -/
theorem move_witness [Infinite E] {K : KM} {k : KSt} {r : Res} {a : U} {d : Env}
    (hℓ : EllTotal K) (hgen : GenAdm K k r a d)
    (hadm : AdmKind K k r a d) {cmd} (hk : r.kind = .move cmd) : Witnessed K k r a d := by
  obtain ⟨hEnv, -, hnd, hV, hW, -, -, -⟩ := hgen
  unfold AdmKind at hadm; rw [hk] at hadm
  obtain ⟨-, hcmd⟩ := hadm
  obtain ⟨reads, hR, hL, hLeq, hOwn⟩ :=
    plain_path hℓ r.W (K.enc { d with b := r.b' }) hnd ⟨_, hEnv⟩ hV hW
  obtain ⟨pre, hpre⟩ : ∃ pre : List Step, pre = reads ++
      [.comp a (K.enc { d with b := r.b' } + outSum r.W)] ++
      writesFrom (K.enc { d with b := r.b' }) r.W := ⟨_, rfl⟩
  rw [← hpre] at hL hLeq hOwn
  cases cmd with
  | dup q σ =>
    obtain ⟨-, hq, b, -, hab, hrd, -, -⟩ := hcmd
    obtain ⟨f, hf⟩ := FinSet.exists_fresh k.M.1.L
    obtain ⟨hqL, hqo⟩ := hOwn _ _ hq
    obtain ⟨_, hqo'⟩ := hOwn _ _ (readerOf_iff.mp hrd)
    have ht : LegalStep K.ℓ (applyPath k.M pre) (.dup a b q f σ) :=
      ⟨hqL, ⟨hqo, hqo', hab⟩, by rw [hLeq]; exact hf⟩
    refine ⟨pre ++ [.dup a b q f σ],
      ⟨[r.cre], allocChans r.kind (pre ++ [.dup a b q f σ]), none⟩, ?_, ?_, ?_⟩
    · unfold Realize; rw [hk]; exact ⟨reads, _, hR, ⟨b, f, hrd, rfl⟩, by rw [hpre]⟩
    · exact legalPath_append hL ⟨ht, trivial⟩
    · unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩
  | xfer p q =>
    obtain ⟨-, hp, hq, b, -, hab, hrd, -, -⟩ := hcmd
    obtain ⟨hpL, hpo⟩ := hOwn _ _ hp
    obtain ⟨hqL, hqo⟩ := hOwn _ _ hq
    obtain ⟨_, hqo'⟩ := hOwn _ _ (readerOf_iff.mp hrd)
    have ht : LegalStep K.ℓ (applyPath k.M pre) (.xfer p q b) :=
      ⟨hpL, hqL, by rw [hpo]; exact ⟨hqo, hqo', hab⟩⟩
    refine ⟨pre ++ [.xfer p q b],
      ⟨[r.cre], allocChans r.kind (pre ++ [.xfer p q b]), none⟩, ?_, ?_, ?_⟩
    · unfold Realize; rw [hk]; exact ⟨reads, _, hR, ⟨b, hrd, rfl⟩, by rw [hpre]⟩
    · exact legalPath_append hL ⟨ht, trivial⟩
    · unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩

/-- K5.3: closing a channel owned at both ends, drained exactly. -/
theorem close_witness {K : KM} {k : KSt} {r : Res} {a : U} {d : Env}
    (hℓ : EllTotal K) (hgen : GenAdm K k r a d) (hadm : AdmKind K k r a d)
    {e} (hk : r.kind = .close e) : Witnessed K k r a d := by
  obtain ⟨hEnv, -, -, -, hW, -, -, -⟩ := hgen
  unfold AdmKind at hadm; rw [hk] at hadm
  obtain ⟨-, -, hpos, hneg, ⟨v₁, v₂, hV, h₁, h₂⟩, hWe⟩ := hadm
  obtain ⟨w, hw⟩ : ∃ w : List Step, w = [.read ⟨e, .pos⟩ 0 v₁, .read ⟨e, .neg⟩ 0 v₂,
      .comp a (K.enc { d with b := r.b' } + outSum r.W), .redc e] ++
      writesFrom (K.enc { d with b := r.b' }) r.W := ⟨_, rfl⟩
  refine ⟨w, ⟨[r.cre], allocChans r.kind w, none⟩, ?_, ?_, ?_⟩
  · unfold Realize; rw [hk]; exact ⟨v₁, v₂, hV, hw⟩
  · rw [hw]; exact close_path hℓ hpos hneg h₁ h₂ hEnv hW hWe
  · unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩

/-- K5.4: termination; the executor hands its control endpoint to Root, which absorbs. -/
theorem term_witness {K : KM} {k : KSt} {r : Res} {a : U} {d : Env}
    (hc : ModelContracts K) (hℓ : EllTotal K) (hgen : GenAdm K k r a d)
    (hadm : AdmKind K k r a d) (hk : r.kind = .term) : Witnessed K k r a d := by
  obtain ⟨hEnv, hcre, -, -, -, -, -, -⟩ := hgen
  unfold AdmKind at hadm; rw [hk] at hadm
  obtain ⟨hnρ, -, -, -, -, e, σ, ρc, dρ, v₁, v₂, bρ, hctl, honly, hEnvρ, hρcre, hoρ, h₁, h₂,
    habs⟩ := hadm
  have ho : Owns k.M a ⟨e, σ⟩ := SharedState.mem_ownedRefs_iff.mp ((honly _).mpr rfl)
  have hne : a ≠ ρc := ne_of_cre hc hEnv hEnvρ (by rw [hcre, hρcre]; exact hnρ)
  obtain ⟨w, hw⟩ : ∃ w : List Step, w = [.xfer ⟨e, σ⟩ ⟨e, σ⟩ ρc, .read ⟨e, .pos⟩ 0 v₁,
      .read ⟨e, .neg⟩ 0 v₂, .comp ρc (K.enc { dρ with b := bρ }), .redc e, .rede a] := ⟨_, rfl⟩
  refine ⟨w, ⟨[r.cre, .rho], allocChans r.kind w, none⟩, ?_, ?_, ?_⟩
  · unfold Realize; rw [hk]
    exact ⟨ρc, dρ, bρ, e, σ, v₁, v₂, hEnvρ, hρcre, hctl, ho, h₁, h₂, habs, hw⟩
  · rw [hw]; exact term_path hℓ ho hoρ hne h₁ h₂ (FinMap.mem_dom_iff_exists.mpr ⟨_, hEnv⟩) hEnvρ honly
  · unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩

/-- K4.5: binding. Validity gives the control links of both parties, with Root's ends at the
    initiator; the injective encoding separates Root from the parties. -/
theorem bind_witness [Infinite E] {K : KM} {k : KSt} {r : Res} {a : U} {d : Env}
    (hc : ModelContracts K) (hℓ : EllTotal K) (hv : Valid K k)
    (hgen : GenAdm K k r a d) (hadm : AdmKind K k r a d) {rq} (hk : r.kind = .bind rq) :
    Witnessed K k r a d := by
  obtain ⟨hEnv, hcre, hnd, hV, hW, -, -, -⟩ := hgen
  unfold AdmKind at hadm; rw [hk] at hadm
  obtain ⟨hrho, -, -, info, n, reg, creb, areq, bb, db, hinfo, -, hop, hreg, hqρ, hqω, hbρ, hbω,
    ⟨dq, hdq, hdqcre⟩, hdb, hdbcre, -, -, -⟩ := hadm
  -- Root is the initiator
  have root_eq : ∀ ρ, Live K k.M .rho ρ → ρ = a := fun ρ ⟨dρ', h1, h2⟩ =>
    hv.2.2.1.1 ρ a dρ' d h1 hEnv (h2.trans (hcre.trans hrho).symm)
  obtain ⟨ea, σ₁, ρ₁, hcta, hρ₁, hoa, hoa'⟩ := hv.2.2.2.2.2.1 areq dq hdq
    (by rw [hdqcre]; exact hqω) (by rw [hdqcre]; exact hqρ)
  obtain ⟨eb, σ₂, ρ₂, hctb, hρ₂, hob, hob'⟩ := hv.2.2.2.2.2.1 bb db hdb
    (by rw [hdbcre]; exact hbω) (by rw [hdbcre]; exact hbρ)
  rw [root_eq ρ₁ hρ₁] at hoa'
  rw [root_eq ρ₂ hρ₂] at hob'
  rw [hdqcre] at hcta
  rw [hdbcre] at hctb
  have haq : a ≠ areq :=
    ne_of_cre hc hEnv hdq (by rw [hcre, hrho, hdqcre]; exact Ne.symm hqρ)
  have hab : a ≠ bb :=
    ne_of_cre hc hEnv hdb (by rw [hcre, hrho, hdbcre]; exact Ne.symm hbρ)
  obtain ⟨f, hf⟩ := FinSet.exists_fresh k.M.1.L
  -- outputs: the caller's request results plus the two Bound messages
  let W' : IO E C := r.W ++ [(⟨ea, σ₁.flip⟩, K.msgBound rq (k.nextRef .bind) none),
    (⟨eb, σ₂.flip⟩, K.msgBound rq (k.nextRef .bind) (some info.requester))]
  have hW' : ∀ x ∈ W', Owns k.M a x.1 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hW x hx
    · rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact hoa'
      · rw [List.mem_singleton.mp hx]; exact hob'
  let d' : Env := { d with b := r.b' }
  obtain ⟨reads, hR, hRL, hRLeq, hROwn, -, ⟨y, hy⟩⟩ :=
    reads_path (ℓ := K.ℓ) r.V k.M hnd ⟨_, hEnv⟩ hV
  generalize hM1 : applyPath k.M reads = M1 at hRLeq hROwn hy
  have hfM1 : f ∉ M1.1.L := by rw [hRLeq]; exact hf
  let M3 : RawState4 U E C := (M1.1.addChannel f a bb, M1.2.insert a (K.enc d' + outSum W'))
  have hM3 : applyPath M1 [.comp a (K.enc d' + outSum W'), .dup a bb ⟨eb, σ₂.flip⟩ f .pos] = M3 :=
    rfl
  -- Duplicate along Root's end of the server's control link, Transfer along the client's
  obtain ⟨hqb, hqbo⟩ := hROwn _ _ hob'
  obtain ⟨_, hqbo'⟩ := hROwn _ _ (owns_flip_dual hob)
  have h3f : Owns M3 a ⟨f, .pos⟩ := owns_addChannel_pos hfM1
  obtain ⟨hfL, hfo⟩ := h3f
  obtain ⟨hqa, hqao⟩ : Owns M3 a ⟨ea, σ₁.flip⟩ := owns_addChannel_old (hROwn _ _ hoa')
  obtain ⟨_, hqao'⟩ : Owns M3 areq (Ref.dual ⟨ea, σ₁.flip⟩) :=
    owns_addChannel_old (hROwn _ _ (owns_flip_dual hoa))
  let M4 : RawState4 U E C := (M3.1.reassign ⟨⟨f, .pos⟩, hfL⟩ areq, M3.2)
  have hM4 : apply M3 (.xfer ⟨f, .pos⟩ ⟨ea, σ₁.flip⟩ areq) = M4 := apply_xfer hfL
  have hseg : LegalPath K.ℓ M1 [.comp a (K.enc d' + outSum W'), .dup a bb ⟨eb, σ₂.flip⟩ f .pos,
      .xfer ⟨f, .pos⟩ ⟨ea, σ₁.flip⟩ areq] :=
    ⟨⟨y, hy, hℓ _ _⟩, ⟨hqb, ⟨hqbo, hqbo', hab⟩, hfM1⟩,
      ⟨hfL, hqa, by
        show Connected M3.1 (M3.1.o ⟨⟨f, .pos⟩, hfL⟩) ⟨⟨ea, σ₁.flip⟩, hqa⟩ areq
        rw [hfo]; exact ⟨hqao, hqao', haq⟩⟩, trivial⟩
  have hfinal : applyPath M1 [.comp a (K.enc d' + outSum W'), .dup a bb ⟨eb, σ₂.flip⟩ f .pos,
      .xfer ⟨f, .pos⟩ ⟨ea, σ₁.flip⟩ areq] = M4 := hM4
  refine ⟨reads ++ [.comp a (K.enc d' + outSum W'), .dup a bb ⟨eb, σ₂.flip⟩ f .pos,
      .xfer ⟨f, .pos⟩ ⟨ea, σ₁.flip⟩ areq] ++ writesFrom (K.enc d') W',
    ⟨[r.cre, info.requester, creb], allocChans r.kind (reads ++
      [.comp a (K.enc d' + outSum W'), .dup a bb ⟨eb, σ₂.flip⟩ f .pos,
        .xfer ⟨f, .pos⟩ ⟨ea, σ₁.flip⟩ areq] ++ writesFrom (K.enc d') W'), none⟩, ?_, ?_, ?_⟩
  · unfold Realize; rw [hk]
    exact ⟨info, n, reg, creb, areq, bb, ea, eb, σ₁.flip, σ₂.flip, f, .pos, reads, W', hinfo, hop,
      hreg, ⟨dq, hdq, hdqcre⟩, ⟨db, hdb, hdbcre⟩, hcta, hctb, hoa', hob', rfl, hR, rfl⟩
  · refine legalPath_append (legalPath_append hRL (hM1 ▸ hseg)) ?_
    rw [applyPath_append, hM1, hfinal]
    apply writes_path
    · intro x hx
      have hx0 := hW' x hx
      refine owns_reassign_other (m := M3.2) (owns_addChannel_old (m' := M3.2) (hROwn _ _ hx0)) ?_
      intro h
      exact hf (by have := hx0.mem; rw [h] at this; exact this)
    · show (M1.2.insert a (K.enc d' + outSum W')).lookup a = _
      simp
  · unfold RecOK; rw [hk]; exact ⟨rfl, rfl, info, n, reg, creb, hinfo, hop, hreg, rfl⟩

end Kinds

/-! ## K-B2, K-B3, K-B4 -/

/-- K-B2 holds for every Kernel model. -/
theorem k_B2 [Infinite U] [Infinite E] (K : KM) : K_B2 K := by
  refine realizable_of fun hc hℓ k r a d hv hgen hadm hP => ?_
  cases hk : r.kind with
  | publish rq | unpublish rq | endorse rq =>
    exact plainKind_witness hℓ hgen (fun w h => by unfold Realize; rw [hk]; exact h)
      fun w => ⟨⟨[r.cre], allocChans r.kind w, none⟩, by unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩⟩
  | bind rq => exact bind_witness hc hℓ hv hgen hadm hk
  | _ => rw [hk] at hP; exact hP.elim

/-- K-B3 holds for every Kernel model. -/
theorem k_B3 [Infinite U] [Infinite E] (K : KM) : K_B3 K := by
  refine realizable_of fun _ hℓ k r a d hv hgen hadm hP => ?_
  cases hk : r.kind with
  | ord req => exact ord_witness hℓ hv hgen hadm hk
  | move cmd => exact move_witness hℓ hgen hadm hk
  | close e => exact close_witness hℓ hgen hadm hk
  | issue subj α =>
    cases subj with
    | request rq s' =>
      exact plainKind_witness hℓ hgen (fun w h => by unfold Realize; rw [hk]; exact h)
        fun w => ⟨⟨[r.cre], allocChans r.kind w, none⟩,
          by unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩⟩
    | holder cre =>
      exact plainKind_witness hℓ hgen (fun w h => by unfold Realize; rw [hk]; exact h)
        fun w => ⟨⟨[r.cre, cre], allocChans r.kind w, none⟩,
          by unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩⟩
  | revoke g =>
    exact plainKind_witness hℓ hgen (fun w h => by unfold Realize; rw [hk]; exact h)
      fun w => ⟨⟨[r.cre], allocChans r.kind w, none⟩, by unfold RecOK; rw [hk]; exact ⟨rfl, rfl, rfl⟩⟩
  | _ => rw [hk] at hP; exact hP.elim

/-- K-B4 holds for every Kernel model. -/
theorem k_B4 [Infinite U] [Infinite E] (K : KM) : K_B4 K := by
  refine realizable_of fun hc hℓ k r a d _ hgen hadm hP => ?_
  cases hk : r.kind with
  | rej rq reason => exact rej_witness hℓ hgen hadm hk
  | term => exact term_witness hc hℓ hgen hadm hk
  | _ => rw [hk] at hP; exact hP.elim

end Entelia.Kernel
