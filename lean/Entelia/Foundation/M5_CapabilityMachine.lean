/-
  Entelia Machine Foundation — §5 Capability Channel Machine (M5)
  Source: `spec/foundations.md` §5 (Definitions 5.1–5.3, 5.7; Rules 5.4–5.6;
          Theorems 5.8–5.12; Corollaries 5.13–5.14).

  Sections:
  1. Specification: State5 (`D₅ = D₄`), LocalView, Connected (`a ~_q b`), RawStep5, Step5
  2. Validity & Refinement: Raw-state validity preservation & Theorem 5.8 (`M5 ≼_{id} M4`)
  3. Characteristic Structural Guarantees (Exported Safety API for EM):
     - Linear Ownership (Theorem 5.9)
     - Private Isolation & Directional Access (Theorem 5.10)
     - Local-View Sufficiency (`View_M(a) = View_N(b) ⟹ identical local enabledness`)
     - Structural Locality (Theorem 5.11)
     - Disjoint-Configuration Component Isolation (`A ⊥ B ∧ A + B →₅ N`, Theorem 5.12)
  4. Derived Operations & Additional Corollaries:
     - Multi-step disjoint decomposition (`A + B →₅* N`)
     - Derived Connection via Duplication + Transfer (Corollary 5.13)
     - Empty Configuration Terminality (Corollary 5.14)
-/

import Entelia.Foundation.M4_ChannelMachine

namespace Entelia.Foundation

/-! ## Helper Extensionality & Oriented Channel Allocation -/

namespace SharedState

theorem ext {g₁ g₂ : SharedState U E C}
    (hL : g₁.L = g₂.L)
    (ho : ∀ (p : Ref E) (h₁ : p.chan ∈ g₁.L) (h₂ : p.chan ∈ g₂.L),
      g₁.o ⟨p, h₁⟩ = g₂.o ⟨p, h₂⟩)
    (hh : ∀ (p : Ref E) (h₁ : p.chan ∈ g₁.L) (h₂ : p.chan ∈ g₂.L),
      g₁.h ⟨p, h₁⟩ = g₁.h ⟨p, h₁⟩ → g₁.h ⟨p, h₁⟩ = g₂.h ⟨p, h₂⟩) :
    g₁ = g₂ := by
  cases g₁ with | mk L₁ o₁ h₁ =>
  cases g₂ with | mk L₂ o₂ h₂ =>
  dsimp at hL ho hh
  subst hL
  congr 1
  · funext ⟨p, hp⟩; exact ho p hp hp
  · funext ⟨p, hp⟩; exact hh p hp hp rfl

theorem ext' {g₁ g₂ : SharedState U E C}
    (hL : g₁.L = g₂.L)
    (ho : ∀ (p : Ref E) (h₁ : p.chan ∈ g₁.L) (h₂ : p.chan ∈ g₂.L),
      g₁.o ⟨p, h₁⟩ = g₂.o ⟨p, h₂⟩)
    (hh : ∀ (p : Ref E) (h₁ : p.chan ∈ g₁.L) (h₂ : p.chan ∈ g₂.L),
      g₁.h ⟨p, h₁⟩ = g₂.h ⟨p, h₂⟩) :
    g₁ = g₂ :=
  ext hL ho (fun p h₁ h₂ _ => hh p h₁ h₂)

/-- Allocate fresh channel `e` between `a` and `b`, oriented by `orient`
    (`.pos`: `o(e⁺) = a, o(e⁻) = b`; `.neg`: `o(e⁺) = b, o(e⁻) = a`). -/
def addChannelOrient [DecidableEq E] [Zero C]
    (g : SharedState U E C) (orient : Sign) (e : E) (a b : U) : SharedState U E C :=
  match orient with
  | .pos => g.addChannel e a b
  | .neg => g.addChannel e b a

end SharedState

/-! ## 1. Specification -/

/-- Definition 5.1 (State): `D₅ = D₄`. -/
abbrev State5 (U : Type u) (E : Type v) (C : Type w) := State4 U E C

/-- Definition 5.2 (Local view): configuration- and coordinate-independent value representation
    of an executor's accessible state `(d_a, O_a, (h(p̄))_{p ∈ O_a})`. -/
structure LocalView (E : Type v) (C : Type w) where
  priv     : C
  owned    : FinSet (Ref E)
  incoming : FinMap (Ref E) C

/-- Incoming channel payloads `(h(p̄))_{p ∈ O_a}` indexed by owned references `p ∈ O_a`. -/
def incomingRefs [DecidableEq U] (g : SharedState U E C) (a : U) : FinMap (Ref E) C where
  lookup p :=
    if hp : p.chan ∈ g.L then
      if g.o ⟨p, hp⟩ = a then some (g.h ⟨p.dual, hp⟩) else none
    else none
  finite := by
    rcases (g.ownedRefs a).finite with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    intro p hp
    apply hl p
    change p ∈ g.ownedRefs a
    rw [SharedState.mem_ownedRefs_iff]
    by_cases hL : p.chan ∈ g.L
    · by_cases hoa : g.o ⟨p, hL⟩ = a
      · exact ⟨hL, hoa⟩
      · simp [hL, hoa] at hp
    · simp [hL] at hp

/-- Definition 5.2 (`View_M(a)`): returns `some (d_a, O_a, (h(p̄))_{p ∈ O_a})` if `a ∈ dom(Γ)`. -/
def viewOf [DecidableEq U] (s : State5 U E C) (a : U) : Option (LocalView E C) :=
  match s.val.2.lookup a with
  | some da => some ⟨da, s.val.1.ownedRefs a, incomingRefs s.val.1 a⟩
  | none    => none

/-- Definition 5.3 (Connection): `a ~_q b ⟺ o(q) = a ∧ o(q̄) = b ∧ a ≠ b`. -/
def Connected (g : SharedState U E C) (a : U) (q : Endpoint g.L) (b : U) : Prop :=
  g.o q = a ∧ g.o (Endpoint.dual q) = b ∧ a ≠ b

/-- Transition rules of `M5` on raw states (§5.2):
    Inherits data rules (4.8–4.10) and reduction rules (4.14–4.15), replacing unrestricted
    allocation/creation/reassignment (4.11–4.13) with local capability rules 5.4–5.6.
    No separate action grammar or interpreter is introduced. -/
inductive RawStep5 {U : Type u} {E : Type v} {C : Type w}
    [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) : RawState4 U E C → RawState4 U E C → Prop where
  /-- Inherited Rule 4.8 (Private computation). -/
  | privComp {g : SharedState U E C} {m : FinMap U C} {a : U} {d d' : C} :
      m.lookup a = some d →
      ℓ d d' →
      RawStep5 ℓ (g, m) (g, m.insert a d')
  /-- Inherited Rule 4.9 (Write). -/
  | write {g : SharedState U E C} {m : FinMap U C}
      {p : Endpoint g.L} {a : U} {d v : C} :
      g.o p = a →
      m.lookup a = some (d + v) →
      RawStep5 ℓ (g, m) (g.updatePayload p (g.h p + v), m.insert a d)
  /-- Inherited Rule 4.10 (Read). -/
  | read {g : SharedState U E C} {m : FinMap U C}
      {p : Endpoint g.L} {b : U} {u v d : C} :
      g.o (Endpoint.dual p) = b →
      g.h p = u + v →
      m.lookup b = some d →
      RawStep5 ℓ (g, m) (g.updatePayload p u, m.insert b (d + v))
  /-- Inherited Rule 4.14 (Empty channel reduction). -/
  | chanReduce {g : SharedState U E C} {m : FinMap U C} {e : E} (he : e ∈ g.L) :
      g.o ⟨⟨e, .pos⟩, he⟩ = g.o ⟨⟨e, .neg⟩, he⟩ →
      g.h ⟨⟨e, .pos⟩, he⟩ = 0 →
      g.h ⟨⟨e, .neg⟩, he⟩ = 0 →
      RawStep5 ℓ (g, m) (g.removeChannel e, m)
  /-- Inherited Rule 4.15 (Executor reduction). -/
  | execReduce {g : SharedState U E C} {m : FinMap U C} {a : U} :
      a ∈ m.dom →
      g.ownedRefs a = ∅ →
      RawStep5 ℓ (g, m) (g, m.erase a)
  /-- Rule 5.4 (Spawn): `a[d + v] →₅ a[d + v] + b[v] + e_{ab}[0_C, 0_C]` (`b, e` fresh;
      `orient` allows consistent sign exchange between `(a, b)` and `(b, a)`). -/
  | spawn {g : SharedState U E C} {m : FinMap U C}
      {a b : U} {d v : C} {e : E} (orient : Sign) :
      m.lookup a = some (d + v) →
      b ∉ m.dom →
      e ∉ g.L →
      RawStep5 ℓ (g, m) (g.addChannelOrient orient e a b, m.insert b v)
  /-- Rule 5.5 (Duplication): if `o(q) = a` and `b = o(q̄)` (possibly `b = a`), allocate fresh
      `f` between `a` and `b` with `0_C` payloads (`orient` allows orientation by `q` or
      standard sign). -/
  | duplicate {g : SharedState U E C} {m : FinMap U C}
      {a b : U} {q : Endpoint g.L} {f : E} (orient : Sign) :
      g.o q = a →
      g.o (Endpoint.dual q) = b →
      f ∉ g.L →
      RawStep5 ℓ (g, m) (g.addChannelOrient orient f a b, m)
  /-- Rule 5.6 (Endpoint transfer): if `o(p) = o(q) = a` and `b = o(q̄)` (allowing `p = q`
      and `b = a`), reassign `o' = o[p ↦ b]`. -/
  | transfer {g : SharedState U E C} {m : FinMap U C}
      {a b : U} {p q : Endpoint g.L} :
      g.o p = a →
      g.o q = a →
      g.o (Endpoint.dual q) = b →
      RawStep5 ℓ (g, m) (g.reassign p b, m)

/-- Definition 5.7 (Transition): `→₅` on valid capability states `D₅ = D₄`. -/
def Step5 [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) (s t : State5 U E C) : Prop :=
  RawStep5 ℓ s.val t.val

/-- M5 packaged as a `StateMachine` on `D₅`. -/
def machine5 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) : StateMachine (State5 U E C) where
  δ := Step5 ℓ

/-! ## 2. Validity Preservation & Refinement (`M5 ≼ M4`, Theorem 5.8) -/

/-- Theorem 5.8 (Raw inclusion on valid states): every `M5` step from a valid state is a single
    `M4` step (`→₅ ⊆ →₄`). -/
theorem rawStep5_to_rawStep4 [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} {s t : RawState4 U E C}
    (hValid : Valid4 s) (hStep : RawStep5 ℓ s t) : RawStep4 ℓ s t := by
  cases hStep with
  | privComp ha hℓ => exact .privComp ha hℓ
  | write ho ha => exact .write ho ha
  | read ho hh hb => exact .read ho hh hb
  | chanReduce he ho hp hn => exact .chanReduce he ho hp hn
  | execReduce ha hempty => exact .execReduce ha hempty
  | @spawn g m a b d v e orient ha hb he =>
    have haDom : a ∈ m.dom := FinMap.mem_dom_iff_exists.mpr ⟨d + v, ha⟩
    have hDisj : FinSet.Disjoint (FinSet.single e) g.L := by
      intro x hx
      rw [FinSet.mem_single] at hx
      subst hx
      exact he
    cases orient
    · dsimp [SharedState.addChannelOrient]
      rw [SharedState.addChannel_eq_addChannels]
      refine RawStep4.alloc hb hDisj ?_
      intro _ _
      exact Or.inr ⟨rfl, haDom⟩
    · dsimp [SharedState.addChannelOrient]
      rw [SharedState.addChannel_eq_addChannels]
      refine RawStep4.alloc hb hDisj ?_
      intro _ _
      exact Or.inl ⟨rfl, haDom⟩
  | @duplicate g m a b q f orient hoq hoqd hf =>
    have haDom : a ∈ m.dom := hoq ▸ hValid q
    have hbDom : b ∈ m.dom := hoqd ▸ hValid (Endpoint.dual q)
    cases orient
    · exact RawStep4.chanCreate haDom hbDom hf
    · exact RawStep4.chanCreate hbDom haDom hf
  | @transfer g m a b p q _ _ hoqd =>
    have hbDom : b ∈ m.dom := hoqd ▸ hValid (Endpoint.dual q)
    exact RawStep4.reassign hbDom

/-- Theorem (Raw-State Validity Preservation for `M5`):
    `Valid4(s) ∧ RawStep5 ℓ s t ⟹ Valid4(t)`. -/
theorem step5_preserves_valid [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} {s t : RawState4 U E C}
    (hValid : Valid4 s) (hStep : RawStep5 ℓ s t) : Valid4 t :=
  step4_preserves_valid hValid (rawStep5_to_rawStep4 hValid hStep)

/-- Theorem 5.8 (Channel refinement — Inclusion): `→₅ ⊆ →₄` on `D₅ = D₄`. -/
theorem step5_sub_step4 [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} {s t : State5 U E C}
    (h : Step5 ℓ s t) : Step4 ℓ s t :=
  rawStep5_to_rawStep4 s.property h

/-- Theorem 5.8 (Channel refinement): `M5 ≼_{id} M4`. -/
theorem m5_refines_m4 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) :
    Refines (machine5 U E ℓ) (machine4 U E ℓ) id where
  injective _ _ h := h
  sim h := step5_sub_step4 h

/-! ## 3. Characteristic Structural Guarantees -/

/-! ### 3.A Linear Ownership (Theorem 5.9) -/

/-- Theorem 5.9 (Linear Ownership):
    Every live reference in `M5` has at most one owner (`Own(a, p) ∧ Own(b, p) ⟹ a = b`),
    every live endpoint's owner is a live occurrence in `dom(Γ)`, and every live channel has
    two distinct directional coordinates `{e⁺, e⁻}`. -/
theorem m5_linear_ownership {s : State5 U E C} {a b : U} {p : Ref E}
    (ha : Own4 s.val a p) (hb : Own4 s.val b p) : a = b :=
  m4_linear_ownership ha hb

theorem m5_paired_endpoints (s : State5 U E C) {e : E} (he : e ∈ (State4.g s).L) :
    (⟨e, .pos⟩ : Ref E) ≠ ⟨e, .neg⟩ ∧
    (∃ a ∈ (State4.priv s).dom, Own4 s.val a ⟨e, .pos⟩) ∧
    (∃ b ∈ (State4.priv s).dom, Own4 s.val b ⟨e, .neg⟩) :=
  m4_paired_channel_endpoints s he

/-! ### 3.B Private Isolation & Directional Access (Theorem 5.10) -/

/-- Theorem 5.10 (Private Isolation):
    Every `M5` transition modifies the private payload of at most one existing occurrence:
    for any step `s →₅ t`, there is either no modified existing occurrence, or a single existing
    occurrence `a ∈ dom(Γ_s)` such that every other existing `c ∈ dom(Γ_s)` (`c ≠ a`) satisfies
    `Γ_t(c) = Γ_s(c)`. Data never jump directly between distinct private coordinates. -/
theorem m5_private_isolation [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} {s t : State5 U E C} (hStep : Step5 ℓ s t) :
    (∀ c ∈ s.val.2.dom, t.val.2.lookup c = s.val.2.lookup c) ∨
    (∃ a ∈ s.val.2.dom, ∀ c ∈ s.val.2.dom, c ≠ a → t.val.2.lookup c = s.val.2.lookup c) := by
  rcases s with ⟨⟨g, m⟩, _⟩
  rcases t with ⟨⟨g', m'⟩, _⟩
  change RawStep5 ℓ (g, m) (g', m') at hStep
  cases hStep with
  | @privComp _ _ a d _ ha _ =>
    refine Or.inr ⟨a, FinMap.mem_dom_iff_exists.mpr ⟨d, ha⟩, ?_⟩
    intro c _ hca; simp [hca]
  | @write _ _ _ a d v _ ha =>
    refine Or.inr ⟨a, FinMap.mem_dom_iff_exists.mpr ⟨d + v, ha⟩, ?_⟩
    intro c _ hca; simp [hca]
  | @read _ _ _ b _ _ d _ _ hb =>
    refine Or.inr ⟨b, FinMap.mem_dom_iff_exists.mpr ⟨d, hb⟩, ?_⟩
    intro c _ hcb; simp [hcb]
  | chanReduce _ _ _ _ =>
    exact Or.inl (fun _ _ => rfl)
  | @execReduce _ _ a ha _ =>
    refine Or.inr ⟨a, ha, ?_⟩
    intro c _ hca; simp [hca]
  | @spawn _ _ _ b _ _ _ _ _ hb _ =>
    refine Or.inl ?_
    intro c hc
    have hcb : c ≠ b := fun heq => hb (heq ▸ hc)
    simp [hcb]
  | duplicate _ _ _ =>
    exact Or.inl (fun _ _ => rfl)
  | transfer _ _ =>
    exact Or.inl (fun _ _ => rfl)

/-! ### 3.C Local-View Sufficiency (Definition 5.2) -/

/-- Local operation descriptor at a single occurrence in `M5`.
    Global neighbor coordinates and fresh names are resolved by the machine, not supplied as
    foreign coordinates in the local descriptor. -/
inductive LocalOp (E : Type v) (C : Type w) where
  | privComp   (d' : C)
  | write      (p : Ref E) (d v : C)
  | read       (cap : Ref E) (u v : C)
  | spawn      (d v : C) (orient : Sign)
  | duplicate  (q : Ref E) (orient : Sign)
  | transfer   (p q : Ref E)
  | execReduce

/-- Enabledness of a local operation `op` at occurrence `a` in valid state `s : State5`. -/
def LocalOpEnabled [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) (s : State5 U E C) (a : U) : LocalOp E C → Prop
  | .privComp d' =>
      ∃ d, s.val.2.lookup a = some d ∧ ℓ d d' ∧
        RawStep5 ℓ s.val (s.val.1, s.val.2.insert a d')
  | .write p d v =>
      ∃ hp : p.chan ∈ s.val.1.L,
        s.val.1.o ⟨p, hp⟩ = a ∧ s.val.2.lookup a = some (d + v) ∧
        RawStep5 ℓ s.val
          (s.val.1.updatePayload ⟨p, hp⟩ (s.val.1.h ⟨p, hp⟩ + v), s.val.2.insert a d)
  | .read cap u v =>
      ∃ (hcap : cap.chan ∈ s.val.1.L) (d : C),
        s.val.1.o ⟨cap, hcap⟩ = a ∧
        s.val.1.h ⟨cap.dual, hcap⟩ = u + v ∧
        s.val.2.lookup a = some d ∧
        RawStep5 ℓ s.val
          (s.val.1.updatePayload ⟨cap.dual, hcap⟩ u, s.val.2.insert a (d + v))
  | .spawn d v orient =>
      ∃ (b : U) (e : E),
        s.val.2.lookup a = some (d + v) ∧ b ∉ s.val.2.dom ∧ e ∉ s.val.1.L ∧
        RawStep5 ℓ s.val (s.val.1.addChannelOrient orient e a b, s.val.2.insert b v)
  | .duplicate q orient =>
      ∃ (hq : q.chan ∈ s.val.1.L) (f : E),
        s.val.1.o ⟨q, hq⟩ = a ∧ f ∉ s.val.1.L ∧
        RawStep5 ℓ s.val
          (s.val.1.addChannelOrient orient f a (s.val.1.o (Endpoint.dual ⟨q, hq⟩)), s.val.2)
  | .transfer p q =>
      ∃ (hp : p.chan ∈ s.val.1.L) (hq : q.chan ∈ s.val.1.L),
        s.val.1.o ⟨p, hp⟩ = a ∧ s.val.1.o ⟨q, hq⟩ = a ∧
        RawStep5 ℓ s.val (s.val.1.reassign ⟨p, hp⟩ (s.val.1.o (Endpoint.dual ⟨q, hq⟩)), s.val.2)
  | .execReduce =>
      a ∈ s.val.2.dom ∧ s.val.1.ownedRefs a = ∅ ∧
        RawStep5 ℓ s.val (s.val.1, s.val.2.erase a)

/-- Key View-Characterization Lemma: in any valid `M5` state `s`, reference `q` connects `a`
    to some distinct neighbor (`∃ c, a ~_q c`) iff `q ∈ O_a ∧ q̄ ∉ O_a`. -/
theorem connected_exists_iff_ownedRefs [DecidableEq U]
    (s : State5 U E C) (a : U) (q : Ref E) :
    (∃ (hq : q.chan ∈ s.val.1.L) (c : U), Connected s.val.1 a ⟨q, hq⟩ c) ↔
      (q ∈ s.val.1.ownedRefs a ∧ q.dual ∉ s.val.1.ownedRefs a) := by
  constructor
  · rintro ⟨hq, c, hoq, hoqd, hac⟩
    refine ⟨?_, ?_⟩
    · rw [SharedState.mem_ownedRefs_iff]; exact ⟨hq, hoq⟩
    · intro hDualOwn
      rw [SharedState.mem_ownedRefs_iff] at hDualOwn
      rcases hDualOwn with ⟨hqd, hoqd'⟩
      have hSub : (⟨q.dual, hqd⟩ : Endpoint s.val.1.L) = Endpoint.dual ⟨q, hq⟩ :=
        Subtype.ext rfl
      rw [hSub, hoqd] at hoqd'
      exact hac hoqd'.symm
  · rintro ⟨hqOwn, hqDualNot⟩
    rw [SharedState.mem_ownedRefs_iff] at hqOwn
    rcases hqOwn with ⟨hq, hoq⟩
    refine ⟨hq, s.val.1.o (Endpoint.dual ⟨q, hq⟩), hoq, rfl, ?_⟩
    intro heq
    apply hqDualNot
    rw [SharedState.mem_ownedRefs_iff]
    exact ⟨hq, heq.symm⟩

private theorem localOpEnabled_iff_view [DecidableEq U] [DecidableEq E]
    [Infinite U] [Infinite E] [CommMonoid C]
    {ℓ : C → C → Prop} {s : State5 U E C} {a : U} {vw : LocalView E C}
    (hView : viewOf s a = some vw) (op : LocalOp E C) :
    LocalOpEnabled ℓ s a op ↔
      match op with
      | .privComp d'       => ℓ vw.priv d'
      | .write p d v       => p ∈ vw.owned ∧ vw.priv = d + v
      | .read cap u v      => vw.incoming.lookup cap = some (u + v)
      | .spawn d v _       => vw.priv = d + v
      | .duplicate q _     => q ∈ vw.owned
      | .transfer p q      => p ∈ vw.owned ∧ q ∈ vw.owned
      | .execReduce        => vw.owned = ∅ := by
  dsimp [viewOf] at hView
  cases hlook : s.val.2.lookup a with
  | none => rw [hlook] at hView; cases hView
  | some da =>
    rw [hlook] at hView
    injection hView with hvw
    subst hvw
    cases op with
    | privComp d' =>
      dsimp [LocalOpEnabled]
      constructor
      · rintro ⟨d, hd, hℓ, _⟩
        rw [hlook] at hd; injection hd with hd'; subst hd'; exact hℓ
      · intro hℓ
        exact ⟨da, hlook, hℓ, .privComp hlook hℓ⟩
    | write p d v =>
      dsimp [LocalOpEnabled]
      constructor
      · rintro ⟨hp, hop, hd, _⟩
        rw [hlook] at hd; injection hd with hd'
        exact ⟨SharedState.mem_ownedRefs_iff.mpr ⟨hp, hop⟩, hd'⟩
      · rintro ⟨hpOwn, hdv⟩
        rcases SharedState.mem_ownedRefs_iff.mp hpOwn with ⟨hp, hop⟩
        have hlook' : s.val.2.lookup a = some (d + v) := hdv ▸ hlook
        exact ⟨hp, hop, hlook', .write hop hlook'⟩
    | read cap u v =>
      dsimp [LocalOpEnabled]
      constructor
      · rintro ⟨hcap, _, hocap, hhdual, _, _⟩
        change (if hp : cap.chan ∈ s.val.1.L then
                  if s.val.1.o ⟨cap, hp⟩ = a then some (s.val.1.h ⟨cap.dual, hp⟩) else none
                else none) = some (u + v)
        simp only [hcap, hocap, ↓reduceDIte, ↓reduceIte, hhdual]
      · intro hinc
        change (if hp : cap.chan ∈ s.val.1.L then
                  if s.val.1.o ⟨cap, hp⟩ = a then some (s.val.1.h ⟨cap.dual, hp⟩) else none
                else none) = some (u + v) at hinc
        by_cases hcap : cap.chan ∈ s.val.1.L
        · by_cases hocap : s.val.1.o ⟨cap, hcap⟩ = a
          · simp only [hcap, hocap, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hinc
            have hdual_dual :
                Endpoint.dual (⟨cap.dual, hcap⟩ : Endpoint s.val.1.L) = ⟨cap, hcap⟩ := by
              apply Subtype.ext; simp
            have hocap' : s.val.1.o (Endpoint.dual ⟨cap.dual, hcap⟩) = a := by
              rwa [hdual_dual]
            exact ⟨hcap, da, hocap, hinc, hlook, .read hocap' hinc hlook⟩
          · simp [hcap, hocap] at hinc
        · simp [hcap] at hinc
    | spawn d v orient =>
      dsimp [LocalOpEnabled]
      constructor
      · rintro ⟨_, _, hd, _, _, _⟩
        rw [hlook] at hd; injection hd
      · intro hdv
        rcases FinMap.exists_fresh s.val.2 with ⟨b, hb⟩
        rcases FinSet.exists_fresh s.val.1.L with ⟨e, he⟩
        have hlook' : s.val.2.lookup a = some (d + v) := hdv ▸ hlook
        exact ⟨b, e, hlook', hb, he, .spawn orient hlook' hb he⟩
    | duplicate q orient =>
      dsimp [LocalOpEnabled]
      constructor
      · rintro ⟨hq, _, hoq, _, _⟩
        exact SharedState.mem_ownedRefs_iff.mpr ⟨hq, hoq⟩
      · intro hqOwn
        rcases SharedState.mem_ownedRefs_iff.mp hqOwn with ⟨hq, hoq⟩
        rcases FinSet.exists_fresh s.val.1.L with ⟨f, hf⟩
        exact ⟨hq, f, hoq, hf, .duplicate orient hoq rfl hf⟩
    | transfer p q =>
      dsimp [LocalOpEnabled]
      constructor
      · rintro ⟨hp, hq, hop, hoq, _⟩
        exact ⟨SharedState.mem_ownedRefs_iff.mpr ⟨hp, hop⟩,
          SharedState.mem_ownedRefs_iff.mpr ⟨hq, hoq⟩⟩
      · rintro ⟨hpOwn, hqOwn⟩
        rcases SharedState.mem_ownedRefs_iff.mp hpOwn with ⟨hp, hop⟩
        rcases SharedState.mem_ownedRefs_iff.mp hqOwn with ⟨hq, hoq⟩
        exact ⟨hp, hq, hop, hoq, .transfer hop hoq rfl⟩
    | execReduce =>
      dsimp [LocalOpEnabled]
      have haDom : a ∈ s.val.2.dom := FinMap.mem_dom_iff_exists.mpr ⟨da, hlook⟩
      constructor
      · rintro ⟨_, hempty, _⟩; exact hempty
      · intro hempty
        exact ⟨haDom, hempty, .execReduce haDom hempty⟩

/-- Theorem (Local-View Sufficiency, Definition 5.2):
    If `View_M(a) = View_N(b)` (for live occurrences `a` in `M` and `b` in `N`), then every
    local operation has identical enabledness at `(M, a)` and `(N, b)`. -/
theorem local_view_sufficiency [DecidableEq U] [DecidableEq E]
    [Infinite U] [Infinite E] [CommMonoid C]
    {ℓ : C → C → Prop} {M N : State5 U E C} {a b : U} {vw : LocalView E C}
    (hM : viewOf M a = some vw) (hN : viewOf N b = some vw)
    (op : LocalOp E C) :
    LocalOpEnabled ℓ M a op ↔ LocalOpEnabled ℓ N b op := by
  rw [localOpEnabled_iff_view hM op, localOpEnabled_iff_view hN op]

/-! ### 3.D Structural Locality (Theorem 5.11) -/

/-- Theorem 5.11 (Structural Locality — Channel Creation):
    Every newly created channel `e ∈ L' \ L` in an `M5` transition either connects an existing
    parent occurrence to its newly spawned child, connects two occurrences that were already
    connected neighbors in the source state, or connects an occurrence to itself when it owns
    both ends of an existing channel. -/
theorem structural_locality_new_channel [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} {s t : State5 U E C}
    (hStep : Step5 ℓ s t) {e : E}
    (hNotOld : e ∉ s.val.1.L) (hNew : e ∈ t.val.1.L) :
    let x := t.val.1.o ⟨⟨e, .pos⟩, hNew⟩
    let y := t.val.1.o ⟨⟨e, .neg⟩, hNew⟩
    ((x ∈ s.val.2.dom ∧ y ∉ s.val.2.dom ∧ t.val.2.dom = s.val.2.dom.insert y) ∨
     (y ∈ s.val.2.dom ∧ x ∉ s.val.2.dom ∧ t.val.2.dom = s.val.2.dom.insert x)) ∨
    (t.val.2 = s.val.2 ∧
      ((∃ q : Endpoint s.val.1.L, Connected s.val.1 x q y ∨ Connected s.val.1 y q x) ∨
       (x = y ∧ ∃ q : Endpoint s.val.1.L,
          s.val.1.o q = x ∧ s.val.1.o (Endpoint.dual q) = x))) := by
  rcases s with ⟨⟨g, m⟩, _⟩
  rcases t with ⟨⟨g', m'⟩, _⟩
  change RawStep5 ℓ (g, m) (g', m') at hStep
  dsimp at hNotOld hNew ⊢
  cases hStep with
  | privComp _ _ => exact absurd hNew hNotOld
  | write _ _ => exact absurd hNew hNotOld
  | read _ _ _ => exact absurd hNew hNotOld
  | chanReduce _ _ _ _ =>
    exact absurd (FinSet.mem_of_mem_erase hNew) hNotOld
  | execReduce _ _ => exact absurd hNew hNotOld
  | @spawn _ _ a b d v e₀ orient ha hb _ =>
    have haDom : a ∈ m.dom := FinMap.mem_dom_iff_exists.mpr ⟨d + v, ha⟩
    cases orient
    · dsimp [SharedState.addChannelOrient, SharedState.addChannel] at hNew
      rcases FinSet.mem_insert.mp hNew with rfl | hInG
      · have hx : (g.addChannel e a b).o ⟨⟨e, .pos⟩, hNew⟩ = a := by
          dsimp [SharedState.addChannel]; simp [hNotOld]
        have hy : (g.addChannel e a b).o ⟨⟨e, .neg⟩, hNew⟩ = b := by
          dsimp [SharedState.addChannel]; simp [hNotOld]
        dsimp [SharedState.addChannelOrient]
        rw [hx, hy]
        exact Or.inl (Or.inl ⟨haDom, hb, FinMap.dom_insert b v m⟩)
      · exact absurd hInG hNotOld
    · dsimp [SharedState.addChannelOrient, SharedState.addChannel] at hNew
      rcases FinSet.mem_insert.mp hNew with rfl | hInG
      · have hx : (g.addChannel e b a).o ⟨⟨e, .pos⟩, hNew⟩ = b := by
          dsimp [SharedState.addChannel]; simp [hNotOld]
        have hy : (g.addChannel e b a).o ⟨⟨e, .neg⟩, hNew⟩ = a := by
          dsimp [SharedState.addChannel]; simp [hNotOld]
        dsimp [SharedState.addChannelOrient]
        rw [hx, hy]
        exact Or.inl (Or.inr ⟨haDom, hb, FinMap.dom_insert b v m⟩)
      · exact absurd hInG hNotOld
  | @duplicate _ _ a b q f orient hoq hoqd _ =>
    cases orient
    · dsimp [SharedState.addChannelOrient, SharedState.addChannel] at hNew
      rcases FinSet.mem_insert.mp hNew with rfl | hInG
      · have hx : (g.addChannel e a b).o ⟨⟨e, .pos⟩, hNew⟩ = a := by
          dsimp [SharedState.addChannel]; simp [hNotOld]
        have hy : (g.addChannel e a b).o ⟨⟨e, .neg⟩, hNew⟩ = b := by
          dsimp [SharedState.addChannel]; simp [hNotOld]
        dsimp [SharedState.addChannelOrient]
        rw [hx, hy]
        by_cases hab : a = b
        · exact Or.inr ⟨rfl, Or.inr ⟨hab, q, hoq, hoqd.trans hab.symm⟩⟩
        · exact Or.inr ⟨rfl, Or.inl ⟨q, Or.inl ⟨hoq, hoqd, hab⟩⟩⟩
      · exact absurd hInG hNotOld
    · dsimp [SharedState.addChannelOrient, SharedState.addChannel] at hNew
      rcases FinSet.mem_insert.mp hNew with rfl | hInG
      · have hx : (g.addChannel e b a).o ⟨⟨e, .pos⟩, hNew⟩ = b := by
          dsimp [SharedState.addChannel]; simp [hNotOld]
        have hy : (g.addChannel e b a).o ⟨⟨e, .neg⟩, hNew⟩ = a := by
          dsimp [SharedState.addChannel]; simp [hNotOld]
        dsimp [SharedState.addChannelOrient]
        rw [hx, hy]
        by_cases hab : a = b
        · exact Or.inr ⟨rfl, Or.inr ⟨hab.symm, q, hoq.trans hab, hoqd⟩⟩
        · exact Or.inr ⟨rfl, Or.inl ⟨q, Or.inr ⟨hoq, hoqd, hab⟩⟩⟩
      · exact absurd hInG hNotOld
  | transfer _ _ => exact absurd hNew hNotOld

/-- Theorem 5.11 (Structural Locality — Endpoint Transfer):
    An existing live endpoint `p` can change owner from `a` to `b` (`a ≠ b`) only if `a` and `b`
    are already connected neighbors (`∃ q, a ~_q b`) in the source state. -/
theorem structural_locality_transfer [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} {s t : State5 U E C}
    (hStep : Step5 ℓ s t) {p : Ref E}
    (hOld : p.chan ∈ s.val.1.L) (hNew : p.chan ∈ t.val.1.L)
    (hMoved : t.val.1.o ⟨p, hNew⟩ ≠ s.val.1.o ⟨p, hOld⟩) :
    ∃ q : Endpoint s.val.1.L,
      Connected s.val.1 (s.val.1.o ⟨p, hOld⟩) q (t.val.1.o ⟨p, hNew⟩) := by
  rcases s with ⟨⟨g, m⟩, _⟩
  rcases t with ⟨⟨g', m'⟩, _⟩
  change RawStep5 ℓ (g, m) (g', m') at hStep
  dsimp at hOld hNew hMoved ⊢
  cases hStep with
  | privComp _ _ => exact absurd rfl hMoved
  | write _ _ => exact absurd rfl hMoved
  | read _ _ _ => exact absurd rfl hMoved
  | chanReduce _ _ _ _ => exact absurd rfl hMoved
  | execReduce _ _ => exact absurd rfl hMoved
  | spawn orient _ _ _ =>
    cases orient <;> {
      dsimp [SharedState.addChannelOrient, SharedState.addChannel] at hMoved
      simp [hOld] at hMoved
    }
  | duplicate orient _ _ =>
    cases orient <;> {
      dsimp [SharedState.addChannelOrient, SharedState.addChannel] at hMoved
      simp [hOld] at hMoved
    }
  | @transfer _ _ a b p₀ q hop₀ hoq hoqd =>
    dsimp [SharedState.reassign] at hMoved ⊢
    by_cases hp : (⟨p, hNew⟩ : Endpoint g.L) = p₀
    · simp only [hp, ↓reduceIte, hop₀] at hMoved ⊢
      exact ⟨q, hoq, hoqd, fun h => hMoved h.symm⟩
    · simp [hp] at hMoved

/-! ### 3.E Disjoint-Configuration Component Isolation (Theorem 5.12) -/

/-- Orthogonality `A ⊥ B` of two `M5` configurations: disjoint occurrence domains and disjoint
    channel sets (hence zero cross-channels by `D₅` validity). -/
structure Orthogonal (A B : State5 U E C) : Prop where
  disjPriv : FinMap.Disjoint A.val.2 B.val.2
  disjChan : FinSet.Disjoint A.val.1.L B.val.1.L

theorem Orthogonal.symm {A B : State5 U E C} (h : Orthogonal A B) : Orthogonal B A where
  disjPriv := h.disjPriv.symm
  disjChan := h.disjChan.symm

/-- Left-biased union of shared channel tables; represents disjoint union whenever `L_A ∩ L_B = ∅`. -/
def SharedState.union (gA gB : SharedState U E C) : SharedState U E C where
  L := gA.L ∪ gB.L
  o := fun ⟨p, hp⟩ =>
    if hA : p.chan ∈ gA.L then gA.o ⟨p, hA⟩
    else
      have hB : p.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp hp with h1 | h2
        · exact absurd h1 hA
        · exact h2
      gB.o ⟨p, hB⟩
  h := fun ⟨p, hp⟩ =>
    if hA : p.chan ∈ gA.L then gA.h ⟨p, hA⟩
    else
      have hB : p.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp hp with h1 | h2
        · exact absurd h1 hA
        · exact h2
      gB.h ⟨p, hB⟩

namespace SharedState

private theorem union_comm {gA gB : SharedState U E C} (hDisj : FinSet.Disjoint gA.L gB.L) :
    SharedState.union gA gB = SharedState.union gB gA := by
  apply SharedState.ext' (FinSet.union_comm gA.L gB.L)
  · intro p h₁ _
    dsimp [SharedState.union]
    by_cases hA : p.chan ∈ gA.L
    · have hNotB : p.chan ∉ gB.L := hDisj p.chan hA
      simp only [hA, hNotB, ↓reduceDIte]
    · have hB : p.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp h₁ with hL | hR
        · exact absurd hL hA
        · exact hR
      simp only [hA, hB, ↓reduceDIte]
  · intro p h₁ _
    dsimp [SharedState.union]
    by_cases hA : p.chan ∈ gA.L
    · have hNotB : p.chan ∉ gB.L := hDisj p.chan hA
      simp only [hA, hNotB, ↓reduceDIte]
    · have hB : p.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp h₁ with hL | hR
        · exact absurd hL hA
        · exact hR
      simp only [hA, hB, ↓reduceDIte]

private theorem updatePayload_union_left [DecidableEq E]
    (gA gB : SharedState U E C) (p : Endpoint (gA.L ∪ gB.L)) (hpA : p.val.chan ∈ gA.L) (c : C) :
    (SharedState.union gA gB).updatePayload p c =
      SharedState.union (gA.updatePayload ⟨p.val, hpA⟩ c) gB := by
  apply SharedState.ext'
  · rfl
  · intro q _ _
    dsimp [updatePayload, SharedState.union]
    by_cases hqA : q.chan ∈ gA.L <;> simp only [hqA, ↓reduceDIte]
  · intro q h₁ _
    dsimp [updatePayload, SharedState.union]
    by_cases hqA : q.chan ∈ gA.L
    · simp only [hqA, ↓reduceDIte]
      by_cases hqp : q = p.val
      · subst hqp
        have hs1 : (⟨p.val, h₁⟩ : Endpoint (gA.L ∪ gB.L)) = p := Subtype.ext rfl
        have hs2 : (⟨p.val, hqA⟩ : Endpoint gA.L) = ⟨p.val, hpA⟩ := Subtype.ext rfl
        simp only [hs1, hs2, ↓reduceIte]
      · have hne1 : (⟨q, h₁⟩ : Endpoint (gA.L ∪ gB.L)) ≠ p :=
          fun h => hqp (congrArg Subtype.val h)
        have hne2 : (⟨q, hqA⟩ : Endpoint gA.L) ≠ ⟨p.val, hpA⟩ :=
          fun h => hqp (congrArg Subtype.val h)
        simp only [hne1, hne2, ↓reduceIte]
    · have hne1 : (⟨q, h₁⟩ : Endpoint (gA.L ∪ gB.L)) ≠ p := by
        intro h; apply hqA; rw [congrArg (fun x => x.val.chan) h]; exact hpA
      simp only [hqA, hne1, ↓reduceDIte, ↓reduceIte]

private theorem updatePayload_union_right [DecidableEq E]
    (gA gB : SharedState U E C) (p : Endpoint (gA.L ∪ gB.L))
    (hpNotA : p.val.chan ∉ gA.L) (hpB : p.val.chan ∈ gB.L) (c : C) :
    (SharedState.union gA gB).updatePayload p c =
      SharedState.union gA (gB.updatePayload ⟨p.val, hpB⟩ c) := by
  apply SharedState.ext'
  · rfl
  · intro q _ _
    rfl
  · intro q h₁ h₂
    dsimp [updatePayload, SharedState.union]
    by_cases hqA : q.chan ∈ gA.L
    · have hne1 : (⟨q, h₁⟩ : Endpoint (gA.L ∪ gB.L)) ≠ p := by
        intro h; apply hpNotA; rw [← congrArg (fun x => x.val.chan) h]; exact hqA
      simp only [hqA, hne1, ↓reduceDIte, ↓reduceIte]
    · simp only [hqA, ↓reduceDIte]
      have hqB : q.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp h₂ with hL | hR
        · exact absurd hL hqA
        · exact hR
      by_cases hqp : q = p.val
      · subst hqp
        have hs1 : (⟨p.val, h₁⟩ : Endpoint (gA.L ∪ gB.L)) = p := Subtype.ext rfl
        have hs2 : (⟨p.val, hqB⟩ : Endpoint gB.L) = ⟨p.val, hpB⟩ := Subtype.ext rfl
        simp only [hs1, hs2, ↓reduceIte]
      · have hne1 : (⟨q, h₁⟩ : Endpoint (gA.L ∪ gB.L)) ≠ p :=
          fun h => hqp (congrArg Subtype.val h)
        have hne2 : (⟨q, hqB⟩ : Endpoint gB.L) ≠ ⟨p.val, hpB⟩ :=
          fun h => hqp (congrArg Subtype.val h)
        simp only [hne1, hne2, ↓reduceIte]

private theorem removeChannel_union_left [DecidableEq E]
    (gA gB : SharedState U E C) (e : E) (heNotB : e ∉ gB.L) :
    (SharedState.union gA gB).removeChannel e = SharedState.union (gA.removeChannel e) gB := by
  apply SharedState.ext'
  · ext x
    dsimp [removeChannel, SharedState.union]
    by_cases hxe : x = e
    · subst hxe; simp [heNotB]
    · simp [hxe]
  · intro q h₁ _
    dsimp [removeChannel, SharedState.union]
    have hqNe : q.chan ≠ e := (FinSet.mem_erase.mp h₁).1
    by_cases hqA : q.chan ∈ gA.L
    · have hqAErase : q.chan ∈ gA.L.erase e := FinSet.mem_erase.mpr ⟨hqNe, hqA⟩
      simp only [hqA, hqAErase, ↓reduceDIte]
    · have hqNotAErase : q.chan ∉ gA.L.erase e := fun h => hqA (FinSet.mem_of_mem_erase h)
      simp only [hqA, hqNotAErase, ↓reduceDIte]
  · intro q h₁ _
    dsimp [removeChannel, SharedState.union]
    have hqNe : q.chan ≠ e := (FinSet.mem_erase.mp h₁).1
    by_cases hqA : q.chan ∈ gA.L
    · have hqAErase : q.chan ∈ gA.L.erase e := FinSet.mem_erase.mpr ⟨hqNe, hqA⟩
      simp only [hqA, hqAErase, ↓reduceDIte]
    · have hqNotAErase : q.chan ∉ gA.L.erase e := fun h => hqA (FinSet.mem_of_mem_erase h)
      simp only [hqA, hqNotAErase, ↓reduceDIte]

private theorem removeChannel_union_right [DecidableEq E]
    (gA gB : SharedState U E C) (e : E) (heNotA : e ∉ gA.L) :
    (SharedState.union gA gB).removeChannel e = SharedState.union gA (gB.removeChannel e) := by
  apply SharedState.ext'
  · ext x
    dsimp [removeChannel, SharedState.union]
    by_cases hxe : x = e
    · subst hxe; simp [heNotA]
    · simp [hxe]
  · intro q _ _
    rfl
  · intro q _ _
    rfl

private theorem addChannel_union_left [DecidableEq E] [Zero C]
    (gA gB : SharedState U E C) (e : E) (a b : U) (heFresh : e ∉ gA.L ∪ gB.L) :
    (SharedState.union gA gB).addChannel e a b = SharedState.union (gA.addChannel e a b) gB := by
  have heNotA : e ∉ gA.L := fun h => heFresh (FinSet.mem_union.mpr (Or.inl h))
  apply SharedState.ext'
  · ext x
    dsimp [addChannel, SharedState.union]
    simp only [FinSet.mem_insert, FinSet.mem_union]
    constructor
    · rintro (rfl | hA | hB)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hA)
      · exact Or.inr hB
    · rintro ((rfl | hA) | hB)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hA)
      · exact Or.inr (Or.inr hB)
  · intro q h₁ _
    dsimp [addChannel, SharedState.union]
    by_cases hqe : q.chan = e
    · subst hqe
      have hInIns : q.chan ∈ gA.L.insert q.chan := FinSet.mem_insert.mpr (Or.inl rfl)
      simp only [heFresh, hInIns, heNotA, ↓reduceDIte]
    · by_cases hqA : q.chan ∈ gA.L
      · have hqAB : q.chan ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inl hqA)
        have hInIns : q.chan ∈ gA.L.insert e := FinSet.mem_insert.mpr (Or.inr hqA)
        simp only [hqAB, hqA, hInIns, ↓reduceDIte]
      · have hqB : q.chan ∈ gB.L := by
          rcases FinSet.mem_insert.mp h₁ with hEq | hU
          · exact absurd hEq hqe
          · rcases FinSet.mem_union.mp hU with hL | hR
            · exact absurd hL hqA
            · exact hR
        have hqAB : q.chan ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inr hqB)
        have hNotIns : q.chan ∉ gA.L.insert e := by
          intro h; rcases FinSet.mem_insert.mp h with hEq | hL
          · exact hqe hEq
          · exact hqA hL
        simp only [hqAB, hqA, hNotIns, ↓reduceDIte]
  · intro q h₁ _
    dsimp [addChannel, SharedState.union]
    by_cases hqe : q.chan = e
    · subst hqe
      have hInIns : q.chan ∈ gA.L.insert q.chan := FinSet.mem_insert.mpr (Or.inl rfl)
      simp only [heFresh, hInIns, heNotA, ↓reduceDIte]
    · by_cases hqA : q.chan ∈ gA.L
      · have hqAB : q.chan ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inl hqA)
        have hInIns : q.chan ∈ gA.L.insert e := FinSet.mem_insert.mpr (Or.inr hqA)
        simp only [hqAB, hqA, hInIns, ↓reduceDIte]
      · have hqB : q.chan ∈ gB.L := by
          rcases FinSet.mem_insert.mp h₁ with hEq | hU
          · exact absurd hEq hqe
          · rcases FinSet.mem_union.mp hU with hL | hR
            · exact absurd hL hqA
            · exact hR
        have hqAB : q.chan ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inr hqB)
        have hNotIns : q.chan ∉ gA.L.insert e := by
          intro h; rcases FinSet.mem_insert.mp h with hEq | hL
          · exact hqe hEq
          · exact hqA hL
        simp only [hqAB, hqA, hNotIns, ↓reduceDIte]

private theorem addChannel_union_right [DecidableEq E] [Zero C]
    (gA gB : SharedState U E C) (e : E) (a b : U) (heFresh : e ∉ gA.L ∪ gB.L) :
    (SharedState.union gA gB).addChannel e a b = SharedState.union gA (gB.addChannel e a b) := by
  have heNotA : e ∉ gA.L := fun h => heFresh (FinSet.mem_union.mpr (Or.inl h))
  have heNotB : e ∉ gB.L := fun h => heFresh (FinSet.mem_union.mpr (Or.inr h))
  apply SharedState.ext'
  · ext x
    dsimp [addChannel, SharedState.union]
    simp only [FinSet.mem_insert, FinSet.mem_union]
    constructor
    · rintro (rfl | hA | hB)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hA
      · exact Or.inr (Or.inr hB)
    · rintro (hA | rfl | hB)
      · exact Or.inr (Or.inl hA)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hB)
  · intro q h₁ _
    dsimp [addChannel, SharedState.union]
    by_cases hqe : q.chan = e
    · subst hqe
      simp only [heFresh, heNotA, heNotB, ↓reduceDIte]
    · by_cases hqA : q.chan ∈ gA.L
      · have hqAB : q.chan ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inl hqA)
        simp only [hqAB, hqA, ↓reduceDIte]
      · have hqB : q.chan ∈ gB.L := by
          rcases FinSet.mem_insert.mp h₁ with hEq | hU
          · exact absurd hEq hqe
          · rcases FinSet.mem_union.mp hU with hL | hR
            · exact absurd hL hqA
            · exact hR
        have hqAB : q.chan ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inr hqB)
        simp only [hqAB, hqA, hqB, ↓reduceDIte]
  · intro q h₁ _
    dsimp [addChannel, SharedState.union]
    by_cases hqe : q.chan = e
    · subst hqe
      simp only [heFresh, heNotA, heNotB, ↓reduceDIte]
    · by_cases hqA : q.chan ∈ gA.L
      · have hqAB : q.chan ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inl hqA)
        simp only [hqAB, hqA, ↓reduceDIte]
      · have hqB : q.chan ∈ gB.L := by
          rcases FinSet.mem_insert.mp h₁ with hEq | hU
          · exact absurd hEq hqe
          · rcases FinSet.mem_union.mp hU with hL | hR
            · exact absurd hL hqA
            · exact hR
        have hqAB : q.chan ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inr hqB)
        simp only [hqAB, hqA, hqB, ↓reduceDIte]

private theorem addChannelOrient_union_left [DecidableEq E] [Zero C]
    (gA gB : SharedState U E C) (orient : Sign) (e : E) (a b : U)
    (heFresh : e ∉ gA.L ∪ gB.L) :
    (SharedState.union gA gB).addChannelOrient orient e a b =
      SharedState.union (gA.addChannelOrient orient e a b) gB := by
  cases orient <;> exact addChannel_union_left gA gB e _ _ heFresh

private theorem addChannelOrient_union_right [DecidableEq E] [Zero C]
    (gA gB : SharedState U E C) (orient : Sign) (e : E) (a b : U)
    (heFresh : e ∉ gA.L ∪ gB.L) :
    (SharedState.union gA gB).addChannelOrient orient e a b =
      SharedState.union gA (gB.addChannelOrient orient e a b) := by
  cases orient <;> exact addChannel_union_right gA gB e _ _ heFresh

private theorem reassign_union_left [DecidableEq E]
    (gA gB : SharedState U E C) (p : Endpoint (gA.L ∪ gB.L)) (hpA : p.val.chan ∈ gA.L) (b : U) :
    (SharedState.union gA gB).reassign p b =
      SharedState.union (gA.reassign ⟨p.val, hpA⟩ b) gB := by
  apply SharedState.ext'
  · rfl
  · intro r h₁ _
    dsimp [reassign, SharedState.union]
    by_cases hrA : r.chan ∈ gA.L
    · simp only [hrA, ↓reduceDIte]
      by_cases hrp : r = p.val
      · subst hrp
        have hs1 : (⟨p.val, h₁⟩ : Endpoint (gA.L ∪ gB.L)) = p := Subtype.ext rfl
        have hs2 : (⟨p.val, hrA⟩ : Endpoint gA.L) = ⟨p.val, hpA⟩ := Subtype.ext rfl
        simp only [hs1, hs2, ↓reduceIte]
      · have hne1 : (⟨r, h₁⟩ : Endpoint (gA.L ∪ gB.L)) ≠ p :=
          fun h => hrp (congrArg Subtype.val h)
        have hne2 : (⟨r, hrA⟩ : Endpoint gA.L) ≠ ⟨p.val, hpA⟩ :=
          fun h => hrp (congrArg Subtype.val h)
        simp only [hne1, hne2, ↓reduceIte]
    · have hne1 : (⟨r, h₁⟩ : Endpoint (gA.L ∪ gB.L)) ≠ p := by
        intro h; apply hrA; rw [congrArg (fun x => x.val.chan) h]; exact hpA
      simp only [hrA, hne1, ↓reduceDIte, ↓reduceIte]
  · intro r _ _
    dsimp [reassign, SharedState.union]
    by_cases hrA : r.chan ∈ gA.L <;> simp only [hrA, ↓reduceDIte]

private theorem reassign_union_right [DecidableEq E]
    (gA gB : SharedState U E C) (p : Endpoint (gA.L ∪ gB.L))
    (hpNotA : p.val.chan ∉ gA.L) (hpB : p.val.chan ∈ gB.L) (b : U) :
    (SharedState.union gA gB).reassign p b =
      SharedState.union gA (gB.reassign ⟨p.val, hpB⟩ b) := by
  apply SharedState.ext'
  · rfl
  · intro r h₁ h₂
    dsimp [reassign, SharedState.union]
    by_cases hrA : r.chan ∈ gA.L
    · have hne1 : (⟨r, h₁⟩ : Endpoint (gA.L ∪ gB.L)) ≠ p := by
        intro h; apply hpNotA; rw [← congrArg (fun x => x.val.chan) h]; exact hrA
      simp only [hrA, hne1, ↓reduceDIte, ↓reduceIte]
    · simp only [hrA, ↓reduceDIte]
      have hrB : r.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp h₂ with hL | hR
        · exact absurd hL hrA
        · exact hR
      by_cases hrp : r = p.val
      · subst hrp
        have hs1 : (⟨p.val, h₁⟩ : Endpoint (gA.L ∪ gB.L)) = p := Subtype.ext rfl
        have hs2 : (⟨p.val, hrB⟩ : Endpoint gB.L) = ⟨p.val, hpB⟩ := Subtype.ext rfl
        simp only [hs1, hs2, ↓reduceIte]
      · have hne1 : (⟨r, h₁⟩ : Endpoint (gA.L ∪ gB.L)) ≠ p :=
          fun h => hrp (congrArg Subtype.val h)
        have hne2 : (⟨r, hrB⟩ : Endpoint gB.L) ≠ ⟨p.val, hpB⟩ :=
          fun h => hrp (congrArg Subtype.val h)
        simp only [hne1, hne2, ↓reduceIte]
  · intro r _ _
    rfl

end SharedState

/-- Configuration sum `A + B` on `D₅` (disjoint union when `Orthogonal A B`). -/
def State5.sum (A B : State5 U E C) : State5 U E C :=
  ⟨(SharedState.union A.val.1 B.val.1, A.val.2.union B.val.2), by
    intro ⟨p, hp⟩
    dsimp [SharedState.union]
    by_cases hA : p.chan ∈ A.val.1.L
    · simp only [hA, ↓reduceDIte, FinMap.dom_union, FinSet.mem_union]
      exact Or.inl (A.property ⟨p, hA⟩)
    · simp only [hA, ↓reduceDIte, FinMap.dom_union, FinSet.mem_union]
      have hB : p.chan ∈ B.val.1.L := by
        rcases FinSet.mem_union.mp hp with h1 | h2
        · exact absurd h1 hA
        · exact h2
      exact Or.inr (B.property ⟨p, hB⟩)⟩

/-- Commutativity of `A + B` for orthogonal configurations `A ⊥ B`. -/
theorem State5.sum_comm {A B : State5 U E C} (hOrth : Orthogonal A B) :
    State5.sum A B = State5.sum B A := by
  apply Subtype.ext
  exact Prod.ext (SharedState.union_comm hOrth.disjChan)
    (FinMap.union_comm_of_disjoint hOrth.disjPriv)

private theorem union_insert_left [DecidableEq U] {mA mB : FinMap U C} {a : U} {v : C}
    (hNotB : a ∉ mB.dom) :
    (mA.union mB).insert a v = (mA.insert a v).union mB := by
  ext x
  by_cases hx : x = a
  · subst hx; simp [FinMap.union]
  · cases hmA : mA.lookup x <;> simp [FinMap.union, hx, hmA]

private theorem union_insert_right [DecidableEq U] {mA mB : FinMap U C} {a : U} {v : C}
    (hNotA : a ∉ mA.dom) :
    (mA.union mB).insert a v = mA.union (mB.insert a v) := by
  ext x
  by_cases hx : x = a
  · subst hx
    have hnoneA := FinMap.lookup_eq_none_of_not_mem_dom hNotA
    simp [FinMap.union, hnoneA]
  · cases hmA : mA.lookup x <;> simp [FinMap.union, hx, hmA]

private theorem union_erase_left [DecidableEq U] {mA mB : FinMap U C} {a : U}
    (hNotB : a ∉ mB.dom) :
    (mA.union mB).erase a = (mA.erase a).union mB := by
  ext x
  by_cases hx : x = a
  · subst hx
    have hnoneB := FinMap.lookup_eq_none_of_not_mem_dom hNotB
    simp [FinMap.union, hnoneB]
  · cases hmA : mA.lookup x <;> simp [FinMap.union, hx, hmA]

private theorem union_erase_right [DecidableEq U] {mA mB : FinMap U C} {a : U}
    (hNotA : a ∉ mA.dom) :
    (mA.union mB).erase a = mA.union (mB.erase a) := by
  ext x
  by_cases hx : x = a
  · subst hx
    have hnoneA := FinMap.lookup_eq_none_of_not_mem_dom hNotA
    simp [FinMap.union, hnoneA]
  · cases hmA : mA.lookup x <;> simp [FinMap.union, hx, hmA]

private theorem disjPriv_insert_left [DecidableEq U] {mA mB : FinMap U C} {a : U} {v : C}
    (hDisj : FinMap.Disjoint mA mB) (hNotB : a ∉ mB.dom) :
    FinMap.Disjoint (mA.insert a v) mB := by
  intro x hx
  rw [FinMap.dom_insert, FinSet.mem_insert] at hx
  rcases hx with rfl | hxA
  · exact hNotB
  · exact hDisj x hxA

private theorem disjPriv_insert_right [DecidableEq U] {mA mB : FinMap U C} {a : U} {v : C}
    (hDisj : FinMap.Disjoint mA mB) (hNotA : a ∉ mA.dom) :
    FinMap.Disjoint mA (mB.insert a v) := by
  intro x hxA hxB
  rw [FinMap.dom_insert, FinSet.mem_insert] at hxB
  rcases hxB with rfl | hxB'
  · exact hNotA hxA
  · exact hDisj x hxA hxB'

private theorem disjPriv_erase_left [DecidableEq U] {mA mB : FinMap U C} {a : U}
    (hDisj : FinMap.Disjoint mA mB) :
    FinMap.Disjoint (mA.erase a) mB := by
  intro x hx
  rw [FinMap.dom_erase] at hx
  exact hDisj x (FinSet.mem_of_mem_erase hx)

private theorem disjPriv_erase_right [DecidableEq U] {mA mB : FinMap U C} {a : U}
    (hDisj : FinMap.Disjoint mA mB) :
    FinMap.Disjoint mA (mB.erase a) := by
  intro x hxA hxB
  rw [FinMap.dom_erase] at hxB
  exact hDisj x hxA (FinSet.mem_of_mem_erase hxB)

/-- Theorem 5.12 (Component Isolation — Algebraic Disjoint Decomposition):
    Independent configurations `A ⊥ B` cannot be merged or coupled by any `M5` transition:
    if `A + B →₅ N`, then either `N = A' + B` with `A' ⊥ B` and `A →₅ A'`,
    or `N = A + B'` with `A ⊥ B'` and `B →₅ B'`.
    Established directly on current-state decompositions without history or persistent IDs. -/
theorem component_isolation [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} {A B N : State5 U E C}
    (hOrth : Orthogonal A B)
    (hStep : Step5 ℓ (State5.sum A B) N) :
    (∃ A' : State5 U E C, Orthogonal A' B ∧ N = State5.sum A' B ∧ Step5 ℓ A A') ∨
    (∃ B' : State5 U E C, Orthogonal A B' ∧ N = State5.sum A B' ∧ Step5 ℓ B B') := by
  rcases A with ⟨⟨gA, mA⟩, hValA⟩
  rcases B with ⟨⟨gB, mB⟩, hValB⟩
  rcases N with ⟨⟨gN, mN⟩, hValN⟩
  let sA : State5 U E C := ⟨(gA, mA), hValA⟩
  let sB : State5 U E C := ⟨(gB, mB), hValB⟩
  change RawStep5 ℓ (SharedState.union gA gB, mA.union mB) (gN, mN) at hStep
  cases hStep with
  | @privComp _ _ a d d' hlook hℓ =>
    by_cases haA : a ∈ mA.dom
    · have hNotB : a ∉ mB.dom := hOrth.disjPriv a haA
      have hlookA : mA.lookup a = some d := by
        rw [FinMap.lookup_union_left haA] at hlook; exact hlook
      have hRawA : RawStep5 ℓ (gA, mA) (gA, mA.insert a d') := .privComp hlookA hℓ
      let A' : State5 U E C := ⟨(gA, mA.insert a d'), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := ⟨disjPriv_insert_left hOrth.disjPriv hNotB, hOrth.disjChan⟩
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext rfl (union_insert_left hNotB))
    · have hlookB : mB.lookup a = some d := by
        rw [FinMap.lookup_union_right haA] at hlook; exact hlook
      have hRawB : RawStep5 ℓ (gB, mB) (gB, mB.insert a d') := .privComp hlookB hℓ
      let B' : State5 U E C := ⟨(gB, mB.insert a d'), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := ⟨disjPriv_insert_right hOrth.disjPriv haA, hOrth.disjChan⟩
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext rfl (union_insert_right haA))
  | @write _ _ p a d v hop hlook =>
    by_cases hpA : p.val.chan ∈ gA.L
    · have hopA : gA.o ⟨p.val, hpA⟩ = a := by
        dsimp [SharedState.union] at hop; simp only [hpA, ↓reduceDIte] at hop; exact hop
      have haA : a ∈ mA.dom := hopA ▸ hValA ⟨p.val, hpA⟩
      have hNotB : a ∉ mB.dom := hOrth.disjPriv a haA
      have hlookA : mA.lookup a = some (d + v) := by
        rw [FinMap.lookup_union_left haA] at hlook; exact hlook
      have hhpA : (SharedState.union gA gB).h p = gA.h ⟨p.val, hpA⟩ := by
        dsimp [SharedState.union]; simp only [hpA, ↓reduceDIte]
      have hRawA : RawStep5 ℓ (gA, mA)
          (gA.updatePayload ⟨p.val, hpA⟩ (gA.h ⟨p.val, hpA⟩ + v), mA.insert a d) :=
        .write hopA hlookA
      let A' : State5 U E C :=
        ⟨(gA.updatePayload ⟨p.val, hpA⟩ (gA.h ⟨p.val, hpA⟩ + v), mA.insert a d),
         step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := ⟨disjPriv_insert_left hOrth.disjPriv hNotB, hOrth.disjChan⟩
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      apply Subtype.ext; apply Prod.ext
      · dsimp [State5.sum, A']
        rw [hhpA]
        exact SharedState.updatePayload_union_left gA gB p hpA (gA.h ⟨p.val, hpA⟩ + v)
      · exact union_insert_left hNotB
    · have hpB : p.val.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp p.property with h1 | h2
        · exact absurd h1 hpA
        · exact h2
      have hopB : gB.o ⟨p.val, hpB⟩ = a := by
        dsimp [SharedState.union] at hop; simp only [hpA, ↓reduceDIte] at hop; exact hop
      have haB : a ∈ mB.dom := hopB ▸ hValB ⟨p.val, hpB⟩
      have haNotA : a ∉ mA.dom := fun h => hOrth.disjPriv a h haB
      have hlookB : mB.lookup a = some (d + v) := by
        rw [FinMap.lookup_union_right haNotA] at hlook; exact hlook
      have hhpB : (SharedState.union gA gB).h p = gB.h ⟨p.val, hpB⟩ := by
        dsimp [SharedState.union]; simp only [hpA, ↓reduceDIte]
      have hRawB : RawStep5 ℓ (gB, mB)
          (gB.updatePayload ⟨p.val, hpB⟩ (gB.h ⟨p.val, hpB⟩ + v), mB.insert a d) :=
        .write hopB hlookB
      let B' : State5 U E C :=
        ⟨(gB.updatePayload ⟨p.val, hpB⟩ (gB.h ⟨p.val, hpB⟩ + v), mB.insert a d),
         step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := ⟨disjPriv_insert_right hOrth.disjPriv haNotA, hOrth.disjChan⟩
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      apply Subtype.ext; apply Prod.ext
      · dsimp [State5.sum, B']
        rw [hhpB]
        exact SharedState.updatePayload_union_right gA gB p hpA hpB (gB.h ⟨p.val, hpB⟩ + v)
      · exact union_insert_right haNotA
  | @read _ _ p b u v d hopDual hhp hlook =>
    by_cases hpA : p.val.chan ∈ gA.L
    · have hopDualA : gA.o (Endpoint.dual ⟨p.val, hpA⟩) = b := by
        dsimp [SharedState.union, Endpoint.dual] at hopDual
        simp only [hpA, ↓reduceDIte] at hopDual
        exact hopDual
      have hbA : b ∈ mA.dom := hopDualA ▸ hValA (Endpoint.dual ⟨p.val, hpA⟩)
      have hbNotB : b ∉ mB.dom := hOrth.disjPriv b hbA
      have hlookA : mA.lookup b = some d := by
        rw [FinMap.lookup_union_left hbA] at hlook; exact hlook
      have hhpA : gA.h ⟨p.val, hpA⟩ = u + v := by
        dsimp [SharedState.union] at hhp; simp only [hpA, ↓reduceDIte] at hhp; exact hhp
      have hRawA : RawStep5 ℓ (gA, mA)
          (gA.updatePayload ⟨p.val, hpA⟩ u, mA.insert b (d + v)) :=
        .read hopDualA hhpA hlookA
      let A' : State5 U E C :=
        ⟨(gA.updatePayload ⟨p.val, hpA⟩ u, mA.insert b (d + v)),
         step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := ⟨disjPriv_insert_left hOrth.disjPriv hbNotB, hOrth.disjChan⟩
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext
        (SharedState.updatePayload_union_left gA gB p hpA u)
        (union_insert_left hbNotB))
    · have hpB : p.val.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp p.property with h1 | h2
        · exact absurd h1 hpA
        · exact h2
      have hopDualB : gB.o (Endpoint.dual ⟨p.val, hpB⟩) = b := by
        dsimp [SharedState.union, Endpoint.dual] at hopDual
        simp only [hpA, ↓reduceDIte] at hopDual
        exact hopDual
      have hbB : b ∈ mB.dom := hopDualB ▸ hValB (Endpoint.dual ⟨p.val, hpB⟩)
      have hbNotA : b ∉ mA.dom := fun h => hOrth.disjPriv b h hbB
      have hlookB : mB.lookup b = some d := by
        rw [FinMap.lookup_union_right hbNotA] at hlook; exact hlook
      have hhpB : gB.h ⟨p.val, hpB⟩ = u + v := by
        dsimp [SharedState.union] at hhp; simp only [hpA, ↓reduceDIte] at hhp; exact hhp
      have hRawB : RawStep5 ℓ (gB, mB)
          (gB.updatePayload ⟨p.val, hpB⟩ u, mB.insert b (d + v)) :=
        .read hopDualB hhpB hlookB
      let B' : State5 U E C :=
        ⟨(gB.updatePayload ⟨p.val, hpB⟩ u, mB.insert b (d + v)),
         step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := ⟨disjPriv_insert_right hOrth.disjPriv hbNotA, hOrth.disjChan⟩
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext
        (SharedState.updatePayload_union_right gA gB p hpA hpB u)
        (union_insert_right hbNotA))
  | @chanReduce _ _ e he hoEq hhPos hhNeg =>
    by_cases heA : e ∈ gA.L
    · have heNotB : e ∉ gB.L := hOrth.disjChan e heA
      dsimp [SharedState.union] at hoEq hhPos hhNeg
      simp only [heA, ↓reduceDIte] at hoEq hhPos hhNeg
      have hRawA : RawStep5 ℓ (gA, mA) (gA.removeChannel e, mA) :=
        .chanReduce heA hoEq hhPos hhNeg
      let A' : State5 U E C := ⟨(gA.removeChannel e, mA), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := by
        refine ⟨hOrth.disjPriv, ?_⟩
        intro x hx
        exact hOrth.disjChan x (FinSet.mem_of_mem_erase hx)
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext (SharedState.removeChannel_union_left gA gB e heNotB) rfl)
    · have heB : e ∈ gB.L := by
        rcases FinSet.mem_union.mp he with h1 | h2
        · exact absurd h1 heA
        · exact h2
      dsimp [SharedState.union] at hoEq hhPos hhNeg
      simp only [heA, ↓reduceDIte] at hoEq hhPos hhNeg
      have hRawB : RawStep5 ℓ (gB, mB) (gB.removeChannel e, mB) :=
        .chanReduce heB hoEq hhPos hhNeg
      let B' : State5 U E C := ⟨(gB.removeChannel e, mB), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := by
        refine ⟨hOrth.disjPriv, ?_⟩
        intro x hxA hxB
        exact hOrth.disjChan x hxA (FinSet.mem_of_mem_erase hxB)
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext (SharedState.removeChannel_union_right gA gB e heA) rfl)
  | @execReduce _ _ a ha hEmpty =>
    by_cases haA : a ∈ mA.dom
    · have haNotB : a ∉ mB.dom := hOrth.disjPriv a haA
      have hEmptyA : gA.ownedRefs a = ∅ := by
        ext p
        simp only [FinSet.not_mem_empty, iff_false]
        intro hpOwnA
        rcases SharedState.mem_ownedRefs_iff.mp hpOwnA with ⟨hpA, hopA⟩
        have hpOwnAB : p ∈ (SharedState.union gA gB).ownedRefs a := by
          rw [SharedState.mem_ownedRefs_iff]
          refine ⟨FinSet.mem_union.mpr (Or.inl hpA), ?_⟩
          dsimp [SharedState.union]; simp only [hpA, ↓reduceDIte, hopA]
        rw [hEmpty] at hpOwnAB
        exact FinSet.not_mem_empty p hpOwnAB
      have hRawA : RawStep5 ℓ (gA, mA) (gA, mA.erase a) := .execReduce haA hEmptyA
      let A' : State5 U E C := ⟨(gA, mA.erase a), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := ⟨disjPriv_erase_left hOrth.disjPriv, hOrth.disjChan⟩
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext rfl (union_erase_left haNotB))
    · have haB : a ∈ mB.dom := by
        rw [FinMap.dom_union, FinSet.mem_union] at ha
        rcases ha with h1 | h2
        · exact absurd h1 haA
        · exact h2
      have hEmptyB : gB.ownedRefs a = ∅ := by
        ext p
        simp only [FinSet.not_mem_empty, iff_false]
        intro hpOwnB
        rcases SharedState.mem_ownedRefs_iff.mp hpOwnB with ⟨hpB, hopB⟩
        have hpNotA : p.chan ∉ gA.L := fun h => hOrth.disjChan p.chan h hpB
        have hpOwnAB : p ∈ (SharedState.union gA gB).ownedRefs a := by
          rw [SharedState.mem_ownedRefs_iff]
          refine ⟨FinSet.mem_union.mpr (Or.inr hpB), ?_⟩
          dsimp [SharedState.union]; simp only [hpNotA, ↓reduceDIte, hopB]
        rw [hEmpty] at hpOwnAB
        exact FinSet.not_mem_empty p hpOwnAB
      have hRawB : RawStep5 ℓ (gB, mB) (gB, mB.erase a) := .execReduce haB hEmptyB
      let B' : State5 U E C := ⟨(gB, mB.erase a), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := ⟨disjPriv_erase_right hOrth.disjPriv, hOrth.disjChan⟩
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext rfl (union_erase_right haA))
  | @spawn _ _ a b d v e orient hlook hbFresh heFresh =>
    have hbNotA : b ∉ mA.dom :=
      fun h => hbFresh (by rw [FinMap.dom_union, FinSet.mem_union]; exact Or.inl h)
    have hbNotB : b ∉ mB.dom :=
      fun h => hbFresh (by rw [FinMap.dom_union, FinSet.mem_union]; exact Or.inr h)
    have heNotA : e ∉ gA.L := fun h => heFresh (FinSet.mem_union.mpr (Or.inl h))
    have heNotB : e ∉ gB.L := fun h => heFresh (FinSet.mem_union.mpr (Or.inr h))
    by_cases haA : a ∈ mA.dom
    · have hlookA : mA.lookup a = some (d + v) := by
        rw [FinMap.lookup_union_left haA] at hlook; exact hlook
      have hRawA : RawStep5 ℓ (gA, mA) (gA.addChannelOrient orient e a b, mA.insert b v) :=
        .spawn orient hlookA hbNotA heNotA
      let A' : State5 U E C :=
        ⟨(gA.addChannelOrient orient e a b, mA.insert b v), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := by
        refine ⟨disjPriv_insert_left hOrth.disjPriv hbNotB, ?_⟩
        intro x hx
        cases orient <;> {
          dsimp [A', SharedState.addChannelOrient, SharedState.addChannel] at hx
          rcases FinSet.mem_insert.mp hx with rfl | hxA
          · exact heNotB
          · exact hOrth.disjChan x hxA
        }
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext
        (SharedState.addChannelOrient_union_left gA gB orient e a b heFresh)
        (union_insert_left hbNotB))
    · have hlookB : mB.lookup a = some (d + v) := by
        rw [FinMap.lookup_union_right haA] at hlook; exact hlook
      have hRawB : RawStep5 ℓ (gB, mB) (gB.addChannelOrient orient e a b, mB.insert b v) :=
        .spawn orient hlookB hbNotB heNotB
      let B' : State5 U E C :=
        ⟨(gB.addChannelOrient orient e a b, mB.insert b v), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := by
        refine ⟨disjPriv_insert_right hOrth.disjPriv hbNotA, ?_⟩
        intro x hxA hxB
        cases orient <;> {
          dsimp [B', SharedState.addChannelOrient, SharedState.addChannel] at hxB
          rcases FinSet.mem_insert.mp hxB with rfl | hxB'
          · exact heNotA hxA
          · exact hOrth.disjChan x hxA hxB'
        }
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext
        (SharedState.addChannelOrient_union_right gA gB orient e a b heFresh)
        (union_insert_right hbNotA))
  | @duplicate _ _ a b q f orient hoq hoqd hfFresh =>
    have hfNotA : f ∉ gA.L := fun h => hfFresh (FinSet.mem_union.mpr (Or.inl h))
    have hfNotB : f ∉ gB.L := fun h => hfFresh (FinSet.mem_union.mpr (Or.inr h))
    by_cases hqA : q.val.chan ∈ gA.L
    · dsimp [SharedState.union, Endpoint.dual] at hoq hoqd
      simp only [hqA, ↓reduceDIte] at hoq hoqd
      have hRawA : RawStep5 ℓ (gA, mA) (gA.addChannelOrient orient f a b, mA) :=
        .duplicate (q := ⟨q.val, hqA⟩) orient hoq hoqd hfNotA
      let A' : State5 U E C :=
        ⟨(gA.addChannelOrient orient f a b, mA), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := by
        refine ⟨hOrth.disjPriv, ?_⟩
        intro x hx
        cases orient <;> {
          dsimp [A', SharedState.addChannelOrient, SharedState.addChannel] at hx
          rcases FinSet.mem_insert.mp hx with rfl | hxA
          · exact hfNotB
          · exact hOrth.disjChan x hxA
        }
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext
        (SharedState.addChannelOrient_union_left gA gB orient f a b hfFresh) rfl)
    · have hqB : q.val.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp q.property with h1 | h2
        · exact absurd h1 hqA
        · exact h2
      dsimp [SharedState.union, Endpoint.dual] at hoq hoqd
      simp only [hqA, ↓reduceDIte] at hoq hoqd
      have hRawB : RawStep5 ℓ (gB, mB) (gB.addChannelOrient orient f a b, mB) :=
        .duplicate (q := ⟨q.val, hqB⟩) orient hoq hoqd hfNotB
      let B' : State5 U E C :=
        ⟨(gB.addChannelOrient orient f a b, mB), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := by
        refine ⟨hOrth.disjPriv, ?_⟩
        intro x hxA hxB
        cases orient <;> {
          dsimp [B', SharedState.addChannelOrient, SharedState.addChannel] at hxB
          rcases FinSet.mem_insert.mp hxB with rfl | hxB'
          · exact hfNotA hxA
          · exact hOrth.disjChan x hxA hxB'
        }
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext
        (SharedState.addChannelOrient_union_right gA gB orient f a b hfFresh) rfl)
  | @transfer _ _ a b p q hop hoq hoqd =>
    by_cases hqA : q.val.chan ∈ gA.L
    · dsimp [SharedState.union, Endpoint.dual] at hoq hoqd
      simp only [hqA, ↓reduceDIte] at hoq hoqd
      have haA : a ∈ mA.dom := hoq ▸ hValA ⟨q.val, hqA⟩
      have hpA : p.val.chan ∈ gA.L := by
        by_cases hpInA : p.val.chan ∈ gA.L
        · exact hpInA
        · exfalso
          have hpB : p.val.chan ∈ gB.L := by
            rcases FinSet.mem_union.mp p.property with h1 | h2
            · exact absurd h1 hpInA
            · exact h2
          dsimp [SharedState.union] at hop
          simp only [hpInA, ↓reduceDIte] at hop
          have haB : a ∈ mB.dom := hop ▸ hValB ⟨p.val, hpB⟩
          exact hOrth.disjPriv a haA haB
      dsimp [SharedState.union] at hop
      simp only [hpA, ↓reduceDIte] at hop
      have hRawA : RawStep5 ℓ (gA, mA) (gA.reassign ⟨p.val, hpA⟩ b, mA) :=
        .transfer (q := ⟨q.val, hqA⟩) hop hoq hoqd
      let A' : State5 U E C := ⟨(gA.reassign ⟨p.val, hpA⟩ b, mA), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := ⟨hOrth.disjPriv, hOrth.disjChan⟩
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext (SharedState.reassign_union_left gA gB p hpA b) rfl)
    · have hqB : q.val.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp q.property with h1 | h2
        · exact absurd h1 hqA
        · exact h2
      dsimp [SharedState.union, Endpoint.dual] at hoq hoqd
      simp only [hqA, ↓reduceDIte] at hoq hoqd
      have haB : a ∈ mB.dom := hoq ▸ hValB ⟨q.val, hqB⟩
      have hpNotA : p.val.chan ∉ gA.L := by
        intro hpA
        dsimp [SharedState.union] at hop
        simp only [hpA, ↓reduceDIte] at hop
        have haA : a ∈ mA.dom := hop ▸ hValA ⟨p.val, hpA⟩
        exact hOrth.disjPriv a haA haB
      have hpB : p.val.chan ∈ gB.L := by
        rcases FinSet.mem_union.mp p.property with h1 | h2
        · exact absurd h1 hpNotA
        · exact h2
      dsimp [SharedState.union] at hop
      simp only [hpNotA, ↓reduceDIte] at hop
      have hRawB : RawStep5 ℓ (gB, mB) (gB.reassign ⟨p.val, hpB⟩ b, mB) :=
        .transfer (q := ⟨q.val, hqB⟩) hop hoq hoqd
      let B' : State5 U E C := ⟨(gB.reassign ⟨p.val, hpB⟩ b, mB), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := ⟨hOrth.disjPriv, hOrth.disjChan⟩
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext (SharedState.reassign_union_right gA gB p hpNotA hpB b) rfl)

/-! ## 4. Derived Operations & Additional Corollaries (§5.3) -/

/-- Multi-Step Component Isolation Corollary:
    Along any finite execution `(A + B) →₅* N` from orthogonal `A ⊥ B`, the target decomposes
    as `N = A' + B'` with `A' ⊥ B'`, `A →₅* A'`, and `B →₅* B'`. -/
theorem component_isolation_steps [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} {A B N : State5 U E C}
    (hOrth : Orthogonal A B)
    (hSteps : (machine5 U E ℓ).Steps (State5.sum A B) N) :
    ∃ (A' B' : State5 U E C),
      Orthogonal A' B' ∧ N = State5.sum A' B' ∧
      (machine5 U E ℓ).Steps A A' ∧ (machine5 U E ℓ).Steps B B' := by
  generalize hSrc : State5.sum A B = M at hSteps
  induction hSteps generalizing A B with
  | refl _ =>
    subst hSrc
    exact ⟨A, B, hOrth, rfl, .refl A, .refl B⟩
  | step hFirst _ ih =>
    subst hSrc
    rcases component_isolation hOrth hFirst with
      ⟨A₁, hOrth₁, rfl, hStepA⟩ | ⟨B₁, hOrth₁, rfl, hStepB⟩
    · rcases ih hOrth₁ rfl with ⟨A', B', hOrth', hEq, hStepsA, hStepsB⟩
      exact ⟨A', B', hOrth', hEq, .step hStepA hStepsA, hStepsB⟩
    · rcases ih hOrth₁ rfl with ⟨A', B', hOrth', hEq, hStepsA, hStepsB⟩
      exact ⟨A', B', hOrth', hEq, hStepsA, .step hStepB hStepsB⟩

/-- Corollary 5.13 (Derived Connection):
    If `a ~_p b` and `a ~_q c` with `b ≠ c`, duplicating across `p` and transferring the fresh
    endpoint across `q` constructs a live channel `f` connecting `b` and `c` (`c ~_{f⁺} b` and
    `b ~_{f⁻} c`) in two `M5` steps, without any remote creation primitive. -/
theorem derived_connection [DecidableEq U] [DecidableEq E] [Infinite E] [CommMonoid C]
    (ℓ : C → C → Prop) (s : State5 U E C)
    {a b c : U} {p q : Endpoint s.val.1.L}
    (hp : Connected s.val.1 a p b)
    (hq : Connected s.val.1 a q c)
    (hbc : b ≠ c) :
    ∃ (t : State5 U E C) (f : E) (hf : f ∈ t.val.1.L),
      f ∉ s.val.1.L ∧
      t.val.2 = s.val.2 ∧
      (machine5 U E ℓ).Steps s t ∧
      Connected t.val.1 c ⟨⟨f, .pos⟩, hf⟩ b ∧
      Connected t.val.1 b ⟨⟨f, .neg⟩, hf⟩ c := by
  rcases s with ⟨⟨g, m⟩, hVal⟩
  rcases FinSet.exists_fresh g.L with ⟨f, hfNot⟩
  have hStep1Raw : RawStep5 ℓ (g, m) (g.addChannelOrient .pos f a b, m) :=
    .duplicate .pos hp.1 hp.2.1 hfNot
  let s₁ : State5 U E C :=
    ⟨(g.addChannel f a b, m), step5_preserves_valid hVal hStep1Raw⟩
  have hqIn1 : q.val.chan ∈ (g.addChannel f a b).L :=
    FinSet.mem_insert.mpr (Or.inr q.property)
  let q₁ : Endpoint (g.addChannel f a b).L := ⟨q.val, hqIn1⟩
  have hq1Conn : Connected (g.addChannel f a b) a q₁ c := by
    refine ⟨?_, ?_, hq.2.2⟩
    · dsimp [SharedState.addChannel, q₁]
      simp only [q.property, ↓reduceDIte]
      exact hq.1
    · dsimp [SharedState.addChannel, Endpoint.dual, q₁]
      simp only [q.property, ↓reduceDIte]
      exact hq.2.1
  have hfIn1 : f ∈ (g.addChannel f a b).L := FinSet.mem_insert.mpr (Or.inl rfl)
  let fPos₁ : Endpoint (g.addChannel f a b).L := ⟨⟨f, .pos⟩, hfIn1⟩
  have hfPosOwn : (g.addChannel f a b).o fPos₁ = a := by
    dsimp [SharedState.addChannel, fPos₁]
    simp only [hfNot, ↓reduceDIte]
  have hStep2Raw : RawStep5 ℓ s₁.val ((g.addChannel f a b).reassign fPos₁ c, m) :=
    .transfer hfPosOwn hq1Conn.1 hq1Conn.2.1
  let t : State5 U E C :=
    ⟨((g.addChannel f a b).reassign fPos₁ c, m), step5_preserves_valid s₁.property hStep2Raw⟩
  have hStep1 : (machine5 U E ℓ).Step ⟨(g, m), hVal⟩ s₁ := hStep1Raw
  have hStep2 : (machine5 U E ℓ).Step s₁ t := hStep2Raw
  have hNegNePos : (⟨⟨f, .neg⟩, hfIn1⟩ : Endpoint (g.addChannel f a b).L) ≠ fPos₁ := by
    intro h; injection congrArg Subtype.val h with _ hs; cases hs
  have hPos : t.val.1.o fPos₁ = c := by
    change (if fPos₁ = fPos₁ then c else _) = c
    simp only [↓reduceIte]
  have hNeg : t.val.1.o ⟨⟨f, .neg⟩, hfIn1⟩ = b := by
    change (if (⟨⟨f, .neg⟩, hfIn1⟩ : Endpoint (g.addChannel f a b).L) = fPos₁ then c
            else (g.addChannel f a b).o ⟨⟨f, .neg⟩, hfIn1⟩) = b
    simp only [hNegNePos, ↓reduceIte]
    dsimp [SharedState.addChannel]
    simp only [hfNot, ↓reduceDIte]
  exact ⟨t, f, hfIn1, hfNot, rfl, .step hStep1 (.single hStep2),
    ⟨hPos, hNeg, hbc.symm⟩, ⟨hNeg, hPos, hbc⟩⟩

/-- Empty `M5` configuration `(∅, ∅)`. -/
def emptyState5 {U : Type u} {E : Type v} {C : Type w} : State5 U E C :=
  ⟨({ L := ∅, o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp),
      h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp) }, ∅),
   fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)⟩

/-- Any valid `M5` configuration with `Γ = ∅` necessarily has `L = ∅` and equals `emptyState5`. -/
theorem empty_state5_unique {s : State5 U E C} (hEmptyPriv : s.val.2 = ∅) :
    s = emptyState5 := by
  have hEmptyL : s.val.1.L = ∅ := by
    ext e
    simp only [FinSet.not_mem_empty, iff_false]
    intro he
    have hDom := s.property ⟨⟨e, .pos⟩, he⟩
    rw [hEmptyPriv] at hDom
    exact FinSet.not_mem_empty _ hDom
  apply Subtype.ext; apply Prod.ext
  · apply SharedState.ext' hEmptyL
    · intro p h₁ _; rw [hEmptyL] at h₁; exact False.elim (FinSet.not_mem_empty _ h₁)
    · intro p h₁ _; rw [hEmptyL] at h₁; exact False.elim (FinSet.not_mem_empty _ h₁)
  · exact hEmptyPriv

/-- Corollary 5.14 (Empty Terminal):
    The empty `M5` configuration has no outgoing transition, since standalone allocation is not
    an `M5` rule. -/
theorem empty_terminal [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} :
    ¬ ∃ t : State5 U E C, Step5 ℓ emptyState5 t := by
  rintro ⟨t, hStep⟩
  change RawStep5 ℓ emptyState5.val t.val at hStep
  generalize hs₀ : emptyState5.val = s₀ at hStep
  generalize ht₀ : t.val = t₀ at hStep
  cases hStep with
  | @privComp _ m a _ _ ha _ =>
    have hm : (∅ : FinMap U C) = m := congrArg Prod.snd hs₀
    subst hm; cases ha
  | @write g _ p _ _ _ _ _ =>
    rcases p with ⟨pval, hp⟩
    have hgL : (∅ : FinSet E) = g.L := congrArg (fun x => x.1.L) hs₀
    rw [← hgL] at hp
    exact FinSet.not_mem_empty _ hp
  | @read g _ p _ _ _ _ _ _ _ =>
    rcases p with ⟨pval, hp⟩
    have hgL : (∅ : FinSet E) = g.L := congrArg (fun x => x.1.L) hs₀
    rw [← hgL] at hp
    exact FinSet.not_mem_empty _ hp
  | @chanReduce g _ e he _ _ _ =>
    have hgL : (∅ : FinSet E) = g.L := congrArg (fun x => x.1.L) hs₀
    rw [← hgL] at he
    exact FinSet.not_mem_empty _ he
  | @execReduce _ m a ha _ =>
    have hm : (∅ : FinMap U C) = m := congrArg Prod.snd hs₀
    subst hm
    exact FinSet.not_mem_empty _ ha
  | @spawn _ m a _ _ _ _ _ ha _ _ =>
    have hm : (∅ : FinMap U C) = m := congrArg Prod.snd hs₀
    subst hm; cases ha
  | @duplicate g _ _ _ q _ _ _ _ =>
    rcases q with ⟨qval, hq⟩
    have hgL : (∅ : FinSet E) = g.L := congrArg (fun x => x.1.L) hs₀
    rw [← hgL] at hq
    exact FinSet.not_mem_empty _ hq
  | @transfer g _ _ _ p _ _ _ =>
    rcases p with ⟨pval, hp⟩
    have hgL : (∅ : FinSet E) = g.L := congrArg (fun x => x.1.L) hs₀
    rw [← hgL] at hp
    exact FinSet.not_mem_empty _ hp

end Entelia.Foundation
