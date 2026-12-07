/-
  Entelia Machine Foundation — §5 Capability Channel Machine (M5)
  Source: `spec/foundations.md` §5 (Definitions 5.1–5.3, 5.7; Rules 5.4–5.6;
          Theorems 5.8–5.12; Corollaries 5.13–5.14).

  Sections:
  1. Specification: State5 (`D₅ = D₄`), Context, Connected (`a ~_q b`), RawStep5, Step5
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
    (ho : ∀ (p : Endpoint E) (h₁ : p.channel ∈ g₁.L) (h₂ : p.channel ∈ g₂.L),
      g₁.o ⟨p, h₁⟩ = g₂.o ⟨p, h₂⟩)
    (hh : ∀ (p : Endpoint E) (h₁ : p.channel ∈ g₁.L) (h₂ : p.channel ∈ g₂.L),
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
    (ho : ∀ (p : Endpoint E) (h₁ : p.channel ∈ g₁.L) (h₂ : p.channel ∈ g₂.L),
      g₁.o ⟨p, h₁⟩ = g₂.o ⟨p, h₂⟩)
    (hh : ∀ (p : Endpoint E) (h₁ : p.channel ∈ g₁.L) (h₂ : p.channel ∈ g₂.L),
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
structure Context (E : Type v) (C : Type w) where
  data     : C
  owned    : FinSet (Endpoint E)
  incoming : FinMap (Endpoint E) C

/-- Incoming channel payloads `(h(p̄))_{p ∈ O_a}` indexed by owned references `p ∈ O_a`. -/
def incomingPayloads [DecidableEq U] (g : SharedState U E C) (a : U) : FinMap (Endpoint E) C where
  lookup p :=
    if hp : p.channel ∈ g.L then
      if g.o ⟨p, hp⟩ = a then some (g.h ⟨p.dual, hp⟩) else none
    else none
  finite := by
    rcases (g.ownedEndpoints a).finite with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    intro p hp
    apply hl p
    change p ∈ g.ownedEndpoints a
    rw [SharedState.mem_ownedEndpoints_iff]
    by_cases hL : p.channel ∈ g.L
    · by_cases hoa : g.o ⟨p, hL⟩ = a
      · exact ⟨hL, hoa⟩
      · simp [hL, hoa] at hp
    · simp [hL] at hp

/-- Definition 5.2 (`View_M(a)`): returns `some (d_a, O_a, (h(p̄))_{p ∈ O_a})` if `a ∈ dom(Γ)`. -/
def contextOf [DecidableEq U] (s : State5 U E C) (a : U) : Option (Context E C) :=
  match s.val.2.lookup a with
  | some da => some ⟨da, s.val.1.ownedEndpoints a, incomingPayloads s.val.1 a⟩
  | none    => none

/-- Definition 5.3 (Connection): `a ~_q b ⟺ o(q) = a ∧ o(q̄) = b ∧ a ≠ b`. -/
def Connected (g : SharedState U E C) (a : U) (q : LiveEndpoint g.L) (b : U) : Prop :=
  g.o q = a ∧ g.o (LiveEndpoint.dual q) = b ∧ a ≠ b

/-- Transition rules of `M5` on raw states (§5.2):
    Inherits data rules (4.8–4.10) and reduction rules (4.14–4.15), replacing unrestricted
    allocation/creation/reassignment (4.11–4.13) with local capability rules 5.4–5.6.
    No separate action grammar or interpreter is introduced. -/
inductive RawStep5 {U : Type u} {E : Type v} {C : Type w}
    [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) : RawState4 U E C → RawState4 U E C → Prop where
  /-- Inherited Rule 4.8 (Private computation). -/
  | compute {g : SharedState U E C} {m : FinMap U C} {a : U} {d d' : C} :
      m.lookup a = some d →
      ℓ d d' →
      RawStep5 ℓ (g, m) (g, m.insert a d')
  /-- Inherited Rule 4.9 (Write). -/
  | write {g : SharedState U E C} {m : FinMap U C}
      {p : LiveEndpoint g.L} {a : U} {d v : C} :
      g.o p = a →
      m.lookup a = some (d + v) →
      RawStep5 ℓ (g, m) (g.updatePayload p (g.h p + v), m.insert a d)
  /-- Inherited Rule 4.10 (Read). -/
  | read {g : SharedState U E C} {m : FinMap U C}
      {p : LiveEndpoint g.L} {b : U} {u v d : C} :
      g.o (LiveEndpoint.dual p) = b →
      g.h p = u + v →
      m.lookup b = some d →
      RawStep5 ℓ (g, m) (g.updatePayload p u, m.insert b (d + v))
  /-- Inherited Rule 4.14 (Empty channel reduction). -/
  | close {g : SharedState U E C} {m : FinMap U C} {e : E} (he : e ∈ g.L) :
      g.o ⟨⟨e, .pos⟩, he⟩ = g.o ⟨⟨e, .neg⟩, he⟩ →
      g.h ⟨⟨e, .pos⟩, he⟩ = 0 →
      g.h ⟨⟨e, .neg⟩, he⟩ = 0 →
      RawStep5 ℓ (g, m) (g.removeChannel e, m)
  /-- Inherited Rule 4.15 (Executor reduction). -/
  | terminate {g : SharedState U E C} {m : FinMap U C} {a : U} :
      a ∈ m.dom →
      g.ownedEndpoints a = ∅ →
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
      {a b : U} {q : LiveEndpoint g.L} {f : E} (orient : Sign) :
      g.o q = a →
      g.o (LiveEndpoint.dual q) = b →
      f ∉ g.L →
      RawStep5 ℓ (g, m) (g.addChannelOrient orient f a b, m)
  /-- Rule 5.6 (Endpoint transfer): if `o(p) = o(q) = a` and `b = o(q̄)` (allowing `p = q`
      and `b = a`), reassign `o' = o[p ↦ b]`. -/
  | transfer {g : SharedState U E C} {m : FinMap U C}
      {a b : U} {p q : LiveEndpoint g.L} :
      g.o p = a →
      g.o q = a →
      g.o (LiveEndpoint.dual q) = b →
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
  | compute ha hℓ => exact .compute ha hℓ
  | write ho ha => exact .write ho ha
  | read ho hh hb => exact .read ho hh hb
  | close he ho hp hn => exact .close he ho hp hn
  | terminate ha hempty => exact .terminate ha hempty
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
      refine RawStep4.allocate hb hDisj ?_
      intro _ _
      exact Or.inr ⟨rfl, haDom⟩
    · dsimp [SharedState.addChannelOrient]
      rw [SharedState.addChannel_eq_addChannels]
      refine RawStep4.allocate hb hDisj ?_
      intro _ _
      exact Or.inl ⟨rfl, haDom⟩
  | @duplicate g m a b q f orient hoq hoqd hf =>
    have haDom : a ∈ m.dom := hoq ▸ hValid q
    have hbDom : b ∈ m.dom := hoqd ▸ hValid (LiveEndpoint.dual q)
    cases orient
    · exact RawStep4.createChannel haDom hbDom hf
    · exact RawStep4.createChannel hbDom haDom hf
  | @transfer g m a b p q _ _ hoqd =>
    have hbDom : b ∈ m.dom := hoqd ▸ hValid (LiveEndpoint.dual q)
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
theorem m5_linear_ownership {s : State5 U E C} {a b : U} {p : Endpoint E}
    (ha : Own4 s.val a p) (hb : Own4 s.val b p) : a = b :=
  m4_linear_ownership ha hb

theorem m5_paired_channel_endpoints (s : State5 U E C) {e : E} (he : e ∈ (State4.g s).L) :
    (⟨e, .pos⟩ : Endpoint E) ≠ ⟨e, .neg⟩ ∧
    (∃ a ∈ (State4.privateData s).dom, Own4 s.val a ⟨e, .pos⟩) ∧
    (∃ b ∈ (State4.privateData s).dom, Own4 s.val b ⟨e, .neg⟩) :=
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
  | @compute _ _ a d _ ha _ =>
    refine Or.inr ⟨a, FinMap.mem_dom_iff_exists.mpr ⟨d, ha⟩, ?_⟩
    intro c _ hca; simp [hca]
  | @write _ _ _ a d v _ ha =>
    refine Or.inr ⟨a, FinMap.mem_dom_iff_exists.mpr ⟨d + v, ha⟩, ?_⟩
    intro c _ hca; simp [hca]
  | @read _ _ _ b _ _ d _ _ hb =>
    refine Or.inr ⟨b, FinMap.mem_dom_iff_exists.mpr ⟨d, hb⟩, ?_⟩
    intro c _ hcb; simp [hcb]
  | close _ _ _ _ =>
    exact Or.inl (fun _ _ => rfl)
  | @terminate _ _ a ha _ =>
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
inductive LocalOperation (E : Type v) (C : Type w) where
  | compute   (d' : C)
  | write      (p : Endpoint E) (d v : C)
  | read       (cap : Endpoint E) (u v : C)
  | spawn      (d v : C) (orient : Sign)
  | duplicate  (q : Endpoint E) (orient : Sign)
  | transfer   (p q : Endpoint E)
  | terminate

/-- Enabledness of a local operation `op` at occurrence `a` in valid state `s : State5`. -/
def LocalOperationEnabled [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) (s : State5 U E C) (a : U) : LocalOperation E C → Prop
  | .compute d' =>
      ∃ d, s.val.2.lookup a = some d ∧ ℓ d d' ∧
        RawStep5 ℓ s.val (s.val.1, s.val.2.insert a d')
  | .write p d v =>
      ∃ hp : p.channel ∈ s.val.1.L,
        s.val.1.o ⟨p, hp⟩ = a ∧ s.val.2.lookup a = some (d + v) ∧
        RawStep5 ℓ s.val
          (s.val.1.updatePayload ⟨p, hp⟩ (s.val.1.h ⟨p, hp⟩ + v), s.val.2.insert a d)
  | .read cap u v =>
      ∃ (hcap : cap.channel ∈ s.val.1.L) (d : C),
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
      ∃ (hq : q.channel ∈ s.val.1.L) (f : E),
        s.val.1.o ⟨q, hq⟩ = a ∧ f ∉ s.val.1.L ∧
        RawStep5 ℓ s.val
          (s.val.1.addChannelOrient orient f a (s.val.1.o (LiveEndpoint.dual ⟨q, hq⟩)), s.val.2)
  | .transfer p q =>
      ∃ (hp : p.channel ∈ s.val.1.L) (hq : q.channel ∈ s.val.1.L),
        s.val.1.o ⟨p, hp⟩ = a ∧ s.val.1.o ⟨q, hq⟩ = a ∧
        RawStep5 ℓ s.val (s.val.1.reassign ⟨p, hp⟩ (s.val.1.o (LiveEndpoint.dual ⟨q, hq⟩)), s.val.2)
  | .terminate =>
      a ∈ s.val.2.dom ∧ s.val.1.ownedEndpoints a = ∅ ∧
        RawStep5 ℓ s.val (s.val.1, s.val.2.erase a)

/-- Key View-Characterization Lemma: in any valid `M5` state `s`, reference `q` connects `a`
    to some distinct neighbor (`∃ c, a ~_q c`) iff `q ∈ O_a ∧ q̄ ∉ O_a`. -/
theorem connected_exists_iff_ownedEndpoints [DecidableEq U]
    (s : State5 U E C) (a : U) (q : Endpoint E) :
    (∃ (hq : q.channel ∈ s.val.1.L) (c : U), Connected s.val.1 a ⟨q, hq⟩ c) ↔
      (q ∈ s.val.1.ownedEndpoints a ∧ q.dual ∉ s.val.1.ownedEndpoints a) := by
  constructor
  · rintro ⟨hq, c, hoq, hoqd, hac⟩
    refine ⟨?_, ?_⟩
    · rw [SharedState.mem_ownedEndpoints_iff]; exact ⟨hq, hoq⟩
    · intro hDualOwn
      rw [SharedState.mem_ownedEndpoints_iff] at hDualOwn
      rcases hDualOwn with ⟨hqd, hoqd'⟩
      have hSub : (⟨q.dual, hqd⟩ : LiveEndpoint s.val.1.L) = LiveEndpoint.dual ⟨q, hq⟩ :=
        Subtype.ext rfl
      rw [hSub, hoqd] at hoqd'
      exact hac hoqd'.symm
  · rintro ⟨hqOwn, hqDualNot⟩
    rw [SharedState.mem_ownedEndpoints_iff] at hqOwn
    rcases hqOwn with ⟨hq, hoq⟩
    refine ⟨hq, s.val.1.o (LiveEndpoint.dual ⟨q, hq⟩), hoq, rfl, ?_⟩
    intro heq
    apply hqDualNot
    rw [SharedState.mem_ownedEndpoints_iff]
    exact ⟨hq, heq.symm⟩

private theorem localOperationEnabled_iff_context [DecidableEq U] [DecidableEq E]
    [Infinite U] [Infinite E] [CommMonoid C]
    {ℓ : C → C → Prop} {s : State5 U E C} {a : U} {vw : Context E C}
    (hView : contextOf s a = some vw) (op : LocalOperation E C) :
    LocalOperationEnabled ℓ s a op ↔
      match op with
      | .compute d'       => ℓ vw.data d'
      | .write p d v       => p ∈ vw.owned ∧ vw.data = d + v
      | .read cap u v      => vw.incoming.lookup cap = some (u + v)
      | .spawn d v _       => vw.data = d + v
      | .duplicate q _     => q ∈ vw.owned
      | .transfer p q      => p ∈ vw.owned ∧ q ∈ vw.owned
      | .terminate        => vw.owned = ∅ := by
  dsimp [contextOf] at hView
  cases hlook : s.val.2.lookup a with
  | none => rw [hlook] at hView; cases hView
  | some da =>
    rw [hlook] at hView
    injection hView with hvw
    subst hvw
    cases op with
    | compute d' =>
      dsimp [LocalOperationEnabled]
      constructor
      · rintro ⟨d, hd, hℓ, _⟩
        rw [hlook] at hd; injection hd with hd'; subst hd'; exact hℓ
      · intro hℓ
        exact ⟨da, hlook, hℓ, .compute hlook hℓ⟩
    | write p d v =>
      dsimp [LocalOperationEnabled]
      constructor
      · rintro ⟨hp, hop, hd, _⟩
        rw [hlook] at hd; injection hd with hd'
        exact ⟨SharedState.mem_ownedEndpoints_iff.mpr ⟨hp, hop⟩, hd'⟩
      · rintro ⟨hpOwn, hdv⟩
        rcases SharedState.mem_ownedEndpoints_iff.mp hpOwn with ⟨hp, hop⟩
        have hlook' : s.val.2.lookup a = some (d + v) := hdv ▸ hlook
        exact ⟨hp, hop, hlook', .write hop hlook'⟩
    | read cap u v =>
      dsimp [LocalOperationEnabled]
      constructor
      · rintro ⟨hcap, _, hocap, hhdual, _, _⟩
        change (if hp : cap.channel ∈ s.val.1.L then
                  if s.val.1.o ⟨cap, hp⟩ = a then some (s.val.1.h ⟨cap.dual, hp⟩) else none
                else none) = some (u + v)
        simp only [hcap, hocap, ↓reduceDIte, ↓reduceIte, hhdual]
      · intro hinc
        change (if hp : cap.channel ∈ s.val.1.L then
                  if s.val.1.o ⟨cap, hp⟩ = a then some (s.val.1.h ⟨cap.dual, hp⟩) else none
                else none) = some (u + v) at hinc
        by_cases hcap : cap.channel ∈ s.val.1.L
        · by_cases hocap : s.val.1.o ⟨cap, hcap⟩ = a
          · simp only [hcap, hocap, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hinc
            have hdual_dual :
                LiveEndpoint.dual (⟨cap.dual, hcap⟩ : LiveEndpoint s.val.1.L) = ⟨cap, hcap⟩ := by
              apply Subtype.ext; simp
            have hocap' : s.val.1.o (LiveEndpoint.dual ⟨cap.dual, hcap⟩) = a := by
              rwa [hdual_dual]
            exact ⟨hcap, da, hocap, hinc, hlook, .read hocap' hinc hlook⟩
          · simp [hcap, hocap] at hinc
        · simp [hcap] at hinc
    | spawn d v orient =>
      dsimp [LocalOperationEnabled]
      constructor
      · rintro ⟨_, _, hd, _, _, _⟩
        rw [hlook] at hd; injection hd
      · intro hdv
        rcases FinMap.exists_fresh s.val.2 with ⟨b, hb⟩
        rcases FinSet.exists_fresh s.val.1.L with ⟨e, he⟩
        have hlook' : s.val.2.lookup a = some (d + v) := hdv ▸ hlook
        exact ⟨b, e, hlook', hb, he, .spawn orient hlook' hb he⟩
    | duplicate q orient =>
      dsimp [LocalOperationEnabled]
      constructor
      · rintro ⟨hq, _, hoq, _, _⟩
        exact SharedState.mem_ownedEndpoints_iff.mpr ⟨hq, hoq⟩
      · intro hqOwn
        rcases SharedState.mem_ownedEndpoints_iff.mp hqOwn with ⟨hq, hoq⟩
        rcases FinSet.exists_fresh s.val.1.L with ⟨f, hf⟩
        exact ⟨hq, f, hoq, hf, .duplicate orient hoq rfl hf⟩
    | transfer p q =>
      dsimp [LocalOperationEnabled]
      constructor
      · rintro ⟨hp, hq, hop, hoq, _⟩
        exact ⟨SharedState.mem_ownedEndpoints_iff.mpr ⟨hp, hop⟩,
          SharedState.mem_ownedEndpoints_iff.mpr ⟨hq, hoq⟩⟩
      · rintro ⟨hpOwn, hqOwn⟩
        rcases SharedState.mem_ownedEndpoints_iff.mp hpOwn with ⟨hp, hop⟩
        rcases SharedState.mem_ownedEndpoints_iff.mp hqOwn with ⟨hq, hoq⟩
        exact ⟨hp, hq, hop, hoq, .transfer hop hoq rfl⟩
    | terminate =>
      dsimp [LocalOperationEnabled]
      have haDom : a ∈ s.val.2.dom := FinMap.mem_dom_iff_exists.mpr ⟨da, hlook⟩
      constructor
      · rintro ⟨_, hempty, _⟩; exact hempty
      · intro hempty
        exact ⟨haDom, hempty, .terminate haDom hempty⟩

/-- Theorem (Local-View Sufficiency, Definition 5.2):
    If `View_M(a) = View_N(b)` (for live occurrences `a` in `M` and `b` in `N`), then every
    local operation has identical enabledness at `(M, a)` and `(N, b)`. -/
theorem context_sufficiency [DecidableEq U] [DecidableEq E]
    [Infinite U] [Infinite E] [CommMonoid C]
    {ℓ : C → C → Prop} {M N : State5 U E C} {a b : U} {vw : Context E C}
    (hM : contextOf M a = some vw) (hN : contextOf N b = some vw)
    (op : LocalOperation E C) :
    LocalOperationEnabled ℓ M a op ↔ LocalOperationEnabled ℓ N b op := by
  rw [localOperationEnabled_iff_context hM op, localOperationEnabled_iff_context hN op]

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
      ((∃ q : LiveEndpoint s.val.1.L, Connected s.val.1 x q y ∨ Connected s.val.1 y q x) ∨
       (x = y ∧ ∃ q : LiveEndpoint s.val.1.L,
          s.val.1.o q = x ∧ s.val.1.o (LiveEndpoint.dual q) = x))) := by
  rcases s with ⟨⟨g, m⟩, _⟩
  rcases t with ⟨⟨g', m'⟩, _⟩
  change RawStep5 ℓ (g, m) (g', m') at hStep
  dsimp at hNotOld hNew ⊢
  cases hStep with
  | compute _ _ => exact absurd hNew hNotOld
  | write _ _ => exact absurd hNew hNotOld
  | read _ _ _ => exact absurd hNew hNotOld
  | close _ _ _ _ =>
    exact absurd (FinSet.mem_of_mem_erase hNew) hNotOld
  | terminate _ _ => exact absurd hNew hNotOld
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
    (hStep : Step5 ℓ s t) {p : Endpoint E}
    (hOld : p.channel ∈ s.val.1.L) (hNew : p.channel ∈ t.val.1.L)
    (hMoved : t.val.1.o ⟨p, hNew⟩ ≠ s.val.1.o ⟨p, hOld⟩) :
    ∃ q : LiveEndpoint s.val.1.L,
      Connected s.val.1 (s.val.1.o ⟨p, hOld⟩) q (t.val.1.o ⟨p, hNew⟩) := by
  rcases s with ⟨⟨g, m⟩, _⟩
  rcases t with ⟨⟨g', m'⟩, _⟩
  change RawStep5 ℓ (g, m) (g', m') at hStep
  dsimp at hOld hNew hMoved ⊢
  cases hStep with
  | compute _ _ => exact absurd rfl hMoved
  | write _ _ => exact absurd rfl hMoved
  | read _ _ _ => exact absurd rfl hMoved
  | close _ _ _ _ => exact absurd rfl hMoved
  | terminate _ _ => exact absurd rfl hMoved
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
    by_cases hp : (⟨p, hNew⟩ : LiveEndpoint g.L) = p₀
    · simp only [hp, ↓reduceIte, hop₀] at hMoved ⊢
      exact ⟨q, hoq, hoqd, fun h => hMoved h.symm⟩
    · simp [hp] at hMoved

/-! ### 3.E Disjoint-Configuration Component Isolation (Theorem 5.12) -/

/-- Orthogonality `A ⊥ B` of two `M5` configurations: disjoint occurrence domains and disjoint
    channel sets (hence zero cross-channels by `D₅` validity). -/
structure Orthogonal (A B : State5 U E C) : Prop where
  disjointPrivate : FinMap.Disjoint A.val.2 B.val.2
  disjointChannels : FinSet.Disjoint A.val.1.L B.val.1.L

theorem Orthogonal.symm {A B : State5 U E C} (h : Orthogonal A B) : Orthogonal B A where
  disjointPrivate := h.disjointPrivate.symm
  disjointChannels := h.disjointChannels.symm

/-- Left-biased union of shared channel tables; represents disjoint union whenever `L_A ∩ L_B = ∅`. -/
def SharedState.union (gA gB : SharedState U E C) : SharedState U E C where
  L := gA.L ∪ gB.L
  o := fun ⟨p, hp⟩ =>
    if hA : p.channel ∈ gA.L then gA.o ⟨p, hA⟩
    else
      have hB : p.channel ∈ gB.L := by
        rcases FinSet.mem_union.mp hp with h1 | h2
        · exact absurd h1 hA
        · exact h2
      gB.o ⟨p, hB⟩
  h := fun ⟨p, hp⟩ =>
    if hA : p.channel ∈ gA.L then gA.h ⟨p, hA⟩
    else
      have hB : p.channel ∈ gB.L := by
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
    by_cases hA : p.channel ∈ gA.L
    · have hNotB : p.channel ∉ gB.L := hDisj p.channel hA
      simp only [hA, hNotB, ↓reduceDIte]
    · have hB : p.channel ∈ gB.L := by
        rcases FinSet.mem_union.mp h₁ with hL | hR
        · exact absurd hL hA
        · exact hR
      simp only [hA, hB, ↓reduceDIte]
  · intro p h₁ _
    dsimp [SharedState.union]
    by_cases hA : p.channel ∈ gA.L
    · have hNotB : p.channel ∉ gB.L := hDisj p.channel hA
      simp only [hA, hNotB, ↓reduceDIte]
    · have hB : p.channel ∈ gB.L := by
        rcases FinSet.mem_union.mp h₁ with hL | hR
        · exact absurd hL hA
        · exact hR
      simp only [hA, hB, ↓reduceDIte]

private theorem updatePayload_union_left [DecidableEq E]
    (gA gB : SharedState U E C) (p : LiveEndpoint (gA.L ∪ gB.L)) (hpA : p.val.channel ∈ gA.L) (c : C) :
    (SharedState.union gA gB).updatePayload p c =
      SharedState.union (gA.updatePayload ⟨p.val, hpA⟩ c) gB := by
  apply SharedState.ext'
  · rfl
  · intro q _ _
    dsimp [updatePayload, SharedState.union]
    by_cases hqA : q.channel ∈ gA.L <;> simp only [hqA, ↓reduceDIte]
  · intro q h₁ _
    dsimp [updatePayload, SharedState.union]
    by_cases hqA : q.channel ∈ gA.L
    · simp only [hqA, ↓reduceDIte]
      by_cases hqp : q = p.val
      · subst hqp
        have hs1 : (⟨p.val, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) = p := Subtype.ext rfl
        have hs2 : (⟨p.val, hqA⟩ : LiveEndpoint gA.L) = ⟨p.val, hpA⟩ := Subtype.ext rfl
        simp only [hs1, hs2, ↓reduceIte]
      · have hne1 : (⟨q, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) ≠ p :=
          fun h => hqp (congrArg Subtype.val h)
        have hne2 : (⟨q, hqA⟩ : LiveEndpoint gA.L) ≠ ⟨p.val, hpA⟩ :=
          fun h => hqp (congrArg Subtype.val h)
        simp only [hne1, hne2, ↓reduceIte]
    · have hne1 : (⟨q, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) ≠ p := by
        intro h; apply hqA; rw [congrArg (fun x => x.val.channel) h]; exact hpA
      simp only [hqA, hne1, ↓reduceDIte, ↓reduceIte]

private theorem updatePayload_union_right [DecidableEq E]
    (gA gB : SharedState U E C) (p : LiveEndpoint (gA.L ∪ gB.L))
    (hpNotA : p.val.channel ∉ gA.L) (hpB : p.val.channel ∈ gB.L) (c : C) :
    (SharedState.union gA gB).updatePayload p c =
      SharedState.union gA (gB.updatePayload ⟨p.val, hpB⟩ c) := by
  apply SharedState.ext'
  · rfl
  · intro q _ _
    rfl
  · intro q h₁ h₂
    dsimp [updatePayload, SharedState.union]
    by_cases hqA : q.channel ∈ gA.L
    · have hne1 : (⟨q, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) ≠ p := by
        intro h; apply hpNotA; rw [← congrArg (fun x => x.val.channel) h]; exact hqA
      simp only [hqA, hne1, ↓reduceDIte, ↓reduceIte]
    · simp only [hqA, ↓reduceDIte]
      have hqB : q.channel ∈ gB.L := by
        rcases FinSet.mem_union.mp h₂ with hL | hR
        · exact absurd hL hqA
        · exact hR
      by_cases hqp : q = p.val
      · subst hqp
        have hs1 : (⟨p.val, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) = p := Subtype.ext rfl
        have hs2 : (⟨p.val, hqB⟩ : LiveEndpoint gB.L) = ⟨p.val, hpB⟩ := Subtype.ext rfl
        simp only [hs1, hs2, ↓reduceIte]
      · have hne1 : (⟨q, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) ≠ p :=
          fun h => hqp (congrArg Subtype.val h)
        have hne2 : (⟨q, hqB⟩ : LiveEndpoint gB.L) ≠ ⟨p.val, hpB⟩ :=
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
    have hqNe : q.channel ≠ e := (FinSet.mem_erase.mp h₁).1
    by_cases hqA : q.channel ∈ gA.L
    · have hqAErase : q.channel ∈ gA.L.erase e := FinSet.mem_erase.mpr ⟨hqNe, hqA⟩
      simp only [hqA, hqAErase, ↓reduceDIte]
    · have hqNotAErase : q.channel ∉ gA.L.erase e := fun h => hqA (FinSet.mem_of_mem_erase h)
      simp only [hqA, hqNotAErase, ↓reduceDIte]
  · intro q h₁ _
    dsimp [removeChannel, SharedState.union]
    have hqNe : q.channel ≠ e := (FinSet.mem_erase.mp h₁).1
    by_cases hqA : q.channel ∈ gA.L
    · have hqAErase : q.channel ∈ gA.L.erase e := FinSet.mem_erase.mpr ⟨hqNe, hqA⟩
      simp only [hqA, hqAErase, ↓reduceDIte]
    · have hqNotAErase : q.channel ∉ gA.L.erase e := fun h => hqA (FinSet.mem_of_mem_erase h)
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
    by_cases hqe : q.channel = e
    · subst hqe
      have hInIns : q.channel ∈ gA.L.insert q.channel := FinSet.mem_insert.mpr (Or.inl rfl)
      simp only [heFresh, hInIns, heNotA, ↓reduceDIte]
    · by_cases hqA : q.channel ∈ gA.L
      · have hqAB : q.channel ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inl hqA)
        have hInIns : q.channel ∈ gA.L.insert e := FinSet.mem_insert.mpr (Or.inr hqA)
        simp only [hqAB, hqA, hInIns, ↓reduceDIte]
      · have hqB : q.channel ∈ gB.L := by
          rcases FinSet.mem_insert.mp h₁ with hEq | hU
          · exact absurd hEq hqe
          · rcases FinSet.mem_union.mp hU with hL | hR
            · exact absurd hL hqA
            · exact hR
        have hqAB : q.channel ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inr hqB)
        have hNotIns : q.channel ∉ gA.L.insert e := by
          intro h; rcases FinSet.mem_insert.mp h with hEq | hL
          · exact hqe hEq
          · exact hqA hL
        simp only [hqAB, hqA, hNotIns, ↓reduceDIte]
  · intro q h₁ _
    dsimp [addChannel, SharedState.union]
    by_cases hqe : q.channel = e
    · subst hqe
      have hInIns : q.channel ∈ gA.L.insert q.channel := FinSet.mem_insert.mpr (Or.inl rfl)
      simp only [heFresh, hInIns, heNotA, ↓reduceDIte]
    · by_cases hqA : q.channel ∈ gA.L
      · have hqAB : q.channel ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inl hqA)
        have hInIns : q.channel ∈ gA.L.insert e := FinSet.mem_insert.mpr (Or.inr hqA)
        simp only [hqAB, hqA, hInIns, ↓reduceDIte]
      · have hqB : q.channel ∈ gB.L := by
          rcases FinSet.mem_insert.mp h₁ with hEq | hU
          · exact absurd hEq hqe
          · rcases FinSet.mem_union.mp hU with hL | hR
            · exact absurd hL hqA
            · exact hR
        have hqAB : q.channel ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inr hqB)
        have hNotIns : q.channel ∉ gA.L.insert e := by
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
    by_cases hqe : q.channel = e
    · subst hqe
      simp only [heFresh, heNotA, heNotB, ↓reduceDIte]
    · by_cases hqA : q.channel ∈ gA.L
      · have hqAB : q.channel ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inl hqA)
        simp only [hqAB, hqA, ↓reduceDIte]
      · have hqB : q.channel ∈ gB.L := by
          rcases FinSet.mem_insert.mp h₁ with hEq | hU
          · exact absurd hEq hqe
          · rcases FinSet.mem_union.mp hU with hL | hR
            · exact absurd hL hqA
            · exact hR
        have hqAB : q.channel ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inr hqB)
        simp only [hqAB, hqA, hqB, ↓reduceDIte]
  · intro q h₁ _
    dsimp [addChannel, SharedState.union]
    by_cases hqe : q.channel = e
    · subst hqe
      simp only [heFresh, heNotA, heNotB, ↓reduceDIte]
    · by_cases hqA : q.channel ∈ gA.L
      · have hqAB : q.channel ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inl hqA)
        simp only [hqAB, hqA, ↓reduceDIte]
      · have hqB : q.channel ∈ gB.L := by
          rcases FinSet.mem_insert.mp h₁ with hEq | hU
          · exact absurd hEq hqe
          · rcases FinSet.mem_union.mp hU with hL | hR
            · exact absurd hL hqA
            · exact hR
        have hqAB : q.channel ∈ gA.L ∪ gB.L := FinSet.mem_union.mpr (Or.inr hqB)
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
    (gA gB : SharedState U E C) (p : LiveEndpoint (gA.L ∪ gB.L)) (hpA : p.val.channel ∈ gA.L) (b : U) :
    (SharedState.union gA gB).reassign p b =
      SharedState.union (gA.reassign ⟨p.val, hpA⟩ b) gB := by
  apply SharedState.ext'
  · rfl
  · intro r h₁ _
    dsimp [reassign, SharedState.union]
    by_cases hrA : r.channel ∈ gA.L
    · simp only [hrA, ↓reduceDIte]
      by_cases hrp : r = p.val
      · subst hrp
        have hs1 : (⟨p.val, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) = p := Subtype.ext rfl
        have hs2 : (⟨p.val, hrA⟩ : LiveEndpoint gA.L) = ⟨p.val, hpA⟩ := Subtype.ext rfl
        simp only [hs1, hs2, ↓reduceIte]
      · have hne1 : (⟨r, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) ≠ p :=
          fun h => hrp (congrArg Subtype.val h)
        have hne2 : (⟨r, hrA⟩ : LiveEndpoint gA.L) ≠ ⟨p.val, hpA⟩ :=
          fun h => hrp (congrArg Subtype.val h)
        simp only [hne1, hne2, ↓reduceIte]
    · have hne1 : (⟨r, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) ≠ p := by
        intro h; apply hrA; rw [congrArg (fun x => x.val.channel) h]; exact hpA
      simp only [hrA, hne1, ↓reduceDIte, ↓reduceIte]
  · intro r _ _
    dsimp [reassign, SharedState.union]
    by_cases hrA : r.channel ∈ gA.L <;> simp only [hrA, ↓reduceDIte]

private theorem reassign_union_right [DecidableEq E]
    (gA gB : SharedState U E C) (p : LiveEndpoint (gA.L ∪ gB.L))
    (hpNotA : p.val.channel ∉ gA.L) (hpB : p.val.channel ∈ gB.L) (b : U) :
    (SharedState.union gA gB).reassign p b =
      SharedState.union gA (gB.reassign ⟨p.val, hpB⟩ b) := by
  apply SharedState.ext'
  · rfl
  · intro r h₁ h₂
    dsimp [reassign, SharedState.union]
    by_cases hrA : r.channel ∈ gA.L
    · have hne1 : (⟨r, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) ≠ p := by
        intro h; apply hpNotA; rw [← congrArg (fun x => x.val.channel) h]; exact hrA
      simp only [hrA, hne1, ↓reduceDIte, ↓reduceIte]
    · simp only [hrA, ↓reduceDIte]
      have hrB : r.channel ∈ gB.L := by
        rcases FinSet.mem_union.mp h₂ with hL | hR
        · exact absurd hL hrA
        · exact hR
      by_cases hrp : r = p.val
      · subst hrp
        have hs1 : (⟨p.val, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) = p := Subtype.ext rfl
        have hs2 : (⟨p.val, hrB⟩ : LiveEndpoint gB.L) = ⟨p.val, hpB⟩ := Subtype.ext rfl
        simp only [hs1, hs2, ↓reduceIte]
      · have hne1 : (⟨r, h₁⟩ : LiveEndpoint (gA.L ∪ gB.L)) ≠ p :=
          fun h => hrp (congrArg Subtype.val h)
        have hne2 : (⟨r, hrB⟩ : LiveEndpoint gB.L) ≠ ⟨p.val, hpB⟩ :=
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
    by_cases hA : p.channel ∈ A.val.1.L
    · simp only [hA, ↓reduceDIte, FinMap.dom_union, FinSet.mem_union]
      exact Or.inl (A.property ⟨p, hA⟩)
    · simp only [hA, ↓reduceDIte, FinMap.dom_union, FinSet.mem_union]
      have hB : p.channel ∈ B.val.1.L := by
        rcases FinSet.mem_union.mp hp with h1 | h2
        · exact absurd h1 hA
        · exact h2
      exact Or.inr (B.property ⟨p, hB⟩)⟩

/-- Commutativity of `A + B` for orthogonal configurations `A ⊥ B`. -/
theorem State5.sum_comm {A B : State5 U E C} (hOrth : Orthogonal A B) :
    State5.sum A B = State5.sum B A := by
  apply Subtype.ext
  exact Prod.ext (SharedState.union_comm hOrth.disjointChannels)
    (FinMap.union_comm_of_disjoint hOrth.disjointPrivate)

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

private theorem disjoint_insert_left [DecidableEq U] {mA mB : FinMap U C} {a : U} {v : C}
    (hDisj : FinMap.Disjoint mA mB) (hNotB : a ∉ mB.dom) :
    FinMap.Disjoint (mA.insert a v) mB := by
  intro x hx
  rw [FinMap.dom_insert, FinSet.mem_insert] at hx
  rcases hx with rfl | hxA
  · exact hNotB
  · exact hDisj x hxA

private theorem disjoint_insert_right [DecidableEq U] {mA mB : FinMap U C} {a : U} {v : C}
    (hDisj : FinMap.Disjoint mA mB) (hNotA : a ∉ mA.dom) :
    FinMap.Disjoint mA (mB.insert a v) := by
  intro x hxA hxB
  rw [FinMap.dom_insert, FinSet.mem_insert] at hxB
  rcases hxB with rfl | hxB'
  · exact hNotA hxA
  · exact hDisj x hxA hxB'

private theorem disjoint_erase_left [DecidableEq U] {mA mB : FinMap U C} {a : U}
    (hDisj : FinMap.Disjoint mA mB) :
    FinMap.Disjoint (mA.erase a) mB := by
  intro x hx
  rw [FinMap.dom_erase] at hx
  exact hDisj x (FinSet.mem_of_mem_erase hx)

private theorem disjoint_erase_right [DecidableEq U] {mA mB : FinMap U C} {a : U}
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
  | @compute _ _ a d d' hlook hℓ =>
    by_cases haA : a ∈ mA.dom
    · have hNotB : a ∉ mB.dom := hOrth.disjointPrivate a haA
      have hlookA : mA.lookup a = some d := by
        rw [FinMap.lookup_union_left haA] at hlook; exact hlook
      have hRawA : RawStep5 ℓ (gA, mA) (gA, mA.insert a d') := .compute hlookA hℓ
      let A' : State5 U E C := ⟨(gA, mA.insert a d'), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := ⟨disjoint_insert_left hOrth.disjointPrivate hNotB, hOrth.disjointChannels⟩
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext rfl (union_insert_left hNotB))
    · have hlookB : mB.lookup a = some d := by
        rw [FinMap.lookup_union_right haA] at hlook; exact hlook
      have hRawB : RawStep5 ℓ (gB, mB) (gB, mB.insert a d') := .compute hlookB hℓ
      let B' : State5 U E C := ⟨(gB, mB.insert a d'), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := ⟨disjoint_insert_right hOrth.disjointPrivate haA, hOrth.disjointChannels⟩
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext rfl (union_insert_right haA))
  | @write _ _ p a d v hop hlook =>
    by_cases hpA : p.val.channel ∈ gA.L
    · have hopA : gA.o ⟨p.val, hpA⟩ = a := by
        dsimp [SharedState.union] at hop; simp only [hpA, ↓reduceDIte] at hop; exact hop
      have haA : a ∈ mA.dom := hopA ▸ hValA ⟨p.val, hpA⟩
      have hNotB : a ∉ mB.dom := hOrth.disjointPrivate a haA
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
      have hOrth' : Orthogonal A' sB := ⟨disjoint_insert_left hOrth.disjointPrivate hNotB, hOrth.disjointChannels⟩
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      apply Subtype.ext; apply Prod.ext
      · dsimp [State5.sum, A']
        rw [hhpA]
        exact SharedState.updatePayload_union_left gA gB p hpA (gA.h ⟨p.val, hpA⟩ + v)
      · exact union_insert_left hNotB
    · have hpB : p.val.channel ∈ gB.L := by
        rcases FinSet.mem_union.mp p.property with h1 | h2
        · exact absurd h1 hpA
        · exact h2
      have hopB : gB.o ⟨p.val, hpB⟩ = a := by
        dsimp [SharedState.union] at hop; simp only [hpA, ↓reduceDIte] at hop; exact hop
      have haB : a ∈ mB.dom := hopB ▸ hValB ⟨p.val, hpB⟩
      have haNotA : a ∉ mA.dom := fun h => hOrth.disjointPrivate a h haB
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
      have hOrth' : Orthogonal sA B' := ⟨disjoint_insert_right hOrth.disjointPrivate haNotA, hOrth.disjointChannels⟩
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      apply Subtype.ext; apply Prod.ext
      · dsimp [State5.sum, B']
        rw [hhpB]
        exact SharedState.updatePayload_union_right gA gB p hpA hpB (gB.h ⟨p.val, hpB⟩ + v)
      · exact union_insert_right haNotA
  | @read _ _ p b u v d hopDual hhp hlook =>
    by_cases hpA : p.val.channel ∈ gA.L
    · have hopDualA : gA.o (LiveEndpoint.dual ⟨p.val, hpA⟩) = b := by
        dsimp [SharedState.union, LiveEndpoint.dual] at hopDual
        simp only [hpA, ↓reduceDIte] at hopDual
        exact hopDual
      have hbA : b ∈ mA.dom := hopDualA ▸ hValA (LiveEndpoint.dual ⟨p.val, hpA⟩)
      have hbNotB : b ∉ mB.dom := hOrth.disjointPrivate b hbA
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
      have hOrth' : Orthogonal A' sB := ⟨disjoint_insert_left hOrth.disjointPrivate hbNotB, hOrth.disjointChannels⟩
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext
        (SharedState.updatePayload_union_left gA gB p hpA u)
        (union_insert_left hbNotB))
    · have hpB : p.val.channel ∈ gB.L := by
        rcases FinSet.mem_union.mp p.property with h1 | h2
        · exact absurd h1 hpA
        · exact h2
      have hopDualB : gB.o (LiveEndpoint.dual ⟨p.val, hpB⟩) = b := by
        dsimp [SharedState.union, LiveEndpoint.dual] at hopDual
        simp only [hpA, ↓reduceDIte] at hopDual
        exact hopDual
      have hbB : b ∈ mB.dom := hopDualB ▸ hValB (LiveEndpoint.dual ⟨p.val, hpB⟩)
      have hbNotA : b ∉ mA.dom := fun h => hOrth.disjointPrivate b h hbB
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
      have hOrth' : Orthogonal sA B' := ⟨disjoint_insert_right hOrth.disjointPrivate hbNotA, hOrth.disjointChannels⟩
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext
        (SharedState.updatePayload_union_right gA gB p hpA hpB u)
        (union_insert_right hbNotA))
  | @close _ _ e he hoEq hhPos hhNeg =>
    by_cases heA : e ∈ gA.L
    · have heNotB : e ∉ gB.L := hOrth.disjointChannels e heA
      dsimp [SharedState.union] at hoEq hhPos hhNeg
      simp only [heA, ↓reduceDIte] at hoEq hhPos hhNeg
      have hRawA : RawStep5 ℓ (gA, mA) (gA.removeChannel e, mA) :=
        .close heA hoEq hhPos hhNeg
      let A' : State5 U E C := ⟨(gA.removeChannel e, mA), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := by
        refine ⟨hOrth.disjointPrivate, ?_⟩
        intro x hx
        exact hOrth.disjointChannels x (FinSet.mem_of_mem_erase hx)
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext (SharedState.removeChannel_union_left gA gB e heNotB) rfl)
    · have heB : e ∈ gB.L := by
        rcases FinSet.mem_union.mp he with h1 | h2
        · exact absurd h1 heA
        · exact h2
      dsimp [SharedState.union] at hoEq hhPos hhNeg
      simp only [heA, ↓reduceDIte] at hoEq hhPos hhNeg
      have hRawB : RawStep5 ℓ (gB, mB) (gB.removeChannel e, mB) :=
        .close heB hoEq hhPos hhNeg
      let B' : State5 U E C := ⟨(gB.removeChannel e, mB), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := by
        refine ⟨hOrth.disjointPrivate, ?_⟩
        intro x hxA hxB
        exact hOrth.disjointChannels x hxA (FinSet.mem_of_mem_erase hxB)
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext (SharedState.removeChannel_union_right gA gB e heA) rfl)
  | @terminate _ _ a ha hEmpty =>
    by_cases haA : a ∈ mA.dom
    · have haNotB : a ∉ mB.dom := hOrth.disjointPrivate a haA
      have hEmptyA : gA.ownedEndpoints a = ∅ := by
        ext p
        simp only [FinSet.not_mem_empty, iff_false]
        intro hpOwnA
        rcases SharedState.mem_ownedEndpoints_iff.mp hpOwnA with ⟨hpA, hopA⟩
        have hpOwnAB : p ∈ (SharedState.union gA gB).ownedEndpoints a := by
          rw [SharedState.mem_ownedEndpoints_iff]
          refine ⟨FinSet.mem_union.mpr (Or.inl hpA), ?_⟩
          dsimp [SharedState.union]; simp only [hpA, ↓reduceDIte, hopA]
        rw [hEmpty] at hpOwnAB
        exact FinSet.not_mem_empty p hpOwnAB
      have hRawA : RawStep5 ℓ (gA, mA) (gA, mA.erase a) := .terminate haA hEmptyA
      let A' : State5 U E C := ⟨(gA, mA.erase a), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := ⟨disjoint_erase_left hOrth.disjointPrivate, hOrth.disjointChannels⟩
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext rfl (union_erase_left haNotB))
    · have haB : a ∈ mB.dom := by
        rw [FinMap.dom_union, FinSet.mem_union] at ha
        rcases ha with h1 | h2
        · exact absurd h1 haA
        · exact h2
      have hEmptyB : gB.ownedEndpoints a = ∅ := by
        ext p
        simp only [FinSet.not_mem_empty, iff_false]
        intro hpOwnB
        rcases SharedState.mem_ownedEndpoints_iff.mp hpOwnB with ⟨hpB, hopB⟩
        have hpNotA : p.channel ∉ gA.L := fun h => hOrth.disjointChannels p.channel h hpB
        have hpOwnAB : p ∈ (SharedState.union gA gB).ownedEndpoints a := by
          rw [SharedState.mem_ownedEndpoints_iff]
          refine ⟨FinSet.mem_union.mpr (Or.inr hpB), ?_⟩
          dsimp [SharedState.union]; simp only [hpNotA, ↓reduceDIte, hopB]
        rw [hEmpty] at hpOwnAB
        exact FinSet.not_mem_empty p hpOwnAB
      have hRawB : RawStep5 ℓ (gB, mB) (gB, mB.erase a) := .terminate haB hEmptyB
      let B' : State5 U E C := ⟨(gB, mB.erase a), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := ⟨disjoint_erase_right hOrth.disjointPrivate, hOrth.disjointChannels⟩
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
        refine ⟨disjoint_insert_left hOrth.disjointPrivate hbNotB, ?_⟩
        intro x hx
        cases orient <;> {
          dsimp [A', SharedState.addChannelOrient, SharedState.addChannel] at hx
          rcases FinSet.mem_insert.mp hx with rfl | hxA
          · exact heNotB
          · exact hOrth.disjointChannels x hxA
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
        refine ⟨disjoint_insert_right hOrth.disjointPrivate hbNotA, ?_⟩
        intro x hxA hxB
        cases orient <;> {
          dsimp [B', SharedState.addChannelOrient, SharedState.addChannel] at hxB
          rcases FinSet.mem_insert.mp hxB with rfl | hxB'
          · exact heNotA hxA
          · exact hOrth.disjointChannels x hxA hxB'
        }
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext
        (SharedState.addChannelOrient_union_right gA gB orient e a b heFresh)
        (union_insert_right hbNotA))
  | @duplicate _ _ a b q f orient hoq hoqd hfFresh =>
    have hfNotA : f ∉ gA.L := fun h => hfFresh (FinSet.mem_union.mpr (Or.inl h))
    have hfNotB : f ∉ gB.L := fun h => hfFresh (FinSet.mem_union.mpr (Or.inr h))
    by_cases hqA : q.val.channel ∈ gA.L
    · dsimp [SharedState.union, LiveEndpoint.dual] at hoq hoqd
      simp only [hqA, ↓reduceDIte] at hoq hoqd
      have hRawA : RawStep5 ℓ (gA, mA) (gA.addChannelOrient orient f a b, mA) :=
        .duplicate (q := ⟨q.val, hqA⟩) orient hoq hoqd hfNotA
      let A' : State5 U E C :=
        ⟨(gA.addChannelOrient orient f a b, mA), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := by
        refine ⟨hOrth.disjointPrivate, ?_⟩
        intro x hx
        cases orient <;> {
          dsimp [A', SharedState.addChannelOrient, SharedState.addChannel] at hx
          rcases FinSet.mem_insert.mp hx with rfl | hxA
          · exact hfNotB
          · exact hOrth.disjointChannels x hxA
        }
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext
        (SharedState.addChannelOrient_union_left gA gB orient f a b hfFresh) rfl)
    · have hqB : q.val.channel ∈ gB.L := by
        rcases FinSet.mem_union.mp q.property with h1 | h2
        · exact absurd h1 hqA
        · exact h2
      dsimp [SharedState.union, LiveEndpoint.dual] at hoq hoqd
      simp only [hqA, ↓reduceDIte] at hoq hoqd
      have hRawB : RawStep5 ℓ (gB, mB) (gB.addChannelOrient orient f a b, mB) :=
        .duplicate (q := ⟨q.val, hqB⟩) orient hoq hoqd hfNotB
      let B' : State5 U E C :=
        ⟨(gB.addChannelOrient orient f a b, mB), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := by
        refine ⟨hOrth.disjointPrivate, ?_⟩
        intro x hxA hxB
        cases orient <;> {
          dsimp [B', SharedState.addChannelOrient, SharedState.addChannel] at hxB
          rcases FinSet.mem_insert.mp hxB with rfl | hxB'
          · exact hfNotA hxA
          · exact hOrth.disjointChannels x hxA hxB'
        }
      refine Or.inr ⟨B', hOrth', ?_, hRawB⟩
      exact Subtype.ext (Prod.ext
        (SharedState.addChannelOrient_union_right gA gB orient f a b hfFresh) rfl)
  | @transfer _ _ a b p q hop hoq hoqd =>
    by_cases hqA : q.val.channel ∈ gA.L
    · dsimp [SharedState.union, LiveEndpoint.dual] at hoq hoqd
      simp only [hqA, ↓reduceDIte] at hoq hoqd
      have haA : a ∈ mA.dom := hoq ▸ hValA ⟨q.val, hqA⟩
      have hpA : p.val.channel ∈ gA.L := by
        by_cases hpInA : p.val.channel ∈ gA.L
        · exact hpInA
        · exfalso
          have hpB : p.val.channel ∈ gB.L := by
            rcases FinSet.mem_union.mp p.property with h1 | h2
            · exact absurd h1 hpInA
            · exact h2
          dsimp [SharedState.union] at hop
          simp only [hpInA, ↓reduceDIte] at hop
          have haB : a ∈ mB.dom := hop ▸ hValB ⟨p.val, hpB⟩
          exact hOrth.disjointPrivate a haA haB
      dsimp [SharedState.union] at hop
      simp only [hpA, ↓reduceDIte] at hop
      have hRawA : RawStep5 ℓ (gA, mA) (gA.reassign ⟨p.val, hpA⟩ b, mA) :=
        .transfer (q := ⟨q.val, hqA⟩) hop hoq hoqd
      let A' : State5 U E C := ⟨(gA.reassign ⟨p.val, hpA⟩ b, mA), step5_preserves_valid hValA hRawA⟩
      have hOrth' : Orthogonal A' sB := ⟨hOrth.disjointPrivate, hOrth.disjointChannels⟩
      refine Or.inl ⟨A', hOrth', ?_, hRawA⟩
      exact Subtype.ext (Prod.ext (SharedState.reassign_union_left gA gB p hpA b) rfl)
    · have hqB : q.val.channel ∈ gB.L := by
        rcases FinSet.mem_union.mp q.property with h1 | h2
        · exact absurd h1 hqA
        · exact h2
      dsimp [SharedState.union, LiveEndpoint.dual] at hoq hoqd
      simp only [hqA, ↓reduceDIte] at hoq hoqd
      have haB : a ∈ mB.dom := hoq ▸ hValB ⟨q.val, hqB⟩
      have hpNotA : p.val.channel ∉ gA.L := by
        intro hpA
        dsimp [SharedState.union] at hop
        simp only [hpA, ↓reduceDIte] at hop
        have haA : a ∈ mA.dom := hop ▸ hValA ⟨p.val, hpA⟩
        exact hOrth.disjointPrivate a haA haB
      have hpB : p.val.channel ∈ gB.L := by
        rcases FinSet.mem_union.mp p.property with h1 | h2
        · exact absurd h1 hpNotA
        · exact h2
      dsimp [SharedState.union] at hop
      simp only [hpNotA, ↓reduceDIte] at hop
      have hRawB : RawStep5 ℓ (gB, mB) (gB.reassign ⟨p.val, hpB⟩ b, mB) :=
        .transfer (q := ⟨q.val, hqB⟩) hop hoq hoqd
      let B' : State5 U E C := ⟨(gB.reassign ⟨p.val, hpB⟩ b, mB), step5_preserves_valid hValB hRawB⟩
      have hOrth' : Orthogonal sA B' := ⟨hOrth.disjointPrivate, hOrth.disjointChannels⟩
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
    {a b c : U} {p q : LiveEndpoint s.val.1.L}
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
  have hqIn1 : q.val.channel ∈ (g.addChannel f a b).L :=
    FinSet.mem_insert.mpr (Or.inr q.property)
  let q₁ : LiveEndpoint (g.addChannel f a b).L := ⟨q.val, hqIn1⟩
  have hq1Conn : Connected (g.addChannel f a b) a q₁ c := by
    refine ⟨?_, ?_, hq.2.2⟩
    · dsimp [SharedState.addChannel, q₁]
      simp only [q.property, ↓reduceDIte]
      exact hq.1
    · dsimp [SharedState.addChannel, LiveEndpoint.dual, q₁]
      simp only [q.property, ↓reduceDIte]
      exact hq.2.1
  have hfIn1 : f ∈ (g.addChannel f a b).L := FinSet.mem_insert.mpr (Or.inl rfl)
  let fPos₁ : LiveEndpoint (g.addChannel f a b).L := ⟨⟨f, .pos⟩, hfIn1⟩
  have hfPosOwn : (g.addChannel f a b).o fPos₁ = a := by
    dsimp [SharedState.addChannel, fPos₁]
    simp only [hfNot, ↓reduceDIte]
  have hStep2Raw : RawStep5 ℓ s₁.val ((g.addChannel f a b).reassign fPos₁ c, m) :=
    .transfer hfPosOwn hq1Conn.1 hq1Conn.2.1
  let t : State5 U E C :=
    ⟨((g.addChannel f a b).reassign fPos₁ c, m), step5_preserves_valid s₁.property hStep2Raw⟩
  have hStep1 : (machine5 U E ℓ).Step ⟨(g, m), hVal⟩ s₁ := hStep1Raw
  have hStep2 : (machine5 U E ℓ).Step s₁ t := hStep2Raw
  have hNegNePos : (⟨⟨f, .neg⟩, hfIn1⟩ : LiveEndpoint (g.addChannel f a b).L) ≠ fPos₁ := by
    intro h; injection congrArg Subtype.val h with _ hs; cases hs
  have hPos : t.val.1.o fPos₁ = c := by
    change (if fPos₁ = fPos₁ then c else _) = c
    simp only [↓reduceIte]
  have hNeg : t.val.1.o ⟨⟨f, .neg⟩, hfIn1⟩ = b := by
    change (if (⟨⟨f, .neg⟩, hfIn1⟩ : LiveEndpoint (g.addChannel f a b).L) = fPos₁ then c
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
  | @compute _ m a _ _ ha _ =>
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
  | @close g _ e he _ _ _ =>
    have hgL : (∅ : FinSet E) = g.L := congrArg (fun x => x.1.L) hs₀
    rw [← hgL] at he
    exact FinSet.not_mem_empty _ he
  | @terminate _ m a ha _ =>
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
