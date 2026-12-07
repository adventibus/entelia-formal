/-
  Entelia Machine Foundation — §4 Channel Machine (M4)
  Source: `spec/foundations.md` §4 (Definitions 4.1–4.7; Rules 4.8–4.15;
          Convention 4.16; Theorem 4.17).

  Sections:
  1. Specification: References, SharedState, RawState4, Valid4, State4 (D₄), RawStep4, Step4
  2. Validity Preservation: `step4_preserves_valid` (`Valid4(s) ∧ s →₄ t ⟹ Valid4(t)`)
  3. Refinement: Theorem 4.17 (`M4 ≼_{i₄} M3` via `Subtype.val : D₄ ↪ D₃`)
  4. Characteristic Structural Guarantees:
     - Resource Algebra Correctness (4.2)
     - Linear Ownership & Paired Channel Coordinates (4.4, 4.5)
     - Data-Space Decomposition `C^{R_M} ≃ ∏_{a,b∈A} E_{ab}` (4.6)
     - Directed Access Safety & Uniform Write / Complementary Read (4.7, 4.9, 4.10)
-/

import Entelia.Foundation.Preliminaries
import Entelia.Foundation.M3_PrivateMachine

namespace Entelia.Foundation

/-! ## 1. Specification -/

/-- Endpoint polarity `Σ = {+, -}` (Definition 4.3). -/
inductive Sign where
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr

namespace Sign

/-- Complementary sign `-σ`. -/
def flip : Sign → Sign
  | .pos => .neg
  | .neg => .pos

@[simp] theorem flip_flip (s : Sign) : s.flip.flip = s := by
  cases s <;> rfl

theorem flip_ne_self (s : Sign) : s.flip ≠ s := by
  cases s <;> decide

end Sign

/-- Definition 4.3 (References): `Endpoint = E × Σ`, `p = e^σ`, `p̄ = e^{-σ}`. -/
structure Endpoint (E : Type v) where
  channel : E
  sign : Sign
  deriving DecidableEq, Repr

namespace Endpoint

/-- Complementary reference `p̄ = e^{-σ}`. -/
def dual (p : Endpoint E) : Endpoint E :=
  ⟨p.channel, p.sign.flip⟩

@[simp] theorem dual_channel (p : Endpoint E) : p.dual.channel = p.channel := rfl
@[simp] theorem dual_sign (p : Endpoint E) : p.dual.sign = p.sign.flip := rfl

@[simp] theorem dual_dual (p : Endpoint E) : p.dual.dual = p := by
  cases p; simp [dual]

theorem dual_ne_self (p : Endpoint E) : p.dual ≠ p := by
  intro h
  have hs := congrArg Endpoint.sign h
  exact Sign.flip_ne_self p.sign hs

theorem dual_injective : Function.Injective (@Endpoint.dual E) := by
  intro p q h
  have := congrArg Endpoint.dual h
  simpa using this

end Endpoint

/-- Live endpoint coordinate `p ∈ P_L = L × Σ` (Definition 4.4). -/
abbrev LiveEndpoint {E : Type v} (L : FinSet E) := { p : Endpoint E // p.channel ∈ L }

namespace LiveEndpoint

/-- Complementary live endpoint `p̄ ∈ P_L`. -/
def dual {L : FinSet E} (p : LiveEndpoint L) : LiveEndpoint L :=
  ⟨p.val.dual, p.property⟩

@[simp] theorem dual_val {L : FinSet E} (p : LiveEndpoint L) :
    (LiveEndpoint.dual p).val = p.val.dual := rfl

@[simp] theorem dual_dual {L : FinSet E} (p : LiveEndpoint L) :
    LiveEndpoint.dual (LiveEndpoint.dual p) = p := by
  apply Subtype.ext; simp

theorem dual_ne_self {L : FinSet E} (p : LiveEndpoint L) :
    LiveEndpoint.dual p ≠ p := by
  intro h
  exact Endpoint.dual_ne_self p.val (congrArg Subtype.val h)

end LiveEndpoint

/-- Definition 4.4 (Shared state): `g = (L, o, h)` with `L ⊆_fin E`, `o : P_L → U`, `h : P_L → C`. -/
structure SharedState (U : Type u) (E : Type v) (C : Type w) where
  L : FinSet E
  o : LiveEndpoint L → U
  h : LiveEndpoint L → C

namespace SharedState

/-- Update a single channel resource payload `h[p ↦ c]`. -/
def updatePayload [DecidableEq E] (g : SharedState U E C)
    (p : LiveEndpoint g.L) (c : C) : SharedState U E C where
  L := g.L
  o := g.o
  h q := if q = p then c else g.h q

/-- Reassign ownership of a single live endpoint `o[p ↦ b]` (Rule 4.13 / Rule 5.6). -/
def reassign [DecidableEq E] (g : SharedState U E C)
    (p : LiveEndpoint g.L) (b : U) : SharedState U E C where
  L := g.L
  o q := if q = p then b else g.o q
  h := g.h

/-- Introduce one fresh channel `e` with `o(e⁺) = aPos`, `o(e⁻) = aNeg`, `h(e⁺) = h(e⁻) = 0_C`. -/
def addChannel [DecidableEq E] [Zero C] (g : SharedState U E C)
    (e : E) (aPos aNeg : U) : SharedState U E C where
  L := g.L.insert e
  o := fun ⟨p, _⟩ =>
    if hOld : p.channel ∈ g.L then g.o ⟨p, hOld⟩
    else match p.sign with
      | .pos => aPos
      | .neg => aNeg
  h := fun ⟨p, _⟩ =>
    if hOld : p.channel ∈ g.L then g.h ⟨p, hOld⟩
    else 0

/-- Introduce a finite set `F` of fresh channels with zero-initialized payloads (Rule 4.11). -/
def addChannels [Zero C] (g : SharedState U E C)
    (F : FinSet E) (newO : LiveEndpoint F → U) : SharedState U E C where
  L := F ∪ g.L
  o := fun ⟨p, hp⟩ =>
    if hOld : p.channel ∈ g.L then g.o ⟨p, hOld⟩
    else
      have hF : p.channel ∈ F := by
        rcases FinSet.mem_union.mp hp with hF | hL
        · exact hF
        · exact absurd hL hOld
      newO ⟨p, hF⟩
  h := fun ⟨p, _⟩ =>
    if hOld : p.channel ∈ g.L then g.h ⟨p, hOld⟩
    else 0

/-- Remove a live channel `e` and both of its endpoint entries (Rule 4.14). -/
def removeChannel [DecidableEq E] (g : SharedState U E C) (e : E) : SharedState U E C where
  L := g.L.erase e
  o := fun ⟨p, hp⟩ => g.o ⟨p, FinSet.mem_of_mem_erase hp⟩
  h := fun ⟨p, hp⟩ => g.h ⟨p, FinSet.mem_of_mem_erase hp⟩

/-- `addChannel` is the singleton `F = {e}` specialization of `addChannels`. -/
theorem addChannel_eq_addChannels [DecidableEq E] [Zero C]
    (g : SharedState U E C) (e : E) (aPos aNeg : U) :
    g.addChannel e aPos aNeg =
      g.addChannels (FinSet.single e)
        (fun ⟨p, _⟩ => match p.sign with | .pos => aPos | .neg => aNeg) := by
  have hL : g.L.insert e = FinSet.single e ∪ g.L := by
    ext x; simp
  cases g with | mk L o h =>
  dsimp [addChannel, addChannels]
  -- `L.insert e` and `FinSet.single e ∪ L` have definitionally equal `mem` functions,
  -- and only differ in proof-irrelevant `finite` fields.
  congr 1

/-- Finite set `O_a = o⁻¹(a)` of live references owned by occurrence `a` (Definition 4.5). -/
def ownedEndpoints [DecidableEq U] (g : SharedState U E C) (a : U) : FinSet (Endpoint E) where
  mem p :=
    if hp : p.channel ∈ g.L then decide (g.o ⟨p, hp⟩ = a) else false
  finite := by
    rcases g.L.finite with ⟨chans, hchans⟩
    refine ⟨chans.flatMap (fun e => [⟨e, .pos⟩, ⟨e, .neg⟩]), ?_⟩
    intro p hp
    split at hp
    · next hInL =>
      have he := hchans p.channel hInL
      rw [List.mem_flatMap]
      refine ⟨p.channel, he, ?_⟩
      cases p with | mk c s =>
      cases s <;> simp
    · cases hp

@[simp] theorem mem_ownedEndpoints_iff [DecidableEq U] {g : SharedState U E C} {a : U} {p : Endpoint E} :
    p ∈ g.ownedEndpoints a ↔ ∃ hp : p.channel ∈ g.L, g.o ⟨p, hp⟩ = a := by
  change (if hp : p.channel ∈ g.L then decide (g.o ⟨p, hp⟩ = a) else false) = true ↔ _
  by_cases hp : p.channel ∈ g.L
  · simp [hp, decide_eq_true_eq]
  · simp [hp]

end SharedState

/-- Raw (pre-validity) state `(g, Γ)` of `M4`. -/
abbrev RawState4 (U : Type u) (E : Type v) (C : Type w) :=
  SharedState U E C × FinMap U C

/-- Definition 4.5 (Validity): `im(o) ⊆ dom(Γ)` — every live endpoint owner exists in `Γ`. -/
def Valid4 (s : RawState4 U E C) : Prop :=
  ∀ p : LiveEndpoint s.1.L, s.1.o p ∈ s.2.dom

/-- Definition 4.5 (State space `D₄`): valid pairs `(g, Γ)` with `im(o) ⊆ dom(Γ)`. -/
abbrev State4 (U : Type u) (E : Type v) (C : Type w) :=
  { s : RawState4 U E C // Valid4 s }

namespace State4

abbrev g (s : State4 U E C) : SharedState U E C := s.val.1
abbrev privateData (s : State4 U E C) : FinMap U C := s.val.2
theorem valid (s : State4 U E C) : Valid4 s.val := s.property

theorem ext {s₁ s₂ : State4 U E C} (hg : s₁.g = s₂.g) (hp : s₁.privateData = s₂.privateData) :
    s₁ = s₂ := by
  apply Subtype.ext
  exact Prod.ext hg hp

end State4

/-- Ownership predicate `Own(a, p)` on raw states (`p ∈ P_L` and `o(p) = a`). -/
def Own4 (s : RawState4 U E C) (a : U) (p : Endpoint E) : Prop :=
  ∃ hp : p.channel ∈ s.1.L, s.1.o ⟨p, hp⟩ = a

/-- Rules 4.8–4.15 on raw states `(g, Γ)` (`spec/foundations.md` §4.3–§4.4).
    Defined over `RawState4` so validity preservation is proved explicitly as a theorem,
    never disguised inside dependent types. -/
inductive RawStep4 {U : Type u} {E : Type v} {C : Type w}
    [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) : RawState4 U E C → RawState4 U E C → Prop where
  /-- Rule 4.8 (Private computation): `(d, d') ∈ ℓ ⟹ a[d] →₄ a[d']`. -/
  | compute {g : SharedState U E C} {m : FinMap U C} {a : U} {d d' : C} :
      m.lookup a = some d →
      ℓ d d' →
      RawStep4 ℓ (g, m) (g, m.insert a d')
  /-- Rule 4.9 (Write): for `o(p) = a`, `a[d + v] + p[u] →₄ a[d] + p[u + v]`.
      Uniform in the existing outgoing buffer `u = g.h p`. -/
  | write {g : SharedState U E C} {m : FinMap U C}
      {p : LiveEndpoint g.L} {a : U} {d v : C} :
      g.o p = a →
      m.lookup a = some (d + v) →
      RawStep4 ℓ (g, m) (g.updatePayload p (g.h p + v), m.insert a d)
  /-- Rule 4.10 (Read): for `o(p̄) = b`, `p[u + v] + b[d] →₄ p[u] + b[d + v]`. -/
  | read {g : SharedState U E C} {m : FinMap U C}
      {p : LiveEndpoint g.L} {b : U} {u v d : C} :
      g.o (LiveEndpoint.dual p) = b →
      g.h p = u + v →
      m.lookup b = some d →
      RawStep4 ℓ (g, m) (g.updatePayload p u, m.insert b (d + v))
  /-- Rule 4.11 (Allocation): add fresh `b[v]` and optional fresh channels `F` between `b`
      and existing occurrences in `dom(m)`, with new channel resources initialized to `0_C`. -/
  | allocate {g : SharedState U E C} {m : FinMap U C}
      {b : U} {v : C} {F : FinSet E} {newO : LiveEndpoint F → U} :
      b ∉ m.dom →
      FinSet.Disjoint F g.L →
      (∀ e (he : e ∈ F),
        (newO ⟨⟨e, .pos⟩, he⟩ = b ∧ newO ⟨⟨e, .neg⟩, he⟩ ∈ m.dom) ∨
        (newO ⟨⟨e, .neg⟩, he⟩ = b ∧ newO ⟨⟨e, .pos⟩, he⟩ ∈ m.dom)) →
      RawStep4 ℓ (g, m) (g.addChannels F newO, m.insert b v)
  /-- Rule 4.12 (Channel creation): for existing `a, b` (possibly `a = b`), add fresh `e` with
      `o(e⁺) = a`, `o(e⁻) = b`, `h(e⁺) = h(e⁻) = 0_C`. -/
  | createChannel {g : SharedState U E C} {m : FinMap U C} {a b : U} {e : E} :
      a ∈ m.dom →
      b ∈ m.dom →
      e ∉ g.L →
      RawStep4 ℓ (g, m) (g.addChannel e a b, m)
  /-- Rule 4.13 (Endpoint reassignment): for live `p` and existing `b`, `o' = o[p ↦ b]`. -/
  | reassign {g : SharedState U E C} {m : FinMap U C} {p : LiveEndpoint g.L} {b : U} :
      b ∈ m.dom →
      RawStep4 ℓ (g, m) (g.reassign p b, m)
  /-- Rule 4.14 (Empty channel reduction): if `o(e⁺) = o(e⁻)` and `h(e⁺) = h(e⁻) = 0_C`,
      remove `e` from `L` and both entries from `o, h`. -/
  | close {g : SharedState U E C} {m : FinMap U C} {e : E} (he : e ∈ g.L) :
      g.o ⟨⟨e, .pos⟩, he⟩ = g.o ⟨⟨e, .neg⟩, he⟩ →
      g.h ⟨⟨e, .pos⟩, he⟩ = 0 →
      g.h ⟨⟨e, .neg⟩, he⟩ = 0 →
      RawStep4 ℓ (g, m) (g.removeChannel e, m)
  /-- Rule 4.15 (Executor reduction): if `O_a = ∅`, remove `a[d_a]` from `Γ`. -/
  | terminate {g : SharedState U E C} {m : FinMap U C} {a : U} :
      a ∈ m.dom →
      g.ownedEndpoints a = ∅ →
      RawStep4 ℓ (g, m) (g, m.erase a)

/-! ## 2. Validity Preservation -/

/-- Theorem (Raw-State Validity Preservation for `M4`):
    Every `M4` rule preserves `Valid4` (`im(o) ⊆ dom(Γ)`). -/
theorem step4_preserves_valid [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} {s t : RawState4 U E C}
    (hValid : Valid4 s) (hStep : RawStep4 ℓ s t) : Valid4 t := by
  cases hStep with
  | compute _ _ =>
    intro p
    simp [FinMap.dom_insert, hValid p]
  | write _ _ =>
    intro p
    simp [SharedState.updatePayload, FinMap.dom_insert, hValid p]
  | read _ _ _ =>
    intro p
    simp [SharedState.updatePayload, FinMap.dom_insert, hValid p]
  | @allocate g m b v F newO _ _ hLink =>
    intro ⟨p, hp⟩
    dsimp [SharedState.addChannels]
    by_cases hOld : p.channel ∈ g.L
    · simp only [hOld, ↓reduceDIte, FinMap.dom_insert, FinSet.mem_insert]
      exact Or.inr (hValid ⟨p, hOld⟩)
    · simp only [hOld, ↓reduceDIte, FinMap.dom_insert, FinSet.mem_insert]
      have hF : p.channel ∈ F := by
        rcases FinSet.mem_union.mp hp with hF | hL
        · exact hF
        · exact absurd hL hOld
      rcases hLink p.channel hF with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
      · cases p with | mk ch sg =>
        cases sg
        · exact Or.inl hpos
        · exact Or.inr hneg
      · cases p with | mk ch sg =>
        cases sg
        · exact Or.inr hpos
        · exact Or.inl hneg
  | @createChannel g m a b e ha hb _ =>
    intro ⟨p, hp⟩
    dsimp [SharedState.addChannel]
    by_cases hOld : p.channel ∈ g.L
    · simp only [hOld, ↓reduceDIte]
      exact hValid ⟨p, hOld⟩
    · simp only [hOld, ↓reduceDIte]
      cases p.sign
      · exact ha
      · exact hb
  | @reassign g m p₀ b hb =>
    intro q
    dsimp [SharedState.reassign]
    split
    · exact hb
    · exact hValid q
  | close he _ _ _ =>
    intro ⟨p, hp⟩
    exact hValid ⟨p, FinSet.mem_of_mem_erase hp⟩
  | @terminate g m a _ hEmpty =>
    intro p
    have hInDom : g.o p ∈ m.dom := hValid p
    have hNe : g.o p ≠ a := by
      intro heq
      have hOwn : p.val ∈ g.ownedEndpoints a := by
        rw [SharedState.mem_ownedEndpoints_iff]
        exact ⟨p.property, heq⟩
      rw [hEmpty] at hOwn
      exact FinSet.not_mem_empty p.val hOwn
    simp [FinMap.dom_erase, hNe, hInDom]

/-- Convention 4.16: `→₄` lifted to valid states `D₄`. -/
def Step4 [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) (s t : State4 U E C) : Prop :=
  RawStep4 ℓ s.val t.val

/-- M4 packaged as a `StateMachine` on `D₄`. -/
def machine4 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) : StateMachine (State4 U E C) where
  δ := Step4 ℓ

/-! ## 3. Refinement (`M4 ≼ M3`, Theorem 4.17) -/

/-- State inclusion `i₄ : D₄ ↪ D₃` into `G₃ × FinMap(U, C)` with `G₃ = SharedState U E C`. -/
def embed4to3 : State4 U E C → State3 (SharedState U E C) U C :=
  Subtype.val

theorem embed4to3_injective : Function.Injective (@embed4to3 U E C) :=
  fun _ _ h => Subtype.ext h

/-- Compatible `M3` common relations `(χ₃, β₀, β, ε)` whose rule-tuple envelope realizes `M4`
    (Theorem 4.17). -/
def relations3Of4 [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) : PrivateRelations (SharedState U E C) C where
  χ := fun (g, d) (g', d') =>
    -- Rule 4.8: private computation
    (g' = g ∧ ℓ d d') ∨
    -- Rule 4.9: write to a channel coordinate
    (∃ (p : LiveEndpoint g.L) (v : C), d = d' + v ∧ g' = g.updatePayload p (g.h p + v)) ∨
    -- Rule 4.10: read from a channel coordinate
    (∃ (p : LiveEndpoint g.L) (u v : C), g.h p = u + v ∧ d' = d + v ∧ g' = g.updatePayload p u) ∨
    -- Rules 4.12–4.14: global topology / channel reduction leaving selected private value unchanged
    (d' = d ∧ (
      (∃ (a b : U) (e : E), e ∉ g.L ∧ g' = g.addChannel e a b) ∨
      (∃ (p : LiveEndpoint g.L) (b : U), g' = g.reassign p b) ∨
      (∃ (e : E) (he : e ∈ g.L),
        g.o ⟨⟨e, .pos⟩, he⟩ = g.o ⟨⟨e, .neg⟩, he⟩ ∧
        g.h ⟨⟨e, .pos⟩, he⟩ = 0 ∧
        g.h ⟨⟨e, .neg⟩, he⟩ = 0 ∧
        g' = g.removeChannel e)))
  β₀ := fun g g' _v =>
    ∃ (F : FinSet E) (newO : LiveEndpoint F → U),
      FinSet.Disjoint F g.L ∧ g' = g.addChannels F newO
  β := fun g _d g' _v =>
    ∃ (F : FinSet E) (newO : LiveEndpoint F → U),
      FinSet.Disjoint F g.L ∧ g' = g.addChannels F newO
  ε := fun g _d g' => g' = g

/-- Theorem 4.17 (Private-executor realization): `i₄ : D₄ ↪ D₃` is a one-step refinement
    `M4 ≼_{i₄} M3`. -/
theorem m4_refines_m3 (U : Type u) (E : Type v) [DecidableEq U] [DecidableEq E] [CommMonoid C]
    (ℓ : C → C → Prop) :
    Refines (machine4 U E ℓ) (machine3 U (relations3Of4 (U := U) ℓ)) embed4to3 where
  injective := embed4to3_injective
  sim := by
    intro s t hStep
    rcases s with ⟨⟨g, m⟩, hValid⟩
    rcases t with ⟨⟨g', m'⟩, _⟩
    change RawStep4 ℓ (g, m) (g', m') at hStep
    change Step3 (relations3Of4 ℓ) (g, m) (g', m')
    cases hStep with
    | compute ha hℓ =>
      exact Step3.of_execute ha (Or.inl ⟨rfl, hℓ⟩)
    | @write _ _ p a d v _ ha =>
      exact Step3.of_execute ha (Or.inr (Or.inl ⟨p, v, rfl, rfl⟩))
    | @read _ _ p b u v d _ hhp hb =>
      exact Step3.of_execute hb (Or.inr (Or.inr (Or.inl ⟨p, u, v, hhp, rfl, rfl⟩)))
    | @allocate _ _ b v F newO hb hDisj _ =>
      exact Step3.of_allocate hb ⟨F, newO, hDisj, rfl⟩
    | @createChannel _ _ a b e ha _ he =>
      rcases FinMap.mem_dom_iff_exists.mp ha with ⟨da, hda⟩
      have selfInsert : m.insert a da = m := by
        ext x; by_cases hx : x = a
        · subst hx; simp [hda]
        · simp [hx]
      have hχ : (relations3Of4 ℓ).χ (g, da) (g.addChannel e a b, da) :=
        Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨a, b, e, he, rfl⟩⟩))
      have hstep := Step3.of_execute hda hχ
      rwa [selfInsert] at hstep
    | @reassign _ _ p b hb =>
      rcases FinMap.mem_dom_iff_exists.mp hb with ⟨db, hdb⟩
      have selfInsert : m.insert b db = m := by
        ext x; by_cases hx : x = b
        · subst hx; simp [hdb]
        · simp [hx]
      have hχ : (relations3Of4 ℓ).χ (g, db) (g.reassign p b, db) :=
        Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨p, b, rfl⟩)⟩))
      have hstep := Step3.of_execute hdb hχ
      rwa [selfInsert] at hstep
    | @close _ _ e he ho hhpos hhneg =>
      let a := g.o ⟨⟨e, .pos⟩, he⟩
      have ha : a ∈ m.dom := hValid ⟨⟨e, .pos⟩, he⟩
      rcases FinMap.mem_dom_iff_exists.mp ha with ⟨da, hda⟩
      have selfInsert : m.insert a da = m := by
        ext x; by_cases hx : x = a
        · subst hx; simp [hda]
        · simp [hx]
      have hχ : (relations3Of4 ℓ).χ (g, da) (g.removeChannel e, da) :=
        Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr ⟨e, he, ho, hhpos, hhneg, rfl⟩)⟩))
      have hstep := Step3.of_execute hda hχ
      rwa [selfInsert] at hstep
    | @terminate _ _ a ha _ =>
      rcases FinMap.mem_dom_iff_exists.mp ha with ⟨da, hda⟩
      exact Step3.of_eliminate hda rfl

/-! ## 4. Characteristic Structural Guarantees -/

/-! ### 4.A Linear Ownership & Paired Channel Coordinates -/

/-- Every live reference in `M4` has at most one owner (`Own(a, p) ∧ Own(b, p) ⟹ a = b`). -/
theorem m4_linear_ownership {s : RawState4 U E C} {a b : U} {p : Endpoint E}
    (ha : Own4 s a p) (hb : Own4 s b p) : a = b := by
  rcases ha with ⟨hpa, hoa⟩
  rcases hb with ⟨hpb, hob⟩
  have hsub : (⟨p, hpa⟩ : LiveEndpoint s.1.L) = ⟨p, hpb⟩ := Subtype.ext rfl
  rw [← hoa, ← hob, hsub]

/-- In any valid `M4` state, every live endpoint has a unique live owner in `dom(Γ)`. -/
theorem m4_unique_live_owner (s : State4 U E C) (p : LiveEndpoint s.g.L) :
    s.g.o p ∈ s.privateData.dom ∧ ∀ b, Own4 s.val b p.val → b = s.g.o p := by
  refine ⟨s.valid p, ?_⟩
  intro b ⟨hp, hb⟩
  have hsub : (⟨p.val, hp⟩ : LiveEndpoint s.g.L) = p := Subtype.ext rfl
  rw [← hb, hsub]

/-- Every live channel `e ∈ L` has two distinct directional endpoints `e⁺ ≠ e⁻`, both live in `D₄`. -/
theorem m4_paired_channel_endpoints (s : State4 U E C) {e : E} (he : e ∈ (State4.g s).L) :
    (⟨e, .pos⟩ : Endpoint E) ≠ ⟨e, .neg⟩ ∧
    (∃ a ∈ (State4.privateData s).dom, Own4 s.val a ⟨e, .pos⟩) ∧
    (∃ b ∈ (State4.privateData s).dom, Own4 s.val b ⟨e, .neg⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    injection h with _ hs
    cases hs
  · exact ⟨s.val.1.o ⟨⟨e, .pos⟩, he⟩, s.property ⟨⟨e, .pos⟩, he⟩, he, rfl⟩
  · exact ⟨s.val.1.o ⟨⟨e, .neg⟩, he⟩, s.property ⟨⟨e, .neg⟩, he⟩, he, rfl⟩

/-! ### 4.B Data-Space Decomposition (Definition 4.6) -/

/-- Live occurrence coordinates `A = dom(Γ)`. -/
abbrev LiveExecutor (s : State4 U E C) := { a : U // a ∈ s.privateData.dom }

/-- Complete payload coordinate set `R_M = A ⊔ P_L` (Definition 4.6). -/
abbrev PayloadCoordinate (s : State4 U E C) := Sum (LiveExecutor s) (LiveEndpoint s.g.L)

/-- Directed channel coordinate set `S_{ab} = { p ∈ P_L | o(p) = a ∧ o(p̄) = b }` (Definition 4.6). -/
abbrev DirectedEndpoints (s : State4 U E C) (a b : LiveExecutor s) :=
  { p : LiveEndpoint s.g.L // s.g.o p = a.val ∧ s.g.o (LiveEndpoint.dual p) = b.val }

/-- Block coordinate set `S_{ab} ⊔ ({a} if a = b else ∅)` (Definition 4.6). -/
abbrev BlockCoordinate (s : State4 U E C) (a b : LiveExecutor s) :=
  Sum (DirectedEndpoints s a b) { u : LiveExecutor s // u = a ∧ a = b }

/-- Block payload space `E_{ab} = C^{S_{ab} ⊔ ({a} if a = b else ∅)}` (Definition 4.6). -/
abbrev BlockPayload (s : State4 U E C) (a b : LiveExecutor s) := BlockCoordinate s a b → C

/-- Definition 4.6 (Data-Space Decomposition):
    For fixed valid topology `(A, L, o)`, `C^{R_M} ≃ ∏_{a, b ∈ A} E_{ab}`. -/
def payloadDecomposition (s : State4 U E C) :
    (PayloadCoordinate s → C) ≃ ((a : LiveExecutor s) → (b : LiveExecutor s) → BlockPayload s a b) where
  toFun f a b coord :=
    match coord with
    | .inl ⟨p, _, _⟩ => f (.inr p)
    | .inr ⟨u, _, _⟩ => f (.inl u)
  invFun F r :=
    match r with
    | .inl a => F a a (.inr ⟨a, rfl, rfl⟩)
    | .inr p =>
      let a : LiveExecutor s := ⟨s.g.o p, s.valid p⟩
      let b : LiveExecutor s := ⟨s.g.o (LiveEndpoint.dual p), s.valid (LiveEndpoint.dual p)⟩
      F a b (.inl ⟨p, rfl, rfl⟩)
  left_inv f := by
    funext r
    cases r <;> rfl
  right_inv F := by
    funext a b coord
    cases coord with
    | inl sp =>
      rcases sp with ⟨p, hoa, hob⟩
      have ha : (⟨s.g.o p, s.valid p⟩ : LiveExecutor s) = a := Subtype.ext hoa
      have hb : (⟨s.g.o (LiveEndpoint.dual p), s.valid (LiveEndpoint.dual p)⟩ : LiveExecutor s) = b :=
        Subtype.ext hob
      cases ha
      cases hb
      rfl
    | inr diag =>
      rcases diag with ⟨u, hua, hab⟩
      subst hua
      subst hab
      rfl

/-! ### 4.C Directed Access Safety (Definition 4.7, Rules 4.9–4.10) -/

/-- Readable coordinate predicate `I_a = {a} ⊔ { p̄ : p ∈ O_a }` (Definition 4.7). -/
def ReadableCoordinate (s : State4 U E C) (a : LiveExecutor s) : PayloadCoordinate s → Prop
  | .inl u => u = a
  | .inr p => s.g.o (LiveEndpoint.dual p) = a.val

/-- Writable coordinate predicate `W_a = {a} ⊔ O_a` (Definition 4.7). -/
def WritableCoordinate (s : State4 U E C) (a : LiveExecutor s) : PayloadCoordinate s → Prop
  | .inl u => u = a
  | .inr p => s.g.o p = a.val

/-- Input payload space `D_a^{in} = C^{I_a}` (Definition 4.7). -/
abbrev InputPayload (s : State4 U E C) (a : LiveExecutor s) := { r : PayloadCoordinate s // ReadableCoordinate s a r } → C

/-- Output payload space `D_a^{out} = C^{W_a}` (Definition 4.7). -/
abbrev OutputPayload (s : State4 U E C) (a : LiveExecutor s) := { r : PayloadCoordinate s // WritableCoordinate s a r } → C

/-- Definition 4.7 (Read/Write Separation):
    Without co-located endpoints at `a`, `I_a ∩ W_a = {a}` — an owner cannot read its own
    outgoing channel resource unless it also owns the complementary endpoint. -/
theorem readable_inter_writable_eq_self (s : State4 U E C) (a : LiveExecutor s)
    (hNoColoc : ∀ e (he : e ∈ s.g.L),
      ¬ (s.g.o ⟨⟨e, .pos⟩, he⟩ = a.val ∧ s.g.o ⟨⟨e, .neg⟩, he⟩ = a.val)) :
    ∀ r : PayloadCoordinate s, (ReadableCoordinate s a r ∧ WritableCoordinate s a r) ↔ r = .inl a := by
  intro r
  cases r with
  | inl u =>
    simp [ReadableCoordinate, WritableCoordinate]
  | inr p =>
    simp only [ReadableCoordinate, WritableCoordinate]
    constructor
    · rintro ⟨hIn, hOut⟩
      exfalso
      rcases p with ⟨⟨e, sg⟩, he⟩
      cases sg
      · exact hNoColoc e he ⟨hOut, hIn⟩
      · exact hNoColoc e he ⟨hIn, hOut⟩
    · intro h; cases h

/-- Directed Write Safety & Outgoing-Buffer Uniformity (Rule 4.9):
    Write requires `p ∈ W_a` (`o(p) = a`), and is uniform in the prior outgoing buffer value `u`:
    replacing `g.h p` with any `u'` leaves Write equally enabled for the same `d, v`. -/
theorem write_uniform_in_outgoing_buffer [DecidableEq U] [DecidableEq E] [CommMonoid C]
    {ℓ : C → C → Prop} (g : SharedState U E C) (m : FinMap U C)
    (p : LiveEndpoint g.L) (a : U) (d v u' : C)
    (hOwn : g.o p = a) (ha : m.lookup a = some (d + v)) :
    let g' := g.updatePayload p u'
    RawStep4 ℓ (g', m) (g'.updatePayload p (u' + v), m.insert a d) := by
  dsimp
  have hp' : (g.updatePayload p u').h p = u' := by
    simp [SharedState.updatePayload]
  have hStep := RawStep4.write (ℓ := ℓ) (g := g.updatePayload p u') (p := p) hOwn ha
  simpa [hp'] using hStep

/-- Directed Read Safety (Rule 4.10):
    Read of resource `p` by executor `b` requires `p ∈ I_b`, i.e., `b` owns the complementary
    endpoint `p̄` (`Own4 s b p.val.dual`). -/
theorem read_requires_complementary_ownership
    {g : SharedState U E C} {m : FinMap U C} {p : LiveEndpoint g.L} {b : U}
    (hReader : g.o (LiveEndpoint.dual p) = b) :
    Own4 (g, m) b p.val.dual :=
  ⟨p.property, hReader⟩

end Entelia.Foundation
