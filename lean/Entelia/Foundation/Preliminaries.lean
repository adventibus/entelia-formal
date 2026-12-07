/-
  Entelia Machine Foundation — Algebraic & Finite Map Preliminaries
  Supports `spec/foundations.md` (§2–§5, Definitions 2.1, 4.1, 4.2).

  Strictly minimal assumptions:
  - `CommMonoid C`: commutative monoid with zero cancellation, ordering, or DecidableEq requirements.
  - `Infinite α`: unbounded fresh-name availability for finite sets/maps.
  - `FinSet α` and `FinMap α β`: extensional finite sets and partial maps (`@[ext]`).
  - `ResourceConfiguration R C`: resource configuration algebra with partial disjoint union (`r[0_C] ≠ 0`).
-/

namespace Entelia.Foundation

/-! ## Bijections (`Equiv`) -/

/-- Constructive bijection between two types. -/
structure Equiv (α : Type u) (β : Type v) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

infixl:25 " ≃ " => Equiv

namespace Equiv

def refl (α : Type u) : α ≃ α where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl

def symm (e : α ≃ β) : β ≃ α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans (e₁ : α ≃ β) (e₂ : β ≃ γ) : α ≃ γ where
  toFun a := e₂.toFun (e₁.toFun a)
  invFun c := e₁.invFun (e₂.invFun c)
  left_inv a := by rw [e₂.left_inv, e₁.left_inv]
  right_inv c := by rw [e₁.right_inv, e₂.right_inv]

theorem injective (e : α ≃ β) : Function.Injective e.toFun := by
  intro a₁ a₂ h
  have := congrArg e.invFun h
  simpa [e.left_inv] using this

theorem surjective (e : α ≃ β) : Function.Surjective e.toFun :=
  fun b => ⟨e.invFun b, e.right_inv b⟩

end Equiv

/-! ## Commutative Monoid (Definition 4.1) -/

/-- Abstract commutative monoid `(C, +, 0)` with no cancellation or decidability assumptions. -/
class CommMonoid (C : Type u) extends Zero C, Add C where
  add_zero  : ∀ a : C, a + 0 = a
  zero_add  : ∀ a : C, 0 + a = a
  add_comm  : ∀ a b : C, a + b = b + a
  add_assoc : ∀ a b c : C, (a + b) + c = a + (b + c)

attribute [simp] CommMonoid.add_zero CommMonoid.zero_add

instance : CommMonoid Nat where
  zero := 0
  add := Nat.add
  add_zero := Nat.add_zero
  zero_add := Nat.zero_add
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc

instance : CommMonoid Unit where
  zero := ()
  add _ _ := ()
  add_zero _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl

/-! ## Infinite Coordinate / Name Domains (Definitions 2.1, 4.3) -/

/-- Unbounded domain admitting an element outside every finite list. -/
class Infinite (α : Type u) where
  exists_not_mem : ∀ l : List α, ∃ a : α, a ∉ l

private def maxList : List Nat → Nat
  | []      => 0
  | x :: xs => Nat.max x (maxList xs)

private theorem le_maxList {x : Nat} {l : List Nat} (hx : x ∈ l) : x ≤ maxList l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact Nat.le_max_left x (maxList ys)
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right y (maxList ys))

instance : Infinite Nat where
  exists_not_mem l := by
    refine ⟨maxList l + 1, ?_⟩
    intro hmem
    have hle := le_maxList hmem
    omega

/-! ## Extensional Finite Sets (`FinSet`) -/

/-- Extensional finite subset of `α`. -/
structure FinSet (α : Type u) where
  mem    : α → Bool
  finite : ∃ elems : List α, ∀ a, mem a = true → a ∈ elems

namespace FinSet

instance : Membership α (FinSet α) where
  mem s a := s.mem a = true

instance (s : FinSet α) (a : α) : Decidable (a ∈ s) :=
  inferInstanceAs (Decidable (s.mem a = true))

@[simp] theorem mem_mk (f : α → Bool) (hf) (a : α) :
    a ∈ (⟨f, hf⟩ : FinSet α) ↔ f a = true := Iff.rfl

@[ext] theorem ext {s₁ s₂ : FinSet α} (h : ∀ a, a ∈ s₁ ↔ a ∈ s₂) : s₁ = s₂ := by
  cases s₁ with | mk m₁ f₁ =>
  cases s₂ with | mk m₂ f₂ =>
  congr 1
  funext a
  exact Bool.eq_iff_iff.mpr (h a)

def empty : FinSet α where
  mem _ := false
  finite := ⟨[], fun _ h => Bool.noConfusion h⟩

instance : EmptyCollection (FinSet α) := ⟨empty⟩

@[simp] theorem not_mem_empty (a : α) : a ∉ (∅ : FinSet α) := by
  intro h; cases h

def single [DecidableEq α] (a : α) : FinSet α where
  mem x := decide (x = a)
  finite := ⟨[a], by intro x hx; simp [decide_eq_true_eq] at hx; simp [hx]⟩

@[simp] theorem mem_single [DecidableEq α] {x a : α} :
    x ∈ single a ↔ x = a := by
  change decide (x = a) = true ↔ x = a
  rw [decide_eq_true_eq]

def insert [DecidableEq α] (a : α) (s : FinSet α) : FinSet α where
  mem x := decide (x = a) || s.mem x
  finite := by
    rcases s.finite with ⟨l, hl⟩
    refine ⟨a :: l, ?_⟩
    intro x hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with rfl | hs
    · exact List.Mem.head l
    · exact List.Mem.tail a (hl x hs)

@[simp] theorem mem_insert [DecidableEq α] {x a : α} {s : FinSet α} :
    x ∈ s.insert a ↔ x = a ∨ x ∈ s := by
  change (decide (x = a) || s.mem x) = true ↔ x = a ∨ s.mem x = true
  rw [Bool.or_eq_true, decide_eq_true_eq]

def erase [DecidableEq α] (a : α) (s : FinSet α) : FinSet α where
  mem x := decide (x ≠ a) && s.mem x
  finite := by
    rcases s.finite with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    intro x hx
    simp only [Bool.and_eq_true] at hx
    exact hl x hx.2

@[simp] theorem mem_erase [DecidableEq α] {x a : α} {s : FinSet α} :
    x ∈ s.erase a ↔ x ≠ a ∧ x ∈ s := by
  change (decide (x ≠ a) && s.mem x) = true ↔ x ≠ a ∧ s.mem x = true
  rw [Bool.and_eq_true, decide_eq_true_eq]

theorem mem_of_mem_erase [DecidableEq α] {x a : α} {s : FinSet α} (h : x ∈ s.erase a) :
    x ∈ s := (mem_erase.mp h).2

def union (s₁ s₂ : FinSet α) : FinSet α where
  mem x := s₁.mem x || s₂.mem x
  finite := by
    rcases s₁.finite with ⟨l₁, h₁⟩
    rcases s₂.finite with ⟨l₂, h₂⟩
    refine ⟨l₁ ++ l₂, ?_⟩
    intro x hx
    simp only [Bool.or_eq_true] at hx
    rcases hx with hx₁ | hx₂
    · exact List.mem_append_left l₂ (h₁ x hx₁)
    · exact List.mem_append_right l₁ (h₂ x hx₂)

instance : Union (FinSet α) := ⟨union⟩

@[simp] theorem mem_union {x : α} {s₁ s₂ : FinSet α} :
    x ∈ (s₁ ∪ s₂) ↔ x ∈ s₁ ∨ x ∈ s₂ := by
  change (s₁.mem x || s₂.mem x) = true ↔ s₁.mem x = true ∨ s₂.mem x = true
  rw [Bool.or_eq_true]

def Disjoint (s₁ s₂ : FinSet α) : Prop :=
  ∀ a, a ∈ s₁ → a ∉ s₂

theorem Disjoint.symm {s₁ s₂ : FinSet α} (h : Disjoint s₁ s₂) : Disjoint s₂ s₁ :=
  fun a h₂ h₁ => h a h₁ h₂

theorem union_comm (s₁ s₂ : FinSet α) : s₁ ∪ s₂ = s₂ ∪ s₁ := by
  ext x; simp [ Or.comm ]

theorem exists_fresh [Infinite α] (s : FinSet α) : ∃ a : α, a ∉ s := by
  rcases s.finite with ⟨l, hl⟩
  rcases Infinite.exists_not_mem l with ⟨a, ha⟩
  exact ⟨a, fun hs => ha (hl a hs)⟩

end FinSet

/-! ## Extensional Finite Partial Maps (`FinMap`) -/

/-- Extensional finite partial map `α ⇀_fin β`. -/
structure FinMap (α : Type u) (β : Type v) where
  lookup : α → Option β
  finite : ∃ keys : List α, ∀ a, (lookup a).isSome = true → a ∈ keys

namespace FinMap

@[ext] theorem ext {m₁ m₂ : FinMap α β} (h : ∀ a, m₁.lookup a = m₂.lookup a) : m₁ = m₂ := by
  cases m₁ with | mk l₁ f₁ =>
  cases m₂ with | mk l₂ f₂ =>
  congr 1
  funext a
  exact h a

/-- Domain of live coordinates/keys in `m`. -/
def dom (m : FinMap α β) : FinSet α where
  mem a := (m.lookup a).isSome
  finite := m.finite

@[simp] theorem mem_dom {m : FinMap α β} {a : α} :
    a ∈ m.dom ↔ (m.lookup a).isSome = true := Iff.rfl

theorem mem_dom_iff_exists {m : FinMap α β} {a : α} :
    a ∈ m.dom ↔ ∃ b, m.lookup a = some b := by
  rw [mem_dom, Option.isSome_iff_exists]

theorem lookup_eq_none_of_not_mem_dom {m : FinMap α β} {a : α} (h : a ∉ m.dom) :
    m.lookup a = none := by
  cases hlook : m.lookup a with
  | none => rfl
  | some b => exfalso; apply h; rw [mem_dom, hlook]; rfl

theorem not_mem_dom_iff {m : FinMap α β} {a : α} :
    a ∉ m.dom ↔ m.lookup a = none := by
  constructor
  · exact lookup_eq_none_of_not_mem_dom
  · intro h hm; rw [mem_dom, h] at hm; cases hm

def empty : FinMap α β where
  lookup _ := none
  finite := ⟨[], fun _ h => Bool.noConfusion h⟩

instance : EmptyCollection (FinMap α β) := ⟨empty⟩

@[simp] theorem lookup_empty (a : α) : (∅ : FinMap α β).lookup a = none := rfl

@[simp] theorem dom_empty : (∅ : FinMap α β).dom = ∅ := by
  ext a; simp [dom]

def single [DecidableEq α] (a : α) (v : β) : FinMap α β where
  lookup x := if x = a then some v else none
  finite := ⟨[a], by
    intro x hx
    split at hx
    · next h => subst h; exact List.Mem.head []
    · cases hx⟩

@[simp] theorem lookup_single [DecidableEq α] (a : α) (v : β) (x : α) :
    (single a v).lookup x = if x = a then some v else none := rfl

@[simp] theorem dom_single [DecidableEq α] (a : α) (v : β) :
    (single a v).dom = FinSet.single a := by
  ext x
  by_cases h : x = a <;> simp [dom, h]

def insert [DecidableEq α] (a : α) (v : β) (m : FinMap α β) : FinMap α β where
  lookup x := if x = a then some v else m.lookup x
  finite := by
    rcases m.finite with ⟨l, hl⟩
    refine ⟨a :: l, ?_⟩
    intro x hx
    split at hx
    · next h => subst h; exact List.Mem.head l
    · exact List.Mem.tail a (hl x hx)

@[simp] theorem lookup_insert [DecidableEq α] (a : α) (v : β) (m : FinMap α β) (x : α) :
    (m.insert a v).lookup x = if x = a then some v else m.lookup x := rfl

@[simp] theorem dom_insert [DecidableEq α] (a : α) (v : β) (m : FinMap α β) :
    (m.insert a v).dom = m.dom.insert a := by
  ext x
  by_cases h : x = a <;> simp [dom, h]

def erase [DecidableEq α] (a : α) (m : FinMap α β) : FinMap α β where
  lookup x := if x = a then none else m.lookup x
  finite := by
    rcases m.finite with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    intro x hx
    split at hx
    · cases hx
    · exact hl x hx

@[simp] theorem lookup_erase [DecidableEq α] (a : α) (m : FinMap α β) (x : α) :
    (m.erase a).lookup x = if x = a then none else m.lookup x := rfl

@[simp] theorem dom_erase [DecidableEq α] (a : α) (m : FinMap α β) :
    (m.erase a).dom = m.dom.erase a := by
  ext x
  by_cases h : x = a <;> simp [dom, h]

/-- Domain disjointness of two finite partial maps. -/
def Disjoint (m₁ m₂ : FinMap α β) : Prop :=
  FinSet.Disjoint m₁.dom m₂.dom

theorem Disjoint.symm {m₁ m₂ : FinMap α β} (h : Disjoint m₁ m₂) : Disjoint m₂ m₁ :=
  FinSet.Disjoint.symm h

/-- Left-biased union; represents disjoint union `m₁ + m₂` whenever `Disjoint m₁ m₂`. -/
def union (m₁ m₂ : FinMap α β) : FinMap α β where
  lookup x := match m₁.lookup x with
    | some v => some v
    | none   => m₂.lookup x
  finite := by
    rcases m₁.finite with ⟨l₁, h₁⟩
    rcases m₂.finite with ⟨l₂, h₂⟩
    refine ⟨l₁ ++ l₂, ?_⟩
    intro x hx
    cases hm₁ : m₁.lookup x with
    | some v =>
      refine List.mem_append_left l₂ (h₁ x ?_)
      simp [hm₁]
    | none =>
      simp only [hm₁] at hx
      exact List.mem_append_right l₁ (h₂ x hx)

@[simp] theorem dom_union (m₁ m₂ : FinMap α β) :
    (m₁.union m₂).dom = m₁.dom ∪ m₂.dom := by
  ext x
  cases hm₁ : m₁.lookup x <;> simp [union, dom, hm₁]

theorem lookup_union_left {m₁ m₂ : FinMap α β} {x : α} (hx : x ∈ m₁.dom) :
    (m₁.union m₂).lookup x = m₁.lookup x := by
  rcases mem_dom_iff_exists.mp hx with ⟨v, hv⟩
  simp [union, hv]

theorem lookup_union_right {m₁ m₂ : FinMap α β} {x : α} (hx : x ∉ m₁.dom) :
    (m₁.union m₂).lookup x = m₂.lookup x := by
  have hnone := lookup_eq_none_of_not_mem_dom hx
  simp [union, hnone]

theorem union_comm_of_disjoint {m₁ m₂ : FinMap α β} (h : Disjoint m₁ m₂) :
    m₁.union m₂ = m₂.union m₁ := by
  ext x
  cases hm₁ : m₁.lookup x with
  | some v =>
    have hx₁ : x ∈ m₁.dom := by simp [dom, hm₁]
    have hx₂ : x ∉ m₂.dom := h x hx₁
    have hm₂ := lookup_eq_none_of_not_mem_dom hx₂
    simp [union, hm₁, hm₂]
  | none =>
    cases hm₂ : m₂.lookup x <;> simp [union, hm₁, hm₂]

theorem union_single_eq_insert [DecidableEq α] {m : FinMap α β} {a : α} (v : β) (ha : a ∉ m.dom) :
    m.union (single a v) = m.insert a v := by
  ext x
  by_cases h : x = a
  · subst h
    have hnone := lookup_eq_none_of_not_mem_dom ha
    simp [union, hnone]
  · cases hm : m.lookup x <;> simp [union, hm, h]

theorem erase_insert_cancel [DecidableEq α] {m : FinMap α β} {a : α} {v : β}
    (ha : m.lookup a = some v) : (m.erase a).insert a v = m := by
  ext x
  by_cases h : x = a
  · subst h; simp [ha]
  · simp [h]

theorem erase_union_single_cancel [DecidableEq α] {m : FinMap α β} {a : α} {v : β}
    (ha : m.lookup a = some v) : (m.erase a).union (single a v) = m := by
  have hnot : a ∉ (m.erase a).dom := by simp
  rw [union_single_eq_insert v hnot, erase_insert_cancel ha]

theorem not_mem_erase_self [DecidableEq α] (m : FinMap α β) (a : α) :
    a ∉ (m.erase a).dom := by simp

theorem exists_fresh [Infinite α] (m : FinMap α β) : ∃ a : α, a ∉ m.dom :=
  FinSet.exists_fresh m.dom

/-- Coordinate renaming along a bijection `ρ : α ≃ α'` (`spec/foundations.md` §2.1). -/
def renameKeys (ρ : α ≃ α') (m : FinMap α β) : FinMap α' β where
  lookup a' := m.lookup (ρ.invFun a')
  finite := by
    rcases m.finite with ⟨l, hl⟩
    refine ⟨l.map ρ.toFun, ?_⟩
    intro a' ha'
    have hmem := hl (ρ.invFun a') ha'
    have := List.mem_map_of_mem (f := ρ.toFun) hmem
    simpa [ρ.right_inv] using this

@[simp] theorem lookup_renameKeys (ρ : α ≃ α') (m : FinMap α β) (a' : α') :
    (m.renameKeys ρ).lookup a' = m.lookup (ρ.invFun a') := rfl

@[simp] theorem lookup_renameKeys_toFun (ρ : α ≃ α') (m : FinMap α β) (a : α) :
    (m.renameKeys ρ).lookup (ρ.toFun a) = m.lookup a := by
  simp [ρ.left_inv]

@[simp] theorem mem_dom_renameKeys_iff (ρ : α ≃ α') (m : FinMap α β) (a : α) :
    ρ.toFun a ∈ (m.renameKeys ρ).dom ↔ a ∈ m.dom := by
  simp [dom, ρ.left_inv]

theorem renameKeys_insert [DecidableEq α] [DecidableEq α']
    (ρ : α ≃ α') (m : FinMap α β) (a : α) (v : β) :
    (m.insert a v).renameKeys ρ = (m.renameKeys ρ).insert (ρ.toFun a) v := by
  ext a'
  by_cases h : a' = ρ.toFun a
  · subst h; simp [ρ.left_inv]
  · have h' : ρ.invFun a' ≠ a := by
      intro heq
      apply h
      have := congrArg ρ.toFun heq
      simpa [ρ.right_inv] using this
    simp [h, h']

theorem renameKeys_union (ρ : α ≃ α') (m₁ m₂ : FinMap α β) :
    (m₁.union m₂).renameKeys ρ = (m₁.renameKeys ρ).union (m₂.renameKeys ρ) := by
  ext a'
  simp [renameKeys, union]

theorem renameKeys_single [DecidableEq α] [DecidableEq α']
    (ρ : α ≃ α') (a : α) (v : β) :
    (single a v).renameKeys ρ = single (ρ.toFun a) v := by
  ext a'
  by_cases h : a' = ρ.toFun a
  · subst h; simp [ρ.left_inv]
  · have h' : ρ.invFun a' ≠ a := by
      intro heq
      apply h
      have := congrArg ρ.toFun heq
      simpa [ρ.right_inv] using this
    simp [h, h']

end FinMap

/-! ## Resource Configuration Algebra (Definition 4.2) -/

/-- Resource configuration `Res(R, C) = R ⇀_fin C` with partial disjoint union. -/
abbrev ResourceConfiguration (R : Type u) (C : Type v) := FinMap R C

namespace ResourceConfiguration

/-- Definedness predicate for partial resource composition `m₁ + m₂`. -/
def Defined (m₁ m₂ : ResourceConfiguration R C) : Prop :=
  FinMap.Disjoint m₁ m₂

/-- Partial composition by disjoint union, defined whenever `Defined m₁ m₂` holds. -/
def add (m₁ m₂ : ResourceConfiguration R C) (_h : Defined m₁ m₂) : ResourceConfiguration R C :=
  m₁.union m₂

/-- Resource existence is independent of nonzero payload: `r[0_C] ≠ 0` (Definition 4.2). -/
theorem single_zero_ne_empty [DecidableEq R] [Zero C] (r : R) :
    (FinMap.single r (0 : C) : ResourceConfiguration R C) ≠ (∅ : ResourceConfiguration R C) := by
  intro h
  have := congrArg (fun m => m.lookup r) h
  simp at this

/-- Two singleton resources compose iff their coordinates are distinct:
    `r[d] + s[v]` is defined iff `r ≠ s` (Definition 4.2). -/
theorem disjoint_single_iff [DecidableEq R] (r s : R) (d v : C) :
    FinMap.Disjoint (FinMap.single r d) (FinMap.single s v) ↔ r ≠ s := by
  constructor
  · intro h heq
    subst heq
    exact h r (by simp) (by simp)
  · intro hne x hxr hxs
    simp at hxr hxs
    exact hne (hxr.symm.trans hxs)

end ResourceConfiguration

end Entelia.Foundation
