/-
  Concrete Execution Model — The instance (`spec/cem.md`: the concrete instance)

  `C_CEM`: finite multisets of messages, as lists up to permutation (message multisets). `ℓ_CEM = C × C`
  (unrestricted computation). Types are a parameter (open types): a state of type `τ` is the singleton
  `{⟨τ, s⟩}`, through an encoding of states as messages. `dec_CEM(d) = (τ, s)` exactly when
  `d` is that singleton. The Concrete Execution Model fixes no type.
-/

import Entelia.CEM.ChannelNames

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized

set_option linter.unusedSectionVars false

/-- Message multisets: finite multisets of messages, `ℕ^(M)`. -/
def MessageMultiset (M : Type) : Type := Quotient (List.isSetoid M)

namespace MessageMultiset

variable {M : Type}

/-- The multiset of a list. -/
def mk (l : List M) : MessageMultiset M := Quotient.mk (List.isSetoid M) l

/-- `{m}`. -/
def single (m : M) : MessageMultiset M := mk [m]

/-- `d ⊎ d'`. -/
def add (d d' : MessageMultiset M) : MessageMultiset M :=
  Quotient.lift₂ (fun l l' => mk (l ++ l'))
    (fun _ _ _ _ h1 h2 => Quotient.sound (List.Perm.append h1 h2)) d d'

instance : CommMonoid (MessageMultiset M) where
  zero := mk []
  add := add
  add_zero := by
    intro d; induction d using Quotient.ind with
    | _ l => show mk (l ++ []) = mk l; rw [List.append_nil]
  zero_add := by
    intro d; induction d using Quotient.ind with
    | _ l => show mk ([] ++ l) = mk l; rw [List.nil_append]
  add_comm := by
    intro d d'; induction d using Quotient.ind with
    | _ l => induction d' using Quotient.ind with
      | _ l' => exact Quotient.sound (List.perm_append_comm (l₁ := l) (l₂ := l'))
  add_assoc := by
    intro a b c
    induction a using Quotient.ind with
    | _ la => induction b using Quotient.ind with
      | _ lb => induction c using Quotient.ind with
        | _ lc => show mk (la ++ lb ++ lc) = mk (la ++ (lb ++ lc)); rw [List.append_assoc]

variable [DecidableEq M]

/-- Removing one occurrence. -/
def eraseOne (a : M) : List M → List M
  | [] => []
  | b :: l => if b = a then l else b :: eraseOne a l

theorem perm_eraseOne {a : M} : ∀ {l : List M}, a ∈ l → l.Perm (a :: eraseOne a l)
  | [], h => absurd h List.not_mem_nil
  | b :: l, h => by
    unfold eraseOne
    by_cases hb : b = a
    · subst hb; rw [if_pos rfl]
    · rw [if_neg hb]
      have ha : a ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hb
        · exact h
      exact ((perm_eraseOne ha).cons b).trans (List.Perm.swap a b _)

def isPerm : List M → List M → Bool
  | [], l' => l'.isEmpty
  | a :: l, l' => if a ∈ l' then isPerm l (eraseOne a l') else false

theorem isPerm_sound : ∀ {l l' : List M}, isPerm l l' = true → l.Perm l'
  | [], l', h => by
    cases l' with
    | nil => exact List.Perm.refl _
    | cons _ _ => simp [isPerm] at h
  | a :: l, l', h => by
    unfold isPerm at h
    by_cases ha : a ∈ l'
    · rw [if_pos ha] at h
      exact ((isPerm_sound h).cons a).trans (perm_eraseOne ha).symm
    · rw [if_neg ha] at h; cases h

theorem isPerm_complete : ∀ {l l' : List M}, l.Perm l' → isPerm l l' = true
  | [], l', h => by
    rw [← List.Perm.nil_eq h]; rfl
  | a :: l, l', h => by
    unfold isPerm
    have ha : a ∈ l' := h.subset List.mem_cons_self
    rw [if_pos ha]
    exact isPerm_complete ((h.trans (perm_eraseOne ha)).cons_inv)

/-- Equality of multisets is decidable: lists up to permutation, checked without choice. -/
instance : DecidableEq (MessageMultiset M) := fun a b =>
  Quotient.recOnSubsingleton₂ a b fun l l' =>
    decidable_of_iff (isPerm l l' = true)
      ⟨fun h => Quotient.sound (isPerm_sound h), fun h => isPerm_complete (Quotient.exact h)⟩

/-- The number of occurrences of `m`. -/
def count (m : M) (d : MessageMultiset M) : Nat :=
  Quotient.lift (fun l : List M => l.count m) (fun _ _ h => List.Perm.count_eq h m) d

theorem count_add (m : M) (d d' : MessageMultiset M) : count m (d + d') = count m d + count m d' := by
  induction d using Quotient.ind with
  | _ l => induction d' using Quotient.ind with
    | _ l' => exact List.count_append

theorem count_zero (m : M) : count m (0 : MessageMultiset M) = 0 := rfl

/-- The only message of a singleton, if it is one. -/
def only : List M → Option M
  | [m] => some m
  | _ => none

theorem only_perm : ∀ {l l' : List M}, l.Perm l' → only l = only l'
  | [], [], _ => rfl
  | [], _ :: _, h => (Nat.succ_ne_zero _ h.length_eq.symm).elim
  | _ :: _, [], h => (Nat.succ_ne_zero _ h.length_eq).elim
  | [a], [b], h => by
    show some a = some b
    rw [List.mem_singleton.1 (h.subset (List.mem_singleton_self a))]
  | [_], _ :: _ :: _, h =>
    (Nat.succ_ne_zero _ (Nat.succ.inj h.length_eq).symm).elim
  | _ :: _ :: _, [_], h =>
    (Nat.succ_ne_zero _ (Nat.succ.inj h.length_eq)).elim
  | _ :: _ :: _, _ :: _ :: _, _ => rfl

/-- The message of a singleton multiset. -/
def theOnly (d : MessageMultiset M) : Option M :=
  Quotient.lift only (fun _ _ h => only_perm h) d

theorem theOnly_single (m : M) : theOnly (single m) = some m := rfl

theorem only_eq_some : ∀ {l : List M} {m : M}, only l = some m → l = [m]
  | [], _, h => by cases h
  | [a], _, h => by cases h; rfl
  | _ :: _ :: _, _, h => by cases h

/-- A multiset whose only message is `m` is `{m}`. -/
theorem theOnly_eq_some {d : MessageMultiset M} {m : M} (h : theOnly d = some m) : d = single m := by
  induction d using Quotient.ind with
  | _ l => exact congrArg mk (only_eq_some h)

end MessageMultiset

/-- The Concrete Execution Model instance: data `C_CEM`, unrestricted computation, the open types `T` with
    their states, initial states and programs, and an encoding of states as messages with its
    partial inverse. -/
def cemInstance (E Msg : Type) [DecidableEq Msg] (T : Type) (S : T → Type)
    (Init : (τ : T) → S τ → Prop) (B : T → LocalView E (MessageMultiset Msg) → List (LocalStep E (MessageMultiset Msg)) → Prop)
    (decM : Msg → Option (Σ τ : T, S τ)) : Instance E (MessageMultiset Msg) where
  ℓ _ _ := True
  T := T
  S := S
  dec d := (MessageMultiset.theOnly d).bind decM
  Init := Init
  program := B

/-- Open types: `dec_CEM(d) = (τ, s)` exactly on the singleton `{⟨τ, s⟩}`. -/
theorem cemInstance_dec_single {E Msg : Type} [DecidableEq Msg] {T : Type} {S : T → Type}
    {Init : (τ : T) → S τ → Prop} {B : T → LocalView E (MessageMultiset Msg) → List (LocalStep E (MessageMultiset Msg)) → Prop}
    {decM : Msg → Option (Σ τ : T, S τ)} {enc : (Σ τ : T, S τ) → Msg}
    (henc : ∀ x, decM (enc x) = some x) (x : Σ τ : T, S τ) :
    (cemInstance E Msg T S Init B decM).dec (MessageMultiset.single (enc x)) = some x :=
  henc x

/-- Open types, both directions: when `decM` is the partial inverse of the encoding (it decodes
    exactly the encoded states), `dec_CEM(d) = (τ, s)` if and only if `d = {⟨τ, s⟩}`. -/
theorem cemInstance_dec_iff {E Msg : Type} [DecidableEq Msg] {T : Type} {S : T → Type}
    {Init : (τ : T) → S τ → Prop} {B : T → LocalView E (MessageMultiset Msg) → List (LocalStep E (MessageMultiset Msg)) → Prop}
    {decM : Msg → Option (Σ τ : T, S τ)} {enc : (Σ τ : T, S τ) → Msg}
    (henc : ∀ x, decM (enc x) = some x) (hdec : ∀ m x, decM m = some x → m = enc x)
    (d : MessageMultiset Msg) (x : Σ τ : T, S τ) :
    (cemInstance E Msg T S Init B decM).dec d = some x ↔ d = MessageMultiset.single (enc x) := by
  constructor
  · intro h
    show d = MessageMultiset.single (enc x)
    have h' : (MessageMultiset.theOnly d).bind decM = some x := h
    cases hd : MessageMultiset.theOnly d with
    | none => rw [hd] at h'; cases h'
    | some m =>
      rw [hd] at h'
      rw [MessageMultiset.theOnly_eq_some hd, hdec m x h']
  · rintro rfl; exact henc x

end Entelia.CEM
