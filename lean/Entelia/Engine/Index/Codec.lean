/-
  Entelia Engine — Indexer bottom layer: encoding index entries
  Source: `spec/engine.md` E2.5 (cache entries map keys to bounded values).

  A cache leaf holds a list of naturals. Index entries are structured data, stored by a codec
  with a round-trip law: decoding the encoding of `a` followed by anything gives back `a` and the
  rest (`Codec.dec_enc`), so a leaf decodes to the entry written (`Codec.decode_encode`).
  Instances for naturals, Booleans, pairs, options, lists and sums; further entry types are
  built from these.
-/

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Index

/-- A codec into lists of naturals, with the round-trip law. -/
class Codec (α : Type) where
  enc : α → List Nat
  dec : List Nat → Option (α × List Nat)
  dec_enc : ∀ a rest, dec (enc a ++ rest) = some (a, rest)

namespace Codec

/-- Decode a whole leaf. -/
def decode {α : Type} [Codec α] (l : List Nat) : Option α :=
  match dec l with
  | some (a, []) => some a
  | _ => none

theorem decode_encode {α : Type} [Codec α] (a : α) : decode (enc a) = some a := by
  have := dec_enc a []
  rw [List.append_nil] at this
  simp [decode, this]

theorem enc_injective {α : Type} [Codec α] {a b : α} (h : enc a = enc b) : a = b := by
  have h1 := decode_encode a
  rw [h, decode_encode] at h1
  exact (Option.some.inj h1).symm

instance : Codec Nat where
  enc n := [n]
  dec
    | n :: rest => some (n, rest)
    | [] => none
  dec_enc _ _ := rfl

instance : Codec Bool where
  enc b := [if b then 1 else 0]
  dec
    | n :: rest => some (n != 0, rest)
    | [] => none
  dec_enc b _ := by cases b <;> rfl

instance {α β : Type} [Codec α] [Codec β] : Codec (α × β) where
  enc p := enc p.1 ++ enc p.2
  dec l :=
    match dec l with
    | some (a, r) =>
      match dec r with
      | some (b, r') => some ((a, b), r')
      | none => none
    | none => none
  dec_enc p rest := by
    simp only [List.append_assoc, dec_enc]

instance {α : Type} [Codec α] : Codec (Option α) where
  enc
    | none => [0]
    | some a => 1 :: enc a
  dec
    | 0 :: rest => some (none, rest)
    | (_ + 1) :: rest =>
      match dec rest with
      | some (a, r) => some (some a, r)
      | none => none
    | [] => none
  dec_enc o rest := by
    cases o with
    | none => rfl
    | some a => simp only [List.cons_append, dec_enc]

instance {α β : Type} [Codec α] [Codec β] : Codec (α ⊕ β) where
  enc
    | .inl a => 0 :: enc a
    | .inr b => 1 :: enc b
  dec
    | 0 :: rest =>
      match dec rest with
      | some (a, r) => some (.inl a, r)
      | none => none
    | (_ + 1) :: rest =>
      match dec rest with
      | some (b, r) => some (.inr b, r)
      | none => none
    | [] => none
  dec_enc x rest := by
    cases x with
    | inl a => simp only [List.cons_append, dec_enc]
    | inr b => simp only [List.cons_append, dec_enc]

/-- Decode `n` elements. -/
def decN {α : Type} [Codec α] : Nat → List Nat → Option (List α × List Nat)
  | 0, l => some ([], l)
  | n + 1, l =>
    match dec l with
    | some (a, r) =>
      match decN n r with
      | some (as, r') => some (a :: as, r')
      | none => none
    | none => none

theorem decN_enc {α : Type} [Codec α] : ∀ (as : List α) rest,
    decN as.length ((as.flatMap enc) ++ rest) = some (as, rest)
  | [], rest => rfl
  | a :: as, rest => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decN, dec_enc, decN_enc as]

instance {α : Type} [Codec α] : Codec (List α) where
  enc as := as.length :: as.flatMap enc
  dec
    | n :: rest => decN n rest
    | [] => none
  dec_enc as rest := by
    simp only [List.cons_append]
    exact decN_enc as rest

end Codec

end Entelia.Engine.Index
