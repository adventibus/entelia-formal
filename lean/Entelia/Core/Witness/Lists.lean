/-
  Entelia-Core — Witness: general list lemmas used by the witnesses
-/

namespace Entelia.Core

namespace Witness

theorem take_append_of_le {α : Type} {l1 l2 : List α} {i : Nat} (h : i ≤ l1.length) :
    (l1 ++ l2).take i = l1.take i := List.take_append_of_le_length h

theorem getElem?_mid {α : Type} (wi L M : List α) {i : Nat} (hi : i < L.length) :
    (wi ++ L ++ M)[wi.length + i]? = L[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem take_mid {α : Type} (wi L M : List α) {i : Nat} (hi : i ≤ L.length) :
    (wi ++ L ++ M).take (wi.length + i) = wi ++ L.take i := by
  rw [List.append_assoc, List.take_append, Nat.add_sub_cancel_left, List.take_append_of_le_length hi,
    List.take_of_length_le (Nat.le_add_right _ _)]

end Witness

end Entelia.Core
