/-
  Entelia Engine — Indexer bottom layer: a persistent radix trie in Store nodes
  Source: `spec/engine.md` E2.3 (`node(v, i)`), E2.5 (the cache: fixed-width keys, persistent,
  path copying).

  The Indexer's cache maps codes `c < F^D` to values (lists of naturals). It is a complete trie of
  fanout `F` and depth `D` stored in tree nodes:
  - an inner node is `.inner cs`, with `cs[d]` the child for digit `d`;
  - a leaf is `.ix v` (value `v`) or `.inner []` (no value).
  Digits are taken least significant first: `c % F`, then `c / F`.

  Lookup (`tget`) walks `D + 1` nodes. An update (`tput`) copies the path: it writes `D + 1`
  fresh nodes `(v', i), …, (v', i + D)` and shares every other node with the old trie. Nodes are
  immutable, so:
  - a lookup through any getter that agrees with the Store on the nodes it has gives the Store's
    answer (`tget_agree`, `tget_mono`);
  - after an update, the updated code has the new value and every other code its old value
    (`tget_put_same`, `tget_put_other`), provided the new nodes are fresh.
  The overlay `ovl g v' ws` is the getter after writing nodes `ws` of version `v'`; later writes
  come first, as in `txCommit`'s write list.
-/

import Entelia.Engine.Index.Know

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Index

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-- A node getter. -/
abbrev NG (Sid Auth : Type) := NodeId → Option (Node Sid Auth)

/-- The nodes of a Store. -/
def nget (g : Store Sid Auth WId UId) : NG Sid Auth := fun z =>
  match g (.node z) with
  | some (.node n) => some n
  | _ => none

/-- A leaf holding an optional value. -/
def leafOf : Option (List Nat) → Node Sid Auth
  | none => .inner []
  | some v => .ix v

/-- Lookup of code `c` in the trie of depth `n` rooted at `z`; `none` if a node is missing or
    malformed. -/
def tget (F : Nat) (g : NG Sid Auth) : Nat → NodeId → Nat → Option (Option (List Nat))
  | 0, z, _ =>
    match g z with
    | some (.ix v) => some (some v)
    | some (.inner []) => some none
    | _ => none
  | n + 1, z, c =>
    match g z with
    | some (.inner cs) =>
      match cs[c % F]? with
      | some z' => tget F g n z' (c / F)
      | none => none
    | _ => none

/-- The nodes a lookup visits, as far as `g` has them. -/
def tpath (F : Nat) (g : NG Sid Auth) : Nat → NodeId → Nat → List NodeId
  | 0, z, _ => [z]
  | n + 1, z, c =>
    z :: match g z with
      | some (.inner cs) =>
        match cs[c % F]? with
        | some z' => tpath F g n z' (c / F)
        | none => []
      | _ => []

/-- `g'` extends `g`. -/
def NExt (g g' : NG Sid Auth) : Prop := ∀ z n, g z = some n → g' z = some n

/-- `g` and `g'` agree where both have a node. -/
def NAgree (g g' : NG Sid Auth) : Prop := ∀ z n n', g z = some n → g' z = some n' → n = n'

/-! ## Lookup facts -/

theorem tget_mono (F : Nat) {g g' : NG Sid Auth} (h : NExt g g') :
    ∀ n z c x, tget F g n z c = some x → tget F g' n z c = some x
  | 0, z, c, x, hx => by
    simp only [tget] at hx ⊢
    split at hx
    · rename_i v hz; rw [h z _ hz]; exact hx
    · rename_i hz; rw [h z _ hz]; exact hx
    · cases hx
  | n + 1, z, c, x, hx => by
    simp only [tget] at hx ⊢
    split at hx
    · rename_i cs hz
      rw [h z _ hz]
      simp only
      split at hx
      · rename_i z' hz'
        exact tget_mono F h n z' (c / F) x hx
      · cases hx
    · cases hx

theorem tget_agree (F : Nat) {g g' : NG Sid Auth} (h : NAgree g g') :
    ∀ n z c x y, tget F g n z c = some x → tget F g' n z c = some y → x = y
  | 0, z, c, x, y, hx, hy => by
    cases h1 : g z with
    | none => simp [tget, h1] at hx
    | some n1 =>
      cases h2 : g' z with
      | none => simp [tget, h2] at hy
      | some n2 =>
        have := h _ _ _ h1 h2; subst this
        simp only [tget, h1] at hx; simp only [tget, h2] at hy
        rw [hx] at hy; cases hy; rfl
  | n + 1, z, c, x, y, hx, hy => by
    simp only [tget] at hx hy
    split at hx
    · rename_i cs hz
      split at hy
      · rename_i cs' hz'
        cases h _ _ _ hz hz'
        split at hx
        · rename_i z' hc
          rw [hc] at hy
          exact tget_agree F h n z' (c / F) x y hx hy
        · cases hx
      · cases hy
    · cases hx

/-- Every node a successful lookup visits is in the getter, with its value. -/
theorem tpath_mem (F : Nat) {g : NG Sid Auth} :
    ∀ n z c x, tget F g n z c = some x → ∀ z' ∈ tpath F g n z c, g z' ≠ none
  | 0, z, c, x, hx, z', hz' => by
    simp only [tpath, List.mem_singleton] at hz'
    subst hz'
    cases h1 : g z' with
    | none => simp [tget, h1] at hx
    | some _ => exact fun h => by cases h
  | n + 1, z, c, x, hx, z', hz' => by
    simp only [tget] at hx
    split at hx
    · rename_i cs hz
      simp only [tpath, hz, List.mem_cons] at hz'
      rcases hz' with rfl | hz'
      · rw [hz]; exact fun h => by cases h
      · split at hx
        · rename_i z'' hc
          rw [hc] at hz'
          exact tpath_mem F n z'' (c / F) x hx z' hz'
        · cases hx
    · cases hx

/-! ## Honest reads of a lookup -/

section Honest
variable (s : Store Sid Auth WId UId) (need : Store Sid Auth WId UId → List Key)

/-- If from round `j₀` on each round asks for the lookup's path as known so far, then after
    `n + 1` more rounds the lookup through what is known gives the Store's answer. -/
theorem honest_tget (F : Nat) : ∀ n z c x j₀,
    tget F (nget s) n z c = some x →
    (∀ j, j₀ ≤ j → ∀ z' ∈ tpath F (nget (know (honest s need j))) n z c,
      Key.node z' ∈ need (know (honest s need j))) →
    ∀ j, j₀ + n + 1 ≤ j → tget F (nget (know (honest s need j))) n z c = some x
  | 0, z, c, x, j₀, hx, hneed, j, hj => by
    have hz : Key.node z ∈ need (know (honest s need j₀)) :=
      hneed j₀ (Nat.le_refl _) z (by simp [tpath])
    have hsz : s (.node z) ≠ none := by
      have := tpath_mem F 0 z c x hx z (by simp [tpath])
      simp only [nget] at this
      intro h; rw [h] at this; exact this rfl
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hsz
    have hk := honest_has s need (show j₀ < j by omega) hz hw
    have : nget (know (honest s need j)) z = nget s z := by simp only [nget, hk, hw]
    simp only [tget] at hx ⊢
    rw [this]; exact hx
  | n + 1, z, c, x, j₀, hx, hneed, j, hj => by
    have hz : Key.node z ∈ need (know (honest s need j₀)) :=
      hneed j₀ (Nat.le_refl _) z (by simp [tpath])
    have hsz : s (.node z) ≠ none := by
      have := tpath_mem F (n + 1) z c x hx z (by simp [tpath])
      simp only [nget] at this
      intro h; rw [h] at this; exact this rfl
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hsz
    have hk : ∀ j', j₀ < j' → nget (know (honest s need j')) z = nget s z := fun j' hj' => by
      simp only [nget, honest_has s need hj' hz hw, hw]
    have hx' := hx
    simp only [tget] at hx'
    split at hx'
    · rename_i cs hcs
      split at hx'
      · rename_i z' hc
        have hrec := honest_tget F n z' (c / F) x (j₀ + 1) hx' (fun j' hj' z'' hz'' => by
          apply hneed j' (by omega)
          simp only [tpath, hk j' (by omega), hcs, hc, List.mem_cons]
          exact .inr hz'') j (by omega)
        simp only [tget, hk j (by omega), hcs, hc]
        exact hrec
      · cases hx'
    · cases hx'

end Honest

/-! ## Updates by path copying -/

/-- The node written last at index `j`. -/
def lkup (j : Nat) : List (Nat × Node Sid Auth) → Option (Node Sid Auth)
  | [] => none
  | (a, n) :: ws => if j = a then some n else lkup j ws

/-- The getter after writing nodes `ws` of version `v'`: later entries of `ws` were written
    later and come first. -/
def ovl (g : NG Sid Auth) (v' : Id) (ws : List (Nat × Node Sid Auth)) : NG Sid Auth := fun z =>
  if z.1 = v' then
    match lkup z.2 ws with
    | some n => some n
    | none => g z
  else g z

/-- Write value `val` at code `c` in the trie of depth `n` at `z`, copying the path into nodes
    `(v', i), (v', i + 1), …`: the new nodes, newest first, and the new root. -/
def tput (F : Nat) (g : NG Sid Auth) (v' : Id) :
    Nat → NodeId → Nat → Option (List Nat) → Nat → Option (List (Nat × Node Sid Auth) × NodeId)
  | 0, _, _, val, i => some ([(i, leafOf val)], (v', i))
  | n + 1, z, c, val, i =>
    match g z with
    | some (.inner cs) =>
      match cs[c % F]? with
      | some z' =>
        match tput F g v' n z' (c / F) val i with
        | some (ws, r) => some ((i + n + 1, .inner (cs.set (c % F) r)) :: ws, (v', i + n + 1))
        | none => none
      | none => none
    | _ => none

theorem tput_shape (F : Nat) (g : NG Sid Auth) (v' : Id) :
    ∀ n z c val i ws r, tput F g v' n z c val i = some (ws, r) →
      r = (v', i + n) ∧ ws.map Prod.fst = (List.range (n + 1)).reverse.map (i + ·)
  | 0, z, c, val, i, ws, r, h => by
    simp only [tput, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | n + 1, z, c, val, i, ws, r, h => by
    simp only [tput] at h
    split at h
    · split at h
      · split at h
        · rename_i ws' r' hp
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨-, hws⟩ := tput_shape F g v' n _ _ val i ws' r' hp
          refine ⟨by simp; omega, ?_⟩
          simp only [List.map_cons, hws, List.range_succ, List.reverse_append, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append, List.map_cons]
          constructor <;> first | omega | rfl
        · cases h
      · cases h
    · cases h

/-- The indices `[i, i + n]` are fresh in `g` for version `v'`. -/
def Fresh (g : NG Sid Auth) (v' : Id) (i n : Nat) : Prop := ∀ j, i ≤ j → j ≤ i + n → g (v', j) = none

theorem lookup_none_of_not_mem {ws : List (Nat × Node Sid Auth)} {j : Nat}
    (h : j ∉ ws.map Prod.fst) : lkup j ws = none := by
  induction ws with
  | nil => rfl
  | cons e ws ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [lkup, if_neg h.1]
    exact ih h.2

/-- The overlay keeps every node `g` has, when the written indices are fresh. -/
theorem ovl_ext (g : NG Sid Auth) (v' : Id) (ws : List (Nat × Node Sid Auth))
    (hf : ∀ j ∈ ws.map Prod.fst, g (v', j) = none) : NExt g (ovl g v' ws) := by
  intro z n hz
  simp only [ovl]
  split
  · rename_i hv
    obtain ⟨z1, z2⟩ := z
    simp only at hv; subst hv
    have : z2 ∉ ws.map Prod.fst := fun hm => by rw [hf z2 hm] at hz; cases hz
    rw [lookup_none_of_not_mem this]; exact hz
  · exact hz

theorem lookup_of_mem_nodup {ws : List (Nat × Node Sid Auth)} (hnd : (ws.map Prod.fst).Nodup)
    {e : Nat × Node Sid Auth} (he : e ∈ ws) : lkup e.1 ws = some e.2 := by
  induction ws with
  | nil => cases he
  | cons e' ws ih =>
    obtain ⟨a, b⟩ := e'
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | he
    · show (if a = a then some b else lkup a ws) = some b
      exact if_pos rfl
    · have hne : e.1 ≠ a := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
      simp only [lkup, if_neg hne]
      exact ih hnd.2 he

theorem lookup_mem {ws : List (Nat × Node Sid Auth)} {j : Nat} {n : Node Sid Auth}
    (h : lkup j ws = some n) : (j, n) ∈ ws := by
  induction ws with
  | nil => cases h
  | cons e ws ih =>
    obtain ⟨a, b⟩ := e
    simp only [lkup] at h
    by_cases hja : j = a
    · rw [if_pos hja] at h
      cases h; subst hja; exact List.mem_cons_self ..
    · rw [if_neg hja] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- After `tput`, under any getter that has the written nodes and extends `g`, the updated code
    has the new value. -/
theorem tget_put_same (F : Nat) (g : NG Sid Auth) (v' : Id) :
    ∀ n z c val i ws r, tput F g v' n z c val i = some (ws, r) →
      ∀ g' : NG Sid Auth, (∀ e ∈ ws, g' (v', e.1) = some e.2) →
      tget F g' n r c = some val
  | 0, z, c, val, i, ws, r, h, g', hg' => by
    simp only [tput, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := hg' _ (List.mem_singleton_self _)
    simp only at this
    simp only [tget, this]
    cases val <;> rfl
  | n + 1, z, c, val, i, ws, r, h, g', hg' => by
    simp only [tput] at h
    split at h
    · rename_i cs hz
      split at h
      · rename_i z' hc
        split at h
        · rename_i ws' r' hp
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hroot := hg' _ (List.mem_cons_self ..)
          simp only at hroot
          have hlt : c % F < cs.length := by
            rcases Nat.lt_or_ge (c % F) cs.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hc; cases hc
          simp only [tget, hroot, List.getElem?_set_self hlt]
          exact tget_put_same F g v' n z' (c / F) val i ws' r' hp g'
            (fun e he => hg' e (List.mem_cons_of_mem _ he))
        · cases h
      · cases h
    · cases h

/-- Codes with the same digits below depth `n + 1` that differ: they differ further down. -/
theorem div_ne_of_mod_eq {F c c' : Nat} (hm : c % F = c' % F) (hne : c ≠ c') : c / F ≠ c' / F := by
  intro hd; apply hne
  rw [← Nat.div_add_mod c F, ← Nat.div_add_mod c' F, hd, hm]

/-- Codes `c` and `c'` differ in one of their first `n` digits. -/
def Diff (F : Nat) : Nat → Nat → Nat → Prop
  | 0, _, _ => False
  | n + 1, c, c' => c % F ≠ c' % F ∨ Diff F n (c / F) (c' / F)

/-- Distinct codes below `F ^ n` differ in one of their first `n` digits. -/
theorem diff_of_ne (F : Nat) : ∀ n c c', c < F ^ n → c' < F ^ n → c ≠ c' → Diff F n c c'
  | 0, c, c', hc, hc', hne => by rw [Nat.pow_zero] at hc hc'; exact (hne (by omega)).elim
  | n + 1, c, c', hc, hc', hne => by
    by_cases hm : c % F = c' % F
    · right
      have hF : 0 < F := by
        cases F with
        | zero => rw [Nat.pow_succ, Nat.mul_zero] at hc; exact absurd hc (Nat.not_lt_zero _)
        | succ F => exact Nat.succ_pos _
      rw [Nat.pow_succ] at hc hc'
      exact diff_of_ne F n (c / F) (c' / F) ((Nat.div_lt_iff_lt_mul hF).mpr hc)
        ((Nat.div_lt_iff_lt_mul hF).mpr hc') (div_ne_of_mod_eq hm hne)
    · exact .inl hm

/-- After `tput`, under a getter that has the written nodes and extends `g`, every other code
    keeps the value it had. -/
theorem tget_put_other (F : Nat) (g : NG Sid Auth) (v' : Id) :
    ∀ n z c val i ws r, tput F g v' n z c val i = some (ws, r) →
      ∀ g' : NG Sid Auth, NExt g g' → (∀ e ∈ ws, g' (v', e.1) = some e.2) →
      ∀ c' x, Diff F n c' c → tget F g n z c' = some x → tget F g' n r c' = some x
  | 0, z, c, val, i, ws, r, h, g', hext, hg', c', x, hne, hx => hne.elim
  | n + 1, z, c, val, i, ws, r, h, g', hext, hg', c', x, hne, hx => by
    simp only [tput] at h
    split at h
    · rename_i cs hz
      split at h
      · rename_i z' hc
        split at h
        · rename_i ws' r' hp
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hroot := hg' _ (List.mem_cons_self ..)
          simp only at hroot
          simp only [tget, hz] at hx
          simp only [tget, hroot]
          by_cases hd : c' % F = c % F
          · rw [hd] at hx ⊢
            have hlt : c % F < cs.length := by
              rcases Nat.lt_or_ge (c % F) cs.length with h | h
              · exact h
              · rw [List.getElem?_eq_none h] at hc; cases hc
            rw [List.getElem?_set_self hlt]
            rw [hc] at hx
            have hne' : Diff F n (c' / F) (c / F) := hne.resolve_left (fun h => h hd)
            exact tget_put_other F g v' n z' (c / F) val i ws' r' hp g' hext
              (fun e he => hg' e (List.mem_cons_of_mem _ he)) (c' / F) x hne' hx
          · rw [List.getElem?_set_ne (Ne.symm hd)]
            split at hx
            · rename_i z'' hc''
              try simp only [hc'']
              exact tget_mono F hext n z'' (c' / F) x hx
            · cases hx
        · cases h
      · cases h
    · cases h

/-- `tput` succeeds wherever lookup does. -/
theorem tput_some (F : Nat) (g : NG Sid Auth) (v' : Id) :
    ∀ n z c val i x, tget F g n z c = some x → ∃ ws r, tput F g v' n z c val i = some (ws, r)
  | 0, z, c, val, i, x, _ => ⟨_, _, rfl⟩
  | n + 1, z, c, val, i, x, hx => by
    simp only [tget] at hx
    split at hx
    · rename_i cs hz
      split at hx
      · rename_i z' hc
        obtain ⟨ws1, r1, hp⟩ := tput_some F g v' n z' (c / F) val i x hx
        exact ⟨(i + n + 1, .inner (cs.set (c % F) r1)) :: ws1, (v', i + n + 1), by simp only [tput, hz, hc, hp]⟩
      · cases hx
    · cases hx

/-- `tput` reads only the lookup path. -/
theorem tput_congr (F : Nat) {g g' : NG Sid Auth} (v' : Id) :
    ∀ n z c val i x, tget F g n z c = some x → NAgree g g' → tget F g' n z c ≠ none →
      tput F g' v' n z c val i = tput F g v' n z c val i
  | 0, z, c, val, i, x, _, _, _ => rfl
  | n + 1, z, c, val, i, x, hx, hag, hy => by
    simp only [tget] at hx hy
    split at hx
    · rename_i cs hz
      split at hy
      · rename_i cs' hz'
        cases hag _ _ _ hz hz'
        split at hx
        · rename_i z' hc
          rw [hc] at hy
          simp only [tput, hz, hz', hc]
          rw [tput_congr F v' n z' (c / F) val i x hx hag hy]
        · cases hx
      · exact absurd rfl hy
    · cases hx

/-! ## Representation and batched updates -/

/-- The trie of depth `D` at `z` represents the map `m` on the codes `c < F ^ D`. -/
def TrieRep (F D : Nat) (g : NG Sid Auth) (z : NodeId) (m : Nat → Option (List Nat)) : Prop :=
  ∀ c, c < F ^ D → tget F g D z c = some (m c)

/-- Point updates, applied in order. -/
def updM (m : Nat → Option (List Nat)) : List (Nat × Option (List Nat)) → Nat → Option (List Nat)
  | [] => m
  | (c, v) :: us => updM (fun c' => if c' = c then v else m c') us

/-- Apply updates in order, each copying one path; fresh indices from `i`, `D + 1` per update.
    The new nodes come newest first. -/
def tputs (F D : Nat) (g : NG Sid Auth) (v' : Id) :
    NodeId → List (Nat × Option (List Nat)) → Nat → Option (List (Nat × Node Sid Auth) × NodeId)
  | r, [], _ => some ([], r)
  | r, (c, val) :: us, i =>
    match tput F g v' D r c val i with
    | some (ws₁, r₁) =>
      match tputs F D (ovl g v' ws₁) v' r₁ us (i + D + 1) with
      | some (ws₂, r₂) => some (ws₂ ++ ws₁, r₂)
      | none => none
    | none => none

theorem ovl_hit (g : NG Sid Auth) (v' : Id) {ws : List (Nat × Node Sid Auth)} {j : Nat}
    {n : Node Sid Auth} (h : lkup j ws = some n) : ovl g v' ws (v', j) = some n := by
  unfold ovl; rw [if_pos rfl, h]

theorem ovl_miss (g : NG Sid Auth) (v' : Id) {ws : List (Nat × Node Sid Auth)} {j : Nat}
    (h : lkup j ws = none) : ovl g v' ws (v', j) = g (v', j) := by
  unfold ovl; rw [if_pos rfl, h]

theorem ovl_nil (g : NG Sid Auth) (v' : Id) : ovl g v' [] = g := by
  funext z; simp only [ovl, lkup]; split <;> rfl

theorem lookup_append (ws₁ ws₂ : List (Nat × Node Sid Auth)) (j : Nat) :
    lkup j (ws₁ ++ ws₂) = match lkup j ws₁ with
      | some n => some n
      | none => lkup j ws₂ := by
  induction ws₁ with
  | nil => rfl
  | cons e ws ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.cons_append, lkup]
    by_cases hja : j = a
    · rw [if_pos hja, if_pos hja]
    · rw [if_neg hja, if_neg hja]; exact ih

theorem ovl_ovl (g : NG Sid Auth) (v' : Id) (ws₁ ws₂ : List (Nat × Node Sid Auth)) :
    ovl (ovl g v' ws₁) v' ws₂ = ovl g v' (ws₂ ++ ws₁) := by
  funext z
  by_cases hv : z.1 = v'
  · simp only [ovl, lookup_append, if_pos hv]
    cases lkup z.2 ws₂ <;> rfl
  · simp only [ovl, if_neg hv]

theorem mem_range_shift {i n j : Nat} : j ∈ (List.range n).reverse.map (i + ·) ↔ i ≤ j ∧ j < i + n := by
  simp only [List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ha i⟩
  · intro h; exact ⟨j - i, Nat.sub_lt_left_of_lt_add h.1 h.2, Nat.add_sub_cancel' h.1⟩

/-- The indices `i, …, i + n - 1` are distinct. -/
theorem shift_nodup (i : Nat) : ∀ n, ((List.range n).reverse.map (i + ·)).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_cons]
    refine List.nodup_cons.mpr ⟨fun h => ?_, shift_nodup i n⟩
    rw [mem_range_shift] at h
    exact Nat.lt_irrefl _ h.2

/-- The indices written by a batch lie in `[i, i + |us| (D + 1))`. -/
theorem tputs_idx (F D : Nat) (v' : Id) : ∀ (us : List (Nat × Option (List Nat))) (g : NG Sid Auth) r i ws r',
    tputs F D g v' r us i = some (ws, r') → ∀ e ∈ ws, i ≤ e.1 ∧ e.1 < i + us.length * (D + 1)
  | [], g, r, i, ws, r', h, e, he => by
    simp only [tputs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; cases he
  | (c, val) :: us, g, r, i, ws, r', h, e, he => by
    simp only [tputs] at h
    split at h
    · rename_i ws₁ r₁ hp
      split at h
      · rename_i ws₂ r₂ hq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases List.mem_append.mp he with he | he
        · have := tputs_idx F D v' us _ r₁ (i + D + 1) ws₂ r₂ hq e he
          simp only [List.length_cons, Nat.succ_mul]; generalize us.length * (D + 1) = P at *
          exact ⟨by omega, by omega⟩
        · obtain ⟨-, hws⟩ := tput_shape F g v' D r c val i ws₁ r₁ hp
          have hm : e.1 ∈ ws₁.map Prod.fst := List.mem_map.mpr ⟨e, he, rfl⟩
          rw [hws, mem_range_shift] at hm
          simp only [List.length_cons, Nat.succ_mul]; generalize us.length * (D + 1) = P at *
          exact ⟨by omega, by omega⟩
      · cases h
    · cases h

/-- A batch of updates on a trie representing `m`: it succeeds, and under any getter that
    extends the overlay of its nodes, the new root represents `m` with the updates applied —
    provided the indices it writes are fresh. -/
theorem tputs_rep (F D : Nat) (v' : Id) : ∀ (us : List (Nat × Option (List Nat))) (g : NG Sid Auth) r i m,
    TrieRep F D g r m → (∀ u ∈ us, u.1 < F ^ D) →
    (∀ j, i ≤ j → j < i + us.length * (D + 1) → g (v', j) = none) →
    ∃ ws r', tputs F D g v' r us i = some (ws, r') ∧ TrieRep F D (ovl g v' ws) r' (updM m us)
  | [], g, r, i, m, hrep, _, _ => ⟨[], r, rfl, by
      intro c hc; rw [ovl_nil]; exact hrep c hc⟩
  | (c, val) :: us, g, r, i, m, hrep, hus, hf => by
    have hc : c < F ^ D := hus _ (List.mem_cons_self ..)
    obtain ⟨ws₁, r₁, hp⟩ := tput_some F g v' D r c val i _ (hrep c hc)
    obtain ⟨-, hws⟩ := tput_shape F g v' D r c val i ws₁ r₁ hp
    have hf₁ : ∀ j ∈ ws₁.map Prod.fst, g (v', j) = none := by
      intro j hj; rw [hws, mem_range_shift] at hj
      exact hf j hj.1 (by simp only [List.length_cons, Nat.succ_mul]; generalize us.length * (D + 1) = P at *; omega)
    have hext := ovl_ext g v' ws₁ hf₁
    have hhas : ∀ e ∈ ws₁, ovl g v' ws₁ (v', e.1) = some e.2 := by
      intro e he
      have hnd : (ws₁.map Prod.fst).Nodup := by
        rw [hws]
        exact shift_nodup i _
      exact ovl_hit _ _ (lookup_of_mem_nodup hnd he)
    have hrep₁ : TrieRep F D (ovl g v' ws₁) r₁ (fun c' => if c' = c then val else m c') := by
      intro c' hc'
      by_cases he : c' = c
      · subst he
        have hv : (fun c'' => if c'' = c' then val else m c'') c' = val := if_pos rfl
        rw [hv]
        exact tget_put_same F g v' D r c' val i ws₁ r₁ hp _ hhas
      · have hv : (fun c'' => if c'' = c then val else m c'') c' = m c' := if_neg he
        rw [hv]
        exact tget_put_other F g v' D r c val i ws₁ r₁ hp _ hext hhas c' (m c')
          (diff_of_ne F D c' c hc' hc he) (hrep c' hc')
    have hf₂ : ∀ j, i + D + 1 ≤ j → j < i + D + 1 + us.length * (D + 1) →
        ovl g v' ws₁ (v', j) = none := by
      intro j h1 h2
      have hnot : j ∉ ws₁.map Prod.fst := by rw [hws, mem_range_shift]; intro hh; generalize us.length * (D + 1) = P at *; omega
      rw [ovl_miss _ _ (lookup_none_of_not_mem hnot)]
      exact hf j (by generalize us.length * (D + 1) = P at *; omega) (by simp only [List.length_cons, Nat.succ_mul]; generalize us.length * (D + 1) = P at *; omega)
    obtain ⟨ws₂, r₂, hq, hrep₂⟩ := tputs_rep F D v' us (ovl g v' ws₁) r₁ (i + D + 1) _ hrep₁
      (fun u hu => hus u (List.mem_cons_of_mem _ hu)) hf₂
    refine ⟨ws₂ ++ ws₁, r₂, by simp only [tputs, hp, hq], ?_⟩
    rw [← ovl_ovl]; exact hrep₂

/-- The indices a batch writes are distinct. -/
theorem tputs_nodup (F D : Nat) (v' : Id) : ∀ (us : List (Nat × Option (List Nat))) (g : NG Sid Auth) r i ws r',
    tputs F D g v' r us i = some (ws, r') → (ws.map Prod.fst).Nodup
  | [], g, r, i, ws, r', h => by
    simp only [tputs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | (c, val) :: us, g, r, i, ws, r', h => by
    simp only [tputs] at h
    split at h
    · rename_i ws₁ r₁ hp
      split at h
      · rename_i ws₂ r₂ hq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨-, hws⟩ := tput_shape F g v' D r c val i ws₁ r₁ hp
        have h₂ := tputs_nodup F D v' us _ r₁ (i + D + 1) ws₂ r₂ hq
        have hi₂ := tputs_idx F D v' us _ r₁ (i + D + 1) ws₂ r₂ hq
        rw [List.map_append]
        refine List.nodup_append.mpr ⟨h₂, ?_, ?_⟩
        · rw [hws]
          exact shift_nodup i _
        · intro a ha b hb hab
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
          rw [hws, mem_range_shift] at hb
          have := hi₂ e he
          generalize us.length * (D + 1) = P at *; omega
      · cases h
    · cases h

theorem TrieRep.mono {F D : Nat} {g g' : NG Sid Auth} {z : NodeId} {m : Nat → Option (List Nat)}
    (h : TrieRep F D g z m) (he : NExt g g') : TrieRep F D g' z m :=
  fun c hc => tget_mono F he D z c _ (h c hc)

end Entelia.Engine.Index
