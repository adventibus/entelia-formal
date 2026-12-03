/-
  Entelia Engine — the general distributed machine
  Source: `spec/engine.md` §1 (E1.1–E1.7).

  A minimal model of a physical execution environment, with no Entelia notion:
  - a machine is a local state space, an initial state per incarnation, and three program
    relations: local computation, send, receive (E1.1);
  - the network is a list of packets read as a multiset: any packet may be received, lost or
    duplicated (E1.2, E1.4);
  - an API is not a separate object: it is message kinds and the program steps handling them
    (E1.3);
  - the Store is a distinguished service that does not crash. A transaction `(R, φ, W)` is
    one reduction: requested by a send, applied by the Store, answered by a response (E1.5);
  - a system is a family of machines, an access policy and an initial Store (E1.6). Its
    reduction `Step` is the union of local, send, receive, Store and fault steps.

  Proved here: the basic facts of E1.7 — only a Store step changes the Store, only with an
  allowed transaction; every fault leaves the Store unchanged.
-/

import Entelia.Foundation.M0_StateMachine

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation

/-! ## Store transactions (E1.5) -/

/-- A Store transaction `T = (R, φ, W)`: read keys, condition on the values read, writes
    (`none` deletes). -/
structure Txn (Key Val : Type) where
  R : List Key
  cond : (Key → Option Val) → Bool
  W : List (Key × Option Val)

/-- A Store response: the values read and whether the writes were applied, or a denial. -/
inductive Resp (Key Val : Type) where
  | ok (read : Key → Option Val) (applied : Bool)
  | denied

section StoreOps
variable {Key Val : Type} [DecidableEq Key]

/-- `s|_R`. -/
def restrict (s : Key → Option Val) (R : List Key) : Key → Option Val :=
  fun k => if k ∈ R then s k else none

/-- `s[W]`; the first write of a key wins. -/
def update (s : Key → Option Val) : List (Key × Option Val) → Key → Option Val
  | [] => s
  | (k, v) :: W => fun k' => if k' = k then v else update s W k'

/-- `φ(s|_R)`. -/
def Txn.applies (T : Txn Key Val) (s : Key → Option Val) : Bool :=
  T.cond (restrict s T.R)

/-- E1.5: `s ↦ s[W]` if `φ(s|_R)`, else `s`. -/
def Txn.apply (T : Txn Key Val) (s : Key → Option Val) : Key → Option Val :=
  if T.applies s then update s T.W else s

/-- The response to `T` on `s`. -/
def Txn.resp (T : Txn Key Val) (s : Key → Option Val) : Resp Key Val :=
  .ok (restrict s T.R) (T.applies s)

theorem update_not_mem {s : Key → Option Val} {W : List (Key × Option Val)} {k : Key}
    (h : ∀ v, (k, v) ∉ W) : update s W k = s k := by
  induction W with
  | nil => rfl
  | cons kv W ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [update]
    by_cases hk : k = k'
    · subst hk; exact absurd (List.Mem.head _) (h v')
    · simp only [hk, ite_false]
      exact ih (fun v hv => h v (List.Mem.tail _ hv))

/-- Keys outside the write set keep their values. -/
theorem Txn.apply_frame (T : Txn Key Val) (s : Key → Option Val) {k : Key}
    (h : ∀ v, (k, v) ∉ T.W) : T.apply s k = s k := by
  unfold Txn.apply
  cases T.applies s
  · rfl
  · exact update_not_mem h

end StoreOps

/-! ## Addresses, packets, machines (E1.1–E1.3) -/

/-- An address: a machine, or the Store. -/
inductive Addr (I : Type) where
  | mach (i : I)
  | store
  deriving DecidableEq

/-- Packet content: a program message, a Store request with its tag, or a Store response. -/
inductive Content (Msg Tag Key Val : Type) where
  | msg (m : Msg)
  | req (t : Tag) (T : Txn Key Val)
  | resp (t : Tag) (r : Resp Key Val)

/-- E1.2: a packet `(i, j, v)`. -/
structure Packet (I Msg Tag Key Val : Type) where
  src : Addr I
  dst : Addr I
  body : Content Msg Tag Key Val

/-- E1.1: a machine `P = (X, x⁰, δ^τ, δ^snd, δ^rcv)`. The three relations are separate fields,
    since they have different types. The initial state takes the incarnation number (E1.4). -/
structure Machine (I Msg Tag Key Val : Type) : Type 1 where
  X : Type
  init : Nat → X
  tau : X → X → Prop
  snd : X → Addr I → Content Msg Tag Key Val → X → Prop
  rcv : X → Addr I → Content Msg Tag Key Val → X → Prop

/-! ## Systems and their reduction (E1.4, E1.6) -/

/-- E1.6: a distributed machine system `(P, σ, Allowed)` with an initial Store. -/
structure System (I Msg Tag Key Val : Type) : Type 1 where
  P : I → Machine I Msg Tag Key Val
  allowed : I → Txn Key Val → Prop
  s0 : Key → Option Val

variable {I Msg Tag Key Val : Type}

/-- E1.6: `d = (p, inc, s, n)`; `p i = none` is `⊥` (crashed). -/
structure SysState (D : System I Msg Tag Key Val) where
  p : (i : I) → Option (D.P i).X
  inc : I → Nat
  s : Key → Option Val
  n : List (Packet I Msg Tag Key Val)

/-- Dependent function update. -/
def upd [DecidableEq I] {F : I → Type} (f : (i : I) → F i) (i : I) (x : F i) :
    (j : I) → F j :=
  fun j => if h : j = i then cast (congrArg F h).symm x else f j

/-- Non-dependent function update. -/
def upd' [DecidableEq I] {β : Type} (f : I → β) (i : I) (x : β) : I → β :=
  fun j => if j = i then x else f j

theorem upd_same [DecidableEq I] {F : I → Type} (f : (i : I) → F i) (i : I) (x : F i) :
    upd f i x i = x := by
  simp [upd]

theorem upd_ne [DecidableEq I] {F : I → Type} (f : (i : I) → F i) {i j : I} (x : F i)
    (h : j ≠ i) : upd f i x j = f j := by
  simp [upd, h]

variable [DecidableEq I] [DecidableEq Key]

/-- `d⁰`: every machine at incarnation 0, the initial Store, an empty network. -/
def SysState.init (D : System I Msg Tag Key Val) : SysState D :=
  ⟨fun i => some ((D.P i).init 0), fun _ => 0, D.s0, []⟩

/-- E1.4, E1.6: the reduction `→_D`, the union of local, send, receive, Store, network and
    fault steps. Each changes only what it names. -/
inductive Step (D : System I Msg Tag Key Val) : SysState D → SysState D → Prop where
  /-- Local(i): `P_i[x] → P_i[x']`. -/
  | local {d : SysState D} {i : I} {x x' : (D.P i).X} :
      d.p i = some x → (D.P i).tau x x' →
      Step D d { d with p := upd d.p i (some x') }
  /-- Send(i, a, c): `P_i[x] + N[n] → P_i[x'] + N[n + (i, a, c)]`. -/
  | send {d : SysState D} {i : I} {x x' : (D.P i).X} {a : Addr I}
      {c : Content Msg Tag Key Val} :
      d.p i = some x → (D.P i).snd x a c x' →
      Step D d { d with p := upd d.p i (some x'), n := ⟨.mach i, a, c⟩ :: d.n }
  /-- Receive(a, j, c): `P_j[y] + N[n + (a, j, c)] → P_j[y'] + N[n]`. -/
  | recv {d : SysState D} {j : I} {y y' : (D.P j).X} {a : Addr I}
      {c : Content Msg Tag Key Val} {n₁ n₂ : List (Packet I Msg Tag Key Val)} :
      d.n = n₁ ++ ⟨a, .mach j, c⟩ :: n₂ → d.p j = some y → (D.P j).rcv y a c y' →
      Step D d { d with p := upd d.p j (some y'), n := n₁ ++ n₂ }
  /-- Store(i, t, T), allowed: `S[s] + N[n + T_i] → S[s'] + N[n + R_i]`. -/
  | store {d : SysState D} {i : I} {t : Tag} {T : Txn Key Val}
      {n₁ n₂ : List (Packet I Msg Tag Key Val)} :
      d.n = n₁ ++ ⟨.mach i, .store, .req t T⟩ :: n₂ → D.allowed i T →
      Step D d { d with s := T.apply d.s,
                        n := ⟨.store, .mach i, .resp t (T.resp d.s)⟩ :: (n₁ ++ n₂) }
  /-- Store(i, t, T), not allowed: the Store answers `denied` and changes nothing. -/
  | denied {d : SysState D} {i : I} {t : Tag} {T : Txn Key Val}
      {n₁ n₂ : List (Packet I Msg Tag Key Val)} :
      d.n = n₁ ++ ⟨.mach i, .store, .req t T⟩ :: n₂ → ¬ D.allowed i T →
      Step D d { d with n := ⟨.store, .mach i, .resp t .denied⟩ :: (n₁ ++ n₂) }
  /-- Loss: `N[n + m] → N[n]`. -/
  | loss {d : SysState D} {m : Packet I Msg Tag Key Val} {n₁ n₂ : List (Packet I Msg Tag Key Val)} :
      d.n = n₁ ++ m :: n₂ → Step D d { d with n := n₁ ++ n₂ }
  /-- Duplication: `N[n + m] → N[n + m + m]`. -/
  | dup {d : SysState D} {m : Packet I Msg Tag Key Val} {n₁ n₂ : List (Packet I Msg Tag Key Val)} :
      d.n = n₁ ++ m :: n₂ → Step D d { d with n := m :: d.n }
  /-- Crash: `P_i[x] → P_i[⊥]`. -/
  | crash {d : SysState D} {i : I} {x : (D.P i).X} :
      d.p i = some x → Step D d { d with p := upd d.p i none }
  /-- Restart: `P_i[⊥] → P_i[x⁰(inc_i + 1)]`. -/
  | restart {d : SysState D} {i : I} :
      d.p i = none →
      Step D d { d with p := upd d.p i (some ((D.P i).init (d.inc i + 1))),
                        inc := upd' d.inc i (d.inc i + 1) }

/-- The system as a Foundation state machine. -/
def System.machine (D : System I Msg Tag Key Val) : StateMachine (SysState D) where
  δ := Step D

/-- Reachable system states. -/
def System.Reach (D : System I Msg Tag Key Val) (d : SysState D) : Prop :=
  D.machine.Reachable (· = SysState.init D) d

/-! ## Basic facts (E1.7) -/

/-- The step is a fault: crash, restart, loss or duplication. -/
inductive IsFault (D : System I Msg Tag Key Val) : SysState D → SysState D → Prop where
  | loss {d : SysState D} {m : Packet I Msg Tag Key Val} {n₁ n₂ : List (Packet I Msg Tag Key Val)} :
      d.n = n₁ ++ m :: n₂ → IsFault D d { d with n := n₁ ++ n₂ }
  | dup {d : SysState D} {m : Packet I Msg Tag Key Val} {n₁ n₂ : List (Packet I Msg Tag Key Val)} :
      d.n = n₁ ++ m :: n₂ → IsFault D d { d with n := m :: d.n }
  | crash {d : SysState D} {i : I} {x : (D.P i).X} :
      d.p i = some x → IsFault D d { d with p := upd d.p i none }
  | restart {d : SysState D} {i : I} :
      d.p i = none →
      IsFault D d { d with p := upd d.p i (some ((D.P i).init (d.inc i + 1))),
                           inc := upd' d.inc i (d.inc i + 1) }

/-- E1.7 (1, 2): a step leaves the Store unchanged, or applies a transaction allowed for the
    machine that requested it. -/
theorem store_change {D : System I Msg Tag Key Val} {d d' : SysState D} (h : Step D d d') :
    d'.s = d.s ∨ ∃ i t T n₁ n₂, d.n = n₁ ++ ⟨.mach i, .store, .req t T⟩ :: n₂ ∧
      D.allowed i T ∧ d'.s = T.apply d.s := by
  cases h with
  | store hn ha => exact .inr ⟨_, _, _, _, _, hn, ha, rfl⟩
  | _ => exact .inl rfl

/-- E1.7 (2): every fault leaves the Store unchanged; in particular `Crash_i` does. -/
theorem fault_store {D : System I Msg Tag Key Val} {d d' : SysState D} (h : IsFault D d d') :
    d'.s = d.s := by
  cases h <;> rfl

/-- Every fault is a step. -/
theorem IsFault.step {D : System I Msg Tag Key Val} {d d' : SysState D} (h : IsFault D d d') :
    Step D d d' := by
  cases h with
  | loss hn => exact .loss hn
  | dup hn => exact .dup hn
  | crash hx => exact .crash hx
  | restart hx => exact .restart hx

/-- E1.7 (1), lifted to runs: if no machine satisfying `P` may write, a Store invariant `Q`
    preserved by every transaction any other machine may submit holds forever. -/
theorem store_invariant {D : System I Msg Tag Key Val} (Q : (Key → Option Val) → Prop)
    (hQ : ∀ i T s, D.allowed i T → Q s → Q (T.apply s)) (h0 : Q D.s0) :
    ∀ d, D.Reach d → Q d.s := by
  intro d hd
  induction hd with
  | init h => subst h; exact h0
  | step _ hst ih =>
    rcases store_change hst with h | ⟨i, t, T, n₁, n₂, _, ha, h⟩
    · rw [h]; exact ih
    · rw [h]; exact hQ i T _ ha ih

/-- A local invariant of machine `i`: if every incarnation starts in `Inv` and its local, send
    and receive steps keep `Inv`, then `Inv` holds of machine `i`'s state in every reachable
    system state. Other machines, the Store, the network and faults cannot break it. -/
theorem machine_invariant {D : System I Msg Tag Key Val} (i : I) (Inv : (D.P i).X → Prop)
    (h0 : ∀ ι, Inv ((D.P i).init ι))
    (hτ : ∀ x x', Inv x → (D.P i).tau x x' → Inv x')
    (hs : ∀ x a c x', Inv x → (D.P i).snd x a c x' → Inv x')
    (hr : ∀ x a c x', Inv x → (D.P i).rcv x a c x' → Inv x') :
    ∀ d, D.Reach d → ∀ x, d.p i = some x → Inv x := by
  intro d hd
  induction hd with
  | init h => subst h; intro x hx; simp [SysState.init] at hx; subst hx; exact h0 0
  | step _ hst ih =>
    intro y hy
    cases hst with
    | @«local» j x x' hx ht =>
      by_cases hj : i = j
      · subst hj; dsimp only at hy; rw [upd_same] at hy; cases hy; exact hτ _ _ (ih _ hx) ht
      · dsimp only at hy; rw [upd_ne _ _ hj] at hy; exact ih _ hy
    | @send j x x' a c hx ht =>
      by_cases hj : i = j
      · subst hj; dsimp only at hy; rw [upd_same] at hy; cases hy; exact hs _ _ _ _ (ih _ hx) ht
      · dsimp only at hy; rw [upd_ne _ _ hj] at hy; exact ih _ hy
    | @recv j x x' a c n₁ n₂ _ hx ht =>
      by_cases hj : i = j
      · subst hj; dsimp only at hy; rw [upd_same] at hy; cases hy; exact hr _ _ _ _ (ih _ hx) ht
      · dsimp only at hy; rw [upd_ne _ _ hj] at hy; exact ih _ hy
    | store => exact ih _ hy
    | denied => exact ih _ hy
    | loss => exact ih _ hy
    | dup => exact ih _ hy
    | @crash j x hx =>
      by_cases hj : i = j
      · subst hj; dsimp only at hy; rw [upd_same] at hy; cases hy
      · dsimp only at hy; rw [upd_ne _ _ hj] at hy; exact ih _ hy
    | @restart j hx =>
      by_cases hj : i = j
      · subst hj; dsimp only at hy; rw [upd_same] at hy; cases hy; exact h0 _
      · dsimp only at hy; rw [upd_ne _ _ hj] at hy; exact ih _ hy

end Entelia.Engine
