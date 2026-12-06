/-
  Entelia-Core — Contracts: the Provider contract P (`spec/core.md` C4.2)

  `ResultOf(req, ρ, {g}, S)`: `S` is the spawn of a child with initial data allowed by `Prov`
  and the environment clause, the provider keeping the spawn end `q`; for the `G` that `Prov`
  chose, a dup across each `k ∈ G` with its new end transferred over `q`; and, for a channel
  request (`ρ ≠ ext`), a dup across `q` whose new end `g` is transferred over `ρ`. In that
  commit, the endpoints given to the child (transferred over `q`, or allocated across `q`)
  are exactly those of `S`. Other spawns (a provider's own helpers) are unconstrained.

  "Given to the child" covers every channel whose other end the child holds while the provider
  holds the near end in that commit: `q`, `g` before its transfer, and the far end of an
  access end the provider holds itself (`o(k̄)` the provider). A transfer over, or a dup
  across, any of these gives the child an endpoint (Rules 5.5, 5.6); C4.2's parenthetical
  names only `q`. (Correction pending approval, 2026-12-07.)
-/

import Entelia.Core.Contract.Environment

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C]

/-- C4.1, C4.2: a provider role: its provisioning requests, its acceptance policy at the
    read, and `Prov(Λ, ρ, req, v, G)`: on the view at the spawn, for a request `req` received
    through `ρ` (`none`: external), child data `v` and access endpoints `G`. -/
structure PRole (E C : Type) where
  req : C → Prop
  Acc : Policy E C
  Prov : LView E C → Option (Ref E) → C → C → List (Ref E) → Prop

/-- One access endpoint `k ∈ G`: the dup across `k` at index `d` allocating `f` with sign
    `σ`, and the transfer of the provider's new end `⟨f, σ⟩` over `q` at index `x`. -/
structure AccessStep (E : Type) where
  k : Ref E
  d : Nat
  x : Nat
  f : E
  σ : Sign

/-- A step gives the child behind spawn end `q` an endpoint: a transfer over `q`, or a dup
    across `q` (whose far new end goes to the owner of `q̄`). -/
def GivesOver (q : Ref E) : LStep E C → Prop
  | .xfer _ q' => q' = q
  | .dup q' _ _ => q' = q
  | _ => False

/-- The handover of a channel request: the dup across `q` at `j1` allocating `f` with sign
    `σ`, and the transfer of the provider's new end `g = ⟨f, σ⟩` over `ρ` at `j2`. The child's
    end is `h = ⟨f, σ.flip⟩`. -/
structure HandStep (E : Type) where
  j1 : Nat
  j2 : Nat
  f : E
  σ : Sign

/-- The child's handover end `h`. -/
def HandStep.h (hd : HandStep E) : Ref E := ⟨hd.f, hd.σ.flip⟩

/-- The requester's handover end `g`. -/
def HandStep.g (hd : HandStep E) : Ref E := ⟨hd.f, hd.σ⟩

/-- The child's access end for `k`. -/
def AccessStep.child (a : AccessStep E) : Ref E := ⟨a.f, a.σ⟩

/-- The near ends of the child's channels in the creating commit: `q`, the far ends of its
    access ends, and `g` until it is transferred. A step gives the child an endpoint exactly
    when it transfers over, or dups across, one of these that the provider holds. -/
def childFar (q : Ref E) (acc : List (AccessStep E)) (hand : Option (HandStep E)) :
    List (Ref E) :=
  q :: acc.map (fun a => a.child.dual) ++ (hand.map (·.g)).toList

/-- C4.2: `ResultOf(req, ρ, N, S)` in a commit with view `Λ` and steps `lw`, with the spawn of
    data `v` at index `i` and spawn end `q`, the access steps `acc` (for `G = acc.map k`) and
    the handover `hand`. `env` is the environment clause (C6.1) that applies. -/
def ProvEffWith (env : EnvClause E C) (P : PRole E C) (m : C) (ρ : Option (Ref E))
    (N : List (Ref E)) (Λ : LView E C) (lw : List (LStep E C)) (S : List Nat) (i : Nat)
    (q : Ref E) (v : C) (acc : List (AccessStep E)) (hand : Option (HandStep E)) : Prop :=
  lw[i]? = some (LStep.spawn v q.chan q.sign) ∧
  (∃ Λi, lviewAfter Λ (lw.take i) = some Λi ∧ P.Prov Λi ρ m v (acc.map (·.k))) ∧
  (∀ a ∈ acc, lw[a.d]? = some (LStep.dup a.k a.f a.σ) ∧ lw[a.x]? = some (LStep.xfer a.child q)) ∧
  (match ρ, hand with
   | none, none => N = []
   | some cb, some hd =>
     lw[hd.j1]? = some (LStep.dup q hd.f hd.σ) ∧ lw[hd.j2]? = some (LStep.xfer hd.g cb) ∧
       N = [hd.g]
   | _, _ => False) ∧
  env v q.dual (acc.map (·.child)) (hand.map (·.h)) ∧
  (∀ j, j ∈ S ↔ j = i ∨ (∃ a ∈ acc, j = a.d ∨ j = a.x) ∨
    (∃ hd, hand = some hd ∧ (j = hd.j1 ∨ j = hd.j2))) ∧
  (∀ (j : Nat), ∀ t, lw[j]? = some t → (∃ r ∈ childFar q acc hand, GivesOver r t) → j ∈ S)

/-- C4.2: `ResultOf` with the spawn at index `i` and spawn end `q`. -/
def ProvEffAt (env : EnvClause E C) (P : PRole E C) (m : C) (ρ : Option (Ref E))
    (N : List (Ref E)) (Λ : LView E C) (lw : List (LStep E C)) (S : List Nat) (i : Nat)
    (q : Ref E) : Prop :=
  ∃ v acc hand, ProvEffWith env P m ρ N Λ lw S i q v acc hand

/-- C4.2: `ResultOf` of the provider role, for X1: some spawn and spawn end. -/
def ProvEff (env : EnvClause E C) (P : PRole E C) (m : C) (ρ : Option (Ref E))
    (N : List (Ref E)) (Λ : LView E C) (lw : List (LStep E C)) (S : List Nat) : Prop :=
  ∃ i q, ProvEffAt env P m ρ N Λ lw S i q

/-- C4.2 (contract P) on the provider's retained history: X1 with the provider's acceptance
    policy and effects (environment clause E0, E2, E3), and X2 for its requests. A refusal
    has no effect steps assigned. -/
def PContract (π : Protocol E C) (ρE : EnvRep E C) (P : PRole E C)
    (h : List (LCommit E C)) : Prop :=
  X1 π (fun Λ cb m => P.req m ∧ P.Acc Λ cb m)
    (fun m cb N Λ lw S => P.req m ∧ ProvEff (EnvProv ρE) P m (some cb) N Λ lw S) h ∧
  X2 π P.req

end Entelia.Core
