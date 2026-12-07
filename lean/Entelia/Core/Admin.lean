/-
  Entelia-Core — User and Root as Standard Programs (`spec/core.md` C11.1, C11.2)

  The administrative interface `u` and the registry Root, written with the Standard Program
  Model (C9) over shared parameters (`Admin`): `u`'s administrative endpoint `e₀⁺`
  (Root reads configuration through its peer `e₀⁻`), the encoding of Root's requests as
  messages and its partial inverse, the initial data of the children Root creates, and the
  encodings of both programs' states.

  * User (C11.1): state, the administrative items not yet sent. External events append items
    (the only way an item enters the state); channel events leave the state unchanged.
    Transitions write the requests of a non-empty prefix of `send` items on `e₀⁺`, or take
    the register path for a first `regVia n p` item: dup across `p`, transfer the new end to
    Root over `e₀⁺`, write `register(n, ⟨g, σ⟩)` on `e₀⁺`. No rest: the User waits for
    external input.
  * Root (C11.2): state, its entries `D_r` and the accepted work. Handlers read a request
    through an endpoint `p` and change only the state: from `e₀⁻`, `create` and `lookup`
    record work, `register(n, f)` records `(n, f)` when `RegisterAllowed` (`f` in the view,
    `f ≠ e₀⁻`, `n` unused), `unregister(n)` removes `n`; from any `p`, `lookup` records work;
    any request may be dropped (state unchanged). Transitions do the first piece of work:
    create (spawn the child with `init k`, keep the spawn end, record it, if `n` is unused),
    connect (dup across the entry `q`, transfer the new end over `p`), or drop it.

  No new primitive: both are Standard Programs, so their translations are SEM programs when
  valid (P-1).
-/

import Entelia.Core.Proofs.History

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized

set_option linter.unusedSectionVars false

/-- Root's requests (C11.2.2). -/
inductive RReq (N E K : Type) where
  | create (n : N) (k : K)
  | register (n : N) (f : Endpoint E)
  | unregister (n : N)
  | lookup (n : N)
  deriving DecidableEq

/-- The User's administrative items (C11.1). -/
inductive Item (N E K : Type) where
  | send (r : RReq N E K)
  | regVia (n : N) (p : Endpoint E)
  deriving DecidableEq

/-- Root's accepted work (C11.2.2). -/
inductive Job (N E K : Type) where
  | create (n : N) (k : K)
  | connect (n : N) (p : Endpoint E)
  deriving DecidableEq

/-- The parameters User and Root share. -/
structure Admin (N E K C : Type) where
  /-- `u`'s administrative endpoint `e₀⁺`; Root reads configuration through `e₀⁻`. -/
  e0 : Endpoint E
  msg : RReq N E K → C
  req : C → Option (RReq N E K)
  /-- The initial data of a child Root creates. -/
  init : K → C
  uenc : List (Item N E K) → C
  uget : C → Option (List (Item N E K))
  renc : List (N × Endpoint E) × List (Job N E K) → C
  rget : C → Option (List (N × Endpoint E) × List (Job N E K))

variable {N E K C : Type} [DecidableEq N] [DecidableEq E] [CommMonoid C]

/-- The names of a registry. -/
def regNames (D : List (N × Endpoint E)) : List N := D.map Prod.fst

namespace Admin

variable (A : Admin N E K C)

/-- The writes of the requests `rs` on `e₀⁺`, from data `d`. -/
def sendFrag (d : C) : List (RReq N E K) → List (LocalStep E C)
  | [] => []
  | r :: rs => .compute (d + A.msg r) :: .write A.e0 d (A.msg r) :: sendFrag d rs

/-- The register path's fragment (C11.1, C11.2.2). -/
def regFrag (d : C) (n : N) (p : Endpoint E) (g : E) (σ : Sign) : List (LocalStep E C) :=
  [.duplicate p g σ, .transfer ⟨g, σ⟩ A.e0, .compute (d + A.msg (.register n ⟨g, σ⟩)),
    .write A.e0 d (A.msg (.register n ⟨g, σ⟩))]

/-- C11.1: the User program. -/
def userP (I : Instance E C) (τ : I.T) : SProg I τ where
  X := List (Item N E K)
  Ctl := Unit
  ctl _ := ()
  In := List (Item N E K)
  get := A.uget
  enc := A.uenc
  Init x := x = []
  Admit _ _ _ := True
  H _ x e x' := match e with
    | .ext l => x' = x ++ l
    | .chan _ _ => x' = x
  T _ x o x' :=
    (∃ rs, rs ≠ [] ∧ x = rs.map .send ++ x' ∧ o = A.sendFrag (A.uenc x) rs) ∨
    (∃ n p g σ, x = .regVia n p :: x' ∧ o = A.regFrag (A.uenc x) n p g σ)
  Rest _ _ := False
  Rt _ _ := True
  Rh _ _ := True

/-- C11.2.2: `RegisterAllowed(Λ, n, f)`. -/
def RegisterAllowed (Λ : LocalView E C) (D : List (N × Endpoint E)) (n : N) (f : Endpoint E) : Prop :=
  Λ.owned f ∧ f ≠ A.e0.dual ∧ n ∉ regNames D

/-- C11.2: Root's handlers, for a message `m` read through `p`. -/
def RootH (Λ : LocalView E C) (x : List (N × Endpoint E) × List (Job N E K)) (p : Endpoint E) (m : C)
    (x' : List (N × Endpoint E) × List (Job N E K)) : Prop :=
  x' = x ∨
  (p = A.e0.dual ∧ ∃ n k, A.req m = some (.create n k) ∧ x' = (x.1, x.2 ++ [.create n k])) ∨
  (p = A.e0.dual ∧ ∃ n f, A.req m = some (.register n f) ∧ A.RegisterAllowed Λ x.1 n f ∧
    x' = ((n, f) :: x.1, x.2)) ∨
  (p = A.e0.dual ∧ ∃ n, A.req m = some (.unregister n) ∧
    x' = (x.1.filter (fun e => decide (e.1 ≠ n)), x.2)) ∨
  (∃ n, A.req m = some (.lookup n) ∧ x' = (x.1, x.2 ++ [.connect n p]))

/-- C11.2: Root's transitions. -/
def RootT (x : List (N × Endpoint E) × List (Job N E K)) (o : List (LocalStep E C))
    (x' : List (N × Endpoint E) × List (Job N E K)) : Prop :=
  (∃ j js, x.2 = j :: js ∧ o = [] ∧ x' = (x.1, js)) ∨
  (∃ n k js e σ, x.2 = .create n k :: js ∧ n ∉ regNames x.1 ∧
    o = [.compute (A.renc x + A.init k), .spawn (A.init k) e σ] ∧ x' = ((n, ⟨e, σ⟩) :: x.1, js)) ∨
  (∃ n p js q f σ, x.2 = .connect n p :: js ∧ (n, q) ∈ x.1 ∧
    o = [.duplicate q f σ, .transfer ⟨f, σ⟩ p] ∧ x' = (x.1, js))

/-- C11.2: the Root program. -/
def rootP (I : Instance E C) (τ : I.T) : SProg I τ where
  X := List (N × Endpoint E) × List (Job N E K)
  Ctl := Unit
  ctl _ := ()
  In := Empty
  get := A.rget
  enc := A.renc
  Init x := x = ([], [])
  Admit _ _ e := ∃ p m, e = .chan p m
  H Λ x e x' := ∃ p m, e = .chan p m ∧ A.RootH Λ x p m x'
  T _ x o x' := A.RootT x o x'
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end Admin

end Entelia.Core
