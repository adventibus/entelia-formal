/-
  Entelia-Core — User and Root as Standard Programs (`spec/core.md`: the User program, the Root program)

  The administrative interface `u` and the registry Root, written with the Standard Program
  Model (the Standard Program Model) over shared parameters (`UserRootParams`): `u`'s administrative
  endpoint `e₀⁺` (Root reads configuration through its peer `e₀⁻`), the encoding of Root's requests as
  messages and its partial inverse, the initial data of the children Root creates, and the
  encodings of both programs' states.

  * User (the User program): state, the administrative items not yet sent. External events append items
    (the only way an item enters the state); channel events leave the state unchanged.
    Transitions write the requests of a non-empty prefix of `send` items on `e₀⁺`, or take
    the register path for a first `registerVia n p` item: dup across `p`, transfer the new end to
    Root over `e₀⁺`, write `register(n, ⟨g, σ⟩)` on `e₀⁺`. No rest: the User waits for
    external input.
  * Root (the Root program): state, its entries `D_r` and the accepted work. Handlers read a request
    through an endpoint `p` and change only the state: from `e₀⁻`, `create` and `lookup`
    record work, `register(n, f)` records `(n, f)` when `RegisterAllowed` (`f` in the view,
    `f ≠ e₀⁻`, `n` unused), `unregister(n)` removes `n`; from any `p`, `lookup` records work;
    any request may be dropped (state unchanged). Transitions do the first piece of work:
    create (spawn the child with `init k`, keep the spawn end, record it, if `n` is unused),
    connect (dup across the entry `q`, transfer the new end over `p`), or drop it.

  No new primitive: both are Standard Programs, so their translations are Typed Program Model programs when
  valid (program refinement).
-/

import Entelia.Core.StandardProgram.Proofs.History

namespace Entelia.Core

namespace Bootstrap

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized

set_option linter.unusedSectionVars false

/-- Root's requests (execution paths of the Root program). -/
inductive RootRequest (N E K : Type) where
  | create (n : N) (k : K)
  | register (n : N) (f : Endpoint E)
  | unregister (n : N)
  | lookup (n : N)
  deriving DecidableEq

/-- The User's administrative items (the User program). -/
inductive AdminItem (N E K : Type) where
  | send (r : RootRequest N E K)
  | registerVia (n : N) (p : Endpoint E)
  deriving DecidableEq

/-- Root's accepted work (execution paths of the Root program). -/
inductive RootJob (N E K : Type) where
  | create (n : N) (k : K)
  | connect (n : N) (p : Endpoint E)
  deriving DecidableEq

/-- The parameters User and Root share. -/
structure UserRootParams (N E K C : Type) where
  /-- `u`'s administrative endpoint `e₀⁺`; Root reads configuration through `e₀⁻`. -/
  e0 : Endpoint E
  requestEnc : RootRequest N E K → C
  requestDec : C → Option (RootRequest N E K)
  /-- The initial data of a child Root creates. -/
  init : K → C
  userEnc : List (AdminItem N E K) → C
  userDec : C → Option (List (AdminItem N E K))
  rootEnc : List (N × Endpoint E) × List (RootJob N E K) → C
  rootDec : C → Option (List (N × Endpoint E) × List (RootJob N E K))

variable {N E K C : Type} [DecidableEq N] [DecidableEq E] [CommMonoid C]

/-- The names of a registry. -/
def entryNames (D : List (N × Endpoint E)) : List N := D.map Prod.fst

namespace UserRootParams

variable (A : UserRootParams N E K C)

/-- The writes of the requests `rs` on `e₀⁺`, from data `d`. -/
def sendFragment (d : C) : List (RootRequest N E K) → List (LocalStep E C)
  | [] => []
  | r :: rs => .compute (d + A.requestEnc r) :: .write A.e0 d (A.requestEnc r) :: sendFragment d rs

/-- The register path's fragment (the User program, execution paths of the Root program). -/
def registerFragment (d : C) (n : N) (p : Endpoint E) (g : E) (σ : Sign) : List (LocalStep E C) :=
  [.duplicate p g σ, .transfer ⟨g, σ⟩ A.e0, .compute (d + A.requestEnc (.register n ⟨g, σ⟩)),
    .write A.e0 d (A.requestEnc (.register n ⟨g, σ⟩))]

/-- The User program. -/
def userProgram (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := List (AdminItem N E K)
  Control := Unit
  control _ := ()
  Input := List (AdminItem N E K)
  dec := A.userDec
  enc := A.userEnc
  Init x := x = []
  Admit _ _ _ := True
  H _ x e x' := match e with
    | .external l => x' = x ++ l
    | .channel _ _ => x' = x
  T _ x o x' :=
    (∃ rs, rs ≠ [] ∧ x = rs.map .send ++ x' ∧ o = A.sendFragment (A.userEnc x) rs) ∨
    (∃ n p g σ, x = .registerVia n p :: x' ∧ o = A.registerFragment (A.userEnc x) n p g σ)
  Rest _ _ := False
  Rt _ _ := True
  Rh _ _ := True

/-- Execution paths of the Root program: `RegisterAllowed(Λ, n, f)`. -/
def RegisterAllowed (Λ : LocalView E C) (D : List (N × Endpoint E)) (n : N) (f : Endpoint E) : Prop :=
  Λ.owned f ∧ f ≠ A.e0.dual ∧ n ∉ entryNames D

/-- The Root program: Root's handlers, for a message `m` read through `p`. -/
def RootHandler (Λ : LocalView E C) (x : List (N × Endpoint E) × List (RootJob N E K)) (p : Endpoint E) (m : C)
    (x' : List (N × Endpoint E) × List (RootJob N E K)) : Prop :=
  x' = x ∨
  (p = A.e0.dual ∧ ∃ n k, A.requestDec m = some (.create n k) ∧ x' = (x.1, x.2 ++ [.create n k])) ∨
  (p = A.e0.dual ∧ ∃ n f, A.requestDec m = some (.register n f) ∧ A.RegisterAllowed Λ x.1 n f ∧
    x' = ((n, f) :: x.1, x.2)) ∨
  (p = A.e0.dual ∧ ∃ n, A.requestDec m = some (.unregister n) ∧
    x' = (x.1.filter (fun e => decide (e.1 ≠ n)), x.2)) ∨
  (∃ n, A.requestDec m = some (.lookup n) ∧ x' = (x.1, x.2 ++ [.connect n p]))

/-- The Root program: Root's transitions. -/
def RootTransition (x : List (N × Endpoint E) × List (RootJob N E K)) (o : List (LocalStep E C))
    (x' : List (N × Endpoint E) × List (RootJob N E K)) : Prop :=
  (∃ j js, x.2 = j :: js ∧ o = [] ∧ x' = (x.1, js)) ∨
  (∃ n k js e σ, x.2 = .create n k :: js ∧ n ∉ entryNames x.1 ∧
    o = [.compute (A.rootEnc x + A.init k), .spawn (A.init k) e σ] ∧ x' = ((n, ⟨e, σ⟩) :: x.1, js)) ∨
  (∃ n p js q f σ, x.2 = .connect n p :: js ∧ (n, q) ∈ x.1 ∧
    o = [.duplicate q f σ, .transfer ⟨f, σ⟩ p] ∧ x' = (x.1, js))

/-- The Root program. -/
def rootProgram (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := List (N × Endpoint E) × List (RootJob N E K)
  Control := Unit
  control _ := ()
  Input := Empty
  dec := A.rootDec
  enc := A.rootEnc
  Init x := x = ([], [])
  Admit _ _ e := ∃ p m, e = .channel p m
  H Λ x e x' := ∃ p m, e = .channel p m ∧ A.RootHandler Λ x p m x'
  T _ x o x' := A.RootTransition x o x'
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end UserRootParams

end Bootstrap

end Entelia.Core
