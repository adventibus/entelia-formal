/-
  Entelia DEM — Local-view relation and realization (`spec/distributed.md` D4, D5)

  Arrivals are derived from the journal: the values other executors wrote to the incoming
  payload of a known endpoint, in records after the observation and after the endpoint's
  allocation. Realization walks the local execution with a renaming `ρ` of local channel
  names, updated at each allocation, and the recorded arrivals `α` of each endpoint. Neither
  is DEM state.
-/

import Entelia.Distributed.View

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- The values written to resource `q` by the steps of an execution. -/
def writesTo (q : Ref E) : List (TStep U E C) → C
  | [] => 0
  | .write q' _ v :: w => (if q' = q then v else 0) + writesTo q w
  | _ :: w => writesTo q w

/-- The record index of an allocation, `0` for genesis or unknown. -/
def allocIndex : Option (CRef E) → Nat
  | some (.alloc _ i _) => i
  | _ => 0

/-- D4: the values that other executors wrote to `h(p̄)` in records numbered after `j` and
    after the allocation `κ(p.chan)`. `Arr_J(j, cre, p)` is `Arr J j cre CId_J p`: the
    allocation is read from the identities of the current journal. -/
def Arr (J : List (Record U E C)) (obs : Nat) (cre : Cre U) (κ : E → Option (CRef E))
    (p : Ref E) : C :=
  ((J.drop (max obs (allocIndex (κ p.chan)))).map
    (fun j => if j.cre = cre then 0 else writesTo p.dual j.steps)).foldr (· + ·) 0

/-- D4: `Rel(Λ, j, k, cre)`; `j` is the journal length at observation. A channel known at
    both ends has no arrivals. -/
def Rel (M0 : RawState4 U E C) (Λ : LView E C) (obs : Nat) (k : EState U E C) (cre : Cre U) :
    Prop :=
  ∃ a, (ids M0 k.J).exec a = some cre ∧ k.M.2.lookup a = some Λ.priv ∧
    ∀ p, Λ.owned p →
      ownerOf k.M p = some a ∧
      payloadOf k.M p.dual = some (Λ.inc p + Arr k.J obs cre (ids M0 k.J).chan p) ∧
      (Λ.owned p.dual → Arr k.J obs cre (ids M0 k.J).chan p = 0)

/-- `ρ p`: the channel of `p` renamed. -/
def rn (ρ : E → E) (p : Ref E) : Ref E := ⟨ρ p.chan, p.sign⟩

/-- Arrivals reset on a new allocation of local name `e`: a new channel has none. -/
def zeroAt (α : Ref E → C) (e : E) : Ref E → C := fun r => if r.chan = e then 0 else α r

/-- D5: the realization walk. Each local step corresponds to one concrete step of actor
    `a` under the current renaming `ρ`; a read leaves the local residual plus the recorded
    arrivals; an allocation maps its local name to the actual fresh name. The last
    argument is the final renaming. -/
def RPath (a : U) :
    (E → E) → (Ref E → C) → List (LStep E C) → List (TStep U E C) → (E → E) → Prop
  | ρ, _, [], [], ρn => ρn = ρ
  | ρ, α, .comp d' :: lw, t :: w, ρn => t = .comp a d' ∧ RPath a ρ α lw w ρn
  | ρ, α, .write p d v :: lw, t :: w, ρn => t = .write (rn ρ p) d v ∧ RPath a ρ α lw w ρn
  | ρ, α, .read p u v :: lw, t :: w, ρn =>
      t = .read (rn ρ p).dual (u + α p) v ∧ RPath a ρ α lw w ρn
  | ρ, α, .spawn v e σ :: lw, t :: w, ρn => ∃ c e',
      t = .spawn a c v e' σ ∧ RPath a (setAt ρ e e') (zeroAt α e) lw w ρn
  | ρ, α, .dup q f σ :: lw, t :: w, ρn => ∃ c f',
      t = .dup a c (rn ρ q) f' σ ∧ RPath a (setAt ρ f f') (zeroAt α f) lw w ρn
  | ρ, α, .xfer p q :: lw, t :: w, ρn => ∃ c, t = .xfer (rn ρ p) (rn ρ q) c ∧ RPath a ρ α lw w ρn
  | ρ, α, .close e :: lw, t :: w, ρn => t = .redc (ρ e) ∧ RPath a ρ α lw w ρn
  | ρ, α, .term :: lw, t :: w, ρn => t = .rede a ∧ RPath a ρ α lw w ρn
  | _, _, _, _, _ => False

/-- D5: `Realize(k, a, cre, j, ŵ, w, ρ)`: the walk from the identity renaming and the
    recorded arrivals, ending with `ρ`, and `w` is an execution of `a` at `k`. -/
def Realize (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EState U E C) (a : U) (cre : Cre U)
    (obs : Nat) (lw : List (LStep E C)) (w : List (TStep U E C)) (ρ : E → E) :
    Prop :=
  RPath a id (Arr k.J obs cre (ids M0 k.J).chan) lw w ρ ∧ Exec ℓ k.M a w (applyPath k.M w)

/-- D5: `Λ''` is the view after the commit: the endpoints of `Λ'` renamed by `ρ`, with their
    local payloads. -/
def UpdR (ρ : E → E) (Λ' Λ'' : LView E C) : Prop :=
  Λ''.priv = Λ'.priv ∧
  (∀ r, Λ''.owned r ↔ ∃ r0, Λ'.owned r0 ∧ rn ρ r0 = r) ∧
  (∀ r0, Λ'.owned r0 → Λ''.inc (rn ρ r0) = Λ'.inc r0)

/-- D5: the side conditions along the local execution. `N` holds the local names allocated
    so far in `ŵ`: a step on such a channel concerns a new allocation, whose peer is never
    `a`. The obstacles are hidden endpoints: the peer `q̄` of an observed connection that
    is actually `a`'s but not in the view, and any hidden endpoint at `term`. -/
def SidePath (k : EState U E C) (a : U) (Λ : LView E C) : (E → Prop) → List (LStep E C) → Prop
  | _, [] => True
  | N, .spawn _ e _ :: lw => SidePath k a Λ (fun x => N x ∨ x = e) lw
  | N, .dup q f _ :: lw =>
      (N q.chan ∨ Λ.owned q.dual ∨ ownerOf k.M q.dual ≠ some a) ∧
      SidePath k a Λ (fun x => N x ∨ x = f) lw
  | N, .xfer _ q :: lw =>
      (N q.chan ∨ Λ.owned q.dual ∨ ownerOf k.M q.dual ≠ some a) ∧ SidePath k a Λ N lw
  | N, .term :: lw => (∀ p, ownerOf k.M p = some a → Λ.owned p) ∧ SidePath k a Λ N lw
  | N, _ :: lw => SidePath k a Λ N lw

/-- D5: the `term` clause of the side conditions alone: at a `term`, every endpoint of `a`
    at `k` is in the view. Since the Foundation allows self-targets (Rules 5.5, 5.6), it is
    the only clause that a realization forces (D-T exactness). -/
def TermSide (k : EState U E C) (a : U) (Λ : LView E C) : List (LStep E C) → Prop
  | [] => True
  | .term :: lw => (∀ p, ownerOf k.M p = some a → Λ.owned p) ∧ TermSide k a Λ lw
  | _ :: lw => TermSide k a Λ lw

/-- D5: `SideOK(k, a, Λ, ŵ)`. -/
def SideOK (k : EState U E C) (a : U) (Λ : LView E C) (lw : List (LStep E C)) : Prop :=
  SidePath k a Λ (fun _ => False) lw

end Entelia.Distributed
