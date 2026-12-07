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
def writesTo (q : Endpoint E) : List (GlobalStep U E C) → C
  | [] => 0
  | .write q' _ v :: w => (if q' = q then v else 0) + writesTo q w
  | _ :: w => writesTo q w

/-- The record index of an allocation, `0` for genesis or unknown. -/
def allocIndex : Option (ChannelIdentity E) → Nat
  | some (.allocated _ i _) => i
  | _ => 0

/-- D4: the values that other executors wrote to `h(p̄)` in records numbered after `j` and
    after the allocation `κ(p.channel)`. `Arr_J(j, cre, p)` is `Arr J j cre CId_J p`: the
    allocation is read from the identities of the current journal. -/
def Arr (J : List (Record U E C)) (obs : Nat) (cre : ExecutorIdentity U) (κ : E → Option (ChannelIdentity E))
    (p : Endpoint E) : C :=
  ((J.drop (max obs (allocIndex (κ p.channel)))).map
    (fun j => if j.actorIdentity = cre then 0 else writesTo p.dual j.steps)).foldr (· + ·) 0

/-- D4: `Rel(Λ, j, k, cre)`; `j` is the journal length at observation. A channel known at
    both ends has no arrivals. -/
def Rel (M0 : RawState4 U E C) (Λ : LView E C) (obs : Nat) (k : EMState U E C) (cre : ExecutorIdentity U) :
    Prop :=
  ∃ a, (identities M0 k.J).executor a = some cre ∧ k.M.2.lookup a = some Λ.priv ∧
    ∀ p, Λ.owned p →
      ownerOf k.M p = some a ∧
      payloadOf k.M p.dual = some (Λ.inc p + Arr k.J obs cre (identities M0 k.J).channel p) ∧
      (Λ.owned p.dual → Arr k.J obs cre (identities M0 k.J).channel p = 0)

/-- `ρ p`: the channel of `p` renamed. -/
def rn (ρ : E → E) (p : Endpoint E) : Endpoint E := ⟨ρ p.channel, p.sign⟩

/-- Arrivals reset on a new allocation of local name `e`: a new channel has none. -/
def zeroAt (α : Endpoint E → C) (e : E) : Endpoint E → C := fun r => if r.channel = e then 0 else α r

/-- D5: the realization walk. Each local step corresponds to one concrete step of actor
    `a` under the current renaming `ρ`; a read leaves the local residual plus the recorded
    arrivals; an allocation maps its local name to the actual fresh name. The last
    argument is the final renaming. -/
def RPath (a : U) :
    (E → E) → (Endpoint E → C) → List (LStep E C) → List (GlobalStep U E C) → (E → E) → Prop
  | ρ, _, [], [], ρn => ρn = ρ
  | ρ, α, .comp d' :: lw, t :: w, ρn => t = .compute a d' ∧ RPath a ρ α lw w ρn
  | ρ, α, .write p d v :: lw, t :: w, ρn => t = .write (rn ρ p) d v ∧ RPath a ρ α lw w ρn
  | ρ, α, .read p u v :: lw, t :: w, ρn =>
      t = .read (rn ρ p).dual (u + α p) v ∧ RPath a ρ α lw w ρn
  | ρ, α, .spawn v e σ :: lw, t :: w, ρn => ∃ c e',
      t = .spawn a c v e' σ ∧ RPath a (setAt ρ e e') (zeroAt α e) lw w ρn
  | ρ, α, .dup q f σ :: lw, t :: w, ρn => ∃ c f',
      t = .duplicate a c (rn ρ q) f' σ ∧ RPath a (setAt ρ f f') (zeroAt α f) lw w ρn
  | ρ, α, .xfer p q :: lw, t :: w, ρn => ∃ c, t = .transfer (rn ρ p) (rn ρ q) c ∧ RPath a ρ α lw w ρn
  | ρ, α, .close e :: lw, t :: w, ρn => t = .close (ρ e) ∧ RPath a ρ α lw w ρn
  | ρ, α, .term :: lw, t :: w, ρn => t = .terminate a ∧ RPath a ρ α lw w ρn
  | _, _, _, _, _ => False

/-- D5: `Realize(k, a, cre, j, ŵ, w, ρ)`: the walk from the identity renaming and the
    recorded arrivals, ending with `ρ`, and `w` is an execution of `a` at `k`. -/
def Realize (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EMState U E C) (a : U) (cre : ExecutorIdentity U)
    (obs : Nat) (lw : List (LStep E C)) (w : List (GlobalStep U E C)) (ρ : E → E) :
    Prop :=
  RPath a id (Arr k.J obs cre (identities M0 k.J).channel) lw w ρ ∧ Execution ℓ k.M a w (applyPath k.M w)

/-- D5: `Λ''` is the view after the commit: the endpoints of `Λ'` renamed by `ρ`, with their
    local payloads. -/
def UpdR (ρ : E → E) (Λ' Λ'' : LView E C) : Prop :=
  Λ''.priv = Λ'.priv ∧
  (∀ r, Λ''.owned r ↔ ∃ r0, Λ'.owned r0 ∧ rn ρ r0 = r) ∧
  (∀ r0, Λ'.owned r0 → Λ''.inc (rn ρ r0) = Λ'.inc r0)

/-- D5: the side condition of a realization: at a `term`, every endpoint of `a` at `k` is
    in the view. It is the only condition a realization forces (D-T exactness), and under a
    right it follows from `LExec_n` (D-I). -/
def TermSide (k : EMState U E C) (a : U) (Λ : LView E C) : List (LStep E C) → Prop
  | [] => True
  | .term :: lw => (∀ p, ownerOf k.M p = some a → Λ.owned p) ∧ TermSide k a Λ lw
  | _ :: lw => TermSide k a Λ lw

end Entelia.Distributed
