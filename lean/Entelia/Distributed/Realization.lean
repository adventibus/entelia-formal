/-
  Entelia DEM — Local-view relation and realization (`spec/distributed.md` D4, D5)

  Arrivals are derived from the journal: the values other executors wrote to the incoming
  payload of a known endpoint, in records after the observation and after the endpoint's
  allocation. Realization walks the local execution with a renaming `ρ` of local channel
  names, updated at each allocation, and the recorded arrivals `α` of each endpoint. Neither
  is DEM state.
-/

import Entelia.Distributed.LocalExecution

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
    after the allocation `κ(p.channel)`. `Arr_J(j, cre, p)` is `arrivals J j cre CId_J p`: the
    allocation is read from the identities of the current journal. -/
def arrivals (J : List (Record U E C)) (obs : Nat) (cre : ExecutorIdentity U) (κ : E → Option (ChannelIdentity E))
    (p : Endpoint E) : C :=
  ((J.drop (max obs (allocIndex (κ p.channel)))).map
    (fun j => if j.actorIdentity = cre then 0 else writesTo p.dual j.steps)).foldr (· + ·) 0

/-- D4: `ViewRelated(Λ, j, k, cre)`; `j` is the journal length at observation. A channel known at
    both ends has no arrivals. -/
def ViewRelated (M0 : RawState4 U E C) (Λ : LocalView E C) (obs : Nat) (k : EMState U E C) (cre : ExecutorIdentity U) :
    Prop :=
  ∃ a, (identities M0 k.J).executor a = some cre ∧ k.M.2.lookup a = some Λ.data ∧
    ∀ p, Λ.owned p →
      ownerOf k.M p = some a ∧
      payloadOf k.M p.dual = some (Λ.incoming p + arrivals k.J obs cre (identities M0 k.J).channel p) ∧
      (Λ.owned p.dual → arrivals k.J obs cre (identities M0 k.J).channel p = 0)

/-- `ρ p`: the channel of `p` renamed. -/
def renameEndpoint (ρ : E → E) (p : Endpoint E) : Endpoint E := ⟨ρ p.channel, p.sign⟩

/-- Arrivals reset on a new allocation of local name `e`: a new channel has none. -/
def zeroAt (α : Endpoint E → C) (e : E) : Endpoint E → C := fun r => if r.channel = e then 0 else α r

/-- D5: the realization walk. Each local step corresponds to one concrete step of actor
    `a` under the current renaming `ρ`; a read leaves the local residual plus the recorded
    arrivals; an allocation maps its local name to the actual fresh name. The last
    argument is the final renaming. -/
def RealizationWalk (a : U) :
    (E → E) → (Endpoint E → C) → List (LocalStep E C) → List (GlobalStep U E C) → (E → E) → Prop
  | ρ, _, [], [], ρn => ρn = ρ
  | ρ, α, .compute d' :: lw, t :: w, ρn => t = .compute a d' ∧ RealizationWalk a ρ α lw w ρn
  | ρ, α, .write p d v :: lw, t :: w, ρn => t = .write (renameEndpoint ρ p) d v ∧ RealizationWalk a ρ α lw w ρn
  | ρ, α, .read p u v :: lw, t :: w, ρn =>
      t = .read (renameEndpoint ρ p).dual (u + α p) v ∧ RealizationWalk a ρ α lw w ρn
  | ρ, α, .spawn v e σ :: lw, t :: w, ρn => ∃ c e',
      t = .spawn a c v e' σ ∧ RealizationWalk a (setAt ρ e e') (zeroAt α e) lw w ρn
  | ρ, α, .duplicate q f σ :: lw, t :: w, ρn => ∃ c f',
      t = .duplicate a c (renameEndpoint ρ q) f' σ ∧ RealizationWalk a (setAt ρ f f') (zeroAt α f) lw w ρn
  | ρ, α, .transfer p q :: lw, t :: w, ρn => ∃ c, t = .transfer (renameEndpoint ρ p) (renameEndpoint ρ q) c ∧ RealizationWalk a ρ α lw w ρn
  | ρ, α, .close e :: lw, t :: w, ρn => t = .close (ρ e) ∧ RealizationWalk a ρ α lw w ρn
  | ρ, α, .terminate :: lw, t :: w, ρn => t = .terminate a ∧ RealizationWalk a ρ α lw w ρn
  | _, _, _, _, _ => False

/-- D5: `Realize(k, a, cre, j, ŵ, w, ρ)`: the walk from the identity renaming and the
    recorded arrivals, ending with `ρ`, and `w` is an execution of `a` at `k`. -/
def Realize (ℓ : C → C → Prop) (M0 : RawState4 U E C) (k : EMState U E C) (a : U) (cre : ExecutorIdentity U)
    (obs : Nat) (lw : List (LocalStep E C)) (w : List (GlobalStep U E C)) (ρ : E → E) :
    Prop :=
  RealizationWalk a id (arrivals k.J obs cre (identities M0 k.J).channel) lw w ρ ∧ Execution ℓ k.M a w (applyPath k.M w)

/-- D5: `Λ''` is the view after the commit: the endpoints of `Λ'` renamed by `ρ`, with their
    local payloads. -/
def ViewAfterCommit (ρ : E → E) (Λ' Λ'' : LocalView E C) : Prop :=
  Λ''.data = Λ'.data ∧
  (∀ r, Λ''.owned r ↔ ∃ r0, Λ'.owned r0 ∧ renameEndpoint ρ r0 = r) ∧
  (∀ r0, Λ'.owned r0 → Λ''.incoming (renameEndpoint ρ r0) = Λ'.incoming r0)

/-- D5: the side condition of a realization: at a `terminate`, every endpoint of `a` at `k` is
    in the view. It is the only condition a realization forces (D-T exactness), and under a
    right it follows from `LExec_n` (D-I). -/
def TerminationCondition (k : EMState U E C) (a : U) (Λ : LocalView E C) : List (LocalStep E C) → Prop
  | [] => True
  | .terminate :: lw => (∀ p, ownerOf k.M p = some a → Λ.owned p) ∧ TerminationCondition k a Λ lw
  | _ :: lw => TerminationCondition k a Λ lw

end Entelia.Distributed
