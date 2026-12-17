/-
  Entelia Distributed Execution Model — arrivals without the journal (`spec/distributed.md`: the view
  relation, restorable points and the Store's representation)

  Auxiliary definitions. The view relation derives the arrivals of a held right from the journal. A Store
  keeps instead, per held right, the accumulated arrivals of each endpoint of its view, and
  extends them by each appended record. `RealizeWith` is `Realize` reading those accumulated
  arrivals and the current state, not the journal.
-/

import Entelia.Distributed.Realization

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- Restorable points and the Store's representation: the accumulated arrivals `A` of a right of identity
    `cre` observed at `obs`, after the record `r` numbered `len + 1`, with the channel identities `κ'` after
    it. The record's writes are added unless it is the right's own; an endpoint of a channel `r` allocates has
    none. -/
def arrivalsStep (A : Endpoint E → C) (obs len : Nat) (cre : ExecutorIdentity U)
    (κ' : E → Option (ChannelIdentity E)) (r : Record U E C) : Endpoint E → C :=
  fun p => if max obs (allocIndex (κ' p.channel)) ≤ len then
      A p + (if r.actorIdentity = cre then 0 else writesTo p.dual r.steps)
    else 0

/-- Restorable points and the Store's representation: `Realize` from accumulated arrivals `A` and the
current state `M`. -/
def RealizeWith (ℓ : C → C → Prop) (M : RawState4 U E C) (A : Endpoint E → C) (a : U)
    (lw : List (LocalStep E C)) (w : List (GlobalStep U E C)) (ρ : E → E) : Prop :=
  RealizationWalk a id A lw w ρ ∧ Execution ℓ M a w (applyPath M w)

end Entelia.Distributed
