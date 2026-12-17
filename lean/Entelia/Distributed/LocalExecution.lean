/-
  Entelia Distributed Execution Model — Local view and local execution (`spec/distributed.md`: local view,
  local execution)

  A local view is observed once per activation. A local step has the premises of the `M5`
  rule seen from the executor (Foundation Definition 5.2), plus Close; it names no other
  executor and no actual fresh name. Computes use the same `ℓ` as the Atomic Execution Model.
-/

import Entelia.Execution

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

/-- Local view: `Λ = (d, O^Λ, h^Λ)`. `incoming p` is the incoming payload `h(p̄)` of `p`. `incoming` is total,
    but only its values on `owned` have a meaning: no legality condition, effect on owned
    endpoints, relation or update reads a value off `owned`. -/
structure LocalView (E C : Type) where
  data : C
  owned : Endpoint E → Prop
  incoming : Endpoint E → C

/-- Local execution: local steps. -/
inductive LocalStep (E C : Type) where
  | compute (d' : C)
  | write (p : Endpoint E) (d v : C)
  | read (p : Endpoint E) (u v : C)
  | spawn (v : C) (e : E) (σ : Sign)
  | duplicate (q : Endpoint E) (f : E) (σ : Sign)
  | transfer (p q : Endpoint E)
  | close (e : E)
  | terminate

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- `e` names a channel of some known endpoint. -/
def LocalView.KnowsChannel (Λ : LocalView E C) (e : E) : Prop := ∃ s, Λ.owned ⟨e, s⟩

/-- Point update of a total map. -/
def setAt {α β : Type} [DecidableEq α] (f : α → β) (x : α) (v : β) : α → β :=
  fun y => if y = x then v else f y

/-- Local execution: the premise of a local step on the view. -/
def LegalLocalStep (ℓ : C → C → Prop) (Λ : LocalView E C) : LocalStep E C → Prop
  | .compute d' => ℓ Λ.data d'
  | .write p d v => Λ.owned p ∧ Λ.data = d + v
  | .read p u v => Λ.owned p ∧ Λ.incoming p = u + v
  | .spawn v e _ => (∃ d, Λ.data = d + v) ∧ ¬ Λ.KnowsChannel e
  | .duplicate q f _ => Λ.owned q ∧ ¬ Λ.KnowsChannel f
  | .transfer p q => Λ.owned p ∧ Λ.owned q
  | .close e => Λ.owned ⟨e, .pos⟩ ∧ Λ.owned ⟨e, .neg⟩ ∧
      Λ.incoming ⟨e, .pos⟩ = 0 ∧ Λ.incoming ⟨e, .neg⟩ = 0
  | .terminate => ∀ r, ¬ Λ.owned r

/-- Local execution: the effect of a local step; `none` after `terminate`. A write to `p` adds to `h(p)`, the
    incoming payload of `p̄`, which the view uses only if `p̄` is known. A dup or xfer across
    `q` has the owner of `q̄` as target (Rules 5.5, 5.6), which is the executor itself
    exactly when `q̄` is in the view: then the new peer end stays (dup), or `p` stays
    (xfer). -/
def applyLocalStep (Λ : LocalView E C) : LocalStep E C → Option (LocalView E C)
  | .compute d' => some { Λ with data := d' }
  | .write p d v => some { Λ with data := d, incoming := setAt Λ.incoming p.dual (Λ.incoming p.dual + v) }
  | .read p u v => some { Λ with data := Λ.data + v, incoming := setAt Λ.incoming p u }
  | .spawn _ e σ => some { Λ with owned := fun r => Λ.owned r ∨ r = ⟨e, σ⟩,
                                  incoming := setAt Λ.incoming ⟨e, σ⟩ 0 }
  | .duplicate q f σ => some { Λ with
      owned := fun r => (Λ.owned r ∨ r = ⟨f, σ⟩) ∨ (r = ⟨f, σ.flip⟩ ∧ Λ.owned q.dual),
      incoming := setAt (setAt Λ.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 }
  | .transfer p q => some { Λ with owned := fun r => Λ.owned r ∧ (r ≠ p ∨ Λ.owned q.dual) }
  | .close e => some { Λ with owned := fun r => Λ.owned r ∧ r.channel ≠ e }
  | .terminate => none

/-- Local execution: every step legal on the view reached so far; nothing follows `terminate`. -/
def LocalExecutionPath (ℓ : C → C → Prop) : LocalView E C → List (LocalStep E C) → Option (LocalView E C) → Prop
  | Λ, [], r => r = some Λ
  | Λ, t :: w, r => LegalLocalStep ℓ Λ t ∧
      match applyLocalStep Λ t with
      | some Λ' => LocalExecutionPath ℓ Λ' w r
      | none => w = [] ∧ r = none

/-- Local execution: `LocalExecution(Λ, ŵ, Λ')`. -/
def LocalExecution (ℓ : C → C → Prop) (Λ : LocalView E C) (w : List (LocalStep E C)) (r : Option (LocalView E C)) :
    Prop :=
  w ≠ [] ∧ LocalExecutionPath ℓ Λ w r

/-- Local execution: every endpoint of the view has its peer in the view. -/
def LocalView.Closed (Λ : LocalView E C) : Prop := ∀ p, Λ.owned p → Λ.owned p.dual

/-- Local execution: `LExec_n(Λ, ŵ, Λ')`: a local execution under a right with number `n` and view `Λ`.
    It may end the executor only from the observed view (`n = 0`) when that view is
    closed. Both are known to the Worker: `terminate` needs every endpoint of the executor in
    the view, and only a closed observed view guarantees that against concurrent commits
    (completeness of closed views). -/
def LocalExecutionAtCount (ℓ : C → C → Prop) (n : Nat) (Λ : LocalView E C) (w : List (LocalStep E C))
    (r : Option (LocalView E C)) : Prop :=
  LocalExecution ℓ Λ w r ∧ (LocalStep.terminate ∈ w → n = 0 ∧ Λ.Closed)

/-- Local view: two views agree on what a Worker observes, `(d, O, h|_O)`: the same data, the same
    endpoints, and the same payloads on those endpoints. -/
structure LocalView.Agree (Λ1 Λ2 : LocalView E C) : Prop where
  data : Λ1.data = Λ2.data
  owned : ∀ r, Λ1.owned r ↔ Λ2.owned r
  incoming : ∀ r, Λ1.owned r → Λ1.incoming r = Λ2.incoming r

theorem LocalView.Agree.symm {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) : Λ2.Agree Λ1 :=
  ⟨h.data.symm, fun r => (h.owned r).symm, fun r hr => (h.incoming r ((h.owned r).2 hr)).symm⟩

/-- Preservation of executability: `V` is the view `Λ` restricted to its endpoints, as an Atomic Execution
    Model context (Definition 5.2): the same data, the same endpoints, and their payloads. -/
def LocalView.AsContext (Λ : LocalView E C) (V : Context E C) : Prop :=
  V.data = Λ.data ∧ (∀ r, r ∈ V.owned ↔ Λ.owned r) ∧
    ∀ r, (Λ.owned r → V.incoming.lookup r = some (Λ.incoming r)) ∧
      (¬ Λ.owned r → V.incoming.lookup r = none)

/-- Local view: `Observe(k, a)`: the executor's data, its own endpoints and their incoming
    payloads. -/
def observe (k : EMState U E C) (a : U) : LocalView E C where
  data := (k.M.2.lookup a).getD 0
  owned r := ownerOf k.M r = some a
  incoming r := (payloadOf k.M r.dual).getD 0

end Entelia.Distributed
