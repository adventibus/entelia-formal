/-
  Entelia DEM — Local view and local execution (`spec/distributed.md` D2, D3)

  A local view is observed once per activation. A local step has the premises of the `M5`
  rule seen from the executor (Foundation Definition 5.2), plus Close; it names no other
  executor and no actual fresh name. Computes use the same `ℓ` as the EM.
-/

import Entelia.Execution

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

/-- D2: `Λ = (d, O^Λ, h^Λ)`. `inc p` is the incoming payload `h(p̄)` of `p`. `inc` is total,
    but only its values on `owned` have a meaning: no legality condition, effect on owned
    endpoints, relation or update reads a value off `owned`. -/
structure LView (E C : Type) where
  priv : C
  owned : Endpoint E → Prop
  inc : Endpoint E → C

/-- D3: local steps. -/
inductive LStep (E C : Type) where
  | comp (d' : C)
  | write (p : Endpoint E) (d v : C)
  | read (p : Endpoint E) (u v : C)
  | spawn (v : C) (e : E) (σ : Sign)
  | dup (q : Endpoint E) (f : E) (σ : Sign)
  | xfer (p q : Endpoint E)
  | close (e : E)
  | term

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- `e` names a channel of some known endpoint. -/
def LView.names (Λ : LView E C) (e : E) : Prop := ∃ s, Λ.owned ⟨e, s⟩

/-- Point update of a total map. -/
def setAt {α β : Type} [DecidableEq α] (f : α → β) (x : α) (v : β) : α → β :=
  fun y => if y = x then v else f y

/-- D3: the premise of a local step on the view. -/
def LLegal (ℓ : C → C → Prop) (Λ : LView E C) : LStep E C → Prop
  | .comp d' => ℓ Λ.priv d'
  | .write p d v => Λ.owned p ∧ Λ.priv = d + v
  | .read p u v => Λ.owned p ∧ Λ.inc p = u + v
  | .spawn v e _ => (∃ d, Λ.priv = d + v) ∧ ¬ Λ.names e
  | .dup q f _ => Λ.owned q ∧ ¬ Λ.names f
  | .xfer p q => Λ.owned p ∧ Λ.owned q
  | .close e => Λ.owned ⟨e, .pos⟩ ∧ Λ.owned ⟨e, .neg⟩ ∧
      Λ.inc ⟨e, .pos⟩ = 0 ∧ Λ.inc ⟨e, .neg⟩ = 0
  | .term => ∀ r, ¬ Λ.owned r

/-- D3: the effect of a local step; `none` after `term`. A write to `p` adds to `h(p)`, the
    incoming payload of `p̄`, which the view uses only if `p̄` is known. A dup or xfer across
    `q` has the owner of `q̄` as target (Rules 5.5, 5.6), which is the executor itself
    exactly when `q̄` is in the view: then the new peer end stays (dup), or `p` stays
    (xfer). -/
def lapply (Λ : LView E C) : LStep E C → Option (LView E C)
  | .comp d' => some { Λ with priv := d' }
  | .write p d v => some { Λ with priv := d, inc := setAt Λ.inc p.dual (Λ.inc p.dual + v) }
  | .read p u v => some { Λ with priv := Λ.priv + v, inc := setAt Λ.inc p u }
  | .spawn _ e σ => some { Λ with owned := fun r => Λ.owned r ∨ r = ⟨e, σ⟩,
                                  inc := setAt Λ.inc ⟨e, σ⟩ 0 }
  | .dup q f σ => some { Λ with
      owned := fun r => (Λ.owned r ∨ r = ⟨f, σ⟩) ∨ (r = ⟨f, σ.flip⟩ ∧ Λ.owned q.dual),
      inc := setAt (setAt Λ.inc ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 }
  | .xfer p q => some { Λ with owned := fun r => Λ.owned r ∧ (r ≠ p ∨ Λ.owned q.dual) }
  | .close e => some { Λ with owned := fun r => Λ.owned r ∧ r.channel ≠ e }
  | .term => none

/-- D3: every step legal on the view reached so far; nothing follows `term`. -/
def LExecPath (ℓ : C → C → Prop) : LView E C → List (LStep E C) → Option (LView E C) → Prop
  | Λ, [], r => r = some Λ
  | Λ, t :: w, r => LLegal ℓ Λ t ∧
      match lapply Λ t with
      | some Λ' => LExecPath ℓ Λ' w r
      | none => w = [] ∧ r = none

/-- D3: `LExec(Λ, ŵ, Λ')`. -/
def LExec (ℓ : C → C → Prop) (Λ : LView E C) (w : List (LStep E C)) (r : Option (LView E C)) :
    Prop :=
  w ≠ [] ∧ LExecPath ℓ Λ w r

/-- D3: every endpoint of the view has its peer in the view. -/
def Closed (Λ : LView E C) : Prop := ∀ p, Λ.owned p → Λ.owned p.dual

/-- D3: `LExec_n(Λ, ŵ, Λ')`: a local execution under a right with number `n` and view `Λ`.
    It may end the executor only from the observed view (`n = 0`) when that view is
    closed. Both are known to the Worker: `term` needs every endpoint of the executor in
    the view, and only a closed observed view guarantees that against concurrent commits
    (D-I). -/
def LExecN (ℓ : C → C → Prop) (n : Nat) (Λ : LView E C) (w : List (LStep E C))
    (r : Option (LView E C)) : Prop :=
  LExec ℓ Λ w r ∧ (LStep.term ∈ w → n = 0 ∧ Closed Λ)

/-- D2: two views agree on what a Worker observes, `(d, O, h|_O)`: the same data, the same
    endpoints, and the same payloads on those endpoints. -/
structure LView.Agree (Λ1 Λ2 : LView E C) : Prop where
  priv : Λ1.priv = Λ2.priv
  owned : ∀ r, Λ1.owned r ↔ Λ2.owned r
  inc : ∀ r, Λ1.owned r → Λ1.inc r = Λ2.inc r

/-- D12: `V` is the view `Λ` restricted to its endpoints, as an EM context
    (Definition 5.2): the same data, the same endpoints, and their payloads. -/
def LView.Rep (Λ : LView E C) (V : Context E C) : Prop :=
  V.data = Λ.priv ∧ (∀ r, r ∈ V.owned ↔ Λ.owned r) ∧
    ∀ r, (Λ.owned r → V.incoming.lookup r = some (Λ.inc r)) ∧
      (¬ Λ.owned r → V.incoming.lookup r = none)

/-- D2: `Observe(k, a)`: the executor's data, its own endpoints and their incoming
    payloads. -/
def observe (k : EMState U E C) (a : U) : LView E C where
  priv := (k.M.2.lookup a).getD 0
  owned r := ownerOf k.M r = some a
  inc r := (payloadOf k.M r.dual).getD 0

end Entelia.Distributed
