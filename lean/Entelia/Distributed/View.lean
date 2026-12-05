/-
  Entelia DEM — Local view and local execution (`spec/distributed.md` D2, D3)

  A local view is observed once per activation. A local step has the premises of the `M5`
  rule seen from the executor (Foundation Definition 5.2), plus Close; it names no other
  executor and no actual fresh name. Computes use the same `ℓ` as the JEM.
-/

import Entelia.Journaled

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Journaled

/-- D2: `Λ = (d, O^Λ, h^Λ)`. `inc p` is the incoming payload `h(p̄)` of `p`. `inc` is total,
    but only its values on `owned` have a meaning: no legality condition, effect on owned
    endpoints, relation or update reads a value off `owned`. -/
structure LView (E C : Type) where
  priv : C
  owned : Ref E → Prop
  inc : Ref E → C

/-- D3: local steps. -/
inductive LStep (E C : Type) where
  | comp (d' : C)
  | write (p : Ref E) (d v : C)
  | read (p : Ref E) (u v : C)
  | spawn (v : C) (e : E) (σ : Sign)
  | dup (q : Ref E) (f : E) (σ : Sign)
  | xfer (p q : Ref E)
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
  | .dup q f _ => Λ.owned q ∧ ¬ Λ.owned q.dual ∧ ¬ Λ.names f
  | .xfer p q => Λ.owned p ∧ Λ.owned q ∧ ¬ Λ.owned q.dual
  | .close e => Λ.owned ⟨e, .pos⟩ ∧ Λ.owned ⟨e, .neg⟩ ∧
      Λ.inc ⟨e, .pos⟩ = 0 ∧ Λ.inc ⟨e, .neg⟩ = 0
  | .term => ∀ r, ¬ Λ.owned r

/-- D3: the effect of a local step; `none` after `term`. A write to `p` adds to `h(p)`, the
    incoming payload of `p̄`, which the view uses only if `p̄` is known. -/
def lapply (Λ : LView E C) : LStep E C → Option (LView E C)
  | .comp d' => some { Λ with priv := d' }
  | .write p d v => some { Λ with priv := d, inc := setAt Λ.inc p.dual (Λ.inc p.dual + v) }
  | .read p u v => some { Λ with priv := Λ.priv + v, inc := setAt Λ.inc p u }
  | .spawn _ e σ => some { Λ with owned := fun r => Λ.owned r ∨ r = ⟨e, σ⟩,
                                  inc := setAt Λ.inc ⟨e, σ⟩ 0 }
  | .dup _ f σ => some { Λ with owned := fun r => Λ.owned r ∨ r = ⟨f, σ⟩,
                                inc := setAt Λ.inc ⟨f, σ⟩ 0 }
  | .xfer p _ => some { Λ with owned := fun r => Λ.owned r ∧ r ≠ p }
  | .close e => some { Λ with owned := fun r => Λ.owned r ∧ r.chan ≠ e }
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

/-- D2: two views agree on what a Worker observes, `(d, O, h|_O)`: the same data, the same
    endpoints, and the same payloads on those endpoints. -/
structure LView.Agree (Λ1 Λ2 : LView E C) : Prop where
  priv : Λ1.priv = Λ2.priv
  owned : ∀ r, Λ1.owned r ↔ Λ2.owned r
  inc : ∀ r, Λ1.owned r → Λ1.inc r = Λ2.inc r

/-- D2: `Observe(k, a)`: the executor's data, its own endpoints and their incoming
    payloads. -/
def observe (k : JState U E C) (a : U) : LView E C where
  priv := (k.M.2.lookup a).getD 0
  owned r := ownerOf k.M r = some a
  inc r := (payloadOf k.M r.dual).getD 0

end Entelia.Distributed
