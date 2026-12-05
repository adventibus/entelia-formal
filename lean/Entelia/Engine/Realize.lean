/-
  Entelia Engine — Local-view relation and realization (`spec/engine.md` E4, E5)
-/

import Entelia.Engine.View

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- E4: `Rel(Λ, k, cre)`. -/
def Rel (M0 : RawState4 U E C) (Λ : LView E C) (k : KState U E C) (cre : Cre U) : Prop :=
  ∃ a, (ids M0 k.J).exec a = some cre ∧ k.M.2.lookup a = some Λ.priv ∧
    ∀ p, Λ.owned p →
      ownerOf k.M p = some a ∧
      (ids M0 k.J).chan p.chan = Λ.κ p.chan ∧
      (∃ x, payloadOf k.M p.dual = some (Λ.inc p + x)) ∧
      (Λ.owned p.dual → payloadOf k.M p.dual = some (Λ.inc p))

/-- E5: `θ p`, the channel of `p` renamed. -/
def rn (θ : E ≃ E) (p : Ref E) : Ref E := ⟨θ.toFun p.chan, p.sign⟩

/-- E5: `θ` fixes every channel of `O^Λ`. -/
def Fixes (θ : E ≃ E) (Λ : LView E C) : Prop :=
  ∀ p, Λ.owned p → θ.toFun p.chan = p.chan

/-- E5: correspondence of a local step and a concrete step of actor `a` under `θ`. -/
def StepCorr (a : U) (θ : E ≃ E) : LStep E C → TStep U E C → Prop
  | .comp d', t => t = .comp a d'
  | .write p d v, t => t = .write (rn θ p) d v
  | .read p u v, t => ∃ x, t = .read (rn θ p).dual (u + x) v
  | .spawn v e σ, t => ∃ c, t = .spawn a c v (θ.toFun e) σ
  | .dup q f σ, t => ∃ c, t = .dup a c (rn θ q) (θ.toFun f) σ
  | .xfer p q, t => ∃ c, t = .xfer (rn θ p) (rn θ q) c
  | .close e, t => t = .redc (θ.toFun e)
  | .term, t => t = .rede a

/-- E5: step-by-step correspondence. -/
def Corr (a : U) (θ : E ≃ E) : List (LStep E C) → List (TStep U E C) → Prop
  | [], [] => True
  | lt :: lw, t :: w => StepCorr a θ lt t ∧ Corr a θ lw w
  | _, _ => False

/-- E5: `Realize(k, a, Λ, ŵ, θ, w)`. -/
def Realize (ℓ : C → C → Prop) (k : KState U E C) (a : U) (Λ : LView E C)
    (lw : List (LStep E C)) (θ : E ≃ E) (w : List (TStep U E C)) : Prop :=
  Fixes θ Λ ∧ Corr a θ lw w ∧ Exec ℓ k.M a w (applyPath k.M w)

/-- E5: `Upd^θ_{k'}(Λ')`: channels renamed by `θ`, `κ` taken from `k'`. -/
def Upd (M0 : RawState4 U E C) (θ : E ≃ E) (k' : KState U E C) (Λ : LView E C) : LView E C where
  priv := Λ.priv
  owned r := Λ.owned (rn θ.symm r)
  inc r := Λ.inc (rn θ.symm r)
  κ := (ids M0 k'.J).chan

/-- E5: the local steps that need the peer of `q` to be another executor. -/
def PeerStep (q : Ref E) (lw : List (LStep E C)) : Prop :=
  (∃ f σ, LStep.dup q f σ ∈ lw) ∨ (∃ p, LStep.xfer p q ∈ lw)

/-- E5: the side conditions of E-T, the last two rows of the transport table. -/
def SideOK (k : KState U E C) (a : U) (Λ : LView E C) (lw : List (LStep E C)) : Prop :=
  (∀ q, PeerStep q lw → Λ.owned q → ownerOf k.M q.dual ≠ some a) ∧
  (LStep.term ∈ lw → ∀ p, ownerOf k.M p = some a → Λ.owned p)

end Entelia.Engine
