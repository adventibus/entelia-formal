/-
  Entelia-Core — Contracts: the Registry contract R (`spec/core.md` C5.1, C5.2)

  Interpretations `ent` (entries, a partial map from names, so names are distinct) and `Res`
  (reserved endpoints), and the registry's policies `Allow` and `Prov` (its provider part):

  1. consistency, per commit, on the local view: designated endpoints owned stay owned, and
     `ran(ent) ∩ Res = ∅` is kept. `RInit` is its local part on initial data;
  2. additions, on the history: an entry is added only by effect steps for an accepted
     `create` or `register`, with disjoint step sets assigned as in X1. Removals are free;
  3. lookup is fresh binding: a dup across `q`, with `(n, q)` an entry at that step, and the
     transfer of its new end over `c̄`.

  Nothing is said about other steps: a registry may return, close or transfer any
  non-designated endpoint, and may use its services as a client.
-/

import Entelia.Core.Contract.Provider

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C]

/-- C5.1: the registry requests, with names `N` and creation kinds `K`. -/
inductive RegReq (N K E : Type) where
  | create (n : N) (k : K)
  | register (n : N) (f : Ref E)
  | unregister (n : N)
  | lookup (n : N)

/-- C5.1, C5.2: a registry role. `ent d n` is the entry of name `n` in data `d`, `Res d` its
    reserved endpoints (state-dependent), `Allow` its acceptance policy at the read, `prov`
    its provider part (`Prov` for Create and for ordinary provisioning). -/
structure RRole (N K E C : Type) where
  req : C → Option (RegReq N K E)
  ent : C → N → Option (Ref E)
  Res : C → Ref E → Prop
  Allow : Policy E C
  prov : PRole E C

variable {N K : Type}

namespace RRole

variable (R : RRole N K E C)

/-- `p` is designated by data `d`: an entry or reserved. -/
def Desig (d : C) (p : Ref E) : Prop := (∃ n, R.ent d n = some p) ∨ R.Res d p

/-- R-3: no entry is reserved. (Names are distinct because `ent` is a partial map.) -/
def Disj (d : C) : Prop := ∀ n p, R.ent d n = some p → ¬ R.Res d p

/-- C5.1: `RInit`, its local part: on initial data, no entry is reserved. The ownership part
    (every initial entry is given by the creating commit) is a hypothesis of R-1 on that
    commit, not a property of the data. -/
def RInit (d : C) : Prop := R.Disj d

/-- The environment representation of a registry type, from its RegistryRef `ref`: registry
    data, with its entries and reserved endpoints (for the acceptance clause of C6.1). -/
def envRep (ref : C → Option (RegRef E)) : EnvRep E C :=
  ⟨ref, fun _ => True, fun d p => ∃ n, R.ent d n = some p, R.Res⟩

/-! ### 1. Consistency -/

/-- C5.2 (1), on one local execution: if every designated endpoint is in the view, it still
    is at the end; and `Disj` is kept. -/
def Consist (ℓ : C → C → Prop) (Λ : LView E C) (lw : List (LStep E C)) : Prop :=
  ∀ Λ', LExec ℓ Λ lw (some Λ') →
    ((∀ p, R.Desig Λ.priv p → Λ.owned p) → ∀ p, R.Desig Λ'.priv p → Λ'.owned p) ∧
    (R.Disj Λ.priv → R.Disj Λ'.priv)

/-! ### 3. Lookup is fresh binding -/

/-- C5.2 (3): `ResultOf(lookup(n), c, {g}, S)`: `S` is a dup across `q`, with `(n, q)` an
    entry on the view at that step, and the transfer of its new end `g` over `cb = c̄`. -/
def LookupEff (m : C) (cb : Ref E) (Ns : List (Ref E)) (Λ : LView E C) (lw : List (LStep E C))
    (S : List Nat) : Prop :=
  ∃ n, R.req m = some (.lookup n) ∧
    ∃ (i j : Nat), ∃ q f σ Λi, lw[i]? = some (LStep.dup q f σ) ∧
      lviewAfter Λ (lw.take i) = some Λi ∧ R.ent Λi.priv n = some q ∧
      lw[j]? = some (LStep.xfer ⟨f, σ⟩ cb) ∧ Ns = [⟨f, σ⟩] ∧ (∀ x, x ∈ S ↔ x = i ∨ x = j)

/-- The effects of a registry Create: provisioning by its provider part with no handover
    (environment clause E0 or E1), spawn at index `i`, spawn end `q`; `n` is not an entry on
    the view at the spawn. -/
def CreateEffAt (ρE : EnvRep E C) (m : C) (n : N) (Λ : LView E C) (lw : List (LStep E C))
    (S : List Nat) (i : Nat) (q : Ref E) : Prop :=
  ProvEffAt (EnvCreate ρE) R.prov m none [] Λ lw S i q ∧
    ∃ Λi, lviewAfter Λ (lw.take i) = some Λi ∧ R.ent Λi.priv n = none

/-- `ResultOf` of the registry role, for X1: a lookup is fresh binding; an ok-answer to a
    Create reports nothing and has the Create's effect steps; Register and Unregister have no
    effect steps; ordinary provisioning is the provider part's `ResultOf` (C5.1 table). -/
def Eff (ρE : EnvRep E C) : Effects E C := fun m cb Ns Λ lw S =>
  R.LookupEff m cb Ns Λ lw S ∨
  (∃ n k i q, R.req m = some (.create n k) ∧ Ns = [] ∧ R.CreateEffAt ρE m n Λ lw S i q) ∨
  ((∃ n f, R.req m = some (.register n f)) ∧ Ns = [] ∧ S = []) ∨
  ((∃ n, R.req m = some (.unregister n)) ∧ Ns = [] ∧ S = []) ∨
  (R.req m = none ∧ R.prov.req m ∧ ProvEff (EnvProv ρE) R.prov m (some cb) Ns Λ lw S)

/-- The acceptance policy of the registry role: `Allow` for registry requests, the provider
    part's for ordinary provisioning. -/
def Acc : Policy E C := fun Λ cb m =>
  (R.req m ≠ none ∧ R.Allow Λ cb m) ∨ (R.req m = none ∧ R.prov.req m ∧ R.prov.Acc Λ cb m)

/-! ### 2. Additions -/

/-- Commit `c` adds entry `(n, p)`: it is an entry at the end and was not at the start. -/
def Added (c : LCommit E C) (n : N) (p : Ref E) : Prop :=
  ∃ Λ', cfinal c = some Λ' ∧ R.ent Λ'.priv n = some p ∧ R.ent c.view.priv n ≠ some p

/-- C5.2 (2): the assignment of additions on a history `h`: each addition `(k, n)` (commit
    `k`, name `n`) gets a read occurrence of an accepted request, in commit `k` or earlier,
    and, for a Create, its effect steps `cs k n` with spawn index `sp k n` in commit `k`. -/
structure AddAsg (ρE : EnvRep E C) (h : List (LCommit E C)) where
  rd : Nat → N → Occ
  sp : Nat → N → Nat
  cs : Nat → N → List Nat
  ok : ∀ k c n p, h[k]? = some c → R.Added c n p →
    ∃ cb m, ReadOcc h (rd k n) cb m ∧ (rd k n).1 ≤ k ∧
      (∃ Λ, viewAt h (rd k n) = some Λ ∧ R.Allow Λ cb m) ∧
      ((∃ κ, R.req m = some (.create n κ) ∧ R.CreateEffAt ρE m n c.view c.steps (cs k n)
          (sp k n) p) ∨
       (R.req m = some (.register n p) ∧
          ∃ (i : Nat), ∃ Λi, i ≤ c.steps.length ∧ cview c i = some Λi ∧
            R.ent Λi.priv n = none ∧ Λi.owned p ∧ ¬ R.Res Λi.priv p))
  inj : ∀ k k' c c' n n' p p', h[k]? = some c → h[k']? = some c' → R.Added c n p →
    R.Added c' n' p' → (k, n) ≠ (k', n') → rd k n ≠ rd k' n'
  disj : ∀ k c n n' p p', h[k]? = some c → R.Added c n p → R.Added c n' p' → n ≠ n' →
    ∀ i, i ∈ cs k n → i ∉ cs k n'

/-- C5.2 (contract R) on the registry's retained history: consistency in every commit,
    additions only from accepted requests, X1 with fresh-binding lookup, and X2 for its
    requests. -/
def Contract (π : Protocol E C) (ρE : EnvRep E C) (ℓ : C → C → Prop)
    (h : List (LCommit E C)) : Prop :=
  (∀ c ∈ h, R.Consist ℓ c.view c.steps) ∧ Nonempty (R.AddAsg ρE h) ∧
  X1 π R.Acc (R.Eff ρE) h ∧ X2 π (fun v => R.req v ≠ none ∨ R.prov.req v)

end RRole

end Entelia.Core
