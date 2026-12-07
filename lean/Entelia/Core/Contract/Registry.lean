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

  An ok-answer is grounded in the execution, not only in acceptance: its `ResultOf` contains
  the step that makes the requested change of the table. `create(n, k)`: the provisioning
  steps and a step after which `ent(n)` is the spawn end; `register(n, f)`: a step, with the
  conditions on the view before it, after which `ent(n) = f`; `unregister(n)`: a step after
  which `n` has no entry. Accepted work whose conditions fail is answered `refused` or not at
  all. (Correction pending approval, 2026-12-07.)

  Nothing is said about other steps: a registry may return, close or transfer any
  non-designated endpoint, and may use its services as a client.
-/

import Entelia.Core.Contract.Provider

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C]
variable {Msg : Type} [DecidableEq Msg]

/-- C5.1: the registry requests, with names `N` and creation kinds `K`. -/
inductive RegReq (N K E : Type) where
  | create (n : N) (k : K)
  | register (n : N) (f : Ref E)
  | unregister (n : N)
  | lookup (n : N)

/-- C5.1, C5.2: a registry role. `ent d n` is the entry of name `n` in data `d`, `Res d` its
    reserved endpoints (state-dependent), `Allow` its acceptance policy at the read, `prov`
    its provider part (`Prov` for Create and for ordinary provisioning). -/
structure RRole (N K E Msg : Type) where
  req : Msg → Option (RegReq N K E)
  ent : Msgs Msg → N → Option (Ref E)
  Res : Msgs Msg → Ref E → Prop
  Allow : Policy E Msg
  prov : PRole E Msg

variable {N K : Type}

namespace RRole

variable (R : RRole N K E Msg)

/-- `p` is designated by data `d`: an entry or reserved. -/
def Desig (d : Msgs Msg) (p : Ref E) : Prop := (∃ n, R.ent d n = some p) ∨ R.Res d p

/-- R-3: no entry is reserved. (Names are distinct because `ent` is a partial map.) -/
def Disj (d : Msgs Msg) : Prop := ∀ n p, R.ent d n = some p → ¬ R.Res d p

/-- C5.1: `RInit`, its local part: on initial data, no entry is reserved. The ownership part
    (every initial entry is given by the creating commit) is a hypothesis of R-1 on that
    commit, not a property of the data. -/
def RInit (d : Msgs Msg) : Prop := R.Disj d

/-- The environment representation of a registry type, from its RegistryRef `ref`: registry
    data, with its entries and reserved endpoints (for the acceptance clause of C6.1). -/
def envRep (ref : Msgs Msg → Option (RegRef E)) : EnvRep E (Msgs Msg) :=
  ⟨ref, fun _ => True, fun d p => ∃ n, R.ent d n = some p, R.Res⟩

/-! ### 1. Consistency -/

/-- C5.2 (1), on one local execution: if every designated endpoint is in the view, it still
    is at the end; and `Disj` is kept. -/
def Consist (ℓ : Msgs Msg → Msgs Msg → Prop) (Λ : LView E (Msgs Msg))
    (lw : List (LStep E (Msgs Msg))) : Prop :=
  ∀ Λ', LExec ℓ Λ lw (some Λ') →
    ((∀ p, R.Desig Λ.priv p → Λ.owned p) → ∀ p, R.Desig Λ'.priv p → Λ'.owned p) ∧
    (R.Disj Λ.priv → R.Disj Λ'.priv)

/-! ### 3. Lookup is fresh binding -/

/-- C5.2 (3): `ResultOf(lookup(n), c, {g}, S)`: `S` is a dup across `q`, with `(n, q)` an
    entry on the view at that step, and the transfer of its new end `g` over `cb = c̄`. -/
def LookupEff (m : Msg) (cb : Ref E) (Ns : List (Ref E)) (Λ : LView E (Msgs Msg))
    (lw : List (LStep E (Msgs Msg))) (S : List Nat) : Prop :=
  ∃ n, R.req m = some (.lookup n) ∧
    ∃ (i j : Nat), ∃ q f σ Λi, lw[i]? = some (LStep.dup q f σ) ∧
      lviewAfter Λ (lw.take i) = some Λi ∧ R.ent Λi.priv n = some q ∧
      lw[j]? = some (LStep.xfer ⟨f, σ⟩ cb) ∧ Ns = [⟨f, σ⟩] ∧ (∀ x, x ∈ S ↔ x = i ∨ x = j)

/-- Step `j` of `lw` takes the view `Λj` before it to `Λj'` after it. -/
def StepViews (Λ : LView E (Msgs Msg)) (lw : List (LStep E (Msgs Msg))) (j : Nat)
    (Λj Λj' : LView E (Msgs Msg)) : Prop :=
  ∃ t, lw[j]? = some t ∧ lviewAfter Λ (lw.take j) = some Λj ∧ lapply Λj t = some Λj'

/-- The effects of a registry Create: provisioning by its provider part with no handover
    (environment clause E0 or E1), spawn at index `i`, spawn end `q`, steps `Sp`; `n` is not
    an entry on the view at the spawn; and the recording step `jr`, after which `ent(n) = q`.
    `S` is `Sp` with `jr`. -/
def CreateEffAt (ρE : EnvRep E (Msgs Msg)) (m : Msg) (n : N) (Λ : LView E (Msgs Msg))
    (lw : List (LStep E (Msgs Msg))) (S : List Nat) (i : Nat) (q : Ref E) : Prop :=
  ∃ Sp jr, ProvEffAt (EnvCreate ρE) R.prov m none [] Λ lw Sp i q ∧
    (∃ Λi, lviewAfter Λ (lw.take i) = some Λi ∧ R.ent Λi.priv n = none) ∧
    (∃ Λj Λj', StepViews Λ lw jr Λj Λj' ∧ R.ent Λj'.priv n = some q) ∧
    (∀ x, x ∈ S ↔ x ∈ Sp ∨ x = jr)

/-- `ResultOf(register(n, f), c, ∅, [j])`: on the view before step `j`, `f` is owned and not
    reserved and `n` has no entry; after it, `ent(n) = f`. -/
def RegisterEff (m : Msg) (Λ : LView E (Msgs Msg)) (lw : List (LStep E (Msgs Msg)))
    (S : List Nat) : Prop :=
  ∃ n f, R.req m = some (.register n f) ∧ ∃ (j : Nat), ∃ Λj Λj', S = [j] ∧
    StepViews Λ lw j Λj Λj' ∧ Λj.owned f ∧ ¬ R.Res Λj.priv f ∧ R.ent Λj.priv n = none ∧
    R.ent Λj'.priv n = some f

/-- `ResultOf(unregister(n), c, ∅, [j])`: after step `j`, `n` has no entry. -/
def UnregisterEff (m : Msg) (Λ : LView E (Msgs Msg)) (lw : List (LStep E (Msgs Msg)))
    (S : List Nat) : Prop :=
  ∃ n, R.req m = some (.unregister n) ∧ ∃ (j : Nat), ∃ Λj Λj', S = [j] ∧
    StepViews Λ lw j Λj Λj' ∧ R.ent Λj'.priv n = none

/-- `ResultOf` of the registry role, for X1: a lookup is fresh binding; an ok-answer to a
    Create reports nothing and has the Create's steps, its recording step included; Register
    and Unregister have the step that changes the table; ordinary provisioning is the
    provider part's `ResultOf` (C5.1 table). -/
def Eff (ρE : EnvRep E (Msgs Msg)) : Effects E Msg := fun m cb Ns Λ lw S =>
  R.LookupEff m cb Ns Λ lw S ∨
  (∃ n k i q, R.req m = some (.create n k) ∧ Ns = [] ∧ R.CreateEffAt ρE m n Λ lw S i q) ∨
  (Ns = [] ∧ R.RegisterEff m Λ lw S) ∨
  (Ns = [] ∧ R.UnregisterEff m Λ lw S) ∨
  (R.req m = none ∧ R.prov.req m ∧ ProvEff (EnvProv ρE) R.prov m (some cb) Ns Λ lw S)

/-- The acceptance policy of the registry role: `Allow` for registry requests, the provider
    part's for ordinary provisioning. -/
def Acc : Policy E Msg := fun Λ cb m =>
  (R.req m ≠ none ∧ R.Allow Λ cb m) ∨ (R.req m = none ∧ R.prov.req m ∧ R.prov.Acc Λ cb m)

/-! ### 2. Additions -/

/-- Commit `c` adds entry `(n, p)`: it is an entry at the end and was not at the start. -/
def Added (c : LCommit E (Msgs Msg)) (n : N) (p : Ref E) : Prop :=
  ∃ Λ', cfinal c = some Λ' ∧ R.ent Λ'.priv n = some p ∧ R.ent c.view.priv n ≠ some p

/-- C5.2 (2): the assignment of additions on a history `h`: each addition `(k, n)` (commit
    `k`, name `n`) gets a read occurrence of an accepted request, in commit `k` or earlier,
    and, for a Create, its effect steps `cs k n` with spawn index `sp k n` in commit `k`. -/
structure AddAsg (ρE : EnvRep E (Msgs Msg)) (h : List (LCommit E (Msgs Msg))) where
  rd : Nat → N → MOcc Msg
  sp : Nat → N → Nat
  cs : Nat → N → List Nat
  ok : ∀ k c n p, h[k]? = some c → R.Added c n p →
    ∃ cb, ReadOcc h (rd k n) cb ∧ (rd k n).o.1 ≤ k ∧
      (∃ Λ, viewAt h (rd k n).o = some Λ ∧ R.Allow Λ cb (rd k n).msg) ∧
      ((∃ κ, R.req (rd k n).msg = some (.create n κ) ∧
          R.CreateEffAt ρE (rd k n).msg n c.view c.steps (cs k n) (sp k n) p) ∨
       (R.req (rd k n).msg = some (.register n p) ∧
          ∃ (i : Nat), ∃ Λi, i ≤ c.steps.length ∧ cview c i = some Λi ∧
            R.ent Λi.priv n = none ∧ Λi.owned p ∧ ¬ R.Res Λi.priv p))
  inj : ∀ k k' c c' n n' p p', h[k]? = some c → h[k']? = some c' → R.Added c n p →
    R.Added c' n' p' → (k, n) ≠ (k', n') → rd k n ≠ rd k' n'
  disj : ∀ k c n n' p p', h[k]? = some c → R.Added c n p → R.Added c n' p' → n ≠ n' →
    ∀ i, i ∈ cs k n → i ∉ cs k n'

/-- C5.2 (contract R) on the registry's retained history: consistency in every commit,
    additions only from accepted requests, X1 with fresh-binding lookup, and X2 for its
    requests. -/
def Contract (π : Protocol E Msg) (ρE : EnvRep E (Msgs Msg)) (ℓ : Msgs Msg → Msgs Msg → Prop)
    (h : List (LCommit E (Msgs Msg))) : Prop :=
  (∀ c ∈ h, R.Consist ℓ c.view c.steps) ∧ Nonempty (R.AddAsg ρE h) ∧
  X1 π R.Acc (R.Eff ρE) h ∧ X2 π (fun v => R.req v ≠ none ∨ R.prov.req v)

end RRole

end Entelia.Core
