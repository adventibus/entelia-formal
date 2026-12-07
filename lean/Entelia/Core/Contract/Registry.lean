/-
  Entelia-Core — Contracts: the Registry contract R (`spec/core.md` C5.1, C5.2)

  Interpretations `ent` (entries, a partial map from names, so names are distinct) and `Res`
  (reserved endpoints), and the registry's policies `Allow` and `Prov` (its provider part):

  1. consistency, per commit, on the local view: designated endpoints owned stay owned, and
     `ran(ent) ∩ Res = ∅` is kept. `RInit` is its local part on initial data;
  2. additions, on the history: an entry is added only for an accepted `create` or
     `register`, assigned injectively as in X1. Removals are free;
  3. lookup is fresh binding: a dup across `q`, with `(n, q)` an entry of a committed table
     of that commit (at its start or at its end), and the transfer of its new end over `c̄`.

  An ok-answer is grounded in the execution, not only in acceptance, and in the *committed*
  table: the data at the end of the effect commit, which is what other executors can observe.
  Intermediate data inside a commit is free. `create(n, k)`: the provisioning steps, and the
  commit adds the entry `(n, q)` with `q` the spawn end; `register(n, f)`: the commit adds
  `(n, f)` with `f` owned and not reserved at its end; `unregister(n)`: `n` has no entry at
  its end. Register and Unregister have no effect steps of their own: one computation may
  apply several requests (X1 keeps only channel operations exclusive). (Approved in meaning
  2026-12-07.)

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
    entry of a committed table of that commit (at its start, or at its end), and the transfer
    of its new end `g` over `cb = c̄`. An entry that exists only inside the commit is not
    registry state. If the commit changes the binding of `n` from `q₁` to `q₂`, a lookup of
    `n` in it may bind to either: which one is the program's choice, and Core claims no
    ordering between a lookup and a change in the same commit. A connection through an entry
    that exists only inside a commit is legal CEM, but it is not this contract's lookup. -/
def LookupEff (m : Msg) (cb : Ref E) (Ns : List (Ref E)) (Λ : LView E (Msgs Msg))
    (lw : List (LStep E (Msgs Msg))) (S : List Nat) : Prop :=
  ∃ n, R.req m = some (.lookup n) ∧
    ∃ (i j : Nat), ∃ q f σ, lw[i]? = some (LStep.dup q f σ) ∧
      (R.ent Λ.priv n = some q ∨ ∃ Λ', lviewAfter Λ lw = some Λ' ∧ R.ent Λ'.priv n = some q) ∧
      lw[j]? = some (LStep.xfer ⟨f, σ⟩ cb) ∧ Ns = [⟨f, σ⟩] ∧ (∀ x, x ∈ S ↔ x = i ∨ x = j)

/-- The table at the end of a commit with view `Λ` and steps `lw`, if it does not end the
    registry. -/
def FinalView (Λ : LView E (Msgs Msg)) (lw : List (LStep E (Msgs Msg))) :
    Option (LView E (Msgs Msg)) :=
  lviewAfter Λ lw

/-- The effects of a registry Create: provisioning by its provider part with no handover
    (environment clause E0 or E1), spawn at index `i`, spawn end `q`, steps `S`; and, on the
    committed table, the entry `(n, q)` is present at the end of the commit and was not at its
    start (`q` is new, so `n` was not bound to it). -/
def CreateEffAt (ρE : EnvRep E (Msgs Msg)) (m : Msg) (n : N) (Λ : LView E (Msgs Msg))
    (lw : List (LStep E (Msgs Msg))) (S : List Nat) (i : Nat) (q : Ref E) : Prop :=
  ProvEffAt (EnvCreate ρE) R.prov m none [] Λ lw S i q ∧
    ∃ Λ', FinalView Λ lw = some Λ' ∧ R.ent Λ'.priv n = some q ∧ R.ent Λ.priv n ≠ some q

/-- `ResultOf(register(n, f), c, ∅, ∅)`, on the committed table: at the end of the commit
    `ent(n) = f` with `f` owned and not reserved, and `(n, f)` was not an entry at its start. -/
def RegisterEff (m : Msg) (Λ : LView E (Msgs Msg)) (lw : List (LStep E (Msgs Msg)))
    (S : List Nat) : Prop :=
  ∃ n f, R.req m = some (.register n f) ∧ S = [] ∧
    ∃ Λ', FinalView Λ lw = some Λ' ∧ R.ent Λ'.priv n = some f ∧ Λ'.owned f ∧
      ¬ R.Res Λ'.priv f ∧ R.ent Λ.priv n ≠ some f

/-- `ResultOf(unregister(n), c, ∅, ∅)`, on the committed table: `n` has no entry at the end
    of the commit. -/
def UnregisterEff (m : Msg) (Λ : LView E (Msgs Msg)) (lw : List (LStep E (Msgs Msg)))
    (S : List Nat) : Prop :=
  ∃ n, R.req m = some (.unregister n) ∧ S = [] ∧
    ∃ Λ', FinalView Λ lw = some Λ' ∧ R.ent Λ'.priv n = none

/-- `ResultOf` of the registry role, for X1: a lookup is fresh binding; an ok-answer to a
    Create reports nothing and has the Create's provisioning steps and its committed entry;
    Register and Unregister have their committed change of the table; ordinary provisioning
    is the
    provider part's `ResultOf` (C5.1 table). All judged on the committed table. -/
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

/-- C5.2 (2): the assignment of additions on a history `h`, judged on committed tables: each
    addition `(k, n)` (commit `k` adds an entry of name `n`) gets a read occurrence of an
    accepted request, in commit `k` or earlier, and, for a Create, its effect steps `cs k n`
    with spawn index `sp k n` in commit `k`; a Register adds an endpoint owned and not
    reserved at the end of commit `k`. Different Creates share no channel operation. -/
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
          ∃ Λ', cfinal c = some Λ' ∧ Λ'.owned p ∧ ¬ R.Res Λ'.priv p))
  inj : ∀ k k' c c' n n' p p', h[k]? = some c → h[k']? = some c' → R.Added c n p →
    R.Added c' n' p' → (k, n) ≠ (k', n') → rd k n ≠ rd k' n'
  disj : ∀ k c n n' p p', h[k]? = some c → R.Added c n p → R.Added c n' p' → n ≠ n' →
    ∀ (i : Nat), ∀ t, c.steps[i]? = some t → ChanOp t → i ∈ cs k n → i ∉ cs k n'

/-- C5.2 (contract R) on the registry's retained history: consistency in every commit,
    additions only from accepted requests, X1 with fresh-binding lookup, and X2 for its
    requests. -/
def Contract (π : Protocol E Msg) (ρE : EnvRep E (Msgs Msg)) (ℓ : Msgs Msg → Msgs Msg → Prop)
    (h : List (LCommit E (Msgs Msg))) : Prop :=
  (∀ c ∈ h, R.Consist ℓ c.view c.steps) ∧ Nonempty (R.AddAsg ρE h) ∧
  X1 π R.Acc (R.Eff ρE) h ∧ X2 π (fun v => R.req v ≠ none ∨ R.prov.req v)

end RRole

end Entelia.Core
