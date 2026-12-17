/-
  Entelia-Core — Contracts: the Registry contract R (`spec/core.md`: the Generic Registry contract)

  Interpretations `entry` (entries, a partial map from names, so names are distinct) and `Res`
  (reserved endpoints), and the registry's policies `Allow` and `Prov` (its provider part):

  1. consistency, per commit, on the local view: designated endpoints owned stay owned, and
     `ran(entry) ∩ Res = ∅` is kept. `Initial` (RInit) is its local part on initial data;
  2. additions, on the history: an entry is added only for an accepted `create` or
     `register`, each addition assigned its own request occurrence (injectively). Removals
     are free;
  3. lookup is fresh binding: a dup across `q`, with `(n, q)` an entry of a committed table
     of that commit (at its start or at its end), and the transfer of its new end over `c̄`.

  An ok-answer is grounded in the execution, not only in acceptance, and in the *committed*
  table: the data at the end of the effect commit, which is what other executors can observe.
  Intermediate data inside a commit is free. `create(n, k)`: the provisioning steps, and the
  commit adds the entry `(n, q)` with `q` the spawn end; `register(n, f)`: the commit adds
  `(n, f)` with `f` owned and not reserved at its end; `unregister(n)`: `n` has no entry at
  its end. Register and Unregister have no effect steps of their own: one computation may
  apply several requests, and one table update may ground several identical requests.

  Nothing is said about other steps: a registry may return, close or transfer any
  non-designated endpoint, and may use its services as a client.
-/

import Entelia.Core.Contract.Provider

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C]
variable {Msg : Type} [DecidableEq Msg]

namespace Registry

/-- The Generic Registry: registry requests, with names `N` and creation kinds `K`. -/
inductive Request (N K E : Type) where
  | create (n : N) (k : K)
  | register (n : N) (f : Endpoint E)
  | unregister (n : N)
  | lookup (n : N)

/-- The Generic Registry contract: registry role. `entry d n` is the entry of name `n` in data `d`, `Res d`
    its reserved endpoints (state-dependent), `Allow` its acceptance policy at the read, `prov`
    its provider part (`Prov` for Create and for ordinary provisioning). -/
structure Role (N K E Msg : Type) where
  request : Msg → Option (Request N K E)
  entry : MessageMultiset Msg → N → Option (Endpoint E)
  reserved : MessageMultiset Msg → Endpoint E → Prop
  allow : AcceptancePolicy E Msg
  provider : Provider.Role E Msg

variable {N K : Type}

variable (R : Role N K E Msg)

/-- `p` is designated by data `d`: an entry or reserved. -/
def Designates (d : MessageMultiset Msg) (p : Endpoint E) : Prop := (∃ n, R.entry d n = some p) ∨ R.reserved d p

/-- Registry local invariant: no entry is reserved. (Names are distinct because `entry` is a partial map.) -/
def EntriesUnreserved (d : MessageMultiset Msg) : Prop := ∀ n p, R.entry d n = some p → ¬ R.reserved d p

/-- The Generic Registry: `Initial`, the local part of RInit: on initial data, no entry is reserved. The
    ownership part (every initial entry is given by the creating commit) is a hypothesis of registry
    ownership consistency on that commit, not a property of the data. -/
def Initial (d : MessageMultiset Msg) : Prop := EntriesUnreserved R d

/-- The environment representation of a registry type, from its RegistryRef `registryRef`: registry
    data, with its entries and reserved endpoints (for the acceptance clause of the initial environment
    contract). -/
def environment (ref : MessageMultiset Msg → Option (RegistryRef E)) : EnvironmentInterpretation E (MessageMultiset Msg) :=
  ⟨ref, fun _ => True, fun d p => ∃ n, R.entry d n = some p, R.reserved⟩

/-! ### 1. Consistency -/

/-- The registry contract (1), on one local execution: if every designated endpoint is in the view, it still
    is at the end; and `EntriesUnreserved` is kept. -/
def Consistent (ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop) (Λ : LocalView E (MessageMultiset Msg))
    (lw : List (LocalStep E (MessageMultiset Msg))) : Prop :=
  ∀ Λ', LocalExecution ℓ Λ lw (some Λ') →
    ((∀ p, Designates R Λ.data p → Λ.owned p) → ∀ p, Designates R Λ'.data p → Λ'.owned p) ∧
    (EntriesUnreserved R Λ.data → EntriesUnreserved R Λ'.data)

/-! ### 3. Lookup is fresh binding -/

/-- The registry contract (3): `ResultOf(lookup(n), c, {g}, S)`: `S` is a dup across `q`, with `(n, q)` an
    entry of a committed table of that commit (at its start, or at its end), and the transfer
    of its new end `g` over `cb = c̄`. An entry that exists only inside the commit is not
    registry state. If the commit changes the binding of `n` from `q₁` to `q₂`, a lookup of
    `n` in it may bind to either: which one is the program's choice, and Core claims no
    ordering between a lookup and a change in the same commit. A connection through an entry
    that exists only inside a commit is legal the Concrete Execution Model, but it is not this contract's
    lookup. -/
def LookupEffect (m : Msg) (cb : Endpoint E) (Ns : List (Endpoint E)) (Λ : LocalView E (MessageMultiset Msg))
    (lw : List (LocalStep E (MessageMultiset Msg))) (S : List Nat) : Prop :=
  ∃ n, R.request m = some (.lookup n) ∧
    ∃ (i j : Nat), ∃ q f σ, lw[i]? = some (LocalStep.duplicate q f σ) ∧
      (R.entry Λ.data n = some q ∨ ∃ Λ', viewAfterSteps Λ lw = some Λ' ∧ R.entry Λ'.data n = some q) ∧
      lw[j]? = some (LocalStep.transfer ⟨f, σ⟩ cb) ∧ Ns = [⟨f, σ⟩] ∧ (∀ x, x ∈ S ↔ x = i ∨ x = j)

/-- The table at the end of a commit with view `Λ` and steps `lw`, if it does not end the
    registry. -/
def finalView (Λ : LocalView E (MessageMultiset Msg)) (lw : List (LocalStep E (MessageMultiset Msg))) :
    Option (LocalView E (MessageMultiset Msg)) :=
  viewAfterSteps Λ lw

/-- The effects of a registry Create: provisioning by its provider part with no handover
    (environment clause: a self environment or the creator's environment), spawn at index `i`, spawn end
    `q`, steps `S`; and, on the committed table, the entry `(n, q)` is present at the end of the commit and
    was not at its start (`q` is new, so `n` was not bound to it). -/
def CreateEffect (ρE : EnvironmentInterpretation E (MessageMultiset Msg)) (m : Msg) (n : N) (Λ : LocalView E (MessageMultiset Msg))
    (lw : List (LocalStep E (MessageMultiset Msg))) (S : List Nat) (i : Nat) (q : Endpoint E) : Prop :=
  Provider.ProvisioningEffectAt (CreationEnvironment ρE) R.provider m none [] Λ lw S i q ∧
    ∃ Λ', finalView Λ lw = some Λ' ∧ R.entry Λ'.data n = some q ∧ R.entry Λ.data n ≠ some q

/-- `ResultOf(register(n, f), c, ∅, ∅)`, on the committed table: at the end of the commit
    `entry(n) = f` with `f` owned and not reserved, and `(n, f)` was not an entry at its start. -/
def RegisterEffect (m : Msg) (Λ : LocalView E (MessageMultiset Msg)) (lw : List (LocalStep E (MessageMultiset Msg)))
    (S : List Nat) : Prop :=
  ∃ n f, R.request m = some (.register n f) ∧ S = [] ∧
    ∃ Λ', finalView Λ lw = some Λ' ∧ R.entry Λ'.data n = some f ∧ Λ'.owned f ∧
      ¬ R.reserved Λ'.data f ∧ R.entry Λ.data n ≠ some f

/-- `ResultOf(unregister(n), c, ∅, ∅)`, on the committed table: `n` has no entry at the end
    of the commit. -/
def UnregisterEffect (m : Msg) (Λ : LocalView E (MessageMultiset Msg)) (lw : List (LocalStep E (MessageMultiset Msg)))
    (S : List Nat) : Prop :=
  ∃ n, R.request m = some (.unregister n) ∧ S = [] ∧
    ∃ Λ', finalView Λ lw = some Λ' ∧ R.entry Λ'.data n = none

/-- `ResultOf` of the registry role, for policy-conforming answers: a lookup is fresh binding; an ok-answer
    to a Create reports nothing and has the Create's provisioning steps and its committed entry;
    Register and Unregister have their committed change of the table; ordinary provisioning
    is the
    provider part's `ResultOf` (the Generic Registry table). All judged on the committed table. -/
def Result (ρE : EnvironmentInterpretation E (MessageMultiset Msg)) : ResultRelation E Msg := fun m cb Ns Λ lw S =>
  LookupEffect R m cb Ns Λ lw S ∨
  (∃ n k i q, R.request m = some (.create n k) ∧ Ns = [] ∧ CreateEffect R ρE m n Λ lw S i q) ∨
  (Ns = [] ∧ RegisterEffect R m Λ lw S) ∨
  (Ns = [] ∧ UnregisterEffect R m Λ lw S) ∨
  (R.request m = none ∧ R.provider.isRequest m ∧ Provider.ProvisioningResult (ProvisioningEnvironment ρE) R.provider m (some cb) Ns Λ lw S)

/-- The acceptance policy of the registry role: `Allow` for registry requests, the provider
    part's for ordinary provisioning. -/
def Acceptance : AcceptancePolicy E Msg := fun Λ cb m =>
  (R.request m ≠ none ∧ R.allow Λ cb m) ∨ (R.request m = none ∧ R.provider.isRequest m ∧ R.provider.accepts Λ cb m)

/-! ### 2. Additions -/

/-- Commit `c` adds entry `(n, p)`: it is an entry at the end and was not at the start. -/
def Adds (c : CommittedExecution E (MessageMultiset Msg)) (n : N) (p : Endpoint E) : Prop :=
  ∃ Λ', commitFinalView c = some Λ' ∧ R.entry Λ'.data n = some p ∧ R.entry c.view.data n ≠ some p

/-- A channel operation: a spawn, dup, transfer or close. One such step is one semantic object
    (a child, a new channel, a delivered endpoint); data steps are not. -/
def IsChannelOperation : LocalStep E (MessageMultiset Msg) → Prop
  | .spawn .. | .duplicate .. | .transfer .. | .close .. => True
  | _ => False

/-- The registry contract (2): the assignment of additions on a history `h`, judged on committed tables: each
    addition `(k, n)` (commit `k` adds an entry of name `n`) gets a read occurrence of an
    accepted request, in commit `k` or earlier, and, for a Create, its effect steps `cs k n`
    with spawn index `sp k n` in commit `k`; a Register adds an endpoint owned and not
    reserved at the end of commit `k`. Distinct additions get distinct request occurrences,
    and different Creates in one commit share no channel operation (Registry contract,
    unchanged by the policy-conforming answers simplification). -/
structure AdditionAssignment (ρE : EnvironmentInterpretation E (MessageMultiset Msg)) (h : List (CommittedExecution E (MessageMultiset Msg))) where
  request : Nat → N → MessageOccurrence Msg
  spawnIndex : Nat → N → Nat
  effect : Nat → N → List Nat
  grounded : ∀ k c n p, h[k]? = some c → Adds R c n p →
    ∃ cb, ReadOccurrence h (request k n) cb ∧ (request k n).step.1 ≤ k ∧
      (∃ Λ, viewAt h (request k n).step = some Λ ∧ R.allow Λ cb (request k n).message) ∧
      ((∃ κ, R.request (request k n).message = some (.create n κ) ∧
          CreateEffect R ρE (request k n).message n c.view c.steps (effect k n) (spawnIndex k n) p) ∨
       (R.request (request k n).message = some (.register n p) ∧
          ∃ Λ', commitFinalView c = some Λ' ∧ Λ'.owned p ∧ ¬ R.reserved Λ'.data p))
  injective : ∀ k k' c c' n n' p p', h[k]? = some c → h[k']? = some c' → Adds R c n p →
    Adds R c' n' p' → (k, n) ≠ (k', n') → request k n ≠ request k' n'
  disjoint : ∀ k c n n' p p', h[k]? = some c → Adds R c n p → Adds R c n' p' → n ≠ n' →
    ∀ (i : Nat), ∀ t, c.steps[i]? = some t → IsChannelOperation t → i ∈ effect k n → i ∉ effect k n'

/-- The registry contract (contract R) on the registry's retained history: consistency in every commit,
    additions only from accepted requests, policy-conforming answers for its own requests (registry requests
    and its provider part's) with fresh-binding lookup, and the stop contract for its requests. -/
def Contract (π : Protocol E Msg) (ρE : EnvironmentInterpretation E (MessageMultiset Msg)) (ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop)
    (h : List (CommittedExecution E (MessageMultiset Msg))) : Prop :=
  (∀ c ∈ h, Consistent R ℓ c.view c.steps) ∧ Nonempty (AdditionAssignment R ρE h) ∧
  AnswersGrounded π (fun v => R.request v ≠ none ∨ R.provider.isRequest v) (Acceptance R) (Result R ρE) h ∧ StopReserved π (fun v => R.request v ≠ none ∨ R.provider.isRequest v)

end Registry

end Entelia.Core
