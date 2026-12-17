/-
  Entelia-SEL — Witness: the standard registry (`spec/sel.md`: the standard registry to member migration)

  A program that satisfies the standard registry contract (`StandardRegistry.Contract`: admin
  authority provenance, grounded resolve answers, the forward rule with fresh keys and the
  record `F`, the member record, and the migration rules), for any policies and message
  decoders, on every history linked from data with no outstanding forward.

  The program is a Standard Program (the Standard Program Model) restricted to commits that end with no
  pending request (`registryProgram`: the Standard Program Model translation and `Cleared`). The contract
  asks several effects to be in the commit that reads their request: the dup of `grantAdmin`, a forward,
  passing an upstream answer, a member notice, an Attach. A Standard Program Model translation may take in
  requests and stop with no transition, so a request kept in the state could be acted on in a
  later commit. A commit of this program instead ends with no pending request, so such a
  request is acted on, or dropped, in the commit that read it. The restriction reads only the
  final Compute, so the program is a Typed Program Model program whenever the Standard Program Model program
  is (program refinement).

  Choices of this witness, not SEL requirements:
  * one pending request per commit (`RegistryWork`: a resolve, an upstream answer, a
    `grantAdmin`, a `member` notice, an Attach); later ones in the same commit are ignored;
  * register is taken in at intake through an admin end (`n ∉ dom D`, `f` owned and not
    reserved), with its description, and answered `ok` in the same commit; unregister and lookup
    act on the table; Create through an admin end spawns the child with an initial state its
    provider part's `Prov` admits (environment clause: a self environment or the creator's environment),
    records the spawn end under `n` with the request's description, and answers `ok` (the Generic Registry,
    reusing the Generic Registry's Create fragment); a `leave` notice removes the member record (m2);
  * resolve: a fresh local binding (a dup across the entry, the new end moved over `ρ`), not
    found, refused, or a forward through the environment end with the key `key(nextKey)` from a
    counter; an upstream answer for a recorded forward is passed on (a binding by moving the
    endpoint over `ρ`, not found if the name has no entry, otherwise refused) and the forward
    is removed;
  * migration: offers for admin `migrateOut` requests, with the id allocated by a dup across
    the offer end; consents for offers read; Detach + Transfer for consents read, only for a
    member end with no entry, no admin end and no outstanding forward of its own; Attach on
    `moved` for a recorded consent.
  * the policies `Fwd` and `MigAllow` read only the endpoints of a view (parameters on the owned
    set), so the decision a transition takes on its view is the decision on the commit's view.
-/

import Entelia.SEL.Witness.UserExecutor
import Entelia.SEL.Registry
import Entelia.Core.Witness.GenericRegistry

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {N K E Msg Key Req Dsc : Type} [DecidableEq N] [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

local notation "C" => MessageMultiset Msg

/-- The request a commit of the registry acts on, read in that commit: a resolve through `ρ`, an
    upstream answer for the forward key `κ'`, a `grantAdmin` through the admin end `ρ`, a `member`
    notice through `p`, an Attach of `e`; Core's register `m` taken in at intake (to answer),
    unregister and lookup; a listing with filter `φ`; a `members` call; a `leave` notice; Core's
    Create `m` of name `n`, read at intake index `i` (the index of its read, counted over the
    executor's reads, to record its request occurrence). -/
inductive RegistryWork (N E Msg Key Dsc : Type) where
  | resolve (ρ : Endpoint E) (κ : Key) (n : N) (k : Nat)
  | answer (κ' : Key) (out : Call.Outcome (Resolution E))
  | grant (ρ : Endpoint E)
  | member (p : Endpoint E)
  | attach (e : Endpoint E)
  | registered (ρ : Endpoint E) (m : Msg)
  | unregister (ρ : Endpoint E) (m : Msg) (n : N)
  | lookup (ρ : Endpoint E) (m : Msg) (n : N)
  | list (ρ : Endpoint E) (κ : Key) (φ : N → Option Dsc → Bool)
  | members (ρ : Endpoint E) (κ : Key)
  | leave (p : Endpoint E)
  | create (ρ : Endpoint E) (m : Msg) (n : N) (i : Nat)

/-- A request to act on, with the index of its read: a Create records it; other work is
    unchanged. -/
def RegistryWork.stamp {N E Msg Key Dsc : Type} : RegistryWork N E Msg Key Dsc → Nat → RegistryWork N E Msg Key Dsc
  | .create ρ m n _, i => .create ρ m n i
  | w, _ => w

/-- The standard registry witness's state. `forwards` maps a forward key `κ'` to the requester
    end, the requester's key and the name; `offersReceived` and `consentsReceived` hold
    `(μ, e, q)` with the end `q` the message was read through. -/
structure StandardRegistryState (N E Msg Key Dsc : Type) where
  table : List (N × Endpoint E)
  descriptions : List (N × Dsc)
  reserved : List (Endpoint E)
  env : Option (RegistryRef E)
  admin : List (Endpoint E)
  members : List (Endpoint E)
  registryMembers : List (Endpoint E)
  forwards : List (Key × (Endpoint E × Key × N))
  nextKey : Nat
  offered : List (E × (Endpoint E × Endpoint E))
  consented : List (E × (Endpoint E × Endpoint E))
  migrateRequests : List (Endpoint E)
  offersReceived : List (E × Endpoint E × Endpoint E)
  consentsReceived : List (E × Endpoint E × Endpoint E)
  pending : Option (RegistryWork N E Msg Key Dsc)
  reads : Nat
  regs : List (N × Msg × Nat)

/-- The parameters of the standard registry witness: Core's request decoder, `Allow` and provider
    part; the description of a register request; the call protocol with `resolve(n, k)`; the
    management, notice and migration decoders; the policies; the messages the registry writes
    (Core's ok and refusal answers among them); the listing and `members` call protocols with the
    listing acceptance; the forward keys; the state encoding. -/
structure StandardRegistryWitness (N K E Msg Key Req Dsc : Type) where
  request : Msg → Option (Registry.Request N K E)
  allow : AcceptancePolicy E Msg
  providerRole : Provider.Role E Msg
  descriptionOf : Msg → Option Dsc
  protocol : Call.Protocol Msg Key Req (Resolution E)
  resolve : Req → Option (N × Nat)
  resolveRequest : N → Nat → Req
  resolveAccepts : Call.AcceptancePolicy E Msg Req
  management : Msg → Option (StandardRegistry.Management E)
  notice : Msg → Option StandardRegistry.Notice
  migration : Msg → Option (StandardRegistry.Migration E E)
  fwd : (Endpoint E → Prop) → Endpoint E → N → Prop
  migAllow : (Endpoint E → Prop) → Endpoint E → Prop
  callMessage : Key → Req → Msg
  replyMessage : Key → Call.Outcome (Resolution E) → Msg
  adminAnswer : Endpoint E → Msg
  offerMessage : E → Endpoint E → Msg
  consentMessage : E → Endpoint E → Msg
  movedMessage : E → Endpoint E → Msg
  okMsg : Msg → List (Endpoint E) → Msg
  refusalMsg : Msg → Msg
  listProtocol : Call.Protocol Msg Key (N → Option Dsc → Bool) (List (N × Option Dsc))
  listAccepts : Call.AcceptancePolicy E Msg (N → Option Dsc → Bool)
  listReplyMessage : Key → List (N × Option Dsc) → Msg
  membersProtocol : Call.Protocol Msg Key Unit (List (Endpoint E))
  membersReplyMessage : Key → List (Endpoint E) → Msg
  key : Nat → Key
  enc : StandardRegistryState N E Msg Key Dsc → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (StandardRegistryState N E Msg Key Dsc)

namespace StandardRegistryWitness

variable (W : StandardRegistryWitness N K E Msg Key Req Dsc)

/-- The standard registry the witness implements: its relations read from the decoded state. -/
def registry : StandardRegistry N K E Msg Key Req where
  core :=
    { request := W.request
      entry := fun d n => (W.decode d).bind (fun x => entryOf n x.table)
      reserved := fun d p => ∃ x, W.decode d = some x ∧ p ∈ x.reserved
      allow := W.allow
      provider := W.providerRole }
  protocol := W.protocol
  resolve := W.resolve
  resolveAccepts := W.resolveAccepts
  management := W.management
  notice := W.notice
  migration := W.migration
  admin d e := ∃ x, W.decode d = some x ∧ e ∈ x.admin
  members d e := ∃ x, W.decode d = some x ∧ e ∈ x.members
  forward d κ' := (W.decode d).bind (fun x => (findKey κ' x.forwards).map (fun t => (t.1, t.2.1)))
  offered d μ := (W.decode d).bind (fun x => findKey μ x.offered)
  consented d μ := (W.decode d).bind (fun x => findKey μ x.consented)
  registryMember d e := ∃ x, W.decode d = some x ∧ e ∈ x.registryMembers
  pendingFrom d e := ∃ x κ n k, W.decode d = some x ∧ x.pending = some (.resolve e κ n k)
  described d n := ∃ x δ, W.decode d = some x ∧ (n, δ) ∈ x.descriptions
  fwd Λ := W.fwd Λ.owned
  migAllow Λ := W.migAllow Λ.owned
  ρE := ⟨fun d => (W.decode d).bind (·.env), fun _ => True,
    fun d p => ∃ n x, W.decode d = some x ∧ entryOf n x.table = some p,
    fun d p => ∃ x, W.decode d = some x ∧ p ∈ x.reserved⟩

/-- The service requests to act on, read through `p` as the single message `μ` on the view
    `Λ`: Core's register (answered after its intake), unregister and lookup, accepted by `Allow`
    (management through an admin end); a listing accepted by the listing acceptance; a `members`
    call through an admin end; a `leave` notice; Core's Create through an admin end, accepted by
    `Allow`. -/
def SlotFillService (Λ : LocalView E C) (x : StandardRegistryState N E Msg Key Dsc) (p : Endpoint E) (μ : Msg)
    (w : RegistryWork N E Msg Key Dsc) : Prop :=
  (∃ n f, W.request μ = some (.register n f) ∧ p ∈ x.admin ∧ W.allow Λ p μ ∧ entryOf n x.table = none ∧
    w = .registered p μ) ∨
  (∃ n, W.request μ = some (.unregister n) ∧ p ∈ x.admin ∧ W.allow Λ p μ ∧ w = .unregister p μ n) ∨
  (∃ n, W.request μ = some (.lookup n) ∧ W.allow Λ p μ ∧ w = .lookup p μ n) ∨
  (∃ κ φ, W.listProtocol.call μ = some (κ, φ) ∧ W.listAccepts Λ p φ ∧ w = .list p κ φ) ∨
  (∃ κ, W.membersProtocol.call μ = some (κ, ()) ∧ p ∈ x.admin ∧ w = .members p κ) ∨
  (W.notice μ = some .leave ∧ w = .leave p) ∨
  (∃ n k i, W.request μ = some (.create n k) ∧ p ∈ x.admin ∧ W.allow Λ p μ ∧ w = .create p μ n i)

/-- A request to act on, read through `p` as the single message `μ` on the view `Λ`. -/
def SlotFill (Λ : LocalView E C) (x : StandardRegistryState N E Msg Key Dsc) (p : Endpoint E) (μ : Msg)
    (w : RegistryWork N E Msg Key Dsc) : Prop :=
  (∃ κ q n k, W.protocol.call μ = some (κ, q) ∧ W.resolve q = some (n, k) ∧ W.resolveAccepts Λ p q ∧
    w = .resolve p κ n k) ∨
  (∃ κ' out t, x.env = some (.endpoint p) ∧ W.protocol.reply μ = some (κ', out) ∧ findKey κ' x.forwards = some t ∧
    w = .answer κ' out) ∨
  (W.management μ = some .grantAdmin ∧ p ∈ x.admin ∧ w = .grant p) ∨
  (W.notice μ = some .member ∧ w = .member p) ∨
  (∃ i e, W.migration μ = some (.moved i e) ∧ findKey i x.consented = some (e, p) ∧ Λ.owned e ∧ w = .attach e) ∨
  W.SlotFillService Λ x p μ w

/-- The handlers: a single message read through `p` is ignored, or taken in: a register through
    an admin end (to be answered in this commit, if no request is pending), a request to act on
    in this commit (if none is pending), an admin `migrateOut`, an offer or a consent received. -/
def Handler (Λ : LocalView E C) (x : StandardRegistryState N E Msg Key Dsc) (e : InputEvent E C Empty)
    (x' : StandardRegistryState N E Msg Key Dsc) : Prop :=
  ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = { x with reads := x.reads + 1 } ∨
     (∃ n f δ, W.request μ = some (.register n f) ∧ W.descriptionOf μ = some δ ∧ p ∈ x.admin ∧
       entryOf n x.table = none ∧ Λ.owned f ∧ f ∉ x.reserved ∧ W.allow Λ p μ ∧
       ∃ pn, (pn = x.pending ∨ (x.pending = none ∧ pn = some (.registered p μ))) ∧
       x' = { x with table := (n, f) :: x.table, descriptions := (n, δ) :: x.descriptions, regs := (n, μ, 2 * x.reads) :: x.regs, reads := x.reads + 1, pending := pn }) ∨
     (x.pending = none ∧ ∃ w, W.SlotFill Λ x p μ w ∧ x' = { x with pending := some (w.stamp (2 * x.reads)), reads := x.reads + 1 }) ∨
     (∃ e', W.management μ = some (.migrateOut e') ∧ p ∈ x.admin ∧
       x' = { x with migrateRequests := e' :: x.migrateRequests, reads := x.reads + 1 }) ∨
     (∃ i e', W.migration μ = some (.offer i e') ∧
       x' = { x with offersReceived := (i, e', p) :: x.offersReceived, reads := x.reads + 1 }) ∨
     (∃ i e', W.migration μ = some (.consent i e') ∧
       x' = { x with consentsReceived := (i, e', p) :: x.consentsReceived, reads := x.reads + 1 }))

/-- The transitions of resolution, administration, member records and migration offers and
    consents; each ends with no pending request. -/
def BaseTransition (Λ : LocalView E C) (x : StandardRegistryState N E Msg Key Dsc) (o : List (LocalStep E C))
    (x' : StandardRegistryState N E Msg Key Dsc) : Prop :=
  -- drop the pending request, or nothing to do
  (o = [] ∧ x' = { x with pending := none, reads := 0 }) ∨
  -- resolve: a fresh local binding
  (∃ ρ κ n k e f σ, x.pending = some (.resolve ρ κ n k) ∧ entryOf n x.table = some e ∧ (⟨f, σ⟩ : Endpoint E) ∉ x.members ∧
    (∀ n', entryOf n' x.table ≠ some ⟨f, σ⟩) ∧ (⟨f, σ⟩ : Endpoint E) ∉ x.reserved ∧
    x' = { x with pending := none, reads := 0 } ∧
    o = .duplicate e f σ :: .transfer ⟨f, σ⟩ ρ :: ToolWitness.replySteps (W.enc x') ρ (W.replyMessage κ (.ok (.bound ⟨f, σ⟩)))) ∨
  -- resolve: not found
  (∃ ρ κ n k, x.pending = some (.resolve ρ κ n k) ∧ entryOf n x.table = none ∧ x' = { x with pending := none, reads := 0 } ∧
    o = ToolWitness.replySteps (W.enc x') ρ (W.replyMessage κ (.ok .notFound))) ∨
  -- resolve: refused
  (∃ ρ κ n k, x.pending = some (.resolve ρ κ n k) ∧ x' = { x with pending := none, reads := 0 } ∧
    o = ToolWitness.replySteps (W.enc x') ρ (W.replyMessage κ (.ok .refused))) ∨
  -- resolve: forward through the environment end
  (∃ ρ κ n k d, x.pending = some (.resolve ρ κ n (k + 1)) ∧ entryOf n x.table = none ∧ x.env = some (.endpoint d) ∧
    Λ.owned d ∧ W.fwd Λ.owned ρ n ∧
    x' = { x with pending := none, reads := 0, forwards := (W.key x.nextKey, (ρ, κ, n)) :: x.forwards, nextKey := x.nextKey + 1 } ∧
    o = ToolWitness.replySteps (W.enc x') d (W.callMessage (W.key x.nextKey) (W.resolveRequest n k))) ∨
  -- upstream answer: a binding passed on
  (∃ κ' g ρ κ n, x.pending = some (.answer κ' (.ok (.bound g))) ∧ findKey κ' x.forwards = some (ρ, κ, n) ∧
    g ∉ x.members ∧ (∀ n', entryOf n' x.table ≠ some g) ∧ g ∉ x.reserved ∧
    x' = { x with pending := none, reads := 0, forwards := x.forwards.filter (fun t => t.1 ≠ κ') } ∧
    o = .transfer g ρ :: ToolWitness.replySteps (W.enc x') ρ (W.replyMessage κ (.ok (.bound g)))) ∨
  -- upstream answer: not found passed on
  (∃ κ' ρ κ n, x.pending = some (.answer κ' (.ok .notFound)) ∧ findKey κ' x.forwards = some (ρ, κ, n) ∧
    entryOf n x.table = none ∧ x' = { x with pending := none, reads := 0, forwards := x.forwards.filter (fun t => t.1 ≠ κ') } ∧
    o = ToolWitness.replySteps (W.enc x') ρ (W.replyMessage κ (.ok .notFound))) ∨
  -- upstream answer: refused
  (∃ κ' out ρ κ n, x.pending = some (.answer κ' out) ∧ findKey κ' x.forwards = some (ρ, κ, n) ∧
    x' = { x with pending := none, reads := 0, forwards := x.forwards.filter (fun t => t.1 ≠ κ') } ∧
    o = ToolWitness.replySteps (W.enc x') ρ (W.replyMessage κ (.ok .refused))) ∨
  -- grantAdmin
  (∃ ρ f σ, x.pending = some (.grant ρ) ∧ x' = { x with pending := none, reads := 0, admin := ⟨f, σ⟩ :: x.admin } ∧
    o = .duplicate ρ f σ :: ToolWitness.replySteps (W.enc x') ρ (W.adminAnswer ⟨f, σ.flip⟩)) ∨
  -- member notice
  (∃ p, x.pending = some (.member p) ∧ o = [] ∧ x' = { x with pending := none, reads := 0, members := p :: x.members }) ∨
  -- Attach
  (∃ e, x.pending = some (.attach e) ∧ o = [] ∧ x' = { x with pending := none, reads := 0, members := e :: x.members }) ∨
  -- offer
  (∃ e q i σ, x.pending = none ∧ e ∈ x.migrateRequests ∧ e ∈ x.members ∧ e ∉ x.registryMembers ∧ W.migAllow Λ.owned q ∧
    findKey i x.offered = none ∧ x' = { x with offered := (i, (e, q)) :: x.offered, reads := 0 } ∧
    o = .duplicate q i σ :: ToolWitness.replySteps (W.enc x') q (W.offerMessage i e)) ∨
  -- consent
  (∃ i e qb, x.pending = none ∧ (i, e, qb) ∈ x.offersReceived ∧ W.migAllow Λ.owned qb ∧
    x' = { x with consented := (i, (e, qb)) :: x.consented, reads := 0 } ∧
    o = ToolWitness.replySteps (W.enc x') qb (W.consentMessage i e))

/-- The entries of `table` without every name whose entry is `e` (all its bindings). -/
def dropAliases (e : Endpoint E) (table : List (N × Endpoint E)) : List (N × Endpoint E) :=
  table.filter (fun t => decide (entryOf t.1 table ≠ some e))

/-- A listing for the filter `φ`: every name of the table with its description, if it matches. -/
def listing (φ : N → Option Dsc → Bool) (x : StandardRegistryState N E Msg Key Dsc) : List (N × Option Dsc) :=
  (x.table.map (fun t => (t.1, findKey t.1 x.descriptions))).filter (fun t => φ t.1 t.2)

/-- Core's Create (the Generic Registry) of a request `m` read through the admin end `ρ`: `n ∉ dom D`, a spawn
    end not reserved, initial data `v` that the provider part's `Prov` admits with no grant and
    no handover, under environment clause: a self environment or the creator's environment
    (`CreationEnvironment`); the entry `(n, ⟨e, σ⟩)` with the request's description and its registration
    record, then `ok`. The steps are the Generic Registry's Create fragment (`GenericRegistry.createSteps`).
    -/
def CreateTransition (Λ : LocalView E C) (x : StandardRegistryState N E Msg Key Dsc) (o : List (LocalStep E C))
    (x' : StandardRegistryState N E Msg Key Dsc) : Prop :=
  ∃ ρ m n j κ v e σ δ, x.pending = some (.create ρ m n j) ∧ W.request m = some (.create n κ) ∧
    W.descriptionOf m = some δ ∧ entryOf n x.table = none ∧ (⟨e, σ⟩ : Endpoint E) ∉ x.reserved ∧
    W.providerRole.prov { Λ with data := W.enc x + v } none m v [] ∧
    CreationEnvironment W.registry.ρE v ⟨e, σ.flip⟩ [] none ∧
    x' = { x with pending := none, reads := 0, table := (n, ⟨e, σ⟩) :: x.table, descriptions := (n, δ) :: x.descriptions, regs := (n, m, j) :: x.regs } ∧
    o = .compute (W.enc x + v) :: .spawn v e σ :: ToolWitness.replySteps (W.enc x') ρ (W.okMsg m [])

/-- The service transitions; each ends with no pending request:
    * answer a register taken in at intake, `ok`, if its entry is in the table;
    * unregister: remove the entry of `n` and its description, `ok`;
    * lookup: a fresh binding (a dup across the entry, the new end moved over `ρ`), `ok` with it;
    * refuse an unregister, a lookup or a Create;
    * a listing of the table, a `members` answer with the member records;
    * `leave`: remove the member record (m2);
    * Detach + Transfer: for a consent read for an offer of a member end with no admin end and no
      outstanding forward of its own, remove its aliases with their descriptions and its record,
      write `moved` and transfer the end;
    * Create (`CreateTransition`). -/
def ServiceTransition (Λ : LocalView E C) (x : StandardRegistryState N E Msg Key Dsc) (o : List (LocalStep E C))
    (x' : StandardRegistryState N E Msg Key Dsc) : Prop :=
  (∃ ρ m n f, x.pending = some (.registered ρ m) ∧ W.request m = some (.register n f) ∧ entryOf n x.table = some f ∧
    Λ.owned f ∧ f ∉ x.reserved ∧ x' = { x with pending := none, reads := 0 } ∧
    o = ToolWitness.replySteps (W.enc x') ρ (W.okMsg m [])) ∨
  (∃ ρ m n, x.pending = some (.unregister ρ m n) ∧
    x' = { x with pending := none, reads := 0, table := unbind n x.table, descriptions := x.descriptions.filter (fun t => t.1 ≠ n) } ∧
    o = ToolWitness.replySteps (W.enc x') ρ (W.okMsg m [])) ∨
  (∃ ρ m n e f σ, x.pending = some (.lookup ρ m n) ∧ entryOf n x.table = some e ∧ (⟨f, σ⟩ : Endpoint E) ∉ x.members ∧
    (∀ n', entryOf n' x.table ≠ some ⟨f, σ⟩) ∧ (⟨f, σ⟩ : Endpoint E) ∉ x.reserved ∧
    x' = { x with pending := none, reads := 0 } ∧
    o = .duplicate e f σ :: .transfer ⟨f, σ⟩ ρ :: ToolWitness.replySteps (W.enc x') ρ (W.okMsg m [⟨f, σ⟩])) ∨
  (∃ ρ m, (∃ n, x.pending = some (.unregister ρ m n) ∨ x.pending = some (.lookup ρ m n) ∨
      ∃ i, x.pending = some (.create ρ m n i)) ∧
    x' = { x with pending := none, reads := 0 } ∧ o = ToolWitness.replySteps (W.enc x') ρ (W.refusalMsg m)) ∨
  (∃ ρ κ φ, x.pending = some (.list ρ κ φ) ∧ x' = { x with pending := none, reads := 0 } ∧
    o = ToolWitness.replySteps (W.enc x') ρ (W.listReplyMessage κ (listing φ x))) ∨
  (∃ ρ κ, x.pending = some (.members ρ κ) ∧ x' = { x with pending := none, reads := 0 } ∧
    o = ToolWitness.replySteps (W.enc x') ρ (W.membersReplyMessage κ x.members)) ∨
  (∃ p, x.pending = some (.leave p) ∧ o = [] ∧
    x' = { x with pending := none, reads := 0, members := x.members.filter (fun m => m ≠ p) }) ∨
  (∃ i e q, x.pending = none ∧ (i, e, q) ∈ x.consentsReceived ∧ findKey i x.offered = some (e, q) ∧ e ∈ x.members ∧
    e ∉ x.admin ∧ (∀ t ∈ x.forwards, t.2.1 ≠ e) ∧ e ∉ x.reserved ∧
    x' = { x with members := x.members.filter (fun m => m ≠ e), reads := 0, table := dropAliases e x.table, descriptions := x.descriptions.filter (fun t => decide (entryOf t.1 x.table ≠ some e)) } ∧
    o = ToolWitness.replySteps (W.enc x') q (W.movedMessage i e) ++ [.transfer e q]) ∨
  W.CreateTransition Λ x o x'

/-- The transitions; each ends with no pending request. -/
def Transition (Λ : LocalView E C) (x : StandardRegistryState N E Msg Key Dsc) (o : List (LocalStep E C))
    (x' : StandardRegistryState N E Msg Key Dsc) : Prop :=
  W.BaseTransition Λ x o x' ∨ W.ServiceTransition Λ x o x'

/-- The standard registry(the Standard Program Model) for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := StandardRegistryState N E Msg Key Dsc
  Control := Unit
  control _ := ()
  Input := Empty
  dec := W.decode
  enc := W.enc
  Init x := x.forwards = [] ∧ x.pending = none ∧ x.migrateRequests = [] ∧ x.offersReceived = [] ∧
    x.consentsReceived = [] ∧ x.reads = 0 ∧ x.regs = []
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H := W.Handler
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

/-- A local execution ends with no pending request: if its last step is a Compute of data that
    decode, the decoded state has none. -/
def Cleared (w : List (LocalStep E C)) : Prop :=
  ∀ d, w.getLast? = some (.compute d) → ∀ x, W.decode d = some x → x.pending = none ∧ x.reads = 0

/-- The program of the standard registry type: the Standard Program Model translation, restricted to local
    executions that end with no pending request. -/
def registryProgram (I : Instance E C) (τ : I.T) (Λ : LocalView E C) (w : List (LocalStep E C)) : Prop :=
  (W.program I τ).Translation Λ w ∧ W.Cleared w

end StandardRegistryWitness

/-! ## Intake and commit shape -/

namespace StandardRegistryWitness

variable {W : StandardRegistryWitness N K E Msg Key Req Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- The step at index `i` of `w` reads the single message `μ` through `p`. -/
def ReadAt (w : List (LocalStep E C)) (i : Nat) (p : Endpoint E) (μ : Msg) : Prop :=
  i < w.length ∧ ∃ u, w[i]? = some (LocalStep.read p u (MessageMultiset.single μ))

theorem ReadAt.shift2 {w : List (LocalStep E C)} {i : Nat} {p : Endpoint E} {μ : Msg} (a b : LocalStep E C)
    (h : ReadAt w i p μ) : ReadAt (a :: b :: w) (i + 2) p μ :=
  ⟨by have := h.1; simp only [List.length_cons]; omega, h.2⟩

/-- `SlotFill` reads only the fields the intake keeps. -/
theorem slotFill_congr {Λ : LocalView E C} {x x1 : StandardRegistryState N E Msg Key Dsc} {p : Endpoint E} {μ : Msg}
    {w : RegistryWork N E Msg Key Dsc} (he : x1.env = x.env) (hf : x1.forwards = x.forwards) (ha : x1.admin = x.admin)
    (hc : x1.consented = x.consented) (htab : ∀ n e, entryOf n x.table = some e → entryOf n x1.table = some e)
    (h : W.SlotFill Λ x1 p μ w) : W.SlotFill Λ x p μ w := by
  unfold SlotFill at h ⊢
  rcases h with h | h | h | h | h | h
  · exact .inl h
  · rw [he, hf] at h; exact .inr (.inl h)
  · rw [ha] at h; exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · rw [hc] at h; exact .inr (.inr (.inr (.inr (.inl h))))
  · refine .inr (.inr (.inr (.inr (.inr ?_))))
    rcases h with ⟨n, f, hq, ha', hal, hn, hw⟩ | ⟨n, hq, ha', hal, hw⟩ | h | h | ⟨κ, hq, ha', hw⟩ | h |
      ⟨n, k, i, hq, ha', hal, hw⟩
    · refine .inl ⟨n, f, hq, ha ▸ ha', hal, ?_, hw⟩
      cases h0 : entryOf n x.table with
      | none => rfl
      | some e => rw [htab n e h0] at hn; cases hn
    · exact .inr (.inl ⟨n, hq, ha ▸ ha', hal, hw⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨κ, hq, ha ▸ ha', hw⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨n, k, i, hq, ha ▸ ha', hal, hw⟩)))))

/-- A Create to act on: read through its admin end, a Create of `n`, accepted by `Allow`. -/
theorem slotFill_create {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p ρ : Endpoint E}
    {μ m : Msg} {n : N} {i : Nat} (h : W.SlotFill Λ x p μ (.create ρ m n i)) :
    p = ρ ∧ μ = m ∧ ∃ k, W.request μ = some (.create n k) ∧ p ∈ x.admin ∧ W.allow Λ p μ := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩ | ⟨_, _, -, -, -, he⟩ |
    ⟨_, _, -, -, -, -, he⟩ | ⟨_, -, -, -, he⟩ | ⟨_, -, -, he⟩ | ⟨_, _, -, -, he⟩ | ⟨_, -, -, he⟩ | ⟨-, he⟩ |
    ⟨n0, k, i0, hq, ha, hal, he⟩
  all_goals first
    | (cases he; done)
    | (cases he; exact ⟨rfl, rfl, k, hq, ha, hal⟩)

/-- A request to act on is one with any read index. -/
theorem slotFill_stamp {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p : Endpoint E} {μ : Msg}
    {w : RegistryWork N E Msg Key Dsc} (h : W.SlotFill Λ x p μ w) (j : Nat) : W.SlotFill Λ x p μ (w.stamp j) := by
  cases w
  case create ρ m n i =>
    obtain ⟨rfl, rfl, k, hq, ha, hal⟩ := slotFill_create h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨n, k, j, hq, ha, hal, rfl⟩))))))))))
  all_goals exact h

/-- What an intake of the witness does: reads and computes only, reaching its last view with the
    same endpoints; the fields the intake keeps; the table only gains names; at most one request
    to act on, read in the intake (when none was pending); and the migration requests, offers
    and consents it records, each read in the intake. -/
structure IntakeFacts (W : StandardRegistryWitness N K E Msg Key Req Dsc) (Λ : LocalView E C)
    (x : StandardRegistryState N E Msg Key Dsc) (wi : List (LocalStep E C)) (Λk : LocalView E C)
    (xk : StandardRegistryState N E Msg Key Dsc) : Prop where
  view : viewAfterSteps Λ wi = some Λk
  steps : ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d
  owned : Λk.owned = Λ.owned
  reserved : xk.reserved = x.reserved
  env : xk.env = x.env
  admin : xk.admin = x.admin
  members : xk.members = x.members
  registryMembers : xk.registryMembers = x.registryMembers
  forwards : xk.forwards = x.forwards
  nextKey : xk.nextKey = x.nextKey
  offered : xk.offered = x.offered
  consented : xk.consented = x.consented
  table : ∀ n e, entryOf n x.table = some e → entryOf n xk.table = some e
  pending : xk.pending = x.pending ∨ (x.pending = none ∧ ∃ (w : RegistryWork N E Msg Key Dsc) (i : Nat) (p : Endpoint E) (μ : Msg) (Λr : LocalView E C), ReadAt wi i p μ ∧
    viewAfterSteps Λ (wi.take i) = some Λr ∧ Λr.owned = Λ.owned ∧ W.SlotFill Λr x p μ w ∧ xk.pending = some w)
  migrateRequests : ∃ new, xk.migrateRequests = new ++ x.migrateRequests ∧ ∀ e ∈ new, ∃ (i : Nat), ∃ p μ,
    ReadAt wi i p μ ∧ W.management μ = some (.migrateOut e) ∧ p ∈ x.admin
  offersReceived : ∃ new, xk.offersReceived = new ++ x.offersReceived ∧ ∀ t ∈ new, ∃ (i : Nat), ∃ μ,
    ReadAt wi i t.2.2 μ ∧ W.migration μ = some (.offer t.1 t.2.1)
  consentsReceived : ∃ new, xk.consentsReceived = new ++ x.consentsReceived ∧ ∀ t ∈ new, ∃ (i : Nat), ∃ μ,
    ReadAt wi i t.2.2 μ ∧ W.migration μ = some (.consent t.1 t.2.1)
  newEntries : ∀ n e, entryOf n xk.table = some e → entryOf n x.table = some e ∨ (Λ.owned e ∧ e ∉ x.reserved)
  regs : ∃ new, xk.regs = new ++ x.regs ∧
    (∀ n e, entryOf n xk.table = some e → entryOf n x.table = some e ∨ ∃ t ∈ new, t.1 = n) ∧
    ∀ t ∈ new, 2 * x.reads ≤ t.2.2 ∧ ∃ p f Λr,
    ReadAt wi (t.2.2 - 2 * x.reads) p t.2.1 ∧ viewAfterSteps Λ (wi.take (t.2.2 - 2 * x.reads)) = some Λr ∧
    W.allow Λr p t.2.1 ∧ W.request t.2.1 = some (.register t.1 f) ∧ entryOf t.1 xk.table = some f ∧
    Λ.owned f ∧ f ∉ x.reserved
  created : x.pending = none → ∀ ρ m n j, xk.pending = some (.create ρ m n j) → 2 * x.reads ≤ j ∧ ∃ Λr,
    ReadAt wi (j - 2 * x.reads) ρ m ∧ viewAfterSteps Λ (wi.take (j - 2 * x.reads)) = some Λr ∧
    W.SlotFill Λr x ρ m (.create ρ m n j)

theorem facts_nil (Λ : LocalView E C) (x : StandardRegistryState N E Msg Key Dsc) : W.IntakeFacts Λ x [] Λ x where
  view := rfl
  steps _ h := absurd h List.not_mem_nil
  owned := rfl
  reserved := rfl
  env := rfl
  admin := rfl
  members := rfl
  registryMembers := rfl
  forwards := rfl
  nextKey := rfl
  offered := rfl
  consented := rfl
  table _ _ h := h
  pending := .inl rfl
  migrateRequests := ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
  offersReceived := ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
  consentsReceived := ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
  newEntries _ _ h := .inl h
  regs := ⟨[], rfl, fun _ _ h => .inl h, fun _ h => absurd h List.not_mem_nil⟩
  created h0 _ _ _ _ hp := by rw [h0] at hp; cases hp

/-- A handler step before the rest of an intake: the read of `μ` through `p` and the Compute of
    the new state `x1`, composed with the facts of the rest. -/
theorem facts_cons {Λ Λk : LocalView E C} {x x1 xk : StandardRegistryState N E Msg Key Dsc} {p : Endpoint E} {u : C}
    {μ : Msg} {w : List (LocalStep E C)}
    (F : W.IntakeFacts { Λ with data := W.enc x1, incoming := setAt Λ.incoming p u } x1 w Λk xk)
    (hh : W.Handler Λ x (.channel p (MessageMultiset.single μ)) x1) :
    W.IntakeFacts Λ x (.read p u (MessageMultiset.single μ) :: .compute (W.enc x1) :: w) Λk xk := by
  obtain ⟨p', μ', he, hc⟩ := hh
  injection he with hp hm
  subst hp
  have hμ : μ' = μ := by
    have h1 : 0 < MessageMultiset.count μ (MessageMultiset.single μ') := by
      rw [← hm, count_single_self]; exact Nat.one_pos
    exact (count_single_pos h1).symm
  subst hμ
  -- the fields every handler keeps
  have keep : x1.reserved = x.reserved ∧ x1.env = x.env ∧ x1.admin = x.admin ∧ x1.members = x.members ∧
      x1.registryMembers = x.registryMembers ∧ x1.forwards = x.forwards ∧ x1.nextKey = x.nextKey ∧
      x1.offered = x.offered ∧ x1.consented = x.consented := by
    rcases hc with rfl | ⟨_, _, _, -, -, -, -, -, -, -, _, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ |
      ⟨_, _, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨kr, ke, ka, km, kg, kf, kn, ko, kc⟩ := keep
  have hst : ∀ s ∈ (LocalStep.read p u (MessageMultiset.single μ') :: LocalStep.compute (W.enc x1) :: w),
      (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inl ⟨_, _, _, rfl⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inr ⟨_, rfl⟩
    · exact F.steps s hs
  have htake : ∀ i, viewAfterSteps Λ ((LocalStep.read p u (MessageMultiset.single μ') :: LocalStep.compute (W.enc x1) :: w).take (i + 2)) =
      viewAfterSteps { Λ with data := W.enc x1, incoming := setAt Λ.incoming p u } (w.take i) := fun i => rfl
  -- the table
  have htab : ∀ n e, entryOf n x.table = some e → entryOf n x1.table = some e := by
    intro n e h
    rcases hc with rfl | ⟨n', f, _, -, -, -, hn, -, -, -, _, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ |
      ⟨_, _, -, rfl⟩
    · exact h
    · show entryOf n ((n', f) :: x.table) = some e
      have hne : n' ≠ n := fun h' => by rw [h'] at hn; rw [hn] at h; cases h
      rw [entryOf_cons_ne _ _ hne]; exact h
    all_goals exact h
  refine ⟨F.view, hst, F.owned, F.reserved.trans kr, F.env.trans ke, F.admin.trans ka, F.members.trans km,
    F.registryMembers.trans kg, F.forwards.trans kf, F.nextKey.trans kn, F.offered.trans ko, F.consented.trans kc,
    fun n e h => F.table n e (htab n e h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the pending request
    have hpend : x1.pending = x.pending ∨ (x.pending = none ∧ ∃ w0, W.SlotFill Λ x p μ' w0 ∧ x1.pending = some w0) := by
      rcases hc with rfl | ⟨n0, f0, _, hq0, -, ha0, hn0, -, -, hal0, pn, hpn, rfl⟩ | ⟨hn, w0, hs, rfl⟩ | ⟨_, -, -, rfl⟩ |
        ⟨_, _, -, rfl⟩ | ⟨_, _, -, rfl⟩
      · exact .inl rfl
      · rcases hpn with rfl | ⟨hn, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨hn, _, .inr (.inr (.inr (.inr (.inr (.inl ⟨n0, f0, hq0, ha0, hal0, hn0, rfl⟩))))), rfl⟩
      · exact .inr ⟨hn, _, slotFill_stamp hs _, rfl⟩
      all_goals exact .inl rfl
    rcases hpend with h1 | ⟨hn, w0, hs, h1⟩
    · rcases F.pending with h2 | ⟨hn', w0, i, p0, μ0, Λr, hr, hv, ho, hs, h2⟩
      · exact .inl (h2.trans h1)
      · refine .inr ⟨h1 ▸ hn', w0, i + 2, p0, μ0, Λr, hr.shift2 _ _, by rw [htake]; exact hv, ho,
          slotFill_congr ke kf ka kc htab hs, h2⟩
    · rcases F.pending with h2 | ⟨hn', -⟩
      · exact .inr ⟨hn, w0, 0, p, μ', Λ, ⟨by simp, u, rfl⟩, rfl, rfl, hs, h2.trans h1⟩
      · rw [h1] at hn'; cases hn'
  · obtain ⟨new, hxk, hnew⟩ := F.migrateRequests
    have hshift : ∀ e ∈ new, ∃ (i : Nat), ∃ p0 μ0, ReadAt (LocalStep.read p u (MessageMultiset.single μ') ::
        LocalStep.compute (W.enc x1) :: w) i p0 μ0 ∧ W.management μ0 = some (.migrateOut e) ∧ p0 ∈ x.admin := by
      intro e he
      obtain ⟨i, p0, μ0, hr, hm, ha⟩ := hnew e he
      exact ⟨i + 2, p0, μ0, hr.shift2 _ _, hm, ka ▸ ha⟩
    rcases hc with rfl | ⟨_, _, _, -, -, -, -, -, -, -, _, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨e', hm, ha, rfl⟩ | ⟨_, _, -, rfl⟩ |
      ⟨_, _, -, rfl⟩
    · exact ⟨new, hxk, hshift⟩
    · exact ⟨new, hxk, hshift⟩
    · exact ⟨new, hxk, hshift⟩
    · refine ⟨new ++ [e'], by rw [hxk]; simp, fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact hshift e he
      · rw [List.mem_singleton.1 he]
        exact ⟨0, p, μ', ⟨by simp, u, rfl⟩, hm, ha⟩
    · exact ⟨new, hxk, hshift⟩
    · exact ⟨new, hxk, hshift⟩
  · obtain ⟨new, hxk, hnew⟩ := F.offersReceived
    have hshift : ∀ t ∈ new, ∃ (i : Nat), ∃ μ0, ReadAt (LocalStep.read p u (MessageMultiset.single μ') ::
        LocalStep.compute (W.enc x1) :: w) i t.2.2 μ0 ∧ W.migration μ0 = some (.offer t.1 t.2.1) := by
      intro t ht
      obtain ⟨i, μ0, hr, hm⟩ := hnew t ht
      exact ⟨i + 2, μ0, hr.shift2 _ _, hm⟩
    rcases hc with rfl | ⟨_, _, _, -, -, -, -, -, -, -, _, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨i0, e', hm, rfl⟩ |
      ⟨_, _, -, rfl⟩
    · exact ⟨new, hxk, hshift⟩
    · exact ⟨new, hxk, hshift⟩
    · exact ⟨new, hxk, hshift⟩
    · exact ⟨new, hxk, hshift⟩
    · refine ⟨new ++ [(i0, e', p)], by rw [hxk]; simp, fun t ht => ?_⟩
      rcases List.mem_append.1 ht with ht | ht
      · exact hshift t ht
      · rw [List.mem_singleton.1 ht]
        exact ⟨0, μ', ⟨by simp, u, rfl⟩, hm⟩
    · exact ⟨new, hxk, hshift⟩
  · obtain ⟨new, hxk, hnew⟩ := F.consentsReceived
    have hshift : ∀ t ∈ new, ∃ (i : Nat), ∃ μ0, ReadAt (LocalStep.read p u (MessageMultiset.single μ') ::
        LocalStep.compute (W.enc x1) :: w) i t.2.2 μ0 ∧ W.migration μ0 = some (.consent t.1 t.2.1) := by
      intro t ht
      obtain ⟨i, μ0, hr, hm⟩ := hnew t ht
      exact ⟨i + 2, μ0, hr.shift2 _ _, hm⟩
    rcases hc with rfl | ⟨_, _, _, -, -, -, -, -, -, -, _, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ |
      ⟨i0, e', hm, rfl⟩
    · exact ⟨new, hxk, hshift⟩
    · exact ⟨new, hxk, hshift⟩
    · exact ⟨new, hxk, hshift⟩
    · exact ⟨new, hxk, hshift⟩
    · exact ⟨new, hxk, hshift⟩
    · refine ⟨new ++ [(i0, e', p)], by rw [hxk]; simp, fun t ht => ?_⟩
      rcases List.mem_append.1 ht with ht | ht
      · exact hshift t ht
      · rw [List.mem_singleton.1 ht]
        exact ⟨0, μ', ⟨by simp, u, rfl⟩, hm⟩
  · -- new entries
    intro n e he
    rcases F.newEntries n e he with he | ⟨ho, hr⟩
    · rcases hc with rfl | ⟨n', f, _, -, -, -, hn, hof, hfr, -, _, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ |
        ⟨_, _, -, rfl⟩
      · exact .inl he
      · by_cases hnn : n' = n
        · subst hnn; rw [entryOf_cons_self] at he; injection he with he; subst he; exact .inr ⟨hof, hfr⟩
        · rw [entryOf_cons_ne _ _ hnn] at he; exact .inl he
      all_goals exact .inl he
    · exact .inr ⟨ho, fun h => hr (by rw [kr]; exact h)⟩
  · -- registrations
    have hreads : x1.reads = x.reads + 1 := by
      rcases hc with rfl | ⟨_, _, _, -, -, -, -, -, -, -, _, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ |
        ⟨_, _, -, rfl⟩ <;> rfl
    obtain ⟨new, hxk, hcov, hnew⟩ := F.regs
    have hshift : ∀ t ∈ new, 2 * x.reads ≤ t.2.2 ∧ ∃ p0 f Λr,
        ReadAt (LocalStep.read p u (MessageMultiset.single μ') :: LocalStep.compute (W.enc x1) :: w)
          (t.2.2 - 2 * x.reads) p0 t.2.1 ∧
        viewAfterSteps Λ ((LocalStep.read p u (MessageMultiset.single μ') :: LocalStep.compute (W.enc x1) :: w).take
          (t.2.2 - 2 * x.reads)) = some Λr ∧
        W.allow Λr p0 t.2.1 ∧ W.request t.2.1 = some (.register t.1 f) ∧ entryOf t.1 xk.table = some f ∧
        Λ.owned f ∧ f ∉ x.reserved := by
      intro t ht
      obtain ⟨hle, p0, f, Λr, hr, hv, ha, hq, he, ho, hres⟩ := hnew t ht
      rw [hreads] at hle hr hv
      have hidx : t.2.2 - 2 * x.reads = (t.2.2 - 2 * (x.reads + 1)) + 2 := by omega
      refine ⟨by omega, p0, f, Λr, ?_, ?_, ha, hq, he, ho, fun h => hres (by rw [kr]; exact h)⟩
      · rw [hidx]; exact hr.shift2 _ _
      · rw [hidx, htake]; exact hv
    rcases hc with rfl | ⟨n0, f0, _, hq0, -, -, hn0, ho0, hr0, ha0, _, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨_, -, -, rfl⟩ |
      ⟨_, _, -, rfl⟩ | ⟨_, _, -, rfl⟩
    · exact ⟨new, hxk, hcov, hshift⟩
    · refine ⟨new ++ [(n0, μ', 2 * x.reads)], by rw [hxk]; simp, fun n e he => ?_, fun t ht => ?_⟩
      · rcases hcov n e he with he | ⟨t, ht, htn⟩
        · by_cases hnn : n0 = n
          · subst hnn; exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
          · rw [entryOf_cons_ne _ _ hnn] at he; exact .inl he
        · exact .inr ⟨t, List.mem_append_left _ ht, htn⟩
      rcases List.mem_append.1 ht with ht | ht
      · exact hshift t ht
      · rw [List.mem_singleton.1 ht]
        refine ⟨Nat.le_refl _, p, f0, Λ, ⟨by simp, u, by simp⟩, by simp [viewAfterSteps], ha0, hq0,
          F.table n0 f0 (entryOf_cons_self _ _ _), ho0, hr0⟩
    all_goals exact ⟨new, hxk, hcov, hshift⟩
  · -- the read of a Create
    intro h0 ρ m n j hxk
    have hreads : x1.reads = x.reads + 1 := by
      rcases hc with rfl | ⟨_, _, _, -, -, -, -, -, -, -, _, -, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ |
        ⟨_, _, -, rfl⟩ <;> rfl
    have hx1 : x1.pending = none ∨ (∃ w0, W.SlotFill Λ x p μ' w0 ∧ x1.pending = some (w0.stamp (2 * x.reads))) ∨
        ∃ m0, x1.pending = some (.registered p m0) := by
      rcases hc with rfl | ⟨_, _, _, -, -, -, -, -, -, -, pn, hpn, rfl⟩ | ⟨-, w0, hs, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ |
        ⟨_, _, -, rfl⟩
      · exact .inl h0
      · rcases hpn with rfl | ⟨-, rfl⟩
        · exact .inl h0
        · exact .inr (.inr ⟨_, rfl⟩)
      · exact .inr (.inl ⟨w0, hs, rfl⟩)
      all_goals exact .inl h0
    have hkeep : x1.pending ≠ none → xk.pending = x1.pending := fun hne => by
      rcases F.pending with h2 | ⟨h2, -⟩
      · exact h2
      · exact absurd h2 hne
    rcases hx1 with h1 | ⟨w0, hs, h1⟩ | ⟨m0, h1⟩
    · obtain ⟨hle, Λr, hr, hv, hs⟩ := F.created h1 ρ m n j hxk
      rw [hreads] at hle hr hv
      have hidx : j - 2 * x.reads = (j - 2 * (x.reads + 1)) + 2 := by omega
      refine ⟨by omega, Λr, ?_, ?_, slotFill_congr ke kf ka kc htab hs⟩
      · rw [hidx]; exact hr.shift2 _ _
      · rw [hidx, htake]; exact hv
    · rw [hkeep (by rw [h1]; simp), h1] at hxk
      cases w0
      case create ρ0 m0 n0 i0 =>
        simp only [RegistryWork.stamp, Option.some.injEq, RegistryWork.create.injEq] at hxk
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hxk
        obtain ⟨rfl, rfl, -⟩ := slotFill_create hs
        refine ⟨Nat.le_refl _, Λ, ?_, ?_, slotFill_stamp hs _⟩
        · rw [Nat.sub_self]; exact ⟨by simp, u, rfl⟩
        · rw [Nat.sub_self]; rfl
      all_goals simp [RegistryWork.stamp] at hxk
    · rw [hkeep (by rw [h1]; simp), h1] at hxk
      cases hxk

/-- The facts of every intake of the witness. -/
theorem intake_facts {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : StandardRegistryState N E Msg Key Dsc} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi Λk xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi Λk xk) ?_ ?_ ?_ hi
  · intro Λ x
    exact facts_nil Λ x
  · intro Λ x x1 p u m w Λk xk evs ha hh _ ih
    obtain ⟨p', μ, he⟩ := ha
    injection he with hp hm
    subst hp hm
    exact facts_cons ih hh
  · intro _ _ _ i
    exact i.elim

end StandardRegistryWitness

/-! ## Transitions and the shape of a commit -/

namespace StandardRegistryWitness

variable {W : StandardRegistryWitness N K E Msg Key Req Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- No transition of the witness ends the executor or reads. -/
theorem transition_steps {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') : LocalStep.terminate ∉ o ∧ ∀ p u v, LocalStep.read p u v ∉ o := by
  rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
  all_goals first
    | exact ⟨List.not_mem_nil, fun _ _ _ h => List.not_mem_nil h⟩
    | exact ⟨by simp [ToolWitness.replySteps], fun _ _ _ h => by simp [ToolWitness.replySteps] at h⟩

/-- What every transition keeps: no pending request at its end, and the fields only intake or no
    step changes. -/
theorem transition_keeps {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') : x'.pending = none ∧
      x'.reserved = x.reserved ∧ x'.env = x.env ∧ x'.registryMembers = x.registryMembers ∧
      x'.migrateRequests = x.migrateRequests ∧ x'.offersReceived = x.offersReceived ∧
      x'.consentsReceived = x.consentsReceived := by
  rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact ⟨hp, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `entryOf` after removing the bindings of the names a predicate rejects. -/
theorem entryOf_filter_name (P : N → Bool) (n : N) :
    ∀ l : List (N × Endpoint E), entryOf n (l.filter (fun t => P t.1)) = if P n = true then entryOf n l else none
  | [] => by simp [entryOf]
  | (a, q) :: l => by
    have ih := entryOf_filter_name P n l
    by_cases han : a = n
    · subst han
      cases hP : P a
      · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte]; rw [ih, hP]; rfl
      · simp only [List.filter_cons, hP, ↓reduceIte, entryOf]
    · cases hP : P a
      · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte]; rw [ih]
        simp only [entryOf, han, ↓reduceIte]
      · simp only [List.filter_cons, hP, ↓reduceIte, entryOf, han]; exact ih

theorem entryOf_dropAliases {e : Endpoint E} {table : List (N × Endpoint E)} {n : N} {r : Endpoint E}
    (h : entryOf n (dropAliases e table) = some r) : entryOf n table = some r ∧ r ≠ e := by
  unfold dropAliases at h
  rw [entryOf_filter_name (fun a => decide (entryOf a table ≠ some e))] at h
  by_cases hn : entryOf n table = some e
  · simp [hn] at h
  · simp only [ne_eq, hn, not_false_eq_true, decide_true, ↓reduceIte] at h
    exact ⟨h, fun hr => hn (hr ▸ h)⟩

/-- A transition only removes entries, except a Create, which adds the entry of its name for the
    endpoint it spawns. -/
theorem transition_table {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') {n : N} {r : Endpoint E} (h : entryOf n x'.table = some r) :
    entryOf n x.table = some r ∨ ∃ ρ m j κ v e σ, x.pending = some (.create ρ m n j) ∧
      W.request m = some (.create n κ) ∧ entryOf n x.table = none ∧ r = ⟨e, σ⟩ ∧ r ∉ x.reserved ∧
      W.providerRole.prov { Λ with data := W.enc x + v } none m v [] ∧
      CreationEnvironment W.registry.ρE v ⟨e, σ.flip⟩ [] none ∧ x'.regs = (n, m, j) :: x.regs ∧
      o = .compute (W.enc x + v) :: .spawn v e σ :: ToolWitness.replySteps (W.enc x') ρ (W.okMsg m []) := by
  rcases T with T | ⟨_, _, _, _, -, -, -, -, -, rfl, -⟩ | ⟨_, _, n0, -, rfl, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, rfl, -⟩ |
    ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, _, -, -, -, -, -, -, -, rfl, -⟩ |
    ⟨ρ, m, n0, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩
  · rcases T with ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ |
      ⟨_, _, _, _, _, -, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, _, -, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, rfl, -⟩ |
      ⟨_, _, _, _, _, -, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ | ⟨_, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ |
      ⟨_, _, _, _, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, _, -, -, -, rfl, -⟩ <;> exact .inl h
  all_goals first
    | exact .inl h
    | exact .inl (entryOf_unbind_of _ h)
    | exact .inl (entryOf_dropAliases h).1
    | skip
  by_cases hnn : n0 = n
  · subst hnn
    change entryOf n0 ((n0, _) :: _) = _ at h
    rw [entryOf_cons_self] at h; injection h with h; subst h
    exact .inr ⟨ρ, m, j, κ, v, e, σ, hp, hq, hn, rfl, hr, hprov, henv, rfl, rfl⟩
  · change entryOf n ((n0, _) :: _) = _ at h
    rw [entryOf_cons_ne _ _ hnn] at h; exact .inl h

/-- Every non-empty commit of the registry program: an intake from the decoded state, then one
    transition, then the final Compute of a state with no pending request. -/
theorem commit_shape (hget : ∀ x, W.decode (W.enc x) = some x) {Λ : LocalView E C} {w : List (LocalStep E C)}
    (hB : W.registryProgram I τ Λ w) (hne : w ≠ []) :
    ∃ x0 wi Λk xk o x', W.decode Λ.data = some x0 ∧ W.IntakeFacts Λ x0 wi Λk xk ∧ W.Transition Λk xk o x' ∧
      w = wi ++ o ++ [.compute (W.enc x')] ∧ ∃ r, LocalExecution I.ℓ Λ w r := by
  obtain ⟨⟨x0, hx0, ⟨h0, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩, hcl⟩ := hB
  · exact absurd h0 hne
  have F := intake_facts hi
  have hf' : f = [.compute (W.enc x')] := by
    rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', ho⟩
    · rfl
    · rcases ht with ⟨rfl, -, -⟩ | ht
      · simp at ho
      · exact absurd (ho ▸ List.mem_append_right o' (List.mem_singleton_self _)) (transition_steps ht).1
  subst hf'
  obtain ⟨hpend, hreads⟩ := hcl _ (by rw [hw]; simp) x' (hget x')
  refine ⟨x0, wi, Λk, xk, o, x', hx0, F, ?_, hw, r, hl⟩
  rcases ht with ⟨rfl, rfl, -⟩ | ht
  · refine .inl (.inl ⟨rfl, ?_⟩)
    cases x'
    simp only at hpend hreads
    subst hpend hreads
    rfl
  · exact ht

/-- The view after a non-empty commit of the witness holds the new state. -/
theorem final_data {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {x' : StandardRegistryState N E Msg Key Dsc}
    (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) : Λ'.data = W.enc x' := by
  rw [CEM.localExecution_data hl, lpriv_append_compute]

/-- The witness's commits do not end the executor. -/
theorem commit_not_terminate {Λ Λk : LocalView E C} {wi o : List (LocalStep E C)}
    {x0 xk x' : StandardRegistryState N E Msg Key Dsc} (F : W.IntakeFacts Λ x0 wi Λk xk) (T : W.Transition Λk xk o x')
    {r : Option (LocalView E C)} (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) r) :
    ∃ Λ', r = some Λ' := by
  cases r with
  | some Λ' => exact ⟨Λ', rfl⟩
  | none =>
    exfalso
    have hterm := localExecutionPath_none_terminate hl.2
    rcases List.mem_append.1 hterm with hterm | hterm
    · rcases List.mem_append.1 hterm with hterm | hterm
      · rcases F.steps _ hterm with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
      · exact (transition_steps T).1 hterm
    · simp at hterm

/-- Every non-empty commit of a history of the registry program, with its final view. -/
theorem step_facts (hget : ∀ x, W.decode (W.enc x) = some x) {cm : CommittedExecution E C}
    (hB : W.registryProgram I τ cm.view cm.steps) (hne : cm.steps ≠ []) :
    ∃ x0 wi Λk xk o x' Λ', W.decode cm.view.data = some x0 ∧ W.IntakeFacts cm.view x0 wi Λk xk ∧
      W.Transition Λk xk o x' ∧ cm.steps = wi ++ o ++ [.compute (W.enc x')] ∧ commitFinalView cm = some Λ' ∧
      W.decode Λ'.data = some x' ∧ LocalExecution I.ℓ cm.view cm.steps (some Λ') := by
  obtain ⟨x0, wi, Λk, xk, o, x', hx0, F, T, hw, r, hl⟩ := commit_shape hget hB hne
  obtain ⟨Λ', rfl⟩ := commit_not_terminate F T (hw ▸ hl)
  have hv : commitFinalView cm = some Λ' := by
    simp only [commitFinalView]; exact localExecutionPath_viewAfterSteps hl.2
  refine ⟨x0, wi, Λk, xk, o, x', Λ', hx0, F, T, hw, hv, ?_, hl⟩
  rw [final_data (hw ▸ hl)]; exact hget x'

end StandardRegistryWitness

/-! ## What the transitions write -/

namespace StandardRegistryWitness

variable {W : StandardRegistryWitness N K E Msg Key Req Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- The writes of the service transitions through `p`: Core's ok-answers to a register, an
    unregister and a lookup, with the facts of their transitions; a refusal; a listing; a
    `members` answer; Core's ok-answer to a Create, with its transition. -/
def ServiceWrite (W : StandardRegistryWitness N K E Msg Key Req Dsc) (Λ : LocalView E C)
    (x x' : StandardRegistryState N E Msg Key Dsc) (o : List (LocalStep E C)) (p : Endpoint E) (μ : Msg) : Prop :=
  (∃ m n f, x.pending = some (.registered p m) ∧ W.request m = some (.register n f) ∧ entryOf n x.table = some f ∧
    Λ.owned f ∧ f ∉ x.reserved ∧ x' = { x with pending := none, reads := 0 } ∧ μ = W.okMsg m []) ∨
  (∃ m n, x.pending = some (.unregister p m n) ∧ x'.table = unbind n x.table ∧ μ = W.okMsg m []) ∨
  (∃ m n e f σ, x.pending = some (.lookup p m n) ∧ entryOf n x.table = some e ∧ x' = { x with pending := none, reads := 0 } ∧
    μ = W.okMsg m [⟨f, σ⟩] ∧ LocalStep.duplicate e f σ ∈ o ∧ LocalStep.transfer ⟨f, σ⟩ p ∈ o) ∨
  (∃ m, μ = W.refusalMsg m) ∨
  (∃ κ φ, x.pending = some (.list p κ φ) ∧ x' = { x with pending := none, reads := 0 } ∧
    μ = W.listReplyMessage κ (listing φ x)) ∨
  (∃ κ, x.pending = some (.members p κ) ∧ x' = { x with pending := none, reads := 0 } ∧
    μ = W.membersReplyMessage κ x.members) ∨
  (∃ m, μ = W.okMsg m [] ∧ ∃ n j, x.pending = some (.create p m n j) ∧ W.CreateTransition Λ x o x')

/-- Every write of a transition is one message, of one of the transitions' kinds, with the facts
    of that transition. -/
theorem transition_write {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') {p : Endpoint E} {d v : C} (hw : LocalStep.write p d v ∈ o) :
    ∃ μ, v = MessageMultiset.single μ ∧
      ((∃ κ n k e f σ, x.pending = some (.resolve p κ n k) ∧ entryOf n x.table = some e ∧
          x' = { x with pending := none, reads := 0 } ∧ μ = W.replyMessage κ (.ok (.bound ⟨f, σ⟩)) ∧
          LocalStep.duplicate e f σ ∈ o ∧ LocalStep.transfer ⟨f, σ⟩ p ∈ o) ∨
       (∃ κ n k, x.pending = some (.resolve p κ n k) ∧ entryOf n x.table = none ∧ x' = { x with pending := none, reads := 0 } ∧
          μ = W.replyMessage κ (.ok .notFound)) ∨
       (∃ κ n k, x.pending = some (.resolve p κ n k) ∧ x' = { x with pending := none, reads := 0 } ∧
          μ = W.replyMessage κ (.ok .refused)) ∨
       (∃ ρ κ n k, x.pending = some (.resolve ρ κ n (k + 1)) ∧ entryOf n x.table = none ∧ x.env = some (.endpoint p) ∧
          Λ.owned p ∧ W.fwd Λ.owned ρ n ∧
          x' = { x with pending := none, reads := 0, forwards := (W.key x.nextKey, (ρ, κ, n)) :: x.forwards, nextKey := x.nextKey + 1 } ∧
          μ = W.callMessage (W.key x.nextKey) (W.resolveRequest n k) ∧ o = ToolWitness.replySteps (W.enc x') p μ) ∨
       (∃ κ' g κ n, x.pending = some (.answer κ' (.ok (.bound g))) ∧ findKey κ' x.forwards = some (p, κ, n) ∧
          x' = { x with pending := none, reads := 0, forwards := x.forwards.filter (fun t => t.1 ≠ κ') } ∧
          μ = W.replyMessage κ (.ok (.bound g)) ∧ LocalStep.transfer g p ∈ o) ∨
       (∃ κ' κ n, x.pending = some (.answer κ' (.ok .notFound)) ∧ findKey κ' x.forwards = some (p, κ, n) ∧
          entryOf n x.table = none ∧ x' = { x with pending := none, reads := 0, forwards := x.forwards.filter (fun t => t.1 ≠ κ') } ∧
          μ = W.replyMessage κ (.ok .notFound)) ∨
       (∃ κ' out κ n, x.pending = some (.answer κ' out) ∧ findKey κ' x.forwards = some (p, κ, n) ∧
          x' = { x with pending := none, reads := 0, forwards := x.forwards.filter (fun t => t.1 ≠ κ') } ∧
          μ = W.replyMessage κ (.ok .refused)) ∨
       (∃ e, μ = W.adminAnswer e) ∨
       (∃ e i σ, x.pending = none ∧ e ∈ x.migrateRequests ∧ e ∈ x.members ∧ e ∉ x.registryMembers ∧ W.migAllow Λ.owned p ∧
          findKey i x.offered = none ∧ x' = { x with offered := (i, (e, p)) :: x.offered, reads := 0 } ∧
          μ = W.offerMessage i e ∧ LocalStep.duplicate p i σ ∈ o) ∨
       (∃ i e, x.pending = none ∧ (i, e, p) ∈ x.offersReceived ∧ W.migAllow Λ.owned p ∧
          x' = { x with consented := (i, (e, p)) :: x.consented, reads := 0 } ∧ μ = W.consentMessage i e) ∨
       (∃ i e, x.pending = none ∧ (i, e, p) ∈ x.consentsReceived ∧ findKey i x.offered = some (e, p) ∧
          μ = W.movedMessage i e ∧ LocalStep.transfer e p ∈ o) ∨
       W.ServiceWrite Λ x x' o p μ) := by
  rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
  · exact absurd hw List.not_mem_nil
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inl ⟨κ, n, k, e, f, σ, hp, he, rfl, rfl, by simp, by simp⟩⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inl ⟨κ, n, k, hp, he, rfl, rfl⟩)⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inl ⟨κ, n, k, hp, rfl, rfl⟩))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inl ⟨ρ, κ, n, k, hp, he, hen, hd, hf, rfl, rfl, rfl⟩)))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inl ⟨κ', g, κ, n, hp, hfk, rfl, rfl, by simp⟩))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inl ⟨κ', κ, n, hp, hfk, he, rfl, rfl⟩)))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨κ', out, κ, n, hp, hfk, rfl, rfl⟩))))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))⟩
  · exact absurd hw List.not_mem_nil
  · exact absurd hw List.not_mem_nil
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨e, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl,
      rfl, by simp⟩))))))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, e, hp, hor, hma, rfl, rfl⟩)))))))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, reduceCtorEq,
      false_or, LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩)))))))))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, reduceCtorEq,
      false_or, LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, n, hp, rfl, rfl⟩))))))))))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, reduceCtorEq,
      false_or, LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, n, e, f, σ, hp, he, rfl, rfl, by simp, by simp⟩)))))))))))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, reduceCtorEq,
      false_or, LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, rfl⟩))))))))))))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, reduceCtorEq,
      false_or, LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨κ, φ, hp, rfl, rfl⟩)))))))))))))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, reduceCtorEq,
      false_or, LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨κ, hp, rfl, rfl⟩))))))))))))))))⟩
  · exact absurd hw List.not_mem_nil
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, reduceCtorEq,
      false_or, LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, e, hp, hcr, hoff, rfl,
      by simp⟩))))))))))⟩
  · simp only [ToolWitness.replySteps, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, reduceCtorEq,
      false_or, LocalStep.write.injEq] at hw
    obtain ⟨rfl, -, rfl⟩ := hw
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr ⟨m, rfl, n, j, hp, _, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩))))))))))))))))⟩

end StandardRegistryWitness

/-! ## Field lemmas -/

namespace StandardRegistryWitness

variable {W : StandardRegistryWitness N K E Msg Key Req Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- The messages the witness writes decode as what they are, and as nothing else; forward keys
    from distinct counter values are distinct. -/
structure Messages (W : StandardRegistryWitness N K E Msg Key Req Dsc) : Prop where
  reply_reply : ∀ κ out, W.protocol.reply (W.replyMessage κ out) = some (κ, out)
  call_call : ∀ κ q, W.protocol.call (W.callMessage κ q) = some (κ, q)
  resolve_request : ∀ n k, W.resolve (W.resolveRequest n k) = some (n, k)
  migration_offer : ∀ i e, W.migration (W.offerMessage i e) = some (.offer i e)
  migration_consent : ∀ i e, W.migration (W.consentMessage i e) = some (.consent i e)
  migration_moved : ∀ i e, W.migration (W.movedMessage i e) = some (.moved i e)
  reply_call : ∀ κ q, W.protocol.reply (W.callMessage κ q) = none
  reply_admin : ∀ e, W.protocol.reply (W.adminAnswer e) = none
  reply_offer : ∀ i e, W.protocol.reply (W.offerMessage i e) = none
  reply_consent : ∀ i e, W.protocol.reply (W.consentMessage i e) = none
  reply_moved : ∀ i e, W.protocol.reply (W.movedMessage i e) = none
  call_reply : ∀ κ out, W.protocol.call (W.replyMessage κ out) = none
  call_admin : ∀ e, W.protocol.call (W.adminAnswer e) = none
  call_offer : ∀ i e, W.protocol.call (W.offerMessage i e) = none
  call_consent : ∀ i e, W.protocol.call (W.consentMessage i e) = none
  call_moved : ∀ i e, W.protocol.call (W.movedMessage i e) = none
  migration_reply : ∀ κ out, W.migration (W.replyMessage κ out) = none
  migration_call : ∀ κ q, W.migration (W.callMessage κ q) = none
  migration_admin : ∀ e, W.migration (W.adminAnswer e) = none
  reply_ok : ∀ m Ns, W.protocol.reply (W.okMsg m Ns) = none
  reply_refusal : ∀ m, W.protocol.reply (W.refusalMsg m) = none
  reply_list : ∀ κ L, W.protocol.reply (W.listReplyMessage κ L) = none
  reply_members : ∀ κ L, W.protocol.reply (W.membersReplyMessage κ L) = none
  call_ok : ∀ m Ns, W.protocol.call (W.okMsg m Ns) = none
  call_refusal : ∀ m, W.protocol.call (W.refusalMsg m) = none
  call_list : ∀ κ L, W.protocol.call (W.listReplyMessage κ L) = none
  call_members : ∀ κ L, W.protocol.call (W.membersReplyMessage κ L) = none
  migration_ok : ∀ m Ns, W.migration (W.okMsg m Ns) = none
  migration_refusal : ∀ m, W.migration (W.refusalMsg m) = none
  migration_list : ∀ κ L, W.migration (W.listReplyMessage κ L) = none
  migration_members : ∀ κ L, W.migration (W.membersReplyMessage κ L) = none
  key_injective : Function.Injective W.key

/-- The messages of the service writes. -/
theorem serviceWrite_message {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)}
    {p : Endpoint E} {μ : Msg} (h : W.ServiceWrite Λ x x' o p μ) :
    (∃ m Ns, μ = W.okMsg m Ns) ∨ (∃ m, μ = W.refusalMsg m) ∨ (∃ κ L, μ = W.listReplyMessage κ L) ∨
      (∃ κ L, μ = W.membersReplyMessage κ L) := by
  rcases h with ⟨m, _, _, -, -, -, -, -, -, rfl⟩ | ⟨m, _, -, -, rfl⟩ | ⟨m, _, _, _, _, -, -, -, rfl, -, -⟩ | ⟨m, rfl⟩ |
    ⟨κ, _, -, -, rfl⟩ | ⟨κ, -, -, rfl⟩ | ⟨m, rfl, -⟩
  · exact .inl ⟨m, _, rfl⟩
  · exact .inl ⟨m, _, rfl⟩
  · exact .inl ⟨m, _, rfl⟩
  · exact .inr (.inl ⟨m, rfl⟩)
  · exact .inr (.inr (.inl ⟨κ, _, rfl⟩))
  · exact .inr (.inr (.inr ⟨κ, _, rfl⟩))
  · exact .inl ⟨m, _, rfl⟩

theorem Messages.service_reply (hM : W.Messages) {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc}
    {o : List (LocalStep E C)} {p : Endpoint E} {μ : Msg} (h : W.ServiceWrite Λ x x' o p μ) : W.protocol.reply μ = none := by
  rcases serviceWrite_message h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact hM.reply_ok _ _
  · exact hM.reply_refusal _
  · exact hM.reply_list _ _
  · exact hM.reply_members _ _

theorem Messages.service_call (hM : W.Messages) {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc}
    {o : List (LocalStep E C)} {p : Endpoint E} {μ : Msg} (h : W.ServiceWrite Λ x x' o p μ) : W.protocol.call μ = none := by
  rcases serviceWrite_message h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact hM.call_ok _ _
  · exact hM.call_refusal _
  · exact hM.call_list _ _
  · exact hM.call_members _ _

theorem Messages.service_migration (hM : W.Messages) {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc}
    {o : List (LocalStep E C)} {p : Endpoint E} {μ : Msg} (h : W.ServiceWrite Λ x x' o p μ) : W.migration μ = none := by
  rcases serviceWrite_message h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact hM.migration_ok _ _
  · exact hM.migration_refusal _
  · exact hM.migration_list _ _
  · exact hM.migration_members _ _

theorem count_single_lt {μ ν : Msg} {c : Nat} (h : c < MessageMultiset.count ν (MessageMultiset.single μ)) :
    ν = μ ∧ c = 0 := by
  have hν := count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le c) h)
  subst hν
  rw [count_single_self] at h
  exact ⟨rfl, by omega⟩

theorem findKey_filter_self {α β : Type} [DecidableEq α] (a : α) :
    ∀ l : List (α × β), findKey a (l.filter (fun t => t.1 ≠ a)) = none
  | [] => rfl
  | (a', b) :: l => by
    by_cases h : a' = a
    · subst h
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact findKey_filter_self a' l
    · simp only [List.filter_cons, ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte]
      rw [findKey_cons_ne _ _ h]; exact findKey_filter_self a l

theorem findKey_filter_ne {α β : Type} [DecidableEq α] {a a' : α} (h : a' ≠ a) :
    ∀ l : List (α × β), findKey a' (l.filter (fun t => t.1 ≠ a)) = findKey a' l
  | [] => rfl
  | (a'', b) :: l => by
    by_cases h1 : a'' = a
    · subst h1
      have : a'' ≠ a' := fun e => h e.symm
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [findKey_filter_ne h l, findKey_cons_ne _ _ this]
    · simp only [List.filter_cons, ne_eq, h1, not_false_eq_true, decide_true, ↓reduceIte]
      by_cases h2 : a'' = a'
      · subst h2; rw [findKey_cons_self, findKey_cons_self]
      · rw [findKey_cons_ne _ _ h2, findKey_cons_ne _ _ h2]; exact findKey_filter_ne h l

/-- The work a service request fills: one of the service kinds. -/
theorem slotFillService_work {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p : Endpoint E} {μ : Msg}
    {w : RegistryWork N E Msg Key Dsc} (h : W.SlotFillService Λ x p μ w) :
    w = .registered p μ ∨ (∃ n, w = .unregister p μ n) ∨ (∃ n, w = .lookup p μ n) ∨ (∃ κ φ, w = .list p κ φ) ∨
      (∃ κ, w = .members p κ) ∨ w = .leave p ∨ ∃ n i, w = .create p μ n i := by
  rcases h with ⟨_, _, -, -, -, -, rfl⟩ | ⟨n, -, -, -, rfl⟩ | ⟨n, -, -, rfl⟩ | ⟨κ, φ, -, -, rfl⟩ | ⟨κ, -, -, rfl⟩ | ⟨-, rfl⟩ |
    ⟨n, _, i, -, -, -, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨n, rfl⟩)
  · exact .inr (.inr (.inl ⟨n, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨κ, φ, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨κ, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨n, i, rfl⟩)))))

theorem slotFill_resolve {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p ρ : Endpoint E} {μ : Msg}
    {κ : Key} {n : N} {k : Nat} (h : W.SlotFill Λ x p μ (.resolve ρ κ n k)) :
    p = ρ ∧ ∃ q, W.protocol.call μ = some (κ, q) ∧ W.resolve q = some (n, k) ∧ W.resolveAccepts Λ p q := by
  rcases h with ⟨κ0, q, n0, k0, hc, hr, ha, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩ | ⟨_, _, -, -, -, he⟩ | hsv
  · simp only [RegistryWork.resolve.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨rfl, q, hc, hr, ha⟩
  all_goals (first | cases he | (rcases slotFillService_work hsv with he | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ | he | ⟨_, _, he⟩ <;> cases he))
  all_goals (rcases slotFillService_work hsv with he | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ | he | ⟨_, _, he⟩ <;> cases he)

theorem slotFill_answer {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p : Endpoint E} {μ : Msg}
    {κ' : Key} {out : Call.Outcome (Resolution E)} (h : W.SlotFill Λ x p μ (.answer κ' out)) :
    x.env = some (.endpoint p) ∧ W.protocol.reply μ = some (κ', out) := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨κ0, out0, t, hen, hr, -, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩ | ⟨_, _, -, -, -, he⟩ | hsv
  · cases he
  · simp only [RegistryWork.answer.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hen, hr⟩
  all_goals (first | cases he | (rcases slotFillService_work hsv with he | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ | he | ⟨_, _, he⟩ <;> cases he))
  all_goals (rcases slotFillService_work hsv with he | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ | he | ⟨_, _, he⟩ <;> cases he)

theorem slotFill_grant {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p ρ : Endpoint E} {μ : Msg}
    (h : W.SlotFill Λ x p μ (.grant ρ)) : p = ρ ∧ W.management μ = some .grantAdmin ∧ p ∈ x.admin := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨hm, ha, he⟩ | ⟨-, he⟩ | ⟨_, _, -, -, -, he⟩ | hsv
  · cases he
  · cases he
  · cases he; exact ⟨rfl, hm, ha⟩
  all_goals (first | cases he | (rcases slotFillService_work hsv with he | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ | he | ⟨_, _, he⟩ <;> cases he))
  all_goals (rcases slotFillService_work hsv with he | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ | he | ⟨_, _, he⟩ <;> cases he)

theorem slotFill_member {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p e : Endpoint E} {μ : Msg}
    (h : W.SlotFill Λ x p μ (.member e)) : p = e ∧ W.notice μ = some .member := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨-, -, he⟩ | ⟨hn, he⟩ | ⟨_, _, -, -, -, he⟩ | hsv
  · cases he
  · cases he
  · cases he
  · cases he; exact ⟨rfl, hn⟩
  · cases he
  all_goals (rcases slotFillService_work hsv with he | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ | he | ⟨_, _, he⟩ <;> cases he)

theorem slotFill_attach {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p e : Endpoint E} {μ : Msg}
    (h : W.SlotFill Λ x p μ (.attach e)) :
    ∃ i, W.migration μ = some (.moved i e) ∧ findKey i x.consented = some (e, p) ∧ Λ.owned e := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩ | ⟨i, e0, hm, hc, ho, he⟩ | hsv
  · cases he
  · cases he
  · cases he
  · cases he
  · cases he; exact ⟨i, hm, hc, ho⟩
  all_goals (rcases slotFillService_work hsv with he | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ | he | ⟨_, _, he⟩ <;> cases he)

theorem slotFill_registered {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p ρ : Endpoint E}
    {μ m : Msg} (h : W.SlotFill Λ x p μ (.registered ρ m)) :
    p = ρ ∧ μ = m ∧ ∃ n f, W.request μ = some (.register n f) ∧ p ∈ x.admin ∧ W.allow Λ p μ ∧ entryOf n x.table = none := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩ | ⟨_, _, -, -, -, he⟩ |
    ⟨n, f, hq, ha, hal, hn, he⟩ | ⟨_, -, -, -, he⟩ | ⟨_, -, -, he⟩ | ⟨_, _, -, -, he⟩ | ⟨_, -, -, he⟩ | ⟨-, he⟩ |
    ⟨_, _, _, -, -, -, he⟩
  all_goals first
    | (cases he; done)
    | (cases he; exact ⟨rfl, rfl, n, f, hq, ha, hal, hn⟩)

theorem slotFill_unregister {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p ρ : Endpoint E}
    {μ m : Msg} {n : N} (h : W.SlotFill Λ x p μ (.unregister ρ m n)) :
    p = ρ ∧ μ = m ∧ W.request μ = some (.unregister n) ∧ p ∈ x.admin ∧ W.allow Λ p μ := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩ | ⟨_, _, -, -, -, he⟩ |
    ⟨_, _, -, -, -, -, he⟩ | ⟨n0, hq, ha, hal, he⟩ | ⟨_, -, -, he⟩ | ⟨_, _, -, -, he⟩ | ⟨_, -, -, he⟩ | ⟨-, he⟩ |
    ⟨_, _, _, -, -, -, he⟩
  all_goals first
    | (cases he; done)
    | (cases he; exact ⟨rfl, rfl, hq, ha, hal⟩)

theorem slotFill_lookup {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p ρ : Endpoint E}
    {μ m : Msg} {n : N} (h : W.SlotFill Λ x p μ (.lookup ρ m n)) :
    p = ρ ∧ μ = m ∧ W.request μ = some (.lookup n) ∧ W.allow Λ p μ := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩ | ⟨_, _, -, -, -, he⟩ |
    ⟨_, _, -, -, -, -, he⟩ | ⟨_, -, -, -, he⟩ | ⟨n0, hq, hal, he⟩ | ⟨_, _, -, -, he⟩ | ⟨_, -, -, he⟩ | ⟨-, he⟩ |
    ⟨_, _, _, -, -, -, he⟩
  all_goals first
    | (cases he; done)
    | (cases he; exact ⟨rfl, rfl, hq, hal⟩)

theorem slotFill_list {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p ρ : Endpoint E}
    {μ : Msg} {κ : Key} {φ : N → Option Dsc → Bool} (h : W.SlotFill Λ x p μ (.list ρ κ φ)) :
    p = ρ ∧ W.listProtocol.call μ = some (κ, φ) ∧ W.listAccepts Λ p φ := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩ | ⟨_, _, -, -, -, he⟩ |
    ⟨_, _, -, -, -, -, he⟩ | ⟨_, -, -, -, he⟩ | ⟨_, -, -, he⟩ | ⟨κ0, φ0, hq, hal, he⟩ | ⟨_, -, -, he⟩ | ⟨-, he⟩ |
    ⟨_, _, _, -, -, -, he⟩
  all_goals first
    | (cases he; done)
    | (cases he; exact ⟨rfl, hq, hal⟩)

theorem slotFill_members {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p ρ : Endpoint E}
    {μ : Msg} {κ : Key} (h : W.SlotFill Λ x p μ (.members ρ κ)) :
    p = ρ ∧ W.membersProtocol.call μ = some (κ, ()) ∧ p ∈ x.admin := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩ | ⟨_, _, -, -, -, he⟩ |
    ⟨_, _, -, -, -, -, he⟩ | ⟨_, -, -, -, he⟩ | ⟨_, -, -, he⟩ | ⟨_, _, -, -, he⟩ | ⟨κ0, hq, ha, he⟩ | ⟨-, he⟩ |
    ⟨_, _, _, -, -, -, he⟩
  all_goals first
    | (cases he; done)
    | (cases he; exact ⟨rfl, hq, ha⟩)

theorem slotFill_leave {Λ : LocalView E C} {x : StandardRegistryState N E Msg Key Dsc} {p e : Endpoint E} {μ : Msg}
    (h : W.SlotFill Λ x p μ (.leave e)) : p = e ∧ W.notice μ = some .leave := by
  rcases h with ⟨_, _, _, _, -, -, -, he⟩ | ⟨_, _, _, -, -, -, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩ | ⟨_, _, -, -, -, he⟩ |
    ⟨_, _, -, -, -, -, he⟩ | ⟨_, -, -, -, he⟩ | ⟨_, -, -, he⟩ | ⟨_, _, -, -, he⟩ | ⟨_, -, -, he⟩ | ⟨hn, he⟩ |
    ⟨_, _, _, -, -, -, he⟩
  all_goals first
    | (cases he; done)
    | (cases he; exact ⟨rfl, hn⟩)

/-! ### What a transition does to each field -/

theorem transition_admin {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') {e : Endpoint E} (h : e ∈ x'.admin) :
    e ∈ x.admin ∨ ∃ ρ f σ, x.pending = some (.grant ρ) ∧ e = ⟨f, σ⟩ ∧ LocalStep.duplicate ρ f σ ∈ o := by
  rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
  all_goals first
    | exact .inl h
    | rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨ρ, f, σ, hp, rfl, by simp⟩
      · exact .inl h

theorem transition_members {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') (e0 : Endpoint E) :
    (e0 ∈ x'.members → e0 ∈ x.members ∨ x.pending = some (.member e0) ∨ (x.pending = some (.attach e0) ∧ o = [])) ∧
    (e0 ∈ x.members → e0 ∉ x'.members → (∃ q, LocalStep.transfer e0 q ∈ o) ∨ x.pending = some (.leave e0)) := by
  rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
  all_goals first
    | exact ⟨fun h => .inl h, fun h h' => absurd h h'⟩
    | skip
  · refine ⟨fun h => ?_, fun h h' => absurd (List.mem_cons_of_mem _ h) h'⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr (.inl hp)
    · exact .inl h
  · refine ⟨fun h => ?_, fun h h' => absurd (List.mem_cons_of_mem _ h) h'⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr (.inr ⟨hp, rfl⟩)
    · exact .inl h
  · refine ⟨fun h => .inl (List.mem_filter.1 h).1, fun h h' => .inr ?_⟩
    have : e0 = p := Decidable.byContradiction fun hne => h' (List.mem_filter.2 ⟨h, by simpa using hne⟩)
    subst this
    exact hp
  · refine ⟨fun h => .inl (List.mem_filter.1 h).1, fun h h' => .inl ?_⟩
    have : e0 = e := Decidable.byContradiction fun hne => h' (List.mem_filter.2 ⟨h, by simpa using hne⟩)
    subst this
    exact ⟨q, by simp⟩

/-- How a transition changes the outstanding forwards: kept; a new key `key(nextKey)` with the
    forward write; or a key removed with a reply written to the requester. -/
theorem transition_forwards {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') :
    (x'.forwards = x.forwards ∧ x'.nextKey = x.nextKey) ∨
    (∃ ρ κ n k d, x.pending = some (.resolve ρ κ n (k + 1)) ∧ entryOf n x.table = none ∧ x.env = some (.endpoint d) ∧
      W.fwd Λ.owned ρ n ∧ x'.forwards = (W.key x.nextKey, (ρ, κ, n)) :: x.forwards ∧ x'.nextKey = x.nextKey + 1 ∧
      LocalStep.write d (W.enc x') (MessageMultiset.single (W.callMessage (W.key x.nextKey) (W.resolveRequest n k))) ∈ o) ∨
    (∃ κ' ρ κ n out, findKey κ' x.forwards = some (ρ, κ, n) ∧ x'.forwards = x.forwards.filter (fun t => t.1 ≠ κ') ∧
      x'.nextKey = x.nextKey ∧
      LocalStep.write ρ (W.enc x') (MessageMultiset.single (W.replyMessage κ out)) ∈ o) := by
  rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
  all_goals first
    | exact .inl ⟨rfl, rfl⟩
    | skip
  · exact .inr (.inl ⟨ρ, κ, n, k, d, hp, he, hen, hf, rfl, rfl, by simp [ToolWitness.replySteps]⟩)
  · exact .inr (.inr ⟨κ', ρ, κ, n, .ok (.bound g), hfk, rfl, rfl, by simp [ToolWitness.replySteps]⟩)
  · exact .inr (.inr ⟨κ', ρ, κ, n, .ok .notFound, hfk, rfl, rfl, by simp [ToolWitness.replySteps]⟩)
  · exact .inr (.inr ⟨κ', ρ, κ, n, .ok .refused, hfk, rfl, rfl, by simp [ToolWitness.replySteps]⟩)

/-- The transfers of a transition: a new end (allocated by a dup in it), an upstream binding,
    neither a member end; or the Detach + Transfer of a member end. -/
theorem transition_transfer {Λ : LocalView E C} {x x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E C)}
    (T : W.Transition Λ x o x') {e q : Endpoint E} (h : LocalStep.transfer e q ∈ o) :
    e ∉ x.members ∨
    ∃ i, x.pending = none ∧ (i, e, q) ∈ x.consentsReceived ∧ findKey i x.offered = some (e, q) ∧ e ∈ x.members ∧
      e ∉ x.admin ∧ (∀ t ∈ x.forwards, t.2.1 ≠ e) ∧ e ∉ x.reserved ∧
      x' = { x with members := x.members.filter (fun m => m ≠ e), reads := 0, table := dropAliases e x.table, descriptions := x.descriptions.filter (fun t => decide (entryOf t.1 x.table ≠ some e)) } ∧
      LocalStep.write q (W.enc x') (MessageMultiset.single (W.movedMessage i e)) ∈ o := by
  rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
  all_goals first
    | exact absurd h List.not_mem_nil
    | (simp [ToolWitness.replySteps] at h; done)
    | skip
  · simp [ToolWitness.replySteps] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl hm
  · simp [ToolWitness.replySteps] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl hgm
  · simp [ToolWitness.replySteps] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl hm
  · simp [ToolWitness.replySteps] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨i, hp, hcr, hoff, hme, had, hfw, her, rfl, by simp [ToolWitness.replySteps]⟩

end StandardRegistryWitness

/-! ## One commit of a history -/

namespace StandardRegistryWitness

variable {W : StandardRegistryWitness N K E Msg Key Req Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

section Commit

variable {cm : CommittedExecution E (MessageMultiset Msg)} {x0 xk x' : StandardRegistryState N E Msg Key Dsc}
  {wi o : List (LocalStep E (MessageMultiset Msg))} {Λk : LocalView E (MessageMultiset Msg)} (F : W.IntakeFacts cm.view x0 wi Λk xk) (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')])
include F hw

theorem commit_step_in_o {j : Nat} {s : LocalStep E C} (hs : cm.steps[j]? = some s)
    (hnot : (∀ p u v, s ≠ LocalStep.read p u v) ∧ ∀ d, s ≠ LocalStep.compute d) : s ∈ o := by
  have hmem : s ∈ cm.steps := List.mem_of_getElem? hs
  rw [hw] at hmem
  rcases List.mem_append.1 hmem with hmem | hmem
  · rcases List.mem_append.1 hmem with hmem | hmem
    · rcases F.steps s hmem with ⟨p, u, v, rfl⟩ | ⟨d, rfl⟩
      · exact absurd rfl (hnot.1 p u v)
      · exact absurd rfl (hnot.2 d)
    · exact hmem
  · simp only [List.mem_singleton] at hmem; subst hmem; exact absurd rfl (hnot.2 _)

theorem commit_write {j : Nat} {p : Endpoint E} {d v : C} (hs : cm.steps[j]? = some (LocalStep.write p d v)) :
    LocalStep.write p d v ∈ o :=
  commit_step_in_o F hw hs ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩

theorem commit_transfer {j : Nat} {e q : Endpoint E} (hs : cm.steps[j]? = some (LocalStep.transfer e q)) :
    LocalStep.transfer e q ∈ o :=
  commit_step_in_o F hw hs ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩

theorem commit_index_of_mem {s : LocalStep E C} (hs : s ∈ o) : ∃ (j : Nat), cm.steps[j]? = some s := by
  have : s ∈ cm.steps := by rw [hw]; exact List.mem_append_left _ (List.mem_append_right _ hs)
  exact List.mem_iff_getElem?.1 this

theorem commit_read {i : Nat} {p : Endpoint E} {μ : Msg} (hr : ReadAt wi i p μ) :
    ∃ u, cm.steps[i]? = some (LocalStep.read p u (MessageMultiset.single μ)) := by
  obtain ⟨hi, u, hu⟩ := hr
  refine ⟨u, ?_⟩
  rw [hw, List.append_assoc, List.getElem?_append_left hi]; exact hu

theorem commit_reads {i : Nat} {p : Endpoint E} {μ : Msg} (hr : ReadAt wi i p μ) : ReadsMessage cm p μ := by
  obtain ⟨u, hu⟩ := commit_read F hw hr
  exact ⟨i, u, _, hu, by rw [count_single_self]; exact Nat.one_pos⟩

theorem commit_take {i : Nat} (hi : i ≤ wi.length) : cm.steps.take i = wi.take i := by
  rw [hw, List.append_assoc, List.take_append_of_le_length hi]

/-- A commit whose transition writes nothing ends with the endpoints of its view. -/
theorem final_owned_nil (ho : o = []) {Λ' : LocalView E C} (hv : commitFinalView cm = some Λ') :
    Λ'.owned = cm.view.owned := by
  subst ho
  simp only [commitFinalView, hw, List.append_nil, viewAfterSteps_append, F.view, Option.bind_some,
    viewAfterSteps, applyLocalStep] at hv
  injection hv with hv
  rw [← hv]; exact F.owned

end Commit

section History

variable {h : List (CommittedExecution E (MessageMultiset Msg))} {k : Nat} {cm : CommittedExecution E (MessageMultiset Msg)}
  {x0 xk x' : StandardRegistryState N E Msg Key Dsc} {wi o : List (LocalStep E (MessageMultiset Msg))}
  {Λk : LocalView E (MessageMultiset Msg)}
  (hk : h[k]? = some cm) (F : W.IntakeFacts cm.view x0 wi Λk xk) (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')])
include hk F hw

/-- A read of the intake as a read occurrence of the history and of the commit. -/
theorem readAt_occurrence {i : Nat} {p : Endpoint E} {μ : Msg} (hr : ReadAt wi i p μ) :
    ReadOccurrence h ⟨(k, i), μ, 0⟩ p ∧ ReadIn cm ⟨(0, i), μ, 0⟩ p ∧ ReadsMessage cm p μ := by
  obtain ⟨u, hu⟩ := commit_read F hw hr
  have hc : 0 < MessageMultiset.count μ (MessageMultiset.single μ) := by rw [count_single_self]; exact Nat.one_pos
  refine ⟨⟨u, _, ?_, hc⟩, ⟨rfl, u, _, hu, hc⟩, commit_reads F hw hr⟩
  simp only [stepAt, hk, Option.bind_some]; exact hu

/-- The request a commit acts on was read in it, when none was pending at its start. -/
theorem pending_read (h0 : x0.pending = none) {w : RegistryWork N E Msg Key Dsc} (hp : xk.pending = some w) :
    ∃ (i : Nat) (p : Endpoint E) (μ : Msg) (Λr : LocalView E C), ReadOccurrence h ⟨(k, i), μ, 0⟩ p ∧
      ReadIn cm ⟨(0, i), μ, 0⟩ p ∧ ReadsMessage cm p μ ∧ viewAt h (k, i) = some Λr ∧
      Λr.owned = cm.view.owned ∧ W.SlotFill Λr x0 p μ w := by
  rcases F.pending with h1 | ⟨-, w0, i, p, μ, Λr, hr, hv, ho, hs, h2⟩
  · rw [h0] at h1; rw [h1] at hp; cases hp
  · rw [hp] at h2; injection h2 with h2; subst h2
    obtain ⟨r1, r2, r3⟩ := readAt_occurrence hk F hw hr
    refine ⟨i, p, μ, Λr, r1, r2, r3, ?_, ho, hs⟩
    simp only [viewAt, hk, Option.bind_some]
    rw [commit_take F hw (Nat.le_of_lt hr.1)]; exact hv

/-- A write occurrence of the commit: one message, of the transition. -/
theorem write_occurrence (T : W.Transition Λk xk o x') {mo : MessageOccurrence Msg} {p : Endpoint E}
    (hwo : WriteOccurrence h mo p) (hmk : mo.step.1 = k) :
    mo.copy = 0 ∧ ∃ d, cm.steps[mo.step.2]? = some (LocalStep.write p d (MessageMultiset.single mo.message)) ∧
      LocalStep.write p d (MessageMultiset.single mo.message) ∈ o := by
  obtain ⟨d, v, hs, hc⟩ := hwo
  simp only [stepAt, hmk, hk, Option.bind_some] at hs
  have hwr := commit_write F hw hs
  obtain ⟨μ, rfl, -⟩ := transition_write T hwr
  obtain ⟨rfl, hc0⟩ := count_single_lt hc
  exact ⟨hc0, d, hs, hwr⟩

end History

end StandardRegistryWitness

/-! ## The history invariant -/

namespace StandardRegistryWitness

variable {W : StandardRegistryWitness N K E Msg Key Req Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

section Forward

variable {cm : CommittedExecution E (MessageMultiset Msg)} {x0 xk x' : StandardRegistryState N E Msg Key Dsc}
  {wi o : List (LocalStep E (MessageMultiset Msg))} {Λk : LocalView E (MessageMultiset Msg)}

/-- A forward written in a commit: the forward transition, its only write, with the key
    `key(nextKey)`. -/
theorem forward_write (hM : W.Messages) (F : W.IntakeFacts cm.view x0 wi Λk xk) (T : W.Transition Λk xk o x')
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) {d : Endpoint E} {mo : MessageOccurrence Msg} {κ' : Key} {n : N}
    {k' : Nat} (hf : W.registry.ForwardWrite cm d mo κ' n k') :
    mo.step = (0, wi.length + 1) ∧ mo.copy = 0 ∧
    cm.steps[wi.length + 1]? = some (LocalStep.write d (W.enc x') (MessageMultiset.single mo.message)) ∧
    κ' = W.key xk.nextKey ∧ entryOf n xk.table = none ∧ xk.env = some (.endpoint d) ∧
    ∃ ρ κ, xk.pending = some (.resolve ρ κ n (k' + 1)) ∧ W.fwd Λk.owned ρ n ∧
      x' = { xk with pending := none, reads := 0, forwards := (W.key xk.nextKey, (ρ, κ, n)) :: xk.forwards, nextKey := xk.nextKey + 1 } := by
  obtain ⟨-, ⟨h0, hwo⟩, q', hc, hr⟩ := hf
  change W.protocol.call mo.message = some (κ', q') at hc
  change W.resolve q' = some (n, k') at hr
  obtain ⟨hcopy, dd, hs, hmem⟩ := write_occurrence (h := [cm]) (k := 0) rfl F hw T hwo h0
  obtain ⟨μ, hv, hcase⟩ := transition_write T hmem
  have hμ : mo.message = μ := count_single_pos (by rw [← hv, count_single_self]; exact Nat.one_pos)
  rw [hμ] at hc
  rcases hcase with ⟨_, _, _, _, _, _, -, -, -, rfl, -, -⟩ | ⟨_, _, _, -, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ |
    ⟨ρ, κ, n0, k0, hp, he, hen, -, hfw, hx', rfl, ho⟩ | ⟨_, _, _, _, -, -, -, rfl, -⟩ | ⟨_, _, _, -, -, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, -, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, -, -, -, -, rfl⟩ |
    ⟨_, _, -, -, -, rfl, -⟩ | hsv
  · rw [hM.call_reply] at hc; cases hc
  · rw [hM.call_reply] at hc; cases hc
  · rw [hM.call_reply] at hc; cases hc
  · rw [hM.call_call] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [hM.resolve_request] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hwi : ∀ p d v, LocalStep.write p d v ∉ wi := fun p d v hm => by
      rcases F.steps _ hm with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
    rw [ho] at hw
    rw [hw] at hs
    obtain ⟨hj, -, -⟩ := UserExecutorWitness.write_index hwi hs
    refine ⟨Prod.ext h0 hj, hcopy, ?_, rfl, he, hen, ρ, κ, hp, hfw, hx'⟩
    rw [hw, hμ]
    simp [ToolWitness.replySteps]
  · rw [hM.call_reply] at hc; cases hc
  · rw [hM.call_reply] at hc; cases hc
  · rw [hM.call_reply] at hc; cases hc
  · rw [hM.call_admin] at hc; cases hc
  · rw [hM.call_offer] at hc; cases hc
  · rw [hM.call_consent] at hc; cases hc
  · rw [hM.call_moved] at hc; cases hc
  · rw [hM.service_call hsv] at hc; cases hc

end Forward

section Invariant

/-- The invariant of the state at the start of commit `k` of a history: no pending request; the
    forward keys come from the counter; every outstanding forward, migration request, offer and
    consent received was read in an earlier commit (with the forward's request accepted); and the
    forwards of the earlier commits used keys below the counter. -/
structure Inv (W : StandardRegistryWitness N K E Msg Key Req Dsc) (h : List (CommittedExecution E (MessageMultiset Msg)))
    (k : Nat) (x : StandardRegistryState N E Msg Key Dsc) : Prop where
  pending : x.pending = none
  keys : ∀ t ∈ x.forwards, ∃ m < x.nextKey, t.1 = W.key m
  forwards : ∀ t ∈ x.forwards, ∃ (ro : MessageOccurrence Msg) (q : Req) (kk : Nat), ReadOccurrence h ro t.2.1 ∧
    W.protocol.call ro.message = some (t.2.2.1, q) ∧ W.resolve q = some (t.2.2.2, kk) ∧ ro.step.1 < k ∧
    ∃ Λ, viewAt h ro.step = some Λ ∧ W.resolveAccepts Λ t.2.1 q
  migrate : ∀ e ∈ x.migrateRequests, ∃ k' < k, ∃ cm' ρ μr, h[k']? = some cm' ∧ W.registry.admin cm'.view.data ρ ∧
    W.management μr = some (.migrateOut e) ∧ ReadsMessage cm' ρ μr
  offers : ∀ t ∈ x.offersReceived, ∃ ro, ReadOccurrence h ro t.2.2 ∧ W.migration ro.message = some (.offer t.1 t.2.1) ∧
    ro.step.1 < k
  consents : ∀ t ∈ x.consentsReceived, ∃ ro, ReadOccurrence h ro t.2.2 ∧
    W.migration ro.message = some (.consent t.1 t.2.1) ∧ ro.step.1 < k
  pastKeys : ∀ i < k, ∀ cmi, h[i]? = some cmi → ∀ d mo κ' n k', W.registry.ForwardWrite cmi d mo κ' n k' →
    ∃ m < x.nextKey, κ' = W.key m

theorem inv_init {h : List (CommittedExecution E (MessageMultiset Msg))} {x : StandardRegistryState N E Msg Key Dsc}
    (hx : (W.program I τ).Init x) : W.Inv h 0 x := by
  obtain ⟨hf, hp, hm, ho, hc⟩ := hx
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ <;>
    first
      | (intro t ht; simp_all)
      | (intro e he; simp_all)

/-- An empty commit has no forward. -/
theorem no_forward_nil {cm : CommittedExecution E (MessageMultiset Msg)} (hne : cm.steps = []) {d : Endpoint E}
    {mo : MessageOccurrence Msg} {κ' : Key} {n : N} {k' : Nat} : ¬ W.registry.ForwardWrite cm d mo κ' n k' := by
  rintro ⟨-, ⟨h0, d', v, hs, -⟩, -⟩
  simp only [stepAt] at hs
  rw [show mo.step = (0, mo.step.2) from Prod.ext h0 rfl] at hs
  simp [hne] at hs

theorem inv_mono {h : List (CommittedExecution E (MessageMultiset Msg))} {k : Nat} {x : StandardRegistryState N E Msg Key Dsc}
    {cm : CommittedExecution E (MessageMultiset Msg)} (hk : h[k]? = some cm) (hne : cm.steps = []) (hI : W.Inv h k x) :
    W.Inv h (k + 1) x := by
  refine ⟨hI.pending, hI.keys, fun t ht => ?_, fun e he => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨ro, q, kk, h1, h2, h3, h4, h5⟩ := hI.forwards t ht
    exact ⟨ro, q, kk, h1, h2, h3, by omega, h5⟩
  · obtain ⟨k', hk', rest⟩ := hI.migrate e he
    exact ⟨k', by omega, rest⟩
  · obtain ⟨ro, h1, h2, h3⟩ := hI.offers t ht
    exact ⟨ro, h1, h2, by omega⟩
  · obtain ⟨ro, h1, h2, h3⟩ := hI.consents t ht
    exact ⟨ro, h1, h2, by omega⟩
  · intro i hi cmi hcmi d mo κ' n k' hf
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hI.pastKeys i hi cmi hcmi d mo κ' n k' hf
    · rw [hk] at hcmi; injection hcmi with hcmi; subst hcmi
      exact absurd hf (no_forward_nil hne)

/-- One non-empty commit keeps the invariant. -/
theorem inv_step (hM : W.Messages) {h : List (CommittedExecution E (MessageMultiset Msg))} {k : Nat}
    {cm : CommittedExecution E (MessageMultiset Msg)} {x0 xk x' : StandardRegistryState N E Msg Key Dsc}
    {wi o : List (LocalStep E (MessageMultiset Msg))} {Λk : LocalView E (MessageMultiset Msg)}
    (hk : h[k]? = some cm) (hx0 : W.decode cm.view.data = some x0) (F : W.IntakeFacts cm.view x0 wi Λk xk)
    (T : W.Transition Λk xk o x') (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) (hI : W.Inv h k x0) :
    W.Inv h (k + 1) x' := by
  obtain ⟨hp', -, -, -, hmr, hor, hcr⟩ := transition_keeps T
  have hnext : x0.nextKey ≤ x'.nextKey := by
    rcases transition_forwards T with ⟨-, hn⟩ | ⟨_, _, _, _, _, -, -, -, -, -, hn, -⟩ | ⟨_, _, _, _, _, -, -, hn, -⟩ <;>
      rw [hn, F.nextKey] <;> omega
  refine ⟨hp', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- keys
    intro t ht
    rcases transition_forwards T with ⟨hf, hn⟩ | ⟨_, _, _, _, _, -, -, -, -, hf, hn, -⟩ | ⟨_, _, _, _, _, -, hf, hn, -⟩
    · rw [hf, F.forwards] at ht; rw [hn, F.nextKey]; exact hI.keys t ht
    · rw [hf] at ht; rw [hn]
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨xk.nextKey, by omega, rfl⟩
      · rw [F.forwards] at ht
        obtain ⟨m, hm, he⟩ := hI.keys t ht
        exact ⟨m, by rw [F.nextKey]; omega, he⟩
    · rw [hf] at ht; rw [hn, F.nextKey]
      rw [F.forwards] at ht
      exact hI.keys t (List.mem_filter.1 ht).1
  · -- forwards grounded
    have old : ∀ t ∈ x0.forwards, ∃ (ro : MessageOccurrence Msg) (q : Req) (kk : Nat), ReadOccurrence h ro t.2.1 ∧
        W.protocol.call ro.message = some (t.2.2.1, q) ∧ W.resolve q = some (t.2.2.2, kk) ∧ ro.step.1 < k + 1 ∧
        ∃ Λ, viewAt h ro.step = some Λ ∧ W.resolveAccepts Λ t.2.1 q := by
      intro t ht
      obtain ⟨ro, q, kk, h1, h2, h3, h4, h5⟩ := hI.forwards t ht
      exact ⟨ro, q, kk, h1, h2, h3, by omega, h5⟩
    intro t ht
    rcases transition_forwards T with ⟨hf, -⟩ | ⟨ρ, κ, n, k0, -, hp, -, -, -, hf, -, -⟩ | ⟨_, _, _, _, _, -, hf, -, -⟩
    · rw [hf, F.forwards] at ht; exact old t ht
    · rw [hf] at ht
      rcases List.mem_cons.1 ht with rfl | ht
      · obtain ⟨i, p, μ, Λr, r1, -, -, hv, -, hs⟩ := pending_read hk F hw hI.pending hp
        obtain ⟨rfl, q, hc, hr, ha⟩ := slotFill_resolve hs
        exact ⟨⟨(k, i), μ, 0⟩, q, k0 + 1, r1, hc, hr, by simp, Λr, hv, ha⟩
      · rw [F.forwards] at ht; exact old t ht
    · rw [hf, F.forwards] at ht; exact old t (List.mem_filter.1 ht).1
  · -- migration requests
    intro e he
    rw [hmr] at he
    obtain ⟨new, hnew, hgr⟩ := F.migrateRequests
    rw [hnew] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨i, p, μ, hr, hm, ha⟩ := hgr e he
      exact ⟨k, by omega, cm, p, μ, hk, ⟨x0, hx0, ha⟩, hm, (readAt_occurrence hk F hw hr).2.2⟩
    · obtain ⟨k', hk', rest⟩ := hI.migrate e he
      exact ⟨k', by omega, rest⟩
  · -- offers received
    intro t ht
    rw [hor] at ht
    obtain ⟨new, hnew, hgr⟩ := F.offersReceived
    rw [hnew] at ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨i, μ, hr, hm⟩ := hgr t ht
      exact ⟨⟨(k, i), μ, 0⟩, (readAt_occurrence hk F hw hr).1, hm, by simp⟩
    · obtain ⟨ro, h1, h2, h3⟩ := hI.offers t ht
      exact ⟨ro, h1, h2, by omega⟩
  · -- consents received
    intro t ht
    rw [hcr] at ht
    obtain ⟨new, hnew, hgr⟩ := F.consentsReceived
    rw [hnew] at ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨i, μ, hr, hm⟩ := hgr t ht
      exact ⟨⟨(k, i), μ, 0⟩, (readAt_occurrence hk F hw hr).1, hm, by simp⟩
    · obtain ⟨ro, h1, h2, h3⟩ := hI.consents t ht
      exact ⟨ro, h1, h2, by omega⟩
  · -- keys of earlier forwards
    intro i hi cmi hcmi d mo κ' n k' hf
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · obtain ⟨m, hm, he⟩ := hI.pastKeys i hi cmi hcmi d mo κ' n k' hf
      exact ⟨m, by omega, he⟩
    · rw [hk] at hcmi; injection hcmi with hcmi; subst hcmi
      obtain ⟨-, -, -, rfl, -, -, ρ, κ, -, -, hx'⟩ := forward_write hM F T hw hf
      refine ⟨xk.nextKey, ?_, rfl⟩
      rw [hx']; exact Nat.lt_succ_self _

end Invariant

section History

variable (hget : ∀ x, W.decode (W.enc x) = some x) (hM : W.Messages) {d0 : MessageMultiset Msg}
  {x00 : StandardRegistryState N E Msg Key Dsc} (h0 : W.decode d0 = some x00) (hinit : (W.program I τ).Init x00)
  {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, W.registryProgram I τ c.view c.steps)
include hget hM h0 hinit hl hB

/-- The invariant at every commit of a linked history from initial data. -/
theorem inv_all : ∀ (k : Nat) (cm : CommittedExecution E (MessageMultiset Msg)), h[k]? = some cm →
    ∃ x, W.decode cm.view.data = some x ∧ W.Inv h k x := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    exact ⟨x00, hd ▸ h0, inv_init hinit⟩
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hI⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      exact ⟨x, hp ▸ hx, inv_mono hc hne hI⟩
    · obtain ⟨x0, wi, Λk, xk, o, x', Λ', hx0, F, T, hw, hv, hx', -⟩ := step_facts hget (hB _ (List.getElem_mem hlt)) hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      exact ⟨x', by rw [← hp]; exact hx', inv_step hM hc hx F T hw hI⟩

/-- Every commit of a linked history: its state satisfies the invariant, and it is empty or an
    intake and a transition. -/
theorem commit_cases {k : Nat} {cm : CommittedExecution E (MessageMultiset Msg)} (hk : h[k]? = some cm) :
    ∃ x0, W.decode cm.view.data = some x0 ∧ W.Inv h k x0 ∧
      ((cm.steps = [] ∧ commitFinalView cm = some cm.view) ∨
       ∃ wi Λk xk o x' Λ', W.IntakeFacts cm.view x0 wi Λk xk ∧ W.Transition Λk xk o x' ∧
         cm.steps = wi ++ o ++ [.compute (W.enc x')] ∧ commitFinalView cm = some Λ' ∧ W.decode Λ'.data = some x' ∧
         W.Inv h (k + 1) x') := by
  obtain ⟨x0, hx0, hI⟩ := inv_all hget hM h0 hinit hl hB k cm hk
  refine ⟨x0, hx0, hI, ?_⟩
  by_cases hne : cm.steps = []
  · exact .inl ⟨hne, by simp [commitFinalView, hne, viewAfterSteps]⟩
  · obtain ⟨x1, wi, Λk, xk, o, x', Λ', hx1, F, T, hw, hv, hx', -⟩ :=
      step_facts hget (hB _ (List.mem_of_getElem? hk)) hne
    rw [hx0] at hx1; injection hx1 with hx1; subst hx1
    exact .inr ⟨wi, Λk, xk, o, x', Λ', F, T, hw, hv, hx', inv_step hM hk hx0 F T hw hI⟩

end History

section Fields

variable {d : MessageMultiset Msg} {x : StandardRegistryState N E Msg Key Dsc} (hx : W.decode d = some x)
include hx

theorem admin_iff (e : Endpoint E) : W.registry.admin d e ↔ e ∈ x.admin :=
  ⟨fun ⟨y, hy, he⟩ => by rw [hx] at hy; injection hy with hy; subst hy; exact he, fun he => ⟨x, hx, he⟩⟩

theorem members_iff (e : Endpoint E) : W.registry.members d e ↔ e ∈ x.members :=
  ⟨fun ⟨y, hy, he⟩ => by rw [hx] at hy; injection hy with hy; subst hy; exact he, fun he => ⟨x, hx, he⟩⟩

theorem registryMember_iff (e : Endpoint E) : W.registry.registryMember d e ↔ e ∈ x.registryMembers :=
  ⟨fun ⟨y, hy, he⟩ => by rw [hx] at hy; injection hy with hy; subst hy; exact he, fun he => ⟨x, hx, he⟩⟩

theorem forward_of (κ' : Key) : W.registry.forward d κ' = (findKey κ' x.forwards).map (fun t => (t.1, t.2.1)) := by
  simp only [registry, hx, Option.bind_some]

theorem offered_of (μ : E) : W.registry.offered d μ = findKey μ x.offered := by
  simp only [registry, hx, Option.bind_some]

theorem consented_of (μ : E) : W.registry.consented d μ = findKey μ x.consented := by
  simp only [registry, hx, Option.bind_some]

theorem entry_of (n : N) : W.registry.core.entry d n = entryOf n x.table := by
  simp only [registry, hx, Option.bind_some]

theorem registryRef_of : W.registry.ρE.registryRef d = x.env := by
  simp only [registry, hx, Option.bind_some]

theorem pendingFrom_iff (e : Endpoint E) :
    W.registry.pendingFrom d e ↔ ∃ κ n k, x.pending = some (.resolve e κ n k) := by
  constructor
  · rintro ⟨y, κ, n, k, hy, hp⟩
    rw [hx] at hy; injection hy with hy; subst hy; exact ⟨κ, n, k, hp⟩
  · rintro ⟨κ, n, k, hp⟩; exact ⟨x, κ, n, k, hx, hp⟩

end Fields

theorem forward_none_of_keys {x : StandardRegistryState N E Msg Key Dsc} (hinj : Function.Injective W.key)
    (hkeys : ∀ t ∈ x.forwards, ∃ m < x.nextKey, t.1 = W.key m) : findKey (W.key x.nextKey) x.forwards = none := by
  cases hf : findKey (W.key x.nextKey) x.forwards with
  | none => rfl
  | some t =>
    obtain ⟨m, hm, he⟩ := hkeys _ (findKey_mem hf)
    have := hinj he
    omega

theorem table_none {x0 xk : StandardRegistryState N E Msg Key Dsc} (htab : ∀ n e, entryOf n x0.table = some e → entryOf n xk.table = some e)
    {n : N} (h : entryOf n xk.table = none) : entryOf n x0.table = none := by
  cases he : entryOf n x0.table with
  | none => rfl
  | some e => rw [htab n e he] at h; cases h

section Reads

variable {h : List (CommittedExecution E (MessageMultiset Msg))} {k : Nat} {cm : CommittedExecution E (MessageMultiset Msg)}
  {x0 xk x' : StandardRegistryState N E Msg Key Dsc} {wi o : List (LocalStep E (MessageMultiset Msg))}
  {Λk : LocalView E (MessageMultiset Msg)}

/-- A consent received by the state after the intake was read in this commit or an earlier one. -/
theorem consent_read (hk : h[k]? = some cm) (F : W.IntakeFacts cm.view x0 wi Λk xk)
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) (hI : W.Inv h k x0) {i : E} {e q : Endpoint E}
    (ht : (i, e, q) ∈ xk.consentsReceived) :
    ∃ ro, ReadOccurrence h ro q ∧ W.migration ro.message = some (.consent i e) ∧ ro.step.1 ≤ k := by
  obtain ⟨new, hnew, hgr⟩ := F.consentsReceived
  rw [hnew] at ht
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨j, μ, hr, hm⟩ := hgr _ ht
    exact ⟨⟨(k, j), μ, 0⟩, (readAt_occurrence hk F hw hr).1, hm, Nat.le_refl _⟩
  · obtain ⟨ro, h1, h2, h3⟩ := hI.consents _ ht
    exact ⟨ro, h1, h2, Nat.le_of_lt h3⟩

/-- An offer received by the state after the intake was read in this commit or an earlier one. -/
theorem offer_read (hk : h[k]? = some cm) (F : W.IntakeFacts cm.view x0 wi Λk xk)
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) (hI : W.Inv h k x0) {i : E} {e q : Endpoint E}
    (ht : (i, e, q) ∈ xk.offersReceived) :
    ∃ ro, ReadOccurrence h ro q ∧ W.migration ro.message = some (.offer i e) ∧ ro.step.1 ≤ k := by
  obtain ⟨new, hnew, hgr⟩ := F.offersReceived
  rw [hnew] at ht
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨j, μ, hr, hm⟩ := hgr _ ht
    exact ⟨⟨(k, j), μ, 0⟩, (readAt_occurrence hk F hw hr).1, hm, Nat.le_refl _⟩
  · obtain ⟨ro, h1, h2, h3⟩ := hI.offers _ ht
    exact ⟨ro, h1, h2, Nat.le_of_lt h3⟩

/-- A migration request in the state after the intake was read through an admin end in this
    commit or an earlier one. -/
theorem migrate_read (hk : h[k]? = some cm) (hx0 : W.decode cm.view.data = some x0) (F : W.IntakeFacts cm.view x0 wi Λk xk)
    (hw : cm.steps = wi ++ o ++ [.compute (W.enc x')]) (hI : W.Inv h k x0) {e : Endpoint E}
    (he : e ∈ xk.migrateRequests) :
    ∃ k' ≤ k, ∃ cm' ρ μr, h[k']? = some cm' ∧ W.registry.admin cm'.view.data ρ ∧
      W.management μr = some (.migrateOut e) ∧ ReadsMessage cm' ρ μr := by
  obtain ⟨new, hnew, hgr⟩ := F.migrateRequests
  rw [hnew] at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨j, p, μ, hr, hm, ha⟩ := hgr e he
    exact ⟨k, Nat.le_refl _, cm, p, μ, hk, ⟨x0, hx0, ha⟩, hm, (readAt_occurrence hk F hw hr).2.2⟩
  · obtain ⟨k', hk', rest⟩ := hI.migrate e he
    exact ⟨k', Nat.le_of_lt hk', rest⟩

end Reads

section Contract

variable (hget : ∀ x, W.decode (W.enc x) = some x) (hM : W.Messages) {d0 : MessageMultiset Msg}
  {x00 : StandardRegistryState N E Msg Key Dsc} (h0 : W.decode d0 = some x00) (hinit : (W.program I τ).Init x00)
  {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, W.registryProgram I τ c.view c.steps)
include hget hM h0 hinit hl hB

/-- The standard registry admin authority provenance (`AdminAdded`) for the witness. -/
theorem admin_added : W.registry.AdminAdded h := by
  intro cm hcm Λ' e hv he
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
  obtain ⟨x0, hx0, hI, ⟨-, hv0⟩ | ⟨wi, Λk, xk, o, x', Λ'', F, T, hw, hv', hx', -⟩⟩ := commit_cases hget hM h0 hinit hl hB hk
  · rw [hv0] at hv; injection hv with hv; subst hv; exact .inl he
  rw [hv'] at hv; injection hv with hv; subst hv
  rw [admin_iff hx'] at he
  rcases transition_admin T he with he | ⟨ρ, f, σ, hp, rfl, hd⟩
  · rw [F.admin] at he; exact .inl ((admin_iff hx0 _).2 he)
  · right
    obtain ⟨i, p, μ, Λr, -, -, hr, -, -, hs⟩ := pending_read hk F hw hI.pending hp
    obtain ⟨rfl, hm, ha⟩ := slotFill_grant hs
    obtain ⟨j, hj⟩ := commit_index_of_mem F hw hd
    exact ⟨p, (admin_iff hx0 _).2 ha, ⟨μ, hm, hr⟩, j, f, σ, hj, rfl⟩

/-- The member record (`MemberRecord`) for the witness. -/
theorem member_record : W.registry.MemberRecord h := by
  intro cm hcm Λ' e hv
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
  obtain ⟨x0, hx0, hI, ⟨-, hv0⟩ | ⟨wi, Λk, xk, o, x', Λ'', F, T, hw, hv', hx', -⟩⟩ := commit_cases hget hM h0 hinit hl hB hk
  · rw [hv0] at hv; injection hv with hv; subst hv
    exact ⟨fun he => .inl he, fun he hn => absurd he hn⟩
  rw [hv'] at hv; injection hv with hv; subst hv
  obtain ⟨hadd, hrem⟩ := transition_members T e
  refine ⟨fun he => ?_, fun he hn => ?_⟩
  · rw [members_iff hx'] at he
    rcases hadd he with he | hp | ⟨hp, ho⟩
    · rw [F.members] at he; exact .inl ((members_iff hx0 _).2 he)
    · obtain ⟨i, p, μ, Λr, -, -, hr, -, -, hs⟩ := pending_read hk F hw hI.pending hp
      obtain ⟨rfl, hn⟩ := slotFill_member hs
      exact .inr (.inl ⟨μ, hn, hr⟩)
    · obtain ⟨i, p, μ, Λr, -, -, hr, -, ho', hs⟩ := pending_read hk F hw hI.pending hp
      obtain ⟨m, hm, hc, hown⟩ := slotFill_attach hs
      refine .inr (.inr ⟨m, p, ?_, ⟨μ, hm, hr⟩, fun Λ hΛ => ?_⟩)
      · rw [consented_of hx0]; exact hc
      · rw [hv'] at hΛ; injection hΛ with hΛ; subst hΛ
        rw [final_owned_nil F hw ho hv', ← ho']; exact hown
  · rw [members_iff hx0] at he; rw [members_iff hx'] at hn
    rw [← F.members] at he
    rcases hrem he hn with ⟨q, hq⟩ | hp
    · obtain ⟨j, hj⟩ := commit_index_of_mem F hw hq
      exact .inr (.inr ⟨j, q, hj⟩)
    · obtain ⟨i, p, μ, Λr, -, -, hr, -, -, hs⟩ := pending_read hk F hw hI.pending hp
      obtain ⟨rfl, hn'⟩ := slotFill_leave hs
      exact .inr (.inl ⟨μ, hn', hr⟩)


/-- Hierarchical resolution, Pv2 for the witness's own answers (`ResolveGrounded`): every ok-reply through a
    service end answers a resolve read through it and accepted, with the result relation. -/
theorem resolve_grounded : W.registry.ResolveGrounded h := by
  intro cb mo κ r hwo hr
  change W.protocol.reply mo.message = some (κ, .ok r) at hr
  rcases mo with ⟨⟨k, j⟩, μm, c⟩
  have hwo' := hwo
  obtain ⟨dd, v, hs, -⟩ := hwo
  cases hk : h[k]? with
  | none => simp [stepAt, hk] at hs
  | some cm =>
  obtain ⟨x0, hx0, hI, ⟨hne, -⟩ | ⟨wi, Λk, xk, o, x', Λ', F, T, hw, hv', hx', -⟩⟩ := commit_cases hget hM h0 hinit hl hB hk
  · simp [stepAt, hk, hne] at hs
  obtain ⟨-, d1, -, hmem⟩ := write_occurrence hk F hw T hwo' rfl
  obtain ⟨μ, hv, hcase⟩ := transition_write T hmem
  have hμ : μm = μ := count_single_pos (by rw [← hv, count_single_self]; exact Nat.one_pos)
  simp only at hr
  rw [hμ] at hr
  rcases hcase with ⟨κ0, n, k0, e, f, σ, hp, he, hx'', rfl, hd, ht⟩ | ⟨κ0, n, k0, hp, he, -, rfl⟩ |
    ⟨κ0, n, k0, hp, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, -, -, rfl, -⟩ | ⟨κ', g, κ0, n, hp, hfk, hx'', rfl, ht⟩ |
    ⟨κ', κ0, n, hp, hfk, he, -, rfl⟩ | ⟨κ', out, κ0, n, hp, hfk, -, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, _, _, -, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, -, -, -, -, rfl⟩ | ⟨_, _, -, -, -, rfl, -⟩ | hsv
  · rw [hM.reply_reply] at hr
    simp only [Option.some.injEq, Prod.mk.injEq, Call.Outcome.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨i, p, μr, Λr, r1, -, -, hvr, -, hs'⟩ := pending_read hk F hw hI.pending hp
    obtain ⟨rfl, q, hc, hres, hacc⟩ := slotFill_resolve hs'
    obtain ⟨jt, hjt⟩ := commit_index_of_mem F hw ht
    obtain ⟨jd, hjd⟩ := commit_index_of_mem F hw hd
    refine ⟨⟨(k, i), μr, 0⟩, q, r1, hc, Nat.le_refl _, ⟨Λr, hvr, hacc⟩, cm, rfl, n, k0, hres, ⟨jt, hjt⟩,
      .inl ⟨jd, e, f, σ, hjd, rfl, .inr ⟨Λ', hv', ?_⟩⟩⟩
    rw [entry_of hx', hx'']; exact he
  · rw [hM.reply_reply] at hr
    simp only [Option.some.injEq, Prod.mk.injEq, Call.Outcome.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨i, p, μr, Λr, r1, -, -, hvr, -, hs'⟩ := pending_read hk F hw hI.pending hp
    obtain ⟨rfl, q, hc, hres, hacc⟩ := slotFill_resolve hs'
    refine ⟨⟨(k, i), μr, 0⟩, q, r1, hc, Nat.le_refl _, ⟨Λr, hvr, hacc⟩, cm, rfl, n, k0, hres, ?_⟩
    show W.registry.core.entry cm.view.data n = none
    rw [entry_of hx0]; exact table_none F.table he
  · rw [hM.reply_reply] at hr
    simp only [Option.some.injEq, Prod.mk.injEq, Call.Outcome.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨i, p, μr, Λr, r1, -, -, hvr, -, hs'⟩ := pending_read hk F hw hI.pending hp
    obtain ⟨rfl, q, hc, hres, hacc⟩ := slotFill_resolve hs'
    exact ⟨⟨(k, i), μr, 0⟩, q, r1, hc, Nat.le_refl _, ⟨Λr, hvr, hacc⟩, cm, rfl, n, k0, hres, trivial⟩
  · rw [hM.reply_call] at hr; cases hr
  · rw [hM.reply_reply] at hr
    simp only [Option.some.injEq, Prod.mk.injEq, Call.Outcome.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hmem' : (κ', (cb, κ0, n)) ∈ x0.forwards := by rw [← F.forwards]; exact findKey_mem hfk
    obtain ⟨ro, q, kk, r1, hc, hres, hlt, Λr, hvr, hacc⟩ := hI.forwards _ hmem'
    obtain ⟨i, p, μr, Λr', -, -, hreads, -, -, hs'⟩ := pending_read hk F hw hI.pending hp
    obtain ⟨henv, hrep⟩ := slotFill_answer hs'
    obtain ⟨jt, hjt⟩ := commit_index_of_mem F hw ht
    refine ⟨ro, q, r1, hc, Nat.le_of_lt hlt, ⟨Λr, hvr, hacc⟩, cm, rfl, n, kk, hres, ⟨jt, hjt⟩,
      .inr ⟨g, ⟨p, κ', μr, ?_, ?_, hrep, hreads, ?_⟩, .inl rfl⟩⟩
    · rw [registryRef_of hx0]; exact henv
    · rw [forward_of hx0, ← F.forwards, hfk]; rfl
    · intro Λ'' hΛ
      rw [hv'] at hΛ; injection hΛ with hΛ; subst hΛ
      rw [forward_of hx', hx'']
      simp only [findKey_filter_self, Option.map_none]
  · rw [hM.reply_reply] at hr
    simp only [Option.some.injEq, Prod.mk.injEq, Call.Outcome.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hmem' : (κ', (cb, κ0, n)) ∈ x0.forwards := by rw [← F.forwards]; exact findKey_mem hfk
    obtain ⟨ro, q, kk, r1, hc, hres, hlt, Λr, hvr, hacc⟩ := hI.forwards _ hmem'
    refine ⟨ro, q, r1, hc, Nat.le_of_lt hlt, ⟨Λr, hvr, hacc⟩, cm, rfl, n, kk, hres, ?_⟩
    show W.registry.core.entry cm.view.data n = none
    rw [entry_of hx0]; exact table_none F.table he
  · rw [hM.reply_reply] at hr
    simp only [Option.some.injEq, Prod.mk.injEq, Call.Outcome.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hmem' : (κ', (cb, κ0, n)) ∈ x0.forwards := by rw [← F.forwards]; exact findKey_mem hfk
    obtain ⟨ro, q, kk, r1, hc, hres, hlt, Λr, hvr, hacc⟩ := hI.forwards _ hmem'
    exact ⟨ro, q, r1, hc, Nat.le_of_lt hlt, ⟨Λr, hvr, hacc⟩, cm, rfl, n, kk, hres, trivial⟩
  · rw [hM.reply_admin] at hr; cases hr
  · rw [hM.reply_offer] at hr; cases hr
  · rw [hM.reply_consent] at hr; cases hr
  · rw [hM.reply_moved] at hr; cases hr
  · rw [hM.service_reply hsv] at hr; cases hr


/-- Hierarchical resolution step 2 and the record `F` (`ForwardRule`) for the witness. -/
theorem forward_rule : W.registry.ForwardRule h := by
  refine ⟨fun cm hcm => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨x0, hx0, hI, ⟨hne, hv0⟩ | ⟨wi, Λk, xk, o, x', Λ', F, T, hw, hv', hx', -⟩⟩ :=
      commit_cases hget hM h0 hinit hl hB hk
    · refine ⟨⟨id, fun d mo κ' n k' hf => absurd hf (no_forward_nil hne), fun _ _ mo _ _ _ _ _ _ _ hf => absurd hf (no_forward_nil hne)⟩, ?_⟩
      intro Λ' hv κ'
      rw [hv0] at hv; injection hv with hv; subst hv
      exact ⟨fun x h1 h2 => absurd h1 h2, fun ρ κ hf => .inl hf⟩
    have hkeys0 : findKey (W.key xk.nextKey) xk.forwards = none := by
      rw [F.forwards, F.nextKey]; exact forward_none_of_keys hM.key_injective hI.keys
    refine ⟨?_, ?_⟩
    · -- ForwardRuleIn
      cases hp : xk.pending with
      | none =>
        refine ⟨id, fun d mo κ' n k' hf => ?_, fun _ _ mo _ _ _ _ _ _ _ hf => ?_⟩ <;>
        · obtain ⟨-, -, -, -, -, -, ρ, κ, hp', -⟩ := forward_write hM F T hw hf
          rw [hp] at hp'; cases hp'
      | some w =>
        obtain ⟨i, p, μ, Λr, -, hri, -, -, -, hs⟩ := pending_read hk F hw hI.pending hp
        refine ⟨fun _ => ⟨(0, i), μ, 0⟩, fun d mo κ' n k' hf => ?_, fun d d' mo mo' κ₁ κ₂ n₁ n₂ k₁ k₂ hf hf' _ => ?_⟩
        · obtain ⟨-, -, -, rfl, hen, -, ρ, κ, hp', hfw, hx''⟩ := forward_write hM F T hw hf
          rw [hp] at hp'; injection hp' with hp'; subst hp'
          obtain ⟨rfl, q, hc, hres, -⟩ := slotFill_resolve hs
          refine ⟨p, κ, ⟨hri, q, hc, hres⟩, ?_, ?_, ?_, ?_⟩
          · rw [entry_of hx0]; exact table_none F.table hen
          · show W.fwd cm.view.owned p n
            rw [← F.owned]; exact hfw
          · rw [forward_of hx0, ← F.forwards, hkeys0]; rfl
          · intro Λ hΛ
            rw [hv'] at hΛ; injection hΛ with hΛ; subst hΛ
            rw [forward_of hx', hx'', findKey_cons_self]; rfl
        · obtain ⟨hs1, hc1, hw1, -⟩ := forward_write hM F T hw hf
          obtain ⟨hs2, hc2, hw2, -⟩ := forward_write hM F T hw hf'
          rw [hw1] at hw2
          simp only [Option.some.injEq, LocalStep.write.injEq] at hw2
          have hm : mo'.message = mo.message :=
            count_single_pos (by rw [hw2.2.2, count_single_self]; exact Nat.one_pos)
          rcases mo with ⟨st, m, c⟩
          rcases mo' with ⟨st', m', c'⟩
          simp only at hs1 hc1 hs2 hc2 hm
          subst hs1 hs2 hc1 hc2 hm
          rfl
    · -- ForwardRecordIn
      intro Λ hΛ κ'
      rw [hv'] at hΛ; injection hΛ with hΛ; subst hΛ
      rw [forward_of hx0, forward_of hx', ← F.forwards]
      rcases transition_forwards T with ⟨hf, -⟩ | ⟨ρ, κ, n, k0, d, hp, hen, henv, -, hf, -, hwr⟩ |
        ⟨κ1, ρ, κ, n, out, hfk, hf, -, hwr⟩
      · rw [hf]; exact ⟨fun x h1 h2 => absurd h1 h2, fun ρ κ hf => .inl hf⟩
      · rw [hf]
        by_cases hκ : W.key xk.nextKey = κ'
        · subst hκ
          rw [findKey_cons_self, hkeys0]
          refine ⟨fun _ _ _ => ?_, fun _ _ h => (by cases h)⟩
          obtain ⟨j, hj⟩ := commit_index_of_mem F hw hwr
          refine ⟨d, ⟨(0, j), W.callMessage (W.key xk.nextKey) (W.resolveRequest n k0), 0⟩, n, k0, ?_,
            ⟨rfl, _, _, hj, by rw [count_single_self]; exact Nat.one_pos⟩, W.resolveRequest n k0, hM.call_call _ _,
            hM.resolve_request _ _⟩
          rw [registryRef_of hx0, ← F.env]; exact henv
        · rw [findKey_cons_ne _ _ hκ]
          exact ⟨fun x h1 h2 => absurd h1 h2, fun ρ κ hf => .inl hf⟩
      · rw [hf]
        by_cases hκ : κ' = κ1
        · subst hκ
          rw [findKey_filter_self, hfk]
          refine ⟨fun _ h => (by cases h), fun ρ' κ'' he => ?_⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨j, hj⟩ := commit_index_of_mem F hw hwr
          exact .inr ⟨rfl, .inl ⟨W.replyMessage κ out, out, hM.reply_reply _ _, j, _, _, hj,
            by rw [count_single_self]; exact Nat.one_pos⟩⟩
        · rw [findKey_filter_ne hκ]
          exact ⟨fun x h1 h2 => absurd h1 h2, fun ρ κ hf => .inl hf⟩
  · -- ForwardKeysFresh
    have key_at : ∀ (i : Nat) cmi d mo κ' n k', h[i]? = some cmi → W.registry.ForwardWrite cmi d mo κ' n k' →
        ∃ x0, W.Inv h i x0 ∧ κ' = W.key x0.nextKey := by
      intro i cmi d mo κ' n k' hi hf
      obtain ⟨x0, -, hI, ⟨hne, -⟩ | ⟨wi, Λk, xk, o, x', Λ', F, T, hw, -, -, -⟩⟩ := commit_cases hget hM h0 hinit hl hB hi
      · exact absurd hf (no_forward_nil hne)
      · obtain ⟨-, -, -, rfl, -⟩ := forward_write hM F T hw hf
        exact ⟨x0, hI, by rw [F.nextKey]⟩
    have lt_ne : ∀ (i j : Nat) cmi cmj d d' moi moj κ' ni nj ki kj, i < j → h[i]? = some cmi → h[j]? = some cmj →
        W.registry.ForwardWrite cmi d moi κ' ni ki → ¬ W.registry.ForwardWrite cmj d' moj κ' nj kj := by
      intro i j cmi cmj d d' moi moj κ' ni nj ki kj hij hi hj hfi hfj
      obtain ⟨x0, hI, he⟩ := key_at j cmj d' moj κ' nj kj hj hfj
      obtain ⟨m, hm, he'⟩ := hI.pastKeys i hij cmi hi d moi κ' ni ki hfi
      rw [he] at he'
      have := hM.key_injective he'
      omega
    intro i j cmi cmj d d' moi moj κ' ni nj ki kj hi hj hfi hfj
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact absurd hfj (lt_ne i j cmi cmj d d' moi moj κ' ni nj ki kj hij hi hj hfi)
    · exact hij
    · exact absurd hfi (lt_ne j i cmj cmi d' d moj moi κ' nj ni kj ki hij hj hi hfj)

theorem offer_rule : W.registry.OfferRule h := by
  intro k cm hk q μ e μo hm hwm
  obtain ⟨i, dd, v, hs, hc⟩ := hwm
  obtain ⟨x0, hx0, hI, ⟨hne, -⟩ | ⟨wi, Λk, xk, o, x', Λ', F, T, hw, hv', hx', -⟩⟩ := commit_cases hget hM h0 hinit hl hB hk
  · simp [hne] at hs
  obtain ⟨μ0, rfl, hcase⟩ := transition_write T (commit_write F hw hs)
  have hμ := count_single_pos hc
  subst hμ
  change W.migration _ = _ at hm
  rcases hcase with ⟨_, _, _, _, _, _, -, -, -, rfl, -, -⟩ | ⟨_, _, _, -, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, rfl, -⟩ | ⟨_, _, _, -, -, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, rfl⟩ | ⟨_, rfl⟩ | ⟨e0, i0, σ, hp, hmr, hme, hrm, hma, hoff, hx'', rfl, hd⟩ | ⟨_, _, -, -, -, -, rfl⟩ | ⟨_, _, -, -, -, rfl, -⟩ | hsv
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_call] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_admin] at hm; cases hm
  · rw [hM.migration_offer] at hm
    simp only [Option.some.injEq, StandardRegistry.Migration.offer.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨j, hj⟩ := commit_index_of_mem F hw hd
    obtain ⟨k', hk', cm', ρ, μr, h1, h2, h3, h4⟩ := migrate_read hk hx0 F hw hI hmr
    refine ⟨?_, ?_, ?_, ?_, ⟨j, .inl ⟨_, σ, hj⟩⟩, ⟨k', cm', ρ, μr, hk', h1, h2, h3, h4⟩, ?_⟩
    · show W.migAllow cm.view.owned _
      rw [← F.owned]; exact hma
    · rw [members_iff hx0, ← F.members]; exact hme
    · rw [registryMember_iff hx0, ← F.registryMembers]; exact hrm
    · rw [offered_of hx0, ← F.offered]; exact hoff
    · intro Λ hΛ
      rw [hv'] at hΛ; injection hΛ with hΛ; subst hΛ
      rw [offered_of hx', hx'']; exact findKey_cons_self _ _ _
  · rw [hM.migration_consent] at hm; cases hm
  · rw [hM.migration_moved] at hm; cases hm
  · rw [hM.service_migration hsv] at hm; cases hm

theorem consent_rule : W.registry.ConsentRule h := by
  intro k cm hk qb μ e μc hm hwm
  obtain ⟨i, dd, v, hs, hc⟩ := hwm
  obtain ⟨x0, hx0, hI, ⟨hne, -⟩ | ⟨wi, Λk, xk, o, x', Λ', F, T, hw, hv', hx', -⟩⟩ := commit_cases hget hM h0 hinit hl hB hk
  · simp [hne] at hs
  obtain ⟨μ0, rfl, hcase⟩ := transition_write T (commit_write F hw hs)
  have hμ := count_single_pos hc
  subst hμ
  change W.migration _ = _ at hm
  rcases hcase with ⟨_, _, _, _, _, _, -, -, -, rfl, -, -⟩ | ⟨_, _, _, -, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, rfl, -⟩ | ⟨_, _, _, -, -, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, -, -, -, -, -, -, -, rfl, -⟩ | ⟨i0, e0, hp, hor, hma, hx'', rfl⟩ | ⟨_, _, -, -, -, rfl, -⟩ | hsv
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_call] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_admin] at hm; cases hm
  · rw [hM.migration_offer] at hm; cases hm
  · rw [hM.migration_consent] at hm
    simp only [Option.some.injEq, StandardRegistry.Migration.consent.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨?_, offer_read hk F hw hI hor, ?_⟩
    · show W.migAllow cm.view.owned _
      rw [← F.owned]; exact hma
    · intro Λ hΛ
      rw [hv'] at hΛ; injection hΛ with hΛ; subst hΛ
      rw [consented_of hx', hx'']; exact findKey_cons_self _ _ _
  · rw [hM.migration_moved] at hm; cases hm
  · rw [hM.service_migration hsv] at hm; cases hm

theorem moved_in_detach : W.registry.MovedInDetach h := by
  intro k cm hk q μm μ e hm hwm
  obtain ⟨i, dd, v, hs, hc⟩ := hwm
  obtain ⟨x0, hx0, hI, ⟨hne, -⟩ | ⟨wi, Λk, xk, o, x', Λ', F, T, hw, hv', hx', -⟩⟩ := commit_cases hget hM h0 hinit hl hB hk
  · simp [hne] at hs
  obtain ⟨μ0, rfl, hcase⟩ := transition_write T (commit_write F hw hs)
  have hμ := count_single_pos hc
  subst hμ
  change W.migration _ = _ at hm
  rcases hcase with ⟨_, _, _, _, _, _, -, -, -, rfl, -, -⟩ | ⟨_, _, _, -, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, rfl, -⟩ | ⟨_, _, _, -, -, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, -, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, -, -, -, -, rfl⟩ | ⟨i0, e0, hp, hcr, hoff, rfl, ht⟩ | hsv
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_call] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_reply] at hm; cases hm
  · rw [hM.migration_admin] at hm; cases hm
  · rw [hM.migration_offer] at hm; cases hm
  · rw [hM.migration_consent] at hm; cases hm
  · rw [hM.migration_moved] at hm
    simp only [Option.some.injEq, StandardRegistry.Migration.moved.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨j, hj⟩ := commit_index_of_mem F hw ht
    refine ⟨⟨j, hj⟩, ?_, consent_read hk F hw hI hcr⟩
    rw [offered_of hx0, ← F.offered]; exact hoff
  · rw [hM.service_migration hsv] at hm; cases hm

theorem detach_transfer : W.registry.DetachTransfer h := by
  intro k cm hk j e q hs hmemb
  obtain ⟨x0, hx0, hI, ⟨hne, -⟩ | ⟨wi, Λk, xk, o, x', Λ', F, T, hw, hv', hx', -⟩⟩ := commit_cases hget hM h0 hinit hl hB hk
  · simp [hne] at hs
  rw [members_iff hx0, ← F.members] at hmemb
  rcases transition_transfer T (commit_transfer F hw hs) with hn | ⟨i, -, hcr, hoff, -, had, hfw, -, hx'', hwr⟩
  · exact absurd hmemb hn
  obtain ⟨jw, hjw⟩ := commit_index_of_mem F hw hwr
  have hp' := (transition_keeps T).1
  refine ⟨i, ?_, consent_read hk F hw hI hcr, ⟨W.movedMessage i e, hM.migration_moved _ _, jw, _, _, hjw,
    by rw [count_single_self]; exact Nat.one_pos⟩, fun Λ hΛ => ?_⟩
  · rw [offered_of hx0, ← F.offered]; exact hoff
  rw [hv'] at hΛ; injection hΛ with hΛ; subst hΛ
  refine ⟨fun n => ?_, fun hm => ?_, fun ha => ?_, fun κ' κ hf => ?_, fun hpf => ?_, fun n hn hd => ?_⟩
  · rw [entry_of hx', hx'']; intro he'; exact (entryOf_dropAliases he').2 rfl
  · rw [members_iff hx', hx''] at hm
    simpa using (List.mem_filter.1 hm).2
  · rw [admin_iff hx', hx''] at ha; exact had ha
  · rw [forward_of hx', hx''] at hf
    cases hfk : findKey κ' xk.forwards with
    | none => rw [hfk] at hf; cases hf
    | some t =>
      rw [hfk] at hf
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
      exact hfw _ (findKey_mem hfk) hf.1
  · obtain ⟨_, _, _, hp⟩ := (pendingFrom_iff hx' e).1 hpf
    rw [hp'] at hp; cases hp
  · rw [entry_of hx0] at hn
    obtain ⟨y, δ, hy, hmem⟩ := hd
    rw [hx'] at hy; injection hy with hy; subst hy
    rw [hx''] at hmem
    have := (List.mem_filter.1 hmem).2
    simp only [ne_eq, decide_eq_true_eq] at this
    exact this (F.table n e hn)

/-- **The standard registry to member migration (the standard registry contract) for the witness**, on every
    linked history of its commits from initial data (the Standard Program Model `Init`: no pending request,
    no outstanding forward, no migration request, offer or consent received). -/
theorem satisfies_contract : W.registry.Contract h where
  admin := admin_added hget hM h0 hinit hl hB
  resolve := resolve_grounded hget hM h0 hinit hl hB
  forward := forward_rule hget hM h0 hinit hl hB
  members := member_record hget hM h0 hinit hl hB
  offer := offer_rule hget hM h0 hinit hl hB
  consent := consent_rule hget hM h0 hinit hl hB
  detach := detach_transfer hget hM h0 hinit hl hB
  moved := moved_in_detach hget hM h0 hinit hl hB

end Contract


/-! ## Validity -/

/-- The resolve acceptance, Core's `Allow`, the listing acceptance and the provider part's `Prov`
    (for Create) read only what a Worker observes (`LocalView.Agree`). -/
structure Observable (W : StandardRegistryWitness N K E Msg Key Req Dsc) : Prop where
  resolve : ∀ Λ1 Λ2 : LocalView E (MessageMultiset Msg), Λ1.Agree Λ2 → ∀ p q, W.resolveAccepts Λ1 p q →
    W.resolveAccepts Λ2 p q
  allow : ∀ Λ1 Λ2 : LocalView E (MessageMultiset Msg), Λ1.Agree Λ2 → ∀ p m, W.allow Λ1 p m → W.allow Λ2 p m
  list : ∀ Λ1 Λ2 : LocalView E (MessageMultiset Msg), Λ1.Agree Λ2 → ∀ p φ, W.listAccepts Λ1 p φ → W.listAccepts Λ2 p φ
  prov : ∀ Λ1 Λ2 : LocalView E (MessageMultiset Msg), Λ1.Agree Λ2 → ∀ r m v ks,
    W.providerRole.prov Λ1 r m v ks → W.providerRole.prov Λ2 r m v ks

theorem owned_eq_of_agree {Λ1 Λ2 : LocalView E (MessageMultiset Msg)} (hA : Λ1.Agree Λ2) : Λ1.owned = Λ2.owned :=
  funext fun r => propext (hA.owned r)

theorem slotFill_agree (hobs : W.Observable) {Λ1 Λ2 : LocalView E (MessageMultiset Msg)} (hA : Λ1.Agree Λ2)
    {x : StandardRegistryState N E Msg Key Dsc} {p : Endpoint E} {μ : Msg} {w : RegistryWork N E Msg Key Dsc}
    (h : W.SlotFill Λ1 x p μ w) : W.SlotFill Λ2 x p μ w := by
  rcases h with ⟨κ, q, n, k, hc, hr, ha, hw⟩ | h | h | h | ⟨i, e, hm, hc, ho, hw⟩ |
    ⟨n, f, hq, had, hal, hn, hw⟩ | ⟨n, hq, had, hal, hw⟩ | ⟨n, hq, hal, hw⟩ | ⟨κ, φ, hq, hal, hw⟩ | h | h |
    ⟨n, k, i, hq, had, hal, hw⟩
  · exact .inl ⟨κ, q, n, k, hc, hr, hobs.resolve _ _ hA _ _ ha, hw⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨i, e, hm, hc, (hA.owned e).1 ho, hw⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨n, f, hq, had, hobs.allow _ _ hA _ _ hal, hn, hw⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, hq, had, hobs.allow _ _ hA _ _ hal, hw⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, hq, hobs.allow _ _ hA _ _ hal, hw⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨κ, φ, hq, hobs.list _ _ hA _ _ hal, hw⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨n, k, i, hq, had,
      hobs.allow _ _ hA _ _ hal, hw⟩))))))))))

theorem transition_agree (hobs : W.Observable) {Λ1 Λ2 : LocalView E (MessageMultiset Msg)} (hA : Λ1.Agree Λ2)
    {x x' : StandardRegistryState N E Msg Key Dsc} {o : List (LocalStep E (MessageMultiset Msg))}
    (h : W.Transition Λ1 x o x') : W.Transition Λ2 x o x' := by
  have ho := owned_eq_of_agree hA
  rcases h with h | h | h | h | h | h | h | h | h | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, hx, hox⟩
  · exact .inl (by unfold BaseTransition at h ⊢; rw [← ho]; exact h)
  · exact .inr (.inl (by rw [← ho]; exact h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr,
      hobs.prov _ _ (GenericProvider.agree_with_data hA _) _ _ _ _ hprov, henv, hx, hox⟩))))))))

/-- The Standard Program Model validity of the standard registry witness: the encoding decodes and is typed,
    the policies are observable, and the provider part's `Prov` admits only typed initial data (as for Core's
    Generic Registry). Its transitions read nothing; only a Create spawns. -/
theorem wellFormed (hget : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : W.Observable) (hinit : ∀ Λ r m v ks, W.providerRole.prov Λ r m v ks → TypedInitialData I v) :
    (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' ⟨p, μ, rfl, h | ⟨n, f, δ, hr, hd, ha, hn, ho, hres, hal, hx⟩ | ⟨hp, w, hs, hx⟩ | h | h | h⟩
    · exact ⟨p, μ, rfl, .inl h⟩
    · exact ⟨p, μ, rfl, .inr (.inl ⟨n, f, δ, hr, hd, ha, hn, (hA.owned f).1 ho, hres, hobs.allow _ _ hA _ _ hal, hx⟩)⟩
    · exact ⟨p, μ, rfl, .inr (.inr (.inl ⟨hp, w, slotFill_agree hobs hA hs, hx⟩))⟩
    · exact ⟨p, μ, rfl, .inr (.inr (.inr (.inl h)))⟩
    · exact ⟨p, μ, rfl, .inr (.inr (.inr (.inr (.inl h))))⟩
    · exact ⟨p, μ, rfl, .inr (.inr (.inr (.inr (.inr h))))⟩
  t_agree Λ1 Λ2 hA _ _ _ h := transition_agree hobs hA h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    intro Λ x o x' v e σ T hs
    rcases T with (⟨rfl, rfl⟩ | ⟨ρ, κ, n, k, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, he, rfl, rfl⟩ | ⟨ρ, κ, n, k, hp, rfl, rfl⟩ | ⟨ρ, κ, n, k, d, hp, he, hen, hd, hf, rfl, rfl⟩ | ⟨κ', g, ρ, κ, n, hp, hfk, hgm, hge, hgr, rfl, rfl⟩ | ⟨κ', ρ, κ, n, hp, hfk, he, rfl, rfl⟩ | ⟨κ', out, ρ, κ, n, hp, hfk, rfl, rfl⟩ | ⟨ρ, f, σ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨e, hp, rfl, rfl⟩ | ⟨e, q, i, σ, hp, hmr, hme, hrm, hma, hoff, rfl, rfl⟩ | ⟨i, e, qb, hp, hor, hma, rfl, rfl⟩) | (⟨ρ, m, n, f, hp, hq, he, ho, hr, rfl, rfl⟩ | ⟨ρ, m, n, hp, rfl, rfl⟩ | ⟨ρ, m, n, e, f, σ, hp, he, hm, hfe, hfr, rfl, rfl⟩ | ⟨ρ, m, hp, rfl, rfl⟩ | ⟨ρ, κ, φ, hp, rfl, rfl⟩ | ⟨ρ, κ, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨i, e, q, hp, hcr, hoff, hme, had, hfw, her, rfl, rfl⟩ | ⟨ρ, m, n, j, κ, v, e, σ, δ, hp, hq, hd, hn, hr, hprov, henv, rfl, rfl⟩)
    all_goals first
      | exact absurd hs List.not_mem_nil
      | (simp [ToolWitness.replySteps] at hs; done)
      | skip
    simp only [ToolWitness.replySteps, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      LocalStep.spawn.injEq] at hs
    obtain ⟨rfl, -, -⟩ := hs
    exact hinit _ _ _ _ _ hprov
  no_read Λ x o x' p u v T := (transition_steps T).2 p u v

/-- The registry program's relation is observable: program refinement for the translation, and `Cleared` reads
    only the steps. -/
theorem registryProgram_agree_iff (hV : (W.program I τ).WellFormed) {Λ1 Λ2 : LocalView E (MessageMultiset Msg)}
    (h : Λ1.Agree Λ2) (w : List (LocalStep E (MessageMultiset Msg))) :
    W.registryProgram I τ Λ1 w ↔ W.registryProgram I τ Λ2 w := by
  unfold registryProgram
  rw [StandardProgram.translation_agree_iff hV h w]

/-- The registry program's non-empty commits are legal local executions (program refinement, clause 2). -/
theorem registryProgram_legal {Λ : LocalView E (MessageMultiset Msg)} {w : List (LocalStep E (MessageMultiset Msg))}
    (hB : W.registryProgram I τ Λ w) (hw : w ≠ []) : ∃ r, LocalExecution I.ℓ Λ w r :=
  StandardProgram.translation_legal hB.1 hw

/-- The registry program keeps its type (program refinement, clause 3). -/
theorem registryProgram_keeps_type (hV : (W.program I τ).WellFormed) {Λ Λ' : LocalView E (MessageMultiset Msg)}
    {w : List (LocalStep E (MessageMultiset Msg))} (hB : W.registryProgram I τ Λ w)
    (hl : LocalExecution I.ℓ Λ w (some Λ')) : typeOf I Λ'.data = some τ :=
  StandardProgram.translation_keeps_type hV hB.1 hl

/-- The registry program's children are typed (program refinement, clause 4). -/
theorem registryProgram_spawns_typed (hV : (W.program I τ).WellFormed) {Λ : LocalView E (MessageMultiset Msg)}
    {w : List (LocalStep E (MessageMultiset Msg))} {v : MessageMultiset Msg} {e : E} {σ : Sign}
    (hB : W.registryProgram I τ Λ w) (hs : LocalStep.spawn v e σ ∈ w) : TypedInitialData I v :=
  StandardProgram.translation_spawns_typed hV hB.1 hs

end StandardRegistryWitness

/-- The empty history satisfies the standard registry contract. -/
theorem StandardRegistry.contract_nil (R : StandardRegistry N K E Msg Key Req) : R.Contract [] where
  admin _ h := absurd h List.not_mem_nil
  resolve _ _ _ _ hw := by obtain ⟨_, _, hst, _⟩ := hw; simp [stepAt] at hst
  forward := ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi => by simp at hi⟩
  members _ h := absurd h List.not_mem_nil
  offer _ _ h := by simp at h
  consent _ _ h := by simp at h
  detach _ _ h := by simp at h
  moved _ _ h := by simp at h

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- The standard registry to member migration along a Core run: an executor `cre` whose commits follow the
    standard registry witness's program (conformance) and whose creation data decode to an initial state
    (the Standard Program Model `Init`) satisfies the standard registry contract on its retained history at
    every prefix of the run, restores included. -/
theorem StandardRegistryWitness.satisfies_contract_throughout
    {W : StandardRegistryWitness N K (ChannelName E0 X) Msg Key Req Dsc}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hget : ∀ x, W.decode (W.enc x) = some x) (hM : W.Messages)
    {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d →
      ∃ x, W.decode d = some x ∧ (W.program I τ).Init x)
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, W.registryProgram I τ c.view c.steps) cre tr) :
    SatisfiedThroughout (fun h => W.registry.Contract h) cre tr := by
  intro t ht
  have hl := retained_linked hrun hv t ht cre
  cases hh : retainedHistory cre (tr.take t) with
  | nil => exact StandardRegistry.contract_nil _
  | cons c h' =>
    rw [hh] at hl
    have hd := hl.1
    have hB' := hB t ht
    rw [hh] at hB'
    obtain ⟨x, hx, hix⟩ := hinit t ht _ hd
    exact StandardRegistryWitness.satisfies_contract hget hM hx hix (hd ▸ hl) hB'

end Run

end Witness

end Entelia.SEL
