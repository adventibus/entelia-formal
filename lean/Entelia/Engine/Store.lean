/-
  Entelia Engine — Store layout and protocol messages
  Source: `spec/engine.md` E2.3, E4.1, E4.2, E6.1.

  The Store is `Key → Option Val`. Keys:
  - `head ↦ (v, η)`: current version and generation;
  - `pos n ↦ v`: the head's ancestor at depth `n` (for `n ≤ depth(head)`);
  - `ver v ↦ (parent, depth, record, index root, named objects)`: immutable versions with unique
    identifiers; the record is physical (`PRec`);
  - `node z`: immutable tree nodes, for large physical values and for the Indexer's cache;
  - `att x ↦ f(x)`: attempts, with their full context, immutable; `ast x ↦ status`;
  - `assoc κ ↦ (user, endpoint, allocating reference, operator?)`: User connections;
  - `obj o ↦ blob`, `stage o ↦ x | κ`, `rc o ↦ count`: objects, staging marks (for an attempt or
    a connection), reference counts.

  Messages are the APIs of §4 and §6 as one type; `ext` carries the extension APIs of Workers
  and Users, which the Engine ignores.
-/

import Entelia.Engine.Data
import Entelia.Engine.Machine

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable (Sid Auth WId UId : Type)

/-- Physical records and proposals. -/
abbrev PRec := Record Id Id Sid Auth Nat (PVal Sid Auth)
abbrev PRes := Result Id Sid Auth Nat (PVal Sid Auth)

/-- A message row of a window: row identifier, endpoint, physical atom, multiplicity. -/
structure Row where
  rid : Id
  p : Ref Id
  atom : PAtom Sid Auth
  mult : Nat

/-- E4.1: an attempt's context: the version it was built from, the executor's envelope with
    physical private data, the endpoint list with allocating references, and the window. -/
structure Ctx where
  ver : Id
  s : Sid
  α : Auth
  cre : CreRef
  b : PVal Sid Auth
  eps : List (Ref Id × EventRef)
  win : List (Row Sid Auth)

/-- Attempt status, kept under its own key. `released`: finished and unpinned; the attempt
    record is never deleted, so an attempt identifier is never created twice. -/
inductive Status where
  | active | committed | failed | released
  deriving DecidableEq

/-- E4.1: `f(x) = (j, k, ctx, objs)` with job `j = (cre_a, ν_a)`, immutable once written. `objs`
    are the objects the context names; the attempt pins them until it is released. The status is
    the separate key `ast x`. -/
structure AttRec where
  job : CreRef × Id
  worker : WId
  ctx : Ctx Sid Auth
  objs : List Id

/-- E6.1: a connection's association: the User machine that opened it, the endpoint of `ω`
    with its allocating reference, and whether it may carry operator decisions. -/
structure AssocRec where
  user : UId
  p : Ref Id
  χ : EventRef
  operator : Bool

/-- E2.3: a version. The genesis version has no parent and no record. `origin` and `job` name
    the attempt and job a commit came from (none for genesis and commits of `ω`). -/
structure VerRec where
  parent : Option Id
  depth : Nat
  record : Option (PRec Sid Auth)
  idx : Option NodeId
  objs : List Id
  origin : Option Id
  job : Option (CreRef × Id)

/-- Tree nodes: inner, leaf of rows, or an Indexer cache node. -/
inductive Node where
  | inner (children : List NodeId)
  | leaf (rows : List (PAtom Sid Auth × Nat))
  | ix (data : Blob)

/-- Store keys (E2.3). -/
inductive Key where
  | head
  | pos (n : Nat)
  | ver (v : Id)
  | node (z : NodeId)
  | att (x : Id)
  | ast (x : Id)
  | assoc (κ : Id)
  | obj (o : Id)
  | stage (o : Id)
  | rc (o : Id)
  deriving DecidableEq

/-- Store values. -/
inductive Val where
  | head (v : Id) (η : Nat)
  | ptr (v : Id)
  | ver (r : VerRec Sid Auth)
  | node (n : Node Sid Auth)
  | att (a : AttRec Sid Auth WId)
  | status (st : Status)
  | conn (κ : Id)
  | assoc (a : AssocRec UId)
  | closed
  | blob (b : Blob)
  | count (k : Nat)

/-- The Store state. -/
abbrev Store := Key → Option (Val Sid Auth WId UId)

/-- Evidence of a result (E4.2): authority witnesses and a certificate for the specification
    check. -/
structure Ev where
  grants : List GrantId
  cert : Blob

/-- Commit outcome reported to a Worker. -/
inductive Outcome where
  | committed | failed | unknown

/-- Messages: the Engine–Worker API (E4.2), the Engine–User API (E6.1), and extension
    traffic. -/
inductive Msg where
  | register (specs : List Sid)
  | registered
  | execute (x : Id) (c : Ctx Sid Auth)
  | busy (x : Id)
  | fetch (x o : Id)
  | object (x o : Id) (b : Blob)
  | put (x : Id) (l : Nat) (b : Blob)
  | staged (x : Id) (l : Nat) (o : Id)
  | result (x : Id) (r : PRes Sid Auth) (ev : Ev)
  | fail (x : Id)
  | heartbeat (x : Id)
  | cancel (x : Id)
  | outcome (x : Id) (o : Outcome)
  | uopen (cred : Blob)
  | opened (κ : Id)
  | usend (κ : Id) (seq : Nat) (m : Blob)
  | accepted (κ : Id) (seq : Nat)
  | deliver (κ : Id) (seq : Nat) (m : Blob)
  | ack (κ : Id) (seq : Nat)
  | uclose (κ : Id)
  | restore (κ : Id) (i : Nat)
  | ext (payload : Blob)

/-- Machines of the Runtime (E2.1): one Engine, Workers, Users. -/
inductive Mid where
  | engine
  | worker (k : WId)
  | user (l : UId)
  deriving DecidableEq

/-- Store request tags: `(incarnation, sequence number)`. -/
abbrev RTag := Nat × Nat

/-- Packet contents of the Runtime. -/
abbrev RContent := Content (Msg Sid Auth) RTag (Key) (Val Sid Auth WId UId)

/-- Machines of the Runtime. -/
abbrev RMachine := Machine (Mid WId UId) (Msg Sid Auth) RTag Key (Val Sid Auth WId UId)

variable {Sid Auth WId UId}

/-! ## Reading Store values -/

/-- A count; an absent key counts `0`. -/
def cnt (v : Option (Val Sid Auth WId UId)) : Nat :=
  match v with
  | some (.count k) => k
  | _ => 0

/-- A version record. -/
def verOf (v : Option (Val Sid Auth WId UId)) : Option (VerRec Sid Auth) :=
  match v with
  | some (.ver r) => some r
  | _ => none

/-- An attempt record. -/
def attOf (v : Option (Val Sid Auth WId UId)) : Option (AttRec Sid Auth WId) :=
  match v with
  | some (.att a) => some a
  | _ => none

/-- An association. -/
def assocOf (v : Option (Val Sid Auth WId UId)) : Option (AssocRec UId) :=
  match v with
  | some (.assoc a) => some a
  | _ => none

/-- The head. -/
def headOf (v : Option (Val Sid Auth WId UId)) : Option (Id × Nat) :=
  match v with
  | some (.head v η) => some (v, η)
  | _ => none

/-- An attempt status. -/
def statusOf (v : Option (Val Sid Auth WId UId)) : Option Status :=
  match v with
  | some (.status st) => some st
  | _ => none

/-- A staging mark: an attempt (`ptr x`) or a User connection (`conn κ`). -/
inductive Mark where
  | att (x : Id)
  | conn (κ : Id)
  deriving DecidableEq

def markOf (v : Option (Val Sid Auth WId UId)) : Option Mark :=
  match v with
  | some (.ptr x) => some (.att x)
  | some (.conn κ) => some (.conn κ)
  | _ => none

/-- A pointer. -/
def ptrOf (v : Option (Val Sid Auth WId UId)) : Option Id :=
  match v with
  | some (.ptr v) => some v
  | _ => none

/-- A blob. -/
def blobOf (v : Option (Val Sid Auth WId UId)) : Option Blob :=
  match v with
  | some (.blob b) => some b
  | _ => none

end Entelia.Engine
