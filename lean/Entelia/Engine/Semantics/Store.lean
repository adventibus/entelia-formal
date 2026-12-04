/-
  Entelia Engine — abstract semantics: the abstract Store and the messages
  Source: `spec/engine.md` E10.2, E10.4.

  The abstract Engine runs on the general machine of §1 (`Machine`), whose transactions are
  generic in keys and values. Its Store holds logical data only:
  - `kst ↦ k`: the committed Kernel state `(M, J, gen)`, one logical value;
  - `head ↦ τ`: the snapshot token `τ(k) = (|J|, gen)`. A commit raises `|J|` at the same
    generation (`tok_commit`) and a restore raises the generation (`tok_restore`), so the token
    never repeats along a run, and `head = τ` at application means the Kernel state read;
  - `att x ↦ f(x)`, `ast x ↦ status`: attempts with their job, Worker and logical context;
  - `assoc κ ↦ (user, endpoint, allocation, operator)`: User connections.
  There are no object identifiers, versions, tree nodes, reference counts or caches: these
  belong to the concrete level (§2–§7), which refines this one (E10.7).

  Messages are the core Worker interface `Execute(x, c)`, `Result(x, r, ev)`, `Fail(x)`, the
  advisory `Busy` and `Outcome`, and the Engine–User API of E6.1.
-/

import Entelia.Engine.Machine
import Entelia.Engine.Data
import Entelia.Kernel.Commit

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable (Sid Auth WId UId : Type)

/-- Logical Kernel states, results and records of the Engine's instance. -/
abbrev KSt := KState Id Id (Bag Sid Auth) Sid Auth Nat
abbrev LRes := Result Id Sid Auth Nat (Bag Sid Auth)
abbrev LRec := Record Id Id Sid Auth Nat (Bag Sid Auth)

/-- The snapshot token of a Kernel state: journal length and generation. -/
def tok {Sid Auth : Type} (k : KSt Sid Auth) : Nat × Nat := (k.J.length, k.gen)

/-- A stamp: a journal position and the generation of the record there (`0` at genesis).
    Records carry the generation they were committed in, so a stamp names one record across
    restores: a record committed in a discarded branch at the same position has another
    generation. -/
abbrev Stamp := Nat × Nat

/-- E10.4: a logical context: the token of the state it was built from, the executor's
    envelope, its endpoints with their allocating references, and the window, a bag per
    endpoint. -/
structure LCtx where
  tok : Nat × Nat
  env : Envelope Sid Auth (Bag Sid Auth)
  eps : List (Ref Id × EventRef)
  win : List (Ref Id × Bag Sid Auth)

/-- Attempt status. Attempts are never released at this level: there is nothing to unpin. -/
inductive Status where
  | active | committed | failed
  deriving DecidableEq

/-- `f(x) = (j, k, c)`: the job `(cre_a, ν_a)`, the Worker and the context. Immutable. -/
structure LAtt where
  job : CreRef × Stamp
  worker : WId
  ctx : LCtx Sid Auth

/-- E6.1: a connection's association. -/
structure LAssoc where
  user : UId
  p : Ref Id
  χ : EventRef
  operator : Bool

/-- Abstract Store keys (E10.2). -/
inductive Key where
  | kst
  | head
  | att (x : Id)
  | ast (x : Id)
  | assoc (κ : Id)
  deriving DecidableEq

/-- Abstract Store values. `closed` is the tombstone of a closed connection. -/
inductive Val where
  | kst (k : KSt Sid Auth)
  | tok (n η : Nat)
  | att (a : LAtt Sid Auth WId)
  | status (st : Status)
  | assoc (a : LAssoc UId)
  | closed

/-- The abstract Store state. -/
abbrev AStore := Key → Option (Val Sid Auth WId UId)

/-- Evidence of a result: authority witnesses and a certificate. -/
structure Ev where
  grants : List GrantId
  cert : Blob

/-- Outcome reported to a Worker (advisory). -/
inductive Outcome where
  | committed | failed | unknown

/-- Messages: the core Worker interface (E10.4) and the Engine–User API (E6.1). -/
inductive Msg where
  | execute (x : Id) (c : LCtx Sid Auth)
  | result (x : Id) (r : LRes Sid Auth) (ev : Ev)
  | fail (x : Id)
  | busy (x : Id)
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

/-- Machines: one Engine, Workers, Users. -/
inductive Mid where
  | engine
  | worker (k : WId)
  | user (l : UId)
  deriving DecidableEq

/-- Store request tags: `(incarnation, sequence number)`. -/
abbrev RTag := Nat × Nat

abbrev RContent := Content (Msg Sid Auth) RTag Key (Val Sid Auth WId UId)
abbrev RMachine := Machine (Mid WId UId) (Msg Sid Auth) RTag Key (Val Sid Auth WId UId)

variable {Sid Auth WId UId}

/-! ## Reading values -/

def kstOf : Option (Val Sid Auth WId UId) → Option (KSt Sid Auth)
  | some (.kst k) => some k
  | _ => none

def tokOf : Option (Val Sid Auth WId UId) → Option (Nat × Nat)
  | some (.tok n η) => some (n, η)
  | _ => none

def attOf : Option (Val Sid Auth WId UId) → Option (LAtt Sid Auth WId)
  | some (.att a) => some a
  | _ => none

def statusOf : Option (Val Sid Auth WId UId) → Option Status
  | some (.status st) => some st
  | _ => none

def assocOf : Option (Val Sid Auth WId UId) → Option (LAssoc UId)
  | some (.assoc a) => some a
  | _ => none

/-- The Store value of a token. -/
def tokVal (τ : Nat × Nat) : Val Sid Auth WId UId := .tok τ.1 τ.2

/-- The genesis Store: the initial Kernel state and its token; no attempt, no connection. -/
def genesis (k₀ : KSt Sid Auth) : AStore Sid Auth WId UId
  | .kst => some (.kst k₀)
  | .head => some (tokVal (tok k₀))
  | _ => none

/-! ## The token never repeats -/

local notation "KM" => KernelModel Id Id (Bag Sid Auth) Sid Auth Nat

variable [DecidableEq Sid] [DecidableEq Auth]

/-- A commit extends the journal by one record at the same generation. -/
theorem tok_commit {K : KM} {k k' : KSt Sid Auth} {rp : LRes Sid Auth} (h : CommitOf K k rp k') :
    tok k' = (k.J.length + 1, k.gen) := by
  cases h
  simp [tok]

/-- A restore raises the generation. -/
theorem tok_restore {K : KM} {k k' : KSt Sid Auth} (h : Restore K k k') :
    (tok k').2 = (tok k).2 + 1 := by
  cases h
  rfl

/-- Tokens are ordered lexicographically: generation first, then journal length. -/
def TokLt (τ τ' : Nat × Nat) : Prop := τ.2 < τ'.2 ∨ (τ.2 = τ'.2 ∧ τ.1 < τ'.1)

/-- Every Kernel step strictly raises the token, so a token is never seen twice along a run of
    Kernel steps. -/
theorem tok_step {K : KM} {k k' : KSt Sid Auth} (h : KStep K k k') : TokLt (tok k) (tok k') := by
  rcases h with ⟨rp, hc⟩ | hr
  · rw [tok_commit hc]; exact .inr ⟨rfl, by simp [tok]⟩
  · exact .inl (by rw [tok_restore hr]; omega)

end Entelia.Engine.Semantics
