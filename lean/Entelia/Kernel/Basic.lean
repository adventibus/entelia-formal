/-
  Entelia Kernel — data, references, results, records, model
  Source: `spec/kernel.md` §1 (K1.1–K1.5), §2 (K2.1–K2.2), §6 (K6.2).

  Abstract parameters of every definition:
  - `U E C`: the Foundation's occurrence labels, channel names and payload monoid;
  - `Sid`: specification identifiers; `Auth`: authority values; `Name`: registry names.
  A `KernelModel` fixes the common computation `ℓ`, the envelope encoding, the specification
  family, the policy parameters and the genesis state.
-/

import Entelia.Kernel.Witness

namespace Entelia.Kernel

open Entelia.Foundation

/-! ## References (K2.2) -/

/-- Event tags of K2.2. -/
inductive Tag where
  | creation | registration | request | issuance | control | service | bind | chan
  deriving DecidableEq, Repr

/-- K2.2: `Ref = (η, i, τ)` — generation, journal index (from 1), tag. -/
structure EventRef where
  gen : Nat
  idx : Nat
  tag : Tag
  deriving DecidableEq, Repr

/-- Creation reference: a genesis executor or a creation event. -/
inductive CreRef where
  | genesis (k : Nat)
  | event (r : EventRef)
  deriving DecidableEq, Repr

namespace CreRef
/-- `gen_ω`. -/
def omega : CreRef := .genesis 0
/-- `gen_ρ`. -/
def rho : CreRef := .genesis 1
end CreRef

/-- The control reference of a creation (same event, tag `control`); genesis has none. -/
def ctlRef : CreRef → Option EventRef
  | .event r => some { r with tag := .control }
  | .genesis _ => none

/-- A grant is identified by its issuance event, not by its value (K2.5). -/
inductive GrantId where
  | genesis (k : Nat)
  | issued (r : EventRef)
  deriving DecidableEq, Repr

/-! ## Executor data and specifications (K1.1, K1.2) -/

/-- K1.1: `d = (s, α, cre, b)`. -/
structure Envelope (Sid Auth C : Type) where
  s : Sid
  α : Auth
  cre : CreRef
  b : C

/-- K1.2 roles. -/
inductive Role where
  | provider | issuer | root
  deriving DecidableEq, Repr

/-- Request operations (K2.4, K3.2, K4.4, K4.5). Content is read from the journal record. -/
inductive ReqOp (Sid Name C : Type) where
  /-- Provide `s'` with argument `v0`; `service` = β; optional publication name (RegisterNew). -/
  | provide (s' : Sid) (v0 : C) (service : Bool) (name : Option Name)
  /-- Registration-specific binding. -/
  | bind (n : Name) (reg : EventRef)
  | publish (n : Name) (cre : CreRef)
  | unpublish (n : Name)
  | endorse (cre : CreRef)
  /-- Application request handled by the target's own specification. -/
  | app (v : C)

/-- A request declared by an ordinary commit: written to `via`, or kept as a self-request. -/
structure ReqDecl (E Sid Name C : Type) where
  via : Option (Ref E)
  op : ReqOp Sid Name C

/-- Issuance subject (K2.5). -/
inductive Subject (Sid : Type) where
  | request (rq : EventRef) (s' : Sid)
  | holder (cre : CreRef)

/-- The endpoint move of a `move` commit: one Duplicate or one Transfer (K5.2). -/
inductive MoveCmd (E : Type) where
  | dup (q : Ref E) (σ : Sign)
  | xfer (p q : Ref E)

/-- K1.2 result kinds. Request-driven kinds carry only the request reference; their content
    comes from `RequestInfo`. `absorb` is Root's participant kind in termination (K5.4). -/
inductive Kind (E Sid Auth Name C : Type) where
  | ord (req : Option (ReqDecl E Sid Name C))
  | move (cmd : MoveCmd E)
  | close (e : E)
  | issue (subj : Subject Sid) (α : Auth)
  | revoke (g : EventRef)
  | prov (rq : EventRef) (g : EventRef) (b0 : C)
  | rej (rq : EventRef) (reason : C)
  | publish (rq : EventRef)
  | unpublish (rq : EventRef)
  | endorse (rq : EventRef)
  | bind (rq : EventRef)
  | term
  | absorb (cre : CreRef)

/-- Selected inputs / outputs: finite maps from owned endpoints to values. -/
abbrev IO (E C : Type) := List (Ref E × C)

/-- K1.2: `s = (B_s, I_s, ⇝_s, role_s)`, with `(b, V) ⇝_s (b', W, κ)`. -/
structure Spec (E Sid Auth Name C : Type) where
  B : C → Prop
  I : C → Prop
  step : C → IO E C → C → IO E C → Kind E Sid Auth Name C → Prop
  roles : Role → Prop

/-- K1.5: a result (instantiated, or a proposal before `inst`). -/
structure Result (E Sid Auth Name C : Type) where
  cre : CreRef
  V : IO E C
  b' : C
  W : IO E C
  kind : Kind E Sid Auth Name C

/-- Recorded request (K2.3): sender, target, content. -/
structure ReqInfo (Sid Name C : Type) where
  requester : CreRef
  target : CreRef
  op : ReqOp Sid Name C

/-- K2.1 `γ`: participants, allocated channel names by tag, recorded request. -/
structure Gamma (E Sid Name C : Type) where
  participants : List CreRef
  chans : List (Tag × E)
  req : Option (ReqInfo Sid Name C)

/-- K6.2: record `j = (η_j, r_j, w_j, γ_j)`; the operation is `r_j.kind`, the initiator `r_j.cre`. -/
structure Record (U E Sid Auth Name C : Type) where
  gen : Nat
  r : Result E Sid Auth Name C
  w : List (TStep U E C)
  γ : Gamma E Sid Name C

/-- Authorization actions (K2.5). -/
inductive Action (Sid Name : Type) where
  | request (s' : Sid)
  | provide (s' : Sid)
  | register (s' : Sid)
  | publish (n : Name)
  | unpublish (n : Name)
  | endorse
  | bind (n : Name) (reg : EventRef)
  | operate
  | move

/-! ## Model and state (K0.1, K1.4) -/

/-- A Kernel model: one compatible `M5` instance plus specifications, policy and genesis. -/
structure KernelModel (U E C Sid Auth Name : Type) [CommMonoid C] where
  /-- Common private computation relation of the `M5` instance. -/
  ℓ : C → C → Prop
  /-- Injective envelope encoding (K1.1). -/
  enc : Envelope Sid Auth C → C
  /-- Placeholder substitution in data: replaces each placeholder by the reference of its tag. -/
  subst : (Tag → EventRef) → C → C
  /-- Protocol messages (K1.6 `W_proto`). -/
  msgSuccess : EventRef → CreRef → Option EventRef → C
  msgReject : EventRef → C → C
  msgBound : EventRef → EventRef → Option CreRef → C
  /-- Request message written to `via` by an ordinary commit that declares request `rq` (K2.4). -/
  msgRequest : EventRef → ReqOp Sid Name C → C
  /-- Specification family. -/
  spec : Sid → Spec E Sid Auth Name C
  /-- Root's registry, read from Root's specification state (K4.3). -/
  registry : C → Name → Option (CreRef × EventRef)
  /-- Policy parameters (K2.5). -/
  permits : Auth → Action Sid Name → Prop
  accepts : Sid → Action Sid Name → Prop
  revokeOK : List (Record U E Sid Auth Name C) → CreRef → EventRef → Prop
  /-- Recovery authorization (K7.2). -/
  recoveryAuthorized : List (Record U E Sid Auth Name C) → Nat → Prop
  /-- Genesis (K4.1): initial state, boundary channel, genesis grants with holders, trusted issuers. -/
  M0 : RawState4 U E C
  boundary : E
  grants0 : List (Auth × CreRef)
  trusted0 : List CreRef

/-- K1.4: Kernel state `k = (M, J, η)`. -/
structure KState (U E C Sid Auth Name : Type) where
  M : RawState4 U E C
  J : List (Record U E Sid Auth Name C)
  gen : Nat

variable {U E C Sid Auth Name : Type} [CommMonoid C]

/-- `k₀ = (M₀, [], 0)`. -/
def KernelModel.init (K : KernelModel U E C Sid Auth Name) : KState U E C Sid Auth Name :=
  ⟨K.M0, [], 0⟩

/-- `π_K(k) = M`. -/
def KState.proj (k : KState U E C Sid Auth Name) : RawState4 U E C := k.M

/-- K2.2: the reference of tag `τ` allocated by the next commit from `k`. -/
def KState.nextRef (k : KState U E C Sid Auth Name) (τ : Tag) : EventRef :=
  ⟨k.gen, k.J.length + 1, τ⟩

end Entelia.Kernel
