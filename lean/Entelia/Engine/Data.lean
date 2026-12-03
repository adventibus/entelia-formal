/-
  Entelia Engine — the Engine's Kernel instance: logical data and physical values
  Source: `spec/engine.md` E2.2.

  Logical and physical data are separate:
  - **Logical data** are the Kernel's payloads. `Bag` is the multisets of atoms (`Atom → ℕ`,
    added pointwise). An atom is an envelope header, a lifted atom of private data, an opaque
    blob, a reference, a placeholder, a registry slot or a protocol field. The encoding
    `enc (s, α, cre, b) = [hdr s α cre] + priv(b)` is a fixed function and is injective
    (`enc_injective`). No object identifier occurs in logical data.
  - **Physical values** are what the Store holds: rows of atoms whose blobs are object
    identifiers (`PAtom`), inline or in a tree of Store nodes (`PVal`). The map from physical
    to logical values is `Representation.resolve`, which replaces each object identifier by the
    object's content. Equal content under different identifiers resolves to the same logical
    value.

  Kernel names: occurrences and channels are identifiers `Id = ℕ × ℕ` (incarnation, sequence
  number), registry names are `ℕ`, blobs are `Blob = List ℕ`.
-/

import Entelia.Kernel.Basic

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

/-- Identifiers: `(incarnation, sequence number)` of the Engine incarnation that allocated
    them. Unique without any Store counter (E2.2). -/
abbrev Id := Nat × Nat

/-- Opaque application data. -/
abbrev Blob := List Nat

instance : Infinite Id where
  exists_not_mem l := by
    obtain ⟨n, hn⟩ := Infinite.exists_not_mem (l.map Prod.fst)
    exact ⟨(n, 0), fun h => hn (List.mem_map.mpr ⟨_, h, rfl⟩)⟩

/-! ## Atoms -/

/-- Atoms over blob type `B`. Logical atoms have `B = Blob`; physical atoms have `B = Id`
    (object identifiers). -/
inductive Atom (Sid Auth B : Type) where
  /-- Envelope header `(s, α, cre)` (K1.1). -/
  | hdr (s : Sid) (α : Auth) (cre : CreRef)
  /-- An atom of an envelope's private data. -/
  | priv (a : Atom Sid Auth B)
  /-- Field `i` of a protocol message or request. -/
  | field (i : Nat) (a : Atom Sid Auth B)
  /-- Opaque data. -/
  | blob (b : B)
  /-- A reference as data. -/
  | ref (r : EventRef)
  /-- A creation reference as data. -/
  | cre (c : CreRef)
  /-- A specification identifier as data. -/
  | sid (s : Sid)
  /-- A registry name as data. -/
  | name (n : Nat)
  /-- Placeholder of tag `τ` (K1.5). -/
  | ph (τ : Tag)
  /-- Registry slot `j` of name `n`; its multiplicity is the slot's value (K4.3). -/
  | reg (n : Nat) (j : Nat)
  /-- Protocol constant `k`. -/
  | proto (k : Nat)
  deriving DecidableEq

namespace Atom
variable {Sid Auth B B' : Type}

/-- Change the blob type. -/
def mapB (f : B → B') : Atom Sid Auth B → Atom Sid Auth B'
  | hdr s α c => hdr s α c
  | priv a => priv (mapB f a)
  | field i a => field i (mapB f a)
  | blob b => blob (f b)
  | ref r => ref r
  | cre c => cre c
  | sid s => sid s
  | name n => name n
  | ph τ => ph τ
  | reg n j => reg n j
  | proto k => proto k

/-- Blobs an atom names. -/
def blobs : Atom Sid Auth B → List B
  | priv a | field _ a => blobs a
  | blob b => [b]
  | _ => []

end Atom

/-! ## Logical payloads -/

/-- Logical payloads: multisets of atoms. -/
abbrev Bag (Sid Auth : Type) := Atom Sid Auth Blob → Nat

section Bag
variable {Sid Auth : Type} [DecidableEq Sid] [DecidableEq Auth]

instance : CommMonoid (Bag Sid Auth) where
  zero := fun _ => 0
  add f g := fun i => f i + g i
  add_zero _ := rfl
  zero_add f := funext fun i => Nat.zero_add (f i)
  add_comm f g := funext fun i => Nat.add_comm (f i) (g i)
  add_assoc f g h := funext fun i => Nat.add_assoc (f i) (g i) (h i)

@[simp] theorem Bag.add_apply (f g : Bag Sid Auth) (a : Atom Sid Auth Blob) :
    (f + g) a = f a + g a := rfl
@[simp] theorem Bag.zero_apply (a : Atom Sid Auth Blob) : (0 : Bag Sid Auth) a = 0 := rfl

/-- `[a]`, multiplicity `k`. -/
def Bag.single (a : Atom Sid Auth Blob) (k : Nat := 1) : Bag Sid Auth :=
  fun x => if x = a then k else 0

/-- Lift a value into envelope private data: `a ↦ priv a`. -/
def Bag.liftPriv (b : Bag Sid Auth) : Bag Sid Auth
  | .priv a => b a
  | _ => 0

/-- Lift a value into field `i`: `a ↦ field i a`. -/
def Bag.liftField (i : Nat) (b : Bag Sid Auth) : Bag Sid Auth
  | .field j a => if j = i then b a else 0
  | _ => 0

/-- K1.1: `enc (s, α, cre, b) = [hdr s α cre] + priv(b)`. -/
def enc (d : Envelope Sid Auth (Bag Sid Auth)) : Bag Sid Auth :=
  Bag.single (.hdr d.s d.α d.cre) + Bag.liftPriv d.b

/-- The envelope encoding is injective (the Kernel model contract). -/
theorem enc_injective : Function.Injective (enc (Sid := Sid) (Auth := Auth)) := by
  intro d d' h
  have hh : (Atom.hdr d.s d.α d.cre : Atom Sid Auth Blob) = .hdr d'.s d'.α d'.cre := by
    have := congrFun h (.hdr d.s d.α d.cre)
    simp only [enc, Bag.add_apply, Bag.single, Bag.liftPriv, ite_true] at this
    by_cases heq : (Atom.hdr d.s d.α d.cre : Atom Sid Auth Blob) = .hdr d'.s d'.α d'.cre
    · exact heq
    · simp only [heq, ite_false] at this; exact absurd this (by decide)
  have hb : d.b = d'.b := funext fun a => by
    have := congrFun h (.priv a)
    simpa [enc, Bag.single, Bag.liftPriv] using this
  cases d; cases d'
  cases hh
  simp only at hb
  subst hb
  rfl

/-- Sum over the eight tags. -/
def tagSum (g : Tag → Nat) : Nat :=
  g .creation + g .registration + g .request + g .issuance + g .control + g .service +
    g .bind + g .chan

/-- K1.5: replace each top-level placeholder `ph τ` by `ref (f τ)`. -/
def subst (f : Tag → EventRef) (b : Bag Sid Auth) : Bag Sid Auth
  | .ref r => b (.ref r) + tagSum (fun τ => if f τ = r then b (.ph τ) else 0)
  | .ph _ => 0
  | x => b x

/-- K4.3: the registry entry of name `n`, read from five slots (flag, creation generation and
    index, registration generation and index). -/
def registry (b : Bag Sid Auth) (n : Nat) : Option (CreRef × EventRef) :=
  if b (.reg n 0) = 0 then none
  else some (.event ⟨b (.reg n 1), b (.reg n 2), .creation⟩,
             ⟨b (.reg n 3), b (.reg n 4), .registration⟩)

/-- A request's content as data (K2.4). -/
def opBag : ReqOp Sid Nat (Bag Sid Auth) → Bag Sid Auth
  | .provide s' v0 svc nm =>
      Bag.single (.proto 10) + Bag.single (.sid s') + Bag.liftField 5 v0 +
        (if svc then Bag.single (.proto 11) else 0) +
        (match nm with | some n => Bag.single (.name n) | none => 0)
  | .bind n reg => Bag.single (.proto 12) + Bag.single (.name n) + Bag.single (.ref reg)
  | .publish n c => Bag.single (.proto 13) + Bag.single (.name n) + Bag.single (.cre c)
  | .unpublish n => Bag.single (.proto 14) + Bag.single (.name n)
  | .endorse c => Bag.single (.proto 15) + Bag.single (.cre c)
  | .app v => Bag.single (.proto 16) + Bag.liftField 5 v

/-- Optional reference as a field. -/
def optRef (i : Nat) : Option EventRef → Bag Sid Auth
  | some r => Bag.single (.field i (.ref r))
  | none => 0

/-- Protocol messages (K1.6): kind constant, request reference, then fields. -/
def msgSuccess (rq : EventRef) (c : CreRef) (ctl : Option EventRef) : Bag Sid Auth :=
  Bag.single (.proto 0) + Bag.single (.field 1 (.ref rq)) + Bag.single (.field 2 (.cre c)) +
    optRef 3 ctl

def msgReject (rq : EventRef) (reason : Bag Sid Auth) : Bag Sid Auth :=
  Bag.single (.proto 1) + Bag.single (.field 1 (.ref rq)) + Bag.liftField 2 reason

def msgBound (rq bnd : EventRef) (c : Option CreRef) : Bag Sid Auth :=
  Bag.single (.proto 2) + Bag.single (.field 1 (.ref rq)) + Bag.single (.field 2 (.ref bnd)) +
    (match c with | some c => Bag.single (.field 3 (.cre c)) | none => 0)

def msgRequest (rq : EventRef) (op : ReqOp Sid Nat (Bag Sid Auth)) : Bag Sid Auth :=
  Bag.single (.proto 3) + Bag.single (.field 1 (.ref rq)) + Bag.liftField 2 (opBag op)

end Bag

/-! ## The Engine's Kernel instance -/

/-- The parameters of the Engine's Kernel instance that the Engine does not fix: computation,
    specifications, policy and genesis. -/
structure KParams (Sid Auth : Type) [DecidableEq Sid] [DecidableEq Auth] where
  ℓ : Bag Sid Auth → Bag Sid Auth → Prop
  spec : Sid → Spec Id Sid Auth Nat (Bag Sid Auth)
  permits : Auth → Action Sid Nat → Prop
  accepts : Sid → Action Sid Nat → Prop
  revokeOK : List (Record Id Id Sid Auth Nat (Bag Sid Auth)) → CreRef → EventRef → Prop
  recoveryAuthorized : List (Record Id Id Sid Auth Nat (Bag Sid Auth)) → Nat → Prop
  M0 : RawState4 Id Id (Bag Sid Auth)
  boundary : Id
  grants0 : List (Auth × CreRef)
  trusted0 : List CreRef

variable {Sid Auth : Type} [DecidableEq Sid] [DecidableEq Auth]

/-- The Engine's Kernel model: fixed data functions, given parameters. -/
def KParams.model (P : KParams Sid Auth) : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat where
  ℓ := P.ℓ
  enc := enc
  subst := subst
  msgSuccess := msgSuccess
  msgReject := msgReject
  msgBound := msgBound
  msgRequest := msgRequest
  spec := P.spec
  registry := registry
  permits := P.permits
  accepts := P.accepts
  revokeOK := P.revokeOK
  recoveryAuthorized := P.recoveryAuthorized
  M0 := P.M0
  boundary := P.boundary
  grants0 := P.grants0
  trusted0 := P.trusted0

/-! ## Physical values -/

/-- Physical atoms: blobs are object identifiers. -/
abbrev PAtom (Sid Auth : Type) := Atom Sid Auth Id

/-- Tree node identifiers: the version that created the node and an index. A commit creating
    version `v'` writes nodes `(v', i)` only, so nodes are fresh by construction. -/
abbrev NodeId := Id × Nat

/-- Physical values: rows with multiplicities, inline or in a tree of Store nodes with its
    depth. -/
inductive PVal (Sid Auth : Type) where
  | rows (rs : List (PAtom Sid Auth × Nat))
  | tree (root : NodeId) (depth : Nat)

/-! ## Changing the payload type of Kernel records -/

section MapC
variable {E C C' : Type} (f : C → C')

def _root_.Entelia.Kernel.ReqOp.mapH : ReqOp Sid Nat C → ReqOp Sid Nat C'
  | .provide s' v0 svc nm => .provide s' (f v0) svc nm
  | .bind n reg => .bind n reg
  | .publish n c => .publish n c
  | .unpublish n => .unpublish n
  | .endorse c => .endorse c
  | .app v => .app (f v)

def _root_.Entelia.Kernel.Kind.mapH : Kind E Sid Auth Nat C → Kind E Sid Auth Nat C'
  | .ord req => .ord (req.map fun d => ⟨d.via, d.op.mapH f⟩)
  | .move cmd => .move cmd
  | .close e => .close e
  | .issue subj α => .issue subj α
  | .revoke g => .revoke g
  | .prov rq g b0 => .prov rq g (f b0)
  | .rej rq reason => .rej rq (f reason)
  | .publish rq => .publish rq
  | .unpublish rq => .unpublish rq
  | .endorse rq => .endorse rq
  | .bind rq => .bind rq
  | .term => .term
  | .absorb c => .absorb c

def _root_.Entelia.Kernel.Result.mapH (r : Result E Sid Auth Nat C) : Result E Sid Auth Nat C' :=
  ⟨r.cre, r.V.map fun pv => (pv.1, f pv.2), f r.b', r.W.map fun pv => (pv.1, f pv.2),
   r.kind.mapH f⟩

def _root_.Entelia.Kernel.TStep.mapH {U : Type} : TStep U E C → TStep U E C'
  | .comp a d' => .comp a (f d')
  | .write p d v => .write p (f d) (f v)
  | .read p u v => .read p (f u) (f v)
  | .spawn a b v e σ => .spawn a b (f v) e σ
  | .dup a b q e σ => .dup a b q e σ
  | .xfer p q b => .xfer p q b
  | .redc e => .redc e
  | .rede a => .rede a

def _root_.Entelia.Kernel.Gamma.mapH (γ : Gamma E Sid Nat C) : Gamma E Sid Nat C' :=
  ⟨γ.participants, γ.chans, γ.req.map fun i => ⟨i.requester, i.target, i.op.mapH f⟩⟩

def _root_.Entelia.Kernel.Record.mapH {U : Type} (rec : Record U E Sid Auth Nat C) : Record U E Sid Auth Nat C' :=
  ⟨rec.gen, rec.r.mapH f, rec.w.map (TStep.mapH f), rec.γ.mapH f⟩

end MapC

end Entelia.Engine
