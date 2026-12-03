/-
  Entelia Engine — representation of the Kernel state in the Store
  Source: `spec/engine.md` E2.3, E2.4.

  - `resolve s : PVal → Bag` maps a physical value to a logical one by replacing each object
    identifier with the object's content; trees are read node by node, to their depth.
  - `chain s fuel v` follows parent pointers from version `v` to the genesis version, checking
    depths; `decode K s` is the Kernel state the Store represents: the records along the
    head's chain, resolved, their replay, and the head's generation:
      `Decode_K(s) = (replay(J(v)), J(v), η)`  with  `head = (v, η)`.
    The state is replayed from the records; the Indexer's cache is a separate, checked copy.
  - `SValid` collects the representation invariants: the head decodes; the `pos` invariant;
    named objects exist; reference counts are exact; the Indexer's cache agrees (a parameter).
-/

import Entelia.Engine.Store
import Entelia.Kernel.Commit

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type} [DecidableEq Sid] [DecidableEq Auth]

local notation "St" => Store Sid Auth WId UId
local notation "KM" => KernelModel Id Id (Bag Sid Auth) Sid Auth Nat
local notation "KSt" => KState Id Id (Bag Sid Auth) Sid Auth Nat

/-! ## Resolving physical values -/

/-- The content of object `o`; an absent object reads as empty (never, in a valid Store). -/
def content (s : St) (o : Id) : Blob := (blobOf (s (.obj o))).getD []

/-- Rows as a logical value. -/
def rowsBag (s : St) : List (PAtom Sid Auth × Nat) → Bag Sid Auth
  | [] => 0
  | (a, k) :: rs => Bag.single (a.mapB (content s)) k + rowsBag s rs

/-- A tree of nodes as a logical value, to depth `fuel`. -/
def treeBag (s : St) : Nat → NodeId → Bag Sid Auth
  | 0, _ => 0
  | f + 1, z =>
    match s (.node z) with
    | some (.node (.leaf rs)) => rowsBag s rs
    | some (.node (.inner cs)) => cs.foldr (fun c acc => treeBag s f c + acc) 0
    | _ => 0

/-- `resolve`: physical value to logical value. -/
def resolve (s : St) : PVal Sid Auth → Bag Sid Auth
  | .rows rs => rowsBag s rs
  | .tree z d => treeBag s (d + 1) z

/-! ## Objects a physical value names -/

def rowsObjs (rs : List (PAtom Sid Auth × Nat)) : List Id :=
  rs.flatMap fun r => r.1.blobs

/-- Objects named by a tree, to depth `fuel`. -/
def treeObjs (s : St) : Nat → NodeId → List Id
  | 0, _ => []
  | f + 1, z =>
    match s (.node z) with
    | some (.node (.leaf rs)) => rowsObjs rs
    | some (.node (.inner cs)) => cs.flatMap (treeObjs s f)
    | _ => []

def pvalObjs (s : St) : PVal Sid Auth → List Id
  | .rows rs => rowsObjs rs
  | .tree z d => treeObjs s (d + 1) z

/-- The physical values a record contains. -/
def recVals (rec : PRec Sid Auth) : List (PVal Sid Auth) :=
  rec.r.V.map Prod.snd ++ [rec.r.b'] ++ rec.r.W.map Prod.snd ++
  (match rec.r.kind with
   | .ord (some d) => (match d.op with | .provide _ v0 _ _ => [v0] | .app v => [v] | _ => [])
   | .prov _ _ b0 => [b0]
   | .rej _ v => [v]
   | _ => []) ++
  rec.w.flatMap (fun
    | .comp _ d' => [d']
    | .write _ d v => [d, v]
    | .read _ u v => [u, v]
    | .spawn _ _ v _ _ => [v]
    | _ => []) ++
  (match rec.γ.req with
   | some i => (match i.op with | .provide _ v0 _ _ => [v0] | .app v => [v] | _ => [])
   | none => [])

/-- Objects a record names. -/
def recObjs (s : St) (rec : PRec Sid Auth) : List Id :=
  (recVals rec).flatMap (pvalObjs s)

/-- Objects a context names. -/
def ctxObjs (s : St) (c : Ctx Sid Auth) : List Id :=
  pvalObjs s c.b ++ c.win.flatMap fun r => r.atom.blobs

/-! ## Versions and decoding -/

/-- The chain of versions from the genesis version to `v`, checking that each version is one
    deeper than its parent and that only the genesis version has no record. -/
def chain (s : St) : Nat → Id → Option (List (Id × VerRec Sid Auth))
  | 0, _ => none
  | f + 1, v =>
    match verOf (s (.ver v)) with
    | none => none
    | some r =>
      match r.parent with
      | none => if r.depth = 0 ∧ r.record.isNone then some [(v, r)] else none
      | some p =>
        match chain s f p with
        | none => none
        | some l => if l.length = r.depth ∧ r.record.isSome then some (l ++ [(v, r)]) else none

/-- The head's chain. -/
def headChain (s : St) : Option (Nat × List (Id × VerRec Sid Auth)) :=
  match headOf (s .head) with
  | none => none
  | some (v, η) =>
    match verOf (s (.ver v)) with
    | none => none
    | some r => (chain s (r.depth + 1) v).map fun l => (η, l)

/-- The physical journal of a chain. -/
def chainRecs (l : List (Id × VerRec Sid Auth)) : List (PRec Sid Auth) :=
  l.filterMap fun e => e.2.record

/-- E2.4: `Decode_K(s)`. -/
def decode (K : KM) (s : St) : Option KSt :=
  (headChain s).map fun (η, l) =>
    let J := (chainRecs l).map (Record.mapH (resolve s))
    ⟨replay K J, J, η⟩

/-! ## Representation invariants (E2.4) -/

/-- The `pos` invariant: `pos n` names the head's ancestor at depth `n`. -/
def PosOK (s : St) : Prop :=
  ∀ η l, headChain s = some (η, l) →
    ∀ (n : Nat) (h : n < l.length), ptrOf (s (.pos n)) = some (l[n]'h).1

/-- Store keys referring to object `o`: versions naming it and attempts pinning it. -/
def refersTo (s : St) (o : Id) : Key → Bool
  | .ver v => match verOf (s (.ver v)) with | some r => r.objs.contains o | none => false
  | .att x =>
    match attOf (s (.att x)), statusOf (s (.ast x)) with
    | some a, some st => decide (st ≠ .released) && a.objs.contains o
    | _, _ => false
  | _ => false

/-- A duplicate-free list of keys containing every present key. -/
def Support (s : St) (ks : List Key) : Prop :=
  ks.Nodup ∧ ∀ k, s k ≠ none → k ∈ ks

/-- Objects: every object a version or an unreleased attempt names exists; versions list the
    objects their records name, attempts the objects their contexts name; staged objects exist;
    reference counts equal the number of referring keys. -/
def ObjsOK (s : St) : Prop :=
  (∀ v r, verOf (s (.ver v)) = some r →
    (∀ rec, r.record = some rec → ∀ o ∈ recObjs s rec, o ∈ r.objs) ∧
    ∀ o ∈ r.objs, (blobOf (s (.obj o))).isSome) ∧
  (∀ x a, attOf (s (.att x)) = some a → (statusOf (s (.ast x))).isSome ∧
    (∀ o ∈ ctxObjs s a.ctx, o ∈ a.objs) ∧
    (statusOf (s (.ast x)) ≠ some .released → ∀ o ∈ a.objs, (blobOf (s (.obj o))).isSome)) ∧
  (∀ o m, markOf (s (.stage o)) = some m → (blobOf (s (.obj o))).isSome ∧ cnt (s (.rc o)) = 0) ∧
  ∃ ks, Support s ks ∧ ∀ o, cnt (s (.rc o)) = (ks.filter (refersTo s o)).length

/-- E2.4: `S_valid`, given the Indexer's cache invariant. -/
def SValid (K : KM) (cacheOK : St → Prop) (s : St) : Prop :=
  (∃ k, decode K s = some k) ∧ PosOK s ∧ ObjsOK s ∧ cacheOK s

/-! ## The genesis Store -/

/-- The genesis version's identifier. Engine identifiers start at sequence number 1. -/
def genesisId : Id := (0, 0)

/-- The genesis Store: head, `pos 0` and the genesis version, plus the Indexer's initial cache
    nodes `(genesis, i)` with their root. -/
def genesisStore (idx0 : Option NodeId) (cache0 : List (Nat × Node Sid Auth)) : St :=
  update (fun _ => none)
    ([(.head, some (.head genesisId 0)), (.pos 0, some (.ptr genesisId)),
      (.ver genesisId, some (.ver ⟨none, 0, none, idx0, [], none, none⟩))] ++
     cache0.map fun (i, n) => (.node (genesisId, i), some (.node n)))

/-- The genesis Store decodes to the Kernel's initial state `k₀`. -/
theorem decode_genesis (K : KM) (idx0 : Option NodeId) (cache0 : List (Nat × Node Sid Auth)) :
    decode K (genesisStore (WId := WId) (UId := UId) idx0 cache0) = some K.init := by
  simp [decode, headChain, genesisStore, update, headOf, verOf, chain, chainRecs,
    KernelModel.init, replay]

end Entelia.Engine
