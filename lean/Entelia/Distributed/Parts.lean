/-
  Entelia DEM — parts of a representation (`spec/distributed.md` D14)

  A part is the information a party holds of a representation: resources (channels and
  executor names of the resource state, with their identities and declarations), the endpoint
  sets of some executor names, the rights and arrivals of some executor identities, and some
  right identities. Two representations agree on a part when they agree on that information.
  Positions (the current length, the saved summaries, the observation positions of rights and
  the record index inside allocated identities) are kept apart from parts: they are fixed by
  the order of records, and each transition states which it reads.
  No state, transition or label is added; the DEM's transitions are those of `RepStep`.
-/

import Entelia.Distributed.Representation
import Entelia.Execution.Locality

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

/-- D14: a part: resources (`res`), the executor names whose endpoint sets it holds
    (`owners`), the executor identities whose rights it holds (`rights`), the arrivals of a right
    at the endpoints of a channel (`arrivals`), and the right identities whose issue it holds
    (`ids`). -/
structure Part (U E X : Type) where
  res : Domain U E
  owners : U → Prop
  rights : ExecutorIdentity U → Prop
  arrivals : ExecutorIdentity U → E → Prop
  ids : X → Prop

namespace Part

variable {U E X : Type}

/-- `P ⊆ Q`. -/
def Subset (P Q : Part U E X) : Prop :=
  P.res.Subset Q.res ∧ (∀ a, P.owners a → Q.owners a) ∧ (∀ c, P.rights c → Q.rights c) ∧
    (∀ c e, P.arrivals c e → Q.arrivals c e) ∧ ∀ x, P.ids x → Q.ids x

/-- `P ∩ Q = ∅`. -/
def Disjoint (P Q : Part U E X) : Prop :=
  P.res.Disjoint Q.res ∧ (∀ a, P.owners a → ¬ Q.owners a) ∧ (∀ c, P.rights c → ¬ Q.rights c) ∧
    (∀ c e, P.arrivals c e → ¬ Q.arrivals c e) ∧ ∀ x, P.ids x → ¬ Q.ids x

end Part

/-- D14: one item of information: a channel (its endpoints' owners and payloads, and its
    identity), an executor name (its data, identity and declaration), an executor name's endpoint
    set, a right, the arrivals of a right at a channel, or the issue of a right identity. -/
inductive PartItem (U E X : Type) where
  | channel (e : E)
  | executor (a : U)
  | owners (a : U)
  | right (c : ExecutorIdentity U)
  | arrivals (c : ExecutorIdentity U) (e : E)
  | issue (x : X)

namespace Part

variable {U E X : Type}

/-- The part holds the item. -/
def Holds (P : Part U E X) : PartItem U E X → Prop
  | .channel e => P.res.channels e
  | .executor a => P.res.executors a
  | .owners a => P.owners a
  | .right c => P.rights c
  | .arrivals c e => P.arrivals c e
  | .issue x => P.ids x

/-- The part holding exactly one item. -/
def single : PartItem U E X → Part U E X
  | .channel e => ⟨⟨fun f => f = e, fun _ => False⟩, fun _ => False, fun _ => False, fun _ _ => False, fun _ => False⟩
  | .executor a => ⟨⟨fun _ => False, fun b => b = a⟩, fun _ => False, fun _ => False, fun _ _ => False, fun _ => False⟩
  | .owners a => ⟨⟨fun _ => False, fun _ => False⟩, fun b => b = a, fun _ => False, fun _ _ => False, fun _ => False⟩
  | .right c => ⟨⟨fun _ => False, fun _ => False⟩, fun _ => False, fun d => d = c, fun _ _ => False, fun _ => False⟩
  | .arrivals c e => ⟨⟨fun _ => False, fun _ => False⟩, fun _ => False, fun _ => False,
      fun d f => d = c ∧ f = e, fun _ => False⟩
  | .issue x => ⟨⟨fun _ => False, fun _ => False⟩, fun _ => False, fun _ => False, fun _ _ => False, fun y => y = x⟩

end Part

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-- D14: two rights agree up to position: both absent, or the same holder, identity and number,
    and views that agree on what a Worker observes. -/
def RightAgree : Option (Right W X E C) → Option (Right W X E C) → Prop
  | none, none => True
  | some r1, some r2 => r1.holder = r2.holder ∧ r1.id = r2.id ∧ r1.count = r2.count ∧ r1.view.Agree r2.view
  | _, _ => False

/-- D14: `r ≈_P r'`: two representations agree on the part `P`. -/
structure Representation.AgreeOn (P : Part U E X) (r r' : Representation W X U E C) : Prop where
  resources : Execution.AgreeOn P.res r.current.M r'.current.M
  executors : ∀ a, P.res.executors a →
    r.current.identities.executor a = r'.current.identities.executor a ∧
      r.current.declarations a = r'.current.declarations a
  channels : ∀ e, P.res.channels e → r.current.identities.channel e = r'.current.identities.channel e
  owners : ∀ a, P.owners a → ∀ p, ownerOf r.current.M p = some a ↔ ownerOf r'.current.M p = some a
  rights : ∀ c, P.rights c → RightAgree (r.right c) (r'.right c)
  arrivals : ∀ c e, P.arrivals c e → ∀ s, r.arrivals c ⟨e, s⟩ = r'.arrivals c ⟨e, s⟩
  issued : ∀ x, P.ids x → (r.issued x ↔ r'.issued x)

/-- D14: positions are consistent: every held right was observed, and every channel allocated,
    no later than the current length. -/
structure Representation.WellPositioned (r : Representation W X U E C) : Prop where
  observed : ∀ c rt, r.right c = some rt → rt.observedAt ≤ r.current.length
  allocated : ∀ e g i n, r.current.identities.channel e = some (.allocated g i n) → i ≤ r.current.length

/-- The footprint of an execution: the footprints of its steps, each at the state before it. -/
def pathFootprint (M : RawState4 U E C) (w : List (GlobalStep U E C)) : Domain U E :=
  ⟨fun e => ∃ (k : Nat), ∃ t, w[k]? = some t ∧ (footprint (applyPath M (w.take k)) t).channels e,
   fun a => ∃ (k : Nat), ∃ t, w[k]? = some t ∧ (footprint (applyPath M (w.take k)) t).executors a⟩

/-- The changes of an execution: the changes of its steps, each at the state before it. -/
def pathChanges (M : RawState4 U E C) (w : List (GlobalStep U E C)) : Domain U E :=
  ⟨fun e => ∃ (k : Nat), ∃ t, w[k]? = some t ∧ (changes (applyPath M (w.take k)) t).channels e,
   fun a => ∃ (k : Nat), ∃ t, w[k]? = some t ∧ (changes (applyPath M (w.take k)) t).executors a⟩

/-- The executor names whose endpoint sets a step changes: the actor and the target of a spawn,
    a dup or a transfer, and the owners of a closed channel's endpoints. -/
def ownerChanges (M : RawState4 U E C) : GlobalStep U E C → U → Prop
  | .spawn a b _ _ _ => fun y => y = a ∨ y = b
  | .duplicate a b _ _ _ => fun y => y = a ∨ y = b
  | .transfer p _ b => fun y => ownerOf M p = some y ∨ y = b
  | .close e => fun y => ownerOf M ⟨e, .pos⟩ = some y ∨ ownerOf M ⟨e, .neg⟩ = some y
  | _ => fun _ => False

/-- The executor names whose endpoint sets an execution changes. -/
def pathOwnerChanges (M : RawState4 U E C) (w : List (GlobalStep U E C)) : U → Prop :=
  fun y => ∃ (k : Nat), ∃ t, w[k]? = some t ∧ ownerChanges (applyPath M (w.take k)) t y

/-- An execution allocates: it has a spawn or a dup. Allocated identities carry the position of
    their record. -/
def PathAllocates (w : List (GlobalStep U E C)) : Prop :=
  ∃ t ∈ w, (∃ a b v e σ, t = GlobalStep.spawn a b v e σ) ∨ ∃ a b q f σ, t = GlobalStep.duplicate a b q f σ

/-- D14: what a transition reads, as a part. An acquire reads the executor's name (data, identity
    and declaration), its endpoint set and the channels of its endpoints, the right and the right
    identity; a release or a revoke the right; a commit the right, the names of the actor's
    identity, the footprint of its execution and the right's arrivals there. A forget reads no
    part (only the length), and a restore reads everything (D-5). -/
def transitionReads (r : Representation W X U E C) : Label W X U E C → Option (Record U E C) → Part U E X
  | .acquire cre _ x, _ =>
    ⟨⟨fun e => ∃ a s, r.current.identities.executor a = some cre ∧ ownerOf r.current.M ⟨e, s⟩ = some a,
      fun a => r.current.identities.executor a = some cre⟩,
     fun a => r.current.identities.executor a = some cre, fun c => c = cre, fun _ _ => False, fun y => y = x⟩
  | .release cre _ _, _ =>
    ⟨⟨fun _ => False, fun _ => False⟩, fun _ => False, fun c => c = cre, fun _ _ => False, fun _ => False⟩
  | .revoke _, _ =>
    ⟨⟨fun _ => False, fun _ => False⟩, fun _ => False, fun _ => False, fun _ _ => False, fun _ => False⟩
  | .commit cre _ _ _ _, o =>
    ⟨⟨fun e => ∃ rec, o = some rec ∧ (pathFootprint r.current.M rec.steps).channels e,
      fun a => r.current.identities.executor a = some cre ∨
        ∃ rec, o = some rec ∧ (pathFootprint r.current.M rec.steps).executors a⟩,
     fun _ => False, fun c => c = cre,
     fun c e => c = cre ∧ ∃ rec, o = some rec ∧ (pathFootprint r.current.M rec.steps).channels e, fun _ => False⟩
  | .forget _, _ =>
    ⟨⟨fun _ => False, fun _ => False⟩, fun _ => False, fun _ => False, fun _ _ => False, fun _ => False⟩
  | .restore _, _ =>
    ⟨⟨fun _ => True, fun _ => True⟩, fun _ => True, fun _ => True, fun _ _ => True, fun _ => True⟩

/-- D14: what a transition changes, as a part. An acquire changes the right, its arrivals and the
    right identity; a release or a revoke the right; a commit the right, the names of the actor's
    identity, the changes of its execution, the endpoint sets it moves and every right's arrivals
    at the channels it changes. A forget changes no part (only a saved summary), and a restore
    changes everything. -/
def transitionChanges (r : Representation W X U E C) : Label W X U E C → Option (Record U E C) → Part U E X
  | .acquire cre _ x, _ =>
    ⟨⟨fun _ => False, fun _ => False⟩, fun _ => False, fun c => c = cre, fun c _ => c = cre, fun y => y = x⟩
  | .release cre _ _, _ =>
    ⟨⟨fun _ => False, fun _ => False⟩, fun _ => False, fun c => c = cre, fun _ _ => False, fun _ => False⟩
  | .revoke cre, _ =>
    ⟨⟨fun _ => False, fun _ => False⟩, fun _ => False, fun c => c = cre, fun _ _ => False, fun _ => False⟩
  | .commit cre _ _ _ _, o =>
    ⟨⟨fun e => ∃ rec, o = some rec ∧ (pathChanges r.current.M rec.steps).channels e,
      fun a => r.current.identities.executor a = some cre ∨
        ∃ rec, o = some rec ∧ (pathChanges r.current.M rec.steps).executors a⟩,
     fun a => ∃ rec, o = some rec ∧ pathOwnerChanges r.current.M rec.steps a, fun c => c = cre,
     fun _ e => ∃ rec, o = some rec ∧ (pathChanges r.current.M rec.steps).channels e, fun _ => False⟩
  | .forget _, _ =>
    ⟨⟨fun _ => False, fun _ => False⟩, fun _ => False, fun _ => False, fun _ _ => False, fun _ => False⟩
  | .restore _, _ =>
    ⟨⟨fun _ => True, fun _ => True⟩, fun _ => True, fun _ => True, fun _ _ => True, fun _ => True⟩

/-- D14: the positions a transition reads: a commit the generation, and the length when its
    execution allocates; a forget the length; an acquire none (its observation position is the
    length of whichever representation it acts on). -/
def PositionsFor (r r' : Representation W X U E C) : Label W X U E C → Option (Record U E C) → Prop
  | .commit _ _ _ _ _, o => r.generation = r'.generation ∧
      ∀ rec, o = some rec → PathAllocates rec.steps → r.current.length = r'.current.length
  | .forget i, _ => i ≤ r'.current.length
  | _, _ => True

end Entelia.Distributed
