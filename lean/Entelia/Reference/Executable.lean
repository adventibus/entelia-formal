/-
  Entelia reference — an executable Concrete Execution Model transition function, proved sound

  Not part of the specification: the semantics is `CEMStep` (`spec/cem.md`: allocation names from
  rights), a relation. This file computes transitions of it, for concrete runs and for execution
  vectors.

  * `State.next s c = some s'` implies `CEMStep ℓ M0 s c.label s'` (`next_sound`), so a script that
    runs is a Concrete Execution Model run (`run_sound`), with canonical names (`run_canonical`).
  * `State.refuses s c = true` implies that no Distributed Execution Model transition with that
    label starts at `s` (`refuses_sound`).
  * A command for which neither holds is undecided: nothing is claimed about it. `next` is not
    complete. It takes one new child name and one remainder per commit, uses canonical names only,
    and accepts an acquisition after an empty commit only where a value the executor observes differs.

  A view lists its endpoints, so that ownership is decided; everything else is the definition
  itself, applied. Computation is unrestricted (`ℓ` total), as in the concrete instance of the
  Concrete Execution Model.
-/

import Entelia.Core

namespace Entelia.Reference

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

/-! ## Views -/

/-- A view with its endpoints listed. -/
structure View (E C : Type) where
  data : C
  ends : List (Endpoint E)
  incoming : Endpoint E → C

section Views

variable {E C : Type} [DecidableEq E] [DecidableEq C] [CommMonoid C]

/-- The local view it stands for. -/
def View.toLocal (v : View E C) : LocalView E C := ⟨v.data, fun r => r ∈ v.ends, v.incoming⟩

/-- The view as a context of the Atomic Execution Model, as the preservation of executability uses
    it. -/
def View.context (v : View E C) : Context E C where
  data := v.data
  owned := ⟨fun r => decide (r ∈ v.ends), v.ends, fun _ h => of_decide_eq_true h⟩
  incoming := ⟨fun r => if r ∈ v.ends then some (v.incoming r) else none, v.ends, fun r h => by
    by_cases hr : r ∈ v.ends
    · exact hr
    · simp [hr] at h⟩

theorem View.asContext (v : View E C) : v.toLocal.AsContext v.context := by
  refine ⟨rfl, fun r => ?_, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ⟨fun h => (of_decide_eq_true h : r ∈ v.ends), fun (h : r ∈ v.ends) => decide_eq_true h⟩
  · show (if r ∈ v.ends then _ else _) = _
    exact ite_eq_left h
  · show (if r ∈ v.ends then _ else _) = _
    exact ite_eq_right h

/-- Whether a local step is legal; `rest` is the remainder of a spawn. -/
def legalLocal (rest : C) (v : View E C) : LocalStep E C → Bool
  | .compute _ => true
  | .write p d x => decide (p ∈ v.ends ∧ v.data = d + x)
  | .read p u x => decide (p ∈ v.ends ∧ v.incoming p = u + x)
  | .spawn x e _ => decide (v.data = rest + x ∧ ∀ r ∈ v.ends, r.channel ≠ e)
  | .duplicate q f _ => decide (q ∈ v.ends ∧ ∀ r ∈ v.ends, r.channel ≠ f)
  | .transfer p q => decide (p ∈ v.ends ∧ q ∈ v.ends)
  | .close e => decide ((⟨e, .pos⟩ : Endpoint E) ∈ v.ends ∧ (⟨e, .neg⟩ : Endpoint E) ∈ v.ends ∧
      v.incoming ⟨e, .pos⟩ = 0 ∧ v.incoming ⟨e, .neg⟩ = 0)
  | .terminate => v.ends.isEmpty

theorem unknown_channel {v : View E C} {e : E} (h : ∀ r ∈ v.ends, r.channel ≠ e) : ¬ v.toLocal.KnowsChannel e :=
  fun ⟨_, hs⟩ => h _ hs rfl

theorem legalLocal_sound {ℓ : C → C → Prop} (hℓ : ∀ d d', ℓ d d') {rest : C} {v : View E C} {s : LocalStep E C}
    (h : legalLocal rest v s = true) : LegalLocalStep ℓ v.toLocal s := by
  cases s with
  | compute d => exact hℓ _ _
  | write p d x => have h := of_decide_eq_true h; exact h
  | read p u x => have h := of_decide_eq_true h; exact h
  | spawn x e σ => have h := of_decide_eq_true h; exact ⟨⟨rest, h.1⟩, unknown_channel h.2⟩
  | duplicate q f σ => have h := of_decide_eq_true h; exact ⟨h.1, unknown_channel h.2⟩
  | transfer p q => have h := of_decide_eq_true h; exact h
  | close e => have h := of_decide_eq_true h; exact h
  | terminate =>
    intro r hr
    have : v.ends = [] := List.isEmpty_iff.1 h
    change r ∈ v.ends at hr
    rw [this] at hr; exact absurd hr List.not_mem_nil

/-- The effect of a local step. -/
def applyLocal (v : View E C) : LocalStep E C → Option (View E C)
  | .compute d' => some { v with data := d' }
  | .write p d x => some { v with data := d, incoming := setAt v.incoming p.dual (v.incoming p.dual + x) }
  | .read p u x => some { v with data := v.data + x, incoming := setAt v.incoming p u }
  | .spawn _ e σ => some { v with ends := v.ends ++ [⟨e, σ⟩], incoming := setAt v.incoming ⟨e, σ⟩ 0 }
  | .duplicate q f σ => some { v with
      ends := v.ends ++ ⟨f, σ⟩ :: (if q.dual ∈ v.ends then [⟨f, σ.flip⟩] else [])
      incoming := setAt (setAt v.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 }
  | .transfer p q => some { v with ends := if q.dual ∈ v.ends then v.ends else v.ends.filter (fun r => decide (r ≠ p)) }
  | .close e => some { v with ends := v.ends.filter (fun r => decide (r.channel ≠ e)) }
  | .terminate => none

theorem applyLocal_toLocal (v : View E C) (s : LocalStep E C) :
    applyLocalStep v.toLocal s = (applyLocal v s).map View.toLocal := by
  have ext : ∀ {d : C} {o o' : Endpoint E → Prop} {i : Endpoint E → C}, (∀ r, o r ↔ o' r) →
      (some ⟨d, o, i⟩ : Option (LocalView E C)) = some ⟨d, o', i⟩ := fun h => by
    rw [show _ = _ from funext fun r => propext (h r)]
  cases s with
  | compute => rfl
  | write => rfl
  | read => rfl
  | spawn x e σ => exact ext fun r => by simp [View.toLocal]
  | duplicate q f σ =>
    refine ext fun r => ?_
    show ((r ∈ v.ends ∨ r = _) ∨ (r = _ ∧ q.dual ∈ v.ends)) ↔ _
    by_cases hq : q.dual ∈ v.ends <;> simp [hq, or_assoc]
  | transfer p q =>
    refine ext fun r => ?_
    show (r ∈ v.ends ∧ (r ≠ p ∨ q.dual ∈ v.ends)) ↔ _
    by_cases hq : q.dual ∈ v.ends <;> simp [hq]
  | close e => exact ext fun r => by simp [View.toLocal]
  | terminate => rfl

/-- A local execution from `v`: `none` if a step is illegal, `some none` if it ends the executor. -/
def runLocal (rest : C) : View E C → List (LocalStep E C) → Option (Option (View E C))
  | v, [] => some (some v)
  | v, s :: w => if legalLocal rest v s then
      match applyLocal v s with
      | some v' => runLocal rest v' w
      | none => if w.isEmpty then some none else none
    else none

theorem runLocal_sound {ℓ : C → C → Prop} (hℓ : ∀ d d', ℓ d d') {rest : C} :
    ∀ {w : List (LocalStep E C)} {v : View E C} {r : Option (View E C)}, runLocal rest v w = some r →
      LocalExecutionPath ℓ v.toLocal w (r.map View.toLocal)
  | [], v, r, h => by simp only [runLocal, Option.some.injEq] at h; subst h; rfl
  | s :: w, v, r, h => by
    simp only [runLocal] at h
    split at h
    · next hs =>
      refine ⟨legalLocal_sound hℓ hs, ?_⟩
      rw [applyLocal_toLocal]
      cases ha : applyLocal v s with
      | some v' => rw [ha] at h; exact runLocal_sound hℓ h
      | none =>
        rw [ha] at h
        simp only at h
        split at h
        · next hw => cases h; exact ⟨List.isEmpty_iff.1 hw, rfl⟩
        · cases h
    · cases h

end Views

/-! ## Realization -/

section Realization

variable {U E0 X C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq C] [CommMonoid C]

local notation "E" => ChannelName E0 X

/-- The endpoints of the channels `names` that `a` owns. -/
def endsOf (M : RawState4 U E C) (names : List E) (a : U) : List (Endpoint E) :=
  (names.flatMap fun e => [⟨e, .pos⟩, ⟨e, .neg⟩]).filter (fun p => decide (ownerOf M p = some a))

theorem mem_endsOf {M : RawState4 U E C} {names : List E} (hn : ∀ e ∈ M.1.L, e ∈ names) {a : U} {p : Endpoint E} :
    p ∈ endsOf M names a ↔ ownerOf M p = some a := by
  simp only [endsOf, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro h
  have hl : p.channel ∈ M.1.L := by
    unfold ownerOf at h
    split at h
    · assumption
    · cases h
  refine List.mem_flatMap.2 ⟨p.channel, hn _ hl, ?_⟩
  obtain ⟨c, σ⟩ := p
  cases σ <;> simp

/-- The global step a local step is realized as, with canonical names: `child` is the new executor of
    a spawn, the peer of a dup or xfer is read from the state, and a read leaves the arrivals `α`. -/
def realizeStep (M : RawState4 U E C) (a child : U) (α : Endpoint E → C) : LocalStep E C → Option (GlobalStep U E C)
  | .compute d => some (.compute a d)
  | .write p d x => some (.write p d x)
  | .read p u x => some (.read p.dual (u + α p) x)
  | .spawn x e σ => some (.spawn a child x e σ)
  | .duplicate q f σ => (ownerOf M q.dual).map fun c => .duplicate a c q f σ
  | .transfer p q => (ownerOf M q.dual).map fun c => .transfer p q c
  | .close e => some (.close e)
  | .terminate => some (.terminate a)

/-- The arrivals after a local step: a new channel has none. -/
def arrivalsAfter (α : Endpoint E → C) : LocalStep E C → Endpoint E → C
  | .spawn _ e _ => zeroAt α e
  | .duplicate _ f _ => zeroAt α f
  | _ => α

/-- Whether a global step of `a` is legal. -/
def legalGlobal (rest : C) (M : RawState4 U E C) (names : List E) (a : U) : GlobalStep U E C → Bool
  | .compute b _ => decide (b = a) && (M.2.lookup a).isSome
  | .write p d x => decide (ownerOf M p = some a ∧ M.2.lookup a = some (d + x))
  | .read p u x => decide (ownerOf M p.dual = some a ∧ payloadOf M p = some (u + x)) && (M.2.lookup a).isSome
  | .spawn b c x e _ => decide (b = a ∧ M.2.lookup a = some (rest + x) ∧ c ∉ M.2.dom ∧ e ∉ M.1.L)
  | .duplicate b c q f _ => decide (b = a ∧ ownerOf M q = some a ∧ ownerOf M q.dual = some c ∧ f ∉ M.1.L)
  | .transfer p q c => decide (ownerOf M p = some a ∧ ownerOf M q = some a ∧ ownerOf M q.dual = some c)
  | .close e => decide (ownerOf M ⟨e, .pos⟩ = some a ∧ ownerOf M ⟨e, .neg⟩ = some a ∧
      payloadOf M ⟨e, .pos⟩ = some 0 ∧ payloadOf M ⟨e, .neg⟩ = some 0)
  | .terminate b => decide (b = a ∧ a ∈ M.2.dom) && (endsOf M names a).isEmpty

theorem owner_live {M : RawState4 U E C} {p : Endpoint E} {a : U} (h : ownerOf M p = some a) :
    ∃ hp : p.channel ∈ M.1.L, M.1.o ⟨p, hp⟩ = a := by
  unfold ownerOf at h
  split at h
  · next hp => exact ⟨hp, Option.some.inj h⟩
  · cases h

theorem payload_live {M : RawState4 U E C} {p : Endpoint E} {x : C} (h : payloadOf M p = some x) (hp : p.channel ∈ M.1.L) :
    M.1.h ⟨p, hp⟩ = x := by
  unfold payloadOf at h
  rw [dite_eq_left hp] at h
  exact Option.some.inj h

theorem legalGlobal_sound {ℓ : C → C → Prop} (hℓ : ∀ d d', ℓ d d') {rest : C} {M : RawState4 U E C} {names : List E}
    (hn : ∀ e ∈ M.1.L, e ∈ names) {a : U} {t : GlobalStep U E C} (h : legalGlobal rest M names a t = true) :
    LegalStep ℓ M t ∧ actor M t = some a := by
  cases t with
  | compute b d =>
    simp only [legalGlobal, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hs⟩ := h
    obtain ⟨d0, hd⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨⟨d0, hd, hℓ _ _⟩, rfl⟩
  | write p d x =>
    obtain ⟨ho, hd⟩ := of_decide_eq_true h
    obtain ⟨hp, hpo⟩ := owner_live ho
    exact ⟨⟨hp, by rw [hpo]; exact hd⟩, ho⟩
  | read p u x =>
    simp only [legalGlobal, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ho, hh⟩, hs⟩ := h
    obtain ⟨d0, hd⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨hp, hpo⟩ := owner_live ho
    exact ⟨⟨hp, payload_live hh hp, d0, by
      rw [show M.1.o (LiveEndpoint.dual (⟨p, hp⟩ : LiveEndpoint M.1.L)) = a from hpo]; exact hd⟩, ho⟩
  | spawn b c x e σ =>
    obtain ⟨rfl, hd, hc, he⟩ := of_decide_eq_true h
    exact ⟨⟨rest, hd, hc, he⟩, rfl⟩
  | duplicate b c q f σ =>
    obtain ⟨rfl, h1, h2, hf⟩ := of_decide_eq_true h
    obtain ⟨hq, hqo⟩ := owner_live h1
    obtain ⟨_, hqd⟩ := owner_live h2
    exact ⟨⟨hq, hqo, hqd, hf⟩, rfl⟩
  | transfer p q c =>
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    obtain ⟨hp, hpo⟩ := owner_live h1
    obtain ⟨hq, hqo⟩ := owner_live h2
    obtain ⟨_, hqd⟩ := owner_live h3
    exact ⟨⟨hp, hq, hqo.trans hpo.symm, hqd⟩, h1⟩
  | close e =>
    obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true h
    obtain ⟨hp, hpo⟩ := owner_live h1
    obtain ⟨_, hno⟩ := owner_live h2
    exact ⟨⟨hp, hpo.trans hno.symm, payload_live h3 hp, payload_live h4 hp⟩, h1⟩
  | terminate b =>
    simp only [legalGlobal, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hd⟩, he⟩ := h
    refine ⟨⟨hd, FinSet.ext fun p => ⟨fun hp => ?_, fun hp => absurd hp (FinSet.not_mem_empty _)⟩⟩, rfl⟩
    obtain ⟨hl, ho⟩ := SharedState.mem_ownedEndpoints_iff.1 hp
    have hm : p ∈ endsOf M names b := (mem_endsOf hn).2 (by unfold ownerOf; rw [dite_eq_left hl, ho])
    rw [List.isEmpty_iff.1 he] at hm
    exact absurd hm List.not_mem_nil

/-- The channel names after a step. -/
def namesAfter (names : List E) (t : GlobalStep U E C) : List E := names ++ (allocatedName t).toList

theorem namesAfter_sound {M : RawState4 U E C} {names : List E} (hn : ∀ e ∈ M.1.L, e ∈ names) (t : GlobalStep U E C) :
    ∀ e ∈ (apply M t).1.L, e ∈ namesAfter names t := by
  intro e he
  rcases mem_L_applyPath M [t] e he with h | ⟨t', ht', h⟩
  · exact List.mem_append_left _ (hn e h)
  · rw [List.mem_singleton.1 ht'] at h
    exact List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self _)

/-- The realization of a local execution, if every step is legal. -/
def realize (rest : C) (a child : U) :
    RawState4 U E C → List E → (Endpoint E → C) → List (LocalStep E C) → Option (List (GlobalStep U E C))
  | _, _, _, [] => some []
  | M, names, α, s :: lw => (realizeStep M a child α s).bind fun t =>
      if legalGlobal rest M names a t then
        (realize rest a child (apply M t) (namesAfter names t) (arrivalsAfter α s) lw).map (t :: ·)
      else none

theorem setAt_id_self (e : E) : setAt (id : E → E) e e = id := by
  funext y
  by_cases h : y = e
  · subst h; simp [setAt]
  · simp [setAt, h]

theorem realize_sound {ℓ : C → C → Prop} (hℓ : ∀ d d', ℓ d d') {rest : C} {a child : U} :
    ∀ {lw : List (LocalStep E C)} {M : RawState4 U E C} {names : List E} {α : Endpoint E → C}
      {t : List (GlobalStep U E C)}, (∀ e ∈ M.1.L, e ∈ names) → realize rest a child M names α lw = some t →
      RealizationWalk a id α lw t id ∧ ExecutionPath ℓ a M t
  | [], _, _, _, t, _, h => by simp only [realize, Option.some.injEq] at h; subst h; exact ⟨rfl, trivial⟩
  | s :: lw, M, names, α, t, hn, h => by
    simp only [realize, Option.bind_eq_some_iff] at h
    obtain ⟨t0, h0, h⟩ := h
    split at h
    · next hleg =>
      obtain ⟨tl, htl, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hl, ha⟩ := legalGlobal_sound hℓ hn hleg
      obtain ⟨hw, hp⟩ := realize_sound hℓ (namesAfter_sound hn t0) htl
      refine ⟨?_, hl, ha, hp⟩
      cases s with
      | compute d => cases h0; exact ⟨rfl, hw⟩
      | write p d x => cases h0; exact ⟨by rw [renameEndpoint_id], hw⟩
      | read p u x => cases h0; exact ⟨by rw [renameEndpoint_id], hw⟩
      | spawn x e σ => cases h0; exact ⟨child, e, rfl, by rw [setAt_id_self]; exact hw⟩
      | duplicate q f σ =>
        obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h0
        exact ⟨c, f, by rw [renameEndpoint_id], by rw [setAt_id_self]; exact hw⟩
      | transfer p q =>
        obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h0
        exact ⟨c, by rw [renameEndpoint_id, renameEndpoint_id], hw⟩
      | close e => cases h0; exact ⟨rfl, hw⟩
      | terminate => cases h0; exact ⟨rfl, hw⟩
    · cases h

end Realization

/-! ## States and commands -/

/-- A right with its listed view. -/
structure HeldRight (W X E C : Type) where
  holder : W
  id : X
  count : Nat
  view : View E C
  observedAt : Nat

/-- A Distributed Execution Model state with decidable issued identities and forgotten points. -/
structure State (W X U E C : Type) where
  k : EMState U E C
  right : ExecutorIdentity U → Option (HeldRight W X E C)
  issued : List X
  forgotten : List Nat

/-- The commands. `a` is the executor's current name, `child` the new executor's name at a spawn and
    `rest` the remainder of the data at a spawn. -/
inductive Command (W X U E C : Type) where
  | acquire (cre : ExecutorIdentity U) (a : U) (w : W) (x : X)
  | release (cre : ExecutorIdentity U) (w : W) (x : X)
  | revoke (cre : ExecutorIdentity U)
  | commit (cre : ExecutorIdentity U) (a : U) (w : W) (x : X) (n : Nat) (lw : List (LocalStep E C)) (child : U) (rest : C)
  | commitEmpty (cre : ExecutorIdentity U) (a : U) (w : W) (x : X) (n : Nat)
  | restore (i : Nat)
  | forget (i : Nat)

/-- The Distributed Execution Model label of a command. -/
def Command.label {W X U E C : Type} : Command W X U E C → Label W X U E C
  | .acquire cre _ w x => .acquire cre w x
  | .release cre w x => .release cre w x
  | .revoke cre => .revoke cre
  | .commit cre _ w x n lw _ _ => .commit cre w x n lw
  | .commitEmpty cre _ w x n => .commit cre w x n []
  | .restore i => .restore i
  | .forget i => .forget i

section Machine

variable {W X U E0 C : Type} [DecidableEq W] [DecidableEq X] [DecidableEq U] [DecidableEq E0] [DecidableEq C] [CommMonoid C]

local notation "E" => ChannelName E0 X

def HeldRight.toRight (r : HeldRight W X E C) : Right W X E C := ⟨r.holder, r.id, r.count, r.view.toLocal, r.observedAt⟩

/-- The Distributed Execution Model state it stands for. -/
def State.toDEM (s : State W X U E C) : DEMState W X U E C :=
  ⟨s.k, fun c => (s.right c).map HeldRight.toRight, fun y => y ∈ s.issued, fun i => i ∈ s.forgotten⟩

theorem setAt_toRight (f : ExecutorIdentity U → Option (HeldRight W X E C)) (c : ExecutorIdentity U)
    (r : Option (HeldRight W X E C)) : (fun y => (setAt f c r y).map HeldRight.toRight) =
      setAt (fun y => (f y).map HeldRight.toRight) c (r.map HeldRight.toRight) := by
  funext y
  by_cases h : y = c <;> simp [setAt, h]

/-- The channel names a journal allocates, after the initial ones. -/
def namesOf (names0 : List E) (J : List (Record U E C)) : List E :=
  names0 ++ J.flatMap fun j => j.steps.filterMap allocatedName

theorem namesOf_sound {M0 : RawState4 U E C} {names0 : List E} (h0 : ∀ e ∈ M0.1.L, e ∈ names0) {k : EMState U E C}
    (hr : replay M0 k.J = k.M) : ∀ e ∈ k.M.1.L, e ∈ namesOf names0 k.J := by
  intro e he
  rw [← hr] at he
  rcases mem_L_replay M0 k.J e he with h | ⟨j, hj, t, ht, hte⟩
  · exact List.mem_append_left _ (h0 e h)
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨j, hj, List.mem_filterMap.2 ⟨t, ht, hte⟩⟩)

/-- What a Worker observes, with the endpoints listed. -/
def observeView (names0 : List E) (k : EMState U E C) (a : U) : View E C :=
  ⟨(k.M.2.lookup a).getD 0, endsOf k.M (namesOf names0 k.J) a, fun r => (payloadOf k.M r.dual).getD 0⟩

theorem observeView_toLocal {names0 : List E} {k : EMState U E C} (hn : ∀ e ∈ k.M.1.L, e ∈ namesOf names0 k.J) (a : U) :
    (observeView names0 k a).toLocal = observe k a := by
  have e : (fun r => r ∈ endsOf k.M (namesOf names0 k.J) a) = fun r => ownerOf k.M r = some a :=
    funext fun r => propext (mem_endsOf hn)
  show LocalView.mk ((k.M.2.lookup a).getD 0) (fun r => r ∈ endsOf k.M (namesOf names0 k.J) a)
    (fun r => (payloadOf k.M r.dual).getD 0) = _
  rw [e]; rfl

/-- Whether an executor is seen to be executable: it has not declared its context done, or a value it
    observes differs from the declared one. -/
def isExecutable (names0 : List E) (k : EMState U E C) (a : U) (cre : ExecutorIdentity U) : Bool :=
  match lastDeclaredContext cre k.J with
  | none => true
  | some V => decide (k.M.2.lookup a ≠ some V.data) ||
      (endsOf k.M (namesOf names0 k.J) a).any fun p => decide (V.incoming.lookup p ≠ payloadOf k.M p.dual)

/-- Canonical local names and prescribed realized names, decided. -/
def canonical (x : X) (n : Nat) : Nat → List (LocalStep E C) → Bool
  | _, [] => true
  | i, s :: w => (match localAllocatedName s with
      | some e => decide (e = .allocated x n i)
      | none => true) && canonical x n (i + 1) w

def prescribed (x : X) (n : Nat) : Nat → List (GlobalStep U E C) → Bool
  | _, [] => true
  | i, t :: w => (match allocatedName t with
      | some e => decide (e = .allocated x n i)
      | none => true) && prescribed x n (i + 1) w

theorem canonical_sound {x : X} {n : Nat} : ∀ {i : Nat} {w : List (LocalStep E C)}, canonical x n i w = true →
    CanonicalNames x n i w
  | _, [], _ => trivial
  | i, s :: w, h => by
    simp only [canonical, Bool.and_eq_true] at h
    refine ⟨fun e he => ?_, canonical_sound h.2⟩
    have h1 := h.1
    rw [he] at h1
    exact of_decide_eq_true h1

theorem prescribed_sound {x : X} {n : Nat} : ∀ {i : Nat} {w : List (GlobalStep U E C)}, prescribed x n i w = true →
    PrescribedNames x n i w
  | _, [], _ => trivial
  | i, s :: w, h => by
    simp only [prescribed, Bool.and_eq_true] at h
    refine ⟨fun e he => ?_, prescribed_sound h.2⟩
    have h1 := h.1
    rw [he] at h1
    exact of_decide_eq_true h1

/-- Whether a local execution has a `terminate`. -/
def ends : List (LocalStep E C) → Bool
  | [] => false
  | .terminate :: _ => true
  | _ :: w => ends w

theorem ends_of_mem : ∀ {w : List (LocalStep E C)}, LocalStep.terminate ∈ w → ends w = true
  | [], h => absurd h List.not_mem_nil
  | s :: w, h => by
    cases s with
    | terminate => rfl
    | _ =>
      rcases List.mem_cons.1 h with h | h
      · cases h
      · exact ends_of_mem (w := w) h

/-- The transition of a command, if this function can make it. -/
def State.next (M0 : RawState4 U E C) (names0 : List E) (s : State W X U E C) : Command W X U E C → Option (State W X U E C)
  | .acquire cre a w x =>
      if (s.right cre).isNone = true ∧ (identities M0 s.k.J).executor a = some cre ∧ a ∈ s.k.M.2.dom ∧
          isExecutable names0 s.k a cre = true ∧ x ∉ s.issued then
        some { s with right := setAt s.right cre (some ⟨w, x, 0, observeView names0 s.k a, s.k.J.length⟩)
                      issued := s.issued ++ [x] }
      else none
  | .release cre w x =>
      match s.right cre with
      | some r => if r.holder = w ∧ r.id = x then some { s with right := setAt s.right cre none } else none
      | none => none
  | .revoke cre => some { s with right := setAt s.right cre none }
  | .commit cre a w x n lw child rest =>
      match s.right cre with
      | some r =>
        if r.holder = w ∧ r.id = x ∧ r.count = n ∧ (identities M0 s.k.J).executor a = some cre ∧ lw.isEmpty = false ∧
            (ends lw = true → n = 0 ∧ ∀ p ∈ r.view.ends, p.dual ∈ r.view.ends) ∧ canonical x n 1 lw = true then
          match runLocal rest r.view lw,
              realize rest a child s.k.M (namesOf names0 s.k.J) (arrivals s.k.J r.observedAt cre (identities M0 s.k.J).channel) lw with
          | some v', some t =>
            if prescribed x n 1 t = true then
              some { s with k := ⟨applyPath s.k.M t, s.k.J ++ [⟨s.k.η, cre, t, none⟩], s.k.η⟩
                            right := setAt s.right cre (v'.map fun v => ⟨w, x, n + 1, v, r.observedAt⟩) }
            else none
          | _, _ => none
        else none
      | none => none
  | .commitEmpty cre a w x n =>
      match s.right cre with
      | some r =>
        if r.holder = w ∧ r.id = x ∧ r.count = n ∧ (identities M0 s.k.J).executor a = some cre ∧ a ∈ s.k.M.2.dom then
          some { s with k := ⟨s.k.M, s.k.J ++ [⟨s.k.η, cre, [], some r.view.context⟩], s.k.η⟩
                        right := setAt s.right cre (some ⟨w, x, n + 1, r.view, r.observedAt⟩) }
        else none
      | none => none
  | .restore i =>
      if i ≤ s.k.J.length ∧ i ∉ s.forgotten then
        some { k := ⟨replay M0 (s.k.J.take i), s.k.J.take i, s.k.η + 1⟩, right := fun _ => none, issued := s.issued
               forgotten := s.forgotten.filter (fun f => decide (f < i)) }
      else none
  | .forget i => if i ≤ s.k.J.length then some { s with forgotten := s.forgotten ++ [i] } else none

theorem viewAfterCommit_self (Λ : LocalView E C) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

theorem right_toDEM {s : State W X U E C} {cre : ExecutorIdentity U} {r : HeldRight W X E C} (h : s.right cre = some r) :
    s.toDEM.right cre = some r.toRight := by
  show (s.right cre).map _ = _
  rw [h]; rfl

theorem isExecutable_sound {M0 : RawState4 U E C} {names0 : List E} {k : EMState U E C}
    (hn : ∀ e ∈ k.M.1.L, e ∈ namesOf names0 k.J) {a : U} {cre : ExecutorIdentity U} (hd : a ∈ k.M.2.dom)
    (hid : (identities M0 k.J).executor a = some cre) (h : isExecutable names0 k a cre = true) : Executable M0 k a := by
  refine ⟨cre, hd, hid, fun V hV hc => ?_⟩
  simp only [isExecutable, hV, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  unfold context at hc
  obtain ⟨d, hd', rfl⟩ := Option.map_eq_some_iff.1 hc
  rcases h with h | ⟨p, hp, h⟩
  · exact h hd'
  · obtain ⟨hl, ho⟩ := owner_live ((mem_endsOf hn).1 hp)
    refine h ?_
    show (if hp : p.channel ∈ k.M.1.L then _ else _) = _
    rw [dite_eq_left hl, ite_eq_left ho]
    unfold payloadOf
    rw [dite_eq_left (show p.dual.channel ∈ k.M.1.L from hl)]

/-- **Every computed transition is a Concrete Execution Model transition.** -/
theorem next_sound {ℓ : C → C → Prop} (hℓ : ∀ d d', ℓ d d') {M0 : RawState4 U E C} {names0 : List E}
    {s s' : State W X U E C} {c : Command W X U E C} (hn : ∀ e ∈ s.k.M.1.L, e ∈ namesOf names0 s.k.J)
    (h : s.next M0 names0 c = some s') : CEMStep ℓ M0 s.toDEM c.label s'.toDEM := by
  cases c with
  | acquire cre a w x =>
    simp only [State.next] at h
    split at h
    · next hc =>
      obtain ⟨hr, hid, hd, hx, hi⟩ := hc
      cases h
      refine .other ?_ (fun _ _ _ _ _ h => by cases h)
      have hr' : s.toDEM.right cre = none := by
        show (s.right cre).map _ = _
        rw [Option.isNone_iff_eq_none.1 hr]; rfl
      have := DEMStep.acquire (ℓ := ℓ) (M0 := M0) (s := s.toDEM) (cre := cre) (w := w) (x := x) (a := a) hr' hid
        (isExecutable_sound hn hd hid hx) hi
      have e1 : (⟨s.k, fun y => (setAt s.right cre (some ⟨w, x, 0, observeView names0 s.k a, s.k.J.length⟩) y).map
          HeldRight.toRight, fun y => y ∈ s.issued ++ [x], fun i => i ∈ s.forgotten⟩ : DEMState W X U E C) =
          { s.toDEM with right := setAt s.toDEM.right cre (some ⟨w, x, 0, observe s.k a, s.k.J.length⟩)
                         issued := fun y => s.toDEM.issued y ∨ y = x } := by
        rw [setAt_toRight]
        have e2 : (fun y => y ∈ s.issued ++ [x]) = fun y => y ∈ s.issued ∨ y = x := funext fun y => by simp
        rw [e2, ← observeView_toLocal hn a]; rfl
      show DEMStep ℓ M0 s.toDEM _ ⟨s.k, fun y => (setAt s.right cre (some ⟨w, x, 0, observeView names0 s.k a, s.k.J.length⟩) y).map
          HeldRight.toRight, fun y => y ∈ s.issued ++ [x], fun i => i ∈ s.forgotten⟩
      rw [e1]
      exact this
    · cases h
  | release cre w x =>
    simp only [State.next] at h
    split at h
    · next r hr =>
      split at h
      · next hc =>
        obtain ⟨rfl, rfl⟩ := hc
        cases h
        refine .other ?_ (fun _ _ _ _ _ h => by cases h)
        have := DEMStep.release (ℓ := ℓ) (M0 := M0) (right_toDEM hr)
        show DEMStep ℓ M0 s.toDEM _ (State.toDEM _)
        simp only [State.toDEM, setAt_toRight]
        exact this
      · cases h
    · cases h
  | revoke cre =>
    simp only [State.next] at h
    cases h
    refine .other ?_ (fun _ _ _ _ _ h => by cases h)
    have := DEMStep.revoke (ℓ := ℓ) (M0 := M0) (s := s.toDEM) (cre := cre)
    show DEMStep ℓ M0 s.toDEM _ (State.toDEM _)
    simp only [State.toDEM, setAt_toRight]
    exact this
  | commit cre a w x n lw child rest =>
    simp only [State.next] at h
    split at h
    · next r hr =>
      split at h
      · next hc =>
        obtain ⟨rfl, rfl, rfl, hid, hne, hterm, -⟩ := hc
        split at h
        · next v' t hv ht =>
          split at h
          · next hp =>
            cases h
            obtain ⟨hw, hpath⟩ := realize_sound hℓ hn ht
            have hlw : lw ≠ [] := fun h => by rw [h] at hne; cases hne
            have htn : t ≠ [] := by
              rintro rfl
              cases lw with
              | nil => exact hlw rfl
              | cons s lw => cases s <;> simp [RealizationWalk] at hw
            have hex : Execution ℓ s.k.M a t (applyPath s.k.M t) := ⟨htn, hpath, rfl⟩
            have := CEMStep.commit (ℓ := ℓ) (M0 := M0) (s := s.toDEM) (a := a) (ρ := id) (t := t)
              (r := v'.map View.toLocal) (k' := ⟨applyPath s.k.M t, s.k.J ++ [⟨s.k.η, cre, t, none⟩], s.k.η⟩)
              (r' := v'.map fun v => ⟨r.holder, r.id, r.count + 1, v.toLocal, r.observedAt⟩)
              (right_toDEM hr) hid ⟨⟨hlw, runLocal_sound hℓ hv⟩, fun h => hterm (ends_of_mem h)⟩ ⟨hw, hex⟩ ⟨cre, hex, hid, rfl, rfl⟩
              (by cases v' with
                  | none => rfl
                  | some v => exact ⟨_, viewAfterCommit_self _, rfl⟩)
              (prescribed_sound hp)
            show CEMStep ℓ M0 s.toDEM _ (State.toDEM _)
            simp only [State.toDEM, setAt_toRight, Option.map_map]
            exact this
          · cases h
        · cases h
      · cases h
    · cases h
  | commitEmpty cre a w x n =>
    simp only [State.next] at h
    split at h
    · next r hr =>
      split at h
      · next hc =>
        obtain ⟨rfl, rfl, rfl, hid, hd⟩ := hc
        cases h
        refine .other ?_ (fun _ _ _ _ _ h => by cases h; rfl)
        have := DEMStep.commitEmpty (ℓ := ℓ) (M0 := M0) (s := s.toDEM) (a := a) (V := r.view.context)
          (k' := ⟨s.k.M, s.k.J ++ [⟨s.k.η, cre, [], some r.view.context⟩], s.k.η⟩) (right_toDEM hr) hid
          r.view.asContext ⟨cre, hd, hid, rfl, rfl, rfl⟩
        show DEMStep ℓ M0 s.toDEM _ (State.toDEM _)
        simp only [State.toDEM, setAt_toRight]
        exact this
      · cases h
    · cases h
  | restore i =>
    simp only [State.next] at h
    split at h
    · next hc =>
      cases h
      refine .other ?_ (fun _ _ _ _ _ h => by cases h)
      have := DEMStep.restore (ℓ := ℓ) (M0 := M0) (s := s.toDEM) ⟨hc.1, rfl⟩ hc.2
      show DEMStep ℓ M0 s.toDEM _ (State.toDEM _)
      have e : (fun f => f ∈ s.forgotten.filter (fun f => decide (f < i))) = fun f => f ∈ s.forgotten ∧ f < i :=
        funext fun f => by simp
      simp only [State.toDEM, e]
      exact this
    · cases h
  | forget i =>
    simp only [State.next] at h
    split at h
    · next hc =>
      cases h
      refine .other ?_ (fun _ _ _ _ _ h => by cases h)
      have := DEMStep.forget (ℓ := ℓ) (M0 := M0) (s := s.toDEM) hc
      show DEMStep ℓ M0 s.toDEM _ (State.toDEM _)
      have e : (fun f => f ∈ s.forgotten ++ [i]) = fun f => f ∈ s.forgotten ∨ f = i := funext fun f => by simp
      simp only [State.toDEM, e]
      exact this
    · cases h

/-- A computed commit uses canonical local names. -/
theorem next_canonical {M0 : RawState4 U E C} {names0 : List E} {s s' : State W X U E C} {c : Command W X U E C}
    (h : s.next M0 names0 c = some s') {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat} {lw : List (LocalStep E C)}
    (hl : c.label = .commit cre w x n lw) {r : Right W X E C} (hr : s.toDEM.right cre = some r) :
    CanonicalNames r.id r.count 1 lw := by
  cases c with
  | commit cre' a w' x' n' lw' child rest =>
    cases hl
    simp only [State.next] at h
    split at h
    · next r0 hr0 =>
      split at h
      · next hc =>
        rw [right_toDEM hr0] at hr; cases hr
        obtain ⟨-, h1, h2, -, -, -, hcan⟩ := hc
        show CanonicalNames r0.id r0.count 1 lw
        rw [h1, h2]; exact canonical_sound hcan
      · cases h
    · cases h
  | commitEmpty => cases hl; trivial
  | _ => cases hl

/-! ## Refusals -/

/-- Whether a command is certainly refused: the right is not the one named (revoked, released, taken
    by another commit, or lost in a restore), a right is already held or its identity was issued, or
    the position is forgotten or beyond the journal. -/
def State.refuses (s : State W X U E C) : Command W X U E C → Bool
  | .acquire cre _ _ x => (s.right cre).isSome || decide (x ∈ s.issued)
  | .release cre w x => match s.right cre with
      | some r => !decide (r.holder = w ∧ r.id = x)
      | none => true
  | .commit cre _ w x n _ _ _ | .commitEmpty cre _ w x n => match s.right cre with
      | some r => !decide (r.holder = w ∧ r.id = x ∧ r.count = n)
      | none => true
  | .restore i => decide (s.k.J.length < i) || decide (i ∈ s.forgotten)
  | .forget i => decide (s.k.J.length < i)
  | .revoke _ => false

theorem right_of_toDEM {s : State W X U E C} {cre : ExecutorIdentity U} {r : Right W X E C}
    (h : s.toDEM.right cre = some r) : ∃ r0, s.right cre = some r0 ∧ r0.toRight = r :=
  Option.map_eq_some_iff.1 h

/-- **A refused command has no Distributed Execution Model transition.** -/
theorem refuses_sound {ℓ : C → C → Prop} {M0 : RawState4 U E C} {s : State W X U E C} {c : Command W X U E C}
    (h : s.refuses c = true) : ¬ ∃ s', DEMStep ℓ M0 s.toDEM c.label s' := by
  have commit : ∀ {cre w x n lw s'}, (match s.right cre with
      | some r => !decide (r.holder = w ∧ r.id = x ∧ r.count = n)
      | none => true) = true → ¬ DEMStep ℓ M0 s.toDEM (.commit cre w x n lw) s' := by
    intro cre w x n lw s' h hs
    have : ∃ Λ obs, s.toDEM.right cre = some ⟨w, x, n, Λ, obs⟩ := by cases hs <;> exact ⟨_, _, by assumption⟩
    obtain ⟨Λ, obs, hr⟩ := this
    obtain ⟨r0, hr0, he⟩ := right_of_toDEM hr
    rw [hr0] at h
    cases he
    simp at h
  rintro ⟨s', hs⟩
  cases c with
  | acquire cre a w x =>
    simp only [State.refuses, Bool.or_eq_true, decide_eq_true_eq] at h
    cases hs with
    | acquire hr _ _ hi =>
      rcases h with h | h
      · obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 h
        rw [right_toDEM hr'] at hr; cases hr
      · exact hi h
  | release cre w x =>
    simp only [State.refuses] at h
    cases hs with
    | release hr =>
      obtain ⟨r0, hr0, he⟩ := right_of_toDEM hr
      rw [hr0] at h
      cases he
      simp at h
  | revoke => cases h
  | commit cre a w x n lw child rest => exact commit h hs
  | commitEmpty cre a w x n => exact commit h hs
  | restore i =>
    simp only [State.refuses, Bool.or_eq_true, decide_eq_true_eq] at h
    cases hs with
    | restore hr hf =>
      rcases h with h | h
      · exact absurd hr.1 (Nat.not_le.2 h)
      · exact hf h
  | forget i =>
    cases hs with
    | forget hi => exact absurd hi (Nat.not_le.2 (of_decide_eq_true h))

/-! ## Runs -/

/-- The states along a script, if every command has a computed transition. -/
def run (M0 : RawState4 U E C) (names0 : List E) (s : State W X U E C) :
    List (Command W X U E C) → Option (List (State W X U E C))
  | [] => some []
  | c :: cs => (s.next M0 names0 c).bind fun s' => (run M0 names0 s' cs).map (s' :: ·)

/-- The Core trace of a script and its states. -/
def traceOf (s : State W X U E C) : List (Command W X U E C) → List (State W X U E C) → List (TraceStep W X U E C)
  | c :: cs, s' :: ss => ⟨s.toDEM, c.label, s'.toDEM⟩ :: traceOf s' cs ss
  | _, _ => []

/-- The initial state. -/
def initial (M0 : RawState4 U E C) : State W X U E C := ⟨init M0, fun _ => none, [], []⟩

theorem initial_toDEM (M0 : RawState4 U E C) : (initial M0 : State W X U E C).toDEM = distributedInit M0 := by
  show DEMState.mk _ _ _ _ = DEMState.mk _ _ _ _
  simp [initial]

theorem run_from {ℓ : C → C → Prop} (hℓ : ∀ d d', ℓ d d') {M0 : RawState4 U E C} (hv : Valid4 M0) {names0 : List E}
    (h0 : ∀ e ∈ M0.1.L, e ∈ names0) :
    ∀ {cs : List (Command W X U E C)} {s : State W X U E C} {ss : List (State W X U E C)}, CEMReachable ℓ M0 s.toDEM →
      run M0 names0 s cs = some ss → TraceFrom ℓ M0 s.toDEM (traceOf s cs ss)
  | [], _, ss, _, h => by simp only [run, Option.some.injEq] at h; subst h; trivial
  | c :: cs, s, ss, hs, h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h⟩ := h
    obtain ⟨sl, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    have hr : replay M0 s.k.J = s.k.M := (reachable_valid (ℓ := ℓ) (M0 := M0) hv _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _ hs.toDistributed)).2.2.1
    have hstep := next_sound hℓ (namesOf_sound h0 hr) h1
    refine ⟨rfl, hstep, run_from hℓ hv h0 ?_ hl⟩
    exact hs.trans (.single ⟨_, hstep⟩)

/-- **A script that runs is a Concrete Execution Model run.** -/
theorem run_sound {ℓ : C → C → Prop} (hℓ : ∀ d d', ℓ d d') {M0 : RawState4 U E C} (hv : Valid4 M0) {names0 : List E}
    (h0 : ∀ e ∈ M0.1.L, e ∈ names0) {cs : List (Command W X U E C)} {ss : List (State W X U E C)}
    (h : run M0 names0 (initial M0) cs = some ss) : CoreRun ℓ M0 (traceOf (initial M0) cs ss) := by
  have := run_from hℓ hv h0 (s := initial M0) (by rw [initial_toDEM]; exact .refl _) h
  rw [initial_toDEM] at this
  exact this

/-- A script that runs uses canonical names. -/
theorem run_canonical {M0 : RawState4 U E C} {names0 : List E} :
    ∀ {cs : List (Command W X U E C)} {s : State W X U E C} {ss : List (State W X U E C)}, run M0 names0 s cs = some ss →
      CanonicalNamesAll (traceOf s cs ss)
  | [], _, _, _ => fun _ st hst => absurd hst List.not_mem_nil
  | c :: cs, s, ss, h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h⟩ := h
    obtain ⟨sl, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    intro cre st hst
    rcases List.mem_cons.1 hst with rfl | hst
    · exact fun w x n lw hl r hr => next_canonical h1 hl hr
    · exact run_canonical hl cre st hst

end Machine

end Entelia.Reference
