/-
  Entelia DEM — Proofs: refinement of a distributed execution (`spec/distributed.md` D15)

  A valid segment's events, applied in the selected order, form a DEM run: each event is the
  DEM transition of its label there, with the view its party observed and its record realized
  from that run's arrivals. The proof is by induction on the position of an event, for every
  set of events closed under knowledge at once: the event is a transition on its information
  (the run of the events it knows), and the run of a larger set relates to that run on what the
  event depends on.
-/

import Entelia.Distributed.Proofs.EventStep
import Entelia.Distributed.Proofs.RunPair
import Entelia.Distributed.Proofs.RunIdentities
import Entelia.Distributed.Proofs.Rerealize
import Entelia.Distributed.Proofs.Observation
import Entelia.Distributed.Proofs.Arrivals
import Entelia.Distributed.Proofs.ShiftedRealization
import Entelia.Distributed.Proofs.Representation
import Entelia.Execution.Proofs.Worker

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-! ## Runs that are DEM runs -/

/-- A set of positions closed under knowledge: with an event, the events it knows. -/
def KnowledgeClosed (knows : Nat → Nat → Bool) (S : Nat → Bool) : Prop :=
  ∀ i k, knows i k = true → S k = true → S i = true

/-- An acquire's view in a run agrees with the one its party observed. -/
def AcquireAgrees (G I : DEMState W X U E C) : Event W X U E C → Prop
  | .acquire _ _ _ a => (observe G.k a).Agree (observe I.k a)
  | _ => True

/-- Every event of `S` before `n` is an event step in the run on `S`, and every acquire's
    view agrees with its party's. -/
def GoodRun (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s0 : DEMState W X U E C) (es : List (Event W X U E C))
    (knows : Nat → Nat → Bool) (S : Nat → Bool) (n : Nat) : Prop :=
  ∀ m < n, ∀ e, es[m]? = some e → S m = true →
    EventStep ℓ M0 (runOn M0 s0 es S m) e ∧ AcquireAgrees (runOn M0 s0 es S m) (info M0 s0 es knows m) e

variable {ℓ : C → C → Prop} {M0 : RawState4 U E C} {s0 : DEMState W X U E C} {es : List (Event W X U E C)}
  {knows : Nat → Nat → Bool}

theorem steps_snoc {D : Type} {M : StateMachine D} {s u t : D} (h : M.Steps s u) (h' : M.Step u t) : M.Steps s t := by
  induction h with
  | refl => exact .single h'
  | step h1 _ ih => exact .step h1 (ih h')

theorem GoodRun.mono {S : Nat → Bool} {n n' : Nat} (h : GoodRun ℓ M0 s0 es knows S n) (hn : n' ≤ n) :
    GoodRun ℓ M0 s0 es knows S n' :=
  fun m hm => h m (Nat.lt_of_lt_of_le hm hn)

/-- The run of a good run's events is a DEM run. -/
theorem runOn_reachable (hs0 : DEMReachable ℓ M0 s0) {S : Nat → Bool} {n : Nat}
    (h : GoodRun ℓ M0 s0 es knows S n) : ∀ m ≤ n, DEMReachable ℓ M0 (runOn M0 s0 es S m)
  | 0, _ => hs0
  | m + 1, hm => by
    have ih := runOn_reachable hs0 h m (Nat.le_of_succ_le hm)
    cases he : es[m]? with
    | none => rw [runOn_succ_skip (fun e h' => by simp [he] at h')]; exact ih
    | some e =>
      cases hS : S m with
      | false => rw [runOn_succ_skip (fun _ _ => hS)]; exact ih
      | true =>
        rw [runOn_succ_apply he hS]
        exact steps_snoc ih ⟨_, eventStep_demStep (h m hm e he hS).1⟩

/-! ## The target, the events it knows and those it does not -/

section Target

variable (V : ValidSegment ℓ M0 s0 es knows)
include V

/-- The positions an event knows are closed under knowledge. -/
theorem knowledgeClosed_known (n : Nat) : KnowledgeClosed knows (fun i => knows i n) :=
  fun i k hik hkn => V.trans i k n hik hkn

/-- An event the target `n` does not know, before a known one or the target, is not known by
    it either. -/
theorem not_knows_of_dropped {i k n : Nat} (hi : knows i n = false) (hk : k = n ∨ knows k n = true) :
    knows i k = false := by
  cases hik : knows i k with
  | false => rfl
  | true =>
    rcases hk with rfl | hk
    · rw [hik] at hi; cases hi
    · rw [V.trans i k n hik hk] at hi; cases hi

/-- Compatibility of an event `i` the target does not know with a later known event or the
    target. -/
theorem compatible_of_dropped {i k n : Nat} {ei ek : Event W X U E C} (hik : i < k) (hi : knows i n = false)
    (hk : k = n ∨ knows k n = true) (hei : es[i]? = some ei) (hek : es[k]? = some ek) :
    Compatible (info M0 s0 es knows k) ei ek :=
  V.compatible i k ei ek hik hei hek (by rw [not_knows_of_dropped V hi hk]; exact Bool.false_ne_true)

end Target

/-- The channels the target `n` and the known events from `m` on depend on. -/
def RelevantChannel (M0 : RawState4 U E C) (s0 : DEMState W X U E C) (es : List (Event W X U E C))
    (knows : Nat → Nat → Bool) (n m : Nat) (c : E) : Prop :=
  ∃ k ek, m ≤ k ∧ k ≤ n ∧ (k = n ∨ knows k n = true) ∧ es[k]? = some ek ∧ TouchesAt (info M0 s0 es knows k) ek c

/-- The executors of the target `n` and of the known events from `m` on. -/
def RelevantExecutor (es : List (Event W X U E C)) (knows : Nat → Nat → Bool) (n m : Nat) (y : U) : Prop :=
  ∃ k ek, m ≤ k ∧ k ≤ n ∧ (k = n ∨ knows k n = true) ∧ es[k]? = some ek ∧ ExecutorOf ek y

/-- Sums of what events of `S` before `n` that `n` does not know write to `q`. -/
inductive DroppedSum (es : List (Event W X U E C)) (knows : Nat → Nat → Bool) (S : Nat → Bool) (n : Nat) :
    Endpoint E → C → Prop
  | zero (q : Endpoint E) : DroppedSum es knows S n q 0
  | add {q : Endpoint E} {z : C} {i : Nat} {ei : Event W X U E C} :
      DroppedSum es knows S n q z → i < n → S i = true → knows i n = false → es[i]? = some ei →
      DroppedSum es knows S n q (z + writesTo q ei.steps)

/-- For each record of the run on `S` at `m`: whether the target `n` knows its event. The
    initial journal's records are kept. -/
def keptRecords (s0 : DEMState W X U E C) (es : List (Event W X U E C)) (knows : Nat → Nat → Bool) (S : Nat → Bool)
    (n m : Nat) : List Bool :=
  List.replicate s0.k.J.length true ++ keptMask es S (fun i => knows i n) s0.k.η m

/-- Two rights related: the same holder, identity and count, agreeing views, and observation
    positions related by the kept records `b`. -/
def RightRel (b : List Bool) (len : Nat) : Option (Right W X E C) → Option (Right W X E C) → Prop
  | none, none => True
  | some rG, some rI => rG.holder = rI.holder ∧ rG.id = rI.id ∧ rG.count = rI.count ∧ rG.view.Agree rI.view ∧
      rG.observedAt ≤ len ∧ rI.observedAt = countTrue (b.take rG.observedAt)
  | _, _ => False

theorem LocalView.Agree.refl (Λ : LocalView E C) : Λ.Agree Λ := ⟨rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩

theorem LocalView.Agree.trans {Λ1 Λ2 Λ3 : LocalView E C} (h12 : Λ1.Agree Λ2) (h23 : Λ2.Agree Λ3) : Λ1.Agree Λ3 :=
  ⟨h12.data.trans h23.data, fun r => (h12.owned r).trans (h23.owned r),
   fun r hr => (h12.incoming r hr).trans (h23.incoming r ((h12.owned r).1 hr))⟩

/-- The relation, at `m ≤ n`, between the run on a knowledge-closed `S` containing the target
    `n` and the run on the events `n` knows: on the rights, issued identities, names, allocation
    indices, identity and declared context that `n` and the known events depend on. -/
structure RunRel (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s0 : DEMState W X U E C) (es : List (Event W X U E C))
    (knows : Nat → Nat → Bool) (S : Nat → Bool) (n m : Nat) : Prop where
  right : ∀ cre, (∀ i ei, i < m → S i = true → knows i n = false → es[i]? = some ei → ei.rightOf ≠ some cre) →
    RightRel (keptRecords s0 es knows S n m) (runOn M0 s0 es S m).k.J.length
      ((runOn M0 s0 es S m).right cre) ((runOn M0 s0 es (fun i => knows i n) m).right cre)
  issued : ∀ x, (∀ i ei, i < m → S i = true → knows i n = false → es[i]? = some ei → ei.issue ≠ some x) →
    ((runOn M0 s0 es S m).issued x ↔ (runOn M0 s0 es (fun i => knows i n) m).issued x)
  pair : PairRel (RelevantChannel M0 s0 es knows n m) (RelevantExecutor es knows n m) ((es[n]?).bind Event.actor)
    (DroppedSum es knows S n) (runOn M0 s0 es (fun i => knows i n) m).k.M (runOn M0 s0 es S m).k.M
  idx : ∀ c, RelevantChannel M0 s0 es knows n m c →
    allocIndex ((identities M0 (runOn M0 s0 es (fun i => knows i n) m).k.J).channel c) =
      countTrue ((keptRecords s0 es knows S n m).take (allocIndex ((identities M0 (runOn M0 s0 es S m).k.J).channel c)))
  exec : ∀ a, (es[n]?).bind Event.actor = some a →
    (identities M0 (runOn M0 s0 es S m).k.J).executor a = (identities M0 (runOn M0 s0 es (fun i => knows i n) m).k.J).executor a
  decl : ∀ cre, (es[n]?).bind Event.rightOf = some cre →
    lastDeclaredContext cre (runOn M0 s0 es S m).k.J = lastDeclaredContext cre (runOn M0 s0 es (fun i => knows i n) m).k.J

/-! ## The journals of the two runs -/

section Journals

variable {S : Nat → Bool} {n : Nat}

theorem keptRecords_zero : keptRecords s0 es knows S n 0 = List.replicate s0.k.J.length true := by
  simp [keptRecords, keptMask]

theorem keptRecords_succ (m : Nat) :
    keptRecords s0 es knows S n (m + 1) = keptRecords s0 es knows S n m ++
      (if S m then (((es[m]?).map (Event.shape s0.k.η)).getD []).map (fun _ => knows m n) else []) := by
  simp [keptRecords, keptMask, List.append_assoc]

theorem length_keptRecords (m : Nat) :
    (keptRecords s0 es knows S n m).length = (runOn M0 s0 es S m).k.J.length := by
  rw [runOn_journal_length]; simp [keptRecords, length_keptMask]

/-- The run on the events `n` knows keeps the records of the run on `S` the mask keeps. -/
theorem keepOn_keptRecords (hS : KnowledgeClosed knows S) (hSn : S n = true) {m : Nat} (hm : m ≤ n) :
    keepOn ((runOn M0 s0 es S m).k.J.map eraseRecord) (keptRecords s0 es knows S n m) =
      (runOn M0 s0 es (fun i => knows i n) m).k.J.map eraseRecord := by
  rw [runOn_journal, runOn_journal, keptRecords, keepOn_append' _ _ _ _ (by simp),
    show List.replicate s0.k.J.length true = List.replicate (s0.k.J.map eraseRecord).length true by simp,
    keepOn_replicate_true, keepOn_shapes]
  exact fun i _ hi => hS i n hi hSn

theorem countTrue_keptRecords (hS : KnowledgeClosed knows S) (hSn : S n = true) {m : Nat} (hm : m ≤ n) :
    countTrue (keptRecords s0 es knows S n m) = (runOn M0 s0 es (fun i => knows i n) m).k.J.length := by
  have := congrArg List.length (keepOn_keptRecords (M0 := M0) (s0 := s0) (es := es) hS hSn hm)
  rw [length_keepOn _ _ (by rw [List.length_map, length_keptRecords])] at this
  simpa using this

theorem countTrue_take_replicate (L o : Nat) (h : o ≤ L) : countTrue ((List.replicate L true).take o) = o := by
  rw [List.take_replicate, Nat.min_eq_left h, countTrue_replicate_true]

end Journals

/-! ## Records up to read remainders -/

theorem stepChannel_erase (t : GlobalStep U E C) (c : E) : StepChannel (eraseRemainder t) c ↔ StepChannel t c := by
  cases t <;> exact Iff.rfl

theorem readsOrWrites_erase (t : GlobalStep U E C) : ReadsOrWrites (eraseRemainder t) ↔ ReadsOrWrites t := by
  cases t <;> exact Iff.rfl

theorem createsOrEnds_erase (t : GlobalStep U E C) (y : U) : CreatesOrEnds (eraseRemainder t) y ↔ CreatesOrEnds t y := by
  cases t <;> exact Iff.rfl

theorem exists_erase_mem {w w' : List (GlobalStep U E C)} (h : w.map eraseRemainder = w'.map eraseRemainder)
    {t : GlobalStep U E C} (ht : t ∈ w) : ∃ t' ∈ w', eraseRemainder t' = eraseRemainder t := by
  have : eraseRemainder t ∈ w'.map eraseRemainder := h ▸ List.mem_map_of_mem ht
  obtain ⟨t', ht', he⟩ := List.mem_map.1 this
  exact ⟨t', ht', he⟩

/-- A commit's record at any state is its steps, up to read remainders. -/
theorem recordAt_erase (s : DEMState W X U E C) (cre : ExecutorIdentity U) (w : W) (x : X) (n : Nat) (a : U)
    (lw : List (LocalStep E C)) (t : List (GlobalStep U E C)) (next : Option (LocalView E C)) :
    (recordAt M0 s cre lw t).map eraseRemainder =
      (Event.commit cre w x n a lw t next : Event W X U E C).steps.map eraseRemainder :=
  rerealize_erase _ _ lw t

theorem stepsTouch_of_erase {e : Event W X U E C} {w : List (GlobalStep U E C)}
    (h : w.map eraseRemainder = e.steps.map eraseRemainder) {t : GlobalStep U E C} (ht : t ∈ w) {c : E}
    (hc : StepChannel t c) : StepsTouch e c := by
  obtain ⟨t', ht', he⟩ := exists_erase_mem h ht
  exact ⟨t', ht', (stepChannel_erase t' c).1 (he ▸ (stepChannel_erase t c).2 hc)⟩

theorem readsOrWrites_of_erase {e : Event W X U E C} {w : List (GlobalStep U E C)}
    (h : w.map eraseRemainder = e.steps.map eraseRemainder) {t : GlobalStep U E C} (ht : t ∈ w) {c : E}
    (hc : StepChannel t c) (hrw : OnlyReadsOrWrites e c) : ReadsOrWrites t := by
  obtain ⟨t', ht', he⟩ := exists_erase_mem h ht
  have := hrw t' ht' ((stepChannel_erase t' c).1 (he ▸ (stepChannel_erase t c).2 hc))
  exact (readsOrWrites_erase t).1 (he ▸ (readsOrWrites_erase t').2 this)

theorem executorOf_of_erase {e : Event W X U E C} {w : List (GlobalStep U E C)}
    (h : w.map eraseRemainder = e.steps.map eraseRemainder) {t : GlobalStep U E C} (ht : t ∈ w) {y : U}
    (hc : CreatesOrEnds t y) : ExecutorOf e y := by
  obtain ⟨t', ht', he⟩ := exists_erase_mem h ht
  exact .inr ⟨t', ht', (createsOrEnds_erase t' y).1 (he ▸ (createsOrEnds_erase t y).2 hc)⟩

/-! ## Footprints along an execution -/

/-- Along an execution of `a`, the footprint of a step other than `terminate` names the channels
    the step names, and the executors `a` and those it creates. -/
theorem footprint_of_executionPath {a : U} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, ExecutionPath ℓ a M w →
      ∀ (k : Nat) t, w[k]? = some t → (∀ x, t ≠ .terminate x) →
        (∀ c, (footprint (applyPath M (w.take k)) t).channels c → StepChannel t c) ∧
        (∀ y, (footprint (applyPath M (w.take k)) t).executors y → y = a ∨ CreatesOrEnds t y)
  | _, [], _, _, _, h, _ => by simp at h
  | M, t :: w, ⟨_, ha, hw⟩, 0, t', h, hn => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨fun c hc => (stepChannel_iff_touches hn).2 ((footprint_channels_iff _ _ c).1 hc), fun y hy => ?_⟩
    simp only [List.take_zero, applyPath] at hy
    cases t with
    | compute b d => exact .inl (by rw [show y = b from hy]; exact Option.some.inj ha)
    | write p d v => exact .inl (Option.some.inj (hy.symm.trans ha))
    | read p u v => exact .inl (Option.some.inj (hy.symm.trans ha))
    | spawn b c v e σ =>
      rcases hy with hy | hy
      · exact .inl (by rw [hy]; exact Option.some.inj ha)
      · exact .inr hy
    | duplicate => exact hy.elim
    | transfer => exact hy.elim
    | close => exact hy.elim
    | terminate x => exact absurd rfl (hn x)
  | M, t :: w, ⟨_, _, hw⟩, k + 1, t', h, hn => by
    have := footprint_of_executionPath hw k t' (by simpa using h) hn
    simpa only [List.take_succ_cons, applyPath] using this

/-! ## Sums of dropped writes -/

theorem sumOf_eq_zero {α : Type} {f : α → C} : ∀ {l : List α}, (∀ r ∈ l, f r = 0) → sumOf f l = 0
  | [], _ => rfl
  | r :: l, h => by
    rw [sumOf_cons, h r (List.mem_cons_self ..), sumOf_eq_zero (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')),
      CommMonoid.add_zero]

theorem droppedSum_sumOf {S : Nat → Bool} {n : Nat} {q : Endpoint E} {α : Type} {f : α → C} :
    ∀ {l : List α}, (∀ r ∈ l, f r = 0 ∨ ∃ i ei, i < n ∧ S i = true ∧ knows i n = false ∧ es[i]? = some ei ∧
      f r = writesTo q ei.steps) → DroppedSum es knows S n q (sumOf f l)
  | [], _ => .zero q
  | r :: l, h => by
    have ih := droppedSum_sumOf (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    rw [sumOf_cons, CommMonoid.add_comm]
    rcases h r (List.mem_cons_self ..) with h0 | ⟨i, ei, hi, hS, hk, he, hf⟩
    · rw [h0, CommMonoid.add_zero]; exact ih
    · rw [hf]; exact .add ih hi hS hk he

theorem writesTo_eq_zero_of_not_touch {e : Event W X U E C} {c : E} (h : ¬ StepsTouch e c) (σ : Sign) :
    writesTo ⟨c, σ⟩ e.steps = 0 := by
  suffices ∀ w : List (GlobalStep U E C), (∀ t ∈ w, ¬ StepChannel t c) → writesTo ⟨c, σ⟩ w = 0 from
    this _ (fun t ht hc => h ⟨t, ht, hc⟩)
  intro w hw
  induction w with
  | nil => rfl
  | cons t w ih =>
    have ih' := ih (fun t' ht' => hw t' (List.mem_cons_of_mem _ ht'))
    cases t with
    | write p d v =>
      rw [writesTo_cons_write, ih', CommMonoid.add_zero]
      have : p.channel ≠ c := fun he => hw _ (List.mem_cons_self ..) he.symm
      rw [if_neg (fun he => this (by rw [he]))]
    | _ => rw [writesTo_cons_of_not_write _ (by simp [IsWrite])]; exact ih'

/-! ## Effects of events on rights and issued identities -/

theorem applyEvent_right_ne (s : DEMState W X U E C) {e : Event W X U E C} {cre : ExecutorIdentity U}
    (h : e.rightOf ≠ some cre) : (applyEvent M0 s e).right cre = s.right cre := by
  have hne : ∀ c, e.rightOf = some c → cre ≠ c := fun c hc he => h (by rw [hc, he])
  cases e <;> simp only [applyEvent] <;>
    first | rfl | exact if_neg (hne _ rfl)

theorem applyEvent_issued_ne (s : DEMState W X U E C) {e : Event W X U E C} {x : X} (h : e.issue ≠ some x) :
    (applyEvent M0 s e).issued x ↔ s.issued x := by
  cases e with
  | acquire cre w x' a =>
    have : x ≠ x' := fun he => h (by rw [he]; rfl)
    simp only [applyEvent]; exact ⟨fun h' => h'.resolve_right this, .inl⟩
  | _ => exact Iff.rfl

theorem applyEvent_k_of_not_commit (s : DEMState W X U E C) {e : Event W X U E C} (h : ¬ e.IsCommit) :
    (applyEvent M0 s e).k = s.k := by
  cases e <;> first | rfl | exact absurd trivial h

theorem RightRel.extend {b b' : List Bool} {len len' : Nat} {r r' : Option (Right W X E C)}
    (h : RightRel b len r r') (hb : len = b.length) (hl : len ≤ len') : RightRel (b ++ b') len' r r' := by
  cases r with
  | none => cases r' with
    | none => trivial
    | some => exact h.elim
  | some rG => cases r' with
    | none => exact h.elim
    | some rI =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨h1, h2, h3, h4, Nat.le_trans h5 hl, by rw [countTrue_take_append _ _ (hb ▸ h5), h6]⟩

theorem ownerOf_applyPath_of_not {c : E} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, (∀ t ∈ w, ¬ StepChannel t c) →
      ∀ σ, ownerOf (applyPath M w) ⟨c, σ⟩ = ownerOf M ⟨c, σ⟩
  | _, [], _, _ => rfl
  | M, t :: w, h, σ => by
    show ownerOf (applyPath (apply M t) w) ⟨c, σ⟩ = _
    rw [ownerOf_applyPath_of_not (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
      ownerOf_apply_of_not (fun hc => absurd hc (h t (List.mem_cons_self ..)))]

/-! ## The relation at the start -/

theorem runRel_zero (hv : Valid4 M0) (hs0 : DEMReachable ℓ M0 s0) (S : Nat → Bool) (n : Nat) :
    RunRel ℓ M0 s0 es knows S n 0 := by
  have hk : ∀ T : Nat → Bool, runOn M0 s0 es T 0 = s0 := fun _ => rfl
  refine ⟨fun cre _ => ?_, fun x _ => by rw [hk, hk], ?_, fun c _ => ?_, fun a _ => by rw [hk, hk],
    fun cre _ => by rw [hk, hk]⟩
  · rw [hk, hk, keptRecords_zero]
    cases hr : s0.right cre with
    | none => trivial
    | some r =>
      have hobs := (held_views_related (ℓ := ℓ) (M0 := M0) hv s0 hs0 cre r hr).1
      exact ⟨rfl, rfl, rfl, LocalView.Agree.refl _, hobs, (countTrue_take_replicate _ _ hobs).symm⟩
  · rw [hk, hk]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl,
      fun _ _ _ _ => ⟨0, .zero _, by cases payloadOf s0.k.M _ <;> simp [CommMonoid.add_zero]⟩⟩
  · rw [hk, hk, keptRecords_zero, countTrue_take_replicate _ _ allocIndex_le]

end Entelia.Distributed
