/-
  Entelia DEM — Proofs: refinement of a distributed execution (`spec/distributed.md` D15)

  A valid segment's events, applied in the selected order, form a DEM run (`segment_refines`).
  The proof is by induction on the position of an event, for every knowledge-closed set of
  events at once. The run on such a set is related to the run of the events an event knows (its
  information) on the names, rights and records the event depends on (`RunRelAt`). The relation
  is kept through events the target does not know (`runRel_dropped`) and events it knows
  (`runRel_kept`, `commit_shift`). It carries the target's transition over from its information
  (`target_step`).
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

/-- The event at `j` is a DEM transition on its information, for its executor. -/
def StepOnInformation (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s0 : DEMState W X U E C) (es : List (Event W X U E C))
    (knows : Nat → Nat → Bool) (j : Nat) (e : Event W X U E C) : Prop :=
  DEMStep ℓ M0 (info M0 s0 es knows j) e.label (applyEvent M0 (info M0 s0 es knows j) e) ∧
    ∀ cre a, e.rightOf = some cre → e.actor = some a → (identities M0 (info M0 s0 es knows j).k.J).executor a = some cre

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

variable (V : CoherentSegment M0 s0 es knows)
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

/-- The relation, at `m ≤ n`, between a state `G` of the run on a knowledge-closed `S`
    containing the target `n` and the state `I` of the run on the events `n` knows, with the
    kept records `b`: on the rights, issued identities, names, allocation indices, identity and
    declared context that `n` and the known events from `m` on depend on. -/
structure RunRelAt (M0 : RawState4 U E C) (s0 : DEMState W X U E C) (es : List (Event W X U E C))
    (knows : Nat → Nat → Bool) (S : Nat → Bool) (n m : Nat) (b : List Bool) (G I : DEMState W X U E C) : Prop where
  right : ∀ cre, (∀ i ei, i < m → S i = true → knows i n = false → es[i]? = some ei → ei.rightOf ≠ some cre) →
    RightRel b G.k.J.length (G.right cre) (I.right cre)
  issued : ∀ x, (∀ i ei, i < m → S i = true → knows i n = false → es[i]? = some ei → ei.issue ≠ some x) →
    (G.issued x ↔ I.issued x)
  pair : PairRel (RelevantChannel M0 s0 es knows n m) (RelevantExecutor es knows n m) ((es[n]?).bind Event.actor)
    (DroppedSum es knows S n) I.k.M G.k.M
  idx : ∀ c, RelevantChannel M0 s0 es knows n m c →
    allocIndex ((identities M0 I.k.J).channel c) = countTrue (b.take (allocIndex ((identities M0 G.k.J).channel c)))
  exec : ∀ a, (es[n]?).bind Event.actor = some a →
    (identities M0 G.k.J).executor a = (identities M0 I.k.J).executor a
  decl : ∀ cre, (es[n]?).bind Event.rightOf = some cre →
    lastDeclaredContext cre G.k.J = lastDeclaredContext cre I.k.J

/-- The relation at `m` between the run on `S` and the run on the events the target `n` knows. -/
def RunRel (M0 : RawState4 U E C) (s0 : DEMState W X U E C) (es : List (Event W X U E C))
    (knows : Nat → Nat → Bool) (S : Nat → Bool) (n m : Nat) : Prop :=
  RunRelAt M0 s0 es knows S n m (keptRecords s0 es knows S n m) (runOn M0 s0 es S m)
    (runOn M0 s0 es (fun i => knows i n) m)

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

/-! ## The records an event appends -/

/-- The steps an event applies at `s`: its commit's record realized there. -/
def stepsAt (M0 : RawState4 U E C) (s : DEMState W X U E C) : Event W X U E C → List (GlobalStep U E C)
  | .commit cre _ _ _ _ lw t _ => recordAt M0 s cre lw t
  | _ => []

/-- The records an event appends at `s`. -/
def recordsAt (M0 : RawState4 U E C) (s : DEMState W X U E C) : Event W X U E C → List (Record U E C)
  | .commit cre _ _ _ _ lw t _ => [⟨s.k.η, cre, recordAt M0 s cre lw t, none⟩]
  | .commitEmpty cre _ _ _ _ V => [⟨s.k.η, cre, [], some V⟩]
  | _ => []

theorem applyEvent_M (s : DEMState W X U E C) (e : Event W X U E C) :
    (applyEvent M0 s e).k.M = applyPath s.k.M (stepsAt M0 s e) := by
  cases e <;> rfl

theorem applyEvent_J (s : DEMState W X U E C) (e : Event W X U E C) :
    (applyEvent M0 s e).k.J = s.k.J ++ recordsAt M0 s e := by
  cases e <;> simp [applyEvent, recordsAt]

theorem stepsAt_erase (s : DEMState W X U E C) (e : Event W X U E C) :
    (stepsAt M0 s e).map eraseRemainder = e.steps.map eraseRemainder := by
  cases e with
  | commit cre w x n a lw t next => exact recordAt_erase s cre w x n a lw t next
  | _ => rfl

theorem mem_recordsAt {s : DEMState W X U E C} {e : Event W X U E C} {r : Record U E C} (h : r ∈ recordsAt M0 s e) :
    e.rightOf = some r.actorIdentity ∧ r.steps.map eraseRemainder = e.steps.map eraseRemainder := by
  cases e with
  | commit cre w x n a lw t next =>
    simp only [recordsAt, List.mem_singleton] at h; subst h
    exact ⟨rfl, recordAt_erase s cre w x n a lw t next⟩
  | commitEmpty cre w x n a V =>
    simp only [recordsAt, List.mem_singleton] at h; subst h; exact ⟨rfl, rfl⟩
  | _ => simp [recordsAt] at h

theorem length_recordsAt (s : DEMState W X U E C) (e : Event W X U E C) (η : Nat) :
    (recordsAt M0 s e).length = (e.shape η).length := by
  cases e <;> rfl

theorem stepsAt_eq_nil_of_not_commit (s : DEMState W X U E C) {e : Event W X U E C}
    (h : ∀ cre w x n a lw t next, e ≠ .commit cre w x n a lw t next) : stepsAt M0 s e = [] := by
  cases e with
  | commit cre w x n a lw t next => exact absurd rfl (h cre w x n a lw t next)
  | _ => rfl

theorem identities_append_executor_records {y : U} :
    ∀ (J rs : List (Record U E C)), (∀ r ∈ rs, ∀ t ∈ r.steps, ¬ CreatesOrEnds t y) →
      (identities M0 (J ++ rs)).executor y = (identities M0 J).executor y
  | _, [], _ => by rw [List.append_nil]
  | J, r :: rs, h => by
    rw [show J ++ r :: rs = (J ++ [r]) ++ rs by simp,
      identities_append_executor_records _ rs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')),
      identities_append_executor_kept J r (h r (List.mem_cons_self ..))]

theorem identities_append_channel_records {c : E} :
    ∀ (J rs : List (Record U E C)), (∀ r ∈ rs, ∀ t ∈ r.steps, StepChannel t c → ReadsOrWrites t) →
      (identities M0 (J ++ rs)).channel c = (identities M0 J).channel c
  | _, [], _ => by rw [List.append_nil]
  | J, r :: rs, h => by
    rw [show J ++ r :: rs = (J ++ [r]) ++ rs by simp,
      identities_append_channel_records _ rs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')),
      identities_append_single]
    exact identitiesPath_channel_kept (h r (List.mem_cons_self ..))

theorem lastDeclaredContext_append_records {cre : ExecutorIdentity U} :
    ∀ (J rs : List (Record U E C)), (∀ r ∈ rs, r.actorIdentity ≠ cre) →
      lastDeclaredContext cre (J ++ rs) = lastDeclaredContext cre J
  | _, [], _ => by rw [List.append_nil]
  | J, r :: rs, h => by
    rw [show J ++ r :: rs = (J ++ [r]) ++ rs by simp,
      lastDeclaredContext_append_records _ rs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')),
      lastDeclaredContext_append, if_neg (h r (List.mem_cons_self ..))]

instance (e : Event W X U E C) (c : E) : Decidable (StepsTouch e c) := by
  unfold StepsTouch; infer_instance

/-! ## The relation at the start -/

theorem runRel_zero (hv : Valid4 M0) (hs0 : DEMReachable ℓ M0 s0) (S : Nat → Bool) (n : Nat) :
    RunRel M0 s0 es knows S n 0 := by
  have hk : ∀ T : Nat → Bool, runOn M0 s0 es T 0 = s0 := fun _ => rfl
  unfold RunRel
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

/-! ## Relevant names -/

theorem relevantChannel_succ {n m : Nat} {c : E} (h : RelevantChannel M0 s0 es knows n (m + 1) c) :
    RelevantChannel M0 s0 es knows n m c := by
  obtain ⟨k, ek, h1, h2⟩ := h; exact ⟨k, ek, by omega, h2⟩

theorem relevantExecutor_succ {n m : Nat} {y : U} (h : RelevantExecutor es knows n (m + 1) y) :
    RelevantExecutor es knows n m y := by
  obtain ⟨k, ek, h1, h2⟩ := h; exact ⟨k, ek, by omega, h2⟩

theorem bind_eq_some_iff' {α β : Type} {o : Option α} {f : α → Option β} {b : β} :
    o.bind f = some b ↔ ∃ a, o = some a ∧ f a = some b := by
  cases o <;> simp

theorem relevantExecutor_target {n m : Nat} {a : U} (hm : m ≤ n) (ha : (es[n]?).bind Event.actor = some a) :
    RelevantExecutor es knows n m a := by
  obtain ⟨en, hen, hact⟩ := bind_eq_some_iff'.1 ha
  exact ⟨n, en, hm, Nat.le_refl _, .inl rfl, hen, .inl hact⟩

/-- What the target's executor owns in the run on the events the target knows is on a channel
    the target or a known event from there on depends on. -/
theorem relevant_of_owned {n : Nat} {a : U} (ha : (es[n]?).bind Event.actor = some a) :
    ∀ d m, m + d = n → ∀ p, ownerOf (runOn M0 s0 es (fun i => knows i n) m).k.M p = some a →
      RelevantChannel M0 s0 es knows n m p.channel
  | 0, m, hm, p, hp => by
    obtain ⟨en, hen, hact⟩ := bind_eq_some_iff'.1 ha
    simp only [Nat.add_zero] at hm; subst hm
    exact ⟨m, en, Nat.le_refl _, Nat.le_refl _, .inl rfl, hen, .inr ⟨a, p.sign, hact, hp⟩⟩
  | d + 1, m, hm, p, hp => by
    have ih := relevant_of_owned ha d (m + 1) (by omega) p
    have hstay : ownerOf (runOn M0 s0 es (fun i => knows i n) (m + 1)).k.M p = some a →
        RelevantChannel M0 s0 es knows n m p.channel := fun h' => relevantChannel_succ (ih h')
    cases he : es[m]? with
    | none => exact hstay (by rw [runOn_succ_skip (S := fun i => knows i n) (m := m) (fun e h' => by simp [he] at h')]; exact hp)
    | some e =>
      cases hT : knows m n with
      | false => exact hstay (by rw [runOn_succ_skip (S := fun i => knows i n) (m := m) (fun e' _ => hT)]; exact hp)
      | true =>
        by_cases hst : StepsTouch e p.channel
        · exact ⟨m, e, Nat.le_refl _, by omega, .inr hT, he, .inl hst⟩
        · apply hstay
          rw [runOn_succ_apply (S := fun i => knows i n) he hT, applyEvent_M]
          obtain ⟨c, σ⟩ := p
          rw [ownerOf_applyPath_of_not (fun t ht hc => hst (stepsTouch_of_erase (stepsAt_erase _ e) ht hc))]
          exact hp

/-! ## A step the target does not depend on -/

section Steps

variable (V : CoherentSegment M0 s0 es knows)
include V

/-- A position no event of `S` occupies keeps the relation. -/
theorem runRel_skip {S : Nat → Bool} {n m : Nat} (h : RunRel M0 s0 es knows S n m)
    (hS : ∀ e, es[m]? = some e → S m = false) (hT : ∀ e, es[m]? = some e → knows m n = false) :
    RunRel M0 s0 es knows S n (m + 1) := by
  have hb : keptRecords s0 es knows S n (m + 1) = keptRecords s0 es knows S n m := by
    rw [keptRecords_succ]
    cases he : es[m]? with
    | none => simp
    | some e => simp [hS e he]
  unfold RunRel at h ⊢
  rw [runOn_succ_skip hS, runOn_succ_skip (S := fun i => knows i n) hT, hb]
  exact ⟨fun cre hc => h.right cre (fun i ei hi => hc i ei (by omega)),
    fun x hx => h.issued x (fun i ei hi => hx i ei (by omega)),
    h.pair.mono (fun _ => relevantChannel_succ) (fun _ => relevantExecutor_succ) (fun _ _ h' => h'),
    fun c hc => h.idx c (relevantChannel_succ hc), h.exec, h.decl⟩

/-- An event of `S` the target does not know keeps the relation, with its writes pending. -/
theorem runRel_dropped {S : Nat → Bool} {n m : Nat} {e : Event W X U E C} (h : RunRel M0 s0 es knows S n m)
    (hmn : m < n) (he : es[m]? = some e) (hSm : S m = true) (hkn : knows m n = false)
    (hgood : EventStep ℓ M0 (runOn M0 s0 es S m) e) :
    RunRel M0 s0 es knows S n (m + 1) := by
  have hcomp : ∀ k ek, m < k → k ≤ n → (k = n ∨ knows k n = true) → es[k]? = some ek →
      Compatible (info M0 s0 es knows k) e ek :=
    fun k ek hk _ hkk hek => compatible_of_dropped V hk hkn hkk he hek
  have hb : keptRecords s0 es knows S n (m + 1) =
      keptRecords s0 es knows S n m ++ (e.shape s0.k.η).map (fun _ => false) := by
    rw [keptRecords_succ]; simp [hSm, he, hkn]
  have hI : runOn M0 s0 es (fun i => knows i n) (m + 1) = runOn M0 s0 es (fun i => knows i n) m :=
    runOn_succ_skip (fun e' _ => hkn)
  have hG := runOn_succ_apply (M0 := M0) (s0 := s0) he hSm
  have hlenb : (runOn M0 s0 es S m).k.J.length = (keptRecords s0 es knows S n m).length := (length_keptRecords m).symm
  -- executors the dropped event acts for or creates are not relevant
  have hnotY : ∀ y, ExecutorOf e y → ¬ RelevantExecutor es knows n (m + 1) y :=
    fun y hy ⟨k, ek, hk1, hk2, hkk, hek, hx⟩ => (hcomp k ek (by omega) hk2 hkk hek).executors y hy hx
  -- on relevant channels, the dropped event only reads and writes
  have hrw : ∀ c, RelevantChannel M0 s0 es knows n (m + 1) c → StepsTouch e c → OnlyReadsOrWrites e c :=
    fun c ⟨k, ek, hk1, hk2, hkk, hek, hT⟩ hst => ((hcomp k ek (by omega) hk2 hkk hek).channels c hst hT).1
  have hrecrw : ∀ r ∈ recordsAt M0 (runOn M0 s0 es S m) e, ∀ c, RelevantChannel M0 s0 es knows n (m + 1) c → ∀ t ∈ r.steps,
      StepChannel t c → ReadsOrWrites t := fun r hr c hc t ht htc => by
    have hre := (mem_recordsAt hr).2
    exact readsOrWrites_of_erase hre ht htc (hrw c hc (stepsTouch_of_erase hre ht htc))
  unfold RunRel at h ⊢
  rw [hG, hI, hb]
  refine ⟨fun cre hc => ?_, fun x hx => ?_, ?_, fun c hc => ?_, fun a ha => ?_, fun cre hcre => ?_⟩
  · have hne : e.rightOf ≠ some cre := hc m e (Nat.lt_succ_self m) hSm hkn he
    rw [applyEvent_right_ne _ hne]
    exact (h.right cre (fun i ei hi => hc i ei (by omega))).extend hlenb (by rw [applyEvent_J]; simp)
  · rw [applyEvent_issued_ne _ (hx m e (Nat.lt_succ_self m) hSm hkn he)]
    exact h.issued x (fun i ei hi => hx i ei (by omega))
  · rw [applyEvent_M]
    have hY : ∀ a, (es[n]?).bind Event.actor = some a → RelevantExecutor es knows n (m + 1) a :=
      fun a ha => relevantExecutor_target (by omega) ha
    have hown : ∀ a p, (es[n]?).bind Event.actor = some a → ownerOf (runOn M0 s0 es (fun i => knows i n) m).k.M p = some a →
        RelevantChannel M0 s0 es knows n (m + 1) p.channel := fun a p ha hp =>
      relevant_of_owned ha (n - (m + 1)) (m + 1) (by omega) p (by rw [hI]; exact hp)
    have hp0 := h.pair.mono (fun _ => relevantChannel_succ) (fun _ => relevantExecutor_succ)
      (Z' := fun q z => DroppedSum es knows S n q (z + writesTo q (stepsAt M0 (runOn M0 s0 es S m) e))) (fun q z hz => by
        rw [← writesTo_erase, stepsAt_erase, writesTo_erase]; exact .add hz hmn hSm hkn he)
    cases e with
    | commit cre w x k a lw t next =>
      obtain ⟨Λ, obs, ρ, r, _, _, _, hreal, _⟩ := hgood
      exact pairRel_dropped_path (hnotY a (.inl rfl)) hown hY hp0 hreal.2.2.1
        (fun t' ht' y hy => hnotY y (executorOf_of_erase (stepsAt_erase (runOn M0 s0 es S m) _) ht' hy))
        (fun t' ht' c hc htc => readsOrWrites_of_erase (stepsAt_erase (runOn M0 s0 es S m) _) ht' htc
          (hrw c hc (stepsTouch_of_erase (stepsAt_erase (runOn M0 s0 es S m) _) ht' htc)))
    | _ => exact hp0.mono (fun _ h' => h') (fun _ h' => h') (fun q z hz => by
        simpa only [stepsAt, writesTo, CommMonoid.add_zero] using hz)
  · rw [applyEvent_J, identities_append_channel_records _ _ (fun r hr t ht htc => hrecrw r hr c hc t ht htc),
      countTrue_take_append _ _ (hlenb ▸ allocIndex_le)]
    exact h.idx c (relevantChannel_succ hc)
  · obtain ⟨en, hen, hact⟩ := bind_eq_some_iff'.1 ha
    rw [applyEvent_J, identities_append_executor_records]
    · exact h.exec a ha
    · intro r hr t ht hct
      exact (hcomp n en hmn (Nat.le_refl _) (.inl rfl) hen).executors a
        (executorOf_of_erase (mem_recordsAt hr).2 ht hct) (.inl hact)
  · obtain ⟨en, hen, hrn⟩ := bind_eq_some_iff'.1 hcre
    rw [applyEvent_J, lastDeclaredContext_append_records]
    · exact h.decl cre hcre
    · intro r hr hrc
      exact (hcomp n en hmn (Nat.le_refl _) (.inl rfl) hen).right r.actorIdentity (mem_recordsAt hr).1
        (by rw [hrn, hrc])

end Steps

/-! ## A commit the target depends on -/

/-- The arrivals at `p` from the records the mask `b` leaves out, after the cut of `p`. -/
def droppedArrivals (J : List (Record U E C)) (b : List Bool) (obs : Nat) (cre : ExecutorIdentity U)
    (κ : E → Option (ChannelIdentity E)) (p : Endpoint E) : C :=
  sumOf (fun j : Record U E C => if j.actorIdentity = cre then 0 else writesTo p.dual j.steps)
    ((keepOn (J.map eraseRecord) (b.map not)).drop (countTrue ((b.map not).take (max obs (allocIndex (κ p.channel))))))

theorem payloadOf_of_not_live {M : RawState4 U E C} {p : Endpoint E} (h : p.channel ∉ M.1.L) : payloadOf M p = none := by
  unfold payloadOf; rw [dif_neg h]

theorem not_readsOrWrites_alloc {t : GlobalStep U E C} (h : ∃ x c v e σ, t = .spawn x c v e σ) : ¬ ReadsOrWrites t := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; exact id

/-- An execution of `a` ends only `a`. -/
theorem terminate_actor_of_executionPath {ℓ : C → C → Prop} {a x : U} :
    ∀ {M : RawState4 U E C} {w : List (GlobalStep U E C)}, ExecutionPath ℓ a M w → .terminate x ∈ w → x = a
  | _, [], _, h => by cases h
  | M, t :: w, ⟨_, ha, hw⟩, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Option.some.inj ha
    · exact terminate_actor_of_executionPath hw h

section Commit

variable (V : CoherentSegment M0 s0 es knows)
include V

/-- **A commit the target depends on, in the two runs.** At related states, a commit of an
    event the target knows (or the target itself) is realized in the run on `S` as its record
    in the run on the known events with each read keeping the dropped arrivals more; that record
    keeps the relation, and is an execution there when it is the target's. -/
theorem commit_shift (hv : Valid4 M0) {S : Nat → Bool} {n k : Nat} {b : List Bool} {G I : DEMState W X U E C}
    (h : RunRelAt M0 s0 es knows S n k b G I) (hlen : G.k.J.length = b.length)
    (hJ : I.k.J.map eraseRecord = keepOn (G.k.J.map eraseRecord) b)
    (hdrop : ∀ r ∈ keepOn (G.k.J.map eraseRecord) (b.map not), ∃ i ei, i < k ∧ S i = true ∧ knows i n = false ∧
      es[i]? = some ei ∧ ∀ q, writesTo q r.steps = writesTo q ei.steps)
    (hk : k ≤ n) (hkept : k = n ∨ knows k n = true) {cre : ExecutorIdentity U} {w : W} {x : X} {c : Nat} {a : U}
    {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)} {next : Option (LocalView E C)}
    (he : es[k]? = some (.commit cre w x c a lw t next))
    (hGr : DEMReachable ℓ M0 G) (hIr : DEMReachable ℓ M0 I)
    (hI : EventStep ℓ M0 I (.commit cre w x c a lw t next))
    (hidG : (identities M0 G.k.J).executor a = some cre)
    (hinfo : ∀ p, ownerOf G.k.M p = some a → ownerOf (info M0 s0 es knows k).k.M p = some a) :
    ∃ Δ : Endpoint E → C, recordAt M0 G cre lw t = shiftReads Δ (recordAt M0 I cre lw t) ∧
      (∀ ρ, RealizationWalk a id (arrivals I.k.J (observedPosition I cre) cre (identities M0 I.k.J).channel) lw
          (recordAt M0 I cre lw t) ρ →
        RealizationWalk a id (arrivals G.k.J (observedPosition G cre) cre (identities M0 G.k.J).channel) lw
          (recordAt M0 G cre lw t) ρ) ∧
      PairRel (RelevantChannel M0 s0 es knows n k) (RelevantExecutor es knows n k) ((es[n]?).bind Event.actor)
        (DroppedSum es knows S n) (applyPath I.k.M (recordAt M0 I cre lw t)) (applyPath G.k.M (recordAt M0 G cre lw t)) ∧
      ((es[n]?).bind Event.actor = some a → ExecutionPath ℓ a G.k.M (recordAt M0 G cre lw t)) := by
  obtain ⟨ΛI, obsI, ρI, resI, hrI, hidI, hlx, hreal, _⟩ := hI
  have hobsI : observedPosition I cre = obsI := observedPosition_of hrI
  -- the right in the run on `S`
  have hnodrop : ∀ i ei, i < k → S i = true → knows i n = false → es[i]? = some ei → ei.rightOf ≠ some cre :=
    fun i ei hi _ hin hei hc => (compatible_of_dropped V hi hin hkept hei he).right cre hc rfl
  have hrr := h.right cre hnodrop
  rw [hrI] at hrr
  cases hrG : G.right cre with
  | none => rw [hrG] at hrr; exact hrr.elim
  | some rG =>
  rw [hrG] at hrr
  obtain ⟨-, -, -, hagree, hobsle, hobs⟩ := hrr
  have hobsG : observedPosition G cre = rG.observedAt := by simp [observedPosition, hrG]
  rw [hobsI, hobsG]
  -- the views are related to both runs
  have hvG := (held_views_related (ℓ := ℓ) (M0 := M0) hv G hGr cre rG hrG).2
  have hvI := (held_views_related (ℓ := ℓ) (M0 := M0) hv I hIr cre _ hrI).2
  obtain ⟨aG, haG, -, hvG⟩ := hvG
  obtain ⟨aI, haI, -, hvI⟩ := hvI
  have hinjG := (relatedInvariant_of_reachable hv hGr).1.2.2.2.2.2.1
  have hinjI := (relatedInvariant_of_reachable hv hIr).1.2.2.2.2.2.1
  have haG' : aG = a := hinjG _ _ cre haG hidG
  have haI' : aI = a := hinjI _ _ cre haI hidI
  rw [haG'] at hvG; rw [haI'] at hvI
  -- the channels of the view are relevant
  have hrel : ∀ p, ΛI.owned p → RelevantChannel M0 s0 es knows n k p.channel := fun p hp =>
    ⟨k, _, Nat.le_refl _, hk, hkept, he, .inr ⟨a, p.sign, rfl, by
      have := hinfo p (hvG p ((hagree.owned p).2 hp)).1; cases p; exact this⟩⟩
  -- the dropped arrivals
  let Δ : Endpoint E → C := fun q =>
    droppedArrivals G.k.J b rG.observedAt cre (identities M0 G.k.J).channel q.dual
  have hsplit : ∀ p, RelevantChannel M0 s0 es knows n k p.channel →
      arrivals G.k.J rG.observedAt cre (identities M0 G.k.J).channel p =
        arrivals I.k.J obsI cre (identities M0 I.k.J).channel p + Δ p.dual := by
    intro p hp
    have := arrivals_split (cre := cre) (p := p) (κG := (identities M0 G.k.J).channel)
      (κI := (identities M0 I.k.J).channel) hlen hJ
      (by rw [countTrue_take_max, ← hobs, ← h.idx _ hp])
    simpa only [Δ, droppedArrivals, Endpoint.dual_dual] using this
  -- dropped records are writes of dropped events
  have hdropSum : ∀ q, DroppedSum es knows S n q (Δ q) := by
    intro q
    apply droppedSum_sumOf
    intro r hr
    obtain ⟨i, ei, hi, hSi, hin, hei, hw⟩ := hdrop r (List.mem_of_mem_drop hr)
    by_cases hc : r.actorIdentity = cre
    · exact .inl (if_pos hc)
    · exact .inr ⟨i, ei, by omega, hSi, hin, hei, by rw [if_neg hc, Endpoint.dual_dual, hw]⟩
  have hΔzero : ∀ e' : E, StepsTouch (.commit cre w x c a lw t next : Event W X U E C) e' →
      ¬ OnlyReadsOrWrites (.commit cre w x c a lw t next : Event W X U E C) e' → ∀ σ, Δ ⟨e', σ⟩ = 0 := by
    intro e' hst hnrw σ
    apply sumOf_eq_zero
    intro r hr
    obtain ⟨i, ei, hi, _, hin, hei, hw⟩ := hdrop r (List.mem_of_mem_drop hr)
    split
    · rfl
    · rw [Endpoint.dual_dual, hw]
      apply writesTo_eq_zero_of_not_touch
      intro hsti
      exact hnrw ((compatible_of_dropped V hi hin hkept hei he).channels e' hsti (.inl hst)).2
  -- the record in the run on the known events
  have hev' : (recordAt M0 I cre lw t).map eraseRemainder =
      (Event.commit cre w x c a lw t next : Event W X U E C).steps.map eraseRemainder :=
    stepsAt_erase (M0 := M0) I (.commit cre w x c a lw t next)
  have hpathI : ExecutionPath ℓ a I.k.M (recordAt M0 I cre lw t) := hreal.2.2.1
  have hwalkI : RealizationWalk a id (arrivals I.k.J obsI cre (identities M0 I.k.J).channel) lw
      (recordAt M0 I cre lw t) ρI := hreal.1
  have hnoalloc : ∀ t' ∈ recordAt M0 I cre lw t, ∀ e', StepChannel t' e' → ¬ ReadsOrWrites t' → ∀ σ, Δ ⟨e', σ⟩ = 0 :=
    fun t' ht' e' hsc hnrw => hΔzero e' (stepsTouch_of_erase hev' ht' hsc)
      (fun honly => hnrw (readsOrWrites_of_erase hev' ht' hsc honly))
  have hkeep : ∀ t' ∈ recordAt M0 I cre lw t, KeepsShift Δ t' := by
    intro t' ht'
    cases t' with
    | spawn x' c' v e' σ => exact ⟨hnoalloc _ ht' e' rfl id .pos, hnoalloc _ ht' e' rfl id .neg⟩
    | duplicate x' c' q f σ => exact ⟨hnoalloc _ ht' f (.inr rfl) id .pos, hnoalloc _ ht' f (.inr rfl) id .neg⟩
    | close e' => exact ⟨hnoalloc _ ht' e' rfl id .pos, hnoalloc _ ht' e' rfl id .neg⟩
    | _ => trivial
  -- the two runs at the start of the commit, on what it depends on
  let D : Domain U E := ⟨fun c' => TouchesAt (info M0 s0 es knows k) (.commit cre w x c a lw t next) c',
    fun y => ExecutorOf (.commit cre w x c a lw t next : Event W X U E C) y⟩
  have hDch : ∀ c', D.channels c' → RelevantChannel M0 s0 es knows n k c' :=
    fun c' hc' => ⟨k, _, Nat.le_refl _, hk, hkept, he, hc'⟩
  have hDex : ∀ y, D.executors y → RelevantExecutor es knows n k y :=
    fun y hy => ⟨k, _, Nat.le_refl _, hk, hkept, he, hy⟩
  have hS0 : ShiftedAt D (ViewReads ΛI (fun c' => c' ∈ I.k.M.1.L)) Δ I.k.M G.k.M := by
    refine ⟨fun p hp => h.pair.owner p (hDch _ hp), fun p hp hR => ?_, fun y hy => h.pair.data y (hDex y hy)⟩
    rcases hR with ⟨r, hr, rfl⟩ | hnl
    · have hrG := (hagree.owned r).2 hr
      rw [(hvG r hrG).2.1, (hvI r hr).2.1, hagree.incoming r hrG, hsplit r (hrel r hr)]
      simp only [Option.map_some, CommMonoid.add_assoc]
    · have hnlG : p.channel ∉ G.k.M.1.L := fun hl => hnl (by
        rw [← ownerOf_isSome] at hl ⊢; rw [← h.pair.owner p (hDch _ hp)]; exact hl)
      rw [payloadOf_of_not_live hnlG, payloadOf_of_not_live hnl]; rfl
  have hreads := readsAt_view (L0 := fun c' => c' ∈ I.k.M.1.L) (Λ0 := ΛI) lw (recordAt M0 I cre lw t) ΛI I.k.M
    id ρI _ resI ⟨fun r hr => .inl (by rw [renameEndpoint_id]; exact hr), fun c' hc' hn => absurd hc' hn⟩
    hlx.1.2 hwalkI hpathI
  have hfoot : ∀ (j : Nat) t', (recordAt M0 I cre lw t)[j]? = some t' → (∀ x', t' ≠ .terminate x') →
      (footprint (applyPath I.k.M ((recordAt M0 I cre lw t).take j)) t').Subset D := by
    intro j t' hj hn
    obtain ⟨hc, hy⟩ := footprint_of_executionPath hpathI j t' hj hn
    have ht' : t' ∈ recordAt M0 I cre lw t := List.mem_of_getElem? hj
    refine ⟨fun c' hc' => .inl (stepsTouch_of_erase hev' ht' (hc c' hc')), fun y hy' => ?_⟩
    rcases hy y hy' with rfl | hcy
    · exact .inl rfl
    · exact executorOf_of_erase hev' ht' hcy
  obtain ⟨-, hpair, hexec⟩ := pairRel_kept_path (ℓ := ℓ) (D := D) (Δ := Δ) hdropSum (fun q => .zero q)
    (show D.executors a from .inl rfl) hS0 h.pair hpathI hfoot hkeep
    (fun t' ht' => (hreads t' ht').1) (fun t' ht' => (hreads t' ht').2)
  -- the record in the run on `S`
  have hcongr : ∀ p, ΛI.owned p → shiftedArrivals (arrivals I.k.J obsI cre (identities M0 I.k.J).channel) Δ id p =
      arrivals G.k.J rG.observedAt cre (identities M0 G.k.J).channel p := by
    intro p hp; simp only [shiftedArrivals, renameEndpoint_id]; exact (hsplit p (hrel p hp)).symm
  have hwalkG : ∀ ρ, RealizationWalk a id (arrivals I.k.J obsI cre (identities M0 I.k.J).channel) lw
      (recordAt M0 I cre lw t) ρ →
      RealizationWalk a id (arrivals G.k.J rG.observedAt cre (identities M0 G.k.J).channel) lw
        (shiftReads Δ (recordAt M0 I cre lw t)) ρ :=
    fun ρ hw => realizationWalk_congr hlx.1.2 hcongr (realizationWalk_shift hw hkeep)
  have hrec : recordAt M0 G cre lw t = shiftReads Δ (recordAt M0 I cre lw t) := by
    have hw := hwalkG ρI hwalkI
    show rerealize (arrivals G.k.J (observedPosition G cre) cre (identities M0 G.k.J).channel) lw t = _
    rw [hobsG]
    calc rerealize (arrivals G.k.J rG.observedAt cre (identities M0 G.k.J).channel) lw t
        = rerealize (arrivals G.k.J rG.observedAt cre (identities M0 G.k.J).channel) lw (recordAt M0 I cre lw t) :=
          (rerealize_rerealize _ _ _ _).symm
      _ = rerealize (arrivals G.k.J rG.observedAt cre (identities M0 G.k.J).channel) lw
            (shiftReads Δ (recordAt M0 I cre lw t)) := rerealize_congr _ _ _ _ (erase_shiftReads _ _).symm
      _ = shiftReads Δ (recordAt M0 I cre lw t) := rerealize_of_walk hw
  refine ⟨Δ, hrec, fun ρ hw => by rw [hrec]; exact hwalkG ρ hw, by rw [hrec]; exact hpair, fun ha0 => ?_⟩
  rw [hrec]
  exact hexec (fun x' hx' => by rw [ha0, terminate_actor_of_executionPath hpathI hx'])

end Commit

/-! ## The records the target does not know -/

theorem countTrue_append_list : ∀ b b' : List Bool, countTrue (b ++ b') = countTrue b + countTrue b'
  | [], b' => by simp [countTrue]
  | true :: b, b' => by simp only [List.cons_append, countTrue, countTrue_append_list b b']; omega
  | false :: b, b' => by simp only [List.cons_append, countTrue, countTrue_append_list b b']

theorem writesTo_of_mem_shape {e : Event W X U E C} {η : Nat} {r : Record U E C} (h : r ∈ e.shape η) (q : Endpoint E) :
    writesTo q r.steps = writesTo q e.steps := by
  cases e with
  | commit cre w x n a lw t next =>
    simp only [Event.shape, List.mem_singleton] at h; subst h; exact writesTo_erase q _
  | commitEmpty cre w x n a V => simp only [Event.shape, List.mem_singleton] at h; subst h; rfl
  | _ => simp [Event.shape] at h

theorem shape_eq_nil {e : Event W X U E C} (h : ¬ e.IsCommit) (η : Nat) : e.shape η = [] := by
  cases e <;> first | rfl | exact absurd trivial h

/-- The records of the run on `S` the target does not know are of events of `S` it does not
    know, and write what they write. -/
theorem mem_dropped_records {S : Nat → Bool} {n m : Nat} {r : Record U E C}
    (hr : r ∈ keepOn ((runOn M0 s0 es S m).k.J.map eraseRecord) ((keptRecords s0 es knows S n m).map not)) :
    ∃ i ei, i < m ∧ S i = true ∧ knows i n = false ∧ es[i]? = some ei ∧ ∀ q, writesTo q r.steps = writesTo q ei.steps := by
  rw [runOn_journal, keptRecords, List.map_append, List.map_replicate, Bool.not_true,
    keepOn_append' _ _ _ _ (by simp),
    show List.replicate s0.k.J.length false = List.replicate (s0.k.J.map eraseRecord).length false by simp,
    keepOn_replicate_false, List.nil_append] at hr
  obtain ⟨i, hi, hSi, hTi, e, hei, hre⟩ := mem_keepOn_dropped (T := fun i => knows i n) s0.k.η m r hr
  exact ⟨i, e, hi, hSi, hTi, hei, writesTo_of_mem_shape hre⟩

/-- Without a dropped commit, the mask keeps every record. -/
theorem countTrue_keptRecords_all {S : Nat → Bool} {n : Nat} :
    ∀ m, (∀ i ei, i < m → S i = true → knows i n = false → es[i]? = some ei → ¬ ei.IsCommit) →
      countTrue (keptRecords s0 es knows S n m) = (keptRecords s0 es knows S n m).length
  | 0, _ => by rw [keptRecords_zero, countTrue_replicate_true, List.length_replicate]
  | m + 1, h => by
    rw [keptRecords_succ, countTrue_append_list, List.length_append,
      countTrue_keptRecords_all m (fun i ei hi => h i ei (by omega))]
    congr 1
    cases he : es[m]? with
    | none => simp [countTrue]
    | some e =>
      cases hSm : S m with
      | false => simp [countTrue]
      | true =>
        cases hk : knows m n with
        | true => simp only [if_true, Option.map_some, Option.getD_some]; rw [map_const_replicate,
            countTrue_replicate_true, List.length_replicate]
        | false =>
          have := shape_eq_nil (h m e (Nat.lt_succ_self m) hSm hk he) s0.k.η
          simp [this, countTrue]

/-- Without a dropped commit, the two runs have journals of the same length. -/
theorem journal_length_eq {S : Nat → Bool} {n m : Nat} (hS : KnowledgeClosed knows S) (hSn : S n = true) (hm : m ≤ n)
    (h : ∀ i ei, i < m → S i = true → knows i n = false → es[i]? = some ei → ¬ ei.IsCommit) :
    (runOn M0 s0 es S m).k.J.length = (runOn M0 s0 es (fun i => knows i n) m).k.J.length := by
  rw [← length_keptRecords (M0 := M0) (S := S) (n := n), ← countTrue_keptRecords_all m h,
    countTrue_keptRecords (M0 := M0) hS hSn hm]

theorem createsOrEnds_of_erase {e : Event W X U E C} {w : List (GlobalStep U E C)}
    (h : w.map eraseRemainder = e.steps.map eraseRemainder) {t : GlobalStep U E C} (ht : t ∈ w) {y : U}
    (hc : CreatesOrEnds t y) : ∃ t' ∈ e.steps, CreatesOrEnds t' y := by
  obtain ⟨t', ht', he⟩ := exists_erase_mem h ht
  exact ⟨t', ht', (createsOrEnds_erase t' y).1 (he ▸ (createsOrEnds_erase t y).2 hc)⟩

/-! ## A step the target knows -/

/-- With the same state but for rights and issued identities, the relation moves on. -/
theorem RunRelAt.of_k_eq {S : Nat → Bool} {n m : Nat} {b b' : List Bool} {G I G' I' : DEMState W X U E C}
    (h : RunRelAt M0 s0 es knows S n m b G I) (hG : G'.k = G.k) (hI : I'.k = I.k)
    (hb : ∀ k ≤ G.k.J.length, countTrue (b'.take k) = countTrue (b.take k))
    (hright : ∀ cre, (∀ i ei, i < m + 1 → S i = true → knows i n = false → es[i]? = some ei → ei.rightOf ≠ some cre) →
      RightRel b' G'.k.J.length (G'.right cre) (I'.right cre))
    (hissued : ∀ x, (∀ i ei, i < m + 1 → S i = true → knows i n = false → es[i]? = some ei → ei.issue ≠ some x) →
      (G'.issued x ↔ I'.issued x)) :
    RunRelAt M0 s0 es knows S n (m + 1) b' G' I' := by
  refine ⟨hright, hissued, ?_, fun c hc => ?_, fun a ha => ?_, fun cre hc => ?_⟩
  · rw [hG, hI]; exact h.pair.mono (fun _ => relevantChannel_succ) (fun _ => relevantExecutor_succ) (fun _ _ h' => h')
  · rw [hG, hI, hb _ allocIndex_le]; exact h.idx c (relevantChannel_succ hc)
  · rw [hG, hI]; exact h.exec a ha
  · rw [hG, hI]; exact h.decl cre hc

theorem RightRel.map_count {b : List Bool} {len : Nat} {r r' : Option (Right W X E C)} (h : RightRel b len r r')
    (w : W) (x : X) (c : Nat) :
    RightRel b len (r.map fun q => ⟨w, x, c, q.view, q.observedAt⟩) (r'.map fun q => ⟨w, x, c, q.view, q.observedAt⟩) := by
  cases r <;> cases r' <;> first | trivial | exact h.elim | exact ⟨rfl, rfl, rfl, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem RightRel.weaken {S : Nat → Bool} {n m : Nat} {cre : ExecutorIdentity U}
    (h : ∀ i (ei : Event W X U E C), i < m + 1 → S i = true → knows i n = false → es[i]? = some ei → ei.rightOf ≠ some cre) :
    ∀ i (ei : Event W X U E C), i < m → S i = true → knows i n = false → es[i]? = some ei → ei.rightOf ≠ some cre :=
  fun i ei hi => h i ei (by omega)

section Kept

variable (V : CoherentSegment M0 s0 es knows)
include V

/-- An event the target knows, applied in both runs, keeps the relation. -/
theorem runRel_kept (hv : Valid4 M0) {S : Nat → Bool} {n m : Nat} {e : Event W X U E C}
    (hS : KnowledgeClosed knows S) (hSn : S n = true)
    (h : RunRel M0 s0 es knows S n m) (hmn : m < n) (he : es[m]? = some e) (hkn : knows m n = true)
    (hgG : EventStep ℓ M0 (runOn M0 s0 es S m) e ∧ AcquireAgrees (runOn M0 s0 es S m) (info M0 s0 es knows m) e)
    (hgI : EventStep ℓ M0 (runOn M0 s0 es (fun i => knows i n) m) e ∧
      AcquireAgrees (runOn M0 s0 es (fun i => knows i n) m) (info M0 s0 es knows m) e)
    (hGr : DEMReachable ℓ M0 (runOn M0 s0 es S m))
    (hIr : DEMReachable ℓ M0 (runOn M0 s0 es (fun i => knows i n) m))
    (hinfo : ∀ a p, e.actor = some a → ownerOf (runOn M0 s0 es S m).k.M p = some a →
      ownerOf (info M0 s0 es knows m).k.M p = some a) :
    RunRel M0 s0 es knows S n (m + 1) := by
  have hSm : S m = true := hS m n hkn hSn
  have hb : keptRecords s0 es knows S n (m + 1) =
      keptRecords s0 es knows S n m ++ (e.shape s0.k.η).map (fun _ => true) := by
    rw [keptRecords_succ]; simp [hSm, he, hkn]
  have hlenb : (runOn M0 s0 es S m).k.J.length = (keptRecords s0 es knows S n m).length :=
    (length_keptRecords m).symm
  have hcnt : countTrue (keptRecords s0 es knows S n m) = (runOn M0 s0 es (fun i => knows i n) m).k.J.length :=
    countTrue_keptRecords hS hSn (Nat.le_of_lt hmn)
  have hnodrop : ∀ cre, e.rightOf = some cre →
      ∀ i ei, i < m → S i = true → knows i n = false → es[i]? = some ei → ei.rightOf ≠ some cre :=
    fun cre hc i ei hi _ hin hei hci => (compatible_of_dropped V hi hin (.inr hkn) hei he).right cre hci hc
  have hηG := runOn_generation (M0 := M0) (s0 := s0) (es := es) S m
  have hηI := runOn_generation (M0 := M0) (s0 := s0) (es := es) (fun i => knows i n) m
  have hbk : ∀ (l : List Bool), ∀ k ≤ (runOn M0 s0 es S m).k.J.length,
      countTrue ((keptRecords s0 es knows S n m ++ l).take k) = countTrue ((keptRecords s0 es knows S n m).take k) :=
    fun l k hk => countTrue_take_append _ _ (hlenb ▸ hk)
  have hJ0 := (keepOn_keptRecords (M0 := M0) (s0 := s0) (es := es) hS hSn (Nat.le_of_lt hmn)).symm
  have hdrop0 : ∀ r ∈ keepOn ((runOn M0 s0 es S m).k.J.map eraseRecord) ((keptRecords s0 es knows S n m).map not),
      ∃ i ei, i < m ∧ S i = true ∧ knows i n = false ∧ es[i]? = some ei ∧ ∀ q, writesTo q r.steps = writesTo q ei.steps :=
    fun r hr => mem_dropped_records hr
  have hlenEq : (∀ i ei, i < m → S i = true → knows i n = false → es[i]? = some ei → ¬ ei.IsCommit) →
      (runOn M0 s0 es S m).k.J.length = (runOn M0 s0 es (fun i => knows i n) m).k.J.length :=
    fun hnc => journal_length_eq hS hSn (Nat.le_of_lt hmn) hnc
  unfold RunRel at h ⊢
  rw [runOn_succ_apply he hSm, runOn_succ_apply (S := fun i => knows i n) he hkn, hb]
  generalize hG : runOn M0 s0 es S m = G at *
  generalize hI : runOn M0 s0 es (fun i => knows i n) m = I at *
  -- the rights the event does not act on
  have hother : ∀ cre, e.rightOf ≠ some cre →
      (∀ i ei, i < m + 1 → S i = true → knows i n = false → es[i]? = some ei → ei.rightOf ≠ some cre) →
      RightRel (keptRecords s0 es knows S n m ++ (e.shape s0.k.η).map (fun _ => true))
        (applyEvent M0 G e).k.J.length ((applyEvent M0 G e).right cre) ((applyEvent M0 I e).right cre) := by
    intro cre hne hc
    rw [applyEvent_right_ne _ hne, applyEvent_right_ne _ hne]
    exact (h.right cre (RightRel.weaken hc)).extend hlenb (by rw [applyEvent_J]; simp)
  cases e with
  | acquire cre w x a =>
    refine h.of_k_eq rfl rfl (fun k hk => hbk _ k hk) (fun cre' hc => ?_) (fun x' hx => ?_)
    · by_cases hcc : cre' = cre
      · subst hcc
        show RightRel _ G.k.J.length (setAt G.right cre' _ cre') (setAt I.right cre' _ cre')
        rw [setAt_self, setAt_self]
        refine ⟨rfl, rfl, rfl, LocalView.Agree.trans hgG.2 (LocalView.Agree.symm hgI.2), Nat.le_refl _, ?_⟩
        show I.k.J.length = _
        rw [hbk _ _ (Nat.le_refl _), hlenb, countTrue_take_length, hcnt]
      · exact hother cre' (fun h' => hcc (Option.some.inj h').symm) hc
    · show G.issued x' ∨ x' = x ↔ I.issued x' ∨ x' = x
      rw [h.issued x' (fun i ei hi => hx i ei (by omega))]
  | release cre w x =>
    refine h.of_k_eq rfl rfl (fun k hk => hbk _ k hk) (fun cre' hc => ?_) (fun x' hx => h.issued x' (fun i ei hi => hx i ei (by omega)))
    by_cases hcc : cre' = cre
    · subst hcc; show RightRel _ _ (setAt G.right cre' none cre') (setAt I.right cre' none cre')
      rw [setAt_self, setAt_self]; trivial
    · exact hother cre' (fun h' => hcc (Option.some.inj h').symm) hc
  | revoke cre =>
    refine h.of_k_eq rfl rfl (fun k hk => hbk _ k hk) (fun cre' hc => ?_) (fun x' hx => h.issued x' (fun i ei hi => hx i ei (by omega)))
    by_cases hcc : cre' = cre
    · subst hcc; show RightRel _ _ (setAt G.right cre' none cre') (setAt I.right cre' none cre')
      rw [setAt_self, setAt_self]; trivial
    · exact hother cre' (fun h' => hcc (Option.some.inj h').symm) hc
  | forget i =>
    exact h.of_k_eq rfl rfl (fun k hk => hbk _ k hk) (fun cre' hc => hother cre' (by simp [Event.rightOf]) hc)
      (fun x' hx => h.issued x' (fun i ei hi => hx i ei (by omega)))
  | commitEmpty cre w x c a V' =>
    refine ⟨fun cre' hc => ?_, fun x' hx => h.issued x' (fun i ei hi => hx i ei (by omega)), ?_, fun c' hc => ?_,
      fun y hy => ?_, fun cre' hc => ?_⟩
    · by_cases hcc : cre' = cre
      · subst hcc
        show RightRel _ (G.k.J ++ _).length (setAt G.right cre' _ cre') (setAt I.right cre' _ cre')
        rw [setAt_self, setAt_self]
        exact ((h.right cre' (hnodrop cre' rfl)).extend hlenb (by simp)).map_count w x (c + 1)
      · exact hother cre' (fun h' => hcc (Option.some.inj h').symm) hc
    · exact h.pair.mono (fun _ => relevantChannel_succ) (fun _ => relevantExecutor_succ) (fun _ _ h' => h')
    · show allocIndex ((identities M0 (I.k.J ++ [_])).channel c') =
        countTrue (List.take (allocIndex ((identities M0 (G.k.J ++ [_])).channel c'))
          (keptRecords s0 es knows S n m ++ (Event.shape s0.k.η (.commitEmpty cre w x c a V')).map (fun _ => true)))
      rw [identities_append_channel_records _ _ (fun r hr t' ht' => by simp at hr; subst hr; simp at ht'),
        identities_append_channel_records _ _ (fun r hr t' ht' => by simp at hr; subst hr; simp at ht'),
        hbk _ _ allocIndex_le]
      exact h.idx c' (relevantChannel_succ hc)
    · show (identities M0 (G.k.J ++ [_])).executor y = (identities M0 (I.k.J ++ [_])).executor y
      rw [identities_append_executor_records _ _ (fun r hr t' ht' => by simp at hr; subst hr; simp at ht'),
        identities_append_executor_records _ _ (fun r hr t' ht' => by simp at hr; subst hr; simp at ht')]
      exact h.exec y hy
    · show lastDeclaredContext cre' (G.k.J ++ [_]) = lastDeclaredContext cre' (I.k.J ++ [_])
      rw [lastDeclaredContext_append, lastDeclaredContext_append]
      split
      · rfl
      · exact h.decl cre' hc
  | commit cre w x c a lw t next =>
    obtain ⟨ΛG, obsG, ρG, resG, hrG, hidG, -⟩ := hgG.1
    obtain ⟨Δ, hrec, -, hpair, -⟩ := commit_shift V hv h hlenb hJ0 hdrop0 (Nat.le_of_lt hmn) (.inr hkn) he hGr hIr
      hgI.1 hidG (fun p hp => hinfo a p rfl hp)
    refine ⟨fun cre' hc => ?_, fun x' hx => h.issued x' (fun i ei hi => hx i ei (by omega)), ?_, fun c' hc => ?_,
      fun y hy => ?_, fun cre' hc => ?_⟩
    · by_cases hcc : cre' = cre
      · subst hcc
        show RightRel _ (G.k.J ++ _).length (setAt G.right cre' _ cre') (setAt I.right cre' _ cre')
        rw [setAt_self, setAt_self]
        have hrr := h.right cre' (hnodrop cre' rfl)
        obtain ⟨ΛI, obsI, ρI, resI, hrI, -⟩ := hgI.1
        rw [hrG, hrI] at hrr
        obtain ⟨-, -, -, -, hle, hobs⟩ := hrr
        rw [observedPosition_of hrG, observedPosition_of hrI]
        cases next with
        | none => trivial
        | some Λ'' =>
          exact ⟨rfl, rfl, rfl, LocalView.Agree.refl _, by simp at hle ⊢; omega, by rw [hbk _ _ hle]; exact hobs⟩
      · exact hother cre' (fun h' => hcc (Option.some.inj h').symm) hc
    · exact hpair.mono (fun _ => relevantChannel_succ) (fun _ => relevantExecutor_succ) (fun _ _ h' => h')
    · show allocIndex ((identities M0 (I.k.J ++ [⟨I.k.η, cre, recordAt M0 I cre lw t, none⟩])).channel c') =
        countTrue (List.take (allocIndex ((identities M0 (G.k.J ++ [⟨G.k.η, cre, recordAt M0 G cre lw t, none⟩])).channel c'))
          (keptRecords s0 es knows S n m ++ (Event.shape s0.k.η (.commit cre w x c a lw t next)).map (fun _ => true)))
      rw [identities_append_single, identities_append_single, hηG, hηI, hrec,
        ← identitiesPath_erase _ _ _ _ (shiftReads Δ _), erase_shiftReads, identitiesPath_erase]
      refine allocIndex_identitiesPath (F := fun z => countTrue ((keptRecords s0 es knows S n m ++
        (Event.shape s0.k.η (.commit cre w x c a lw t next)).map (fun _ => true)).take z)) ?_ ?_ ?_
      · simp [countTrue]
      · show countTrue ((keptRecords s0 es knows S n m ++ [true]).take (G.k.J.length + 1)) = I.k.J.length + 1
        rw [show G.k.J.length + 1 = (keptRecords s0 es knows S n m ++ [true]).length by simp [hlenb],
          countTrue_take_length, countTrue_append, hcnt]; rfl
      · show _ = countTrue ((keptRecords s0 es knows S n m ++ _).take _)
        rw [hbk _ _ allocIndex_le]; exact h.idx c' (relevantChannel_succ hc)
    · show (identities M0 (G.k.J ++ [⟨G.k.η, cre, recordAt M0 G cre lw t, none⟩])).executor y =
        (identities M0 (I.k.J ++ [⟨I.k.η, cre, recordAt M0 I cre lw t, none⟩])).executor y
      by_cases hcy : ∃ t' ∈ (Event.commit cre w x c a lw t next : Event W X U E C).steps, CreatesOrEnds t' y
      · obtain ⟨en, hen, hact⟩ := bind_eq_some_iff'.1 hy
        have hid := V.identity m n _ en y he hen hkn hact hcy
        refine identities_append_executor_same _ _ _ _ ?_ (hlenEq fun i ei hi _ hin hei hc => ?_) (h.exec y hy)
        · simp only [eraseRecord, hηG, hηI, hrec, erase_shiftReads]
        · rw [hid i ei hi hei hc] at hin; cases hin
      · rw [identities_append_executor_records _ _ (fun r hr t' ht' hct => by
            simp at hr; subst hr; exact hcy (createsOrEnds_of_erase (stepsAt_erase G (.commit cre w x c a lw t next)) ht' hct)),
          identities_append_executor_records _ _ (fun r hr t' ht' hct => by
            simp at hr; subst hr; exact hcy (createsOrEnds_of_erase (stepsAt_erase I (.commit cre w x c a lw t next)) ht' hct))]
        exact h.exec y hy
    · show lastDeclaredContext cre' (G.k.J ++ [_]) = lastDeclaredContext cre' (I.k.J ++ [_])
      rw [lastDeclaredContext_append, lastDeclaredContext_append]
      split
      · rfl
      · exact h.decl cre' hc

end Kept

/-! ## The target -/

theorem countTrue_le_length : ∀ b : List Bool, countTrue b ≤ b.length
  | [] => Nat.le_refl _
  | true :: b => by simp only [countTrue, List.length_cons]; have := countTrue_le_length b; omega
  | false :: b => by simp only [countTrue, List.length_cons]; have := countTrue_le_length b; omega

theorem incomingPayloads_lookup (M : RawState4 U E C) (a : U) (p : Endpoint E) :
    (incomingPayloads M.1 a).lookup p = if ownerOf M p = some a then payloadOf M p.dual else none := by
  show (if hp : p.channel ∈ M.1.L then if M.1.o ⟨p, hp⟩ = a then some (M.1.h ⟨p.dual, hp⟩) else none else none) = _
  by_cases hp : p.channel ∈ M.1.L
  · simp only [dif_pos hp, ownerOf, payloadOf, Option.some.injEq, dif_pos (show p.dual.channel ∈ M.1.L from hp)]
  · simp [dif_neg hp, ownerOf]

/-- An executor's context is its data, the endpoints it owns and their incoming payloads. -/
theorem context_eq_of {M M' : RawState4 U E C} {a : U} (hd : M'.2.lookup a = M.2.lookup a)
    (ho : ∀ p, ownerOf M' p = some a ↔ ownerOf M p = some a)
    (hp : ∀ p, ownerOf M p = some a → payloadOf M' p.dual = payloadOf M p.dual) : context M' a = context M a := by
  have hO : M'.1.ownedEndpoints a = M.1.ownedEndpoints a := by
    ext p
    rw [SharedState.mem_ownedEndpoints_iff, SharedState.mem_ownedEndpoints_iff, ← ownerOf_eq_some, ← ownerOf_eq_some]
    exact ho p
  have hI : incomingPayloads M'.1 a = incomingPayloads M.1 a := by
    ext p
    rw [incomingPayloads_lookup, incomingPayloads_lookup]
    by_cases h' : ownerOf M p = some a
    · rw [if_pos ((ho p).2 h'), if_pos h', hp p h']
    · rw [if_neg (fun h'' => h' ((ho p).1 h'')), if_neg h']
  unfold context; rw [hd, hO, hI]

theorem LocalView.AsContext.agree {Λ1 Λ2 : LocalView E C} {V : Context E C} (h : Λ1.Agree Λ2) (hc : Λ1.AsContext V) :
    Λ2.AsContext V :=
  ⟨hc.1.trans h.data, fun r => (hc.2.1 r).trans (h.owned r), fun r =>
    ⟨fun ho => by rw [(hc.2.2 r).1 ((h.owned r).2 ho), h.incoming r ((h.owned r).2 ho)],
     fun hn => (hc.2.2 r).2 (fun ho => hn ((h.owned r).1 ho))⟩⟩

theorem viewAfterCommit_agree {ρ : E → E} {Λ1 Λ2 Λ'' : LocalView E C} (h : Λ1.Agree Λ2)
    (hv : ViewAfterCommit ρ Λ1 Λ'') : ViewAfterCommit ρ Λ2 Λ'' :=
  ⟨hv.1.trans h.data, fun r => (hv.2.1 r).trans
    ⟨fun ⟨r0, h0, he⟩ => ⟨r0, (h.owned r0).1 h0, he⟩, fun ⟨r0, h0, he⟩ => ⟨r0, (h.owned r0).2 h0, he⟩⟩,
   fun r0 h0 => (hv.2.2 r0 ((h.owned r0).2 h0)).trans (h.incoming r0 ((h.owned r0).2 h0))⟩

section Target

variable (V : CoherentSegment M0 s0 es knows)
include V

/-- What the events an acquire does not know write to its executor's endpoints is absorbed by
    the payloads it observed. -/
theorem droppedSum_absorbed {S : Nat → Bool} {n : Nat} {cre : ExecutorIdentity U} {w : W} {x : X} {a : U}
    (he : es[n]? = some (.acquire cre w x a)) {p : Endpoint E}
    (hp : (observe (info M0 s0 es knows n).k a).owned p) {q : Endpoint E} {z : C}
    (hz : DroppedSum es knows S n q z) (hq : q = p.dual) :
    (observe (info M0 s0 es knows n).k a).incoming p + z = (observe (info M0 s0 es knows n).k a).incoming p := by
  induction hz with
  | zero => exact CommMonoid.add_zero _
  | add hz' hi hSi hkn hei ih =>
    subst hq
    rw [← CommMonoid.add_assoc, ih]
    exact V.neutral n cre w x a he _ _ hi hei (by simp [hkn]) p hp

/-- **The target is a transition of the run on `S`.** At the relation of the two runs at the
    target, the target event, a transition on its information, is one of the run on `S`, with
    an acquire's view agreeing with its party's. -/
theorem target_step (hv : Valid4 M0) {S : Nat → Bool} {n : Nat} {e : Event W X U E C}
    (hS : KnowledgeClosed knows S) (hSn : S n = true) (h : RunRel M0 s0 es knows S n n) (he : es[n]? = some e)
    (hGr : DEMReachable ℓ M0 (runOn M0 s0 es S n)) (hIr : DEMReachable ℓ M0 (info M0 s0 es knows n))
    (hloc : StepOnInformation ℓ M0 s0 es knows n e) :
    EventStep ℓ M0 (runOn M0 s0 es S n) e ∧ AcquireAgrees (runOn M0 s0 es S n) (info M0 s0 es knows n) e := by
  have hI : EventStep ℓ M0 (info M0 s0 es knows n) e :=
    eventStep_of_demStep (relatedInvariant_of_reachable hv hIr).1 hloc.2 hloc.1
  have hJ0 := (keepOn_keptRecords (M0 := M0) (s0 := s0) (es := es) hS hSn (Nat.le_refl n)).symm
  have hdrop0 : ∀ r ∈ keepOn ((runOn M0 s0 es S n).k.J.map eraseRecord) ((keptRecords s0 es knows S n n).map not),
      ∃ i ei, i < n ∧ S i = true ∧ knows i n = false ∧ es[i]? = some ei ∧ ∀ q, writesTo q r.steps = writesTo q ei.steps :=
    fun r hr => mem_dropped_records hr
  have hlenb : (runOn M0 s0 es S n).k.J.length = (keptRecords s0 es knows S n n).length := (length_keptRecords n).symm
  have hcnt : countTrue (keptRecords s0 es knows S n n) = (runOn M0 s0 es (fun i => knows i n) n).k.J.length :=
    countTrue_keptRecords hS hSn (Nat.le_refl n)
  have hcomp : ∀ i ei, i < n → knows i n = false → es[i]? = some ei → Compatible (info M0 s0 es knows n) ei e :=
    fun i ei hi hin hei => compatible_of_dropped V hi hin (.inl rfl) hei he
  have hnodrop : ∀ cre, e.rightOf = some cre →
      ∀ i ei, i < n → S i = true → knows i n = false → es[i]? = some ei → ei.rightOf ≠ some cre :=
    fun cre hc i ei hi _ hin hei hci => (hcomp i ei hi hin hei).right cre hci hc
  have ha0 : (es[n]?).bind Event.actor = e.actor := by rw [he]; rfl
  have hr0 : (es[n]?).bind Event.rightOf = e.rightOf := by rw [he]; rfl
  unfold RunRel at h
  have hinfo : ∀ a p, e.actor = some a → ownerOf (runOn M0 s0 es S n).k.M p = some a →
      ownerOf (info M0 s0 es knows n).k.M p = some a :=
    fun a p ha hp => (h.pair.owned a (by rw [ha0]; exact ha) p).1 hp
  have habs : ∀ cre w x a, e = .acquire cre w x a → ∀ p, ownerOf (runOn M0 s0 es (fun i => knows i n) n).k.M p = some a →
      ∀ z, DroppedSum es knows S n p.dual z → ∀ v, payloadOf (runOn M0 s0 es (fun i => knows i n) n).k.M p.dual = some v →
        v + z = v := by
    intro cre w x a hea p hp z hz v hpv
    subst hea
    have := droppedSum_absorbed V he (S := S) hp hz rfl
    change (payloadOf (runOn M0 s0 es (fun i => knows i n) n).k.M p.dual).getD 0 + z =
      (payloadOf (runOn M0 s0 es (fun i => knows i n) n).k.M p.dual).getD 0 at this
    rw [hpv] at this; exact this
  show EventStep ℓ M0 (runOn M0 s0 es S n) e ∧ AcquireAgrees (runOn M0 s0 es S n) (runOn M0 s0 es (fun i => knows i n) n) e
  have hinjI := (relatedInvariant_of_reachable hv hIr).1.2.2.2.2.2.1
  change DEMReachable ℓ M0 (runOn M0 s0 es (fun i => knows i n) n) at hIr
  change EventStep ℓ M0 (runOn M0 s0 es (fun i => knows i n) n) e at hI
  generalize hG : runOn M0 s0 es S n = G at *
  generalize hIdef : runOn M0 s0 es (fun i => knows i n) n = I at *
  -- the right of the event, in the run on `S`
  have hright : ∀ cre, e.rightOf = some cre → RightRel (keptRecords s0 es knows S n n) G.k.J.length (G.right cre) (I.right cre) :=
    fun cre hc => h.right cre (hnodrop cre hc)
  have hheld : ∀ cre w x c Λ obs, e.rightOf = some cre → I.right cre = some ⟨w, x, c, Λ, obs⟩ →
      ∃ rG : Right W X E C, G.right cre = some ⟨w, x, c, rG.view, rG.observedAt⟩ ∧ rG.view.Agree Λ ∧ rG.observedAt ≤ G.k.J.length := by
    intro cre w x c Λ obs hc hrI
    have hrr := hright cre hc
    rw [hrI] at hrr
    cases hrG : G.right cre with
    | none => rw [hrG] at hrr; exact hrr.elim
    | some rG =>
      rw [hrG] at hrr
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := hrr
      refine ⟨rG, ?_, h4, h5⟩
      cases rG; simp only at h1 h2 h3 ⊢; rw [h1, h2, h3]
  cases e with
  | acquire cre w x a =>
    obtain ⟨hrI, hidI, hexI, hissI⟩ := hI
    have hrr := hright cre rfl
    rw [hrI] at hrr
    have hrG : G.right cre = none := by
      cases hg : G.right cre with
      | none => rfl
      | some _ => rw [hg] at hrr; exact hrr.elim
    have hY := relevantExecutor_target (es := es) (knows := knows) (m := n) (Nat.le_refl n) (by rw [ha0]; rfl : (es[n]?).bind Event.actor = some a)
    have hdata : G.k.M.2.lookup a = I.k.M.2.lookup a := h.pair.data a hY
    have howned : ∀ p, ownerOf G.k.M p = some a ↔ ownerOf I.k.M p = some a := h.pair.owned a (by rw [ha0]; rfl)
    have hpay : ∀ p, ownerOf I.k.M p = some a → payloadOf G.k.M p.dual = payloadOf I.k.M p.dual := by
      intro p hp
      obtain ⟨z, hz, hpz⟩ := h.pair.payload a (by rw [ha0]; rfl) p hp
      rw [hpz]
      cases hv' : payloadOf I.k.M p.dual with
      | none => rfl
      | some v => simp only [Option.map_some]; rw [habs cre w x a rfl p hp z hz v hv']
    have hid : (identities M0 G.k.J).executor a = some cre := (h.exec a (by rw [ha0]; rfl)).trans hidI
    refine ⟨⟨hrG, hid, ?_, fun hx => hissI ((h.issued x fun i ei hi _ hin hei hix =>
      (hcomp i ei hi hin hei).issue x hix rfl).1 hx)⟩, ?_⟩
    · obtain ⟨cre', hdom, hid', hctx⟩ := hexI
      have hcc : cre' = cre := Option.some.inj (hid'.symm.trans hidI)
      subst hcc
      refine ⟨cre', by rw [FinMap.mem_dom, hdata]; exact hdom, hid, fun V' hV' => ?_⟩
      rw [h.decl cre' (by rw [hr0]; rfl)] at hV'
      rw [context_eq_of hdata howned (fun p hp => hpay p hp)]
      exact hctx V' hV'
    · exact ⟨by show (G.k.M.2.lookup a).getD 0 = (I.k.M.2.lookup a).getD 0; rw [hdata], howned,
        fun r hr => by show (payloadOf G.k.M r.dual).getD 0 = (payloadOf I.k.M r.dual).getD 0
                       rw [hpay r ((howned r).1 hr)]⟩
  | release cre w x =>
    obtain ⟨c, obs, Λ, hrI⟩ := hI
    obtain ⟨rG, hrG, -⟩ := hheld cre w x c Λ obs rfl hrI
    exact ⟨⟨c, rG.observedAt, rG.view, hrG⟩, trivial⟩
  | revoke cre => exact ⟨trivial, trivial⟩
  | forget i =>
    refine ⟨Nat.le_trans (show i ≤ I.k.J.length from hI) ?_, trivial⟩
    rw [← hcnt, hlenb]; exact countTrue_le_length _
  | commitEmpty cre w x c a V' =>
    obtain ⟨Λ, obs, hrI, hidI, hctx, hdomI⟩ := hI
    obtain ⟨rG, hrG, hag, -⟩ := hheld cre w x c Λ obs rfl hrI
    have hY := relevantExecutor_target (es := es) (knows := knows) (m := n) (Nat.le_refl n) (by rw [ha0]; rfl : (es[n]?).bind Event.actor = some a)
    refine ⟨⟨rG.view, rG.observedAt, hrG, (h.exec a (by rw [ha0]; rfl)).trans hidI, hctx.agree hag.symm, ?_⟩, trivial⟩
    rw [FinMap.mem_dom, h.pair.data a hY]; exact hdomI
  | commit cre w x c a lw t next =>
    have hI' := hI
    obtain ⟨Λ, obs, ρ, r, hrI, hidI, hlx, hreal, hnext⟩ := hI
    obtain ⟨rG, hrG, hag, -⟩ := hheld cre w x c Λ obs rfl hrI
    have hidG : (identities M0 G.k.J).executor a = some cre := (h.exec a (by rw [ha0]; rfl)).trans hidI
    obtain ⟨Δ, hrec, hwalk, -, hexec⟩ := commit_shift V hv h hlenb hJ0 hdrop0 (Nat.le_refl n) (.inl rfl) he hGr hIr
      hI' hidG (fun p hp => hinfo a p rfl hp)
    obtain ⟨r2, hpath2, hnone, hres⟩ := localExecutionPath_agree lw Λ rG.view r hag.symm hlx.1.2
    have hobsG : observedPosition G cre = rG.observedAt := observedPosition_of hrG
    have hobsI : observedPosition I cre = obs := observedPosition_of hrI
    refine ⟨⟨rG.view, rG.observedAt, ρ, r2, hrG, hidG, ⟨⟨hlx.1.1, hpath2⟩, fun ht => ?_⟩, ⟨?_, ?_, ?_, rfl⟩, ?_⟩, trivial⟩
    · obtain ⟨h0, hcl⟩ := hlx.2 ht
      exact ⟨h0, fun p hp => (hag.owned p.dual).2 (hcl p ((hag.owned p).1 hp))⟩
    · have := hwalk ρ (by rw [hobsI]; exact hreal.1)
      rwa [hobsG] at this
    · rw [hrec]; intro hnil
      apply hreal.2.1
      cases hw : recordAt M0 I cre lw t with
      | nil => rfl
      | cons _ _ => rw [hw] at hnil; simp [shiftReads] at hnil
    · exact hexec (by rw [ha0]; rfl)
    · cases r with
      | none =>
        have hn : next = none := by
          cases next with
          | none => rfl
          | some _ => simp [NextRight] at hnext
        subst hn
        rw [hnone.1 rfl]; rfl
      | some Λ' =>
        obtain ⟨Λ'', hvac, hnx⟩ := hnext
        cases next with
        | none => simp at hnx
        | some Λn =>
          simp only [Option.map_some, Option.some.injEq, Right.mk.injEq] at hnx
          obtain ⟨-, -, -, rfl, -⟩ := hnx
          cases hr2 : r2 with
          | none => exact absurd (hnone.2 hr2) (by simp)
          | some Λ2 =>
            exact ⟨_, viewAfterCommit_agree (hres Λ' Λ2 rfl hr2) hvac, rfl⟩

end Target

/-! ## The refinement -/

section Refinement

variable (V : CoherentSegment M0 s0 es knows)
include V

/-- While every knowledge-closed run is good before `n`, the run on a knowledge-closed set
    containing `n` is related, up to `n`, to the run on the events `n` knows. -/
theorem runRel_upto (hv : Valid4 M0) (hs0 : DEMReachable ℓ M0 s0) (n : Nat)
    (hgood : ∀ S', KnowledgeClosed knows S' → GoodRun ℓ M0 s0 es knows S' n)
    (S : Nat → Bool) (hS : KnowledgeClosed knows S) (hSn : S n = true) :
    ∀ m ≤ n, RunRel M0 s0 es knows S n m
  | 0, _ => runRel_zero hv hs0 S n
  | m + 1, hm => by
    have hmn : m < n := hm
    have ih := runRel_upto hv hs0 n hgood S hS hSn m (Nat.le_of_lt hmn)
    have hT := knowledgeClosed_known V n
    cases he : es[m]? with
    | none => exact runRel_skip V ih (fun e h => by simp [he] at h) (fun e h => by simp [he] at h)
    | some e =>
      cases hSm : S m with
      | false =>
        refine runRel_skip V ih (fun _ _ => hSm) (fun _ _ => ?_)
        cases hk : knows m n with
        | false => rfl
        | true => rw [hS m n hk hSn] at hSm; cases hSm
      | true =>
        cases hk : knows m n with
        | false => exact runRel_dropped V ih hmn he hSm hk (hgood S hS m hmn e he hSm).1
        | true =>
          have hm' : RunRel M0 s0 es knows S m m :=
            runRel_upto hv hs0 m (fun S' hS' => (hgood S' hS').mono (Nat.le_of_lt hmn)) S hS hSm m (Nat.le_refl m)
          unfold RunRel at hm'
          exact runRel_kept V hv hS hSn ih hmn he hk (hgood S hS m hmn e he hSm) (hgood _ hT m hmn e he hk)
            (runOn_reachable hs0 (hgood S hS) m (Nat.le_of_lt hmn))
            (runOn_reachable hs0 (hgood _ hT) m (Nat.le_of_lt hmn))
            (fun a p ha hp => (hm'.pair.owned a (by rw [he]; exact ha) p).1 hp)
termination_by m _ => (n, m)

/-- Every run on a knowledge-closed set of a coherent segment is good before `n`, while the
    events before `n` are transitions on their information. -/
theorem goodRun_closed (hv : Valid4 M0) (hs0 : DEMReachable ℓ M0 s0) :
    ∀ n, (∀ j e, j < n → es[j]? = some e → StepOnInformation ℓ M0 s0 es knows j e) →
      ∀ S, KnowledgeClosed knows S → GoodRun ℓ M0 s0 es knows S n
  | 0 => fun _ _ _ m hm => absurd hm (Nat.not_lt_zero m)
  | n + 1 => fun hloc S hS m hm e he hSm => by
    have ih := goodRun_closed hv hs0 n (fun j e' hj he' => hloc j e' (by omega) he')
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact ih S hS m hm e he hSm
    · have hT := knowledgeClosed_known V m
      exact target_step V hv hS hSm (runRel_upto V hv hs0 m ih S hS hSm m (Nat.le_refl m)) he
        (runOn_reachable hs0 (ih S hS) m (Nat.le_refl m))
        (runOn_reachable hs0 (ih _ hT) m (Nat.le_refl m)) (hloc m e (Nat.lt_succ_self m) he)

end Refinement

/-- **Refinement of a coherent segment.** The events of a coherent restore-free segment, each
    a transition on its information, applied in the selected order from a reachable state, form a
    DEM run: each is the DEM transition of its label, with the view its party observed (for an
    acquire, agreeing with the one observed on its information) and its record realized from the
    arrivals of that run. -/
theorem coherent_segment_refines (V : CoherentSegment M0 s0 es knows) (hv : Valid4 M0) (hs0 : DEMReachable ℓ M0 s0)
    (hloc : ∀ j e, j < es.length → es[j]? = some e → StepOnInformation ℓ M0 s0 es knows j e) :
    (∀ m e, es[m]? = some e →
      DEMStep ℓ M0 (runOn M0 s0 es (fun _ => true) m) e.label (runOn M0 s0 es (fun _ => true) (m + 1)) ∧
        AcquireAgrees (runOn M0 s0 es (fun _ => true) m) (info M0 s0 es knows m) e) ∧
      DEMReachable ℓ M0 (runOn M0 s0 es (fun _ => true) es.length) := by
  have hall : KnowledgeClosed knows (fun _ => true) := fun _ _ _ _ => rfl
  have hg := goodRun_closed V hv hs0 (es.length) hloc _ hall
  refine ⟨fun m e he => ?_, runOn_reachable hs0 hg _ (Nat.le_refl _)⟩
  have hm : m < es.length := (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨hstep, hag⟩ := hg m hm e he rfl
  rw [runOn_succ_apply he rfl]
  exact ⟨eventStep_demStep hstep, hag⟩

/-- **Refinement of a valid segment (D15).** The events of a valid restore-free segment,
    applied in the selected order from a reachable state, form a DEM run. -/
theorem segment_refines (V : ValidSegment ℓ M0 s0 es knows) (hv : Valid4 M0) (hs0 : DEMReachable ℓ M0 s0) :
    (∀ m e, es[m]? = some e →
      DEMStep ℓ M0 (runOn M0 s0 es (fun _ => true) m) e.label (runOn M0 s0 es (fun _ => true) (m + 1)) ∧
        AcquireAgrees (runOn M0 s0 es (fun _ => true) m) (info M0 s0 es knows m) e) ∧
      DEMReachable ℓ M0 (runOn M0 s0 es (fun _ => true) es.length) :=
  coherent_segment_refines V.toCoherentSegment hv hs0
    (fun j e _ he => ⟨V.local_step j e he, fun cre a hc ha => V.actor_identity j e cre a he hc ha⟩)

end Entelia.Distributed
