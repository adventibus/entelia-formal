/-
  Entelia Distributed Execution Model — Proofs: refinement of a distributed execution
  (`spec/distributed.md`: locality of transitions and distributed executions)

  A valid segment's events, applied in the selected order, form a Distributed Execution Model run
  (`segment_refines`). This is the locality of Distributed Execution Model transitions (`Frame`) applied
  along a run. The proof is by induction on the position of an event, for every knowledge-closed set of
  events at once: the run on such a set and the run of the events an event knows (its information) are
  framed on what the event depends on (`RunRel`), through events it does not know (`runRel_dropped`) and
  events it knows (`runRel_kept`); at the event, its transition on its information is one of the
  run (`target_step`, by `frame_step`).
-/

import Entelia.Distributed.Proofs.Frame

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-! ## Runs that are the Distributed Execution Model runs -/

/-- A set of positions closed under knowledge: with an event, the events it knows. -/
def KnowledgeClosed (knows : Nat → Nat → Bool) (S : Nat → Bool) : Prop :=
  ∀ i k, knows i k = true → S k = true → S i = true

/-- Every event of `S` before `n` is an event step in the run on `S`, and every acquire's
    view agrees with its party's. -/
def GoodRun (ℓ : C → C → Prop) (M0 : RawState4 U E C) (s0 : DEMState W X U E C) (es : List (Event W X U E C))
    (knows : Nat → Nat → Bool) (S : Nat → Bool) (n : Nat) : Prop :=
  ∀ m < n, ∀ e, es[m]? = some e → S m = true →
    EventStep ℓ M0 (runOn M0 s0 es S m) e ∧ AcquireAgrees (runOn M0 s0 es S m) (info M0 s0 es knows m) e

/-- The event at `j` is a Distributed Execution Model transition on its information, for its executor. -/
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

/-- The run of a good run's events is a Distributed Execution Model run. -/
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

/-- The frame at `m` of the run on `S` and the run on the events the target `n` knows: on the
    names relevant to the target, its actor and right, the rights and issues no dropped event
    before `m` touches, with the dropped arrivals pending. -/
abbrev RunRelAt (M0 : RawState4 U E C) (s0 : DEMState W X U E C) (es : List (Event W X U E C))
    (knows : Nat → Nat → Bool) (S : Nat → Bool) (n m : Nat) (b : List Bool) (G I : DEMState W X U E C) : Prop :=
  FrameRel M0 (RelevantChannel M0 s0 es knows n m) (RelevantExecutor es knows n m) ((es[n]?).bind Event.actor)
    ((es[n]?).bind Event.rightOf) (DroppedSum es knows S n)
    (fun cre => ∀ i ei, i < m → S i = true → knows i n = false → es[i]? = some ei → ei.rightOf ≠ some cre)
    (fun x => ∀ i ei, i < m → S i = true → knows i n = false → es[i]? = some ei → ei.issue ≠ some x) b G I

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

section Commit

variable (V : CoherentSegment M0 s0 es knows)
include V

/-- A commit of an event the target knows (or the target itself), in the two runs: `commit_frame`
    on the frame of the runs. -/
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
      ((es[n]?).bind Event.actor = some a → ExecutionPath ℓ a G.k.M (recordAt M0 G cre lw t)) :=
  commit_frame hv h hlen hJ
    (fun i ei hi _ hin hei hc => (compatible_of_dropped V hi hin hkept hei he).right cre hc rfl)
    (fun q => .zero q)
    (fun r hr q z hz => by
      obtain ⟨i, ei, hi, hSi, hin, hei, hw⟩ := hdrop r hr
      rw [hw, CommMonoid.add_comm]; exact .add hz (by omega) hSi hin hei)
    (fun r hr e' hst hnrw σ => by
      obtain ⟨i, ei, hi, _, hin, hei, hw⟩ := hdrop r hr
      rw [hw]
      apply writesTo_eq_zero_of_not_touch
      intro hsti
      exact hnrw ((compatible_of_dropped V hi hin hkept hei he).channels e' hsti (.inl hst)).2)
    (fun c' hc' => ⟨k, _, Nat.le_refl _, hk, hkept, he, .inl hc'⟩)
    (fun p hp => ⟨k, _, Nat.le_refl _, hk, hkept, he, .inr ⟨a, p.sign, rfl, by
      have := hinfo p hp; cases p; exact this⟩⟩)
    (fun y hy => ⟨k, _, Nat.le_refl _, hk, hkept, he, hy⟩) hGr hIr hI hidG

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
    an acquire's view agreeing with its party's: `frame_step` on the frame of the runs. -/
theorem target_step (hv : Valid4 M0) {S : Nat → Bool} {n : Nat} {e : Event W X U E C}
    (hS : KnowledgeClosed knows S) (hSn : S n = true) (h : RunRel M0 s0 es knows S n n) (he : es[n]? = some e)
    (hGr : DEMReachable ℓ M0 (runOn M0 s0 es S n)) (hIr : DEMReachable ℓ M0 (info M0 s0 es knows n))
    (hloc : StepOnInformation ℓ M0 s0 es knows n e) :
    EventStep ℓ M0 (runOn M0 s0 es S n) e ∧ AcquireAgrees (runOn M0 s0 es S n) (info M0 s0 es knows n) e := by
  have hI : EventStep ℓ M0 (info M0 s0 es knows n) e :=
    eventStep_of_demStep (relatedInvariant_of_reachable hv hIr).1 hloc.2 hloc.1
  have hJ0 := (keepOn_keptRecords (M0 := M0) (s0 := s0) (es := es) hS hSn (Nat.le_refl n)).symm
  have hlenb : (runOn M0 s0 es S n).k.J.length = (keptRecords s0 es knows S n n).length := (length_keptRecords n).symm
  have hcomp : ∀ i ei, i < n → knows i n = false → es[i]? = some ei → Compatible (info M0 s0 es knows n) ei e :=
    fun i ei hi hin hei => compatible_of_dropped V hi hin (.inl rfl) hei he
  have hrel : ∀ c, TouchesAt (info M0 s0 es knows n) e c → RelevantChannel M0 s0 es knows n n c :=
    fun c hc => ⟨n, _, Nat.le_refl _, Nat.le_refl _, .inl rfl, he, hc⟩
  unfold RunRel at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [he] at h3 h5 h6
  refine frame_step hv ⟨h1, h2, h3, h4, h5, h6⟩ hlenb hJ0
    (fun cre hc i ei hi _ hin hei hci => (hcomp i ei hi hin hei).right cre hci hc)
    (fun x hx i ei hi _ hin hei hix => (hcomp i ei hi hin hei).issue x hix hx)
    (fun a ha => relevantExecutor_target (Nat.le_refl n) (by rw [he]; exact ha))
    (fun y hy => ⟨n, _, Nat.le_refl _, Nat.le_refl _, .inl rfl, he, hy⟩)
    (fun c hc => hrel c (.inl hc))
    (fun a p ha hp => hrel _ (.inr ⟨a, p.sign, ha, by
      have := (h3.owned a ha p).1 hp; cases p; exact this⟩))
    (fun q => .zero q)
    (fun r hr q z hz => by
      obtain ⟨i, ei, hi, hSi, hin, hei, hw⟩ := mem_dropped_records hr
      rw [hw, CommMonoid.add_comm]; exact .add hz hi hSi hin hei)
    (fun r hr c hst hnrw σ => by
      obtain ⟨i, ei, hi, _, hin, hei, hw⟩ := mem_dropped_records hr
      rw [hw]
      apply writesTo_eq_zero_of_not_touch
      intro hsti
      exact hnrw ((hcomp i ei hi hin hei).channels c hsti (.inl hst)).2)
    (fun cre w x a hea p hp z hz v hpv => by
      subst hea
      have := droppedSum_absorbed V he (S := S) hp hz rfl
      change (payloadOf (info M0 s0 es knows n).k.M p.dual).getD 0 + z =
        (payloadOf (info M0 s0 es knows n).k.M p.dual).getD 0 at this
      rw [hpv] at this; exact this)
    hGr hIr hI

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
    Distributed Execution Model run: each is the Distributed Execution Model transition of its label, with
    the view its party observed (for an acquire, agreeing with the one observed on its information) and its
    record realized from the arrivals of that run. -/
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

/-- **Refinement of a valid segment (locality of transitions and distributed executions).** The events of a
    valid restore-free segment, applied in the selected order from a reachable state, form a Distributed
    Execution Model run. -/
theorem segment_refines (V : ValidSegment ℓ M0 s0 es knows) (hv : Valid4 M0) (hs0 : DEMReachable ℓ M0 s0) :
    (∀ m e, es[m]? = some e →
      DEMStep ℓ M0 (runOn M0 s0 es (fun _ => true) m) e.label (runOn M0 s0 es (fun _ => true) (m + 1)) ∧
        AcquireAgrees (runOn M0 s0 es (fun _ => true) m) (info M0 s0 es knows m) e) ∧
      DEMReachable ℓ M0 (runOn M0 s0 es (fun _ => true) es.length) :=
  coherent_segment_refines V.toCoherentSegment hv hs0
    (fun j e _ he => ⟨V.local_step j e he, fun cre a hc ha => V.actor_identity j e cre a he hc ha⟩)

/-- **Segments compose across restores.** A restore of the run of a valid segment reaches a
    reachable state, from which the next segment starts: the restore clears every right, so the
    events after it are those of a segment from the restored state. -/
theorem segment_restore (V : ValidSegment ℓ M0 s0 es knows) (hv : Valid4 M0) (hs0 : DEMReachable ℓ M0 s0)
    {i : Nat} {s1 : DEMState W X U E C}
    (hr : DEMStep ℓ M0 (runOn M0 s0 es (fun _ => true) es.length) (.restore i) s1) :
    DEMReachable ℓ M0 s1 ∧ ∀ cre, s1.right cre = none := by
  refine ⟨steps_snoc (segment_refines V hv hs0).2 ⟨.restore i, hr⟩, fun cre => ?_⟩
  cases hr; rfl

end Entelia.Distributed
