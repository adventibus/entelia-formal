/-
  Entelia Distributed Execution Model — Proofs: locality of a Distributed Execution Model transition

  A Distributed Execution Model transition depends only on what it touches. Two states are framed on a set
  of channels, executors, an actor, a right and the issues (`FrameRel`) when they agree there up to records
  the one has and the other does not, whose arrivals are pending. An event that is a transition
  at one is a transition at the other (`frame_step`): its record is the same up to reads that keep
  the extra arrivals more (`commit_frame`). The refinement of a distributed execution
  (`Refinement`) is this locality applied along a run.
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

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C] {ℓ : C → C → Prop} {M0 : RawState4 U E C}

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

/-- **Two states framed** on the channels `Ch`, executors `Y`, actor `a0`, right `c0`, the
    rights `Rt` and issues `Xi`: the second's journal keeps the records `b` of the first's. The
    rights in `Rt` are related, the issues in `Xi` agree, the raw states are related with the
    first's extra arrivals in `Z` (`PairRel`), the channels' and actor's identities and the
    right's declaration agree. -/
structure FrameRel (M0 : RawState4 U E C) (Ch : E → Prop) (Y : U → Prop) (a0 : Option U)
    (c0 : Option (ExecutorIdentity U)) (Z : Endpoint E → C → Prop) (Rt : ExecutorIdentity U → Prop) (Xi : X → Prop)
    (b : List Bool) (G I : DEMState W X U E C) : Prop where
  right : ∀ cre, Rt cre → RightRel b G.k.J.length (G.right cre) (I.right cre)
  issued : ∀ x, Xi x → (G.issued x ↔ I.issued x)
  pair : PairRel Ch Y a0 Z I.k.M G.k.M
  idx : ∀ c, Ch c →
    allocIndex ((identities M0 I.k.J).channel c) = countTrue (b.take (allocIndex ((identities M0 G.k.J).channel c)))
  exec : ∀ a, a0 = some a → (identities M0 G.k.J).executor a = (identities M0 I.k.J).executor a
  decl : ∀ cre, c0 = some cre → lastDeclaredContext cre G.k.J = lastDeclaredContext cre I.k.J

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

theorem sumOf_closed {α : Type} {f : α → C} {P : C → Prop} (h0 : P 0) :
    ∀ {l : List α}, (∀ r ∈ l, ∀ z, P z → P (f r + z)) → P (sumOf f l)
  | [], _ => h0
  | r :: l, h => by
    rw [sumOf_cons]
    exact h r (List.mem_cons_self ..) _ (sumOf_closed h0 fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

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

theorem createsOrEnds_of_erase {e : Event W X U E C} {w : List (GlobalStep U E C)}
    (h : w.map eraseRemainder = e.steps.map eraseRemainder) {t : GlobalStep U E C} (ht : t ∈ w) {y : U}
    (hc : CreatesOrEnds t y) : ∃ t' ∈ e.steps, CreatesOrEnds t' y := by
  obtain ⟨t', ht', he⟩ := exists_erase_mem h ht
  exact ⟨t', ht', (createsOrEnds_erase t' y).1 (he ▸ (createsOrEnds_erase t y).2 hc)⟩

theorem RightRel.map_count {b : List Bool} {len : Nat} {r r' : Option (Right W X E C)} (h : RightRel b len r r')
    (w : W) (x : X) (c : Nat) :
    RightRel b len (r.map fun q => ⟨w, x, c, q.view, q.observedAt⟩) (r'.map fun q => ⟨w, x, c, q.view, q.observedAt⟩) := by
  cases r <;> cases r' <;> first | trivial | exact h.elim | exact ⟨rfl, rfl, rfl, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ## A commit at framed states -/

/-- **A commit at framed states.** At states related on what a commit depends on, its record at
    the state with the extra records is its record at the other with each read keeping the
    extra arrivals more; it is a realization there, keeps the relation, and is an execution
    there when its executor is the framed one. -/
theorem commit_frame (hv : Valid4 M0) {Ch : E → Prop} {Y : U → Prop} {a0 : Option U}
    {c0 : Option (ExecutorIdentity U)} {Z : Endpoint E → C → Prop} {Rt : ExecutorIdentity U → Prop} {Xi : X → Prop}
    {b : List Bool} {G I : DEMState W X U E C}
    (h : FrameRel M0 Ch Y a0 c0 Z Rt Xi b G I) (hlen : G.k.J.length = b.length)
    (hJ : I.k.J.map eraseRecord = keepOn (G.k.J.map eraseRecord) b)
    {cre : ExecutorIdentity U} {w : W} {x : X} {c : Nat} {a : U}
    {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)} {next : Option (LocalView E C)}
    (hRt : Rt cre) (hZ0 : ∀ q, Z q 0)
    (hZadd : ∀ r ∈ keepOn (G.k.J.map eraseRecord) (b.map not), ∀ q z, Z q z → Z q (writesTo q r.steps + z))
    (hzero : ∀ r ∈ keepOn (G.k.J.map eraseRecord) (b.map not), ∀ e',
      StepsTouch (.commit cre w x c a lw t next : Event W X U E C) e' →
      ¬ OnlyReadsOrWrites (.commit cre w x c a lw t next : Event W X U E C) e' → ∀ σ, writesTo ⟨e', σ⟩ r.steps = 0)
    (hCh : ∀ e', StepsTouch (.commit cre w x c a lw t next : Event W X U E C) e' → Ch e')
    (hown : ∀ p, ownerOf G.k.M p = some a → Ch p.channel)
    (hY : ∀ y, ExecutorOf (.commit cre w x c a lw t next : Event W X U E C) y → Y y)
    (hGr : DEMReachable ℓ M0 G) (hIr : DEMReachable ℓ M0 I)
    (hI : EventStep ℓ M0 I (.commit cre w x c a lw t next))
    (hidG : (identities M0 G.k.J).executor a = some cre) :
    ∃ Δ : Endpoint E → C, recordAt M0 G cre lw t = shiftReads Δ (recordAt M0 I cre lw t) ∧
      (∀ ρ, RealizationWalk a id (arrivals I.k.J (observedPosition I cre) cre (identities M0 I.k.J).channel) lw
          (recordAt M0 I cre lw t) ρ →
        RealizationWalk a id (arrivals G.k.J (observedPosition G cre) cre (identities M0 G.k.J).channel) lw
          (recordAt M0 G cre lw t) ρ) ∧
      PairRel Ch Y a0 Z (applyPath I.k.M (recordAt M0 I cre lw t)) (applyPath G.k.M (recordAt M0 G cre lw t)) ∧
      (a0 = some a → ExecutionPath ℓ a G.k.M (recordAt M0 G cre lw t)) := by
  obtain ⟨ΛI, obsI, ρI, resI, hrI, hidI, hlx, hreal, _⟩ := hI
  have hobsI : observedPosition I cre = obsI := observedPosition_of hrI
  -- the right in the run on `S`
  have hrr := h.right cre hRt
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
  have hrel : ∀ p, ΛI.owned p → Ch p.channel := fun p hp => hown p (hvG p ((hagree.owned p).2 hp)).1
  -- the dropped arrivals
  let Δ : Endpoint E → C := fun q =>
    droppedArrivals G.k.J b rG.observedAt cre (identities M0 G.k.J).channel q.dual
  have hsplit : ∀ p, Ch p.channel →
      arrivals G.k.J rG.observedAt cre (identities M0 G.k.J).channel p =
        arrivals I.k.J obsI cre (identities M0 I.k.J).channel p + Δ p.dual := by
    intro p hp
    have := arrivals_split (cre := cre) (p := p) (κG := (identities M0 G.k.J).channel)
      (κI := (identities M0 I.k.J).channel) hlen hJ
      (by rw [countTrue_take_max, ← hobs, ← h.idx _ hp])
    simpa only [Δ, droppedArrivals, Endpoint.dual_dual] using this
  -- the extra arrivals are pending sums, and none at what the commit allocates or closes
  have hdropSum : ∀ q, Z q (Δ q) := by
    intro q
    apply sumOf_closed (hZ0 q)
    intro r hr z hz
    split
    · rw [CommMonoid.add_comm, CommMonoid.add_zero]; exact hz
    · rw [Endpoint.dual_dual]; exact hZadd r (List.mem_of_mem_drop hr) q z hz
  have hΔzero : ∀ e' : E, StepsTouch (.commit cre w x c a lw t next : Event W X U E C) e' →
      ¬ OnlyReadsOrWrites (.commit cre w x c a lw t next : Event W X U E C) e' → ∀ σ, Δ ⟨e', σ⟩ = 0 := by
    intro e' hst hnrw σ
    apply sumOf_eq_zero
    intro r hr
    split
    · rfl
    · rw [Endpoint.dual_dual]; exact hzero r (List.mem_of_mem_drop hr) e' hst hnrw σ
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
  let D : Domain U E := ⟨Ch, Y⟩
  have hDch : ∀ c', D.channels c' → Ch c' := fun _ hc' => hc'
  have hDex : ∀ y, D.executors y → Y y := fun _ hy => hy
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
    refine ⟨fun c' hc' => hCh _ (stepsTouch_of_erase hev' ht' (hc c' hc')), fun y hy' => ?_⟩
    rcases hy y hy' with rfl | hcy
    · exact hY _ (.inl rfl)
    · exact hY _ (executorOf_of_erase hev' ht' hcy)
  obtain ⟨-, hpair, hexec⟩ := pairRel_kept_path (ℓ := ℓ) (D := D) (Δ := Δ) hdropSum hZ0
    (show D.executors a from hY a (.inl rfl)) hS0 h.pair hpathI hfoot hkeep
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

/-! ## A transition at framed states -/

/-- An acquire's view at one state agrees with the one observed at another. -/
def AcquireAgrees (G I : DEMState W X U E C) : Event W X U E C → Prop
  | .acquire _ _ _ a => (observe G.k a).Agree (observe I.k a)
  | _ => True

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

/-- **Locality of a Distributed Execution Model transition.** A transition depends only on what it touches:
    at states framed on its channels, executors, actor, right and issue, where the extra records' arrivals
    at the actor's endpoints are absorbed by an acquire's payloads and allocate or close none of
    its channels, an event that is a transition at one state is one at the other, with each read
    of a commit keeping the extra arrivals more, and an acquire observing an agreeing view. -/
theorem frame_step (hv : Valid4 M0) {Ch : E → Prop} {Y : U → Prop} {Z : Endpoint E → C → Prop}
    {Rt : ExecutorIdentity U → Prop} {Xi : X → Prop} {b : List Bool} {G I : DEMState W X U E C}
    {e : Event W X U E C} (h : FrameRel M0 Ch Y e.actor e.rightOf Z Rt Xi b G I)
    (hlen : G.k.J.length = b.length) (hJ : I.k.J.map eraseRecord = keepOn (G.k.J.map eraseRecord) b)
    (hRt : ∀ cre, e.rightOf = some cre → Rt cre) (hXi : ∀ x, e.issue = some x → Xi x)
    (hYa : ∀ a, e.actor = some a → Y a) (hYe : ∀ y, ExecutorOf e y → Y y) (hCh : ∀ c, StepsTouch e c → Ch c)
    (hown : ∀ a p, e.actor = some a → ownerOf G.k.M p = some a → Ch p.channel) (hZ0 : ∀ q, Z q 0)
    (hZadd : ∀ r ∈ keepOn (G.k.J.map eraseRecord) (b.map not), ∀ q z, Z q z → Z q (writesTo q r.steps + z))
    (hzero : ∀ r ∈ keepOn (G.k.J.map eraseRecord) (b.map not), ∀ c, StepsTouch e c → ¬ OnlyReadsOrWrites e c →
      ∀ σ, writesTo ⟨c, σ⟩ r.steps = 0)
    (habs : ∀ cre w x a, e = .acquire cre w x a → ∀ p, ownerOf I.k.M p = some a →
      ∀ z, Z p.dual z → ∀ v, payloadOf I.k.M p.dual = some v → v + z = v)
    (hGr : DEMReachable ℓ M0 G) (hIr : DEMReachable ℓ M0 I) (hI : EventStep ℓ M0 I e) :
    EventStep ℓ M0 G e ∧ AcquireAgrees G I e := by
  have hinjI := (relatedInvariant_of_reachable hv hIr).1.2.2.2.2.2.1
  -- the right of the event, in the run on `S`
  have hright : ∀ cre, e.rightOf = some cre → RightRel b G.k.J.length (G.right cre) (I.right cre) :=
    fun cre hc => h.right cre (hRt cre hc)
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
    have hY := hYa a rfl
    have hdata : G.k.M.2.lookup a = I.k.M.2.lookup a := h.pair.data a hY
    have howned : ∀ p, ownerOf G.k.M p = some a ↔ ownerOf I.k.M p = some a := h.pair.owned a rfl
    have hpay : ∀ p, ownerOf I.k.M p = some a → payloadOf G.k.M p.dual = payloadOf I.k.M p.dual := by
      intro p hp
      obtain ⟨z, hz, hpz⟩ := h.pair.payload a rfl p hp
      rw [hpz]
      cases hv' : payloadOf I.k.M p.dual with
      | none => rfl
      | some v => simp only [Option.map_some]; rw [habs cre w x a rfl p hp z hz v hv']
    have hid : (identities M0 G.k.J).executor a = some cre := (h.exec a rfl).trans hidI
    refine ⟨⟨hrG, hid, ?_, fun hx => hissI ((h.issued x (hXi x rfl)).1 hx)⟩, ?_⟩
    · obtain ⟨cre', hdom, hid', hctx⟩ := hexI
      have hcc : cre' = cre := Option.some.inj (hid'.symm.trans hidI)
      subst hcc
      refine ⟨cre', by rw [FinMap.mem_dom, hdata]; exact hdom, hid, fun V' hV' => ?_⟩
      rw [h.decl cre' rfl] at hV'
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
    have := congrArg List.length hJ
    rw [List.length_map, length_keepOn _ _ (by rw [List.length_map]; exact hlen)] at this
    rw [this, hlen]; exact countTrue_le_length _
  | commitEmpty cre w x c a V' =>
    obtain ⟨Λ, obs, hrI, hidI, hctx, hdomI⟩ := hI
    obtain ⟨rG, hrG, hag, -⟩ := hheld cre w x c Λ obs rfl hrI
    have hY := hYa a rfl
    refine ⟨⟨rG.view, rG.observedAt, hrG, (h.exec a rfl).trans hidI, hctx.agree hag.symm, ?_⟩, trivial⟩
    rw [FinMap.mem_dom, h.pair.data a hY]; exact hdomI
  | commit cre w x c a lw t next =>
    have hI' := hI
    obtain ⟨Λ, obs, ρ, r, hrI, hidI, hlx, hreal, hnext⟩ := hI
    obtain ⟨rG, hrG, hag, -⟩ := hheld cre w x c Λ obs rfl hrI
    have hidG : (identities M0 G.k.J).executor a = some cre := (h.exec a rfl).trans hidI
    obtain ⟨Δ, hrec, hwalk, -, hexec⟩ := commit_frame hv h hlen hJ (hRt cre rfl) hZ0 hZadd hzero hCh
      (fun p hp => hown a p rfl hp) hYe hGr hIr hI' hidG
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
    · exact hexec rfl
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


/-- **A transition is decided by what it touches.** Two states with the same journal that agree
    on an event's channels, executors, actor, right and issue (framed with no extra records): an
    event that is a transition at one is a transition at the other, with an acquire observing an
    agreeing view. What else either state holds, at other channels, executors and rights, does not
    affect it: a party needs only that part of the state to decide its transition. -/
theorem frame_step_same_journal (hv : Valid4 M0) {Ch : E → Prop} {Y : U → Prop}
    {Rt : ExecutorIdentity U → Prop} {Xi : X → Prop} {G I : DEMState W X U E C} {e : Event W X U E C}
    (h : FrameRel M0 Ch Y e.actor e.rightOf (fun _ z => z = 0) Rt Xi (List.replicate G.k.J.length true) G I)
    (hJ : I.k.J = G.k.J)
    (hRt : ∀ cre, e.rightOf = some cre → Rt cre) (hXi : ∀ x, e.issue = some x → Xi x)
    (hYa : ∀ a, e.actor = some a → Y a) (hYe : ∀ y, ExecutorOf e y → Y y) (hCh : ∀ c, StepsTouch e c → Ch c)
    (hown : ∀ a p, e.actor = some a → ownerOf G.k.M p = some a → Ch p.channel)
    (hGr : DEMReachable ℓ M0 G) (hIr : DEMReachable ℓ M0 I) (hI : EventStep ℓ M0 I e) :
    EventStep ℓ M0 G e ∧ AcquireAgrees G I e := by
  have hnil : keepOn (G.k.J.map eraseRecord) ((List.replicate G.k.J.length true).map not) = [] := by
    rw [List.map_replicate]
    have := keepOn_replicate_false (G.k.J.map eraseRecord)
    rwa [List.length_map] at this
  refine frame_step hv h (List.length_replicate ..).symm ?_ hRt hXi hYa hYe hCh hown (fun _ => rfl)
    (fun r hr => by rw [hnil] at hr; exact absurd hr (List.not_mem_nil))
    (fun r hr => by rw [hnil] at hr; exact absurd hr (List.not_mem_nil))
    (fun _ _ _ _ _ _ _ _ hz _ _ => by rw [hz, CommMonoid.add_zero]) hGr hIr hI
  rw [hJ]
  have := keepOn_replicate_true (G.k.J.map eraseRecord)
  rw [List.length_map] at this
  exact this.symm

end Entelia.Distributed
