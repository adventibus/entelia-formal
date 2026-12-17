/-
  Entelia-Core — Witness: the Generic Registry (`spec/core.md`: the Generic Registry)

  A Standard Program (the Standard Program Model) that conforms to contract R (the registry contract).
  Implementation choices of this witness, not Core requirements:
  * one request per read step: a handler takes in a payload that is a single message; it
    queues `(m, ρ, s)` if `m` is a registry request accepted by `Allow` at that read
    (acceptance at intake), with `s` the job's sequence number, or ignores it;
  * one job per transition, first in first out. The conditions of the head job are checked on
    the transition's view (eligibility at execution): Create needs `n ∉ dom D`, a spawn end
    that is not reserved and `Prov`; Register needs `f` owned, not reserved, `n ∉ dom D`;
    Lookup needs `D(n) = q` with `q` and `ρ` owned. An executed job is answered `ok` in the
    same commit as its effects; a job may instead be refused with a written refusal, or
    dropped;
  * the reserved endpoints are fixed in the state (`Res` may depend on the state; this witness
    does not change it); the table is a list read by its first binding.
  * ordinary provisioning: a message that is not a registry
    request but a provisioning request of the provider part, accepted by its `accepts`
    (`Registry.Acceptance`), is queued like a registry request; executing it runs the Generic
    Provider witness's fragment (spawn, access grants, handover over `ρ`, `ok [g]`) when, on the
    transition's view, `ρ` and the access endpoints are owned and the provider part's `Prov`
    allows the child (environment a self environment, a provider's environment or a requester's choice). The
    table is not changed: the child is handed over, not registered. Create is unchanged (no handover,
  registered, a self environment or the creator's environment). The queue, the sequence numbers and their
  invariants are local to this witness.
-/

import Entelia.Core.Witness.GenericProvider
import Entelia.Core.Contract.Registry

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

namespace Witness

variable {N K E Msg : Type} [DecidableEq N] [DecidableEq E] [DecidableEq Msg]

/-- A job: the request, the endpoint it was read through, its sequence number. -/
abbrev RegistryJob (E Msg : Type) := Msg × Endpoint E × Nat

/-- The state of the registry witness: the table `D`, the reserved endpoints, the queue of
    accepted jobs, and the number of jobs ever queued. -/
structure RegistryState (N E Msg : Type) where
  D : List (N × Endpoint E)
  reserved : List (Endpoint E)
  queue : List (RegistryJob E Msg)
  nextSeq : Nat

/-- The entry of `n`: its first binding in the table. -/
def entryOf (n : N) : List (N × Endpoint E) → Option (Endpoint E)
  | [] => none
  | (a, p) :: D => if a = n then some p else entryOf n D

/-- The table without the bindings of `n`. -/
def unbind (n : N) : List (N × Endpoint E) → List (N × Endpoint E)
  | [] => []
  | (a, p) :: D => if a = n then unbind n D else (a, p) :: unbind n D

theorem entryOf_unbind_self (n : N) : ∀ D : List (N × Endpoint E), entryOf n (unbind n D) = none
  | [] => rfl
  | (a, p) :: D => by
    by_cases h : a = n
    · simp only [unbind, h, ↓reduceIte]; exact entryOf_unbind_self n D
    · simp only [unbind, h, ↓reduceIte, entryOf]; exact entryOf_unbind_self n D

theorem entryOf_unbind_of {n n' : N} {p : Endpoint E} :
    ∀ D : List (N × Endpoint E), entryOf n' (unbind n D) = some p → entryOf n' D = some p
  | [], h => h
  | (a, q) :: D, h => by
    by_cases hn : n = n'
    · subst hn; rw [entryOf_unbind_self] at h; cases h
    have key : entryOf n' D = some p → entryOf n' ((a, q) :: D) = some p := fun h' => by
      by_cases ha' : a = n'
      · subst ha'
        by_cases ha : a = n
        · exact absurd ha.symm hn
        · simp only [unbind, ha, ↓reduceIte, entryOf] at h; simp only [entryOf, ↓reduceIte]; exact h
      · show (if a = n' then some q else entryOf n' D) = some p
        rw [if_neg ha']; exact h'
    by_cases ha : a = n
    · have h2 : entryOf n' (unbind n D) = some p := by
        have : unbind n ((a, q) :: D) = unbind n D := by
          show (if a = n then unbind n D else (a, q) :: unbind n D) = unbind n D
          rw [if_pos ha]
        rw [this] at h; exact h
      exact key (entryOf_unbind_of D h2)
    · have h2 : unbind n ((a, q) :: D) = (a, q) :: unbind n D := by
        show (if a = n then unbind n D else (a, q) :: unbind n D) = _
        rw [if_neg ha]
      rw [h2] at h
      by_cases ha' : a = n'
      · show (if a = n' then some q else entryOf n' D) = some p
        have : (if a = n' then some q else entryOf n' (unbind n D)) = some p := h
        rw [if_pos ha'] at this ⊢; exact this
      · have : (if a = n' then some q else entryOf n' (unbind n D)) = some p := h
        rw [if_neg ha'] at this
        exact key (entryOf_unbind_of D this)

theorem entryOf_cons_self (n : N) (p : Endpoint E) (D : List (N × Endpoint E)) : entryOf n ((n, p) :: D) = some p := by
  simp [entryOf]

theorem entryOf_cons_ne {n n' : N} (p : Endpoint E) (D : List (N × Endpoint E)) (h : n ≠ n') :
    entryOf n' ((n, p) :: D) = entryOf n' D := by
  simp [entryOf, h]

/-- Queueing a job. -/
def RegistryState.enqueue (x : RegistryState N E Msg) (μ : Msg) (p : Endpoint E) : RegistryState N E Msg :=
  { x with queue := x.queue ++ [(μ, p, x.nextSeq)], nextSeq := x.nextSeq + 1 }

/-- The parameters of the registry witness: the protocol and its answer messages, the
    registry role (requests, interpretations, `Allow`, its provider part), the environment
    interpretation, and the encoding of the state. -/
structure GenericRegistry (N K E Msg : Type) where
  π : Protocol E Msg
  role : Registry.Role N K E Msg
  ρE : EnvironmentInterpretation E (MessageMultiset Msg)
  okMsg : Msg → List (Endpoint E) → Msg
  refusalMsg : Msg → Msg
  enc : RegistryState N E Msg → MessageMultiset Msg
  get : MessageMultiset Msg → Option (RegistryState N E Msg)

namespace GenericRegistry

variable (W : GenericRegistry N K E Msg)

local notation "C" => MessageMultiset Msg

/-- The provider part as provider-witness parameters, for its provisioning fragment (the
    encoding of a provider queue is not used). -/
def providerPart : GenericProvider E Msg :=
  ⟨W.π, W.role.provider, W.ρE, W.okMsg, W.refusalMsg, fun _ => 0, fun _ => none⟩

/-- The answer fragment: write `ok N` through `ρ`, then the new state. -/
def answerSteps (d' : C) (ρ : Endpoint E) (m : Msg) (Ns : List (Endpoint E)) : List (LocalStep E C) :=
  [.compute (d' + MessageMultiset.single (W.okMsg m Ns)), .write ρ d' (MessageMultiset.single (W.okMsg m Ns))]

/-- The refusal fragment. -/
def refusalSteps (d' : C) (ρ : Endpoint E) (m : Msg) : List (LocalStep E C) :=
  [.compute (d' + MessageMultiset.single (W.refusalMsg m)), .write ρ d' (MessageMultiset.single (W.refusalMsg m))]

/-- The Create fragment: spawn the child with `v` (spawn end `⟨e, σ⟩`, kept and registered),
    then answer `ok`. -/
def createSteps (d d' v : C) (e : E) (σ : Sign) (ρ : Endpoint E) (m : Msg) : List (LocalStep E C) :=
  .compute (d + v) :: .spawn v e σ :: W.answerSteps d' ρ m []

/-- The Lookup fragment: dup across the entry `q`, transfer the new end over `ρ`, answer `ok`
    with it. -/
def lookupSteps (d' : C) (q : Endpoint E) (f : E) (σ : Sign) (ρ : Endpoint E) (m : Msg) : List (LocalStep E C) :=
  .duplicate q f σ :: .transfer ⟨f, σ⟩ ρ :: W.answerSteps d' ρ m [⟨f, σ⟩]

/-- The transitions: the head job is dropped, refused, or executed when its conditions hold
    on the transition's view. -/
def Transition (Λ : LocalView E C) (x : RegistryState N E Msg) (o : List (LocalStep E C)) (x' : RegistryState N E Msg) : Prop :=
  ∃ m ρ s rest, x.queue = (m, ρ, s) :: rest ∧
    ((o = [] ∧ x' = { x with queue := rest }) ∨
     (o = W.refusalSteps (W.enc x') ρ m ∧ x' = { x with queue := rest }) ∨
     (∃ n k v e σ, W.role.request m = some (.create n k) ∧ entryOf n x.D = none ∧
        (⟨e, σ⟩ : Endpoint E) ∉ x.reserved ∧
        W.role.provider.prov { Λ with data := W.enc x + v } none m v [] ∧
        CreationEnvironment W.ρE v ⟨e, σ.flip⟩ [] none ∧
        x' = { x with queue := rest, D := (n, ⟨e, σ⟩) :: x.D } ∧
        o = W.createSteps (W.enc x) (W.enc x') v e σ ρ m) ∨
     (∃ n f, W.role.request m = some (.register n f) ∧ Λ.owned f ∧ f ∉ x.reserved ∧
        entryOf n x.D = none ∧ x' = { x with queue := rest, D := (n, f) :: x.D } ∧
        o = W.answerSteps (W.enc x') ρ m []) ∨
     (∃ n, W.role.request m = some (.unregister n) ∧
        x' = { x with queue := rest, D := unbind n x.D } ∧ o = W.answerSteps (W.enc x') ρ m []) ∨
     (∃ n q f σ, W.role.request m = some (.lookup n) ∧ entryOf n x.D = some q ∧ Λ.owned q ∧
        Λ.owned ρ ∧ x' = { x with queue := rest } ∧ o = W.lookupSteps (W.enc x') q f σ ρ m) ∨
     (∃ v e σ gs f τ', W.role.request m = none ∧ W.role.provider.isRequest m ∧ Λ.owned ρ ∧
        (∀ g ∈ gs, Λ.owned g.1) ∧
        W.role.provider.prov { Λ with data := W.enc x + v } (some ρ) m v (gs.map (·.1)) ∧
        ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) (some ⟨f, τ'.flip⟩) ∧
        x' = { x with queue := rest } ∧ o = W.providerPart.provisioningSteps (W.enc x) (W.enc x') v e σ gs f τ' ρ m))

/-- The Generic Registry: registry witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := RegistryState N E Msg
  Control := Unit
  control _ := ()
  Input := Empty
  dec := W.get
  enc := W.enc
  Init x := x.queue = [] ∧ x.nextSeq = 0
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H Λ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨ (Registry.Acceptance W.role Λ p μ ∧ x' = x.enqueue μ p))
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end GenericRegistry

/-! ## Sequence numbers -/

/-- The queue's sequence numbers increase from at least `lo` and stay below `nextSeq`. -/
def SequenceChain : Nat → List (RegistryJob E Msg) → Nat → Prop
  | lo, [], nq => lo ≤ nq
  | lo, j :: Q, nq => lo ≤ j.2.2 ∧ SequenceChain (j.2.2 + 1) Q nq

theorem sequenceChain_enqueue {μ : Msg} {p : Endpoint E} :
    ∀ {lo : Nat} {Q : List (RegistryJob E Msg)} {nq : Nat}, SequenceChain lo Q nq → SequenceChain lo (Q ++ [(μ, p, nq)]) (nq + 1)
  | _, [], _, h => ⟨h, Nat.le_refl _⟩
  | _, _ :: _, _, ⟨h1, h2⟩ => ⟨h1, sequenceChain_enqueue h2⟩

theorem sequenceChain_mono : ∀ {lo lo' : Nat} {Q : List (RegistryJob E Msg)} {nq : Nat}, lo' ≤ lo → SequenceChain lo Q nq →
    SequenceChain lo' Q nq
  | _, _, [], _, hl, h => Nat.le_trans hl h
  | _, _, _ :: _, _, hl, ⟨h1, h2⟩ => ⟨Nat.le_trans hl h1, h2⟩

theorem sequenceChain_bound : ∀ {lo : Nat} {Q : List (RegistryJob E Msg)} {nq : Nat}, SequenceChain lo Q nq →
    lo ≤ nq ∧ ∀ j ∈ Q, lo ≤ j.2.2 ∧ j.2.2 < nq
  | _, [], _, h => ⟨h, fun _ hj => absurd hj List.not_mem_nil⟩
  | _, j :: Q, _, ⟨h1, h2⟩ => by
    obtain ⟨b1, b2⟩ := sequenceChain_bound h2
    refine ⟨Nat.le_trans h1 (Nat.le_trans (Nat.le_succ _) b1), fun j' hj' => ?_⟩
    rcases List.mem_cons.1 hj' with rfl | hj'
    · exact ⟨h1, b1⟩
    · obtain ⟨c1, c2⟩ := b2 j' hj'
      exact ⟨Nat.le_trans h1 (Nat.le_trans (Nat.le_succ _) c1), c2⟩

namespace GenericRegistry

variable {W : GenericRegistry N K E Msg} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

local notation "C" => MessageMultiset Msg

/-! ## The intake of the registry witness -/

/-- What an intake of the registry witness does. -/
def IntakeFacts (W : GenericRegistry N K E Msg) (Λ : LocalView E C) (x : RegistryState N E Msg)
    (wi : List (LocalStep E C)) (Λk : LocalView E C) (xk : RegistryState N E Msg) : Prop :=
  viewAfterSteps Λ wi = some Λk ∧
  (∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d) ∧
  xk.D = x.D ∧ xk.reserved = x.reserved ∧
  (∀ wm, SequenceChain wm x.queue x.nextSeq → SequenceChain wm xk.queue xk.nextSeq) ∧
  (W.get Λ.data = some x →
    (∀ (i : Nat) p u v, wi[i]? = some (LocalStep.read p u v) →
      ∃ Λr y y1 μ, viewAfterSteps Λ (wi.take i) = some Λr ∧ W.get Λr.data = some y ∧
        v = MessageMultiset.single μ ∧ wi[i + 1]? = some (LocalStep.compute (W.enc y1)) ∧
        (y1 = y ∨ (Registry.Acceptance W.role Λr p μ ∧ y1 = y.enqueue μ p))) ∧
    ∃ new, xk.queue = x.queue ++ new ∧ ∀ j ∈ new, ∃ (i : Nat), ∃ u Λr y,
      wi[i]? = some (LocalStep.read j.2.1 u (MessageMultiset.single j.1)) ∧
      viewAfterSteps Λ (wi.take i) = some Λr ∧ W.get Λr.data = some y ∧ y.nextSeq = j.2.2 ∧
      wi[i + 1]? = some (LocalStep.compute (W.enc (y.enqueue j.1 j.2.1))) ∧
      Registry.Acceptance W.role Λr j.2.1 j.1)

theorem intake_facts (hget : ∀ x, W.get (W.enc x) = some x) {Λ : LocalView E C} {x : RegistryState N E Msg}
    {wi : List (LocalStep E C)} {Λk : LocalView E C} {xk : RegistryState N E Msg}
    {evs : List (InputEvent E C (W.program I τ).Input)} (hi : (W.program I τ).Intake Λ x wi Λk xk evs) :
    W.IntakeFacts Λ x wi Λk xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi Λk xk) ?_ ?_ ?_ hi
  · intro Λ x
    refine ⟨rfl, fun _ h => absurd h List.not_mem_nil, rfl, rfl, fun _ h => h, fun _ => ⟨?_, [], ?_, ?_⟩⟩
    · intro i _ _ _ h; simp at h
    · exact (List.append_nil _).symm
    · intro _ h; exact absurd h List.not_mem_nil
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    obtain ⟨p', μ, he, hx1⟩ := hh
    injection he with hp hm
    subst hp hm
    have hD : x1.D = x.D ∧ x1.reserved = x.reserved ∧ (∀ wm, SequenceChain wm x.queue x.nextSeq → SequenceChain wm x1.queue x1.nextSeq) := by
      rcases hx1 with rfl | ⟨-, rfl⟩
      · exact ⟨rfl, rfl, fun _ h => h⟩
      · exact ⟨rfl, rfl, fun _ h => sequenceChain_enqueue h⟩
    refine ⟨h1, ?_, h3.trans hD.1, h4.trans hD.2.1, fun wm h => h5 wm (hD.2.2 wm h), fun hx => ?_⟩
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .inl ⟨_, _, _, rfl⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .inr ⟨_, rfl⟩
      · exact h2 s hs
    have hx1' : W.get (W.enc x1) = some x1 := hget x1
    obtain ⟨g1, new, hnew, g2⟩ := h6 hx1'
    refine ⟨?_, ?_⟩
    · intro i p' u' v' hr
      match i, hr with
      | 0, hr =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, LocalStep.read.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        exact ⟨Λ, x, x1, μ, rfl, hx, rfl, rfl, hx1⟩
      | 1, hr => simp at hr
      | i + 2, hr =>
        obtain ⟨Λr, y, y1, μ', hv, hy, hv', hc, hb⟩ := g1 i p' u' v' hr
        exact ⟨Λr, y, y1, μ', by rw [List.take_succ_cons, List.take_succ_cons]; exact hv, hy, hv',
          hc, hb⟩
    · have shift : ∀ j ∈ new, ∃ (i : Nat), ∃ u' Λr y,
          (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w)[i]? =
            some (LocalStep.read j.2.1 u' (MessageMultiset.single j.1)) ∧
          viewAfterSteps Λ ((LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w).take i)
            = some Λr ∧ W.get Λr.data = some y ∧ y.nextSeq = j.2.2 ∧
          (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w)[i + 1]? =
            some (LocalStep.compute (W.enc (y.enqueue j.1 j.2.1))) ∧
          Registry.Acceptance W.role Λr j.2.1 j.1 := by
        intro j hj
        obtain ⟨i, u', Λr, y, hr, hv, hy, hn, hc, ha⟩ := g2 j hj
        exact ⟨i + 2, u', Λr, y, hr, by rw [List.take_succ_cons, List.take_succ_cons]; exact hv,
          hy, hn, hc, ha⟩
      rcases hx1 with rfl | ⟨hacc, rfl⟩
      · exact ⟨new, hnew, shift⟩
      · refine ⟨(μ, p, x.nextSeq) :: new, ?_, fun j hj => ?_⟩
        · rw [hnew]; exact List.append_assoc x.queue [(μ, p, x.nextSeq)] new
        rcases List.mem_cons.1 hj with rfl | hj
        · exact ⟨0, u, Λ, x, rfl, rfl, hx, rfl, rfl, hacc⟩
        · exact shift j hj
  · intro _ _ _ i; exact Empty.elim (i : Empty)

/-! ## Commits of the registry witness -/

/-- The steps of the provider part's provisioning fragment. -/
theorem mem_providerPart_provisioningSteps {d d' v : C} {e : E} {σ : Sign} {gs : List (Endpoint E × E × Sign)} {f : E}
    {τ' : Sign} {ρ : Endpoint E} {m : Msg} {s : LocalStep E C}
    (h : s ∈ W.providerPart.provisioningSteps d d' v e σ gs f τ' ρ m) :
    s = .compute (d + v) ∨ s = .spawn v e σ ∨ (∃ k f σ, s = .duplicate k f σ) ∨ (∃ p q, s = .transfer p q) ∨
      s = .compute (d' + MessageMultiset.single (W.okMsg m [⟨f, τ'⟩])) ∨
      s = .write ρ d' (MessageMultiset.single (W.okMsg m [⟨f, τ'⟩])) := by
  simp only [GenericProvider.provisioningSteps, GenericProvider.handoverSteps, List.mem_cons, List.mem_append,
    List.mem_nil_iff, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · rcases GenericProvider.mem_grantSteps h with ⟨k, f, σ, h⟩ | ⟨p, h⟩
    · exact .inr (.inr (.inl ⟨k, f, σ, h⟩))
    · exact .inr (.inr (.inr (.inl ⟨p, _, h⟩)))
  · exact .inr (.inr (.inl ⟨_, _, _, h⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, _, h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

theorem terminate_not_mem_transition {Λk : LocalView E C} {xk x' : RegistryState N E Msg} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : LocalStep.terminate ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨m, ρ, s, rest, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩⟩ <;>
    first
    | simp [refusalSteps, answerSteps, createSteps, lookupSteps]
    | (intro h; rcases mem_providerPart_provisioningSteps h with h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | h <;> cases h)

/-- The shape of a non-empty commit of the registry witness. -/
theorem commit_shape {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (W.program I τ).Translation Λ w)
    (hne : w ≠ []) :
    ∃ x0 wi Λk xk evs o x', W.get Λ.data = some x0 ∧ (W.program I τ).Intake Λ x0 wi Λk xk evs ∧
      ((o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') ∧ w = wi ++ o ++ [LocalStep.compute (W.enc x')] ∧
      ∃ r, LocalExecution I.ℓ Λ w r := by
  obtain ⟨x0, hx0, ⟨h0, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩ := hB
  · exact absurd h0 hne
  have ht' : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x' := by
    rcases ht with ⟨h1, h2, _⟩ | ht
    · exact .inl ⟨h1, h2⟩
    · exact .inr ht
  refine ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht', ?_, r, hl⟩
  rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', ho⟩
  · exact hw
  · exact absurd (ho ▸ List.mem_append_right o' (List.mem_singleton_self _)) (terminate_not_mem_transition ht')

theorem final_data {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {x' : RegistryState N E Msg}
    (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) : Λ'.data = W.enc x' := by
  rw [CEM.localExecution_data hl, lpriv_append_compute]

theorem commit_not_terminate (hget : ∀ x, W.get (W.enc x) = some x) {Λ : LocalView E C} {wi o : List (LocalStep E C)}
    {Λk : LocalView E C} {xk x' x0 : RegistryState N E Msg} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x0 wi Λk xk evs) (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x')
    {r : Option (LocalView E C)} (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) r) :
    ∃ Λ', r = some Λ' := by
  cases r with
  | some Λ' => exact ⟨Λ', rfl⟩
  | none =>
    exfalso
    have hterm := localExecutionPath_none_terminate hl.2
    obtain ⟨-, honly, -⟩ := intake_facts hget hi
    rcases List.mem_append.1 hterm with hterm | hterm
    · rcases List.mem_append.1 hterm with hterm | hterm
      · rcases honly _ hterm with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
      · exact terminate_not_mem_transition ht hterm
    · simp at hterm

/-! ## The head job, computed from a commit -/

/-- The first job in a queue decoded from a Compute step of `w`. -/
def firstQueuedJob (W : GenericRegistry N K E Msg) : List (LocalStep E C) → Option (RegistryJob E Msg)
  | [] => none
  | .compute d :: w =>
    match W.get d with
    | some y =>
      match y.queue with
      | j :: _ => some j
      | [] => W.firstQueuedJob w
    | none => W.firstQueuedJob w
  | _ :: w => W.firstQueuedJob w

/-- The job a commit takes from its queue, if it takes one: the head of the queue it starts
    with, or else the first job its intake queues. -/
def headJob (W : GenericRegistry N K E Msg) (c : CommittedExecution E C) : Option (RegistryJob E Msg) :=
  match W.get c.view.data with
  | some x0 =>
    match x0.queue with
    | j :: _ => some j
    | [] => W.firstQueuedJob c.steps
  | none => none

theorem firstQueuedJob_intake (hget : ∀ x, W.get (W.enc x) = some x) {Λ : LocalView E C}
    {x : RegistryState N E Msg} {wi : List (LocalStep E C)} {Λk : LocalView E C} {xk : RegistryState N E Msg}
    {evs : List (InputEvent E C (W.program I τ).Input)} (hi : (W.program I τ).Intake Λ x wi Λk xk evs) :
    (∃ new, xk.queue = x.queue ++ new) ∧
    (x.queue = [] → ∀ rest, W.firstQueuedJob (wi ++ rest) =
      match xk.queue with
      | j :: _ => some j
      | [] => W.firstQueuedJob rest) := by
  refine StandardProgram.Intake.rec (motive := fun _ (x : RegistryState N E Msg) wi _ (xk : RegistryState N E Msg) _ _ =>
    (∃ new, xk.queue = x.queue ++ new) ∧
    (x.queue = [] → ∀ rest, W.firstQueuedJob (wi ++ rest) =
      match xk.queue with
      | j :: _ => some j
      | [] => W.firstQueuedJob rest)) ?_ ?_ ?_ hi
  · intro _ x
    refine ⟨⟨[], (List.append_nil _).symm⟩, fun h rest => ?_⟩
    show W.firstQueuedJob rest = _
    rw [h]
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨⟨new, hnew⟩, ih2⟩ := ih
    obtain ⟨p', μ, -, hx1⟩ := hh
    have hx1Q : ∃ a, x1.queue = x.queue ++ a := by
      rcases hx1 with rfl | ⟨-, rfl⟩
      · exact ⟨[], (List.append_nil _).symm⟩
      · exact ⟨_, rfl⟩
    obtain ⟨a, ha⟩ := hx1Q
    refine ⟨⟨a ++ new, by rw [hnew, ha, List.append_assoc]⟩, fun h0 rest => ?_⟩
    show W.firstQueuedJob (LocalStep.read p u m :: LocalStep.compute (W.enc x1) :: (w ++ rest)) = _
    have hg : W.get (W.enc x1) = some x1 := hget x1
    simp only [firstQueuedJob, hg]
    rcases hx1 with rfl | ⟨-, rfl⟩
    · rw [h0]; exact ih2 h0 rest
    · simp only [RegistryState.enqueue, h0, List.nil_append]
      rw [hnew]
      simp only [RegistryState.enqueue, h0, List.nil_append, List.cons_append]
  · intro _ _ _ i; exact Empty.elim (i : Empty)

/-- A commit that executes, refuses or drops a job takes the head job `headJob`. -/
theorem headJob_of_transition (hget : ∀ x, W.get (W.enc x) = some x) {c : CommittedExecution E C}
    {x0 : RegistryState N E Msg} (hx0 : W.get c.view.data = some x0) {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : RegistryState N E Msg} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake c.view x0 wi Λk xk evs) {rest : List (LocalStep E C)}
    (hw : c.steps = wi ++ rest) {j : RegistryJob E Msg} {Q : List (RegistryJob E Msg)} (hq : xk.queue = j :: Q) :
    W.headJob c = some j := by
  obtain ⟨⟨new, hnew⟩, h2⟩ := firstQueuedJob_intake hget hi
  unfold headJob
  rw [hx0]
  cases hQ : x0.queue with
  | cons j0 Q0 =>
    rw [hnew, hQ] at hq
    injection hq with hj
    show (match x0.queue with
      | j :: _ => some j
      | [] => W.firstQueuedJob c.steps) = some j
    rw [hQ, hj]
  | nil =>
    show (match x0.queue with
      | j :: _ => some j
      | [] => W.firstQueuedJob c.steps) = some j
    rw [hQ]
    show W.firstQueuedJob c.steps = some j
    rw [hw, h2 hQ rest, hq]

/-! ## Reads in a commit, and the queue reads of a history -/

theorem read_not_mem_transition {Λk : LocalView E C} {xk x' : RegistryState N E Msg} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') (p : Endpoint E) (u v : C) : LocalStep.read p u v ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨m, ρ, s, rest, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩⟩ <;>
    first
    | simp [refusalSteps, answerSteps, createSteps, lookupSteps]
    | (intro h; rcases mem_providerPart_provisioningSteps h with h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | h <;> cases h)

/-- Every read in a commit of the witness is a handler's read: of a single message, followed
    by the Compute of the handled state, which queues the request only if it is a registry
    request accepted by `Allow` on the view at the read. -/
theorem read_in_commit (hget : ∀ x, W.get (W.enc x) = some x) {c : CommittedExecution E C}
    (hB : (W.program I τ).Translation c.view c.steps) {i : Nat} {p : Endpoint E} {u v : C}
    (hr : c.steps[i]? = some (LocalStep.read p u v)) :
    ∃ Λr y y1 μ, viewAfterSteps c.view (c.steps.take i) = some Λr ∧ W.get Λr.data = some y ∧
      v = MessageMultiset.single μ ∧ c.steps[i + 1]? = some (LocalStep.compute (W.enc y1)) ∧
      (y1 = y ∨ (Registry.Acceptance W.role Λr p μ ∧ y1 = y.enqueue μ p)) := by
  have hne : c.steps ≠ [] := fun he => by rw [he] at hr; simp at hr
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, -⟩ := commit_shape hB hne
  obtain ⟨-, -, -, -, -, hchar⟩ := intake_facts hget hi
  obtain ⟨hchar, -⟩ := hchar hx0
  rw [hw, List.append_assoc] at hr ⊢
  by_cases hlt : i < wi.length
  · rw [List.getElem?_append_left hlt] at hr
    obtain ⟨Λr, y, y1, μ, hv, hy, hvμ, hc, hb⟩ := hchar i p u v hr
    have hlt' : i + 1 < wi.length := (List.getElem?_eq_some_iff.1 hc).1
    refine ⟨Λr, y, y1, μ, ?_, hy, hvμ, ?_, hb⟩
    · rw [take_append_of_le (Nat.le_of_lt hlt)]; exact hv
    · rw [List.getElem?_append_left hlt']; exact hc
  · exfalso
    rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hr
    have hm := List.mem_of_getElem? hr
    rcases List.mem_append.1 hm with hm | hm
    · exact read_not_mem_transition ht p u v hm
    · simp at hm

/-- The queue read of job `j` at step occurrence `o`: a read through the job's endpoint whose
    handler took the decoded state from `nextSeq = s` to `nextSeq = s + 1` with `j` as its last job.
    Decidable, so that the addition assignment is computed from the history. -/
def isQueueRead (W : GenericRegistry N K E Msg) (h : List (CommittedExecution E C)) (j : RegistryJob E Msg)
    (o : StepOccurrence) : Bool :=
  match stepAt h o, viewAt h o, stepAt h (o.1, o.2 + 1) with
  | some (.read p _ _), some Λr, some (.compute d1) =>
    match W.get Λr.data, W.get d1 with
    | some y, some y1 =>
      decide (p = j.2.1 ∧ y.nextSeq = j.2.2 ∧ y1.nextSeq = j.2.2 + 1 ∧ y1.queue.getLast? = some j)
    | _, _ => false
  | _, _, _ => false

/-- A queue read is an accepted read of the job's request through its endpoint. -/
theorem isQueueRead_sound (hget : ∀ x, W.get (W.enc x) = some x)
    {h : List (CommittedExecution E C)} (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)
    {j : RegistryJob E Msg} {o : StepOccurrence} (hq : W.isQueueRead h j o = true) :
    ReadOccurrence h ⟨o, j.1, 0⟩ j.2.1 ∧
      ∃ Λ, viewAt h o = some Λ ∧ Registry.Acceptance W.role Λ j.2.1 j.1 := by
  unfold isQueueRead at hq
  cases hs : stepAt h o with
  | none => rw [hs] at hq; cases hq
  | some st =>
  cases st with
  | read p u v =>
    cases hv : viewAt h o with
    | none => rw [hs, hv] at hq; cases hq
    | some Λr =>
    cases hs1 : stepAt h (o.1, o.2 + 1) with
    | none => rw [hs, hv, hs1] at hq; cases hq
    | some st1 =>
    cases st1 with
    | compute d1 =>
      rw [hs, hv, hs1] at hq
      dsimp only at hq
      cases hy : W.get Λr.data with
      | none => rw [hy] at hq; cases hq
      | some y =>
      cases hy1 : W.get d1 with
      | none => rw [hy, hy1] at hq; cases hq
      | some y1 =>
      rw [hy, hy1] at hq
      obtain ⟨hp, hn, hn1, hl⟩ := of_decide_eq_true hq
      -- the read is a handler's read in its commit
      cases hk : h[o.1]? with
      | none => simp [stepAt, hk] at hs
      | some c =>
      have hr : c.steps[o.2]? = some (LocalStep.read p u v) := by simpa [stepAt, hk] using hs
      obtain ⟨Λr', y', y1', μ, hv', hy', hvμ, hc', hb⟩ :=
        read_in_commit hget (hB c (List.mem_of_getElem? hk)) hr
      have hΛ : Λr' = Λr := by
        have : viewAt h o = viewAfterSteps c.view (c.steps.take o.2) := by simp [viewAt, hk]
        rw [this, hv'] at hv; injection hv
      subst hΛ
      rw [hy'] at hy; injection hy with hy; subst hy
      have hd : d1 = W.enc y1' := by
        have : stepAt h (o.1, o.2 + 1) = c.steps[o.2 + 1]? := by simp [stepAt, hk]
        rw [this, hc'] at hs1; injection hs1 with hs1; injection hs1 with hs1; exact hs1.symm
      subst hd
      rw [hget] at hy1; injection hy1 with hy1; subst hy1
      rcases hb with rfl | ⟨hacc, rfl⟩
      · rw [hn] at hn1; exact absurd hn1 (Nat.succ_ne_self _).symm
      · simp only [RegistryState.enqueue, List.getLast?_concat, Option.some.injEq] at hl
        subst hl
        refine ⟨⟨u, v, hs, ?_⟩, Λr', rfl, hacc⟩
        show 0 < MessageMultiset.count μ v
        rw [hvμ, count_single_self]; exact Nat.one_pos
    | _ => rw [hs, hv, hs1] at hq; cases hq
  | _ => rw [hs] at hq; cases hq

/-! ## Searching a history -/

/-- The step occurrences of a history, from commit index `k`. -/
def stepOccurrencesFrom : Nat → List (CommittedExecution E C) → List StepOccurrence
  | _, [] => []
  | k, c :: h => (List.range c.steps.length).map (fun i => (k, i)) ++ stepOccurrencesFrom (k + 1) h

theorem mem_stepOccurrencesFrom : ∀ (k0 : Nat) (h : List (CommittedExecution E C)) (k i : Nat) (c : CommittedExecution E C),
    h[k]? = some c → i < c.steps.length → (k0 + k, i) ∈ stepOccurrencesFrom k0 h
  | _, [], _, _, _, hk, _ => by simp at hk
  | k0, c0 :: h, 0, i, c, hk, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
    exact List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  | k0, _ :: h, k + 1, i, c, hk, hi => by
    have := mem_stepOccurrencesFrom (k0 + 1) h k i c (by simpa using hk) hi
    have e : k0 + (k + 1) = k0 + 1 + k := by rw [Nat.add_comm k 1, Nat.add_assoc]
    rw [e]
    exact List.mem_append_right _ this

/-- The first element satisfying a test. -/
def findFirst {α : Type} (t : α → Bool) : List α → Option α
  | [] => none
  | a :: l => if t a then some a else findFirst t l

theorem findFirst_some {α : Type} {t : α → Bool} : ∀ {l : List α} {a : α}, findFirst t l = some a → t a = true
  | [], _, h => by cases h
  | b :: l, a, h => by
    by_cases hb : t b = true
    · simp only [findFirst, hb, ↓reduceIte, Option.some.injEq] at h; subst h; exact hb
    · simp only [findFirst, hb] at h; exact findFirst_some h

theorem findFirst_exists {α : Type} {t : α → Bool} : ∀ {l : List α} {a : α}, a ∈ l → t a = true →
    ∃ b, findFirst t l = some b
  | [], _, h, _ => absurd h List.not_mem_nil
  | b :: l, a, h, ht => by
    by_cases hb : t b = true
    · exact ⟨b, by simp [findFirst, hb]⟩
    · simp only [findFirst, hb]
      rcases List.mem_cons.1 h with rfl | h
      · exact absurd ht hb
      · exact findFirst_exists h ht

/-- The interpretations of the role read the decoded state: `entry` is the table's first
    binding and `Res` the reserved list. -/
structure InterpretsState (W : GenericRegistry N K E Msg) : Prop where
  entry : ∀ d x n, W.get d = some x → W.role.entry d n = entryOf n x.D
  reserved : ∀ d x p, W.get d = some x → (W.role.reserved d p ↔ p ∈ x.reserved)

/-! ## Validity as a Typed Program Model program (the Standard Program Model clauses 2–4) -/

/-- The policies of a registry role read only what a Worker observes (`LocalView.Agree`). -/
structure Observable (W : GenericRegistry N K E Msg) : Prop where
  allow : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p μ, W.role.allow Λ1 p μ → W.role.allow Λ2 p μ
  accepts : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p μ,
    W.role.provider.accepts Λ1 p μ → W.role.provider.accepts Λ2 p μ
  prov : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ r m v ks,
    W.role.provider.prov Λ1 r m v ks → W.role.provider.prov Λ2 r m v ks

/-- The Standard Program Model validity of the registry witness: the encoding decodes and is typed, the
    policies are observable, and Create's `Prov` allows only typed initial data. -/
theorem wellFormed (hget : ∀ x, W.get (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : W.Observable)
    (hinit : ∀ Λ r m v ks, W.role.provider.prov Λ r m v ks → TypedInitialData I v) :
    (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' ⟨p, μ, rfl, h | ⟨hr, hx⟩⟩
    · exact ⟨p, μ, rfl, .inl h⟩
    · refine ⟨p, μ, rfl, .inr ⟨?_, hx⟩⟩
      rcases hr with ⟨hr, ha⟩ | ⟨hr, hi, ha⟩
      · exact .inl ⟨hr, hobs.allow _ _ hA _ _ ha⟩
      · exact .inr ⟨hr, hi, hobs.accepts _ _ hA _ _ ha⟩
  t_agree := by
    rintro Λ1 Λ2 hA x o x' ⟨m, ρ, s, rest, hq, h | h |
      ⟨n, k, v, e, σ, hr, hn, hres, hp, henv, hx, ho⟩ | ⟨n, f, hr, hf, hres, hn, hx, ho⟩ | h |
      ⟨n, q, f, σ, hr, hl, hq', hρ, hx, ho⟩ |
      ⟨v, e, σ, gs, f, τ', hr, hi, hρ, hG, hp, henv, hx, ho⟩⟩
    · exact ⟨m, ρ, s, rest, hq, .inl h⟩
    · exact ⟨m, ρ, s, rest, hq, .inr (.inl h)⟩
    · exact ⟨m, ρ, s, rest, hq, .inr (.inr (.inl ⟨n, k, v, e, σ, hr, hn, hres,
        hobs.prov _ _ (GenericProvider.agree_with_data hA _) _ _ _ _ hp, henv, hx, ho⟩))⟩
    · exact ⟨m, ρ, s, rest, hq, .inr (.inr (.inr (.inl ⟨n, f, hr, (hA.owned f).1 hf, hres, hn,
        hx, ho⟩)))⟩
    · exact ⟨m, ρ, s, rest, hq, .inr (.inr (.inr (.inr (.inl h))))⟩
    · exact ⟨m, ρ, s, rest, hq, .inr (.inr (.inr (.inr (.inr (.inl ⟨n, q, f, σ, hr, hl,
        (hA.owned q).1 hq', (hA.owned ρ).1 hρ, hx, ho⟩)))))⟩
    · exact ⟨m, ρ, s, rest, hq, .inr (.inr (.inr (.inr (.inr (.inr ⟨v, e, σ, gs, f, τ', hr, hi,
        (hA.owned ρ).1 hρ, fun g hg => (hA.owned g.1).1 (hG g hg),
        hobs.prov _ _ (GenericProvider.agree_with_data hA _) _ _ _ _ hp, henv, hx, ho⟩)))))⟩
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro Λ x o x' v' e' σ' ⟨m, ρ, s, rest, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨n, k, v, e, σ, -, -, -, hp, -, -, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨v, e, σ, gs, f, τ', -, -, -, -, hp, -, -, rfl⟩⟩ hs
    · exact absurd hs List.not_mem_nil
    · simp [refusalSteps] at hs
    · simp only [createSteps, answerSteps, List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with h1 | h1 | h1 | h1
      · cases h1
      · injection h1 with h1; subst h1; exact hinit _ _ _ _ _ hp
      all_goals cases h1
    · simp [answerSteps] at hs
    · simp [answerSteps] at hs
    · simp [lookupSteps, answerSteps] at hs
    · rcases mem_providerPart_provisioningSteps hs with h1 | h1 | ⟨_, _, _, h1⟩ | ⟨_, _, h1⟩ | h1 | h1
      · cases h1
      · injection h1 with h1; subst h1; exact hinit _ _ _ _ _ hp
      all_goals cases h1
  no_read := by
    rintro Λ x o x' p u v' ⟨m, ρ, s, rest, hq, ht⟩ hs
    exact W.read_not_mem_transition (Or.inr ⟨m, ρ, s, rest, hq, ht⟩) p u v' hs

/-! ## Commits that add an entry -/

/-- A commit of the witness that adds an entry `(n, p)` executes a Create of `n` with spawn
    end `p`, or a Register of `(n, p)`, on its head job. -/
theorem adds_shape (hget : ∀ x, W.get (W.enc x) = some x) (hint : W.InterpretsState)
    {c : CommittedExecution E C} (hB : (W.program I τ).Translation c.view c.steps) {n : N} {p : Endpoint E}
    (hadd : Registry.Adds W.role c n p) :
    ∃ x0 wi Λk xk evs o x', W.get c.view.data = some x0 ∧
      (W.program I τ).Intake c.view x0 wi Λk xk evs ∧ c.steps = wi ++ o ++ [LocalStep.compute (W.enc x')] ∧
      (∃ Λ', LocalExecution I.ℓ c.view c.steps (some Λ')) ∧
      ∃ m ρ s rest, xk.queue = (m, ρ, s) :: rest ∧
        ((∃ k v e σ, W.role.request m = some (.create n k) ∧ entryOf n xk.D = none ∧
            (⟨e, σ⟩ : Endpoint E) ∉ xk.reserved ∧
            W.role.provider.prov { Λk with data := W.enc xk + v } none m v [] ∧
            CreationEnvironment W.ρE v ⟨e, σ.flip⟩ [] none ∧
            x' = { xk with queue := rest, D := (n, ⟨e, σ⟩) :: xk.D } ∧
            o = W.createSteps (W.enc xk) (W.enc x') v e σ ρ m ∧ p = ⟨e, σ⟩) ∨
         (W.role.request m = some (.register n p) ∧ Λk.owned p ∧ p ∉ xk.reserved ∧
            entryOf n xk.D = none ∧ x' = { xk with queue := rest, D := (n, p) :: xk.D } ∧
            o = W.answerSteps (W.enc x') ρ m [])) := by
  obtain ⟨Λ', hf, he', he⟩ := hadd
  have hne : c.steps ≠ [] := fun h0 => by
    simp only [commitFinalView, h0, viewAfterSteps, Option.some.injEq] at hf
    subst hf; exact he he'
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hl⟩ := commit_shape hB hne
  obtain ⟨Λ'', rfl⟩ := commit_not_terminate hget hi ht (hw ▸ hl)
  have hΛ : Λ'' = Λ' := by
    have := localExecutionPath_viewAfterSteps hl.2
    simp only [commitFinalView] at hf
    rw [this] at hf; injection hf
  subst hΛ
  have hpr : Λ''.data = W.enc x' := final_data (hw ▸ hl)
  have hend : entryOf n (x' : RegistryState N E Msg).D = some p := by
    have h1 : W.get Λ''.data = some x' := by rw [hpr]; exact hget x'
    rw [← hint.entry _ _ n h1]; exact he'
  obtain ⟨-, -, hD, -, -, -⟩ := intake_facts hget hi
  have hstart : entryOf n (xk : RegistryState N E Msg).D ≠ some p := by
    rw [hD, ← hint.entry _ _ n hx0]; exact he
  refine ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, hw, ⟨Λ'', hl⟩, ?_⟩
  rcases ht with ⟨-, rfl⟩ | ⟨m, ρ, s, rest, hq, ht⟩
  · exact absurd hend hstart
  refine ⟨m, ρ, s, rest, hq, ?_⟩
  rcases ht with ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨n', k, v, e, σ, hreq, hn, hres, hprov, henv, rfl, ho⟩ | ⟨n', f, hreq, hown, hres, hn, rfl, ho⟩ |
      ⟨n', hreq, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩
  · exact absurd hend hstart
  · exact absurd hend hstart
  · by_cases hnn : n' = n
    · subst hnn
      rw [entryOf_cons_self] at hend
      injection hend with hend
      exact .inl ⟨k, v, e, σ, hreq, hn, hres, hprov, henv, rfl, ho, hend.symm⟩
    · rw [entryOf_cons_ne _ _ hnn] at hend; exact absurd hend hstart
  · by_cases hnn : n' = n
    · subst hnn
      rw [entryOf_cons_self] at hend
      injection hend with hend
      subst hend
      exact .inr ⟨hreq, hown, hres, hn, rfl, ho⟩
    · rw [entryOf_cons_ne _ _ hnn] at hend; exact absurd hend hstart
  · exact absurd (entryOf_unbind_of _ hend) hstart
  · exact absurd hend hstart
  · exact absurd hend hstart

/-! ## The queue invariant (local to the witness) -/

/-- Every queued job has a queue read in a commit before `k`. -/
def JobsRead (W : GenericRegistry N K E Msg) (h : List (CommittedExecution E C)) (k : Nat)
    (x : RegistryState N E Msg) : Prop :=
  ∀ j ∈ x.queue, ∃ o : StepOccurrence, o.1 < k ∧ W.isQueueRead h j o = true

/-- The jobs an intake of commit `k` queues have their queue reads in commit `k`. -/
theorem jobsRead_intake (hget : ∀ x, W.get (W.enc x) = some x) {h : List (CommittedExecution E C)}
    {k : Nat} {c : CommittedExecution E C} (hk : h[k]? = some c) {x : RegistryState N E Msg}
    (hx : W.get c.view.data = some x) {wi rest : List (LocalStep E C)} (hw : c.steps = wi ++ rest)
    {Λk : LocalView E C} {xk : RegistryState N E Msg} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake c.view x wi Λk xk evs) (hj : W.JobsRead h k x) : W.JobsRead h (k + 1) xk := by
  obtain ⟨-, -, -, -, -, hfacts⟩ := intake_facts hget hi
  obtain ⟨-, new, hnew, hjobs⟩ := hfacts hx
  intro j hm
  rw [hnew] at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨o, ho, hq⟩ := hj j hm
    exact ⟨o, Nat.lt_succ_of_lt ho, hq⟩
  · obtain ⟨i, u, Λr, y, hr, hv, hy, hn, hc, -⟩ := hjobs j hm
    have hlt : i < wi.length := (List.getElem?_eq_some_iff.1 hr).1
    have hlt' : i + 1 < wi.length := (List.getElem?_eq_some_iff.1 hc).1
    refine ⟨(k, i), Nat.lt_succ_self k, ?_⟩
    have h1 : stepAt h (k, i) = some (LocalStep.read j.2.1 u (MessageMultiset.single j.1)) := by
      simp only [stepAt, hk, Option.bind_some, hw]; rw [List.getElem?_append_left hlt]; exact hr
    have h2 : viewAt h (k, i) = some Λr := by
      simp only [viewAt, hk, Option.bind_some, hw]; rw [take_append_of_le (Nat.le_of_lt hlt)]; exact hv
    have h3 : stepAt h (k, i + 1) = some (LocalStep.compute (W.enc (y.enqueue j.1 j.2.1))) := by
      simp only [stepAt, hk, Option.bind_some, hw]; rw [List.getElem?_append_left hlt']; exact hc
    unfold isQueueRead
    rw [h1, h2, h3]
    dsimp only
    rw [hy, hget]
    dsimp only
    apply decide_eq_true
    refine ⟨rfl, hn, by simp [RegistryState.enqueue, hn], ?_⟩
    simp only [RegistryState.enqueue, List.getLast?_concat, hn]

/-- The invariant at the start of commit `k`: the decoded queue's jobs have queue reads
    before `k`, its sequence numbers form a chain from a watermark `wm`, and every earlier
    commit that adds an entry took a head job below `wm`. -/
def QueueInvariant (W : GenericRegistry N K E Msg) (h : List (CommittedExecution E C)) (k : Nat)
    (c : CommittedExecution E C) : Prop :=
  ∃ x, W.get c.view.data = some x ∧ W.JobsRead h k x ∧ ∃ wm, SequenceChain wm x.queue x.nextSeq ∧
    ∀ k1 < k, ∀ c1, h[k1]? = some c1 → (∃ n p, Registry.Adds W.role c1 n p) →
      ∃ j, W.headJob c1 = some j ∧ j.2.2 < wm

theorem queueInvariant (hget : ∀ x, W.get (W.enc x) = some x) (hint : W.InterpretsState) {d0 : C}
    {x00 : RegistryState N E Msg} (h0 : W.get d0 = some x00) (hQ0 : x00.queue = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    ∀ k c, h[k]? = some c → W.QueueInvariant h k c := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    refine ⟨x00, hd ▸ h0, fun j hm => by rw [hQ0] at hm; exact absurd hm List.not_mem_nil, 0, ?_,
      fun k1 hk1 => absurd hk1 (Nat.not_lt_zero _)⟩
    rw [hQ0]; exact Nat.zero_le _
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hj, wm, hch, hbd⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    have hBc := hB h[k] (List.getElem_mem hlt)
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      refine ⟨x, hp ▸ hx, fun j hm => ?_, wm, hch, fun k1 hk1 c1 hc1 hadd => ?_⟩
      · obtain ⟨o, ho, hq⟩ := hj j hm; exact ⟨o, Nat.lt_succ_of_lt ho, hq⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk1 with hk1 | rfl
        · exact hbd k1 hk1 c1 hc1 hadd
        · rw [hc] at hc1; injection hc1 with hc1; subst hc1
          obtain ⟨n, p, Λ', hf, he', he⟩ := hadd
          simp only [commitFinalView, hne, viewAfterSteps, Option.some.injEq] at hf
          subst hf; exact absurd he' he
    · obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := commit_shape hBc hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      obtain ⟨Λ', rfl⟩ := commit_not_terminate hget hi ht (hw ▸ hlx)
      have hv : commitFinalView h[k] = some Λ' := by
        simp only [commitFinalView]; exact localExecutionPath_viewAfterSteps hlx.2
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      have hpr : Λ'.data = W.enc x' := final_data (hw ▸ hlx)
      have hx' : W.get c'.view.data = some x' := by rw [← hp, hpr]; exact hget x'
      have hjk := jobsRead_intake hget hc hx (by rw [hw, List.append_assoc]) hi hj
      obtain ⟨-, -, hD, -, hchk, -⟩ := intake_facts hget hi
      have hchk := hchk wm hch
      rcases ht with ⟨-, rfl⟩ | ⟨m, ρ, s, rest, hq, hT⟩
      · -- no transition: nothing is added in this commit
        refine ⟨x', hx', hjk, wm, hchk, fun k1 hk1 c1 hc1 hadd => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk1 with hk1 | rfl
        · exact hbd k1 hk1 c1 hc1 hadd
        · rw [hc] at hc1; injection hc1 with hc1; subst hc1
          obtain ⟨n, p, Λ'', hf, he', he⟩ := hadd
          rw [hv] at hf; injection hf with hf; subst hf
          apply absurd _ he
          rw [hint.entry _ _ n (hpr ▸ hget _) ] at he'
          rw [hint.entry _ _ n hx, ← hD]; exact he'
      · -- a transition takes the head job `(m, ρ, s)`
        have hhead : W.headJob h[k] = some (m, ρ, s) :=
          headJob_of_transition hget hx hi (by rw [hw, List.append_assoc]) hq
        rw [hq] at hchk
        obtain ⟨hws, hchr⟩ := hchk
        have hx'Q : x'.queue = rest ∧ x'.nextSeq = xk.nextSeq := by
          rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ |
              ⟨_, _, _, _, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, rfl, -⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ <;>
            exact ⟨rfl, rfl⟩
        refine ⟨x', hx', fun j hm => hjk j (by rw [hq, ← hx'Q.1]; exact List.mem_cons_of_mem _ hm),
          s + 1, by rw [hx'Q.1, hx'Q.2]; exact hchr, fun k1 hk1 c1 hc1 hadd => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk1 with hk1 | rfl
        · obtain ⟨j, hj1, hj2⟩ := hbd k1 hk1 c1 hc1 hadd
          exact ⟨j, hj1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hj2 hws)⟩
        · rw [hc] at hc1; injection hc1 with hc1; subst hc1
          exact ⟨(m, ρ, s), hhead, Nat.lt_succ_self s⟩

/-! ## The addition assignment -/

/-- One step occurrence is the queue read of at most one job. -/
theorem isQueueRead_unique {h : List (CommittedExecution E C)} {j1 j2 : RegistryJob E Msg}
    {o : StepOccurrence} (h1 : W.isQueueRead h j1 o = true) (h2 : W.isQueueRead h j2 o = true) :
    j1 = j2 := by
  unfold isQueueRead at h1 h2
  revert h1 h2
  cases stepAt h o with
  | none => intro h1; cases h1
  | some st =>
  cases st with
  | read p u v =>
    cases viewAt h o with
    | none => intro h1; cases h1
    | some Λr =>
    cases stepAt h (o.1, o.2 + 1) with
    | none => intro h1; cases h1
    | some st1 =>
    cases st1 with
    | compute d1 =>
      dsimp only
      cases W.get Λr.data with
      | none => intro h1; cases h1
      | some y =>
      cases W.get d1 with
      | none => intro h1; cases h1
      | some y1 =>
      intro h1 h2
      obtain ⟨-, -, -, l1⟩ := of_decide_eq_true h1
      obtain ⟨-, -, -, l2⟩ := of_decide_eq_true h2
      rw [l1] at l2; injection l2
    | _ => intro h1; cases h1
  | _ => intro h1; cases h1

/-- A commit adds entries of one name at most. -/
theorem adds_unique_name (hget : ∀ x, W.get (W.enc x) = some x) (hint : W.InterpretsState)
    {c : CommittedExecution E C} (hB : (W.program I τ).Translation c.view c.steps) {n n' : N} {p p' : Endpoint E}
    (ha : Registry.Adds W.role c n p) (ha' : Registry.Adds W.role c n' p') : n = n' := by
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, hw, ⟨Λ', hl⟩, m, ρ, s, rest, -, hcase⟩ :=
    adds_shape hget hint hB ha
  have hxD : x'.D = (n, p) :: (xk : RegistryState N E Msg).D := by
    rcases hcase with ⟨_, _, e, σ, _, _, _, _, _, rfl, -, rfl⟩ | ⟨_, _, _, _, rfl, -⟩ <;> rfl
  obtain ⟨Λ'', hf, he', he⟩ := ha'
  have hv : commitFinalView c = some Λ' := by simp only [commitFinalView]; exact localExecutionPath_viewAfterSteps hl.2
  rw [hv] at hf; injection hf with hf; subst hf
  have hpr : Λ'.data = W.enc x' := final_data (hw ▸ hl)
  obtain ⟨-, -, hD, -, -, -⟩ := intake_facts hget hi
  by_cases hnn : n = n'
  · exact hnn
  exfalso
  apply he
  have h1 : W.get Λ'.data = some x' := by rw [hpr]; exact hget x'
  rw [hint.entry _ _ n' h1, hxD, entryOf_cons_ne _ _ hnn] at he'
  rw [hint.entry _ _ n' hx0, ← hD]; exact he'

/-- The index of the first spawn of a local execution. -/
def firstSpawn : List (LocalStep E C) → Nat
  | [] => 0
  | .spawn .. :: _ => 0
  | _ :: w => firstSpawn w + 1

theorem firstSpawn_append : ∀ (wi : List (LocalStep E C)) (rest : List (LocalStep E C)),
    (∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d) →
    firstSpawn (wi ++ rest) = wi.length + firstSpawn rest
  | [], _, _ => by simp
  | s :: wi, rest, h => by
    rcases h s List.mem_cons_self with ⟨p, u, v, rfl⟩ | ⟨d, rfl⟩ <;>
    · simp only [List.cons_append, firstSpawn, List.length_cons]
      rw [firstSpawn_append wi rest (fun s hs => h s (List.mem_cons_of_mem _ hs))]
      omega

/-- The test of the scan: a queue read of job `j` no later than commit `k`. -/
def isQueueReadUpTo (W : GenericRegistry N K E Msg) (h : List (CommittedExecution E C)) (k : Nat)
    (j : RegistryJob E Msg) (o : StepOccurrence) : Bool :=
  decide (o.1 ≤ k) && W.isQueueRead h j o

/-- The request occurrence assigned to an addition in commit `k`: the queue read of the head
    job that commit takes, found by a scan of the history. -/
def assignedRequest [Inhabited Msg] (W : GenericRegistry N K E Msg) (h : List (CommittedExecution E C))
    (k : Nat) (_ : N) : MessageOccurrence Msg :=
  match h[k]?.bind W.headJob with
  | some j =>
    match findFirst (W.isQueueReadUpTo h k j) (stepOccurrencesFrom 0 h) with
    | some o => ⟨o, j.1, 0⟩
    | none => ⟨(0, 0), j.1, 0⟩
  | none => ⟨(0, 0), default, 0⟩

/-- The spawn index assigned to an addition in commit `k`. -/
def assignedSpawnIndex (h : List (CommittedExecution E C)) (k : Nat) (_ : N) : Nat :=
  match h[k]? with
  | some c => firstSpawn c.steps
  | none => 0

/-- The request occurrence of an addition: the queue read of the commit's head job, no later
    than the commit. -/
theorem assignedRequest_spec [Inhabited Msg] (hget : ∀ x, W.get (W.enc x) = some x) (hint : W.InterpretsState)
    {h : List (CommittedExecution E C)} (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)
    {k : Nat} {c : CommittedExecution E C} (hk : h[k]? = some c) (hinv : W.QueueInvariant h k c)
    {n : N} {p : Endpoint E} (hadd : Registry.Adds W.role c n p) :
    ∃ o j, W.headJob c = some j ∧ W.assignedRequest h k n = ⟨o, j.1, 0⟩ ∧ W.isQueueRead h j o = true ∧
      o.1 ≤ k := by
  obtain ⟨x, hx, hj, -⟩ := hinv
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, hw, -, m, ρ, s, rest, hq, -⟩ :=
    adds_shape hget hint (hB c (List.mem_of_getElem? hk)) hadd
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  have hjk := jobsRead_intake hget hk hx (by rw [hw, List.append_assoc]) hi hj
  have hhead : W.headJob c = some (m, ρ, s) :=
    headJob_of_transition hget hx hi (by rw [hw, List.append_assoc]) hq
  obtain ⟨o1, ho1, hq1⟩ := hjk (m, ρ, s) (by rw [hq]; exact List.mem_cons_self)
  -- the queue read is an occurrence of the history
  obtain ⟨⟨u, v, hs, -⟩, -⟩ := isQueueRead_sound hget hB hq1
  have hmem : o1 ∈ stepOccurrencesFrom 0 h := by
    cases hk1 : h[o1.1]? with
    | none => simp [stepAt, hk1] at hs
    | some c1 =>
      have : c1.steps[o1.2]? = some (LocalStep.read ρ u v) := by simpa [stepAt, hk1] using hs
      have := mem_stepOccurrencesFrom 0 h o1.1 o1.2 c1 hk1 (List.getElem?_eq_some_iff.1 this).1
      rw [Nat.zero_add] at this; exact this
  have ht : W.isQueueReadUpTo h k (m, ρ, s) o1 = true := by
    simp only [isQueueReadUpTo, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Nat.le_of_lt_succ ho1, hq1⟩
  obtain ⟨o2, ho2⟩ := findFirst_exists hmem ht
  have ht2 := findFirst_some ho2
  simp only [isQueueReadUpTo, Bool.and_eq_true, decide_eq_true_eq] at ht2
  refine ⟨o2, (m, ρ, s), hhead, ?_, ht2.2, ht2.1⟩
  unfold assignedRequest
  rw [hk, Option.bind_some, hhead]
  dsimp only
  rw [ho2]

/-- The Create fragment has the provisioning effect of the provider contract with no access grant and no
    handover: the spawn at `n₀ + 1`, and the child holding exactly its spawn end's dual. -/
theorem create_effect {Λ Λk : LocalView E C} {wi : List (LocalStep E C)} {xk : RegistryState N E Msg}
    {d' d'' v : C} {e : E} {σ : Sign} {ρ : Endpoint E} {m : Msg}
    (hwi : viewAfterSteps Λ wi = some Λk)
    (hprov : W.role.provider.prov { Λk with data := W.enc xk + v } none m v [])
    (henv : CreationEnvironment W.ρE v ⟨e, σ.flip⟩ [] none) :
    Provider.ProvisioningEffectAt (CreationEnvironment W.ρE) W.role.provider m none [] Λ
      (wi ++ W.createSteps (W.enc xk) d' v e σ ρ m ++ [LocalStep.compute d'']) [wi.length + 1]
      (wi.length + 1) ⟨e, σ⟩ := by
  refine ⟨v, [], none, ?_, ?_, fun _ h => absurd h List.not_mem_nil, rfl, henv, ?_, ?_⟩
  · rw [getElem?_mid _ _ _ (by simp [createSteps, answerSteps])]; rfl
  · refine ⟨{ Λk with data := W.enc xk + v }, ?_, hprov⟩
    rw [take_mid _ _ _ (by simp [createSteps, answerSteps]), viewAfterSteps_append, hwi]
    rfl
  · intro j
    constructor
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact absurd h List.not_mem_nil
    · rintro (h | ⟨a, ha, -⟩ | ⟨hd, hh, -⟩)
      · rw [h]; exact List.mem_cons_self
      · exact absurd ha List.not_mem_nil
      · cases hh
  · intro r
    have n2 : wi.length + 1 + 1 ≠ wi.length + 1 := Nat.succ_ne_self _
    have n3 : wi.length + 1 + 1 + 1 ≠ wi.length + 1 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 1))
    have n4 : wi.length + 1 + 1 + 1 + 1 ≠ wi.length + 1 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 2))
    have hc : Provider.childHeld ⟨e, σ⟩ (wi.length + 1)
        (wi ++ W.createSteps (W.enc xk) d' v e σ ρ m ++ [LocalStep.compute d'']) = [(⟨e, σ⟩ : Endpoint E).dual] := by
      unfold Provider.childHeld
      rw [List.append_assoc, childFold_append,
        childFold_before _ _ 0 wi (by rw [Nat.zero_add]; exact Nat.le_succ _), Nat.zero_add]
      simp only [createSteps, answerSteps, List.cons_append, List.nil_append, Provider.childFold,
        Provider.childStep, n2, n3, n4, ↓reduceIte]
    rw [hc]
    constructor
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact absurd h List.not_mem_nil
    · rintro (h | ⟨a, ha, -⟩ | ⟨hd, hh, -⟩)
      · rw [h]; exact List.mem_cons_self
      · exact absurd ha List.not_mem_nil
      · cases hh

theorem answerSteps_owned {Λk Λ'' : LocalView E C} {d' d'' : C} {ρ : Endpoint E} {m : Msg} {Ns : List (Endpoint E)}
    (h : viewAfterSteps Λk (W.answerSteps d' ρ m Ns ++ [LocalStep.compute d'']) = some Λ'') : Λ''.owned = Λk.owned := by
  simp only [answerSteps, List.cons_append, List.nil_append, viewAfterSteps, applyLocalStep, Option.bind_some,
    Option.some.injEq] at h
  subst h; rfl

/-- Commits that add take head jobs above the watermark of the invariant. -/
theorem head_above (hget : ∀ x, W.get (W.enc x) = some x) (hint : W.InterpretsState)
    {h : List (CommittedExecution E C)} {k : Nat} {c : CommittedExecution E C}
    (hB : (W.program I τ).Translation c.view c.steps) (hinv : W.QueueInvariant h k c) {n : N} {p : Endpoint E}
    (hadd : Registry.Adds W.role c n p) :
    ∃ wm, (∀ k1 < k, ∀ c1, h[k1]? = some c1 → (∃ n p, Registry.Adds W.role c1 n p) →
      ∃ j, W.headJob c1 = some j ∧ j.2.2 < wm) ∧ ∃ j, W.headJob c = some j ∧ wm ≤ j.2.2 := by
  obtain ⟨x, hx, -, wm, hch, hbd⟩ := hinv
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, hw, -, m, ρ, s, rest, hq, -⟩ :=
    adds_shape hget hint hB hadd
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  obtain ⟨-, -, -, -, hchk, -⟩ := intake_facts hget hi
  have hchk := hchk wm hch
  rw [hq] at hchk
  exact ⟨wm, hbd, (m, ρ, s), headJob_of_transition hget hx hi (by rw [hw, List.append_assoc]) hq, hchk.1⟩

/-- The registry contract (2) for the registry witness: the additions of a linked history from an empty queue
    have an assignment of accepted requests, injective, with disjoint Create effects. -/
theorem addition_assignment [Inhabited Msg] (hget : ∀ x, W.get (W.enc x) = some x)
    (hint : W.InterpretsState) {d0 : C} {x00 : RegistryState N E Msg} (h0 : W.get d0 = some x00)
    (hQ0 : x00.queue = []) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    Nonempty (Registry.AdditionAssignment W.role W.ρE h) := by
  have hinv := queueInvariant hget hint h0 hQ0 hl hB
  refine ⟨{ request := W.assignedRequest h, spawnIndex := assignedSpawnIndex h,
            effect := fun k n => [assignedSpawnIndex h k n], grounded := ?_, injective := ?_, disjoint := ?_ }⟩
  · intro k c n p hk hadd
    have hBc := hB c (List.mem_of_getElem? hk)
    obtain ⟨o1, j, hhead, hreq, hqr, hle⟩ := assignedRequest_spec hget hint hB hk (hinv k c hk) hadd
    obtain ⟨⟨u, v, hs, hcnt⟩, Λ, hv, hacc⟩ := isQueueRead_sound hget hB hqr
    obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, hw, ⟨Λ', hl'⟩, m, ρ, s, rest, hq, hcase⟩ :=
      adds_shape hget hint hBc hadd
    have hhead' : W.headJob c = some (m, ρ, s) :=
      headJob_of_transition hget hx0 hi (by rw [hw, List.append_assoc]) hq
    rw [hhead] at hhead'; injection hhead' with hj; subst hj
    obtain ⟨hwi, honly, -, hres, -, -⟩ := intake_facts hget hi
    rw [hreq]
    have hrn : W.role.request m ≠ none := by
      rcases hcase with ⟨_, _, _, _, hreqm, _⟩ | ⟨hreqm, _⟩ <;> rw [hreqm] <;> intro h <;> cases h
    have hallow : W.role.allow Λ ρ m := by
      rcases hacc with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hrn
    refine ⟨ρ, ⟨u, v, hs, hcnt⟩, hle, ⟨Λ, hv, hallow⟩, ?_⟩
    obtain ⟨Λa, hfa, hea, hsa⟩ := hadd
    rcases hcase with ⟨κ, w, e, σ, hreqm, -, -, hprov, henv, hx', ho, rfl⟩ |
        ⟨hreqm, hown, hnres, -, hx', ho⟩
    · refine .inl ⟨κ, hreqm, ?_, Λa, hfa, hea, hsa⟩
      have hsp : assignedSpawnIndex h k n = wi.length + 1 := by
        simp only [assignedSpawnIndex, hk, hw, List.append_assoc]
        rw [firstSpawn_append wi _ honly]
        simp [ho, createSteps, firstSpawn]
      rw [hsp, hw, ho]
      exact create_effect hwi hprov henv
    · refine .inr ⟨hreqm, Λa, hfa, ?_, ?_⟩
      · have hf : viewAfterSteps Λk (o ++ [LocalStep.compute (W.enc x')]) = some Λa := by
          simp only [commitFinalView, hw, List.append_assoc] at hfa
          rw [viewAfterSteps_append, hwi] at hfa; exact hfa
        rw [ho] at hf
        rw [answerSteps_owned hf]; exact hown
      · have hpr : Λa.data = W.enc x' := by
          have := localExecutionPath_viewAfterSteps hl'.2
          simp only [commitFinalView] at hfa
          rw [this] at hfa; injection hfa with hfa; subst hfa
          exact final_data (hw ▸ hl')
        have h1 : W.get Λa.data = some x' := by rw [hpr]; exact hget x'
        rw [hint.reserved _ _ p h1, hx']
        exact hnres
  · intro k k' c c' n n' p p' hk hk' ha ha' hne heq
    by_cases hkk : k = k'
    · subst hkk
      rw [hk] at hk'; injection hk' with hk'; subst hk'
      exact hne (by rw [adds_unique_name hget hint (hB c (List.mem_of_getElem? hk)) ha ha'])
    · obtain ⟨o1, j1, hh1, hr1, hq1, -⟩ := assignedRequest_spec hget hint hB hk (hinv k c hk) ha
      obtain ⟨o2, j2, hh2, hr2, hq2, -⟩ := assignedRequest_spec hget hint hB hk' (hinv k' c' hk') ha'
      rw [hr1, hr2] at heq
      injection heq with ho
      subst ho
      have hj := isQueueRead_unique hq1 hq2
      subst hj
      rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
      · obtain ⟨wm, hbd, j, hj, hge⟩ :=
          head_above hget hint (hB c' (List.mem_of_getElem? hk')) (hinv k' c' hk') ha'
        obtain ⟨j', hj', hlt'⟩ := hbd k hlt c hk ⟨n, p, ha⟩
        rw [hh2] at hj; injection hj with hj; subst hj
        rw [hh1] at hj'; injection hj' with hj'; subst hj'
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt' hge)
      · obtain ⟨wm, hbd, j, hj, hge⟩ :=
          head_above hget hint (hB c (List.mem_of_getElem? hk)) (hinv k c hk) ha
        obtain ⟨j', hj', hlt'⟩ := hbd k' hlt c' hk' ⟨n', p', ha'⟩
        rw [hh1] at hj; injection hj with hj; subst hj
        rw [hh2] at hj'; injection hj' with hj'; subst hj'
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt' hge)
  · intro k c n n' p p' hk ha ha' hne
    exact absurd (adds_unique_name hget hint (hB c (List.mem_of_getElem? hk)) ha ha') hne

/-! ## Consistency -/

theorem viewAfterSteps_owned_of_readCompute :
    ∀ (w : List (LocalStep E C)) {Λ Λ2 : LocalView E C},
      (∀ s ∈ w, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d) →
      viewAfterSteps Λ w = some Λ2 → Λ2.owned = Λ.owned
  | [], _, _, _, h => by cases h; rfl
  | s :: w, Λ, Λ2, hrc, h => by
    rcases hrc s List.mem_cons_self with ⟨p, u, v, rfl⟩ | ⟨d, rfl⟩
    · have := viewAfterSteps_owned_of_readCompute w (fun s hs => hrc s (List.mem_cons_of_mem _ hs)) h
      exact this
    · have := viewAfterSteps_owned_of_readCompute w (fun s hs => hrc s (List.mem_cons_of_mem _ hs)) h
      exact this

/-- The provider part's provisioning fragment keeps every endpoint owned before it: it
    transfers only endpoints it allocates. -/
theorem providerPart_steps_keep_owned {ℓ : C → C → Prop} {Λk Λ' : LocalView E C} {d d' v c : C} {e : E} {σ : Sign}
    {gs : List (Endpoint E × E × Sign)} {f : E} {τ' : Sign} {ρ : Endpoint E} {m : Msg}
    (hp : LocalExecutionPath ℓ Λk (W.providerPart.provisioningSteps d d' v e σ gs f τ' ρ m ++ [LocalStep.compute c]) (some Λ')) :
    ∀ r, Λk.owned r → Λ'.owned r := by
  simp only [GenericProvider.provisioningSteps, List.cons_append, List.append_assoc, LocalExecutionPath, applyLocalStep,
    LegalLocalStep] at hp
  obtain ⟨-, -, hp⟩ := hp
  obtain ⟨Λ3, hp3, -, hown3⟩ := grantSteps_keep_owned _ gs hp
  simp only [GenericProvider.handoverSteps, List.cons_append, List.nil_append, LocalExecutionPath, applyLocalStep, LegalLocalStep,
    Option.some.injEq] at hp3
  obtain ⟨⟨-, hfresh⟩, -, -, -, -, rfl⟩ := hp3
  intro r hr
  have h3 := (hown3 r (.inl hr)).1
  refine ⟨.inl (.inl h3), .inl fun he => hfresh ⟨r.sign, ?_⟩⟩
  subst he; exact h3

/-- What a transition's fragment does to ownership, the reserved list and the table: it keeps
    every endpoint owned, keeps `Res`, and every entry afterwards is an old entry or an
    endpoint owned at the end and not reserved. -/
theorem transition_keeps_owned {ℓ : C → C → Prop} {Λk Λ' : LocalView E C} {xk x' : RegistryState N E Msg}
    {o : List (LocalStep E C)} {d : C} (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x')
    (hp : LocalExecutionPath ℓ Λk (o ++ [LocalStep.compute d]) (some Λ')) :
    (∀ r, Λk.owned r → Λ'.owned r) ∧ x'.reserved = xk.reserved ∧
      ∀ n p, entryOf n x'.D = some p → entryOf n xk.D = some p ∨ (Λ'.owned p ∧ p ∉ xk.reserved) := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨m, ρ, s, rest, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨n0, k, v, e, σ, -, -, hres, -, -, rfl, rfl⟩ | ⟨n0, f, -, hown, hres, -, rfl, rfl⟩ |
      ⟨n0, -, rfl, rfl⟩ | ⟨n0, q, f, σ, -, -, -, -, rfl, rfl⟩ |
      ⟨v, e, σ, gs, f, τ', -, -, -, -, -, -, rfl, rfl⟩⟩
  · simp only [List.nil_append, LocalExecutionPath, applyLocalStep, Option.some.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact ⟨fun _ h => h, rfl, fun _ _ h => .inl h⟩
  · simp only [List.nil_append, LocalExecutionPath, applyLocalStep, Option.some.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact ⟨fun _ h => h, rfl, fun _ _ h => .inl h⟩
  · simp only [refusalSteps, List.cons_append, List.nil_append, LocalExecutionPath, applyLocalStep,
      Option.some.injEq] at hp
    obtain ⟨-, -, -, rfl⟩ := hp
    exact ⟨fun _ h => h, rfl, fun _ _ h => .inl h⟩
  · simp only [createSteps, answerSteps, List.cons_append, List.nil_append, LocalExecutionPath, applyLocalStep,
      Option.some.injEq] at hp
    obtain ⟨-, -, -, -, -, rfl⟩ := hp
    refine ⟨fun _ h => .inl h, rfl, fun n p hl => ?_⟩
    by_cases hn : n0 = n
    · subst hn; rw [entryOf_cons_self] at hl; injection hl with hl; subst hl
      exact .inr ⟨.inr rfl, hres⟩
    · rw [entryOf_cons_ne _ _ hn] at hl; exact .inl hl
  · simp only [answerSteps, List.cons_append, List.nil_append, LocalExecutionPath, applyLocalStep,
      Option.some.injEq] at hp
    obtain ⟨-, -, -, rfl⟩ := hp
    refine ⟨fun _ h => h, rfl, fun n p hl => ?_⟩
    by_cases hn : n0 = n
    · subst hn; rw [entryOf_cons_self] at hl; injection hl with hl; subst hl
      exact .inr ⟨hown, hres⟩
    · rw [entryOf_cons_ne _ _ hn] at hl; exact .inl hl
  · simp only [answerSteps, List.cons_append, List.nil_append, LocalExecutionPath, applyLocalStep,
      Option.some.injEq] at hp
    obtain ⟨-, -, -, rfl⟩ := hp
    exact ⟨fun _ h => h, rfl, fun _ _ hl => .inl (entryOf_unbind_of _ hl)⟩
  · simp only [lookupSteps, answerSteps, List.cons_append, List.nil_append, LocalExecutionPath, applyLocalStep, LegalLocalStep,
      Option.some.injEq] at hp
    obtain ⟨⟨-, hfresh⟩, -, -, -, -, rfl⟩ := hp
    refine ⟨fun r hr => ⟨.inl (.inl hr), .inl fun he => hfresh ⟨r.sign, ?_⟩⟩, rfl,
      fun _ _ h => .inl h⟩
    subst he; exact hr
  · exact ⟨W.providerPart_steps_keep_owned hp, rfl, fun _ _ h => .inl h⟩

/-- The registry contract (1) for the registry witness: every commit is consistent. -/
theorem consistent (hget : ∀ x, W.get (W.enc x) = some x) (hint : W.InterpretsState) {ℓ : C → C → Prop}
    {c : CommittedExecution E C} (hB : (W.program I τ).Translation c.view c.steps) :
    Registry.Consistent W.role ℓ c.view c.steps := by
  intro Λ' hl
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, -⟩ := commit_shape hB hl.1
  obtain ⟨hwi, honly, hD, hres, -, -⟩ := intake_facts hget hi
  rw [hw, List.append_assoc] at hl
  have hp := localExecutionPath_suffix hl.2 hwi
  obtain ⟨hkeep, hres', hnew⟩ := transition_keeps_owned ht hp
  have hown := viewAfterSteps_owned_of_readCompute wi honly hwi
  have hpr : Λ'.data = W.enc x' := by
    rw [CEM.localExecution_data hl, ← List.append_assoc, lpriv_append_compute]
  have h1 : W.get Λ'.data = some x' := by rw [hpr]; exact hget x'
  refine ⟨fun hall p hp' => ?_, fun hun n p he hr => ?_⟩
  · rcases hp' with ⟨n, he⟩ | hr
    · rw [hint.entry _ _ n h1] at he
      rcases hnew n p he with he | ⟨ho, -⟩
      · apply hkeep; rw [hown]; apply hall
        exact .inl ⟨n, by rw [hint.entry _ _ n hx0, ← hD]; exact he⟩
      · exact ho
    · rw [hint.reserved _ _ p h1, hres', hres] at hr
      apply hkeep; rw [hown]; apply hall
      exact .inr ((hint.reserved _ _ p hx0).2 hr)
  · rw [hint.entry _ _ n h1] at he
    rw [hint.reserved _ _ p h1, hres', hres] at hr
    rcases hnew n p he with he | ⟨-, hnr⟩
    · exact hun n p (by rw [hint.entry _ _ n hx0, ← hD]; exact he) ((hint.reserved _ _ p hx0).2 hr)
    · exact hnr (hres ▸ hr)

/-! ## Conformance to contract R -/

/-- The answer messages of the witness are the protocol's answers: `ok N` and `refused`. -/
structure ProtocolAnswers (W : GenericRegistry N K E Msg) : Prop where
  ok : ∀ m Ns, W.π.ans (W.okMsg m Ns) = some (m, .ok Ns)
  refused : ∀ m, W.π.ans (W.refusalMsg m) = some (m, .refused)

/-- Policy-conforming answers for the registry witness: every ok-answer to one of its requests is grounded
    in an accepted read of that request and in the effect of the registry contract in its own commit, judged
    on the committed table. -/
theorem answers_grounded (hans : W.ProtocolAnswers) (hget : ∀ x, W.get (W.enc x) = some x)
    (hint : W.InterpretsState) {d0 : C} {x00 : RegistryState N E Msg} (h0 : W.get d0 = some x00)
    (hQ0 : x00.queue = []) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    AnswersGrounded W.π (fun v => W.role.request v ≠ none ∨ W.role.provider.isRequest v)
      (Registry.Acceptance W.role) (Registry.Result W.role W.ρE) h := by
  intro mo cb m Ns ⟨⟨d, v, hst, hcnt⟩, hans'⟩ _
  cases hk : h[mo.step.1]? with
  | none => simp [stepAt, hk] at hst
  | some c =>
  have hs : c.steps[mo.step.2]? = some (LocalStep.write cb d v) := by simpa [stepAt, hk] using hst
  have hBc := hB c (List.mem_of_getElem? hk)
  obtain ⟨x, hx, hj, -⟩ := queueInvariant hget hint h0 hQ0 hl hB mo.step.1 c hk
  have hne : c.steps ≠ [] := fun he => by rw [he] at hs; simp at hs
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := commit_shape hBc hne
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  obtain ⟨Λ', rfl⟩ := commit_not_terminate hget hi ht (hw ▸ hlx)
  have hfin : Registry.finalView c.view c.steps = some Λ' := localExecutionPath_viewAfterSteps hlx.2
  have hpr : Λ'.data = W.enc x' := final_data (hw ▸ hlx)
  have h1 : W.get Λ'.data = some x' := by rw [hpr]; exact hget x'
  obtain ⟨hwi, honly, hD, hres, -, -⟩ := intake_facts hget hi
  have hjk := jobsRead_intake hget hk hx (by rw [hw, List.append_assoc]) hi hj
  have hfk : viewAfterSteps Λk (o ++ [LocalStep.compute (W.enc x')]) = some Λ' := by
    have := hfin
    simp only [Registry.finalView, hw, List.append_assoc] at this
    rw [viewAfterSteps_append, hwi] at this; exact this
  have hmem : LocalStep.write cb d v ∈ c.steps := List.mem_of_getElem? hs
  rw [hw] at hmem
  replace hmem : LocalStep.write cb d v ∈ o := by
    rcases List.mem_append.1 hmem with hmem | hmem
    · rcases List.mem_append.1 hmem with hmem | hmem
      · rcases honly _ hmem with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
      · exact hmem
    · simp at hmem
  rcases ht with ⟨rfl, -⟩ | ⟨m0, ρ, s, rest, hq, hT⟩
  · cases hmem
  -- the head job's accepted read
  obtain ⟨o1, ho1, hq1⟩ := hjk (m0, ρ, s) (by rw [hq]; exact List.mem_cons_self)
  obtain ⟨hread, Λr, hv, hacc⟩ := isQueueRead_sound hget hB hq1
  have hle : o1.1 ≤ mo.step.1 := Nat.le_of_lt_succ ho1
  -- an ok-answer of a fragment is the answer to the head job
  have okAns : ∀ Ns0, v = MessageMultiset.single (W.okMsg m0 Ns0) → m = m0 ∧ Ns = Ns0 := by
    intro Ns0 hv0
    rw [hv0] at hcnt
    rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt), hans.ok] at hans'
    injection hans' with hans'
    injection hans' with hm hN
    injection hN with hN
    exact ⟨hm.symm, hN.symm⟩
  have start : ∀ n, W.role.entry c.view.data n = entryOf n xk.D := fun n => by
    rw [hint.entry _ _ n hx, hD]
  have stop : ∀ n, W.role.entry Λ'.data n = entryOf n x'.D := fun n => hint.entry _ _ n h1
  rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨n, κ, w, e, σ, hreqm, hn, -, hprov, henv, hx', rfl⟩ |
      ⟨n, f, hreqm, hown, hnres, hn, hx', rfl⟩ | ⟨n, hreqm, hx', rfl⟩ |
      ⟨n, q, f, σ, hreqm, hq', -, -, hx', rfl⟩ |
      ⟨v', e, σ, gs, f, τ', hrn, hisr, hown, hG, hprov, henv, hx', rfl⟩
  · cases hmem
  · simp only [refusalSteps, List.mem_cons, LocalStep.write.injEq, List.mem_nil_iff, or_false,
      reduceCtorEq, false_or] at hmem
    obtain ⟨-, -, rfl⟩ := hmem
    rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt), hans.refused] at hans'
    cases hans'
  · simp only [createSteps, answerSteps, List.mem_cons, LocalStep.write.injEq, List.mem_nil_iff, or_false,
      reduceCtorEq, false_or] at hmem
    obtain ⟨rfl, -, hv0⟩ := hmem
    obtain ⟨rfl, rfl⟩ := okAns [] hv0
    refine ⟨⟨o1, m, 0⟩, hread, rfl, hle, ⟨Λr, hv, hacc⟩, mo.step.1, c,
      [wi.length + 1], hle, Nat.le_refl _, hk, .inr (.inl ⟨n, κ, wi.length + 1, ⟨e, σ⟩, hreqm, rfl,
        ?_, Λ', hfin, ?_, ?_⟩)⟩
    · rw [hw]; exact create_effect hwi hprov henv
    · rw [stop, hx']; exact entryOf_cons_self _ _ _
    · rw [start, hn]; intro h; cases h
  · simp only [answerSteps, List.mem_cons, LocalStep.write.injEq, List.mem_nil_iff, or_false,
      reduceCtorEq, false_or] at hmem
    obtain ⟨rfl, -, hv0⟩ := hmem
    obtain ⟨rfl, rfl⟩ := okAns [] hv0
    refine ⟨⟨o1, m, 0⟩, hread, rfl, hle, ⟨Λr, hv, hacc⟩, mo.step.1, c,
      [], hle, Nat.le_refl _, hk, .inr (.inr (.inl ⟨rfl, n, f, hreqm, rfl, Λ', hfin, ?_, ?_, ?_, ?_⟩))⟩
    · rw [stop, hx']; exact entryOf_cons_self _ _ _
    · rw [answerSteps_owned hfk]; exact hown
    · rw [hint.reserved _ _ f h1, hx']; exact hnres
    · rw [start, hn]; intro h; cases h
  · simp only [answerSteps, List.mem_cons, LocalStep.write.injEq, List.mem_nil_iff, or_false,
      reduceCtorEq, false_or] at hmem
    obtain ⟨rfl, -, hv0⟩ := hmem
    obtain ⟨rfl, rfl⟩ := okAns [] hv0
    refine ⟨⟨o1, m, 0⟩, hread, rfl, hle, ⟨Λr, hv, hacc⟩, mo.step.1, c,
      [], hle, Nat.le_refl _, hk, .inr (.inr (.inr (.inl ⟨rfl, n, hreqm, rfl, Λ', hfin, ?_⟩)))⟩
    rw [stop, hx']; exact entryOf_unbind_self _ _
  · simp only [lookupSteps, answerSteps, List.mem_cons, LocalStep.write.injEq, List.mem_nil_iff, or_false,
      reduceCtorEq, false_or] at hmem
    obtain ⟨rfl, -, hv0⟩ := hmem
    obtain ⟨rfl, rfl⟩ := okAns [⟨f, σ⟩] hv0
    refine ⟨⟨o1, m, 0⟩, hread, rfl, hle, ⟨Λr, hv, hacc⟩, mo.step.1, c,
      [wi.length + 0, wi.length + 1], hle, Nat.le_refl _, hk,
      .inl ⟨n, hreqm, wi.length + 0, wi.length + 1, q, f, σ, ?_, .inl (by rw [start]; exact hq'),
        ?_, rfl, fun j => ?_⟩⟩
    · rw [hw, getElem?_mid _ _ _ (by simp [lookupSteps, answerSteps])]; rfl
    · rw [hw, getElem?_mid _ _ _ (by simp [lookupSteps, answerSteps])]; rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
  · -- ordinary provisioning by the provider part: `ProvisioningResult`, through the Generic
    -- Provider witness's fragment and its effect
    have hmem' : LocalStep.write cb d v =
        (LocalStep.write ρ (W.enc x') (MessageMultiset.single (W.okMsg m0 [⟨f, τ'⟩])) : LocalStep E C) := by
      rcases mem_providerPart_provisioningSteps hmem with h1 | h1 | ⟨_, _, _, h1⟩ | ⟨_, _, h1⟩ | h1 | h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · exact h1
    injection hmem' with hcb _ hv0
    subst hcb
    obtain ⟨rfl, rfl⟩ := okAns [⟨f, τ'⟩] hv0
    refine ⟨⟨o1, m, 0⟩, hread, rfl, hle, ⟨Λr, hv, hacc⟩, mo.step.1, c,
      (wi.length + 1) :: ((accessGrants (wi.length + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex]) ++
        [wi.length + 2 + 2 * gs.length, wi.length + 2 + 2 * gs.length + 1]),
      hle, Nat.le_refl _, hk, .inr (.inr (.inr (.inr ⟨hrn, hisr, ?_⟩)))⟩
    have hp := localExecutionPath_suffix (by rw [hw, List.append_assoc] at hlx; exact hlx.2) hwi
    obtain ⟨hfr, hff⟩ := GenericProvider.provisioningSteps_fresh (W := W.providerPart) hp hown hG
    rw [hw]
    exact GenericProvider.provisioningSteps_effect (W := W.providerPart) hwi (hfr _ hown).1 (hfr _ hown).2 hff
      (fun g hgs => (hfr g.1 (hG g hgs)).1) (fun g hgs => (hfr g.1 (hG g hgs)).2) hprov henv

/-- The registry contract (contract R) for the registry witness, on a linked history of its commits from an
    empty queue: consistency, additions with their assignment, policy-conforming answers and the stop
    contract. -/
theorem satisfies_contract [Inhabited Msg] (hans : W.ProtocolAnswers)
    (hstop : StopReserved W.π (fun v => W.role.request v ≠ none ∨ W.role.provider.isRequest v))
    (hget : ∀ x, W.get (W.enc x) = some x) (hint : W.InterpretsState) {ℓ : C → C → Prop} {d0 : C}
    {x00 : RegistryState N E Msg} (h0 : W.get d0 = some x00) (hQ0 : x00.queue = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    Registry.Contract W.role W.π W.ρE ℓ h :=
  ⟨fun c hc => consistent hget hint (hB c hc), addition_assignment hget hint h0 hQ0 hl hB,
    answers_grounded hans hget hint h0 hQ0 hl hB, hstop⟩

end GenericRegistry

/-! ## Run-level corollary -/

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- The registry contract along a Core run: a registry executor `cre` whose commits follow the witness
    (conformance) and whose creation data decode to a state with an empty queue
    satisfies contract R on its retained history at every prefix of the run, restores
    included. -/
theorem GenericRegistry.satisfies_contract_throughout [Inhabited Msg] {W : GenericRegistry N K (ChannelName E0 X) Msg}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hans : W.ProtocolAnswers)
    (hstop : StopReserved W.π (fun v => W.role.request v ≠ none ∨ W.role.provider.isRequest v))
    (hget : ∀ x, W.get (W.enc x) = some x) (hint : W.InterpretsState) {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d →
      ∃ x, W.get d = some x ∧ x.queue = [])
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) cre tr) :
    SatisfiedThroughout (Registry.Contract W.role W.π W.ρE ℓ) cre tr := by
  intro t ht
  have hl := retained_linked hrun hv t ht cre
  have hB' := hB t ht
  cases hh : retainedHistory cre (tr.take t) with
  | nil =>
    have hA : Registry.AdditionAssignment W.role W.ρE ([] : List (CommittedExecution _ (MessageMultiset Msg))) :=
      { request := fun _ _ => { step := (0, 0), message := default, copy := 0 }
        spawnIndex := fun _ _ => 0
        effect := fun _ _ => []
        grounded := fun _ _ _ _ hk => by simp at hk
        injective := fun _ _ _ _ _ _ _ _ hk => by simp at hk
        disjoint := fun _ _ _ _ _ _ hk => by simp at hk }
    exact ⟨fun _ h => absurd h List.not_mem_nil, ⟨hA⟩,
      answers_grounded_of_no_answer fun mo _ _ _ _ ⟨⟨_, _, hst, _⟩, _⟩ => by simp [stepAt] at hst,
      hstop⟩
  | cons c h' =>
    rw [hh] at hl hB'
    have hd := hl.1
    obtain ⟨x, hx, hxQ⟩ := hinit t ht _ hd
    exact GenericRegistry.satisfies_contract hans hstop hget hint hx hxQ (hd ▸ hl) hB'

end Run

end Witness

end Entelia.Core
