/-
  Entelia-Core — Witness: the Generic Provider (`spec/core.md` C4.1), with finite access grants

  A Standard Program (C9) that conforms to contract P (C4.2). Implementation choices of this
  witness, not Core requirements (approved 2026-12-07):
  * one request per read step: a handler takes in a payload that is a single message; it
    queues `(m, ρ)` if `m` is a provisioning request accepted by the policy at that read
    (acceptance at intake), or ignores it;
  * one job per transition, first in first out. The head job `(m, ρ)` is executed if, on the
    transition's view, `ρ` and every access endpoint `k ∈ G` are the provider's and `Prov`
    allows the child's data with `G` (eligibility at execution): spawn the child; for each
    `k ∈ G`, dup across `k` and transfer the new end over the spawn end (C4.1 step 2); dup
    across the spawn end and transfer the new end over `ρ` (the handover, step 3); then write
    `ok [g]` through `ρ`, all in one commit. Otherwise it may be refused with a written
    refusal, or dropped.
  The first stage had `G = ∅` (approved 2026-12-07 as staged); this is its extension.
  External provisioning (C4.1, `ρ = ext`; approved 2026-12-07): the witness's external input
  is a message (`Input := Msg`), admitted when it is a provisioning request and queued as
  `(m, ext)` with no acceptance check at intake (the policy for an external request is `Prov`
  with `ρ = ext`, judged at execution). An external job is executed by spawning the child and
  the access grants, with no handover and no answer, or dropped. A job's endpoint is
  `Option (Endpoint E)`, `none` for external. Whether a deployment exposes this ingress to the
  outside is the External API's configuration (CEM K4), not a property of every provider.
  Contract P does not constrain external provisioning; this witness's external commits have
  the effect of C4.2 with `ρ = ext` (`external_provisioning_effect`), so V-1/V-2 apply to them.
  The queue and its history invariant are local to this witness.
-/

import Entelia.Core.StandardProgram.Proofs.Translation
import Entelia.Core.Contract.Proofs.Linked

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- The parameters of the provider witness: the protocol and its answer messages, the
    provider role (requests, acceptance, `Prov`), the environment interpretation, and the
    encoding of the job queue. -/
structure GenericProvider (E Msg : Type) where
  π : Protocol E Msg
  role : Provider.Role E Msg
  ρE : EnvironmentInterpretation E (MessageMultiset Msg)
  okMsg : Msg → List (Endpoint E) → Msg
  refusalMsg : Msg → Msg
  enc : List (Msg × Option (Endpoint E)) → MessageMultiset Msg
  get : MessageMultiset Msg → Option (List (Msg × Option (Endpoint E)))

/-- The steps of access grants `(k, f, σ)`: dup across `k` allocating `f` with sign `σ`, then
    transfer of the new end `⟨f, σ⟩` over `q` (C4.1 step 2). -/
def grantSteps (q : Endpoint E) : List (Endpoint E × E × Sign) → List (LocalStep E C)
  | [] => []
  | (k, f, σ) :: gs => .duplicate k f σ :: .transfer ⟨f, σ⟩ q :: grantSteps q gs

/-- The child's end of a grant. -/
def grantEnd (g : Endpoint E × E × Sign) : Endpoint E := ⟨g.2.1, g.2.2⟩

/-- The grants as `Provider.AccessGrant`s, the first dup at index `j`. -/
def accessGrants (j : Nat) : List (Endpoint E × E × Sign) → List (Provider.AccessGrant E)
  | [] => []
  | (k, f, σ) :: gs => ⟨k, j, j + 1, f, σ⟩ :: accessGrants (j + 2) gs

namespace GenericProvider

variable (W : GenericProvider E Msg)

/-- The handover and the answer: dup across the spawn end `⟨e, σ⟩` allocating `⟨f, τ⟩`,
    transfer it over `ρ`, write `ok [⟨f, τ⟩]` through `ρ`. -/
def handoverSteps (d' : C) (e : E) (σ : Sign) (f : E) (τ : Sign) (ρ : Endpoint E) (m : Msg) :
    List (LocalStep E C) :=
  [.duplicate ⟨e, σ⟩ f τ, .transfer ⟨f, τ⟩ ρ,
    .compute (d' + MessageMultiset.single (W.okMsg m [⟨f, τ⟩])), .write ρ d' (MessageMultiset.single (W.okMsg m [⟨f, τ⟩]))]

/-- The provisioning fragment for job `(m, ρ)` from data `d` (queue before) to `d'` (queue
    after): spawn the child with `v` (spawn end `⟨e, σ⟩`), the access grants `gs`, the
    handover and the answer. -/
def provisioningSteps (d d' v : C) (e : E) (σ : Sign) (gs : List (Endpoint E × E × Sign)) (f : E) (τ : Sign)
    (ρ : Endpoint E) (m : Msg) : List (LocalStep E C) :=
  .compute (d + v) :: .spawn v e σ :: (grantSteps ⟨e, σ⟩ gs ++ W.handoverSteps d' e σ f τ ρ m)

/-- The refusal fragment: write `refused` through `ρ`. -/
def refusalSteps (d' : C) (ρ : Endpoint E) (m : Msg) : List (LocalStep E C) :=
  [.compute (d' + MessageMultiset.single (W.refusalMsg m)), .write ρ d' (MessageMultiset.single (W.refusalMsg m))]

/-- The external provisioning fragment from data `d`: spawn the child with `v` (spawn end
    `⟨e, σ⟩`) and the access grants `gs`; no handover, no answer. -/
def externalProvisioningSteps (d v : C) (e : E) (σ : Sign) (gs : List (Endpoint E × E × Sign)) : List (LocalStep E C) :=
  .compute (d + v) :: .spawn v e σ :: grantSteps ⟨e, σ⟩ gs

/-- The transitions: the head job is executed, refused or dropped. A channel job `(m, ρ)`
    is refused with a written refusal or provisioned with a handover and an answer; an
    external job `(m, ext)` is provisioned with no handover and no answer, or dropped. -/
def Transition (Λ : LocalView E C) (x : List (Msg × Option (Endpoint E))) (o : List (LocalStep E C))
    (x' : List (Msg × Option (Endpoint E))) : Prop :=
  (∃ m ρ, x = (m, some ρ) :: x' ∧
    (o = [] ∨ o = W.refusalSteps (W.enc x') ρ m ∨
     ∃ v e σ gs f τ, Λ.owned ρ ∧ (∀ g ∈ gs, Λ.owned g.1) ∧
       W.role.prov { Λ with data := W.enc x + v } (some ρ) m v (gs.map (·.1)) ∧
       ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) (some ⟨f, τ.flip⟩) ∧
       o = W.provisioningSteps (W.enc x) (W.enc x') v e σ gs f τ ρ m)) ∨
  (∃ m, x = (m, none) :: x' ∧
    (o = [] ∨
     ∃ v e σ gs, (∀ g ∈ gs, Λ.owned g.1) ∧
       W.role.prov { Λ with data := W.enc x + v } none m v (gs.map (·.1)) ∧
       ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) none ∧
       o = externalProvisioningSteps (W.enc x) v e σ gs))

/-- C4.1: the provider witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := List (Msg × Option (Endpoint E))
  Control := Unit
  control _ := ()
  Input := Msg
  dec := W.get
  enc := W.enc
  Init x := x = []
  Admit _ _ e := (∃ p μ, e = .channel p (MessageMultiset.single μ)) ∨ ∃ m, e = .external m ∧ W.role.isRequest m
  H Λ x e x' := (∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨ (W.role.isRequest μ ∧ W.role.accepts Λ p μ ∧ x' = x ++ [(μ, some p)]))) ∨
    ∃ m, e = .external m ∧ x' = x ++ [(m, none)]
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end GenericProvider

/-! ## Generic facts -/

theorem viewAfterSteps_append :
    ∀ (Λ : LocalView E C) (w1 w2 : List (LocalStep E C)),
      viewAfterSteps Λ (w1 ++ w2) = (viewAfterSteps Λ w1).bind (fun Λ1 => viewAfterSteps Λ1 w2)
  | _, [], _ => rfl
  | Λ, s :: w1, w2 => by
    show (applyLocalStep Λ s).bind (fun Λ' => viewAfterSteps Λ' (w1 ++ w2)) =
      ((applyLocalStep Λ s).bind fun Λ' => viewAfterSteps Λ' w1).bind _
    cases applyLocalStep Λ s with
    | none => rfl
    | some Λ' => exact viewAfterSteps_append Λ' w1 w2

theorem localExecutionPath_suffix {ℓ : C → C → Prop} :
    ∀ {Λ : LocalView E C} {w1 w2 : List (LocalStep E C)} {r : Option (LocalView E C)} {Λ1 : LocalView E C},
      LocalExecutionPath ℓ Λ (w1 ++ w2) r → viewAfterSteps Λ w1 = some Λ1 → LocalExecutionPath ℓ Λ1 w2 r
  | _, [], _, _, _, h, h1 => by cases h1; exact h
  | Λ, s :: w1, w2, r, Λ1, ⟨_, h⟩, h1 => by
    change (applyLocalStep Λ s).bind (fun Λ' => viewAfterSteps Λ' w1) = some Λ1 at h1
    cases hs : applyLocalStep Λ s with
    | none => rw [hs] at h1; cases h1
    | some Λ' =>
      rw [hs] at h h1
      exact localExecutionPath_suffix h h1

theorem count_single_self (μ : Msg) : MessageMultiset.count μ (MessageMultiset.single μ) = 1 := by
  show [μ].count μ = 1
  simp

theorem count_single_pos {μ ν : Msg} (h : 0 < MessageMultiset.count ν (MessageMultiset.single μ)) : ν = μ := by
  change 0 < [μ].count ν at h
  rw [List.count_singleton] at h
  by_cases he : μ = ν
  · exact he.symm
  · simp [he] at h

theorem take_append_of_le {α : Type} {l1 l2 : List α} {i : Nat} (h : i ≤ l1.length) :
    (l1 ++ l2).take i = l1.take i := List.take_append_of_le_length h

/-! ## The intake of the provider witness -/

namespace GenericProvider

variable {W : GenericProvider E Msg} {I : Instance E (MessageMultiset Msg)} {τ : I.T}


/-- What an intake of the provider witness does: it reaches its last view; it only appends
    jobs, each a channel job from a read of its single message through its endpoint, accepted
    on the view at that read, or an external job of a provisioning request; and it writes
    nothing, dups nothing and transfers nothing. -/
def IntakeFacts (W : GenericProvider E Msg) (Λ : LocalView E C) (x : List (Msg × Option (Endpoint E)))
    (wi : List (LocalStep E C)) (Λk : LocalView E C) (xk : List (Msg × Option (Endpoint E))) : Prop :=
  viewAfterSteps Λ wi = some Λk ∧ (∀ p d v, LocalStep.write p d v ∉ wi) ∧
  (∀ s ∈ wi, ∀ q f σ, s ≠ LocalStep.duplicate q f σ) ∧ (∀ s ∈ wi, ∀ p r, s ≠ LocalStep.transfer p r) ∧
  ∃ new, xk = x ++ new ∧ ∀ j ∈ new,
    (∃ ρ, j.2 = some ρ ∧ ∃ (i : Nat), ∃ u Λr, i < wi.length ∧
      wi[i]? = some (.read ρ u (MessageMultiset.single j.1)) ∧ viewAfterSteps Λ (wi.take i) = some Λr ∧
      W.role.isRequest j.1 ∧ W.role.accepts Λr ρ j.1) ∨
    (j.2 = none ∧ W.role.isRequest j.1)

theorem intake_facts {Λ : LocalView E C} {x : List (Msg × Option (Endpoint E))} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : List (Msg × Option (Endpoint E))} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi Λk xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi Λk xk) ?_ ?_ ?_ hi
  · intro Λ x
    refine ⟨rfl, ?_, ?_, ?_, [], (List.append_nil x).symm, ?_⟩
    · intro _ _ _ h; exact absurd h List.not_mem_nil
    · intro _ h; exact absurd h List.not_mem_nil
    · intro _ h; exact absurd h List.not_mem_nil
    · intro _ h; exact absurd h List.not_mem_nil
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨h1, h2, h3, h4, new, hxk, hnew⟩ := ih
    obtain ⟨p', μ, he, hx1⟩ | ⟨_, he, _⟩ := hh
    rotate_left
    · cases he
    injection he with hp hm
    subst hp hm
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · intro p d v hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      · exact h2 p d v hm
    · intro s hs q f σ he
      subst he
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs
      · exact h3 _ hs q f σ rfl
    · intro s hs p r he
      subst he
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs
      · exact h4 _ hs p r rfl
    -- jobs: those of the rest, shifted by the two steps, and possibly this read's
    have shift : ∀ j ∈ new,
        (∃ ρ, j.2 = some ρ ∧ ∃ (i : Nat), ∃ u' Λr,
          i < (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w).length ∧
          (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w)[i]? =
            some (.read ρ u' (MessageMultiset.single j.1)) ∧
          viewAfterSteps Λ ((LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w).take i) =
            some Λr ∧ W.role.isRequest j.1 ∧ W.role.accepts Λr ρ j.1) ∨
        (j.2 = none ∧ W.role.isRequest j.1) := by
      intro j hj
      rcases hnew j hj with ⟨ρ, hρ, i, u', Λr, hlt, hi', hv, hreq, hacc⟩ | hext
      · refine .inl ⟨ρ, hρ, i + 2, u', Λr, Nat.add_lt_add_right hlt 2, hi', ?_, hreq, hacc⟩
        rw [List.take_succ_cons, List.take_succ_cons]
        exact hv
      · exact .inr hext
    rcases hx1 with rfl | ⟨hreq, hacc, rfl⟩
    · exact ⟨new, hxk, shift⟩
    · refine ⟨(μ, some p) :: new, ?_, fun j hj => ?_⟩
      · rw [hxk]; exact List.append_assoc (α := Msg × Option (Endpoint E)) x [(μ, some p)] new
      rcases List.mem_cons.1 hj with rfl | hj
      · exact .inl ⟨p, rfl, 0, u, Λ, Nat.zero_lt_succ _, rfl, rfl, hreq, hacc⟩
      · exact shift j hj
  · intro Λ x x1 i w Λk xk evs ha hh _ ih
    obtain ⟨h1, h2, h3, h4, new, hxk, hnew⟩ := ih
    obtain ⟨_, _, he, _⟩ | ⟨m, he, rfl⟩ := hh
    · cases he
    injection he with hm
    subst hm
    have hreq : W.role.isRequest i := by
      obtain ⟨_, _, he'⟩ | ⟨m', he', hr⟩ := ha
      · cases he'
      · injection he' with he'; subst he'; exact hr
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · intro p d v hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      · exact h2 p d v hm
    · intro s hs q f σ he
      subst he
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs
      · exact h3 _ hs q f σ rfl
    · intro s hs p r he
      subst he
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs
      · exact h4 _ hs p r rfl
    refine ⟨(i, none) :: new, ?_, fun j hj => ?_⟩
    · rw [hxk]; exact List.append_assoc (α := Msg × Option (Endpoint E)) x [(i, none)] new
    rcases List.mem_cons.1 hj with rfl | hj
    · exact .inr ⟨rfl, hreq⟩
    rcases hnew j hj with ⟨ρ, hρ, k, u', Λr, hlt, hi', hv, hreq', hacc⟩ | hext
    · refine .inl ⟨ρ, hρ, k + 1, u', Λr, Nat.add_lt_add_right hlt 1, hi', ?_, hreq', hacc⟩
      rw [List.take_succ_cons]
      exact hv
    · exact .inr hext

theorem mem_grantSteps {q : Endpoint E} :
    ∀ {gs : List (Endpoint E × E × Sign)} {s : LocalStep E C}, s ∈ grantSteps q gs →
      (∃ k f σ, s = LocalStep.duplicate k f σ) ∨ ∃ p, s = LocalStep.transfer p q
  | [], _, h => absurd h List.not_mem_nil
  | (k, f, σ) :: gs, s, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ⟨k, f, σ, rfl⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr ⟨_, rfl⟩
    · exact mem_grantSteps h

/-- No fragment of the witness ends the executor, or writes outside its last two steps. -/
theorem terminate_not_mem_transition {Λk : LocalView E C} {xk x' : List (Msg × Option (Endpoint E))} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : LocalStep.terminate ∉ o := by
  rcases ht with ⟨rfl, -⟩ | ⟨m, ρ, -, rfl | rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩⟩ |
      ⟨m, -, rfl | ⟨_, _, _, _, _, _, _, rfl⟩⟩
  · exact List.not_mem_nil
  · exact List.not_mem_nil
  · simp [refusalSteps]
  · intro hterm
    simp only [provisioningSteps, handoverSteps, List.mem_cons, List.mem_append, reduceCtorEq, false_or, or_false,
      List.mem_nil_iff] at hterm
    rcases mem_grantSteps hterm with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
  · exact List.not_mem_nil
  · intro hterm
    simp only [externalProvisioningSteps, List.mem_cons, reduceCtorEq, false_or] at hterm
    rcases mem_grantSteps hterm with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h

/-- The shape of a non-empty commit of the provider witness: an intake from the decoded
    queue, then no transition or one, then the final Compute of the new queue. -/
theorem commit_shape {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (W.program I τ).Translation Λ w)
    (hne : w ≠ []) :
    ∃ x0 wi Λk xk evs o x', W.get Λ.data = some x0 ∧ (W.program I τ).Intake Λ x0 wi Λk xk evs ∧
      ((o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') ∧ w = wi ++ o ++ [.compute (W.enc x')] ∧
      ∃ r, LocalExecution I.ℓ Λ w r := by
  obtain ⟨x0, hx0, ⟨h0, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩ := hB
  · exact absurd h0 hne
  have ht' : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x' := by
    rcases ht with ⟨h1, h2, _⟩ | ht
    · exact .inl ⟨h1, h2⟩
    · exact .inr ht
  refine ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht', ?_, r, hl⟩
  · rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', ho⟩
    · exact hw
    · exact absurd (ho ▸ List.mem_append_right o' (List.mem_singleton_self _)) (terminate_not_mem_transition ht')

/-- The view after a non-empty commit of the witness holds the new queue. -/
theorem final_data {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {x' : List (Msg × Option (Endpoint E))}
    (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) : Λ'.data = W.enc x' := by
  rw [CEM.localExecution_data hl, lpriv_append_compute]

/-- The witness's commits do not end the executor. -/
theorem commit_not_terminate {Λ : LocalView E C} {wi o : List (LocalStep E C)} {Λk : LocalView E C}
    {xk x' : List (Msg × Option (Endpoint E))} {x0 : List (Msg × Option (Endpoint E))} {evs : List (InputEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x0 wi Λk xk evs) (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x')
    {r : Option (LocalView E C)} (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) r) :
    ∃ Λ', r = some Λ' := by
  cases r with
  | some Λ' => exact ⟨Λ', rfl⟩
  | none =>
    exfalso
    have hterm := localExecutionPath_none_terminate hl.2
    rcases List.mem_append.1 hterm with hterm | hterm
    · rcases List.mem_append.1 hterm with hterm | hterm
      · exact intake_no_term hi hterm
      · exact terminate_not_mem_transition ht hterm
    · simp at hterm
where
  intake_no_term : ∀ {Λ : LocalView E C} {x : List (Msg × Option (Endpoint E))} {wi : List (LocalStep E C)}
      {Λk : LocalView E C} {xk : List (Msg × Option (Endpoint E))} {evs : List (InputEvent E C (W.program I τ).Input)},
      (W.program I τ).Intake Λ x wi Λk xk evs → LocalStep.terminate ∉ wi := by
    intro Λ x wi Λk xk evs hi
    refine StandardProgram.Intake.rec (motive := fun _ _ wi _ _ _ _ => LocalStep.terminate ∉ wi) ?_ ?_ ?_ hi
    · intro _ _; exact List.not_mem_nil
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih
      simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih
    · intro _ _ _ _ _ _ _ _ _ _ _ ih
      simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih

/-! ## The queue invariant (local to the witness) -/

/-- Every queued channel job `(m, ρ)` was read, as the message of a read through `ρ` in a
    commit before `k`, and accepted by the policy on the view at that read. External jobs
    have no read occurrence and no constraint here. -/
def JobsRead (W : GenericProvider E Msg) (h : List (CommittedExecution E C)) (k : Nat)
    (x : List (Msg × Option (Endpoint E))) : Prop :=
  ∀ j ∈ x, ∀ ρ, j.2 = some ρ → ∃ ro : MessageOccurrence Msg, ro.step.1 < k ∧
    ReadOccurrence h ro ρ ∧ ro.message = j.1 ∧ ∃ Λ, viewAt h ro.step = some Λ ∧
      W.role.accepts Λ ρ j.1

theorem jobsRead_mono {h : List (CommittedExecution E C)} {k k' : Nat} {x : List (Msg × Option (Endpoint E))}
    (hj : W.JobsRead h k x) (hk : k ≤ k') : W.JobsRead h k' x := by
  intro j hm ρ hρ
  obtain ⟨ro, hlt, hr⟩ := hj j hm ρ hρ
  exact ⟨ro, Nat.lt_of_lt_of_le hlt hk, hr⟩

theorem jobsRead_sub {h : List (CommittedExecution E C)} {k : Nat} {x y : List (Msg × Option (Endpoint E))}
    (hj : W.JobsRead h k x) (hs : ∀ j ∈ y, j ∈ x) : W.JobsRead h k y :=
  fun j hm => hj j (hs j hm)

/-- The intake of commit `k` keeps the invariant, with the jobs it queues read in commit `k`. -/
theorem jobsRead_intake {h : List (CommittedExecution E C)} {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) {wi rest : List (LocalStep E C)} (hw : c.steps = wi ++ rest)
    {x : List (Msg × Option (Endpoint E))} {Λk : LocalView E C} {xk : List (Msg × Option (Endpoint E))}
    {evs : List (InputEvent E C (W.program I τ).Input)} (hi : (W.program I τ).Intake c.view x wi Λk xk evs)
    (hj : W.JobsRead h k x) : W.JobsRead h (k + 1) xk := by
  obtain ⟨-, -, -, -, new, hxk, hnew⟩ := intake_facts hi
  subst hxk
  intro j hm ρ hρ
  rcases List.mem_append.1 hm with hm | hm
  · exact jobsRead_mono hj (Nat.le_succ k) j hm ρ hρ
  · obtain ⟨ρ', hρ', i, u, Λr, hlt, hri, hv, -, hacc⟩ | ⟨hn, -⟩ := hnew j hm
    rotate_left
    · rw [hn] at hρ; cases hρ
    rw [hρ] at hρ'; cases hρ'
    refine ⟨⟨(k, i), j.1, 0⟩, Nat.lt_succ_self k, ⟨u, MessageMultiset.single j.1, ?_, ?_⟩, rfl, Λr, ?_, hacc⟩
    · simp only [stepAt, hk, Option.bind_some, hw]
      rw [List.getElem?_append_left hlt]; exact hri
    · show 0 < MessageMultiset.count j.1 (MessageMultiset.single j.1)
      rw [count_single_self]; exact Nat.one_pos
    · simp only [viewAt, hk, Option.bind_some, hw]
      rw [take_append_of_le (Nat.le_of_lt hlt)]; exact hv

/-- The decoded queue at the start of every commit of a linked history of the witness, from
    an empty queue, satisfies the invariant. -/
theorem jobsRead_invariant (hget : ∀ x, W.get (W.enc x) = some x) {d0 : C}
    (h0 : W.get d0 = some []) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    ∀ k c, h[k]? = some c → ∃ x, W.get c.view.data = some x ∧ W.JobsRead h k x := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    exact ⟨[], hd ▸ h0, fun _ hm => absurd hm List.not_mem_nil⟩
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hj⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    have hBc := hB h[k] (List.getElem_mem hlt)
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      exact ⟨x, hp ▸ hx, jobsRead_mono hj (Nat.le_succ k)⟩
    · obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := GenericProvider.commit_shape hBc hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      obtain ⟨Λ', rfl⟩ := commit_not_terminate hi ht (hw ▸ hlx)
      have hv : commitFinalView h[k] = some Λ' := by
        simp only [commitFinalView]; exact localExecutionPath_viewAfterSteps hlx.2
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      have hpr : Λ'.data = W.enc x' := final_data (hw ▸ hlx)
      refine ⟨x', by rw [← hp, hpr]; exact hget x', ?_⟩
      have hjk := jobsRead_intake hc (by rw [hw, List.append_assoc]) hi hj
      rcases ht with ⟨-, rfl⟩ | ⟨m, ρ, hxk, -⟩ | ⟨m, hxk, -⟩
      · exact hjk
      · exact jobsRead_sub hjk (fun j hm => by rw [hxk]; exact List.mem_cons_of_mem _ hm)
      · exact jobsRead_sub hjk (fun j hm => by rw [hxk]; exact List.mem_cons_of_mem _ hm)

end GenericProvider

/-! ## Generic facts on positions and the child's endpoints -/

theorem getElem?_mid {α : Type} (wi L M : List α) {i : Nat} (hi : i < L.length) :
    (wi ++ L ++ M)[wi.length + i]? = L[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem take_mid {α : Type} (wi L M : List α) {i : Nat} (hi : i ≤ L.length) :
    (wi ++ L ++ M).take (wi.length + i) = wi ++ L.take i := by
  rw [List.append_assoc, List.take_append, Nat.add_sub_cancel_left, List.take_append_of_le_length hi,
    List.take_of_length_le (Nat.le_add_right _ _)]

theorem childFold_append (q : Endpoint E) (i : Nat) :
    ∀ (j : Nat) (Ch : List (Endpoint E)) (w1 w2 : List (LocalStep E C)),
      Provider.childFold q i j Ch (w1 ++ w2) =
        Provider.childFold q i (j + w1.length) (Provider.childFold q i j Ch w1) w2
  | _, _, [], _ => rfl
  | j, Ch, t :: w1, w2 => by
    show Provider.childFold q i (j + 1) _ (w1 ++ w2) = _
    rw [childFold_append q i (j + 1) _ w1 w2, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    rfl

theorem childFold_before (q : Endpoint E) (i : Nat) :
    ∀ (j : Nat) (w : List (LocalStep E C)), j + w.length ≤ i → Provider.childFold q i j [] w = []
  | _, [], _ => rfl
  | j, t :: w, h => by
    simp only [List.length_cons] at h
    have hj : j ≠ i := fun he => by
      subst he; exact absurd h (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos _)))
    have h' : j + 1 + w.length ≤ i := by rw [Nat.add_assoc, Nat.add_comm 1]; exact h
    show Provider.childFold q i (j + 1) (if j = i then [q.dual] else Provider.childStep [] t) w = []
    simp only [hj, ↓reduceIte]
    have : Provider.childStep ([] : List (Endpoint E)) t = [] := by cases t <;> simp [Provider.childStep]
    rw [this]
    exact childFold_before q i (j + 1) w h'

/-! ## Access grants -/

theorem length_grantSteps (q : Endpoint E) :
    ∀ gs : List (Endpoint E × E × Sign), (grantSteps q gs : List (LocalStep E C)).length = 2 * gs.length
  | [] => rfl
  | _ :: gs => by
    simp only [grantSteps, List.length_cons, length_grantSteps q gs]; omega

theorem accessGrants_map_k : ∀ (j : Nat) (gs : List (Endpoint E × E × Sign)),
    (accessGrants j gs).map (·.k) = gs.map (·.1)
  | _, [] => rfl
  | j, (k, f, σ) :: gs => by simp only [accessGrants, List.map_cons, accessGrants_map_k (j + 2) gs]

theorem accessGrants_map_childEnd : ∀ (j : Nat) (gs : List (Endpoint E × E × Sign)),
    (accessGrants j gs).map (·.childEnd) = gs.map grantEnd
  | _, [] => rfl
  | j, (k, f, σ) :: gs => by
    simp only [accessGrants, List.map_cons, accessGrants_map_childEnd (j + 2) gs]; rfl

theorem mem_accessGrants_childEnd {r : Endpoint E} : ∀ (j : Nat) (gs : List (Endpoint E × E × Sign)),
    (∃ a ∈ accessGrants j gs, r = a.childEnd) ↔ ∃ g ∈ gs, r = grantEnd g := by
  intro j gs
  have := accessGrants_map_childEnd j gs
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hm : a.childEnd ∈ gs.map grantEnd := this ▸ List.mem_map_of_mem ha
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hm
    exact ⟨g, hg, he.symm⟩
  · rintro ⟨g, hg, rfl⟩
    have hm : grantEnd g ∈ (accessGrants j gs).map (·.childEnd) := this ▸ List.mem_map_of_mem hg
    obtain ⟨a, ha, he⟩ := List.mem_map.1 hm
    exact ⟨a, ha, he.symm⟩

/-- The positions of the grant steps. -/
theorem accessGrants_indices (q : Endpoint E) : ∀ (gs : List (Endpoint E × E × Sign)) (A B : List (LocalStep E C)),
    ∀ a ∈ accessGrants A.length gs,
      (A ++ grantSteps q gs ++ B)[a.dupIndex]? = some (LocalStep.duplicate a.k a.f a.σ) ∧
      (A ++ grantSteps q gs ++ B)[a.transferIndex]? = some (LocalStep.transfer a.childEnd q) ∧
      A.length ≤ a.dupIndex ∧ a.dupIndex < a.transferIndex ∧ a.transferIndex < A.length + 2 * gs.length
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | (k, f, σ) :: gs, A, B, a, ha => by
    have heq : A ++ grantSteps q ((k, f, σ) :: gs) ++ B =
        (A ++ [LocalStep.duplicate k f σ, LocalStep.transfer ⟨f, σ⟩ q]) ++ grantSteps q gs ++ B := by
      simp [grantSteps]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [heq]
      have h1 := getElem?_mid A [LocalStep.duplicate k f σ, LocalStep.transfer (⟨f, σ⟩ : Endpoint E) q] (grantSteps q gs ++ B)
        (i := 0) (by simp)
      have h2 := getElem?_mid A [LocalStep.duplicate k f σ, LocalStep.transfer (⟨f, σ⟩ : Endpoint E) q] (grantSteps q gs ++ B)
        (i := 1) (by simp)
      simp only [List.append_assoc] at h1 h2 ⊢
      refine ⟨h1, h2, Nat.le_refl _, Nat.lt_succ_self _, ?_⟩
      show A.length + 1 < A.length + 2 * (gs.length + 1)
      omega
    · have hA : (A ++ [LocalStep.duplicate k f σ, LocalStep.transfer (⟨f, σ⟩ : Endpoint E) q]).length = A.length + 2 := by simp
      obtain ⟨h1, h2, h3, h4, h5⟩ := accessGrants_indices q gs (A ++ [LocalStep.duplicate k f σ, LocalStep.transfer ⟨f, σ⟩ q]) B a
        (by rw [hA]; exact ha)
      rw [heq]
      rw [hA] at h3 h5
      refine ⟨h1, h2, by omega, h4, ?_⟩
      simp only [List.length_cons]; omega

theorem childFold_after (q : Endpoint E) {i j : Nat} (Ch : List (Endpoint E)) (t : LocalStep E C)
    (w : List (LocalStep E C)) (h : j ≠ i) :
    Provider.childFold q i j Ch (t :: w) = Provider.childFold q i (j + 1) (Provider.childStep Ch t) w := by
  show Provider.childFold q i (j + 1) (if j = i then [q.dual] else Provider.childStep Ch t) w = _
  rw [if_neg h]

/-- The child's endpoints through the grant steps: each transfer over `q` gives it the grant's
    new end, and no dup across an access endpoint gives it anything. -/
theorem childFold_grantSteps (q : Endpoint E) {i : Nat} : ∀ (gs : List (Endpoint E × E × Sign)) (j : Nat)
    (Ch : List (Endpoint E)), i < j → q.dual ∈ Ch →
    (∀ g ∈ gs, g.1.dual ∉ Ch ∧ ∀ g' ∈ gs, g.1.dual ≠ grantEnd g') →
    ∀ r, r ∈ Provider.childFold q i j Ch (grantSteps q gs : List (LocalStep E C)) ↔
      r ∈ Ch ∨ ∃ g ∈ gs, r = grantEnd g
  | [], _, _, _, _, _, r => by
    simp only [grantSteps, Provider.childFold, List.not_mem_nil, false_and, exists_false, or_false]
  | (k, f, σ) :: gs, j, Ch, hi, hq, hk, r => by
    simp only [grantSteps]
    rw [childFold_after q Ch _ _ (Nat.ne_of_gt hi),
      childFold_after q _ _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hi))]
    have hk0 := (hk (k, f, σ) List.mem_cons_self).1
    have e1 : Provider.childStep Ch (LocalStep.duplicate k f σ : LocalStep E C) = Ch := by
      show (if k.dual ∈ Ch then _ else Ch) = Ch
      rw [if_neg hk0]
    have e2 : Provider.childStep Ch (LocalStep.transfer ⟨f, σ⟩ q : LocalStep E C) = ⟨f, σ⟩ :: Ch := by
      show (if q.dual ∈ Ch then _ else Ch) = _
      rw [if_pos hq]
    rw [e1, e2]
    have ih := childFold_grantSteps q gs (j + 1 + 1) (⟨f, σ⟩ :: Ch)
      (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hi)) (List.mem_cons_of_mem _ hq)
      (fun g hg => ⟨fun hm => by
          rcases List.mem_cons.1 hm with hm | hm
          · exact (hk g (List.mem_cons_of_mem _ hg)).2 (k, f, σ) List.mem_cons_self hm
          · exact (hk g (List.mem_cons_of_mem _ hg)).1 hm,
        fun g' hg' => (hk g (List.mem_cons_of_mem _ hg)).2 g' (List.mem_cons_of_mem _ hg')⟩) r
    rw [ih]
    constructor
    · rintro (h | ⟨g, hg, h⟩)
      · rcases List.mem_cons.1 h with h | h
        · exact .inr ⟨(k, f, σ), List.mem_cons_self, h⟩
        · exact .inl h
      · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h⟩
    · rintro (h | ⟨g, hg, h⟩)
      · exact .inl (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl (h ▸ List.mem_cons_self)
      · exact .inr ⟨g, hg, h⟩

/-- Along the grant steps, every endpoint owned before stays owned, and its channel is none of
    the grants' new channels. -/
theorem grantSteps_keep_owned {ℓ : C → C → Prop} (q : Endpoint E) : ∀ (gs : List (Endpoint E × E × Sign))
    {Λ : LocalView E C} {rest : List (LocalStep E C)} {r' : Option (LocalView E C)},
    LocalExecutionPath ℓ Λ (grantSteps q gs ++ rest) r' →
    ∃ Λ2, LocalExecutionPath ℓ Λ2 rest r' ∧ viewAfterSteps Λ (grantSteps q gs) = some Λ2 ∧
      ∀ r, Λ.owned r → Λ2.owned r ∧ ∀ g ∈ gs, r.channel ≠ g.2.1
  | [], Λ, _, _, hp => ⟨Λ, hp, rfl, fun _ h => ⟨h, fun _ hg => absurd hg List.not_mem_nil⟩⟩
  | (k, f, σ) :: gs, Λ, rest, r', hp => by
    simp only [grantSteps, List.cons_append, LocalExecutionPath, applyLocalStep, LegalLocalStep] at hp
    obtain ⟨⟨-, hfresh⟩, -, hp⟩ := hp
    obtain ⟨Λ2, hp2, hv2, hown2⟩ := grantSteps_keep_owned q gs hp
    refine ⟨Λ2, hp2, hv2, fun r hr => ?_⟩
    have hrf : r.channel ≠ f := fun he => hfresh ⟨r.sign, by rw [← he]; exact hr⟩
    obtain ⟨h1, h2⟩ := hown2 r ⟨.inl (.inl hr), .inl fun he => hrf (by rw [he])⟩
    refine ⟨h1, fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hrf
    · exact h2 g hg

namespace GenericProvider

variable {W : GenericProvider E Msg} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-! ## The provisioning fragment -/

/-- The child's endpoints through the handover and the answer: the dup across the spawn end
    gives it `⟨f, τ.flip⟩`; nothing else gives it anything. -/
theorem childFold_handoverSteps {d' c : C} {e : E} {σ : Sign} {f : E} {τ' : Sign} {ρ : Endpoint E} {m : Msg}
    {i j : Nat} {Ch : List (Endpoint E)} (hij : i < j) (hq : (⟨e, σ⟩ : Endpoint E).dual ∈ Ch)
    (hρ : ρ.dual ∉ (⟨f, τ'.flip⟩ : Endpoint E) :: Ch) :
    Provider.childFold ⟨e, σ⟩ i j Ch (W.handoverSteps d' e σ f τ' ρ m ++ [LocalStep.compute c]) =
      (⟨f, τ'.flip⟩ : Endpoint E) :: Ch := by
  simp only [handoverSteps, List.cons_append, List.nil_append]
  have l1 := Nat.lt_succ_of_lt hij
  have l2 := Nat.lt_succ_of_lt l1
  have l3 := Nat.lt_succ_of_lt l2
  have l4 := Nat.lt_succ_of_lt l3
  rw [childFold_after _ _ _ _ (Nat.ne_of_gt hij), childFold_after _ _ _ _ (Nat.ne_of_gt l1),
    childFold_after _ _ _ _ (Nat.ne_of_gt l2), childFold_after _ _ _ _ (Nat.ne_of_gt l3),
    childFold_after _ _ _ _ (Nat.ne_of_gt l4)]
  have e1 : Provider.childStep Ch (LocalStep.duplicate ⟨e, σ⟩ f τ' : LocalStep E C) = ⟨f, τ'.flip⟩ :: Ch := by
    show (if (⟨e, σ⟩ : Endpoint E).dual ∈ Ch then _ else Ch) = _
    rw [if_pos hq]
  have e2 : Provider.childStep ((⟨f, τ'.flip⟩ : Endpoint E) :: Ch) (LocalStep.transfer ⟨f, τ'⟩ ρ : LocalStep E C) =
      (⟨f, τ'.flip⟩ : Endpoint E) :: Ch := by
    show (if ρ.dual ∈ (⟨f, τ'.flip⟩ : Endpoint E) :: Ch then _ else _) = _
    rw [if_neg hρ]
  rw [e1, e2]
  rfl

/-- The local legality of the provisioning fragment: the child's channel, the grants' channels
    and the handover channel are fresh, so none of them is the channel of `ρ` or of an access
    endpoint, which the provider owns on the transition's view. -/
theorem provisioningSteps_fresh {Λk : LocalView E C} {d d' v : C} {e : E} {σ : Sign} {gs : List (Endpoint E × E × Sign)}
    {f : E} {τ' : Sign} {ρ : Endpoint E} {m : Msg} {c : C} {r : Option (LocalView E C)} {ℓ : C → C → Prop}
    (hp : LocalExecutionPath ℓ Λk (W.provisioningSteps d d' v e σ gs f τ' ρ m ++ [LocalStep.compute c]) r)
    (hown : Λk.owned ρ) (hG : ∀ g ∈ gs, Λk.owned g.1) :
    (∀ r0, Λk.owned r0 → r0.channel ≠ e ∧ ∀ g ∈ gs, r0.channel ≠ g.2.1) ∧ ρ.channel ≠ f := by
  simp only [provisioningSteps, List.cons_append, List.append_assoc, LocalExecutionPath, applyLocalStep, LegalLocalStep] at hp
  obtain ⟨-, ⟨-, hsp⟩, hp⟩ := hp
  obtain ⟨Λ3, hp3, -, hown3⟩ := grantSteps_keep_owned _ gs hp
  simp only [handoverSteps, List.cons_append, LocalExecutionPath, applyLocalStep, LegalLocalStep] at hp3
  obtain ⟨⟨-, hdup⟩, -⟩ := hp3
  refine ⟨fun r0 hr0 => ⟨fun he => hsp ⟨r0.sign, by rw [← he]; exact hr0⟩,
    (hown3 r0 (.inl hr0)).2⟩, fun hf => hdup ⟨ρ.sign, ?_⟩⟩
  rw [← hf]; exact (hown3 ρ (.inl hown)).1

/-- The provisioning fragment, from any data `dk` (before) to `d'` (after), has the effect of
    contract P (C4.2). Generic in the data, so that another witness (the registry's provider
    part) uses the same fragment.
    The commit of a provisioning transition has the effect of contract P (C4.2): the spawn at
    `n₀ + 1`, the grants from `n₀ + 2`, the handover after them, and the child holding exactly
    its spawn end's dual, the grants' ends and its handover end. -/
theorem provisioningSteps_effect {Λ Λk : LocalView E C} {wi : List (LocalStep E C)} {dk d' : C}
    {v : C} {e : E} {σ : Sign} {gs : List (Endpoint E × E × Sign)} {f : E} {τ' : Sign} {ρ : Endpoint E}
    {m : Msg} (hwi : viewAfterSteps Λ wi = some Λk)
    (hρe : ρ.channel ≠ e) (hρg : ∀ g ∈ gs, ρ.channel ≠ g.2.1) (hρf : ρ.channel ≠ f)
    (hke : ∀ g ∈ gs, g.1.channel ≠ e) (hkg : ∀ g ∈ gs, ∀ g' ∈ gs, g.1.channel ≠ g'.2.1)
    (hprov : W.role.prov { Λk with data := dk + v } (some ρ) m v (gs.map (·.1)))
    (henv : ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) (some ⟨f, τ'.flip⟩)) :
    Provider.ProvisioningResult (ProvisioningEnvironment W.ρE) W.role m (some ρ) [⟨f, τ'⟩] Λ
      (wi ++ W.provisioningSteps dk d' v e σ gs f τ' ρ m ++ [LocalStep.compute d'])
      ((wi.length + 1) :: ((accessGrants (wi.length + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex]) ++
        [wi.length + 2 + 2 * gs.length, wi.length + 2 + 2 * gs.length + 1])) := by
  have hlw : wi ++ W.provisioningSteps dk d' v e σ gs f τ' ρ m ++ [LocalStep.compute d'] =
      (wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]) ++ grantSteps (⟨e, σ⟩ : Endpoint E) gs ++ (W.handoverSteps d' e σ f τ' ρ m ++ [LocalStep.compute d']) := by
    simp [provisioningSteps, List.append_assoc]
  have hAl : (wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]).length = wi.length + 2 := by simp
  have hAG : ((wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]) ++ grantSteps (⟨e, σ⟩ : Endpoint E) gs).length = wi.length + 2 + 2 * gs.length := by
    rw [List.length_append, hAl, length_grantSteps]
  have hho : ∀ i, ((wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]) ++ grantSteps (⟨e, σ⟩ : Endpoint E) gs ++ (W.handoverSteps d' e σ f τ' ρ m ++ [LocalStep.compute d']))[wi.length + 2 + 2 * gs.length + i]? = (W.handoverSteps d' e σ f τ' ρ m ++ [LocalStep.compute d'])[i]? := by
    intro i
    rw [List.getElem?_append_right (by rw [hAG]; exact Nat.le_add_right _ _), hAG,
      Nat.add_sub_cancel_left]
  refine ⟨wi.length + 1, (⟨e, σ⟩ : Endpoint E), v, accessGrants (wi.length + 2) gs,
    some ⟨wi.length + 2 + 2 * gs.length, wi.length + 2 + 2 * gs.length + 1, f, τ'⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getElem?_mid _ _ _ (by simp [provisioningSteps])]; rfl
  · refine ⟨{ Λk with data := dk + v }, ?_, by rw [accessGrants_map_k]; exact hprov⟩
    rw [take_mid _ _ _ (by simp [provisioningSteps]), viewAfterSteps_append, hwi]
    rfl
  · intro a ha
    rw [hlw]
    rw [← hAl] at ha
    obtain ⟨h1, h2, -⟩ := accessGrants_indices (⟨e, σ⟩ : Endpoint E) gs (wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]) (W.handoverSteps d' e σ f τ' ρ m ++ [LocalStep.compute d']) a ha
    exact ⟨h1, h2⟩
  · refine ⟨?_, ?_, rfl⟩
    · rw [hlw, ← Nat.add_zero (wi.length + 2 + 2 * gs.length), hho]; rfl
    · rw [hlw, hho]; rfl
  · rw [accessGrants_map_childEnd]; exact henv
  · intro j
    constructor
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact .inl h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨a, ha, hj⟩ := List.mem_flatMap.1 h
        rcases List.mem_cons.1 hj with hj | hj
        · exact .inr (.inl ⟨a, ha, .inl hj⟩)
        rcases List.mem_cons.1 hj with hj | hj
        · exact .inr (.inl ⟨a, ha, .inr hj⟩)
        · exact absurd hj List.not_mem_nil
      rcases List.mem_cons.1 h with h | h
      · exact .inr (.inr ⟨_, rfl, .inl h⟩)
      rcases List.mem_cons.1 h with h | h
      · exact .inr (.inr ⟨_, rfl, .inr h⟩)
      · exact absurd h List.not_mem_nil
    · rintro (h | ⟨a, ha, h | h⟩ | ⟨hd, hh, h | h⟩)
      · rw [h]; exact List.mem_cons_self
      · rw [h]
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨a, ha, List.mem_cons_self⟩))
      · rw [h]
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨a, ha, List.mem_cons_of_mem _ List.mem_cons_self⟩))
      · cases hh; rw [h]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · cases hh; rw [h]
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro r
    -- the child's endpoints, step by step
    have hlt : ∀ k, wi.length + 1 < wi.length + 2 + k := fun k =>
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
    have hg := childFold_grantSteps (Msg := Msg) (⟨e, σ⟩ : Endpoint E) gs (wi.length + 2) [(⟨e, σ⟩ : Endpoint E).dual] (hlt 0) List.mem_cons_self
      (fun g hgs => ⟨fun hm => by
          rcases List.mem_cons.1 hm with hm | hm
          · exact hke g hgs (congrArg Endpoint.channel hm)
          · exact absurd hm List.not_mem_nil,
        fun g' hg' hm => hkg g hgs g' hg' (congrArg Endpoint.channel hm)⟩)
    have hqC : (⟨e, σ⟩ : Endpoint E).dual ∈ (Provider.childFold (⟨e, σ⟩ : Endpoint E) (wi.length + 1) (wi.length + 2) [(⟨e, σ⟩ : Endpoint E).dual] (grantSteps (⟨e, σ⟩ : Endpoint E) gs : List (LocalStep E C))) := (hg (⟨e, σ⟩ : Endpoint E).dual).2 (.inl List.mem_cons_self)
    have hρC : ρ.dual ∉ (⟨f, τ'.flip⟩ : Endpoint E) :: (Provider.childFold (⟨e, σ⟩ : Endpoint E) (wi.length + 1) (wi.length + 2) [(⟨e, σ⟩ : Endpoint E).dual] (grantSteps (⟨e, σ⟩ : Endpoint E) gs : List (LocalStep E C))) := by
      intro hm
      rcases List.mem_cons.1 hm with hm | hm
      · exact hρf (congrArg Endpoint.channel hm)
      rcases (hg ρ.dual).1 hm with hm | ⟨g, hgs, hm⟩
      · rcases List.mem_cons.1 hm with hm | hm
        · exact hρe (congrArg Endpoint.channel hm)
        · exact absurd hm List.not_mem_nil
      · exact hρg g hgs (congrArg Endpoint.channel hm)
    have hc : Provider.childHeld (⟨e, σ⟩ : Endpoint E) (wi.length + 1)
        (wi ++ W.provisioningSteps dk d' v e σ gs f τ' ρ m ++ [LocalStep.compute d']) =
        (⟨f, τ'.flip⟩ : Endpoint E) :: (Provider.childFold (⟨e, σ⟩ : Endpoint E) (wi.length + 1) (wi.length + 2) [(⟨e, σ⟩ : Endpoint E).dual] (grantSteps (⟨e, σ⟩ : Endpoint E) gs : List (LocalStep E C))) := by
      unfold Provider.childHeld
      rw [List.append_assoc, childFold_append,
        childFold_before _ _ 0 wi (by rw [Nat.zero_add]; exact Nat.le_succ _), Nat.zero_add]
      simp only [provisioningSteps, List.cons_append, List.append_assoc]
      rw [childFold_after _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _))]
      have e0 : Provider.childStep ([] : List (Endpoint E)) (LocalStep.compute (dk + v) : LocalStep E C) = [] := rfl
      rw [e0]
      show Provider.childFold (⟨e, σ⟩ : Endpoint E) (wi.length + 1) (wi.length + 1 + 1)
        (if wi.length + 1 = wi.length + 1 then [(⟨e, σ⟩ : Endpoint E).dual] else _) _ = _
      rw [if_pos rfl, childFold_append]
      exact childFold_handoverSteps (Nat.lt_of_lt_of_le (hlt 0) (Nat.le_add_right _ _)) hqC hρC
    rw [hc]
    constructor
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact .inr (.inr ⟨_, rfl, h⟩)
      rcases (hg r).1 h with h | ⟨g, hgs, h⟩
      · rcases List.mem_cons.1 h with h | h
        · exact .inl h
        · exact absurd h List.not_mem_nil
      · exact .inr (.inl ((mem_accessGrants_childEnd _ gs).2 ⟨g, hgs, h⟩))
    · rintro (h | h | ⟨hd, hh, h⟩)
      · exact List.mem_cons_of_mem _ ((hg r).2 (.inl (h ▸ List.mem_cons_self)))
      · exact List.mem_cons_of_mem _ ((hg r).2 (.inr ((mem_accessGrants_childEnd _ gs).1 h)))
      · cases hh; rw [h]; exact List.mem_cons_self

/-- The commit of a provisioning transition has the effect of contract P (C4.2): the spawn at
    `n₀ + 1`, the grants from `n₀ + 2`, the handover after them, and the child holding exactly
    its spawn end's dual, the grants' ends and its handover end. -/
theorem provisioning_effect {Λ Λk : LocalView E C} {wi : List (LocalStep E C)} {xk x' : List (Msg × Option (Endpoint E))}
    {v : C} {e : E} {σ : Sign} {gs : List (Endpoint E × E × Sign)} {f : E} {τ' : Sign} {ρ : Endpoint E}
    {m : Msg} (hwi : viewAfterSteps Λ wi = some Λk)
    (hρe : ρ.channel ≠ e) (hρg : ∀ g ∈ gs, ρ.channel ≠ g.2.1) (hρf : ρ.channel ≠ f)
    (hke : ∀ g ∈ gs, g.1.channel ≠ e) (hkg : ∀ g ∈ gs, ∀ g' ∈ gs, g.1.channel ≠ g'.2.1)
    (hprov : W.role.prov { Λk with data := W.enc xk + v } (some ρ) m v (gs.map (·.1)))
    (henv : ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) (some ⟨f, τ'.flip⟩)) :
    Provider.ProvisioningResult (ProvisioningEnvironment W.ρE) W.role m (some ρ) [⟨f, τ'⟩] Λ
      (wi ++ W.provisioningSteps (W.enc xk) (W.enc x') v e σ gs f τ' ρ m ++ [LocalStep.compute (W.enc x')])
      ((wi.length + 1) :: ((accessGrants (wi.length + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex]) ++
        [wi.length + 2 + 2 * gs.length, wi.length + 2 + 2 * gs.length + 1])) :=
  provisioningSteps_effect hwi hρe hρg hρf hke hkg hprov henv

/-! ## The external provisioning fragment -/

/-- The local legality of the external fragment: the child's channel and the grants'
    channels are fresh, so none of them is the channel of an endpoint the provider owns on
    the transition's view. -/
theorem externalProvisioningSteps_fresh {Λk : LocalView E C} {d v : C} {e : E} {σ : Sign} {gs : List (Endpoint E × E × Sign)}
    {c : C} {r : Option (LocalView E C)} {ℓ : C → C → Prop}
    (hp : LocalExecutionPath ℓ Λk (externalProvisioningSteps d v e σ gs ++ [LocalStep.compute c]) r) :
    ∀ r0, Λk.owned r0 → r0.channel ≠ e ∧ ∀ g ∈ gs, r0.channel ≠ g.2.1 := by
  simp only [externalProvisioningSteps, List.cons_append, LocalExecutionPath, applyLocalStep, LegalLocalStep] at hp
  obtain ⟨-, ⟨-, hsp⟩, hp⟩ := hp
  obtain ⟨Λ3, -, -, hown3⟩ := grantSteps_keep_owned _ gs hp
  exact fun r0 hr0 => ⟨fun he => hsp ⟨r0.sign, by rw [← he]; exact hr0⟩, (hown3 r0 (.inl hr0)).2⟩

/-- The external provisioning fragment, from any data `dk` (before) to `d'` (after), has the
    effect of contract P (C4.2) with `ρ = ext`: the spawn at `n₀ + 1`, the grants from
    `n₀ + 2`, no handover, `N = []`, and the child holding exactly its spawn end's dual and the
    grants' ends. -/
theorem externalProvisioningSteps_effect {Λ Λk : LocalView E C} {wi : List (LocalStep E C)} {dk d' : C}
    {v : C} {e : E} {σ : Sign} {gs : List (Endpoint E × E × Sign)} {m : Msg}
    (hwi : viewAfterSteps Λ wi = some Λk)
    (hke : ∀ g ∈ gs, g.1.channel ≠ e) (hkg : ∀ g ∈ gs, ∀ g' ∈ gs, g.1.channel ≠ g'.2.1)
    (hprov : W.role.prov { Λk with data := dk + v } none m v (gs.map (·.1)))
    (henv : ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) none) :
    Provider.ProvisioningResult (ProvisioningEnvironment W.ρE) W.role m none [] Λ
      (wi ++ externalProvisioningSteps dk v e σ gs ++ [LocalStep.compute d'])
      ((wi.length + 1) :: (accessGrants (wi.length + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex])) := by
  have hlw : wi ++ externalProvisioningSteps dk v e σ gs ++ [LocalStep.compute d'] =
      (wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]) ++ grantSteps (⟨e, σ⟩ : Endpoint E) gs ++
        [LocalStep.compute d'] := by
    simp [externalProvisioningSteps, List.append_assoc]
  have hAl : (wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]).length = wi.length + 2 := by simp
  refine ⟨wi.length + 1, (⟨e, σ⟩ : Endpoint E), v, accessGrants (wi.length + 2) gs, none,
    ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [getElem?_mid _ _ _ (by simp [externalProvisioningSteps])]; rfl
  · refine ⟨{ Λk with data := dk + v }, ?_, by rw [accessGrants_map_k]; exact hprov⟩
    rw [take_mid _ _ _ (by simp [externalProvisioningSteps]), viewAfterSteps_append, hwi]
    rfl
  · intro a ha
    rw [hlw]
    rw [← hAl] at ha
    obtain ⟨h1, h2, -⟩ := accessGrants_indices (⟨e, σ⟩ : Endpoint E) gs
      (wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]) [LocalStep.compute d'] a ha
    exact ⟨h1, h2⟩
  · rw [accessGrants_map_childEnd]; exact henv
  · intro j
    constructor
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · obtain ⟨a, ha, hj⟩ := List.mem_flatMap.1 h
        rcases List.mem_cons.1 hj with hj | hj
        · exact .inr (.inl ⟨a, ha, .inl hj⟩)
        rcases List.mem_cons.1 hj with hj | hj
        · exact .inr (.inl ⟨a, ha, .inr hj⟩)
        · exact absurd hj List.not_mem_nil
    · rintro (h | ⟨a, ha, h | h⟩ | ⟨hd, hh, -⟩)
      · rw [h]; exact List.mem_cons_self
      · rw [h]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha, List.mem_cons_self⟩)
      · rw [h]
        exact List.mem_cons_of_mem _
          (List.mem_flatMap.2 ⟨a, ha, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      · cases hh
  · intro r
    have hlt : ∀ k, wi.length + 1 < wi.length + 2 + k := fun k =>
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
    have hg := childFold_grantSteps (Msg := Msg) (⟨e, σ⟩ : Endpoint E) gs (wi.length + 2)
      [(⟨e, σ⟩ : Endpoint E).dual] (hlt 0) List.mem_cons_self
      (fun g hgs => ⟨fun hm => by
          rcases List.mem_cons.1 hm with hm | hm
          · exact hke g hgs (congrArg Endpoint.channel hm)
          · exact absurd hm List.not_mem_nil,
        fun g' hg' hm => hkg g hgs g' hg' (congrArg Endpoint.channel hm)⟩)
    have hc : Provider.childHeld (⟨e, σ⟩ : Endpoint E) (wi.length + 1)
        (wi ++ externalProvisioningSteps dk v e σ gs ++ [LocalStep.compute d']) =
        Provider.childFold (⟨e, σ⟩ : Endpoint E) (wi.length + 1) (wi.length + 2)
          [(⟨e, σ⟩ : Endpoint E).dual] (grantSteps (⟨e, σ⟩ : Endpoint E) gs : List (LocalStep E C)) := by
      unfold Provider.childHeld
      rw [List.append_assoc, childFold_append,
        childFold_before _ _ 0 wi (by rw [Nat.zero_add]; exact Nat.le_succ _), Nat.zero_add]
      simp only [externalProvisioningSteps, List.cons_append, List.append_assoc]
      rw [childFold_after _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _))]
      have e0 : Provider.childStep ([] : List (Endpoint E)) (LocalStep.compute (dk + v) : LocalStep E C) = [] := rfl
      rw [e0]
      show Provider.childFold (⟨e, σ⟩ : Endpoint E) (wi.length + 1) (wi.length + 1 + 1)
        (if wi.length + 1 = wi.length + 1 then [(⟨e, σ⟩ : Endpoint E).dual] else _) _ = _
      rw [if_pos rfl, childFold_append]
      rw [childFold_after _ _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (hlt 0) (Nat.le_add_right _ _)))]
      rfl
    rw [hc]
    constructor
    · intro h
      rcases (hg r).1 h with h | ⟨g, hgs, h⟩
      · rcases List.mem_cons.1 h with h | h
        · exact .inl h
        · exact absurd h List.not_mem_nil
      · exact .inr (.inl ((mem_accessGrants_childEnd _ gs).2 ⟨g, hgs, h⟩))
    · rintro (h | h | ⟨hd, hh, -⟩)
      · exact (hg r).2 (.inl (h ▸ List.mem_cons_self))
      · exact (hg r).2 (.inr ((mem_accessGrants_childEnd _ gs).1 h))
      · cases hh

/-- The witness's external provisioning has the effect of C4.2 with `ρ = ext` (approved
    2026-12-07: contract P does not constrain external provisioning; this witness does):
    an intake reaching `Λk`, then the external fragment for an external job, legal from
    `Λk`, with the access endpoints owned, `Prov` with `ρ = ext` and the environment clause
    with no handover end, give the existing `ProvisioningEffect` with no handover and
    `N = []`. With `provisioning_correctness` this gives V-1/V-2 for the child. -/
theorem external_provisioning_effect {Λ Λk : LocalView E C} {wi : List (LocalStep E C)} {dk d' : C}
    {v : C} {e : E} {σ : Sign} {gs : List (Endpoint E × E × Sign)} {m : Msg} {r : Option (LocalView E C)}
    {ℓ : C → C → Prop} (hwi : viewAfterSteps Λ wi = some Λk)
    (hp : LocalExecutionPath ℓ Λk (externalProvisioningSteps dk v e σ gs ++ [LocalStep.compute d']) r)
    (hG : ∀ g ∈ gs, Λk.owned g.1)
    (hprov : W.role.prov { Λk with data := dk + v } none m v (gs.map (·.1)))
    (henv : ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) none) :
    Provider.ProvisioningResult (ProvisioningEnvironment W.ρE) W.role m none [] Λ
      (wi ++ externalProvisioningSteps dk v e σ gs ++ [LocalStep.compute d'])
      ((wi.length + 1) :: (accessGrants (wi.length + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex])) :=
  externalProvisioningSteps_effect hwi (fun g hgs => ((externalProvisioningSteps_fresh hp) g.1 (hG g hgs)).1)
    (fun g hgs => ((externalProvisioningSteps_fresh hp) g.1 (hG g hgs)).2) hprov henv

/-! ## Validity as an SEM program (C9 clauses 2–4) -/

/-- Changing the data of two agreeing views keeps them agreeing. -/
theorem agree_with_data {Λ1 Λ2 : LocalView E C} (h : Λ1.Agree Λ2) (d : C) :
    ({ Λ1 with data := d } : LocalView E C).Agree { Λ2 with data := d } :=
  ⟨rfl, h.owned, h.incoming⟩

/-- The policies of a provider role read only what a Worker observes (`LocalView.Agree`). -/
structure Observable (W : GenericProvider E Msg) : Prop where
  accepts : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ p μ, W.role.accepts Λ1 p μ → W.role.accepts Λ2 p μ
  prov : ∀ Λ1 Λ2 : LocalView E C, Λ1.Agree Λ2 → ∀ r m v ks, W.role.prov Λ1 r m v ks → W.role.prov Λ2 r m v ks

/-- C9 validity of the provider witness: the encoding decodes and is typed, the policies are
    observable, and `Prov` allows only typed initial data. -/
theorem wellFormed (hget : ∀ x, W.get (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : W.Observable)
    (hinit : ∀ Λ r m v ks, W.role.prov Λ r m v ks → TypedInitialData I v) : (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree := by
    rintro Λ1 Λ2 hA x e x' (⟨p, μ, rfl, h | ⟨hr, ha, hx⟩⟩ | h)
    · exact .inl ⟨p, μ, rfl, .inl h⟩
    · exact .inl ⟨p, μ, rfl, .inr ⟨hr, hobs.accepts _ _ hA _ _ ha, hx⟩⟩
    · exact .inr h
  t_agree := by
    rintro Λ1 Λ2 hA x o x' (⟨m, ρ, hx, h | h | ⟨v, e, σ, gs, f, τ', ho, hG, hp, henv, ho'⟩⟩ |
      ⟨m, hx, h | ⟨v, e, σ, gs, hG, hp, henv, ho'⟩⟩)
    · exact .inl ⟨m, ρ, hx, .inl h⟩
    · exact .inl ⟨m, ρ, hx, .inr (.inl h)⟩
    · exact .inl ⟨m, ρ, hx, .inr (.inr ⟨v, e, σ, gs, f, τ', (hA.owned ρ).1 ho,
        fun g hg => (hA.owned g.1).1 (hG g hg),
        hobs.prov _ _ (agree_with_data hA _) _ _ _ _ hp, henv, ho'⟩)⟩
    · exact .inr ⟨m, hx, .inl h⟩
    · exact .inr ⟨m, hx, .inr ⟨v, e, σ, gs, fun g hg => (hA.owned g.1).1 (hG g hg),
        hobs.prov _ _ (agree_with_data hA _) _ _ _ _ hp, henv, ho'⟩⟩
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro Λ x o x' v' e' σ' (⟨m, ρ, -, h | h | ⟨v, e, σ, gs, f, τ', -, -, hp, -, rfl⟩⟩ |
      ⟨m, -, h | ⟨v, e, σ, gs, -, hp, -, rfl⟩⟩) hs
    · subst h; exact absurd hs List.not_mem_nil
    · subst h; simp [refusalSteps] at hs
    · simp only [provisioningSteps, handoverSteps, List.mem_cons, List.mem_append, List.mem_nil_iff,
        or_false] at hs
      rcases hs with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · cases h1
      · injection h1 with h1; subst h1; exact hinit _ _ _ _ _ hp
      · rcases mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
      all_goals cases h1
    · subst h; exact absurd hs List.not_mem_nil
    · simp only [externalProvisioningSteps, List.mem_cons] at hs
      rcases hs with h1 | h1 | h1
      · cases h1
      · injection h1 with h1; subst h1; exact hinit _ _ _ _ _ hp
      · rcases mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
  no_read := by
    rintro Λ x o x' p u v' (⟨m, ρ, -, h | h | ⟨v, e, σ, gs, f, τ', -, -, -, -, rfl⟩⟩ |
      ⟨m, -, h | ⟨v, e, σ, gs, -, -, -, rfl⟩⟩) hs
    · subst h; exact absurd hs List.not_mem_nil
    · subst h; simp [refusalSteps] at hs
    · simp only [provisioningSteps, handoverSteps, List.mem_cons, List.mem_append, List.mem_nil_iff,
        or_false] at hs
      rcases hs with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · cases h1
      · cases h1
      · rcases mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
      all_goals cases h1
    · subst h; exact absurd hs List.not_mem_nil
    · simp only [externalProvisioningSteps, List.mem_cons] at hs
      rcases hs with h1 | h1 | h1
      · cases h1
      · cases h1
      · rcases mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2

/-! ## Conformance to contract P -/

/-- The answer messages of the witness are the protocol's answers: `ok N` and `refused`. -/
structure ProtocolAnswers (W : GenericProvider E Msg) : Prop where
  ok : ∀ m N, W.π.ans (W.okMsg m N) = some (m, .ok N)
  refused : ∀ m, W.π.ans (W.refusalMsg m) = some (m, .refused)

/-- X1 for the provider witness: on a linked history of its commits from an empty queue,
    every ok-answer to one of its requests is grounded in an accepted read of that request
    (acceptance at intake) and in a commit with the effect of contract P (eligibility and
    `Prov` at execution, with the access grants and the handover). -/
theorem answers_grounded (hans : W.ProtocolAnswers) (hget : ∀ x, W.get (W.enc x) = some x) {d0 : C}
    (h0 : W.get d0 = some []) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    AnswersGrounded W.π W.role.isRequest W.role.accepts
      (fun m cb N Λ lw S => Provider.ProvisioningResult (ProvisioningEnvironment W.ρE) W.role m
        (some cb) N Λ lw S) h := by
  intro mo cb m N ⟨⟨d, v, hst, hcnt⟩, hans'⟩ _
  cases hk : h[mo.step.1]? with
  | none => simp [stepAt, hk] at hst
  | some c =>
  have hs : c.steps[mo.step.2]? = some (LocalStep.write cb d v) := by simpa [stepAt, hk] using hst
  obtain ⟨x, hx, hj⟩ := jobsRead_invariant hget h0 hl hB mo.step.1 c hk
  have hne : c.steps ≠ [] := fun he => by rw [he] at hs; simp at hs
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ :=
    GenericProvider.commit_shape (hB c (List.mem_of_getElem? hk)) hne
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  obtain ⟨hwi, hnw, -, -, -⟩ := intake_facts hi
  have hjk := jobsRead_intake hk (by rw [hw, List.append_assoc]) hi hj
  have hmem : LocalStep.write cb d v ∈ c.steps := List.mem_of_getElem? hs
  rw [hw] at hmem
  rcases List.mem_append.1 hmem with hmem | hmem
  · rcases List.mem_append.1 hmem with hmem | hmem
    · exact absurd hmem (hnw cb d v)
    · rcases ht with ⟨rfl, -⟩ | ⟨m0, ρ, hxk, rfl | rfl | ⟨v', e, σ, gs, f, τ', hown, hG, hprov, henv, rfl⟩⟩ |
          ⟨m0, hxk, rfl | ⟨v', e, σ, gs, hG, hprov, henv, rfl⟩⟩
      · cases hmem
      · cases hmem
      · simp only [refusalSteps, List.mem_cons, LocalStep.write.injEq, List.mem_nil_iff, or_false,
          reduceCtorEq, false_or] at hmem
        obtain ⟨-, -, rfl⟩ := hmem
        rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt), hans.refused] at hans'
        cases hans'
      · have hmem' : LocalStep.write cb d v = (LocalStep.write ρ (W.enc x')
            (MessageMultiset.single (W.okMsg m0 [⟨f, τ'⟩])) : LocalStep E C) := by
          simp only [provisioningSteps, handoverSteps, List.mem_cons, List.mem_append, List.mem_nil_iff,
            or_false] at hmem
          rcases hmem with h1 | h1 | h1 | h1 | h1 | h1 | h1
          · cases h1
          · cases h1
          · rcases mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
          · cases h1
          · cases h1
          · cases h1
          · exact h1
        injection hmem' with hcb hd hv
        subst hcb hv
        rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt), hans.ok] at hans'
        injection hans' with hans'
        injection hans' with hm hN
        injection hN with hN
        subst hm hN
        obtain ⟨ro, hlt, hr, hmsg, Λr, hv, hacc⟩ :=
          hjk (m0, some cb) (by rw [hxk]; exact List.mem_cons_self) cb rfl
        have hle : ro.step.1 ≤ mo.step.1 := Nat.le_of_lt_succ hlt
        refine ⟨ro, hr, hmsg, hle, ⟨Λr, hv, hacc⟩, mo.step.1, c,
          (wi.length + 1) :: ((accessGrants (wi.length + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex]) ++
            [wi.length + 2 + 2 * gs.length, wi.length + 2 + 2 * gs.length + 1]),
          hle, Nat.le_refl _, hk, ?_⟩
        have hp := localExecutionPath_suffix (by rw [hw, List.append_assoc] at hlx; exact hlx.2) hwi
        obtain ⟨hfr, hff⟩ := provisioningSteps_fresh hp hown hG
        rw [hw]
        exact provisioning_effect hwi (hfr _ hown).1 (hfr _ hown).2 hff
          (fun g hgs => (hfr g.1 (hG g hgs)).1) (fun g hgs => (hfr g.1 (hG g hgs)).2) hprov henv
      · cases hmem
      · simp only [externalProvisioningSteps, List.mem_cons, reduceCtorEq, false_or] at hmem
        rcases mem_grantSteps hmem with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
  · simp at hmem

/-- C4.2 (contract P) for the provider witness, on a linked history of its commits from an
    empty queue, when the protocol keeps `Stop` out of its requests. -/
theorem satisfies_contract (hans : W.ProtocolAnswers) (hstop : StopReserved W.π W.role.isRequest)
    (hget : ∀ x, W.get (W.enc x) = some x) {d0 : C} (h0 : W.get d0 = some [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    Provider.Contract W.π W.ρE W.role h :=
  ⟨answers_grounded hans hget h0 hl hB, hstop⟩

end GenericProvider

/-! ## Run-level corollary -/

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- A property of every commit of `cre` under its right holds of every retained commit, at
    every point of the trace (restores only drop commits). -/
theorem historyFrom_all {E1 Cc : Type} [CommMonoid Cc] {P : LocalView E1 Cc → List (LocalStep E1 Cc) → Prop} {cre : ExecutorIdentity U} :
    ∀ (tr : List (TraceStep Wk X U E1 Cc)) (j : Nat) (h : List (CommittedExecution E1 Cc)),
      (∀ c ∈ h, P c.view c.steps) →
      (∀ st ∈ tr, ∀ a rid n lw r, st.label = .commit cre a rid n lw → st.pre.right cre = some r →
        P r.view lw) →
      ∀ c ∈ historyFrom cre j h tr, P c.view c.steps
  | [], _, _, hh, _ => hh
  | st :: tr, j, h, hh, hc => by
    refine historyFrom_all tr (j + 1) _ ?_ (fun st' hs => hc st' (List.mem_cons_of_mem _ hs))
    unfold historyStep
    split
    · rename_i c a rid n lw hl
      by_cases hce : c = cre
      · subst hce
        rw [if_pos rfl]
        cases hr : st.pre.right c with
        | none => exact hh
        | some r =>
          intro c' hc'
          rcases List.mem_append.1 hc' with hc' | hc'
          · exact hh c' hc'
          · rw [List.mem_singleton] at hc'; subst hc'
            exact hc st List.mem_cons_self a rid n lw r hl hr
      · rw [if_neg hce]; exact hh
    · intro c' hc'; exact hh c' (List.mem_filter.1 hc').1
    · exact hh

/-- Conformance throughout a trace, from conformance of each commit of `cre` under its right. -/
theorem satisfiedThroughout_of_commits {P : LocalView (ChannelName E0 X) (MessageMultiset Msg) → List (LocalStep (ChannelName E0 X) (MessageMultiset Msg)) → Prop}
    {cre : ExecutorIdentity U} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hc : ∀ st ∈ tr, ∀ a rid n lw r, st.label = .commit cre a rid n lw → st.pre.right cre = some r →
      P r.view lw) :
    SatisfiedThroughout (fun h => ∀ c ∈ h, P c.view c.steps) cre tr := fun t _ =>
  historyFrom_all (tr.take t) 0 [] (fun _ h => absurd h List.not_mem_nil)
    (fun st hs => hc st (List.mem_of_mem_take hs))

/-- Along a trace whose transitions only extend the journal (no restore), the journal at an
    earlier point is a prefix of the journal at a later one. -/
theorem stateFrom_journal_prefix {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} :
    ∀ (s : DEMState Wk X U (ChannelName E0 X) (MessageMultiset Msg)) (tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))),
      TraceFrom ℓ M0 s tr → (∀ st ∈ tr, st.pre.k.J <+: st.post.k.J) →
      ∀ t t', t ≤ t' → (stateFrom s tr t).k.J <+: (stateFrom s tr t').k.J
  | _, [], _, _, _, _, _ => List.prefix_refl _
  | s, st :: tr, _, hp, 0, 0, _ => List.prefix_refl _
  | s, st :: tr, ⟨h0, _, htr⟩, hp, 0, t' + 1, _ => by
    have ih := stateFrom_journal_prefix st.post tr htr (fun st' hs => hp st' (List.mem_cons_of_mem _ hs))
      0 t' (Nat.zero_le _)
    show s.k.J <+: (stateFrom st.post tr t').k.J
    rw [← h0]
    exact (hp st List.mem_cons_self).trans (by cases tr <;> exact ih)
  | s, st :: tr, ⟨_, _, htr⟩, hp, t + 1, t' + 1, h =>
    stateFrom_journal_prefix st.post tr htr (fun st' hs => hp st' (List.mem_cons_of_mem _ hs))
      t t' (Nat.le_of_succ_le_succ h)

/-- Creation data read from a journal stays in every extension of it. -/
theorem creData_prefix {E1 Cc : Type} [CommMonoid Cc] {M0 : RawState4 U E1 Cc} {J J' : List (Record U E1 Cc)}
    (hp : J <+: J') {c : ExecutorIdentity U} {d : Cc} (h : creationData M0 J c = some d) : creationData M0 J' c = some d := by
  obtain ⟨L, rfl⟩ := hp
  cases c with
  | initial a => exact h
  | allocated g i n =>
    simp only [creationData] at h ⊢
    cases hj : J[i - 1]? with
    | none => rw [hj] at h; cases h
    | some j =>
      rw [hj] at h
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]
      exact h

/-- C4.2 along a Core run: a provider executor `cre` whose commits follow the witness
    (conformance, a Worker contract, SEM S3) and whose creation data decode to an empty queue
    satisfies contract P on its retained history at every prefix of the run, restores
    included. -/
theorem GenericProvider.satisfies_contract_throughout {W : GenericProvider (ChannelName E0 X) Msg}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hans : W.ProtocolAnswers)
    (hstop : StopReserved W.π W.role.isRequest) (hget : ∀ x, W.get (W.enc x) = some x)
    {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d → W.get d = some [])
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) cre tr) :
    SatisfiedThroughout (Provider.Contract W.π W.ρE W.role) cre tr := by
  intro t ht
  have hl := retained_linked hrun hv t ht cre
  cases hh : retainedHistory cre (tr.take t) with
  | nil =>
    exact ⟨answers_grounded_of_no_answer fun mo _ _ _ _ ⟨⟨_, _, hst, _⟩, _⟩ => by
      simp [stepAt] at hst, hstop⟩
  | cons c h' =>
    rw [hh] at hl
    have hd := hl.1
    have hB' := hB t ht
    rw [hh] at hB'
    exact GenericProvider.satisfies_contract hans hstop hget (hinit t ht _ hd) (hd ▸ hl) hB'

end Run

end Witness

end Entelia.Core
