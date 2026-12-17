/-
  Entelia-SEL — Witness: the Session Provider (`spec/sel.md`: the Session Provider)

  A Standard Program that conforms to Core's contract P (the provider contract) for the Session
  Provider's role (`SessionProvider.role`), whose every spawn has the Session Provider's effect
  obligation (`SessionProvider.ProvisioningEffect`: the provider contract's effect with
  `Prov_Session`, `TableGranted` and `AdminInitial`), and which carries out the rest of the Session
  Provider's initialization: request a User executor, deliver its environment, move the admin end,
  leave.

  Reuse of Core: the provisioning fragments (`provisioningSteps`, `externalProvisioningSteps`,
  `refusalSteps`, `grantSteps`) and their effect and freshness lemmas are Core's Generic
  Provider witness's, with the Session policy as its role (`base`). The queue invariant is
  Core's `JobsRead`. Only the state differs: this witness also keeps the sessions it is
  initializing, so its intake and queue lemmas are restated for that state.

  Choices of this witness, not SEL requirements:
  * Core's provider witness behaviour for session requests: acceptance at intake (the request is a
    session request), eligibility at execution (`Prov_Session` with the access endpoints and `ρ`
    owned on the transition's view), refusal by a written refusal or by dropping, one job per
    transition, first in first out; external session requests provisioned with no handover and no
    answer (the shape of Core's external provisioning run);
  * at the spawn of a session registry `R`, the table is linked to the grants
    (`TableFromGrants`, which gives `TableGranted`) and `R`'s initial admin ends are its spawn
    end (`AdminInitial`); the provider records the session `(e⁺, u, ρ)`;
  * steps 2–5 of the initialization as three later transitions: a request for a User executor for
    `u`, tagged with `e⁺`, through the configured User Provider endpoint; the User Provider's answer
    with `U`'s end `g`, read through that endpoint for the request recorded, is noted at intake;
    then one commit dups across `e⁺` (creating `f⁺` at the provider and `f⁻` at `R`), moves `f⁺`
    over `g`, writes `env(f⁺)` through `g`, moves `e⁺` over `g`, and moves `g` over itself (external
    request: `U` then owns both ends) or over `ρ` (channel request), and forgets the session.
  The User Provider's answer is trusted as the User Provider's (its contract P, with counterparts
  and handover) and `U`'s acceptance of its environment is `U`'s: composition matters for the
  realization runs.
-/

import Entelia.SEL.Witness.Tool
import Entelia.SEL.Session
import Entelia.Core.Witness.GenericProvider

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.TypedProgram Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg K Usr Cl Q Nm Dsc : Type} [DecidableEq E] [DecidableEq Msg] [DecidableEq Nm]

local notation "C" => MessageMultiset Msg

/-- The stage of a session being initialized: provisioned, User executor requested, `U`'s
    end `g` received. -/
inductive SessionStage (E : Type) where
  | fresh
  | requested
  | answered (g : Endpoint E)

/-- A session being initialized: the provider's end `e⁺` of the registry's spawn channel, the
    principal, the requester (`none`: an external request) and the stage. -/
structure SessionEntry (E Usr : Type) where
  admin : Endpoint E
  principal : Usr
  requester : Option (Endpoint E)
  stage : SessionStage E

/-- The Session Provider witness's state: the job queue (Core's), the sessions being
    initialized, and the configured User Provider endpoint. -/
structure SessionProviderState (E Msg Usr : Type) where
  jobs : List (Msg × Option (Endpoint E))
  sessions : List (SessionEntry E Usr)
  userProvider : Endpoint E

/-- The parameters of the Session Provider witness: the Session Provider's policy, the
    protocol and its answers, the User executor request tagged with `e⁺` and the decoder of the
    User Provider's answer (the request answered and `U`'s end), the environment message, and
    the state encoding. -/
structure SessionProviderWitness (E Msg K Usr Cl Q Nm Dsc : Type) where
  provider : SessionProvider E Msg K Usr Cl Q Nm Dsc
  π : Protocol E Msg
  okMessage : Msg → List (Endpoint E) → Msg
  refusalMessage : Msg → Msg
  userRequest : Usr → Endpoint E → Msg
  userAnswer : Msg → Option (Msg × Endpoint E)
  envMessage : Endpoint E → Msg
  enc : SessionProviderState E Msg Usr → MessageMultiset Msg
  decode : MessageMultiset Msg → Option (SessionProviderState E Msg Usr)

namespace SessionProviderWitness

variable (W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc)

/-- Core's provider witness with the Session policy as its role: only its fragments and their
    effect lemmas are used (its queue encoding is not). -/
def base : GenericProvider E Msg where
  π := W.π
  role := W.provider.role
  ρE := W.provider.ρE
  okMsg := W.okMessage
  refusalMsg := W.refusalMessage
  enc _ := 0
  get _ := none

/-- The table of the child's data is linked to the grants `gs`: each entry `(n, f)` is the
    child's end of a grant across `D_SP(n)`. -/
def TableFromGrants (v : C) (gs : List (Endpoint E × E × Sign)) : Prop :=
  ∀ u c T, W.provider.sessionInit v = some (u, c, T) → ∀ n f, (n, f) ∈ T →
    ∃ g ∈ gs, W.provider.names.lookup n = some g.1 ∧ f = grantEnd g

/-- A request written through `p`. -/
def requestSteps (d' : C) (p : Endpoint E) (μ : Msg) : List (LocalStep E C) :=
  [.compute (d' + MessageMultiset.single μ), .write p d' (MessageMultiset.single μ)]

/-- Steps 3–5 of the Session Provider's initialization: dup across `e⁺ = a` allocating `⟨f, τ⟩`,
    move it over `g`, write `env(⟨f, τ⟩)` through `g`, move `a` over `g`, move `g` over itself or
    over `ρ`. -/
def finishSteps (d' : C) (a g : Endpoint E) (f : E) (τ : Sign) (r : Option (Endpoint E)) : List (LocalStep E C) :=
  [.duplicate a f τ, .transfer ⟨f, τ⟩ g, .compute (d' + MessageMultiset.single (W.envMessage ⟨f, τ⟩)),
    .write g d' (MessageMultiset.single (W.envMessage ⟨f, τ⟩)), .transfer a g, .transfer g (r.getD g)]

/-- The transitions: the head job (Core's provisioning, refusal or drop, with the Session
    conditions at the spawn and the session recorded), a User executor request for a fresh
    session, or the finishing commit of an answered session. -/
def Transition (Λ : LocalView E C) (x : SessionProviderState E Msg Usr) (o : List (LocalStep E C))
    (x' : SessionProviderState E Msg Usr) : Prop :=
  (∃ m ρ rest, x.jobs = (m, some ρ) :: rest ∧
    ((o = [] ∧ x' = { x with jobs := rest }) ∨
     (x' = { x with jobs := rest } ∧ o = W.base.refusalSteps (W.enc x') ρ m) ∨
     ∃ v e σ gs f τ k u c, Λ.owned ρ ∧ (∀ g ∈ gs, Λ.owned g.1) ∧
       W.provider.role.prov { Λ with data := W.enc x + v } (some ρ) m v (gs.map (·.1)) ∧
       ProvisioningEnvironment W.provider.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) (some ⟨f, τ.flip⟩) ∧
       W.TableFromGrants v gs ∧ W.provider.AdminInitial v ⟨e, σ⟩ ∧
       W.provider.sessionRequest m = some k ∧ W.provider.authorization.auth k = some (u, c) ∧
       x' = { x with jobs := rest, sessions := ⟨⟨e, σ⟩, u, some ρ, .fresh⟩ :: x.sessions } ∧
       o = W.base.provisioningSteps (W.enc x) (W.enc x') v e σ gs f τ ρ m)) ∨
  (∃ m rest, x.jobs = (m, none) :: rest ∧
    ((o = [] ∧ x' = { x with jobs := rest }) ∨
     ∃ v e σ gs k u c, (∀ g ∈ gs, Λ.owned g.1) ∧
       W.provider.role.prov { Λ with data := W.enc x + v } none m v (gs.map (·.1)) ∧
       ProvisioningEnvironment W.provider.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) none ∧
       W.TableFromGrants v gs ∧ W.provider.AdminInitial v ⟨e, σ⟩ ∧
       W.provider.sessionRequest m = some k ∧ W.provider.authorization.auth k = some (u, c) ∧
       x' = { x with jobs := rest, sessions := ⟨⟨e, σ⟩, u, none, .fresh⟩ :: x.sessions } ∧
       o = GenericProvider.externalProvisioningSteps (W.enc x) v e σ gs)) ∨
  (∃ pre s post, x.sessions = pre ++ s :: post ∧ s.stage = .fresh ∧
    x' = { x with sessions := pre ++ { s with stage := .requested } :: post } ∧
    o = requestSteps (W.enc x') x.userProvider (W.userRequest s.principal s.admin)) ∨
  (∃ pre s post g f τ, x.sessions = pre ++ s :: post ∧ s.stage = .answered g ∧
    x' = { x with sessions := pre ++ post } ∧ o = W.finishSteps (W.enc x') s.admin g f τ s.requester)

/-- The handlers: a channel request is queued if it is a session request (acceptance at
    intake) or ignored; the User Provider's answer to a recorded request, read through the
    configured endpoint, notes `U`'s end; an external session request is queued. -/
def Handler (Λ : LocalView E C) (x : SessionProviderState E Msg Usr) (e : IncomingEvent E C Msg)
    (x' : SessionProviderState E Msg Usr) : Prop :=
  (∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨
     (W.provider.role.isRequest μ ∧ W.provider.role.accepts Λ p μ ∧ x' = { x with jobs := x.jobs ++ [(μ, some p)] }) ∨
     ∃ g pre s post, p = x.userProvider ∧ W.userAnswer μ = some (W.userRequest s.principal s.admin, g) ∧
       x.sessions = pre ++ s :: post ∧ s.stage = .requested ∧
       x' = { x with sessions := pre ++ { s with stage := .answered g } :: post })) ∨
  ∃ m, e = .external m ∧ x' = { x with jobs := x.jobs ++ [(m, none)] }

/-- The Session Provider witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := SessionProviderState E Msg Usr
  Control := Unit
  control _ := ()
  Input := Msg
  dec := W.decode
  enc := W.enc
  Init x := x.jobs = [] ∧ x.sessions = []
  Admit _ _ e := (∃ p μ, e = .channel p (MessageMultiset.single μ)) ∨
    ∃ m, e = .external m ∧ W.provider.role.isRequest m
  H := W.Handler
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end SessionProviderWitness

/-! ## Intake and commit shape -/

namespace SessionProviderWitness

variable {W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- What an intake of the witness does: it reaches its last view by reads and computes only;
    it keeps the User Provider endpoint; and it only appends jobs, each a channel job from a
    read of its single message, accepted on the view at that read, or an external session
    request. -/
structure IntakeFacts (W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc) (Λ : LocalView E C)
    (x : SessionProviderState E Msg Usr) (wi : List (LocalStep E C)) (Λk : LocalView E C)
    (xk : SessionProviderState E Msg Usr) : Prop where
  view : viewAfterSteps Λ wi = some Λk
  steps : ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d
  userProvider : xk.userProvider = x.userProvider
  jobs : ∃ new, xk.jobs = x.jobs ++ new ∧ ∀ j ∈ new,
    (∃ ρ, j.2 = some ρ ∧ ∃ (i : Nat), ∃ u Λr, i < wi.length ∧
      wi[i]? = some (.read ρ u (MessageMultiset.single j.1)) ∧ viewAfterSteps Λ (wi.take i) = some Λr ∧
      W.provider.role.isRequest j.1 ∧ W.provider.role.accepts Λr ρ j.1) ∨
    (j.2 = none ∧ W.provider.role.isRequest j.1)

theorem intake_facts {Λ : LocalView E C} {x : SessionProviderState E Msg Usr} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : SessionProviderState E Msg Usr} {evs : List (IncomingEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi Λk xk := by
  refine StandardProgram.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi Λk xk) ?_ ?_ ?_ hi
  · intro Λ x
    exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, rfl, [], (List.append_nil _).symm,
      fun _ h => absurd h List.not_mem_nil⟩
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨h1, h2, h3, new, hxk, hnew⟩ := ih
    obtain ⟨p', μ, he, hx1⟩ | ⟨_, he, _⟩ := hh
    rotate_left
    · cases he
    injection he with hp hm
    subst hp hm
    have hst : ∀ s ∈ (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w),
        (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d := by
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .inl ⟨_, _, _, rfl⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .inr ⟨_, rfl⟩
      · exact h2 s hs
    have shift : ∀ j ∈ new,
        (∃ ρ, j.2 = some ρ ∧ ∃ (i : Nat), ∃ u' Λr,
          i < (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w).length ∧
          (LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w)[i]? =
            some (.read ρ u' (MessageMultiset.single j.1)) ∧
          viewAfterSteps Λ ((LocalStep.read p u (MessageMultiset.single μ) :: LocalStep.compute ((W.program I τ).enc x1) :: w).take i) =
            some Λr ∧ W.provider.role.isRequest j.1 ∧ W.provider.role.accepts Λr ρ j.1) ∨
        (j.2 = none ∧ W.provider.role.isRequest j.1) := by
      intro j hj
      rcases hnew j hj with ⟨ρ, hρ, i, u', Λr, hlt, hi', hv, hreq, hacc⟩ | hext
      · refine .inl ⟨ρ, hρ, i + 2, u', Λr, Nat.add_lt_add_right hlt 2, hi', ?_, hreq, hacc⟩
        rw [List.take_succ_cons, List.take_succ_cons]
        exact hv
      · exact .inr hext
    rcases hx1 with rfl | ⟨hreq, hacc, rfl⟩ | ⟨g, pre, s, post, -, -, -, -, rfl⟩
    · exact ⟨h1, hst, h3, new, hxk, shift⟩
    · refine ⟨h1, hst, h3, (μ, some p) :: new, ?_, fun j hj => ?_⟩
      · rw [hxk]; exact List.append_assoc (α := Msg × Option (Endpoint E)) x.jobs [(μ, some p)] new
      rcases List.mem_cons.1 hj with rfl | hj
      · exact .inl ⟨p, rfl, 0, u, Λ, Nat.zero_lt_succ _, rfl, rfl, hreq, hacc⟩
      · exact shift j hj
    · exact ⟨h1, hst, h3, new, hxk, shift⟩
  · intro Λ x x1 i w Λk xk evs ha hh _ ih
    obtain ⟨h1, h2, h3, new, hxk, hnew⟩ := ih
    obtain ⟨_, _, he, _⟩ | ⟨m, he, rfl⟩ := hh
    · cases he
    injection he with hm
    subst hm
    have hreq : W.provider.role.isRequest i := by
      obtain ⟨_, _, he'⟩ | ⟨m', he', hr⟩ := ha
      · cases he'
      · injection he' with he'; subst he'; exact hr
    refine ⟨h1, fun s hs => ?_, h3, ((i : Msg), (none : Option (Endpoint E))) :: new, ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact .inr ⟨_, rfl⟩
      · exact h2 s hs
    · rw [hxk]; exact List.append_assoc (α := Msg × Option (Endpoint E)) x.jobs [((i : Msg), none)] new
    rcases List.mem_cons.1 hj with rfl | hj
    · exact .inr ⟨rfl, hreq⟩
    rcases hnew j hj with ⟨ρ, hρ, k, u', Λr, hlt, hi', hv, hreq', hacc⟩ | hext
    · refine .inl ⟨ρ, hρ, k + 1, u', Λr, Nat.add_lt_add_right hlt 1, hi', ?_, hreq', hacc⟩
      rw [List.take_succ_cons]
      exact hv
    · exact .inr hext

theorem intake_no_terminate {Λ : LocalView E C} {x : SessionProviderState E Msg Usr} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : SessionProviderState E Msg Usr} (F : W.IntakeFacts Λ x wi Λk xk) :
    LocalStep.terminate ∉ wi := fun h => by
  rcases F.steps _ h with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'

/-- No transition of the witness ends the executor. -/
theorem terminate_not_mem_transition {Λk : LocalView E C} {xk x' : SessionProviderState E Msg Usr}
    {o : List (LocalStep E C)} (ht : W.Transition Λk xk o x') : LocalStep.terminate ∉ o := by
  rcases ht with ⟨m, ρ, rest, -, ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩⟩ |
      ⟨m, rest, -, ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, rfl⟩⟩ |
      ⟨_, _, _, -, -, -, rfl⟩ | ⟨_, _, _, _, _, _, -, -, -, rfl⟩
  · exact List.not_mem_nil
  · simp [GenericProvider.refusalSteps]
  · intro hterm
    simp only [GenericProvider.provisioningSteps, GenericProvider.handoverSteps, List.mem_cons, List.mem_append,
      reduceCtorEq, false_or, or_false, List.mem_nil_iff] at hterm
    rcases GenericProvider.mem_grantSteps hterm with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
  · exact List.not_mem_nil
  · intro hterm
    simp only [GenericProvider.externalProvisioningSteps, List.mem_cons, reduceCtorEq, false_or] at hterm
    rcases GenericProvider.mem_grantSteps hterm with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
  · simp [requestSteps]
  · simp [finishSteps]

/-- The shape of a non-empty commit of the witness: an intake from the decoded state, then no
    transition or one, then the final Compute of the new state. -/
theorem commit_shape {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (W.program I τ).Translation Λ w)
    (hne : w ≠ []) :
    ∃ x0 wi Λk xk o x', W.decode Λ.data = some x0 ∧ W.IntakeFacts Λ x0 wi Λk xk ∧
      ((o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') ∧ w = wi ++ o ++ [.compute (W.enc x')] ∧
      ∃ r, LocalExecution I.ℓ Λ w r := by
  obtain ⟨x0, hx0, ⟨h0, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩ := hB
  · exact absurd h0 hne
  have ht' : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x' := by
    rcases ht with ⟨h1, h2, _⟩ | ht
    · exact .inl ⟨h1, h2⟩
    · exact .inr ht
  refine ⟨x0, wi, Λk, xk, o, x', hx0, intake_facts hi, ht', ?_, r, hl⟩
  rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', ho⟩
  · exact hw
  · rcases ht' with ⟨rfl, -⟩ | ht'
    · simp at ho
    · exact absurd (ho ▸ List.mem_append_right o' (List.mem_singleton_self _)) (terminate_not_mem_transition ht')

/-- The view after a non-empty commit of the witness holds the new state. -/
theorem final_data {Λ Λ' : LocalView E C} {wi o : List (LocalStep E C)} {x' : SessionProviderState E Msg Usr}
    (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) (some Λ')) : Λ'.data = W.enc x' := by
  rw [CEM.localExecution_data hl, lpriv_append_compute]

/-- The witness's commits do not end the executor. -/
theorem commit_not_terminate {Λ Λk : LocalView E C} {wi o : List (LocalStep E C)}
    {x0 xk x' : SessionProviderState E Msg Usr} (F : W.IntakeFacts Λ x0 wi Λk xk)
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x')
    {r : Option (LocalView E C)} (hl : LocalExecution I.ℓ Λ (wi ++ o ++ [LocalStep.compute (W.enc x')]) r) :
    ∃ Λ', r = some Λ' := by
  cases r with
  | some Λ' => exact ⟨Λ', rfl⟩
  | none =>
    exfalso
    have hterm := localExecutionPath_none_terminate hl.2
    rcases List.mem_append.1 hterm with hterm | hterm
    · rcases List.mem_append.1 hterm with hterm | hterm
      · exact intake_no_terminate F hterm
      · rcases ht with ⟨rfl, -⟩ | ht
        · exact List.not_mem_nil hterm
        · exact terminate_not_mem_transition ht hterm
    · simp at hterm

/-- A transition keeps a suffix of the jobs. -/
theorem transition_jobs {Λk : LocalView E C} {xk x' : SessionProviderState E Msg Usr} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') : ∀ j ∈ x'.jobs, j ∈ xk.jobs := by
  rcases ht with ⟨-, rfl⟩ | ⟨m, ρ, rest, hxk, ⟨-, rfl⟩ | ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, rfl, -⟩⟩ |
      ⟨m, rest, hxk, ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, rfl, -⟩⟩ |
      ⟨_, _, _, -, -, rfl, -⟩ | ⟨_, _, _, _, _, _, -, -, rfl, -⟩
  all_goals first
    | exact fun j h => h
    | exact fun j h => by rw [hxk]; exact List.mem_cons_of_mem _ h

end SessionProviderWitness

/-! ## Contract P for the Session Provider's role -/

namespace SessionProviderWitness

variable {W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- The intake of commit `k` keeps Core's queue invariant, with the jobs it queues read in
    commit `k`. -/
theorem jobsRead_intake {h : List (CommittedExecution E C)} {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) {wi rest : List (LocalStep E C)} (hw : c.steps = wi ++ rest)
    {x : SessionProviderState E Msg Usr} {Λk : LocalView E C} {xk : SessionProviderState E Msg Usr}
    (F : W.IntakeFacts c.view x wi Λk xk) (hj : W.base.JobsRead h k x.jobs) : W.base.JobsRead h (k + 1) xk.jobs := by
  obtain ⟨new, hxk, hnew⟩ := F.jobs
  rw [hxk]
  intro j hm ρ hρ
  rcases List.mem_append.1 hm with hm | hm
  · exact GenericProvider.jobsRead_mono hj (Nat.le_succ k) j hm ρ hρ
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

/-- The decoded state at the start of every commit of a linked history of the witness, from
    an empty queue, satisfies Core's queue invariant. -/
theorem jobsRead_invariant (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : SessionProviderState E Msg Usr}
    (h0 : W.decode d0 = some x00) (hj0 : x00.jobs = []) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    ∀ k c, h[k]? = some c → ∃ x, W.decode c.view.data = some x ∧ W.base.JobsRead h k x.jobs := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    exact ⟨x00, hd ▸ h0, by rw [hj0]; exact fun _ hm => absurd hm List.not_mem_nil⟩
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
      exact ⟨x, hp ▸ hx, GenericProvider.jobsRead_mono hj (Nat.le_succ k)⟩
    · obtain ⟨x0, wi, Λk, xk, o, x', hx0, F, ht, hw, r, hlx⟩ := commit_shape hBc hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      obtain ⟨Λ', rfl⟩ := commit_not_terminate F ht (hw ▸ hlx)
      have hv : commitFinalView h[k] = some Λ' := by
        simp only [commitFinalView]; exact localExecutionPath_viewAfterSteps hlx.2
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      have hpr : Λ'.data = W.enc x' := final_data (hw ▸ hlx)
      refine ⟨x', by rw [← hp, hpr]; exact hget x', ?_⟩
      exact GenericProvider.jobsRead_sub (jobsRead_intake hc (by rw [hw, List.append_assoc]) F hj) (transition_jobs ht)

/-- The answer messages of the witness: ok and refused answers to session requests; the User
    executor requests and the environment messages are no answers. -/
structure ProtocolAnswers (W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc) : Prop where
  ok : ∀ m N, W.π.ans (W.okMessage m N) = some (m, .ok N)
  refused : ∀ m, W.π.ans (W.refusalMessage m) = some (m, .refused)
  userRequest : ∀ u a, W.π.ans (W.userRequest u a) = none
  env : ∀ g, W.π.ans (W.envMessage g) = none

/-- Policy-conforming answers for the Session Provider witness (Core's `answers_grounded`, restated
    for this witness's state): on a linked history of its commits from an empty queue, every
    ok-answer to a session request is grounded in an accepted read of that request and in a commit
    with the effect of contract P. -/
theorem answers_grounded (hans : W.ProtocolAnswers) (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C}
    {x00 : SessionProviderState E Msg Usr} (h0 : W.decode d0 = some x00) (hj0 : x00.jobs = [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    AnswersGrounded W.π W.provider.role.isRequest W.provider.role.accepts
      (fun m cb N Λ lw S => Provider.ProvisioningResult (ProvisioningEnvironment W.provider.ρE) W.provider.role m
        (some cb) N Λ lw S) h := by
  intro mo cb m N ⟨⟨d, v, hst, hcnt⟩, hans'⟩ _
  cases hk : h[mo.step.1]? with
  | none => simp [stepAt, hk] at hst
  | some c =>
  have hs : c.steps[mo.step.2]? = some (LocalStep.write cb d v) := by simpa [stepAt, hk] using hst
  obtain ⟨x, hx, hj⟩ := jobsRead_invariant hget h0 hj0 hl hB mo.step.1 c hk
  have hne : c.steps ≠ [] := fun he => by rw [he] at hs; simp at hs
  obtain ⟨x0, wi, Λk, xk, o, x', hx0, F, ht, hw, r, hlx⟩ := commit_shape (hB c (List.mem_of_getElem? hk)) hne
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  have hjk := jobsRead_intake hk (by rw [hw, List.append_assoc]) F hj
  have hmem : LocalStep.write cb d v ∈ c.steps := List.mem_of_getElem? hs
  rw [hw] at hmem
  rcases List.mem_append.1 hmem with hmem | hmem
  · rcases List.mem_append.1 hmem with hmem | hmem
    · rcases F.steps _ hmem with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
    · rcases ht with ⟨rfl, -⟩ | ⟨m0, ρ, rest, hxk, ⟨rfl, -⟩ | ⟨-, rfl⟩ |
          ⟨v', e, σ, gs, f, τ', k0, u0, c0, hown, hG, hprov, henv, -, -, -, -, -, rfl⟩⟩ |
          ⟨m0, rest, hxk, ⟨rfl, -⟩ | ⟨v', e, σ, gs, k0, u0, c0, hG, hprov, henv, -, -, -, -, -, rfl⟩⟩ |
          ⟨pre, s, post, -, -, -, rfl⟩ | ⟨pre, s, post, g, f, τ', -, -, -, rfl⟩
      · cases hmem
      · cases hmem
      · simp only [GenericProvider.refusalSteps, List.mem_cons, LocalStep.write.injEq, List.mem_nil_iff, or_false,
          reduceCtorEq, false_or] at hmem
        obtain ⟨-, -, rfl⟩ := hmem
        rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)] at hans'
        change W.π.ans (W.refusalMessage m0) = _ at hans'
        rw [hans.refused] at hans'
        cases hans'
      · have hmem' : LocalStep.write cb d v = (LocalStep.write ρ (W.enc x')
            (MessageMultiset.single (W.okMessage m0 [⟨f, τ'⟩])) : LocalStep E C) := by
          simp only [GenericProvider.provisioningSteps, GenericProvider.handoverSteps, List.mem_cons, List.mem_append,
            List.mem_nil_iff, or_false] at hmem
          rcases hmem with h1 | h1 | h1 | h1 | h1 | h1 | h1
          · cases h1
          · cases h1
          · rcases GenericProvider.mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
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
        have hp := localExecutionPath_suffix (by rw [hw, List.append_assoc] at hlx; exact hlx.2) F.view
        obtain ⟨hfr, hff⟩ := GenericProvider.provisioningSteps_fresh (W := W.base) hp hown hG
        rw [hw]
        exact GenericProvider.provisioningSteps_effect (W := W.base) F.view (hfr _ hown).1 (hfr _ hown).2 hff
          (fun g hgs => (hfr g.1 (hG g hgs)).1) (fun g hgs => (hfr g.1 (hG g hgs)).2) hprov henv
      · cases hmem
      · simp only [GenericProvider.externalProvisioningSteps, List.mem_cons, reduceCtorEq, false_or] at hmem
        rcases GenericProvider.mem_grantSteps hmem with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · simp only [requestSteps, List.mem_cons, LocalStep.write.injEq, List.mem_nil_iff, or_false,
          reduceCtorEq, false_or] at hmem
        obtain ⟨-, -, rfl⟩ := hmem
        rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt), hans.userRequest] at hans'
        cases hans'
      · simp only [finishSteps, List.mem_cons, LocalStep.write.injEq, List.mem_nil_iff, or_false,
          reduceCtorEq, false_or] at hmem
        obtain ⟨-, -, rfl⟩ := hmem
        rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt), hans.env] at hans'
        cases hans'
  · simp at hmem

/-- **The provider contract (contract P) for the Session Provider witness**, with the Session
    Provider's role, on a linked history of its commits from an empty queue, when the protocol keeps
    `Stop` out of session requests. -/
theorem satisfies_contract (hans : W.ProtocolAnswers) (hstop : StopReserved W.π W.provider.role.isRequest)
    (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : C} {x00 : SessionProviderState E Msg Usr}
    (h0 : W.decode d0 = some x00) (hj0 : x00.jobs = []) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    Provider.Contract W.π W.provider.ρE W.provider.role h :=
  ⟨answers_grounded hans hget h0 hj0 hl hB, hstop⟩

end SessionProviderWitness

/-! ## The Session Provider's effect obligation -/

section Effect

variable {env : EnvironmentClause E (MessageMultiset Msg)} {P : Provider.Role E Msg} {m : Msg} {ρ : Option (Endpoint E)}
  {N : List (Endpoint E)} {Λ : LocalView E (MessageMultiset Msg)} {lw : List (LocalStep E (MessageMultiset Msg))}
  {S : List Nat} {i : Nat} {q : Endpoint E} {v : MessageMultiset Msg} {acc : List (Provider.AccessGrant E)}
  {hand : Option (Provider.Handover E)}

/-- In a commit with the effect of contract P, a spawn at a step of `S` is the effect's spawn. -/
theorem effect_spawn_index (hE : Provider.ProvisioningEffect env P m ρ N Λ lw S i q v acc hand) {j : Nat}
    {v' : C} {e' : E} {σ' : Sign} (hj : j ∈ S) (hs : lw[j]? = some (LocalStep.spawn v' e' σ')) : j = i := by
  obtain ⟨-, -, hacc, hho, -, hS, -⟩ := hE
  rcases (hS j).1 hj with h | ⟨a, ha, h | h⟩ | ⟨hd, rfl, h | h⟩
  · exact h
  · rw [h, (hacc a ha).1] at hs; cases hs
  · rw [h, (hacc a ha).2] at hs; cases hs
  · rcases ρ with _ | cb
    · exact hho.elim
    · rw [h, hho.1] at hs; cases hs
  · rcases ρ with _ | cb
    · exact hho.elim
    · rw [h, hho.2.1] at hs; cases hs

/-- In a commit with the effect of contract P, a dup at a step of `S` across an endpoint other
    than the spawn end is an access grant of the effect. -/
theorem effect_grant_of_dup (hE : Provider.ProvisioningEffect env P m ρ N Λ lw S i q v acc hand) {j : Nat}
    {k : Endpoint E} {f : E} {σ : Sign} (hj : j ∈ S) (hs : lw[j]? = some (LocalStep.duplicate k f σ)) (hk : k ≠ q) :
    ∃ a ∈ acc, a.k = k ∧ a.childEnd = ⟨f, σ⟩ := by
  obtain ⟨hsp, -, hacc, hho, -, hS, -⟩ := hE
  rcases (hS j).1 hj with rfl | ⟨a, ha, h | h⟩ | ⟨hd, rfl, h | h⟩
  · rw [hsp] at hs; cases hs
  · rw [h, (hacc a ha).1] at hs
    simp only [Option.some.injEq, LocalStep.duplicate.injEq] at hs
    obtain ⟨h1, h2, h3⟩ := hs
    exact ⟨a, ha, h1, by rw [Provider.AccessGrant.childEnd, h2, h3]⟩
  · rw [h, (hacc a ha).2] at hs; cases hs
  · rcases ρ with _ | cb
    · exact hho.elim
    · rw [h, hho.1] at hs
      simp only [Option.some.injEq, LocalStep.duplicate.injEq] at hs
      exact absurd hs.1.symm hk
  · rcases ρ with _ | cb
    · exact hho.elim
    · rw [h, hho.2.1] at hs; cases hs

end Effect

theorem mem_accessGrants_of_mem {g : Endpoint E × E × Sign} :
    ∀ (j : Nat) (gs : List (Endpoint E × E × Sign)), g ∈ gs →
      ∃ a ∈ accessGrants j gs, a.k = g.1 ∧ a.f = g.2.1 ∧ a.σ = g.2.2
  | _, [], h => absurd h List.not_mem_nil
  | j, (k, f, σ) :: gs, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
    · obtain ⟨a, ha, h1, h2, h3⟩ := mem_accessGrants_of_mem (j + 2) gs h
      exact ⟨a, List.mem_cons_of_mem _ ha, h1, h2, h3⟩

namespace SessionProviderWitness

variable {W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- From the effect of a provisioning fragment, the Session Provider's effect obligation:
    the spawn of the fragment is the effect's, and the table linked to the grants `gs` is
    linked to the effect's access grants (`TableGranted`). -/
theorem session_effect_of_effect {lw : List (LocalStep E C)} {A B : List (LocalStep E C)} {S : List Nat}
    {m : Msg} {ρ : Option (Endpoint E)} {N : List (Endpoint E)} {Λ : LocalView E C} {v : C} {e : E} {σ : Sign}
    {gs : List (Endpoint E × E × Sign)} (hlw : lw = A ++ grantSteps (⟨e, σ⟩ : Endpoint E) gs ++ B)
    (hA : A.length ≠ 0) (hsp : lw[A.length - 1]? = some (LocalStep.spawn v e σ))
    (hS0 : A.length - 1 ∈ S) (hSg : ∀ a ∈ accessGrants A.length gs, a.dupIndex ∈ S)
    (hfresh : ∀ g ∈ gs, g.1.channel ≠ e) (htab : W.TableFromGrants v gs) (hadm : W.provider.AdminInitial v ⟨e, σ⟩)
    (hR : Provider.ProvisioningResult (ProvisioningEnvironment W.provider.ρE) W.provider.role m ρ N Λ lw S) :
    ∃ i acc hand, W.provider.ProvisioningEffect m ρ N Λ lw S i ⟨e, σ⟩ v acc hand := by
  obtain ⟨i, q, v', acc, hand, hE⟩ := hR
  have hi : A.length - 1 = i := effect_spawn_index hE hS0 hsp
  have hsp' := hE.1
  rw [← hi, hsp] at hsp'
  simp only [Option.some.injEq, LocalStep.spawn.injEq] at hsp'
  obtain ⟨hv, he, hσ⟩ := hsp'
  obtain ⟨qc, qs⟩ := q
  simp only at he hσ
  subst hv he hσ
  refine ⟨i, acc, hand, hE, ?_, hadm⟩
  intro u c T hinit n f' hmem
  obtain ⟨g, hg, hn, rfl⟩ := htab u c T hinit n f' hmem
  obtain ⟨a0, ha0, hk, hf, hσ⟩ := mem_accessGrants_of_mem A.length gs hg
  have hdup := (accessGrants_indices (⟨e, σ⟩ : Endpoint E) gs A B a0 ha0).1
  rw [← hlw] at hdup
  have hne : a0.k ≠ ⟨e, σ⟩ := fun h => hfresh g hg (by rw [← hk, h])
  obtain ⟨a, ha, hak, hae⟩ := effect_grant_of_dup hE (hSg a0 ha0) hdup hne
  refine ⟨a, ha, by rw [hak, hk]; exact hn, ?_⟩
  rw [hae, hf, hσ]; rfl

/-- **The Session Provider's effect obligation for the witness**: in every commit of the witness,
    every spawn is the spawn of a commit with the Session Provider's `ProvisioningEffect` for some
    session request: the provider contract's effect with `Prov_Session`, the table linked to the
    access grants (`TableGranted`), and the child's initial admin ends exactly its spawn end
    (`AdminInitial`). -/
theorem provisioning_obligation {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (W.program I τ).Translation Λ w)
    {v : C} {e : E} {σ : Sign} (hs : LocalStep.spawn v e σ ∈ w) :
    ∃ m ρ N S i acc hand, W.provider.ProvisioningEffect m ρ N Λ w S i ⟨e, σ⟩ v acc hand := by
  have hne : w ≠ [] := fun h => by rw [h] at hs; exact List.not_mem_nil hs
  obtain ⟨x0, wi, Λk, xk, o, x', -, F, ht, hw, r, hlx⟩ := commit_shape hB hne
  have hso : LocalStep.spawn v e σ ∈ o := by
    rw [hw] at hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · rcases F.steps _ hs with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
      · exact hs
    · simp at hs
  have hp := localExecutionPath_suffix (by rw [hw, List.append_assoc] at hlx; exact hlx.2) F.view
  rcases ht with ⟨rfl, -⟩ | ⟨m0, ρ, rest, -, ⟨rfl, -⟩ | ⟨-, rfl⟩ |
      ⟨v0, e0, σ0, gs, f, τ', k0, u0, c0, hown, hG, hprov, henv, htab, hadm, -, -, -, rfl⟩⟩ |
      ⟨m0, rest, -, ⟨rfl, -⟩ | ⟨v0, e0, σ0, gs, k0, u0, c0, hG, hprov, henv, htab, hadm, -, -, -, rfl⟩⟩ |
      ⟨pre, s, post, -, -, -, rfl⟩ | ⟨pre, s, post, g, f, τ', -, -, -, rfl⟩
  · exact absurd hso List.not_mem_nil
  · exact absurd hso List.not_mem_nil
  · simp [GenericProvider.refusalSteps] at hso
  · have hv : v = v0 ∧ e = e0 ∧ σ = σ0 := by
      simp only [GenericProvider.provisioningSteps, GenericProvider.handoverSteps, List.mem_cons, List.mem_append,
        List.mem_nil_iff, or_false] at hso
      rcases hso with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · cases h1
      · injection h1 with h1 h2 h3; exact ⟨h1, h2, h3⟩
      · rcases GenericProvider.mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
      all_goals cases h1
    obtain ⟨rfl, rfl, rfl⟩ := hv
    obtain ⟨hfr, hff⟩ := GenericProvider.provisioningSteps_fresh (W := W.base) hp hown hG
    have hR := GenericProvider.provisioningSteps_effect (W := W.base) (d' := W.enc x') F.view (hfr _ hown).1
      (hfr _ hown).2 hff (fun g hgs => (hfr g.1 (hG g hgs)).1) (fun g hgs => (hfr g.1 (hG g hgs)).2) hprov henv
    rw [← hw] at hR
    have hlw : w = (wi ++ [LocalStep.compute (W.enc xk + v), LocalStep.spawn v e σ]) ++
        grantSteps (⟨e, σ⟩ : Endpoint E) gs ++
        (W.base.handoverSteps (W.enc x') e σ f τ' ρ m0 ++ [LocalStep.compute (W.enc x')]) := by
      rw [hw]; simp [GenericProvider.provisioningSteps, List.append_assoc]
    have hAl : (wi ++ [LocalStep.compute (W.enc xk + v), LocalStep.spawn v e σ]).length = wi.length + 2 := by simp
    obtain ⟨i, acc, hand, hE⟩ := session_effect_of_effect hlw (by rw [hAl]; omega)
      (by rw [hAl, show wi.length + 2 - 1 = wi.length + 1 by omega, hw,
            getElem?_mid _ _ _ (by simp [GenericProvider.provisioningSteps])]; rfl)
      (by rw [hAl]; exact List.mem_cons_self)
      (fun a ha => by
        rw [hAl] at ha
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, List.mem_cons_self⟩)))
      (fun g hgs => (hfr g.1 (hG g hgs)).1) htab hadm hR
    exact ⟨m0, some ρ, _, _, i, acc, hand, hE⟩
  · exact absurd hso List.not_mem_nil
  · have hv : v = v0 ∧ e = e0 ∧ σ = σ0 := by
      simp only [GenericProvider.externalProvisioningSteps, List.mem_cons] at hso
      rcases hso with h1 | h1 | h1
      · cases h1
      · injection h1 with h1 h2 h3; exact ⟨h1, h2, h3⟩
      · rcases GenericProvider.mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
    obtain ⟨rfl, rfl, rfl⟩ := hv
    have hfr := GenericProvider.externalProvisioningSteps_fresh hp
    have hR := GenericProvider.external_provisioning_effect (W := W.base) F.view hp hG hprov henv
    rw [← hw] at hR
    have hlw : w = (wi ++ [LocalStep.compute (W.enc xk + v), LocalStep.spawn v e σ]) ++
        grantSteps (⟨e, σ⟩ : Endpoint E) gs ++ [LocalStep.compute (W.enc x')] := by
      rw [hw]; simp [GenericProvider.externalProvisioningSteps, List.append_assoc]
    have hAl : (wi ++ [LocalStep.compute (W.enc xk + v), LocalStep.spawn v e σ]).length = wi.length + 2 := by simp
    obtain ⟨i, acc, hand, hE⟩ := session_effect_of_effect hlw (by rw [hAl]; omega)
      (by rw [hAl, show wi.length + 2 - 1 = wi.length + 1 by omega, hw,
            getElem?_mid _ _ _ (by simp [GenericProvider.externalProvisioningSteps])]; rfl)
      (by rw [hAl]; exact List.mem_cons_self)
      (fun a ha => by
        rw [hAl] at ha
        exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha, List.mem_cons_self⟩))
      (fun g hgs => (hfr g.1 (hG g hgs)).1) htab hadm hR
    exact ⟨m0, none, _, _, i, acc, hand, hE⟩
  · simp [requestSteps] at hso
  · simp [finishSteps] at hso

end SessionProviderWitness

/-! ## Validity and the run-level statement -/

/-- `Prov_Session` reads the view only through the endpoints it owns. -/
theorem SessionProvider.prov_owned (SP : SessionProvider E Msg K Usr Cl Q Nm Dsc) {V1 V2 : LocalView E C}
    (h : V1.owned = V2.owned) {ρ : Option (Endpoint E)} {m : Msg} {v : C} {G : List (Endpoint E)} :
    SP.prov V1 ρ m v G ↔ SP.prov V2 ρ m v G := by
  unfold SessionProvider.prov SessionProvider.AllowedName
  rw [h]

namespace SessionProviderWitness

variable {W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-- A spawn of a transition is of data `Prov_Session` allows. -/
theorem spawn_mem_transition {Λ : LocalView E C} {x x' : SessionProviderState E Msg Usr} {o : List (LocalStep E C)}
    (ht : W.Transition Λ x o x') {v : C} {e : E} {σ : Sign} (hs : LocalStep.spawn v e σ ∈ o) :
    ∃ V ρ m G, W.provider.prov V ρ m v G := by
  rcases ht with ⟨m0, ρ, rest, -, ⟨rfl, -⟩ | ⟨-, rfl⟩ |
      ⟨v0, e0, σ0, gs, f, τ', k0, u0, c0, -, -, hprov, -, -, -, -, -, -, rfl⟩⟩ |
      ⟨m0, rest, -, ⟨rfl, -⟩ | ⟨v0, e0, σ0, gs, k0, u0, c0, -, hprov, -, -, -, -, -, -, rfl⟩⟩ |
      ⟨pre, s, post, -, -, -, rfl⟩ | ⟨pre, s, post, g, f, τ', -, -, -, rfl⟩
  · exact absurd hs List.not_mem_nil
  · simp [GenericProvider.refusalSteps] at hs
  · simp only [GenericProvider.provisioningSteps, GenericProvider.handoverSteps, List.mem_cons, List.mem_append,
      List.mem_nil_iff, or_false] at hs
    rcases hs with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · cases h1
    · injection h1 with h1; subst h1; exact ⟨_, some ρ, _, _, hprov⟩
    · rcases GenericProvider.mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
    all_goals cases h1
  · exact absurd hs List.not_mem_nil
  · simp only [GenericProvider.externalProvisioningSteps, List.mem_cons] at hs
    rcases hs with h1 | h1 | h1
    · cases h1
    · injection h1 with h1; subst h1; exact ⟨_, none, _, _, hprov⟩
    · rcases GenericProvider.mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
  · simp [requestSteps] at hs
  · simp [finishSteps] at hs

/-- Validity of the Session Provider witness as a Standard Program: the encoding decodes and is
    typed, and every datum `Prov_Session` allows decodes to the standard registry type with an
    `Init` state (`RegistryTyped`, authorized Session provisioning item 2). -/
theorem wellFormed (hget : ∀ x, W.decode (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    {tR : I.T} (hreg : W.provider.RegistryTyped I tR) : (W.program I τ).WellFormed where
  dec_enc := hget
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree Λ1 Λ2 hag x o x' ht := by
    have hown : Λ1.owned = Λ2.owned := funext fun r => propext (hag.owned r)
    have hp : ∀ d ρ m v G, W.provider.prov { Λ1 with data := d } ρ m v G → W.provider.prov { Λ2 with data := d } ρ m v G :=
      fun d ρ _ _ _ h => (SessionProvider.prov_owned W.provider (V1 := { Λ1 with data := d })
        (V2 := { Λ2 with data := d }) (ρ := ρ) hown).1 h
    rcases ht with ⟨m, ρ, rest, hx, h | h | ⟨v, e, σ, gs, f, τ', k, u, c, h1, h2, h3, hrest⟩⟩ |
        ⟨m, rest, hx, h | ⟨v, e, σ, gs, k, u, c, h2, h3, hrest⟩⟩ | h | h
    · exact .inl ⟨m, ρ, rest, hx, .inl h⟩
    · exact .inl ⟨m, ρ, rest, hx, .inr (.inl h)⟩
    · exact .inl ⟨m, ρ, rest, hx, .inr (.inr ⟨v, e, σ, gs, f, τ', k, u, c, (hag.owned ρ).1 h1,
        fun g hg => (hag.owned g.1).1 (h2 g hg), hp _ (some ρ) _ _ _ h3, hrest⟩)⟩
    · exact .inr (.inl ⟨m, rest, hx, .inl h⟩)
    · exact .inr (.inl ⟨m, rest, hx, .inr ⟨v, e, σ, gs, k, u, c, fun g hg => (hag.owned g.1).1 (h2 g hg),
        hp _ none _ _ _ h3, hrest⟩⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  rest_agree _ _ _ _ h := h
  spawns_typed Λ x o x' v e σ ht hs := by
    obtain ⟨V, ρ, m, G, k, u, c, -, -, -, -, -, ⟨T, hT, -⟩, -⟩ := spawn_mem_transition ht hs
    obtain ⟨s0, hd, hi⟩ := hreg v u c T hT
    exact ⟨tR, s0, hd, hi⟩
  no_read := by
    rintro Λ x o x' p u v (⟨m0, ρ, rest, -, ⟨rfl, -⟩ | ⟨-, rfl⟩ |
        ⟨v0, e0, σ0, gs, f, τ', k0, u0, c0, -, -, -, -, -, -, -, -, -, rfl⟩⟩ |
        ⟨m0, rest, -, ⟨rfl, -⟩ | ⟨v0, e0, σ0, gs, k0, u0, c0, -, -, -, -, -, -, -, -, rfl⟩⟩ |
        ⟨pre, s, post, -, -, -, rfl⟩ | ⟨pre, s, post, g, f, τ', -, -, -, rfl⟩) hs
    · exact absurd hs List.not_mem_nil
    · simp [GenericProvider.refusalSteps] at hs
    · simp only [GenericProvider.provisioningSteps, GenericProvider.handoverSteps, List.mem_cons, List.mem_append,
        List.mem_nil_iff, or_false] at hs
      rcases hs with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · cases h1
      · cases h1
      · rcases GenericProvider.mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
      all_goals cases h1
    · exact absurd hs List.not_mem_nil
    · simp only [GenericProvider.externalProvisioningSteps, List.mem_cons] at hs
      rcases hs with h1 | h1 | h1
      · cases h1
      · cases h1
      · rcases GenericProvider.mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · simp [requestSteps] at hs
    · simp [finishSteps] at hs

end SessionProviderWitness

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- The provider contract along a Core run: a Session Provider executor `cre` whose commits follow
    the witness (conformance) and whose creation data decode to a state with an empty queue
    satisfies contract P with the Session Provider's role on its retained history at every prefix of
    the run, restores included. -/
theorem SessionProviderWitness.satisfies_contract_throughout
    {W : SessionProviderWitness (ChannelName E0 X) Msg K Usr Cl Q Nm Dsc}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hans : W.ProtocolAnswers)
    (hstop : StopReserved W.π W.provider.role.isRequest) (hget : ∀ x, W.decode (W.enc x) = some x)
    {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d →
      ∃ x, W.decode d = some x ∧ x.jobs = [])
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) cre tr) :
    SatisfiedThroughout (Provider.Contract W.π W.provider.ρE W.provider.role) cre tr := by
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
    obtain ⟨x, hx, hj⟩ := hinit t ht _ hd
    exact SessionProviderWitness.satisfies_contract hans hstop hget hx hj (hd ▸ hl) hB'

end Run

end Witness

end Entelia.SEL
