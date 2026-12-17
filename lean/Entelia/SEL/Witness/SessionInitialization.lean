/-
  Entelia-SEL — Witness: the Session initialization (`spec/sel.md`: the Session Provider)

  The Session Provider witness's side of the Registry–User initialization, in general, on
  every linked history of its commits:
  * every commit that writes an environment message finishes a recorded session `s`: these are steps
    3–5 of the Session Provider's initialization. It delivers `U`'s environment by substitution
    (Core's `EnvironmentDelivery` across `s.admin = e⁺`), moves `e⁺` over `g` and moves `g` away;
  * the session was recorded at a spawn of an earlier commit. There the child's initial admin
    ends are its spawn end (`AdminInitial`, `Mgmt₀ = {e⁻}`), and its table is the principal's
    (`sessionInit v = (u, c, T)`) for a credential with `Auth(k) = (u, c)` and
    `Allow(u, c, createSession)`;
  * the User executor request carried that principal and `e⁺` (`userRequest u e⁺`), and `g` was
    read in the User Provider's answer to it;
  * relinquishment: at the end of the finishing commit the provider owns none of `e⁺`, `f⁺`
    and `g`, given that the far ends `e⁻`, `ḡ` and the requester's `ρ̄` are not its own
    (composition: `R`'s spawn end, the User Provider's handover, the requester).

  Structural guarantees (Core): the delivery shape and the ownership facts follow from the steps
  and the local step rules. Role-specific guarantees (the Session Provider): the session
  record, its principal and table, and the User executor request it made. The User executor's
  acceptance is `UserExecutorWitness.accepts_environment`. The table and the first admin end
  at the spawn are `provisioning_obligation`.
-/
import Entelia.SEL.Witness.SessionProvider
import Entelia.SEL.Witness.UserExecutor

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.TypedProgram Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg K Usr Cl Q Nm Dsc : Type} [DecidableEq E] [DecidableEq Msg] [DecidableEq Nm]

local notation "C" => MessageMultiset Msg

namespace SessionProviderWitness

variable {W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

/-! ## The finishing fragment -/

/-- Steps 3–5 of the Session Provider's initialization on the view: after the finishing fragment,
    the provider owns none of `e⁺ = a`, `f⁺ = ⟨f, τ⟩` and `g`, when it holds none of `ā`, `ḡ` and
    the far end of the end `g` moves over. -/
theorem finish_relinquishes {ℓ : C → C → Prop} {Λk Λ' : LocalView E C} {d' d'' : C} {a g : Endpoint E} {f : E}
    {τ' : Sign} {r : Option (Endpoint E)}
    (hp : LocalExecutionPath ℓ Λk (W.finishSteps d' a g f τ' r ++ [LocalStep.compute d'']) (some Λ'))
    (ha : ¬ Λk.owned a.dual) (hg : ¬ Λk.owned g.dual) (hr : ¬ Λk.owned (r.getD g).dual) :
    ¬ Λ'.owned a ∧ ¬ Λ'.owned ⟨f, τ'⟩ ∧ ¬ Λ'.owned g := by
  simp only [finishSteps, List.cons_append, List.nil_append, LocalExecutionPath, applyLocalStep, LegalLocalStep,
    Option.some.injEq] at hp
  obtain ⟨⟨-, hfresh⟩, ⟨-, hgo⟩, -, -, -, -, -, rfl⟩ := hp
  have hfr : ∀ σ, ¬ Λk.owned ⟨f, σ⟩ := fun σ h => hfresh ⟨σ, h⟩
  -- the owned set after the dup
  have hne : (⟨f, τ'.flip⟩ : Endpoint E) ≠ ⟨f, τ'⟩ := fun h => Sign.flip_ne_self τ' (by injection h)
  have hO1 : ∀ x : Endpoint E, ¬ Λk.owned x → x ≠ ⟨f, τ'⟩ →
      ¬ ((Λk.owned x ∨ x = ⟨f, τ'⟩) ∨ (x = ⟨f, τ'.flip⟩ ∧ Λk.owned a.dual)) := by
    intro x hx hxf h
    rcases h with (h | h) | ⟨-, h⟩
    · exact hx h
    · exact hxf h
    · exact ha h
  -- `ḡ` is not owned after the dup: it is not `f⁺`, since `g` is owned there
  have hgd : g.dual ≠ ⟨f, τ'⟩ := by
    intro he
    have hgeq : g = ⟨f, τ'.flip⟩ := by
      obtain ⟨gc, gs⟩ := g
      simp only [Endpoint.dual, Endpoint.mk.injEq] at he
      obtain ⟨rfl, hs⟩ := he
      rw [← hs]; cases gs <;> rfl
    rw [hgeq] at hgo
    rcases hgo with (h | h) | ⟨-, h⟩
    · exact hfr _ h
    · exact hne h
    · exact ha h
  have hg1 := hO1 _ hg hgd
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨⟨-, -⟩, h2⟩, -⟩
    rcases h2 with h2 | h2
    · exact h2 rfl
    · exact hg1 h2.1
  · rintro ⟨⟨⟨-, h1⟩, -⟩, -⟩
    rcases h1 with h1 | h1
    · exact h1 rfl
    · exact hg1 h1
  · rintro ⟨⟨⟨-, -⟩, -⟩, h3⟩
    rcases h3 with h3 | ⟨⟨h31, h32⟩, -⟩
    · exact h3 rfl
    · by_cases hrf : (r.getD g).dual = ⟨f, τ'⟩
      · rw [hrf] at h32
        rcases h32 with h32 | h32
        · exact h32 rfl
        · exact hg1 h32
      · exact hO1 _ hr hrf h31


/-- The endpoints the finishing fragment moves (`f⁺`, `a`, `g`) are distinct from those it must not
    move (`ā`, `ḡ`, `f⁻`), and `f⁺` from `a` and `g`, when `ā` and `ḡ` are not held. -/
theorem finish_distinct {ℓ : C → C → Prop} {Λk Λ' : LocalView E C}
    {d' d'' : C} {a g : Endpoint E} {f : E} {τ' : Sign} {r : Option (Endpoint E)}
    (hp : LocalExecutionPath ℓ Λk (W.finishSteps d' a g f τ' r ++ [LocalStep.compute d'']) (some Λ'))
    (ha : ¬ Λk.owned a.dual) (hg : ¬ Λk.owned g.dual) :
    (⟨f, τ'⟩ : Endpoint E) ≠ a.dual ∧ a ≠ a.dual ∧ g ≠ a.dual ∧
    (⟨f, τ'⟩ : Endpoint E) ≠ g.dual ∧ a ≠ g.dual ∧ g ≠ g.dual ∧
    (⟨f, τ'⟩ : Endpoint E) ≠ ⟨f, τ'.flip⟩ ∧ a ≠ ⟨f, τ'.flip⟩ ∧ g ≠ ⟨f, τ'.flip⟩ ∧
    a ≠ ⟨f, τ'⟩ ∧ g ≠ ⟨f, τ'⟩ := by
  simp only [finishSteps, List.cons_append, List.nil_append, LocalExecutionPath, applyLocalStep, LegalLocalStep,
    Option.some.injEq] at hp
  obtain ⟨⟨hA, hfresh⟩, ⟨-, hgo⟩, -, ⟨⟨-, hgw⟩, -⟩, -⟩ := hp
  have hAc : a.channel ≠ f := fun h => hfresh ⟨a.sign, by rw [← h]; exact hA⟩
  have hgd : g.dual ≠ ⟨f, τ'⟩ := by
    intro he
    have hgeq : g = ⟨f, τ'.flip⟩ := by
      obtain ⟨gc, gs⟩ := g
      simp only [Endpoint.dual, Endpoint.mk.injEq] at he
      obtain ⟨rfl, hs⟩ := he
      rw [← hs]; cases gs <;> rfl
    rw [hgeq] at hgo
    rcases hgo with (h | h) | ⟨-, h⟩
    · exact hfresh ⟨_, h⟩
    · exact Sign.flip_ne_self τ' (by injection h)
    · exact ha h
  have hgf : g ≠ ⟨f, τ'⟩ := by
    rcases hgw with h | (h | h) | ⟨-, h⟩
    · exact h
    · exact absurd h hg
    · exact absurd h hgd
    · exact absurd h ha
  have hG : Λk.owned g := by
    rcases hgo with (h | h) | ⟨-, h⟩
    · exact h
    · exact absurd h hgf
    · exact absurd h ha
  have hGc : g.channel ≠ f := fun h => hfresh ⟨g.sign, by rw [← h]; exact hG⟩
  have chne : ∀ {x y : Endpoint E}, x.channel ≠ y.channel → x ≠ y := fun h e => h (by rw [e])
  have hself : ∀ x : Endpoint E, x ≠ x.dual := fun x e => Sign.flip_ne_self x.sign (congrArg Endpoint.sign e).symm
  exact ⟨chne (Ne.symm hAc), hself a, fun e => ha (e ▸ hG), Ne.symm hgd, fun e => hg (e ▸ hA), hself g,
    fun e => Sign.flip_ne_self τ' (by injection e with _ e; exact e.symm), chne hAc, chne hGc, chne hAc, hgf⟩

/-- The witness's messages as environment messages: `env(f)` is one, its answers and User
    executor requests are not. A witness hypothesis on the encoding (protocol interpretation),
    like `ProtocolAnswers`. -/
structure EnvironmentMessages (W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc) : Prop where
  env : ∀ d, W.π.env (W.envMessage d) = some d
  ok : ∀ m N, W.π.env (W.okMessage m N) = none
  refused : ∀ m, W.π.env (W.refusalMessage m) = none
  userRequest : ∀ u a, W.π.env (W.userRequest u a) = none

/-- A transition that writes an environment message is the finishing transition of an
    answered session. -/
theorem transition_env_write (hE : W.EnvironmentMessages) {Λk : LocalView E C}
    {xk x' : SessionProviderState E Msg Usr} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') {g : Endpoint E} {u v : C} {μ : Msg}
    (hw : LocalStep.write g u v ∈ o) (hμ : 0 < MessageMultiset.count μ v) (he : W.π.env μ ≠ none) :
    ∃ pre s post f τ', xk.sessions = pre ++ s :: post ∧ s.stage = .answered g ∧
      x' = { xk with sessions := pre ++ post } ∧ o = W.finishSteps (W.enc x') s.admin g f τ' s.requester := by
  rcases ht with ⟨rfl, -⟩ | ⟨m, ρ, rest, -, ⟨rfl, -⟩ | ⟨-, rfl⟩ |
      ⟨v0, e0, σ0, gs, f0, τ0, k0, u0, c0, -, -, -, -, -, -, -, -, -, rfl⟩⟩ |
      ⟨m, rest, -, ⟨rfl, -⟩ | ⟨v0, e0, σ0, gs, k0, u0, c0, -, -, -, -, -, -, -, -, rfl⟩⟩ |
      ⟨pre, s, post, -, -, -, rfl⟩ | ⟨pre, s, post, g', f, τ', hs, hst, rfl, rfl⟩
  · exact absurd hw List.not_mem_nil
  · exact absurd hw List.not_mem_nil
  · simp only [GenericProvider.refusalSteps, List.mem_cons, reduceCtorEq, false_or, LocalStep.write.injEq,
      List.mem_nil_iff, or_false] at hw
    obtain ⟨-, -, rfl⟩ := hw
    rw [count_single_pos hμ] at he; exact absurd (hE.refused m) he
  · simp only [GenericProvider.provisioningSteps, GenericProvider.handoverSteps, List.mem_cons, List.mem_append,
      reduceCtorEq, false_or, LocalStep.write.injEq, List.mem_nil_iff, or_false] at hw
    rcases hw with hw | ⟨-, -, rfl⟩
    · rcases GenericProvider.mem_grantSteps hw with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
    · rw [count_single_pos hμ] at he; exact absurd (hE.ok _ _) he
  · exact absurd hw List.not_mem_nil
  · simp only [GenericProvider.externalProvisioningSteps, List.mem_cons, reduceCtorEq, false_or] at hw
    rcases GenericProvider.mem_grantSteps hw with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
  · simp only [requestSteps, List.mem_cons, reduceCtorEq, false_or, LocalStep.write.injEq, List.mem_nil_iff,
      or_false] at hw
    obtain ⟨-, -, rfl⟩ := hw
    rw [count_single_pos hμ] at he; exact absurd (hE.userRequest _ _) he
  · have hg : g = g' := by
      simp only [finishSteps, List.mem_cons, reduceCtorEq, false_or, LocalStep.write.injEq, List.mem_nil_iff,
        or_false] at hw
      exact hw.1
    subst hg
    exact ⟨pre, s, post, f, τ', hs, hst, rfl, rfl⟩

/-- The finishing commit delivers `U`'s environment by substitution, as a requester's choice of
    environment: one `env(f⁺)` occurrence on `g`, a dup across `e⁺` creating `f⁺`, and its transfer
    over `g`. -/
theorem finish_delivery (hE : W.EnvironmentMessages) {wi : List (LocalStep E C)}
    (hwi : ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d) {d' d'' : C}
    {a g : Endpoint E} {f : E} {τ' : Sign} {r : Option (Endpoint E)} :
    EnvironmentDelivery W.π g (some a) ⟨f, τ'⟩ (wi ++ W.finishSteps d' a g f τ' r ++ [LocalStep.compute d'']) := by
  have hat : ∀ (i : Nat) (s : LocalStep E C), (W.finishSteps d' a g f τ' r)[i]? = some s →
      (wi ++ W.finishSteps d' a g f τ' r ++ [LocalStep.compute d''])[wi.length + i]? = some s := by
    intro i s hs
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.1 hs).1]
    exact hs
  refine ⟨⟨wi.length + 3, d', MessageMultiset.single (W.envMessage ⟨f, τ'⟩), W.envMessage ⟨f, τ'⟩,
    hat 3 _ (by simp [finishSteps]), hE.env _, count_single_self _, fun j u' v' μ' hj hen hc => ?_⟩,
    wi.length, wi.length + 1, f, τ', hat 0 _ (by simp [finishSteps]), rfl, hat 1 _ (by simp [finishSteps])⟩
  -- the only write of the commit is the finishing fragment's
  by_cases hjl : j < wi.length
  · rw [List.append_assoc, List.getElem?_append_left hjl] at hj
    rcases hwi _ (List.mem_of_getElem? hj) with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
  · obtain ⟨i, rfl⟩ : ∃ i, j = wi.length + i := ⟨j - wi.length, by omega⟩
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hj
    rcases i with _ | _ | _ | _ | i
    · simp [finishSteps] at hj
    · simp [finishSteps] at hj
    · simp [finishSteps] at hj
    · simp [finishSteps] at hj
      obtain ⟨-, -, rfl⟩ := hj
      exact ⟨rfl, count_single_pos hc⟩
    · rcases i with _ | _ | _ | i <;> simp [finishSteps] at hj


/-! ## The sessions through a commit -/

/-- What an intake does to the sessions: each is a session of the view with the same `e⁺`,
    principal and requester, at the same stage or answered by a User Provider answer, read in
    the intake through the configured endpoint, to the request for that principal and `e⁺`. -/
def SessionsFrom (W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc) (x : SessionProviderState E Msg Usr)
    (wi : List (LocalStep E C)) (xk : SessionProviderState E Msg Usr) : Prop :=
  xk.userProvider = x.userProvider ∧ ∀ s ∈ xk.sessions, ∃ s0 ∈ x.sessions, s0.admin = s.admin ∧
    s0.principal = s.principal ∧ s0.requester = s.requester ∧
    (s.stage = s0.stage ∨ ∃ g, s0.stage = .requested ∧ s.stage = .answered g ∧ ∃ u μ,
      LocalStep.read x.userProvider u (MessageMultiset.single μ) ∈ wi ∧
      W.userAnswer μ = some (W.userRequest s.principal s.admin, g))

theorem sessionsFrom_same {x x1 : SessionProviderState E Msg Usr} {wi : List (LocalStep E C)}
    (hs : x1.sessions = x.sessions) (hu : x1.userProvider = x.userProvider) : W.SessionsFrom x wi x1 :=
  ⟨hu, fun s h => ⟨s, hs ▸ h, rfl, rfl, rfl, .inl rfl⟩⟩

theorem sessionsFrom_append {x x1 xk : SessionProviderState E Msg Usr} {pre w : List (LocalStep E C)}
    (h1 : W.SessionsFrom x pre x1) (h2 : W.SessionsFrom x1 w xk) : W.SessionsFrom x (pre ++ w) xk := by
  refine ⟨h2.1.trans h1.1, fun s hs => ?_⟩
  obtain ⟨s1, hs1, ha1, hp1, hr1, hst1⟩ := h2.2 s hs
  obtain ⟨s0, hs0, ha0, hp0, hr0, hst0⟩ := h1.2 s1 hs1
  refine ⟨s0, hs0, ha0.trans ha1, hp0.trans hp1, hr0.trans hr1, ?_⟩
  rcases hst1 with e1 | ⟨g, hq1, hg, u, μ, hr, hua⟩
  · rcases hst0 with e0 | ⟨g, hq0, hg, u, μ, hr, hua⟩
    · exact .inl (e1.trans e0)
    · refine .inr ⟨g, hq0, e1.trans hg, u, μ, List.mem_append_left _ hr, ?_⟩
      rw [← hp1, ← ha1]; exact hua
  · rcases hst0 with e0 | ⟨g', -, hg', -⟩
    · exact .inr ⟨g, e0 ▸ hq1, hg, u, μ, List.mem_append_right _ (h1.1 ▸ hr), hua⟩
    · rw [hg'] at hq1; cases hq1

/-- The sessions through an intake. -/
theorem intake_sessions {Λ : LocalView E C} {x : SessionProviderState E Msg Usr} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : SessionProviderState E Msg Usr} {evs : List (IncomingEvent E C (W.program I τ).Input)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : W.SessionsFrom x wi xk := by
  refine StandardProgram.Intake.rec
    (motive := fun _ x wi _ xk _ _ => W.SessionsFrom x wi xk) ?_ ?_ ?_ hi
  · intro _ x
    exact sessionsFrom_same rfl rfl
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    show W.SessionsFrom x ([LocalStep.read p u m, LocalStep.compute ((W.program I τ).enc x1)] ++ w) xk
    refine sessionsFrom_append ?_ ih
    obtain ⟨p', μ, he, hx1⟩ | ⟨_, he, _⟩ := hh
    rotate_left
    · cases he
    injection he with hp hm
    subst hp hm
    rcases hx1 with rfl | ⟨-, -, rfl⟩ | ⟨g, pre, s, post, hp, hua, hs, hq, rfl⟩
    · exact sessionsFrom_same rfl rfl
    · exact sessionsFrom_same rfl rfl
    · refine ⟨rfl, fun s' hs' => ?_⟩
      rcases List.mem_append.1 hs' with h | h
      · exact ⟨s', by rw [hs]; exact List.mem_append_left _ h, rfl, rfl, rfl, .inl rfl⟩
      rcases List.mem_cons.1 h with rfl | h
      · refine ⟨s, by rw [hs]; simp, rfl, rfl, rfl, .inr ⟨g, hq, rfl, u, μ, by rw [← hp]; simp, hua⟩⟩
      · exact ⟨s', by rw [hs]; simp [h], rfl, rfl, rfl, .inl rfl⟩
  · intro Λ x x1 i w Λk xk evs _ hh _ ih
    show W.SessionsFrom x ([LocalStep.compute ((W.program I τ).enc x1)] ++ w) xk
    refine sessionsFrom_append ?_ ih
    obtain ⟨_, _, he, _⟩ | ⟨m, he, rfl⟩ := hh
    · cases he
    · exact sessionsFrom_same rfl rfl

/-- A session recorded at a spawn: its `e⁺` is the spawn end, the child's initial admin ends
    are its spawn end, and its principal is the one the credential of a session request
    authenticates, allowed `createSession`, with the child's table for that principal. -/
def RecordedAt (W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc) (o : List (LocalStep E C))
    (s : SessionEntry E Usr) : Prop :=
  ∃ v e σ m kk cl, LocalStep.spawn v e σ ∈ o ∧ s.admin = ⟨e, σ⟩ ∧ W.provider.AdminInitial v ⟨e, σ⟩ ∧
    W.provider.sessionRequest m = some kk ∧ W.provider.authorization.auth kk = some (s.principal, cl) ∧
    W.provider.authorization.allow s.principal cl W.provider.createSession ∧
    ∃ T, W.provider.sessionInit v = some (s.principal, cl, T)

/-- The sessions through a transition: kept (possibly marked requested), dropped, or recorded
    at a spawn of the transition. -/
theorem transition_sessions {Λk : LocalView E C} {xk x' : SessionProviderState E Msg Usr} {o : List (LocalStep E C)}
    (ht : (o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') :
    x'.userProvider = xk.userProvider ∧ ∀ s ∈ x'.sessions,
      (∃ s0 ∈ xk.sessions, s0.admin = s.admin ∧ s0.principal = s.principal ∧ s0.requester = s.requester ∧
        (s.stage = s0.stage ∨ (s.stage = .requested ∧
          ∃ d, LocalStep.write xk.userProvider d (MessageMultiset.single (W.userRequest s.principal s.admin)) ∈ o))) ∨
      (s.stage = .fresh ∧ W.RecordedAt o s) := by
  have keep : ∀ (l : List (SessionEntry E Usr)), (∀ s ∈ l, s ∈ xk.sessions) → ∀ s ∈ l,
      (∃ s0 ∈ xk.sessions, s0.admin = s.admin ∧ s0.principal = s.principal ∧ s0.requester = s.requester ∧
        (s.stage = s0.stage ∨ (s.stage = .requested ∧
          ∃ d, LocalStep.write xk.userProvider d (MessageMultiset.single (W.userRequest s.principal s.admin)) ∈ o))) ∨
      (s.stage = .fresh ∧ W.RecordedAt o s) :=
    fun l hl s hs => .inl ⟨s, hl s hs, rfl, rfl, rfl, .inl rfl⟩
  rcases ht with ⟨-, rfl⟩ | ⟨m, ρ, rest, -, ⟨-, rfl⟩ | ⟨rfl, -⟩ |
      ⟨v, e, σ, gs, f, τ', k, u, c, -, -, hprov, -, -, hadm, hreq, hauth, rfl, rfl⟩⟩ |
      ⟨m, rest, -, ⟨-, rfl⟩ | ⟨v, e, σ, gs, k, u, c, -, hprov, -, -, hadm, hreq, hauth, rfl, rfl⟩⟩ |
      ⟨pre, s, post, hs, -, rfl, rfl⟩ | ⟨pre, s, post, g, f, τ', hs, -, rfl, rfl⟩
  · exact ⟨rfl, keep _ fun _ h => h⟩
  · exact ⟨rfl, keep _ fun _ h => h⟩
  · exact ⟨rfl, keep _ fun _ h => h⟩
  rotate_left
  · exact ⟨rfl, keep _ fun _ h => h⟩
  rotate_right
  all_goals try (
      refine ⟨rfl, fun s' hs' => ?_⟩
      rcases List.mem_cons.1 hs' with rfl | h
      · obtain ⟨k', u', c', hreq', hauth', hallow, -, -, ⟨T, hT, -⟩, -⟩ := hprov
        rw [hreq] at hreq'; injection hreq' with hk; subst hk
        rw [hauth] at hauth'; injection hauth' with hau; injection hau with hu hc; subst hu hc
        refine .inr ⟨rfl, v, e, σ, m, k, _, ?_, rfl, hadm, hreq, hauth, hallow, T, hT⟩
        simp [GenericProvider.provisioningSteps, GenericProvider.externalProvisioningSteps]
      · exact .inl ⟨s', h, rfl, rfl, rfl, .inl rfl⟩)
  all_goals first
    | -- the User executor request: the session marked requested
      refine ⟨rfl, fun s' hs' => ?_⟩
      rcases List.mem_append.1 hs' with h | h
      · exact .inl ⟨s', by rw [hs]; exact List.mem_append_left _ h, rfl, rfl, rfl, .inl rfl⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact .inl ⟨s, by rw [hs]; simp, rfl, rfl, rfl, .inr ⟨rfl, _, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
      · exact .inl ⟨s', by rw [hs]; simp [h], rfl, rfl, rfl, .inl rfl⟩
    | -- the finishing transition: the session dropped
      refine ⟨rfl, fun s' hs' => .inl ⟨s', ?_, rfl, rfl, rfl, .inl rfl⟩⟩
      rw [hs]
      rcases List.mem_append.1 hs' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)


/-! ## The session invariant -/

theorem recordedAt_congr {o o' : List (LocalStep E C)} {s s' : SessionEntry E Usr} (ho : ∀ t ∈ o, t ∈ o')
    (ha : s.admin = s'.admin) (hp : s.principal = s'.principal) (h : W.RecordedAt o s) : W.RecordedAt o' s' := by
  obtain ⟨v, e, σ, m, kk, cl, hs, hadm, hai, hreq, hau, hal, T, hT⟩ := h
  rw [ha] at hadm; rw [hp] at hau hal hT
  exact ⟨v, e, σ, m, kk, cl, ho _ hs, hadm, hai, hreq, hau, hal, T, hT⟩

/-- The session invariant at the start of commit `k`: every session was recorded at a spawn of an
    earlier commit; once requested, the User executor request for its principal and `e⁺` was
    written through the configured endpoint in an earlier commit; once answered with `g`, the
    User Provider's answer was read through that endpoint in an earlier commit. -/
def SessionInvariant (W : SessionProviderWitness E Msg K Usr Cl Q Nm Dsc) (h : List (CommittedExecution E C))
    (k : Nat) (x : SessionProviderState E Msg Usr) : Prop :=
  ∀ s ∈ x.sessions, (∃ k' c', k' < k ∧ h[k']? = some c' ∧ W.RecordedAt c'.steps s) ∧
    (s.stage ≠ .fresh → ∃ k' c' d, k' < k ∧ h[k']? = some c' ∧
      LocalStep.write x.userProvider d (MessageMultiset.single (W.userRequest s.principal s.admin)) ∈ c'.steps) ∧
    ∀ g, s.stage = .answered g → ∃ k' c', k' < k ∧ h[k']? = some c' ∧ ∃ u μ,
      LocalStep.read x.userProvider u (MessageMultiset.single μ) ∈ c'.steps ∧
      W.userAnswer μ = some (W.userRequest s.principal s.admin, g)

theorem sessionInvariant_mono {h : List (CommittedExecution E C)} {k k' : Nat} (hkk : k ≤ k')
    {x : SessionProviderState E Msg Usr} (hI : W.SessionInvariant h k x) : W.SessionInvariant h k' x := by
  intro s hs
  obtain ⟨⟨a, c, ha, hc, hr⟩, hq, hn⟩ := hI s hs
  refine ⟨⟨a, c, Nat.lt_of_lt_of_le ha hkk, hc, hr⟩, fun hf => ?_, fun g hg => ?_⟩
  · obtain ⟨a, c, d, ha, hc, hw⟩ := hq hf
    exact ⟨a, c, d, Nat.lt_of_lt_of_le ha hkk, hc, hw⟩
  · obtain ⟨a, c, ha, hc, hr⟩ := hn g hg
    exact ⟨a, c, Nat.lt_of_lt_of_le ha hkk, hc, hr⟩

/-- A non-empty commit of the witness, with its intake. -/
theorem commit_intake {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (W.program I τ).Translation Λ w)
    (hne : w ≠ []) :
    ∃ x0 wi Λk xk evs o x', W.decode Λ.data = some x0 ∧ (W.program I τ).Intake Λ x0 wi Λk xk evs ∧
      ((o = [] ∧ x' = xk) ∨ W.Transition Λk xk o x') ∧ w = wi ++ o ++ [.compute (W.enc x')] ∧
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
  · rcases ht' with ⟨rfl, -⟩ | ht'
    · simp at ho
    · exact absurd (ho ▸ List.mem_append_right o' (List.mem_singleton_self _)) (terminate_not_mem_transition ht')

section History

variable (hget : ∀ x, W.decode (W.enc x) = some x) {d0 : MessageMultiset Msg} {x00 : SessionProviderState E Msg Usr}
  (h0 : W.decode d0 = some x00) (hs0 : x00.sessions = []) {h : List (CommittedExecution E (MessageMultiset Msg))}
  (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps)
include hget h0 hs0 hl hB

/-- The session invariant holds at the start of every commit of a linked history from data with
    no session. -/
theorem sessionInvariant_all :
    ∀ k c, h[k]? = some c → ∃ x, W.decode c.view.data = some x ∧ W.SessionInvariant h k x := by
  obtain ⟨hfirst, hnext⟩ := linked_getElem hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    exact ⟨x00, hd ▸ h0, by intro s hs; rw [hs0] at hs; exact absurd hs List.not_mem_nil⟩
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hI⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    have hBc := hB h[k] (List.getElem_mem hlt)
    by_cases hne : h[k].steps = []
    · simp only [commitFinalView, hne, viewAfterSteps, Option.map_some] at hfin
      injection hfin with hp
      exact ⟨x, hp ▸ hx, sessionInvariant_mono (Nat.le_succ k) hI⟩
    · obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := commit_intake hBc hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      have F := intake_facts hi
      obtain ⟨Λ', rfl⟩ := commit_not_terminate F ht (hw ▸ hlx)
      have hv : commitFinalView h[k] = some Λ' := by
        simp only [commitFinalView]; exact localExecutionPath_viewAfterSteps hlx.2
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.data = c'.view.data := hp
      have hpr : Λ'.data = W.enc x' := final_data (hw ▸ hlx)
      refine ⟨x', by rw [← hp, hpr]; exact hget x', ?_⟩
      have hwi : ∀ t ∈ wi, t ∈ h[k].steps := fun t ht => by
        rw [hw]; exact List.mem_append_left _ (List.mem_append_left _ ht)
      have ho : ∀ t ∈ o, t ∈ h[k].steps := fun t ht => by
        rw [hw]; exact List.mem_append_left _ (List.mem_append_right _ ht)
      obtain ⟨hup, hS⟩ := intake_sessions hi
      obtain ⟨hup', hT⟩ := transition_sessions ht
      intro s hs
      rcases hT s hs with ⟨s0, hs0', ha0, hp0, -, hst0⟩ | ⟨hfr, hrec⟩
      · obtain ⟨s00, hs00, ha00, hp00, -, hst00⟩ := hS s0 hs0'
        obtain ⟨hR, hQ, hN⟩ := hI s00 hs00
        refine ⟨?_, fun hf => ?_, fun g hg => ?_⟩
        · obtain ⟨a, c, ha, hc', hr⟩ := hR
          exact ⟨a, c, Nat.lt_succ_of_lt ha, hc', recordedAt_congr (fun _ h => h) (ha00.trans ha0) (hp00.trans hp0) hr⟩
        · -- requested or answered: the request was written
          rw [hup', hup]
          rcases hst0 with e0 | ⟨-, d, hwr⟩
          · have hf0 : s0.stage ≠ .fresh := e0 ▸ hf
            have hf00 : s00.stage ≠ .fresh := by
              rcases hst00 with e00 | ⟨g, hq, -⟩
              · exact e00 ▸ hf0
              · rw [hq]; exact fun h => by cases h
            obtain ⟨a, c, d, ha, hc', hwr⟩ := hQ hf00
            rw [ha00, hp00, ha0, hp0] at hwr
            exact ⟨a, c, d, Nat.lt_succ_of_lt ha, hc', hwr⟩
          · rw [hup] at hwr
            exact ⟨k, h[k], d, Nat.lt_succ_self k, hc, ho _ hwr⟩
        · rw [hup', hup]
          rcases hst0 with e0 | ⟨hq, -⟩
          · rcases hst00 with e00 | ⟨g', -, hg', u, μ, hr, hua⟩
            · obtain ⟨a, c, ha, hc', u, μ, hr, hua⟩ := hN g (by rw [← e00, ← e0]; exact hg)
              rw [ha00, hp00, ha0, hp0] at hua
              exact ⟨a, c, Nat.lt_succ_of_lt ha, hc', u, μ, hr, hua⟩
            · rw [e0, hg'] at hg; injection hg with hg; subst hg
              rw [ha0, hp0] at hua
              exact ⟨k, h[k], Nat.lt_succ_self k, hc, u, μ, hwi _ hr, hua⟩
          · rw [hq] at hg; cases hg
      · refine ⟨⟨k, h[k], Nat.lt_succ_self k, hc, recordedAt_congr ho rfl rfl hrec⟩, fun hf => absurd hfr hf,
          fun g hg => ?_⟩
        rw [hfr] at hg; cases hg

/-! ## Steps 3–5 of the Session Provider's initialization -/

/-- **Session initialization, the Session Provider's part.** Every commit of a linked history (from
    data with no session) that writes an environment message finishes a session `s`:
    * role-specific: `s` was recorded at a spawn of an earlier commit (`RecordedAt`: `e⁺`, the
      first admin end `Mgmt₀ = {e⁻}`, the principal authenticated and allowed `createSession`,
      and the table for that principal). The User executor request for that principal and
      `e⁺` was written through the configured User Provider endpoint in an earlier commit, and
      the User Provider's answer with `g` was read there, in this commit or earlier;
    * structural: the commit delivers `U`'s environment by substitution across `e⁺`
      (`EnvironmentDelivery`), moves `e⁺` over `g`, and moves `g` over itself or to the
      requester;
    * relinquishment: at its end the provider owns none of `e⁺`, `f⁺` and `g`, if it holds none
      of `e⁻`, `ḡ` and the requester's far end (composition: `R`'s spawn end, the User
      Provider's handover, the requester). -/
theorem session_initialization (hE : W.EnvironmentMessages) {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) {i : Nat} {g : Endpoint E} {u v : C} {μ : Msg}
    (hst : c.steps[i]? = some (LocalStep.write g u v)) (hμ : 0 < MessageMultiset.count μ v)
    (henv : W.π.env μ ≠ none) :
    ∃ x s f τ' Λ', W.decode c.view.data = some x ∧
      (∃ k' c', k' < k ∧ h[k']? = some c' ∧ W.RecordedAt c'.steps s) ∧
      (∃ k' c' d, k' < k ∧ h[k']? = some c' ∧
        LocalStep.write x.userProvider d (MessageMultiset.single (W.userRequest s.principal s.admin)) ∈ c'.steps) ∧
      (∃ k' c', k' ≤ k ∧ h[k']? = some c' ∧ ∃ u μ,
        LocalStep.read x.userProvider u (MessageMultiset.single μ) ∈ c'.steps ∧
        W.userAnswer μ = some (W.userRequest s.principal s.admin, g)) ∧
      EnvironmentDelivery W.π g (some s.admin) ⟨f, τ'⟩ c.steps ∧
      LocalStep.transfer s.admin g ∈ c.steps ∧ LocalStep.transfer g (s.requester.getD g) ∈ c.steps ∧
      commitFinalView c = some Λ' ∧
      (¬ c.view.owned s.admin.dual → ¬ c.view.owned g.dual → ¬ c.view.owned (s.requester.getD g).dual →
        ¬ Λ'.owned s.admin ∧ ¬ Λ'.owned ⟨f, τ'⟩ ∧ ¬ Λ'.owned g) ∧
      LocalStep.duplicate s.admin f τ' ∈ c.steps ∧ LocalStep.transfer ⟨f, τ'⟩ g ∈ c.steps ∧
      (∀ sl ∈ c.steps, ∀ p q, sl = LocalStep.transfer p q →
        (p = ⟨f, τ'⟩ ∧ q = g) ∨ (p = s.admin ∧ q = g) ∨ (p = g ∧ q = s.requester.getD g)) ∧
      (∀ sl ∈ c.steps, ∀ e, sl ≠ LocalStep.close e) ∧
      (¬ c.view.owned s.admin.dual → ¬ c.view.owned g.dual →
        (⟨f, τ'⟩ : Endpoint E) ≠ s.admin.dual ∧ s.admin ≠ s.admin.dual ∧ g ≠ s.admin.dual ∧
        (⟨f, τ'⟩ : Endpoint E) ≠ g.dual ∧ s.admin ≠ g.dual ∧ g ≠ g.dual ∧
        (⟨f, τ'⟩ : Endpoint E) ≠ ⟨f, τ'.flip⟩ ∧ s.admin ≠ ⟨f, τ'.flip⟩ ∧ g ≠ ⟨f, τ'.flip⟩ ∧
        s.admin ≠ ⟨f, τ'⟩ ∧ g ≠ ⟨f, τ'⟩) := by
  have hne : c.steps ≠ [] := by intro h0; rw [h0] at hst; simp at hst
  obtain ⟨x, hx, hI⟩ := sessionInvariant_all hget h0 hs0 hl hB k c hk
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := commit_intake (hB c (List.mem_of_getElem? hk)) hne
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  have F := intake_facts hi
  -- the write is the transition's
  have hmem : LocalStep.write g u v ∈ o := by
    have hm := List.mem_of_getElem? hst
    rw [hw] at hm
    rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · rcases F.steps _ hm with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
      · exact hm
    · simp at hm
  obtain ⟨pre, s, post, f, τ', hs, hsg, rfl, rfl⟩ := transition_env_write hE ht hmem hμ henv
  obtain ⟨Λ', rfl⟩ := commit_not_terminate F ht (hw ▸ hlx)
  have hv : commitFinalView c = some Λ' := by
    simp only [commitFinalView]; exact localExecutionPath_viewAfterSteps hlx.2
  obtain ⟨hup, hS⟩ := intake_sessions hi
  obtain ⟨s0, hs0', ha0, hp0, -, hst0⟩ := hS s (by rw [hs]; simp)
  obtain ⟨hR, hQ, hN⟩ := hI s0 hs0'
  have hown : Λk.owned = c.view.owned :=
    UserExecutorWitness.viewAfterSteps_owned_eq (Msg := Msg) wi
      (fun t ht => (F.steps t ht).elim (fun h => .inl h) (fun h => .inr (.inl h))) F.view
  have hp := hlx.2
  rw [hw, List.append_assoc] at hp
  have hp2 := localExecutionPath_suffix hp F.view
  have hmem : ∀ sl ∈ c.steps, sl ∈ wi ∨ sl ∈ W.finishSteps (W.enc { xk with sessions := pre ++ post }) s.admin g f τ' s.requester ∨
      ∃ d'', sl = LocalStep.compute d'' := by
    intro sl hsl
    rw [hw] at hsl
    rcases List.mem_append.1 hsl with h | h
    · rcases List.mem_append.1 h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · simp only [List.mem_singleton] at h; exact .inr (.inr ⟨_, h⟩)
  refine ⟨x, s, f, τ', Λ', hx, ?_, ?_, ?_, ?_, ?_, ?_, hv, fun ha hg hr => ?_, ?_, ?_, ?_, ?_,
    fun ha hg => finish_distinct hp2 (hown ▸ ha) (hown ▸ hg)⟩
  · obtain ⟨a, c', ha, hc', hrec⟩ := hR
    exact ⟨a, c', ha, hc', recordedAt_congr (fun _ h => h) ha0 hp0 hrec⟩
  · have hf0 : s0.stage ≠ .fresh := by
      rcases hst0 with e0 | ⟨g', hq, -⟩
      · rw [← e0, hsg]; exact fun h => by cases h
      · rw [hq]; exact fun h => by cases h
    obtain ⟨a, c', d, ha, hc', hwr⟩ := hQ hf0
    rw [ha0, hp0] at hwr
    exact ⟨a, c', d, ha, hc', hwr⟩
  · rcases hst0 with e0 | ⟨g', -, hg', u', μ', hr, hua⟩
    · obtain ⟨a, c', ha, hc', u', μ', hr, hua⟩ := hN g (by rw [← e0]; exact hsg)
      rw [ha0, hp0] at hua
      exact ⟨a, c', Nat.le_of_lt ha, hc', u', μ', hr, hua⟩
    · rw [hsg] at hg'; injection hg' with hg'; subst hg'
      refine ⟨k, c, Nat.le_refl k, hk, u', μ', ?_, hua⟩
      rw [hw]; exact List.mem_append_left _ (List.mem_append_left _ hr)
  · rw [hw]; exact finish_delivery hE F.steps
  · rw [hw]; simp [finishSteps]
  · rw [hw]; simp [finishSteps]
  · -- relinquishment, on the view after the intake (same endpoints)
    exact finish_relinquishes hp2 (hown ▸ ha) (hown ▸ hg) (hown ▸ hr)
  · rw [hw]; simp [finishSteps]
  · rw [hw]; simp [finishSteps]
  · intro sl hsl p q hpq
    subst hpq
    rcases hmem _ hsl with h | h | ⟨_, h⟩
    · rcases F.steps _ h with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
    · simp only [finishSteps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        reduceCtorEq, false_or, or_false, LocalStep.transfer.injEq] at h
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · cases h
  · intro sl hsl e he
    subst he
    rcases hmem _ hsl with h | h | ⟨_, h⟩
    · rcases F.steps _ h with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
    · simp [finishSteps] at h
    · cases h

end History

end SessionProviderWitness

end Witness

end Entelia.SEL
