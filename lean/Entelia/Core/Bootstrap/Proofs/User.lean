/-
  Entelia-Core — Proofs: the User (`spec/core.md`: the User program)

  * program refinement for the User: its program is a well-formed Standard Program (`user_wellFormed`).
  * Program-level provenance: channel events leave the User's state unchanged (`user_channel_event`),
    external events append their items (`user_external_event`); every item of the state an intake
    reaches was in the decoded state or came with an external event of that intake
    (`user_intake_items`); every write of a User commit is on `e₀⁺` and is the request of an item
    of that state (`user_write_request`, `user_provenance`).
  * Retention: the User's commits keep `e₀⁺` (`user_keeps_e0`), so in every state of a Concrete Execution
    Model run in which the User conforms with canonical names, restores included, the User owns `e₀⁺`
    (`user_retention`, from Concrete Execution Model's `registry_entries_owned` with the constant entry
    `e₀⁺`).
-/

import Entelia.Core.Bootstrap
import Entelia.Core.StandardProgram.Proofs.Paths

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized

set_option linter.unusedSectionVars false

variable {N E K C : Type} [DecidableEq N] [DecidableEq E] [CommMonoid C]

namespace Bootstrap.UserRootParams

variable (A : UserRootParams N E K C)

theorem mem_sendFragment {d : C} {s : LocalStep E C} :
    ∀ {rs : List (RootRequest N E K)}, s ∈ A.sendFragment d rs →
      ∃ r ∈ rs, s = .compute (d + A.requestEnc r) ∨ s = .write A.e0 d (A.requestEnc r)
  | [], h => absurd h List.not_mem_nil
  | r :: rs, h => by
    simp only [sendFragment, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨r, List.mem_cons_self, Or.inl h⟩
    · exact ⟨r, List.mem_cons_self, Or.inr h⟩
    · obtain ⟨r', hr, h'⟩ := mem_sendFragment h
      exact ⟨r', List.mem_cons_of_mem _ hr, h'⟩

/-- The request an item asks for. -/
def RequestOf : AdminItem N E K → C → Prop
  | .send r, v => v = A.requestEnc r
  | .registerVia n _, v => ∃ f, v = A.requestEnc (.register n f)

variable {I : Instance E C} {τ : I.T}

/-- Program refinement for the User: a well-formed Standard Program, when its states are typed `τ`. -/
theorem user_wellFormed (hge : ∀ x, A.userDec (A.userEnc x) = some x)
    (hty : ∀ x, typeOf I (A.userEnc x) = some τ) : (A.userProgram I τ).WellFormed where
  dec_enc := hge
  typed := hty
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ (⟨rs, _, _, rfl⟩ | ⟨n, p, g, σ', _, rfl⟩) hs
    · obtain ⟨r, _, h | h⟩ := A.mem_sendFragment hs <;> cases h
    · simp [registerFragment] at hs
  no_read := by
    rintro _ x o _ p u v (⟨rs, _, _, rfl⟩ | ⟨n, q, g, σ', _, rfl⟩) hs
    · obtain ⟨r, _, h | h⟩ := A.mem_sendFragment hs <;> cases h
    · simp [registerFragment] at hs

/-- Channel events leave the User's state unchanged. -/
theorem user_channel_event {Λ : LocalView E C} {x x' : List (AdminItem N E K)} {p : Endpoint E} {m : C}
    (h : (A.userProgram I τ).H Λ x (.channel p m) x') : x' = x := h

/-- External events append their items. -/
theorem user_external_event {Λ : LocalView E C} {x x' l : List (AdminItem N E K)}
    (h : (A.userProgram I τ).H Λ x (.external l) x') : x' = x ++ l := h

/-- Items enter the User's state only with external events: every item of the state an intake
    reaches was in the state it started from, or came with an external event it took in. -/
theorem user_intake_items :
    ∀ {Λ : LocalView E C} {x : List (AdminItem N E K)} {w : List (LocalStep E C)} {Λk : LocalView E C}
      {xk : List (AdminItem N E K)} {evs : List (InputEvent E C (List (AdminItem N E K)))},
      (A.userProgram I τ).Intake Λ x w Λk xk evs →
      ∀ i ∈ xk, i ∈ x ∨ ∃ l, InputEvent.external l ∈ evs ∧ i ∈ l
  | _, _, _, _, _, _, .nil _ _, _, hi => Or.inl hi
  | _, _, _, _, _, _, .channel (x1 := x1) _ hh hrest, i, hi => by
    have hx : x1 = _ := hh
    rw [hx] at hrest
    rcases user_intake_items hrest i hi with h | ⟨l, hl, hil⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, hil⟩
  | _, x, _, _, _, _, .external (x1 := x1) (i := l) _ hh hrest, i, hi => by
    let l' : List (AdminItem N E K) := l
    have hx : (x1 : List (AdminItem N E K)) = x ++ l' := hh
    rw [hx] at hrest
    rcases user_intake_items hrest i hi with h | ⟨l', hl, hil⟩
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨l', List.mem_cons_self, h⟩
    · exact Or.inr ⟨l', List.mem_cons_of_mem _ hl, hil⟩

/-- Every write of a User commit is on `e₀⁺`, and writes the request of an item of the state
    the commit's intake reached. -/
theorem user_write_request {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (A.userProgram I τ).Translation Λ w)
    {p : Endpoint E} {d v : C} (hw : LocalStep.write p d v ∈ w) :
    p = A.e0 ∧ ∃ (x0 : List (AdminItem N E K)) (wi : List (LocalStep E C)) (Λk : LocalView E C)
      (xk : List (AdminItem N E K)) (evs : List (InputEvent E C (List (AdminItem N E K)))),
      A.userDec Λ.data = some x0 ∧ (A.userProgram I τ).Intake Λ x0 wi Λk xk evs ∧
      ∃ i ∈ xk, A.RequestOf i v := by
  obtain ⟨x0, h0, ⟨rfl, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, rfl, _⟩⟩ := hB
  · exact absurd hw List.not_mem_nil
  · rcases List.mem_append.1 hw with hw | hw
    · rcases List.mem_append.1 hw with hw | hw
      · exact (StandardProgram.intake_readOrCompute hi _ hw).elim
      · rcases ht with ⟨rfl, _⟩ | (⟨rs, _, hx, rfl⟩ | ⟨n, q, g, σ, hx, rfl⟩)
        · exact absurd hw List.not_mem_nil
        · obtain ⟨r, hr, h | h⟩ := A.mem_sendFragment hw
          · cases h
          · injection h with h1 h2 h3
            subst h1 h3
            refine ⟨rfl, x0, wi, Λk, xk, evs, h0, hi, .send r, ?_, rfl⟩
            let y : List (AdminItem N E K) := x'
            have hx' : (xk : List (AdminItem N E K)) = rs.map AdminItem.send ++ y := hx
            rw [hx']
            exact List.mem_append_left _ (List.mem_map_of_mem hr)
        · simp only [registerFragment, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with h | h | h | h
          · cases h
          · cases h
          · cases h
          · injection h with h1 h2 h3
            subst h1 h3
            refine ⟨rfl, x0, wi, Λk, xk, evs, h0, hi, .registerVia n q, ?_, _, rfl⟩
            have hx' : (xk : List (AdminItem N E K)) = AdminItem.registerVia n q :: (x' : List (AdminItem N E K)) := hx
            rw [hx']
            exact List.mem_cons_self
    · rcases hf with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp at hw
      · exact absurd hw List.not_mem_nil

/-- Program-level provenance (the User program): every write of a User commit is on `e₀⁺` and is the request
    of an item that was in the User's decoded state or came with an external event the commit
    took in; channel events contribute no item (`user_channel_event`). -/
theorem user_provenance {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (A.userProgram I τ).Translation Λ w)
    {p : Endpoint E} {d v : C} (hw : LocalStep.write p d v ∈ w) :
    p = A.e0 ∧ ∃ (x0 : List (AdminItem N E K)) (evs : List (InputEvent E C (List (AdminItem N E K))))
      (i : AdminItem N E K), A.userDec Λ.data = some x0 ∧
      (∃ wi Λk xk, (A.userProgram I τ).Intake Λ x0 wi Λk xk evs) ∧
      (i ∈ x0 ∨ ∃ l, InputEvent.external l ∈ evs ∧ i ∈ l) ∧ A.RequestOf i v := by
  obtain ⟨hp, x0, wi, Λk, xk, evs, h0, hi, i, hxi, hr⟩ := A.user_write_request hB hw
  exact ⟨hp, x0, evs, i, h0, ⟨wi, Λk, xk, hi⟩, A.user_intake_items hi i hxi, hr⟩

/-- The User's commits keep `e₀⁺`. -/
theorem user_keeps_e0 {Λ Λ' : LocalView E C} {lw : List (LocalStep E C)} (hB : (A.userProgram I τ).Translation Λ lw)
    (hl : LocalExecution I.ℓ Λ lw (some Λ')) (he : Λ.owned A.e0) : Λ'.owned A.e0 := by
  obtain ⟨x0, wi, Λk, xk, evs, o, x', Λi, Λo, _, hi, ht, rfl, _, hio, ho, rfl⟩ := StandardProgram.translation_live_split hB hl
  have hi' : Λi.owned A.e0 := by rw [hio]; exact he
  show Λo.owned A.e0
  rcases ht with ⟨rfl, _⟩ | (⟨rs, _, _, rfl⟩ | ⟨n, p, g, σ, _, rfl⟩)
  · have h' : some Λo = some Λi := ho
    cases h'; exact hi'
  · have hrcw : ∀ s ∈ A.sendFragment (A.userEnc xk) rs, ReadComputeOrWrite s := by
      intro s hs
      obtain ⟨r, _, h | h⟩ := A.mem_sendFragment hs <;> (subst h; trivial)
    rw [localExecutionPath_readComputeOrWrite_owned ho hrcw]; exact hi'
  · simp only [registerFragment, LocalExecutionPath, applyLocalStep] at ho
    obtain ⟨⟨_, hng⟩, _, _, _, hΛ⟩ := ho
    have hΛ' := Option.some.inj hΛ
    subst hΛ'
    have hne : A.e0 ≠ ⟨g, σ⟩ := by
      intro h
      exact hng ⟨A.e0.sign, by rw [show (⟨g, A.e0.sign⟩ : Endpoint E) = A.e0 by rw [h]]; exact hi'⟩
    exact ⟨Or.inl (Or.inl hi'), Or.inl hne⟩

end Bootstrap.UserRootParams

/-! ## Retention over a run -/

section Retention

open Entelia.CEM

variable {W X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {I : Instance (ChannelName E0 X) C} {M0 : RawState4 U (ChannelName E0 X) C}

/-- A step of a run in which the commits of the executor created `c` are empty or steps of
    program `P`, with canonical names. -/
def StepConformsTo {τ : I.T} (P : StandardProgram I τ) (c : ExecutorIdentity U) (s : DEMState W X U (ChannelName E0 X) C)
    (l : Label W X U (ChannelName E0 X) C) : Prop :=
  ∀ w x n lw, l = .commit c w x n lw → ∀ r, s.right c = some r →
    (lw = [] ∨ P.Translation r.view lw) ∧ CanonicalNames r.id r.count 1 lw

/-- Retention (the User program): in every state of a Concrete Execution Model run in which the User `u₀`
    conforms with canonical names, from an initial state where it owns `e₀⁺`, the User owns `e₀⁺` while it
    is live. Worker faults and restores included; nothing is assumed of other executors. -/
theorem Bootstrap.user_retention (A : Bootstrap.UserRootParams N (ChannelName E0 X) K C) {τ : I.T} (hv : Valid4 M0) {u0 : U}
    (h0 : ownerOf M0 A.e0 = some u0) {s : DEMState W X U (ChannelName E0 X) C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, CEMStep I.ℓ M0 s l s' ∧
      StepConformsTo (A.userProgram I τ) (.initial u0) s l⟩ (distributedInit M0) s) :
    ∀ b d, (identities M0 s.k.J).executor b = some (.initial u0) → s.k.M.2.lookup b = some d →
      ownerOf s.k.M A.e0 = some b := by
  have hmap : ∀ s1 s2 : DEMState W X U (ChannelName E0 X) C,
      StateMachine.Steps ⟨fun s s' => ∃ l, CEMStep I.ℓ M0 s l s' ∧
        StepConformsTo (A.userProgram I τ) (.initial u0) s l⟩ s1 s2 →
      StateMachine.Steps ⟨fun s s' => ∃ l,
        CEM.RegistryKeepingStep I.ℓ M0 (fun _ q => q = A.e0) (.initial u0) s l s'⟩ s1 s2 := by
    intro s1 s2 h
    induction h with
    | refl => exact .refl _
    | step hst _ ih =>
      obtain ⟨l, h1, h2⟩ := hst
      refine .step ⟨l, h1, fun w x n lw hl r hr => ?_⟩ ih
      obtain ⟨hp, hc⟩ := h2 w x n lw hl r hr
      refine ⟨?_, hc⟩
      rcases hp with rfl | hp
      · intro Λ' hlx; exact absurd rfl hlx.1
      · intro Λ' hlx hown q hq
        subst hq
        exact A.user_keeps_e0 hp hlx (hown _ rfl)
  have hinit : CEM.RegistrationConsistentAt M0 (fun _ q => q = A.e0) (.initial u0) [] := by
    intro b d q hb _ hq
    subst hq
    have hb' : (if b ∈ M0.2.dom then some (ExecutorIdentity.initial b) else none) = some (ExecutorIdentity.initial u0) := hb
    split at hb'
    · injection hb' with h; injection h with h; subst h; exact h0
    · cases hb'
  intro b d hb hd
  exact CEM.registry_entries_owned hv hinit (hmap _ _ hs) b d A.e0 hb hd rfl

end Retention

end Entelia.Core
