/-
  Entelia-Core — Proofs: the User–Root composition (`spec/core.md`: the User program, the Root program)

  For a Concrete Execution Model run in which the User `u₀` and Root `r₀` conform with canonical names
  (`UserRootStep`), from `M₀` where `u₀` owns `e₀⁺` and Root `e₀⁻`, in every state, Worker
  faults and restores included:

  * the User never ends, and owns `e₀⁺` (`user_live_retains_e0`, from `user_retention`);
  * Root's entries are endpoints it owns, Root keeps `e₀⁻`, and `e₀⁻` is never an entry
    (`root_configuration_endpoint`): the administrative configuration endpoint itself is never
    registered;
  * request provenance (`request_provenance`), in the free payload monoid: every message
    occurrence read from `e₀⁺`'s payload in the replayed history (Root's reads through `e₀⁻`
    are these) was written at `e₀⁺` by a commit of the User, earlier in that history, whose
    local execution is a step of `B_User` from a view holding the User's data at that point of
    the history, and which the record realizes; and in it, that write is the request of an item
    that was in the User's state or came with an external event of the commit
    (`user_provenance`). Structural part: retention and message provenance; program part: the User's
    handlers and transitions. `H_admin` (the External API of `u` is the administrator's)
    is the external assumption that makes those external events administrative inputs.
  * name uniqueness over a run (`root_names_unique`, program invariant preservation).
-/

import Entelia.Core.Bootstrap.Proofs.RootRun

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM

set_option linter.unusedSectionVars false

variable {N K C : Type} [DecidableEq N] [CommMonoid C]
variable {W X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {I : Instance (ChannelName E0 X) C} {M0 : RawState4 U (ChannelName E0 X) C}

local notation "E" => ChannelName E0 X

/-- A step of a Concrete Execution Model run in which the User `u₀` and Root `r₀` conform with canonical
names. -/
def Bootstrap.UserRootStep (A : Bootstrap.UserRootParams N E K C) (I : Instance E C) (τu τr : I.T) (M0 : RawState4 U E C)
    (u0 r0 : U) (s : DEMState W X U E C) (l : Label W X U E C) (s' : DEMState W X U E C) : Prop :=
  CEMStep I.ℓ M0 s l s' ∧ StepConformsTo (A.userProgram I τu) (.initial u0) s l ∧
    StepConformsTo (A.rootProgram I τr) (.initial r0) s l

theorem steps_mono {α : Type} {R R' : α → α → Prop} (h : ∀ a b, R a b → R' a b) {a b : α}
    (hs : StateMachine.Steps ⟨R⟩ a b) : StateMachine.Steps ⟨R'⟩ a b := by
  induction hs with
  | refl => exact .refl _
  | step hst _ ih => exact .step (h _ _ hst) ih

/-! ## The User never ends and keeps `e₀⁺` -/

/-- A User commit contains no `terminate`. -/
theorem Bootstrap.user_no_term (A : Bootstrap.UserRootParams N E K C) {τ : I.T} {Λ : LocalView E C} {lw : List (LocalStep E C)} (hB : (A.userProgram I τ).Translation Λ lw) :
    LocalStep.terminate ∉ lw := by
  obtain ⟨_, _, ⟨rfl, _⟩ | ⟨wi, _, _, _, o, x', f, hi, ht, hf, rfl, _⟩⟩ := hB
  · exact List.not_mem_nil
  · intro hm
    rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · exact (StandardProgram.intake_readOrCompute hi _ hm).elim
      · rcases ht with ⟨rfl, _⟩ | (⟨rs, _, _, rfl⟩ | ⟨n, q, g, σ, _, rfl⟩)
        · exact List.not_mem_nil hm
        · obtain ⟨r, _, h | h⟩ := A.mem_sendFragment hm <;> cases h
        · simp [Bootstrap.UserRootParams.registerFragment] at hm
    · rcases hf with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp at hm
      · exact List.not_mem_nil hm

/-- A realization of a local execution without `terminate` contains no `terminate`. -/
theorem rpath_no_rede {a : U} :
    ∀ {ρ : E → E} {α : Endpoint E → C} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)}
      {ρn : E → E}, RealizationWalk a ρ α lw t ρn → LocalStep.terminate ∉ lw → ∀ b, GlobalStep.terminate b ∉ t
  | _, _, [], [], _, _, _, _, h => absurd h List.not_mem_nil
  | _, _, [], _ :: _, _, h, _, _, _ => absurd h id
  | _, _, s :: _, [], _, h, _, _, _ => by cases s <;> simp [RealizationWalk] at h
  | ρ, α, s :: lw, t0 :: t, ρn, h, hn, b, hb => by
    have hn' : LocalStep.terminate ∉ lw := fun h' => hn (List.mem_cons_of_mem _ h')
    cases s with
    | compute => obtain ⟨rfl, h⟩ := h; rcases List.mem_cons.1 hb with h1 | h1
                 · cases h1
                 · exact rpath_no_rede h hn' b h1
    | write => obtain ⟨rfl, h⟩ := h; rcases List.mem_cons.1 hb with h1 | h1
               · cases h1
               · exact rpath_no_rede h hn' b h1
    | read => obtain ⟨rfl, h⟩ := h; rcases List.mem_cons.1 hb with h1 | h1
              · cases h1
              · exact rpath_no_rede h hn' b h1
    | spawn => obtain ⟨_, _, rfl, h⟩ := h; rcases List.mem_cons.1 hb with h1 | h1
               · cases h1
               · exact rpath_no_rede h hn' b h1
    | duplicate => obtain ⟨_, _, rfl, h⟩ := h; rcases List.mem_cons.1 hb with h1 | h1
                   · cases h1
                   · exact rpath_no_rede h hn' b h1
    | transfer => obtain ⟨_, rfl, h⟩ := h; rcases List.mem_cons.1 hb with h1 | h1
                  · cases h1
                  · exact rpath_no_rede h hn' b h1
    | close => obtain ⟨rfl, h⟩ := h; rcases List.mem_cons.1 hb with h1 | h1
               · cases h1
               · exact rpath_no_rede h hn' b h1
    | terminate => exact absurd List.mem_cons_self hn

/-- A path without `terminate` removes no executor. -/
theorem execPath_dom_of_no_rede {ℓ : C → C → Prop} {a c : U} :
    ∀ {M : RawState4 U E C} {t : List (GlobalStep U E C)}, ExecutionPath ℓ a M t →
      (∀ b, GlobalStep.terminate b ∉ t) → c ∈ M.2.dom → c ∈ (applyPath M t).2.dom
  | _, [], _, _, h => h
  | M, t0 :: t, ⟨hl, ha, hw⟩, hn, h => by
    have h1 : c ∈ (apply M t0).2.dom :=
      apply_keeps_executor hl ha (fun b he => hn b (by rw [he]; exact List.mem_cons_self)) h
    have := execPath_dom_of_no_rede hw (fun b hb => hn b (List.mem_cons_of_mem _ hb)) h1
    exact this

/-- The User is live with its initial identity, at the replay of a journal. -/
def Bootstrap.UserLiveAt (M0 : RawState4 U E C) (u0 : U) (J : List (Record U E C)) : Prop :=
  u0 ∈ (replay M0 J).2.dom ∧ (identities M0 J).executor u0 = some (.initial u0)

theorem Bootstrap.userLiveAt_step (A : Bootstrap.UserRootParams N E K C) {τ : I.T} (hv : Valid4 M0) {u0 : U}
    {s s' : DEMState W X U E C} {l : Label W X U E C} (hs : DEMReachable I.ℓ M0 s)
    (hst : CEMStep I.ℓ M0 s l s') (hconf : StepConformsTo (A.userProgram I τ) (.initial u0) s l)
    (hL : AtEveryPrefix (Bootstrap.UserLiveAt M0 u0) s.k.J) : AtEveryPrefix (Bootstrap.UserLiveAt M0 u0) s'.k.J := by
  have hs' : DEMReachable I.ℓ M0 s' := distributedReachable_step hs ⟨l, hst.toDEMStep⟩
  have hV : ValidE I.ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s hs)
  have hV' : ValidE I.ℓ M0 s'.k := reachable_valid hv s'.k (projects_to_em_reachable (W := W) (X := X) s' hs')
  have hfull := atEveryPrefix_full hL
  have hd0 : u0 ∈ s.k.M.2.dom := by rw [← hV.2.2.1]; exact hfull.1
  cases hst with
  | other h hne =>
    cases h with
    | forget => assumption
    | acquire => exact hL
    | release => exact hL
    | revoke => exact hL
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n obs Λ a V k' hR hid hrep hce =>
      have hids := identities_emptyCommit hce
      obtain ⟨cre', _, _, hM, hJ, _⟩ := hce
      show AtEveryPrefix (Bootstrap.UserLiveAt M0 u0) k'.J
      rw [hJ] at hids ⊢
      refine atEveryPrefix_append hL ?_
      have hr' : replay M0 (s.k.J ++ [⟨s.k.η, cre', [], some V⟩]) = replay M0 s.k.J := by
        have h1 := hV'.2.2.1; have h2 := hV.2.2.1
        change replay M0 k'.J = k'.M at h1
        rw [hJ] at h1; rw [h1, hM, h2]
      exact ⟨by rw [hr']; exact hfull.1, by rw [hids]; exact hfull.2⟩
    | @restore i k' hr =>
      obtain ⟨_, rfl⟩ := hr
      exact atEveryPrefix_take hL _
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR hid hlx hreal hcom hnext hPN =>
    obtain ⟨_, ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
    have hids := identities_commit (M0 := M0) hJ
    have hrep' : replay M0 k'.J = k'.M := hV'.2.2.1
    show AtEveryPrefix (Bootstrap.UserLiveAt M0 u0) k'.J
    rw [hJ] at hids hrep' ⊢
    refine atEveryPrefix_append hL ?_
    have hd1 : u0 ∈ (applyPath s.k.M t).2.dom := by
      by_cases hua : u0 = a
      · subst hua
        have hc : cre = .initial u0 := Option.some.inj (hid.symm.trans hfull.2)
        subst hc
        cases r with
        | none =>
          have hterm := localExecutionPath_none_terminate hlx.1.2
          obtain ⟨hp, _⟩ := hconf w x n lw rfl _ hR
          rcases hp with rfl | hp
          · exact absurd rfl hlx.1.1
          · exact absurd hterm (Bootstrap.user_no_term A hp)
        | some Λ' =>
          exact execPath_dom_of_no_rede hw (rpath_no_rede hreal.1 (localExecutionPath_live_no_term hlx.1.2)) hd0
      · exact Decidable.byContradiction fun h' => hua (path_dom_removed hw hd0 h')
    refine ⟨by rw [hrep', hM]; exact hd1, ?_⟩
    rw [hids, path_identities_executor hw hd0 hd1]
    exact hfull.2

/-- The User never ends and owns `e₀⁺` (the User program): in every state of a Concrete Execution Model run
    in which the User conforms with canonical names, from `M₀` where it is live and owns `e₀⁺`. Worker faults
    and restores included. -/
theorem Bootstrap.user_live_retains_e0 (A : Bootstrap.UserRootParams N E K C) {τ : I.T} (hv : Valid4 M0) {u0 : U}
    (hu0 : u0 ∈ M0.2.dom) (h0 : ownerOf M0 A.e0 = some u0) {s : DEMState W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, CEMStep I.ℓ M0 s l s' ∧
      StepConformsTo (A.userProgram I τ) (.initial u0) s l⟩ (distributedInit M0) s) :
    u0 ∈ s.k.M.2.dom ∧ (identities M0 s.k.J).executor u0 = some (.initial u0) ∧
      ownerOf s.k.M A.e0 = some u0 := by
  have hinv : ∀ s1 s2 : DEMState W X U E C,
      StateMachine.Steps ⟨fun s s' => ∃ l, CEMStep I.ℓ M0 s l s' ∧
        StepConformsTo (A.userProgram I τ) (.initial u0) s l⟩ s1 s2 →
      DEMReachable I.ℓ M0 s1 → AtEveryPrefix (Bootstrap.UserLiveAt M0 u0) s1.k.J →
      DEMReachable I.ℓ M0 s2 ∧ AtEveryPrefix (Bootstrap.UserLiveAt M0 u0) s2.k.J := by
    intro s1 s2 h
    induction h with
    | refl => exact fun h1 hI => ⟨h1, hI⟩
    | step hst _ ih =>
      obtain ⟨l, h1, h2⟩ := hst
      exact fun hr hI => ih (distributedReachable_step hr ⟨l, h1.toDEMStep⟩) (Bootstrap.userLiveAt_step A hv hr h1 h2 hI)
  have hI0 : AtEveryPrefix (Bootstrap.UserLiveAt M0 u0) (distributedInit (W := W) (X := X) M0).k.J := by
    intro i _
    show Bootstrap.UserLiveAt M0 u0 (List.take i [])
    rw [List.take_nil]
    refine ⟨hu0, ?_⟩
    show (if u0 ∈ M0.2.dom then some (ExecutorIdentity.initial u0) else none) = some (ExecutorIdentity.initial u0)
    rw [if_pos hu0]
  obtain ⟨hsr, hI⟩ := hinv _ _ hs (.refl _) hI0
  have hV : ValidE I.ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s hsr)
  have hfull := atEveryPrefix_full hI
  have hd : u0 ∈ s.k.M.2.dom := by rw [← hV.2.2.1]; exact hfull.1
  obtain ⟨d, hdd⟩ := FinMap.mem_dom_iff_exists.1 hd
  exact ⟨hd, hfull.2, Bootstrap.user_retention A hv h0 hs u0 d hfull.2 hdd⟩

/-! ## The configuration endpoint is never registered -/

/-- The Root program, configuration endpoint: in every state of a run in which the User and Root conform,
    Root keeps `e₀⁻`, every entry is an endpoint Root owns, and `e₀⁻` is never an entry. -/
theorem Bootstrap.root_configuration_endpoint (A : Bootstrap.UserRootParams N E K C) {τu τr : I.T} (hv : Valid4 M0)
    (hge : ∀ x, A.rootDec (A.rootEnc x) = some x) {u0 r0 : U} (hne : u0 ≠ r0) (hu0 : u0 ∈ M0.2.dom)
    (h0u : ownerOf M0 A.e0 = some u0) {d0 : C} (hd0 : M0.2.lookup r0 = some d0)
    (hx0 : A.rootDec d0 = some ([], [])) (h0r : ownerOf M0 A.e0.dual = some r0)
    {s : DEMState W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, Bootstrap.UserRootStep A I τu τr M0 u0 r0 s l s'⟩
      (distributedInit M0) s) :
    ∀ b d x, (identities M0 s.k.J).executor b = some (.initial r0) → s.k.M.2.lookup b = some d →
      A.rootDec d = some x →
      ownerOf s.k.M A.e0.dual = some b ∧ (∀ n q, (n, q) ∈ x.1 → ownerOf s.k.M q = some b) ∧
        ∀ n, (n, A.e0.dual) ∉ x.1 := by
  have hR := Bootstrap.root_ownership_consistency A hv hge hd0 hx0 h0r
    (steps_mono (fun _ _ ⟨l, h1, _, h3⟩ => ⟨l, h1, h3⟩) hs)
  obtain ⟨_, hex, hown⟩ := Bootstrap.user_live_retains_e0 A hv hu0 h0u
    (steps_mono (fun _ _ ⟨l, h1, h2, _⟩ => ⟨l, h1, h2⟩) hs)
  intro b d x hb hd hx
  refine ⟨hR b d hb hd _ (Or.inl rfl), fun n q h => hR b d hb hd q (Or.inr ⟨x, hx, Or.inl ⟨n, h⟩⟩),
    fun n h => ?_⟩
  have h1 := hR b d hb hd A.e0 (Or.inr ⟨x, hx, Or.inr ⟨rfl, n, h⟩⟩)
  rw [hown] at h1
  have hbu : u0 = b := Option.some.inj h1
  subst hbu
  rw [hex] at hb
  exact hne (by injection hb with h; injection h)

/-! ## Request provenance -/

section Provenance

/-- The last record of a journal `J₀ ++ [rec]`: each of its writes at `e₀⁺` is by the User,
    in a local execution `lw` that is a step of `B_User` from a view `Λ` whose data is the
    User's data after `J₀`, and `rec`'s steps realize `lw` (actor `u₀`, identity renaming). -/
def Bootstrap.LastRecordWritesByUser (A : Bootstrap.UserRootParams N E K C) (I : Instance E C) (τu : I.T) (M0 : RawState4 U E C) (u0 : U)
    (J : List (Record U E C)) : Prop :=
  ∀ J0 rec, J = J0 ++ [rec] → ∀ d v, GlobalStep.write A.e0 d v ∈ rec.steps → rec.actorIdentity = .initial u0 ∧
    ∃ (Λ : LocalView E C) (lw : List (LocalStep E C)) (α : Endpoint E → C) (ρn : E → E),
      (A.userProgram I τu).Translation Λ lw ∧ LocalStep.write A.e0 d v ∈ lw ∧
      (replay M0 J0).2.lookup u0 = some Λ.data ∧ RealizationWalk u0 id α lw rec.steps ρn

/-- A record of a journal satisfying a prefix invariant is the last record of a prefix that
    satisfies it. -/
theorem prefInv_mem {P : List (Record U E C) → Prop} {J : List (Record U E C)}
    (h : AtEveryPrefix P J) {rec : Record U E C} (hm : rec ∈ J) :
    ∃ J0, (J0 ++ [rec]) <+: J ∧ P (J0 ++ [rec]) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have ht : J.take (i + 1) = J.take i ++ [J[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  refine ⟨J.take i, ht ▸ List.take_prefix _ _, ?_⟩
  rw [← ht]; exact h (i + 1) hi

/-- Under canonical names, a realized write is the local write. -/
theorem rpath_write {a : U} {x : X} {n : Nat} {q : Endpoint E} {d v : C} :
    ∀ {i : Nat} {α : Endpoint E → C} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)}
      {ρn : E → E}, RealizationWalk a id α lw t ρn → CanonicalNames x n i lw → PrescribedNames x n i t →
      GlobalStep.write q d v ∈ t → LocalStep.write q d v ∈ lw
  | _, _, [], [], _, _, _, _, h => absurd h List.not_mem_nil
  | _, _, [], _ :: _, _, h, _, _, _ => absurd h id
  | _, _, s :: _, [], _, h, _, _, _ => by cases s <;> simp [RealizationWalk] at h
  | i, α, s0 :: lw, t0 :: w, ρn, h, ⟨hc0, hc⟩, ⟨hp0, hp⟩, hm => by
    cases s0 with
    | spawn v e σ =>
      obtain ⟨c, e', rfl, hr⟩ := h
      have h1 : e = .allocated x n i := hc0 e rfl
      have h2 : e' = .allocated x n i := hp0 e' rfl
      rw [h1, h2, setAt_id_self] at hr
      rcases List.mem_cons.1 hm with h3 | h3
      · cases h3
      · exact List.mem_cons_of_mem _ (rpath_write hr hc hp h3)
    | duplicate q' f σ =>
      obtain ⟨c, f', rfl, hr⟩ := h
      have h1 : f = .allocated x n i := hc0 f rfl
      have h2 : f' = .allocated x n i := hp0 f' rfl
      rw [h1, h2, setAt_id_self] at hr
      rcases List.mem_cons.1 hm with h3 | h3
      · cases h3
      · exact List.mem_cons_of_mem _ (rpath_write hr hc hp h3)
    | transfer =>
      obtain ⟨_, rfl, hr⟩ := h
      rcases List.mem_cons.1 hm with h3 | h3
      · cases h3
      · exact List.mem_cons_of_mem _ (rpath_write hr hc hp h3)
    | compute =>
      obtain ⟨rfl, hr⟩ := h
      rcases List.mem_cons.1 hm with h3 | h3
      · cases h3
      · exact List.mem_cons_of_mem _ (rpath_write hr hc hp h3)
    | write p d' v' =>
      obtain ⟨rfl, hr⟩ := h
      rcases List.mem_cons.1 hm with h3 | h3
      · injection h3 with h4 h5 h6
        rw [renameEndpoint_id] at h4
        subst h4 h5 h6
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (rpath_write hr hc hp h3)
    | read =>
      obtain ⟨rfl, hr⟩ := h
      rcases List.mem_cons.1 hm with h3 | h3
      · cases h3
      · exact List.mem_cons_of_mem _ (rpath_write hr hc hp h3)
    | close =>
      obtain ⟨rfl, hr⟩ := h
      rcases List.mem_cons.1 hm with h3 | h3
      · cases h3
      · exact List.mem_cons_of_mem _ (rpath_write hr hc hp h3)
    | terminate =>
      obtain ⟨rfl, hr⟩ := h
      rcases List.mem_cons.1 hm with h3 | h3
      · cases h3
      · exact List.mem_cons_of_mem _ (rpath_write hr hc hp h3)

/-- Only the owner of `p` writes at `p`. -/
theorem execPath_write_owner {ℓ : C → C → Prop} {a c : U} {p : Endpoint E} {d v : C} :
    ∀ {M : RawState4 U E C} {t : List (GlobalStep U E C)}, ExecutionPath ℓ a M t →
      ownerOf M p = some c → GlobalStep.write p d v ∈ t → c = a
  | _, [], _, _, h => absurd h List.not_mem_nil
  | M, t0 :: t, ⟨hl, ha, hw⟩, hp, hm => by
    by_cases hca : c = a
    · exact hca
    · rcases List.mem_cons.1 hm with rfl | hm
      · have : ownerOf M p = some a := ha
        rw [hp] at this
        exact Option.some.inj this
      · have hp' : ownerOf (apply M t0) p = some c :=
          path_owner_keep (w := [t0]) ⟨hl, ha, trivial⟩ hca hp
        exact execPath_write_owner hw hp' hm

theorem Bootstrap.lastRecordWritesByUser_step (A : Bootstrap.UserRootParams N E K C) {τu τr : I.T} (hv : Valid4 M0) {u0 r0 : U}
    (hu0 : u0 ∈ M0.2.dom) (h0u : ownerOf M0 A.e0 = some u0) {s s' : DEMState W X U E C}
    {l : Label W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, Bootstrap.UserRootStep A I τu τr M0 u0 r0 s l s'⟩
      (distributedInit M0) s)
    (hst : Bootstrap.UserRootStep A I τu τr M0 u0 r0 s l s') (hW : AtEveryPrefix (Bootstrap.LastRecordWritesByUser A I τu M0 u0) s.k.J) :
    AtEveryPrefix (Bootstrap.LastRecordWritesByUser A I τu M0 u0) s'.k.J := by
  obtain ⟨hst, hconf, _⟩ := hst
  obtain ⟨_, hex, hown⟩ := Bootstrap.user_live_retains_e0 A hv hu0 h0u
    (steps_mono (fun _ _ ⟨l, h1, h2, _⟩ => ⟨l, h1, h2⟩) hs)
  have hreach : DEMReachable I.ℓ M0 s :=
    CEMReachable.toDistributed (steps_mono (fun _ _ ⟨l, h, _⟩ => ⟨l, h⟩) hs : CEMReachable I.ℓ M0 s)
  have hV : ValidE I.ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s hreach)
  cases hst with
  | other h hne =>
    cases h with
    | forget => assumption
    | acquire => exact hW
    | release => exact hW
    | revoke => exact hW
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n obs Λ a V k' hR hid hrep hce =>
      obtain ⟨cre', _, _, _, hJ, _⟩ := hce
      show AtEveryPrefix _ k'.J
      rw [hJ]
      refine atEveryPrefix_append hW ?_
      intro J0 rec he d v hm
      obtain ⟨_, h2⟩ := List.append_inj' he rfl
      rw [← List.singleton_inj.1 h2] at hm
      exact absurd hm List.not_mem_nil
    | @restore i k' hr =>
      obtain ⟨_, rfl⟩ := hr
      exact atEveryPrefix_take hW i
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR hid hlx hreal hcom hnext hPN =>
    obtain ⟨cre', ⟨_, hw, _⟩, hid', hJ, _⟩ := hcom
    have hcc : cre' = cre := Option.some.inj (hid'.symm.trans hid)
    subst hcc
    show AtEveryPrefix _ k'.J
    rw [hJ]
    refine atEveryPrefix_append hW ?_
    intro J0 rec he d v hm
    obtain ⟨h1, h2⟩ := List.append_inj' he rfl
    rw [← List.singleton_inj.1 h2] at hm ⊢
    subst h1
    have hua : u0 = a := execPath_write_owner hw hown hm
    subst hua
    have hc : cre' = .initial u0 := Option.some.inj (hid.symm.trans hex)
    subst hc
    obtain ⟨hp, hcan⟩ := hconf w x n lw rfl _ hR
    obtain ⟨a', hea, hla, _⟩ := ((relatedInvariant_of_reachable hv hreach).2 _ _ hR).2
    have ha' : a' = u0 := hV.2.2.2.2.2.1 a' u0 _ hea hex
    subst ha'
    rcases hp with rfl | hp
    · exact absurd rfl hlx.1.1
    · have hρ : ρ = id := rpath_id_of_canonical hreal.1 hcan hPN
      subst hρ
      refine ⟨rfl, Λ, lw, _, _, hp, rpath_write hreal.1 hcan hPN hm, ?_, hreal.1⟩
      rw [hV.2.2.1]; exact hla

/-- Every record of the history writes at `e₀⁺` only by the User, in a step of its program,
    realized from a view whose data is the User's data after the records before it. -/
theorem Bootstrap.e0_writes_by_user (A : Bootstrap.UserRootParams N E K C) {τu τr : I.T} (hv : Valid4 M0) {u0 r0 : U}
    (hu0 : u0 ∈ M0.2.dom) (h0u : ownerOf M0 A.e0 = some u0) {s : DEMState W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, Bootstrap.UserRootStep A I τu τr M0 u0 r0 s l s'⟩
      (distributedInit M0) s) :
    AtEveryPrefix (Bootstrap.LastRecordWritesByUser A I τu M0 u0) s.k.J := by
  have key : ∀ s1 s2 : DEMState W X U E C,
      StateMachine.Steps ⟨fun s s' => ∃ l, Bootstrap.UserRootStep A I τu τr M0 u0 r0 s l s'⟩ s1 s2 →
      StateMachine.Steps ⟨fun s s' => ∃ l, Bootstrap.UserRootStep A I τu τr M0 u0 r0 s l s'⟩ (distributedInit M0) s1 →
      AtEveryPrefix (Bootstrap.LastRecordWritesByUser A I τu M0 u0) s1.k.J → AtEveryPrefix (Bootstrap.LastRecordWritesByUser A I τu M0 u0) s2.k.J := by
    intro s1 s2 h
    induction h with
    | refl => exact fun _ hW => hW
    | step hst _ ih =>
      obtain ⟨l, hst⟩ := hst
      exact fun h0 hW => ih (StateMachine.Steps.trans h0 (.single ⟨l, hst⟩))
        (Bootstrap.lastRecordWritesByUser_step A hv hu0 h0u h0 hst hW)
  refine key _ _ hs (.refl _) ?_
  intro i _ J0 rec he
  have : J0 ++ [rec] = [] := by simpa [distributedInit, init] using he.symm
  simp at this

end Provenance

/-! ## Message provenance and request provenance in the free payload monoid -/

section Messages

variable {Msg : Type} [DecidableEq Msg]

theorem wrP_pos {p : Endpoint E} {m : Msg} :
    ∀ {t : List (GlobalStep U E (MessageMultiset Msg))}, 0 < MessageMultiset.count m (pathWrites p t) →
      ∃ d v, GlobalStep.write p d v ∈ t ∧ 0 < MessageMultiset.count m v
  | [], h => by simp [pathWrites, MessageMultiset.count_zero] at h
  | t0 :: t, h => by
    simp only [pathWrites, MessageMultiset.count_add] at h
    by_cases h1 : 0 < MessageMultiset.count m (stepWrites p t0)
    · cases t0 with
      | write q d v =>
        by_cases hq : q = p
        · subst hq
          have he : stepWrites q (GlobalStep.write q d v : GlobalStep U E (MessageMultiset Msg)) = v := by simp [stepWrites]
          rw [he] at h1
          exact ⟨d, v, List.mem_cons_self, h1⟩
        · simp [stepWrites, hq, MessageMultiset.count_zero] at h1
      | _ => simp [stepWrites, MessageMultiset.count_zero] at h1
    · have h2 : 0 < MessageMultiset.count m (pathWrites p t) := by omega
      obtain ⟨d, v, hm, hv⟩ := wrP_pos h2
      exact ⟨d, v, List.mem_cons_of_mem _ hm, hv⟩

theorem wrJ_pos {p : Endpoint E} {m : Msg} :
    ∀ {J : List (Record U E (MessageMultiset Msg))}, 0 < MessageMultiset.count m (journalWrites p J) →
      ∃ rec ∈ J, ∃ d v, GlobalStep.write p d v ∈ rec.steps ∧ 0 < MessageMultiset.count m v
  | [], h => by simp [journalWrites, MessageMultiset.count_zero] at h
  | j :: J, h => by
    simp only [journalWrites, MessageMultiset.count_add] at h
    by_cases h1 : 0 < MessageMultiset.count m (pathWrites p j.steps)
    · obtain ⟨d, v, hm, hv⟩ := wrP_pos h1
      exact ⟨j, List.mem_cons_self, d, v, hm, hv⟩
    · have h2 : 0 < MessageMultiset.count m (journalWrites p J) := by omega
      obtain ⟨rec, hr, d, v, hm, hv⟩ := wrJ_pos h2
      exact ⟨rec, List.mem_cons_of_mem _ hr, d, v, hm, hv⟩

theorem rdP_ge {p : Endpoint E} {m : Msg} {u v : MessageMultiset Msg} :
    ∀ {t : List (GlobalStep U E (MessageMultiset Msg))}, GlobalStep.read p u v ∈ t →
      MessageMultiset.count m v ≤ MessageMultiset.count m (pathReads p t)
  | [], h => absurd h List.not_mem_nil
  | t0 :: t, h => by
    simp only [pathReads, MessageMultiset.count_add]
    rcases List.mem_cons.1 h with rfl | h
    · have he : stepReads p (GlobalStep.read p u v : GlobalStep U E (MessageMultiset Msg)) = v := by simp [stepReads]
      rw [he]; omega
    · have := rdP_ge (m := m) (t := t) h; omega

theorem rdJ_ge {p : Endpoint E} {m : Msg} {u v : MessageMultiset Msg} {rec : Record U E (MessageMultiset Msg)}
    (hr : GlobalStep.read p u v ∈ rec.steps) :
    ∀ {J : List (Record U E (MessageMultiset Msg))}, rec ∈ J → MessageMultiset.count m v ≤ MessageMultiset.count m (journalReads p J)
  | [], h => absurd h List.not_mem_nil
  | j :: J, h => by
    simp only [journalReads, MessageMultiset.count_add]
    rcases List.mem_cons.1 h with rfl | h
    · have := rdP_ge (m := m) hr; omega
    · have := rdJ_ge (m := m) hr (J := J) h; omega

variable {Im : Instance (ChannelName E0 X) (MessageMultiset Msg)} {M0m : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}

/-- Request provenance (the User program, the Root program). In a Concrete Execution Model run in which the
    User and Root conform with canonical names, from `M₀` with empty payloads where the User is live and
    owns `e₀⁺`: at every prefix of the history, every occurrence of a message in a read of `e₀⁺`'s payload
    (Root's reads through `e₀⁻`) was written at `e₀⁺` in that prefix, by a commit of the User
    whose local execution is a step of `B_User`: the record realizes it, and its view's data is
    the User's data in the history just before that record (structural: retention, message provenance and the
    Distributed Execution Model simulation invariant for the right it was committed under); and that write
    is the request of an item that was in the User's state or came with an external event of
    the commit (program level). With `H_admin`, those external events are the administrator's
    inputs. -/
theorem Bootstrap.request_provenance (A : Bootstrap.UserRootParams N E K (MessageMultiset Msg)) {τu τr : Im.T} (hv : Valid4 M0m)
    (hpl : ∀ p, payloadAt M0m p = 0) {u0 r0 : U} (hu0 : u0 ∈ M0m.2.dom)
    (h0u : ownerOf M0m A.e0 = some u0) {s : DEMState W X U E (MessageMultiset Msg)}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, Bootstrap.UserRootStep A Im τu τr M0m u0 r0 s l s'⟩
      (distributedInit M0m) s)
    (n : Nat) {rec : Record U E (MessageMultiset Msg)} {u v : MessageMultiset Msg} {m : Msg}
    (hrec : rec ∈ s.k.J.take n) (hr : GlobalStep.read A.e0 u v ∈ rec.steps)
    (hm : 0 < MessageMultiset.count m v) :
    ∃ rec' ∈ s.k.J.take n, rec'.actorIdentity = .initial u0 ∧
      ∃ (Λ : LocalView E (MessageMultiset Msg)) (lw : List (LocalStep E (MessageMultiset Msg))) (d v' : MessageMultiset Msg),
        (A.userProgram Im τu).Translation Λ lw ∧ LocalStep.write A.e0 d v' ∈ lw ∧ 0 < MessageMultiset.count m v' ∧
        (∃ J0, (J0 ++ [rec']) <+: s.k.J.take n ∧ (replay M0m J0).2.lookup u0 = some Λ.data ∧
          ∃ (α : Endpoint E → MessageMultiset Msg) (ρn : E → E), RealizationWalk u0 id α lw rec'.steps ρn) ∧
        ∃ (x0 : List (Bootstrap.AdminItem N E K)) (evs : List (InputEvent E (MessageMultiset Msg) (List (Bootstrap.AdminItem N E K))))
          (i : Bootstrap.AdminItem N E K), A.userDec Λ.data = some x0 ∧
          (∃ wi Λk xk, (A.userProgram Im τu).Intake Λ x0 wi Λk xk evs) ∧
          (i ∈ x0 ∨ ∃ l, InputEvent.external l ∈ evs ∧ i ∈ l) ∧ A.RequestOf i v' := by
  have hreach : CEMReachable Im.ℓ M0m s := steps_mono (fun _ _ ⟨l, h, _⟩ => ⟨l, h⟩) hs
  have hg5 := read_occurrences_written hv hpl hreach n A.e0 m
  have hrd := rdJ_ge (m := m) hr hrec
  obtain ⟨rec', hr', d, v', hw, hv'⟩ := wrJ_pos (p := A.e0) (m := m) (J := s.k.J.take n) (by omega)
  obtain ⟨J0, hpre, hW⟩ := prefInv_mem (atEveryPrefix_take (Bootstrap.e0_writes_by_user A hv hu0 h0u hs) n) hr'
  obtain ⟨hcre, Λ, lw, α, ρn, hB, hwl, hlk, hrp⟩ := hW J0 rec' rfl d v' hw
  obtain ⟨_, x0, evs, i, h0, hi, hx, hReq⟩ := A.user_provenance hB hwl
  exact ⟨rec', hr', hcre, Λ, lw, d, v', hB, hwl, hv', ⟨J0, hpre, hlk, α, ρn, hrp⟩,
    x0, evs, i, h0, hi, hx, hReq⟩

end Messages

/-! ## Name uniqueness over a run -/

/-- Program invariant preservation for Root (the Root program): in every state of a conforming run, Root's
    data decodes to entries with distinct names. -/
theorem Bootstrap.root_names_unique (A : Bootstrap.UserRootParams N E K C) {τr : I.T} (hv : Valid4 M0)
    (hB : I.program τr = (A.rootProgram I τr).Translation) (hVal : (A.rootProgram I τr).WellFormed)
    (hIA : StandardProgram.InitAgree I τr (A.rootProgram I τr)) {Aset : ExecutorIdentity U → Prop} {T : I.T → Prop}
    (hinit : InitTypedIn I T M0 Aset) {s : DEMState W X U E C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, ConformingDEMStep I M0 Aset T s l s'⟩ (distributedInit M0) s)
    {b : U} {c : ExecutorIdentity U} {d d0 : C} (hb : (identities M0 s.k.J).executor b = some c) (hA : Aset c)
    (hd : s.k.M.2.lookup b = some d) (hc : creationData M0 s.k.J c = some d0)
    (hty : typeOf I d0 = some τr) :
    ∃ x : List (N × Endpoint E) × List (Bootstrap.RootJob N E K), A.rootDec d = some x ∧ (Bootstrap.entryNames x.1).Nodup :=
  StandardProgram.history_preserves_invariant hv hB hVal hIA (fun x : List (N × Endpoint E) × List (Bootstrap.RootJob N E K) => (Bootstrap.entryNames x.1).Nodup)
    (fun x hx => by
      have hx' : (x : List (N × Endpoint E) × List (Bootstrap.RootJob N E K)) = ([], []) := hx
      rw [hx']; exact List.nodup_nil)
    (fun _ _ _ _ ⟨_, _, _, h⟩ hn => A.root_handler_names_nodup h hn)
    (fun _ _ _ _ h hn => A.root_transition_names_nodup h hn) hinit hs hb hA hd hc hty

end Entelia.Core
