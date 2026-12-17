/-
  Entelia-SEL — Witness: the configured provider (`spec/sel.md`: configured provisioning)

  A Standard Program (the Standard Program Model) that conforms to Core's contract P (the provider contract)
  for a configured provider's role (`ConfiguredProvider.role`, `Prov_cfg`), and whose every spawn has
  configured provisioning's effect obligation (`ConfiguredProvider.ProvisioningEffect`: the provider
  contract's effect with `Prov_cfg` and `InitLinked`, the child's data `init_τ(def, N)` for its actual
  initial ends: its spawn end, its access ends in grant order and its handover end). With `InitTyped`,
  `Prov_cfg` admits only typed initial data, so the program is a valid Typed Program Model program
  (`wellFormed`).

  Reuse of Core: the witness is Core's Generic Provider witness (`base`, with the configured
  role) with its transitions narrowed by `InitOnEnds`: the provisioning fragment's child data is
  `init_τ(def, N)` with `N` the fragment's own ends. Every commit of this witness is a commit of
  the base witness (`translation_base`), so contract P is Core's `satisfies_contract`.
  `provisioningSteps_effect_at` and `externalProvisioningSteps_effect_at` restate Core's
  fragment effect lemmas (`provisioningSteps_effect`, `externalProvisioningSteps_effect`) with
  the spawn index, access grants and handover given explicitly, since `InitLinked` speaks of
  them; their proofs are Core's, Core unchanged.

  Choices of this witness, not SEL requirements: Core's provider witness behaviour (acceptance
  at intake, `Prov_cfg` with the access endpoints and `ρ` owned at execution, refusal by a
  written refusal or by dropping, one job per transition, first in first out, external
  requests provisioned with no handover and no answer).
-/

import Entelia.SEL.Provisioning
import Entelia.Core.Witness.GenericProvider

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

variable {E Msg Ty Def : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- Configured provisioning: with `InitTyped`, `Prov_cfg` admits only typed initial data. -/
theorem ConfiguredProvider.prov_typed {P : ConfiguredProvider E Msg Ty Def} {I : Instance E C} {sem : Ty → I.T}
    (hT : P.InitTyped I sem) {Λ : LocalView E C} {ρ : Option (Endpoint E)} {m : Msg} {v : C} {G : List (Endpoint E)}
    (h : P.prov Λ ρ m v G) : TypedInitialData I v := by
  obtain ⟨ty, d, -, hty, hok, eb, fs, hh, rfl⟩ := h
  obtain ⟨s, hs, hi⟩ := hT Λ ty d G hty hok eb fs hh
  exact ⟨sem ty, s, hs, hi⟩

namespace Witness

/-- Core's `provisioningSteps_effect` with the spawn index, the access grants and the handover
    given explicitly. -/
theorem provisioningSteps_effect_at (W : GenericProvider E Msg) {Λ Λk : LocalView E C} {wi : List (LocalStep E C)}
    {dk d' : C} {v : C} {e : E} {σ : Sign} {gs : List (Endpoint E × E × Sign)} {f : E} {τ' : Sign} {ρ : Endpoint E}
    {m : Msg} (hwi : viewAfterSteps Λ wi = some Λk)
    (hρe : ρ.channel ≠ e) (hρg : ∀ g ∈ gs, ρ.channel ≠ g.2.1) (hρf : ρ.channel ≠ f)
    (hke : ∀ g ∈ gs, g.1.channel ≠ e) (hkg : ∀ g ∈ gs, ∀ g' ∈ gs, g.1.channel ≠ g'.2.1)
    (hprov : W.role.prov { Λk with data := dk + v } (some ρ) m v (gs.map (·.1)))
    (henv : ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) (some ⟨f, τ'.flip⟩)) :
    Provider.ProvisioningEffect (ProvisioningEnvironment W.ρE) W.role m (some ρ) [⟨f, τ'⟩] Λ
      (wi ++ W.provisioningSteps dk d' v e σ gs f τ' ρ m ++ [LocalStep.compute d'])
      ((wi.length + 1) :: ((accessGrants (wi.length + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex]) ++
        [wi.length + 2 + 2 * gs.length, wi.length + 2 + 2 * gs.length + 1]))
      (wi.length + 1) ⟨e, σ⟩ v (accessGrants (wi.length + 2) gs)
      (some ⟨wi.length + 2 + 2 * gs.length, wi.length + 2 + 2 * gs.length + 1, f, τ'⟩) := by
  have hlw : wi ++ W.provisioningSteps dk d' v e σ gs f τ' ρ m ++ [LocalStep.compute d'] =
      (wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]) ++ grantSteps (⟨e, σ⟩ : Endpoint E) gs ++ (W.handoverSteps d' e σ f τ' ρ m ++ [LocalStep.compute d']) := by
    simp [GenericProvider.provisioningSteps, List.append_assoc]
  have hAl : (wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]).length = wi.length + 2 := by simp
  have hAG : ((wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]) ++ grantSteps (⟨e, σ⟩ : Endpoint E) gs).length = wi.length + 2 + 2 * gs.length := by
    rw [List.length_append, hAl, length_grantSteps]
  have hho : ∀ i, ((wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]) ++ grantSteps (⟨e, σ⟩ : Endpoint E) gs ++ (W.handoverSteps d' e σ f τ' ρ m ++ [LocalStep.compute d']))[wi.length + 2 + 2 * gs.length + i]? = (W.handoverSteps d' e σ f τ' ρ m ++ [LocalStep.compute d'])[i]? := by
    intro i
    rw [List.getElem?_append_right (by rw [hAG]; exact Nat.le_add_right _ _), hAG,
      Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getElem?_mid _ _ _ (by simp [GenericProvider.provisioningSteps])]; rfl
  · refine ⟨{ Λk with data := dk + v }, ?_, by rw [accessGrants_map_k]; exact hprov⟩
    rw [take_mid _ _ _ (by simp [GenericProvider.provisioningSteps]), viewAfterSteps_append, hwi]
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
      simp only [GenericProvider.provisioningSteps, List.cons_append, List.append_assoc]
      rw [childFold_after _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _))]
      have e0 : Provider.childStep ([] : List (Endpoint E)) (LocalStep.compute (dk + v) : LocalStep E C) = [] := rfl
      rw [e0]
      show Provider.childFold (⟨e, σ⟩ : Endpoint E) (wi.length + 1) (wi.length + 1 + 1)
        (if wi.length + 1 = wi.length + 1 then [(⟨e, σ⟩ : Endpoint E).dual] else _) _ = _
      rw [if_pos rfl, childFold_append]
      exact GenericProvider.childFold_handoverSteps (W := W) (Nat.lt_of_lt_of_le (hlt 0) (Nat.le_add_right _ _)) hqC hρC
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

/-- Core's `externalProvisioningSteps_effect` with the spawn index and the access grants given
    explicitly. -/
theorem externalProvisioningSteps_effect_at (W : GenericProvider E Msg) {Λ Λk : LocalView E C}
    {wi : List (LocalStep E C)} {dk d' : C} {v : C} {e : E} {σ : Sign} {gs : List (Endpoint E × E × Sign)} {m : Msg}
    (hwi : viewAfterSteps Λ wi = some Λk)
    (hke : ∀ g ∈ gs, g.1.channel ≠ e) (hkg : ∀ g ∈ gs, ∀ g' ∈ gs, g.1.channel ≠ g'.2.1)
    (hprov : W.role.prov { Λk with data := dk + v } none m v (gs.map (·.1)))
    (henv : ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) none) :
    Provider.ProvisioningEffect (ProvisioningEnvironment W.ρE) W.role m none [] Λ
      (wi ++ GenericProvider.externalProvisioningSteps dk v e σ gs ++ [LocalStep.compute d'])
      ((wi.length + 1) :: (accessGrants (wi.length + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex]))
      (wi.length + 1) ⟨e, σ⟩ v (accessGrants (wi.length + 2) gs) none := by
  have hlw : wi ++ GenericProvider.externalProvisioningSteps dk v e σ gs ++ [LocalStep.compute d'] =
      (wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]) ++ grantSteps (⟨e, σ⟩ : Endpoint E) gs ++
        [LocalStep.compute d'] := by
    simp [GenericProvider.externalProvisioningSteps, List.append_assoc]
  have hAl : (wi ++ [LocalStep.compute (dk + v), LocalStep.spawn v e σ]).length = wi.length + 2 := by simp
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [getElem?_mid _ _ _ (by simp [GenericProvider.externalProvisioningSteps])]; rfl
  · refine ⟨{ Λk with data := dk + v }, ?_, by rw [accessGrants_map_k]; exact hprov⟩
    rw [take_mid _ _ _ (by simp [GenericProvider.externalProvisioningSteps]), viewAfterSteps_append, hwi]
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
        (wi ++ GenericProvider.externalProvisioningSteps dk v e σ gs ++ [LocalStep.compute d']) =
        Provider.childFold (⟨e, σ⟩ : Endpoint E) (wi.length + 1) (wi.length + 2)
          [(⟨e, σ⟩ : Endpoint E).dual] (grantSteps (⟨e, σ⟩ : Endpoint E) gs : List (LocalStep E C)) := by
      unfold Provider.childHeld
      rw [List.append_assoc, childFold_append,
        childFold_before _ _ 0 wi (by rw [Nat.zero_add]; exact Nat.le_succ _), Nat.zero_add]
      simp only [GenericProvider.externalProvisioningSteps, List.cons_append, List.append_assoc]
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

/-- The parameters of the configured provider witness: the configured provider, the protocol
    and its answer messages, and the encoding of the job queue. -/
structure ConfiguredProviderWitness (E Msg Ty Def : Type) where
  provider : ConfiguredProvider E Msg Ty Def
  π : Protocol E Msg
  okMsg : Msg → List (Endpoint E) → Msg
  refusalMsg : Msg → Msg
  enc : List (Msg × Option (Endpoint E)) → MessageMultiset Msg
  get : MessageMultiset Msg → Option (List (Msg × Option (Endpoint E)))

namespace ConfiguredProviderWitness

variable (W : ConfiguredProviderWitness E Msg Ty Def)

/-- Core's provider witness with the configured role. -/
def base : GenericProvider E Msg where
  π := W.π
  role := W.provider.role
  ρE := W.provider.ρE
  okMsg := W.okMsg
  refusalMsg := W.refusalMsg
  enc := W.enc
  get := W.get

/-- Configured provisioning at the spawn: the child's data `v` is `init_τ(def, N)` for the fragment's own
    initial ends: the dual of the spawn end `⟨e, σ⟩`, the grants' ends in order, the handover end. -/
def InitOnEnds (m : Msg) (v : C) (e : E) (σ : Sign) (gs : List (Endpoint E × E × Sign)) (hand : Option (Endpoint E)) :
    Prop :=
  ∀ ty d, W.provider.request m = some (ty, d) → v = W.provider.init ty d ⟨e, σ.flip⟩ (gs.map grantEnd) hand

/-- The transitions: Core's provider witness transitions with the child's data `InitOnEnds`. -/
def Transition (Λ : LocalView E C) (x : List (Msg × Option (Endpoint E))) (o : List (LocalStep E C))
    (x' : List (Msg × Option (Endpoint E))) : Prop :=
  (∃ m ρ, x = (m, some ρ) :: x' ∧
    (o = [] ∨ o = W.base.refusalSteps (W.enc x') ρ m ∨
     ∃ v e σ gs f τ, Λ.owned ρ ∧ (∀ g ∈ gs, Λ.owned g.1) ∧
       W.provider.role.prov { Λ with data := W.enc x + v } (some ρ) m v (gs.map (·.1)) ∧
       ProvisioningEnvironment W.provider.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) (some ⟨f, τ.flip⟩) ∧
       W.InitOnEnds m v e σ gs (some ⟨f, τ.flip⟩) ∧
       o = W.base.provisioningSteps (W.enc x) (W.enc x') v e σ gs f τ ρ m)) ∨
  (∃ m, x = (m, none) :: x' ∧
    (o = [] ∨
     ∃ v e σ gs, (∀ g ∈ gs, Λ.owned g.1) ∧
       W.provider.role.prov { Λ with data := W.enc x + v } none m v (gs.map (·.1)) ∧
       ProvisioningEnvironment W.provider.ρE v ⟨e, σ.flip⟩ (gs.map grantEnd) none ∧
       W.InitOnEnds m v e σ gs none ∧
       o = GenericProvider.externalProvisioningSteps (W.enc x) v e σ gs))

/-- Configured provisioning: the configured provider witness for type `τ` of instance `I`. -/
def program (I : Instance E C) (τ : I.T) : StandardProgram I τ where
  X := List (Msg × Option (Endpoint E))
  Control := Unit
  control _ := ()
  Input := Msg
  dec := W.get
  enc := W.enc
  Init x := x = []
  Admit _ _ e := (∃ p μ, e = .channel p (MessageMultiset.single μ)) ∨ ∃ m, e = .external m ∧ W.provider.role.isRequest m
  H Λ x e x' := (∃ p μ, e = .channel p (MessageMultiset.single μ) ∧
    (x' = x ∨ (W.provider.role.isRequest μ ∧ W.provider.role.accepts Λ p μ ∧ x' = x ++ [(μ, some p)]))) ∨
    ∃ m, e = .external m ∧ x' = x ++ [(m, none)]
  T := W.Transition
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

variable {W : ConfiguredProviderWitness E Msg Ty Def} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

theorem transition_base {Λ : LocalView E C} {x x' : List (Msg × Option (Endpoint E))} {o : List (LocalStep E C)}
    (h : W.Transition Λ x o x') : W.base.Transition Λ x o x' := by
  rcases h with ⟨m, ρ, hx, h | h | ⟨v, e, σ, gs, f, τ', ho, hG, hp, henv, -, ho'⟩⟩ |
    ⟨m, hx, h | ⟨v, e, σ, gs, hG, hp, henv, -, ho'⟩⟩
  · exact .inl ⟨m, ρ, hx, .inl h⟩
  · exact .inl ⟨m, ρ, hx, .inr (.inl h)⟩
  · exact .inl ⟨m, ρ, hx, .inr (.inr ⟨v, e, σ, gs, f, τ', ho, hG, hp, henv, ho'⟩)⟩
  · exact .inr ⟨m, hx, .inl h⟩
  · exact .inr ⟨m, hx, .inr ⟨v, e, σ, gs, hG, hp, henv, ho'⟩⟩

theorem intake_base {Λ : LocalView E C} {x : List (Msg × Option (Endpoint E))} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : List (Msg × Option (Endpoint E))} {evs : List (InputEvent E C Msg)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) : (W.base.program I τ).Intake Λ x wi Λk xk evs := by
  refine StandardProgram.Intake.rec (P := W.program I τ)
    (motive := fun Λ x wi Λk xk evs _ => (W.base.program I τ).Intake Λ x wi Λk xk evs) ?_ ?_ ?_ hi
  · intro Λ x; exact StandardProgram.Intake.nil (P := W.base.program I τ) Λ x
  · intro Λ x x1 p u m w Λk xk evs ha hh _ ih
    exact StandardProgram.Intake.channel (P := W.base.program I τ) ha hh ih
  · intro Λ x x1 i w Λk xk evs ha hh _ ih
    exact StandardProgram.Intake.external (P := W.base.program I τ) ha hh ih

/-- The steps of an intake are reads and computes. -/
theorem intake_steps {Λ : LocalView E C} {x : List (Msg × Option (Endpoint E))} {wi : List (LocalStep E C)}
    {Λk : LocalView E C} {xk : List (Msg × Option (Endpoint E))} {evs : List (InputEvent E C Msg)}
    (hi : (W.program I τ).Intake Λ x wi Λk xk evs) :
    ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d := by
  refine StandardProgram.Intake.rec
    (motive := fun _ _ wi _ _ _ _ => ∀ s ∈ wi, (∃ p u v, s = LocalStep.read p u v) ∨ ∃ d, s = LocalStep.compute d)
    ?_ ?_ ?_ hi
  · intro _ _ s hs; exact absurd hs List.not_mem_nil
  · intro Λ x x1 p u m w Λk xk evs _ _ _ ih s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inl ⟨_, _, _, rfl⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inr ⟨_, rfl⟩
    · exact ih s hs
  · intro Λ x x1 i w Λk xk evs _ _ _ ih s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inr ⟨_, rfl⟩
    · exact ih s hs

/-- Every commit of the configured witness is a commit of Core's provider witness with the
    configured role. -/
theorem translation_base {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (W.program I τ).Translation Λ w) :
    (W.base.program I τ).Translation Λ w := by
  obtain ⟨x0, hx0, h | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩ := hB
  · exact ⟨x0, hx0, .inl h⟩
  · refine ⟨x0, hx0, .inr ⟨wi, Λk, xk, evs, o, x', f, intake_base hi, ?_, hf, hw, r, hl⟩⟩
    rcases ht with h | h
    · exact .inl h
    · exact .inr (transition_base h)

/-- **The provider contract (contract P) for the configured provider witness**, with the configured role
    (`Prov_cfg`), on every linked history of its commits from an empty queue. -/
theorem satisfies_contract (hans : W.base.ProtocolAnswers) (hstop : StopReserved W.π W.provider.role.isRequest)
    (hget : ∀ x, W.get (W.enc x) = some x) {d0 : C} (h0 : W.get d0 = some [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) :
    Provider.Contract W.π W.provider.ρE W.provider.role h :=
  GenericProvider.satisfies_contract (W := W.base) hans hstop hget h0 hl (fun c hc => translation_base (hB c hc))

/-- The Standard Program Model validity of the configured provider witness: the encoding decodes and is
    typed, the policies are observable, and `InitTyped` makes every spawned child's data typed. -/
theorem wellFormed {sem : Ty → I.T} (hget : ∀ x, W.get (W.enc x) = some x) (hty : ∀ x, typeOf I (W.enc x) = some τ)
    (hobs : W.base.Observable) (hT : W.provider.InitTyped I sem) : (W.program I τ).WellFormed := by
  have hB := GenericProvider.wellFormed (W := W.base) (I := I) (τ := τ) hget hty hobs
    (fun Λ r m v ks hp => ConfiguredProvider.prov_typed (Λ := Λ) (ρ := r) (m := m) (v := v) (G := ks) hT hp)
  refine ⟨hB.dec_enc, hB.typed, hB.admit_agree, hB.h_agree, ?_, hB.rest_agree,
    fun Λ x o x' v e σ ht hs => hB.spawns_typed Λ x o x' v e σ (transition_base ht) hs,
    fun Λ x o x' p u v ht hs => hB.no_read Λ x o x' p u v (transition_base ht) hs⟩
  rintro Λ1 Λ2 hA x o x' (⟨m, ρ, hx, h | h | ⟨v, e, σ, gs, f, τ', ho, hG, hp, henv, hk, ho'⟩⟩ |
    ⟨m, hx, h | ⟨v, e, σ, gs, hG, hp, henv, hk, ho'⟩⟩)
  · exact .inl ⟨m, ρ, hx, .inl h⟩
  · exact .inl ⟨m, ρ, hx, .inr (.inl h)⟩
  · exact .inl ⟨m, ρ, hx, .inr (.inr ⟨v, e, σ, gs, f, τ', (hA.owned ρ).1 ho,
      fun g hg => (hA.owned g.1).1 (hG g hg),
      hobs.prov _ _ (GenericProvider.agree_with_data hA _) _ _ _ _ hp, henv, hk, ho'⟩)⟩
  · exact .inr ⟨m, hx, .inl h⟩
  · exact .inr ⟨m, hx, .inr ⟨v, e, σ, gs, fun g hg => (hA.owned g.1).1 (hG g hg),
      hobs.prov _ _ (GenericProvider.agree_with_data hA _) _ _ _ _ hp, henv, hk, ho'⟩⟩

/-- **Configured provisioning's effect obligation for the witness**: in every commit of the witness, every
    spawn is the spawn of a commit with the configured provider's `ProvisioningEffect` for some request:
    the provider contract's effect with `Prov_cfg`, and the child's data `init_τ(def, N)` for its actual
    initial ends (`InitLinked`). -/
theorem provisioning_obligation {Λ : LocalView E C} {w : List (LocalStep E C)} (hB : (W.program I τ).Translation Λ w)
    {v : C} {e : E} {σ : Sign} (hs : LocalStep.spawn v e σ ∈ w) :
    ∃ m ρ N S i acc hand, W.provider.ProvisioningEffect m ρ N Λ w S i ⟨e, σ⟩ v acc hand := by
  obtain ⟨x0, -, ⟨h0, -⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩ := hB
  · rw [h0] at hs; exact absurd hs List.not_mem_nil
  have hwi : viewAfterSteps Λ wi = some Λk := (GenericProvider.intake_facts (intake_base hi)).1
  have hso : LocalStep.spawn v e σ ∈ o := by
    rw [hw] at hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · rcases intake_steps hi _ hs with ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
      · exact hs
    · rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simp at hs
      · exact absurd hs List.not_mem_nil
  rcases ht with ⟨rfl, -, -⟩ | ht
  · exact absurd hso List.not_mem_nil
  have hterm := GenericProvider.terminate_not_mem_transition (W := W.base) (.inr (transition_base ht))
  have hw' : w = wi ++ o ++ [LocalStep.compute (W.enc x')] := by
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, o', ho⟩
    · exact hw
    · exact absurd (ho ▸ List.mem_append_right o' (List.mem_singleton_self _)) hterm
  have hp := localExecutionPath_suffix (by rw [hw', List.append_assoc] at hl; exact hl.2) hwi
  rcases ht with ⟨m0, ρ, -, rfl | rfl | ⟨v0, e0, σ0, gs, f0, τ', hown, hG, hprov, henv, hk, rfl⟩⟩ |
      ⟨m0, -, rfl | ⟨v0, e0, σ0, gs, hG, hprov, henv, hk, rfl⟩⟩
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
    have hE := provisioningSteps_effect_at W.base (d' := W.enc x') hwi (hfr _ hown).1 (hfr _ hown).2 hff
      (fun g hgs => (hfr g.1 (hG g hgs)).1) (fun g hgs => (hfr g.1 (hG g hgs)).2) hprov henv
    rw [← hw'] at hE
    refine ⟨m0, some ρ, _, _, _, _, _, hE, fun ty d hreq => ?_⟩
    rw [accessGrants_map_childEnd]
    exact hk ty d hreq
  · exact absurd hso List.not_mem_nil
  · have hv : v = v0 ∧ e = e0 ∧ σ = σ0 := by
      simp only [GenericProvider.externalProvisioningSteps, List.mem_cons] at hso
      rcases hso with h1 | h1 | h1
      · cases h1
      · injection h1 with h1 h2 h3; exact ⟨h1, h2, h3⟩
      · rcases GenericProvider.mem_grantSteps h1 with ⟨_, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
    obtain ⟨rfl, rfl, rfl⟩ := hv
    have hfr := GenericProvider.externalProvisioningSteps_fresh hp
    have hE := externalProvisioningSteps_effect_at W.base (d' := W.enc x') hwi
      (fun g hgs => (hfr g.1 (hG g hgs)).1) (fun g hgs => (hfr g.1 (hG g hgs)).2) hprov henv
    rw [← hw'] at hE
    refine ⟨m0, none, _, _, _, _, _, hE, fun ty d hreq => ?_⟩
    rw [accessGrants_map_childEnd]
    exact hk ty d hreq

end ConfiguredProviderWitness

/-! ## Run-level corollary -/

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}

/-- The provider contract along a Core run for a configured provider executor whose commits follow the witness
    and whose creation data decode to an empty queue. -/
theorem ConfiguredProviderWitness.satisfies_contract_throughout {W : ConfiguredProviderWitness (ChannelName E0 X) Msg Ty Def}
    {I : Instance (ChannelName E0 X) (MessageMultiset Msg)} {τ : I.T}
    {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)} {tr : List (TraceStep Wk X U (ChannelName E0 X) (MessageMultiset Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hans : W.base.ProtocolAnswers)
    (hstop : StopReserved W.π W.provider.role.isRequest) (hget : ∀ x, W.get (W.enc x) = some x)
    {cre : ExecutorIdentity U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creationData M0 (stateAt M0 tr t).k.J cre = some d → W.get d = some [])
    (hB : SatisfiedThroughout (fun h => ∀ c ∈ h, (W.program I τ).Translation c.view c.steps) cre tr) :
    SatisfiedThroughout (Provider.Contract W.π W.provider.ρE W.provider.role) cre tr :=
  GenericProvider.satisfies_contract_throughout (W := W.base) hrun hv hans hstop hget hinit
    (fun t ht c hc => ConfiguredProviderWitness.translation_base (hB t ht c hc))

end Run

end Witness

end Entelia.SEL
