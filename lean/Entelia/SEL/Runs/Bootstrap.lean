/-
  Entelia-SEL — Realization run the bootstrap run (`spec/sel.md`: the acceptance runs)

  A standard provider is created and registered in Root, and provisions by configuration. The
  run is Core's composition the composition run (`Entelia.Core.Runs.Composition`, 20 Concrete Execution
  Model transitions from `M₀ = {u, r}`), unchanged: The Concrete Execution Model steps do not depend on the
  programs (the instance's `ℓ` is `True`). What changes is the provider's type: it is SEL's configured
  provider witness (configured provisioning, `ConfiguredProviderWitness`), Core's Generic Provider with
  `Prov_cfg` and the effect obligation `InitLinked`, instead of Core's provider with an ad-hoc role.

  The configured provider's parameters (witness choices, not SEL requirements): one request
  `prov(1)` for type `child` with no definition data; `Ok` admits no access grant; the child's
  initial state `init(N)` is RegistryRef `Pending(h)` with `h` its handover end (a requester's choice of
  environment), or its spawn end when there is no handover. The run's provider commit (transition 15)
  provisions the child with RegistryRef `Pending(f₅⁻)`: `f₅⁻` is the child's handover end, as `InitLinked`
  requires.

  Computed on the run: Root's table after transition 4 has `1 ↦ e₁⁺`, the provider's end
  (`registered`). Applications of the general theorems: program refinement for the instance (`programs`),
  type stability (`typed_run`), contract P for the configured provider throughout the run
  (`ConfiguredProviderWitness.satisfies_contract_throughout`), contract R for Root throughout
  the run, and configured provisioning's effect obligation on the provider's commit
  (`provisioning_obligation`): the child's data is `init(N)` for its actual initial ends, for the request it
  serves.
-/

import Entelia.Core.Runs.Composition
import Entelia.SEL.Witness.ConfiguredProvider

namespace Entelia.SEL.Runs.Bootstrap

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness Entelia.SEL Entelia.SEL.Witness
open Entelia.Core.Runs.Composition

/-! ## The configured provider -/

/-- The provisioning requests: `prov(1)` asks for a child with no definition data. -/
def request : Msg → Option (Ty × Unit)
  | .provReq 1 => some (.child, ())
  | _ => none

/-- Configured provisioning's parameters of the standard provider: type `child` only, no access grant, and the
    child's initial state `Pending(h)` on its handover end `h` (its spawn end without one). -/
def cfg : ConfiguredProvider E Msg Ty Unit where
  request := request
  types τ := τ = .child
  init _ _ eb _ hh := mk [.ch (.pending (hh.getD eb)) false]
  ok _ _ _ G := G = []
  accepts _ _ _ := True
  ρE := ρE

def WC : ConfiguredProviderWitness E Msg Ty Unit where
  provider := cfg
  π := π
  okMsg := .ok
  refusalMsg := .refused
  enc := provEnc
  get := provGet

/-! ## The instance: the composition run's types with the configured provider -/

def BS : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .user => (A.userProgram I0 Ty.user).Translation
  | .root => (WR.program I0 Ty.root).Translation
  | .prov => (WC.program I0 Ty.prov).Translation
  | .requester => rqP.Translation
  | .child => chP.Translation

abbrev IS : Instance E D := cemInstance E Msg Ty St Init BS decM

def programOfS : (τ : IS.T) → StandardProgram IS τ
  | .user => A.userProgram IS Ty.user
  | .root => WR.program IS Ty.root
  | .prov => WC.program IS Ty.prov
  | .requester => rqP.reindex IS Ty.requester
  | .child => chP.reindex IS Ty.child

theorem instance_program_eqS : ∀ τ, IS.program τ = (programOfS τ).Translation
  | .user => (StandardProgram.reindex_translation (P := A.userProgram I0 Ty.user) (I' := IS) (τ' := Ty.user) rfl).symm
  | .root => (StandardProgram.reindex_translation (P := WR.program I0 Ty.root) (I' := IS) (τ' := Ty.root) rfl).symm
  | .prov => (StandardProgram.reindex_translation (P := WC.program I0 Ty.prov) (I' := IS) (τ' := Ty.prov) rfl).symm
  | .requester => (StandardProgram.reindex_translation (P := rqP) (I' := IS) (τ' := Ty.requester) rfl).symm
  | .child => (StandardProgram.reindex_translation (P := chP) (I' := IS) (τ' := Ty.child) rfl).symm

theorem dec_iffS (d : D) (x : Σ τ : Ty, St τ) : IS.dec d = some x ↔ d = MessageMultiset.single (enc x) :=
  cemInstance_dec_iff decM_enc enc_of_decM d x

theorem typeOf_single_encS (x : Σ τ : Ty, St τ) : typeOf IS (MessageMultiset.single (enc x)) = some x.1 := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_enc]; rfl

/-- Configured provisioning `InitTyped` for the standard provider: every admitted child state is an initial
    state of type `child`. -/
theorem initTyped : cfg.InitTyped IS id := by
  rintro Λ τ d G rfl - eb fs hh
  exact ⟨⟨.pending (hh.getD eb), false⟩, (dec_iffS _ ⟨.child, ⟨.pending (hh.getD eb), false⟩⟩).2 rfl, rfl⟩

theorem configured_wellFormed : (WC.program IS Ty.prov).WellFormed :=
  ConfiguredProviderWitness.wellFormed (sem := id) provGet_enc (fun x => typeOf_single_encS ⟨.prov, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩ initTyped

theorem wellFormedS : ∀ τ, (programOfS τ).WellFormed
  | .user => A.user_wellFormed (fun _ => rfl) (fun l => typeOf_single_encS ⟨.user, l⟩)
  | .root => by
    refine WR.wellFormed regGet_enc (fun x => typeOf_single_encS ⟨.root, x⟩)
      ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩ ?_
    rintro _ _ _ _ _ ⟨-, -, n, k, -, ⟨-, rfl⟩ | ⟨-, p, rfl⟩⟩
    · exact ⟨.prov, [], rfl, rfl⟩
    · exact ⟨.requester, ⟨0, p, []⟩, (dec_iffS _ ⟨.requester, ⟨0, p, []⟩⟩).2 rfl, ⟨rfl, rfl⟩⟩
  | .prov => configured_wellFormed
  | .requester => {
      dec_enc := fun _ => rfl
      typed := fun x => typeOf_single_encS ⟨.requester, x⟩
      admit_agree := fun _ _ _ _ _ h => h
      h_agree := fun _ _ _ _ _ _ h => h
      t_agree := fun _ _ _ _ _ _ h => h
      rest_agree := fun _ _ _ _ h => h
      spawns_typed := by
        rintro _ x o _ v e σ (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) hs <;>
          simp at hs
      no_read := by
        rintro _ x o _ p u v (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) hs <;>
          simp at hs }
  | .child => {
      dec_enc := fun _ => rfl
      typed := fun x => typeOf_single_encS ⟨.child, x⟩
      admit_agree := fun _ _ _ _ _ h => h
      h_agree := fun _ _ _ _ _ _ h => h
      t_agree := fun _ _ _ _ _ _ h => h
      rest_agree := fun _ _ _ _ h => h
      spawns_typed := by
        rintro _ x o _ v e σ ⟨_, _, _, _, rfl⟩ hs
        simp at hs
      no_read := by
        rintro _ x o _ p u v ⟨_, _, _, _, rfl⟩ hs
        simp at hs }

/-- Program refinement for this instance: the five types, the configured provider among them, are Typed
Program Model types. -/
theorem programs : IS.WellFormed := StandardProgram.programs_of_wellFormed programOfS instance_program_eqS wellFormedS

theorem keptFor_allS : TypeKeptFor IS (fun _ => True) :=
  StandardProgram.keptFor_of_wellFormed (fun τ _ => programOfS τ) (fun τ _ => instance_program_eqS τ)
    (fun τ _ => wellFormedS τ)

/-! ## The provider's commit as a configured provisioning -/

/-- The provider's commit (transition 15) is a step of the configured provider witness:
    `prov(1)` read through `g⁻`, the child provisioned with `init(N) = Pending(f₅⁻)` on its
    actual handover end, no access grant, the handover of `f₅⁺` and the answer `ok [f₅⁺]`. -/
theorem configured_conforms : (WC.program IS Ty.prov).Translation ΛP0 lwP1 := by
  refine ⟨[], ΛP0_get, Or.inr ⟨lwP1.take 2, lrun ΛP0 (lwP1.take 2), xP1,
    [.channel gn pr1s], oP1, [], [.compute (provEnc [])], ?_,
    Or.inr (Or.inl ⟨pr1, gn, rfl, Or.inr (Or.inr ⟨vB, e3, .pos, [], f5, .pos,
      (by decide : ownerOf k6.M gn = some 2), fun _ h => by simp at h,
      ⟨.child, (), rfl, rfl, rfl, e3n, [], some f5n, rfl⟩,
      Or.inr (Or.inr (Or.inr ⟨f5n, rfl, by decide⟩)),
      fun ty d hr => by cases hr; rfl, rfl⟩)⟩),
    Or.inl ⟨rfl, by simp [oP1, GenericProvider.provisioningSteps, GenericProvider.handoverSteps, grantSteps]⟩, rfl,
    _, committable_P1.1⟩⟩
  refine StandardProgram.Intake.channel (P := WC.program IS Ty.prov) (x1 := xP1) (.inl ⟨gn, pr1, rfl⟩)
    (.inl ⟨gn, pr1, rfl, Or.inr ⟨⟨(.child, ()), rfl⟩, trivial, rfl⟩⟩) ?_
  exact .nil _ _

/-- **Configured provisioning's effect obligation on the run**: the child spawned by the provider's commit is
    provisioned for a request with `Prov_cfg`, and its data is `init(N)` for its actual initial
    ends (`InitLinked`). -/
theorem configured_effect :
    ∃ m ρ N S i acc hand, cfg.ProvisioningEffect m ρ N ΛP0 lwP1 S i ⟨e3, .pos⟩ vB acc hand :=
  ConfiguredProviderWitness.provisioning_obligation (W := WC) configured_conforms (by simp [lwP1])

/-- Computed on the run: Root registered the standard provider under name `1` (its end
    `e₁⁺`), and the provider owns the far end `e₁⁻`. -/
theorem registered :
    regGet ΛR1.data = some xR3 ∧ (1, e1p) ∈ xR3.D ∧ ownerOf k3.M e1n = some 2 := by
  refine ⟨by rw [ΛR1_data]; exact regGet_enc xR3, by decide, by decide⟩

/-! ## The run conforms -/

def ConformingStepS (s s' : S) : Prop := ∃ l, ConformingCEMStep IS M0 Conforming (fun _ => True) s l s'

theorem initTypedIn_conformingS : InitTypedIn IS (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (mk [.user []]) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.user, [], rfl, trivial, rfl⟩
  · have h1 : M0.2.lookup 1 = some (regEnc xR0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.root, xR0, decM_enc ⟨.root, xR0⟩, trivial, ⟨rfl, rfl⟩⟩

theorem stepS_of_not_commit {s s' : S} {l : Label Nat Nat Nat E D} (h : CEMStep ℓ M0 s l s')
    (hl : ∀ cre w x n lw, l ≠ .commit cre w x n lw) : ConformingStepS s s' :=
  ⟨l, h, fun cre w x n lw he => absurd he (hl cre w x n lw)⟩

theorem stepS_of_commit {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep E D)}
    {r0 : Right Nat Nat E D} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s')
    (hR : s.right cre = some r0) {τ : Ty} {st : St τ}
    (hd : (MessageMultiset.theOnly r0.view.data).bind decM = some ⟨τ, st⟩)
    (hB : IS.program τ r0.view lw) : ConformingStepS s s' := by
  refine ⟨_, h, fun cre' w' x' n' lw' he => ?_⟩
  injection he with h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  refine ⟨fun _ r hr => by rw [hR] at hr; cases hr; exact ⟨τ, st, hd, hB⟩, ?_⟩
  intro _ _ _ _ v e σ hm
  obtain ⟨τ', s0, h1, h2⟩ := programs.childrenTyped τ _ lw v e σ hB (List.mem_of_getElem? hm)
  exact ⟨τ', s0, h1, trivial, h2⟩

theorem prog {τ : Ty} {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (programOfS τ).Translation Λ lw) :
    IS.program τ Λ lw := by rw [instance_program_eqS τ]; exact h

/-- The composition run's commits of the User and Root, under this instance (the programs are the same). -/
theorem user_conformsS {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (A.userProgram I Ty.user).Translation Λ lw) :
    IS.program .user Λ lw := by
  rw [← StandardProgram.reindex_translation (P := A.userProgram I Ty.user) (I' := IS) (τ' := Ty.user) rfl] at h
  exact prog (τ := .user) h

theorem root_conformsS {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WR.program I Ty.root).Translation Λ lw) :
    IS.program .root Λ lw := by
  rw [← StandardProgram.reindex_translation (P := WR.program I Ty.root) (I' := IS) (τ' := Ty.root) rfl] at h
  exact prog (τ := .root) h

theorem conforming_runS : StateMachine.Steps ⟨ConformingStepS⟩ s0 s20 :=
  .step (stepS_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (stepS_of_commit step2 rfl (τ := .user) (st := []) (by rw [ΛU0_data]; rfl) (user_conformsS user_conforms_1)) <|
  .step (stepS_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (stepS_of_commit step4 rfl (τ := .root) (st := xR0) (by rw [ΛR0_data]; exact decM_enc ⟨.root, xR0⟩) (root_conformsS root_conforms_1)) <|
  .step (stepS_of_commit step5 rfl (τ := .root) (st := xR3) (by rw [ΛR1_data]; exact decM_enc ⟨.root, xR3⟩) (root_conformsS root_conforms_2)) <|
  .step (stepS_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (stepS_of_commit step7 rfl (τ := .requester) (st := xA0) (by rw [ΛA0_data]; rfl) requester_conforms_1) <|
  .step (stepS_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (stepS_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (stepS_of_commit step10 rfl (τ := .root) (st := xR4) (by rw [ΛR3_data]; exact decM_enc ⟨.root, xR4⟩) (root_conformsS root_conforms_3)) <|
  .step (stepS_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (stepS_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (stepS_of_commit step13 rfl (τ := .requester) (st := xA1) (by rw [ΛA2_data]; rfl) requester_conforms_2) <|
  .step (stepS_of_not_commit step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (stepS_of_commit step15 rfl (τ := .prov) (st := ([] : List (Msg × Option (Endpoint E)))) (by rw [ΛP0_data]; exact decM_enc ⟨.prov, []⟩) (prog (τ := .prov) configured_conforms)) <|
  .step (stepS_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (stepS_of_not_commit step17 (fun _ _ _ _ _ h => by cases h)) <|
  .step (stepS_of_commit step18 rfl (τ := .requester) (st := xA3) (by rw [ΛA4_data]; rfl) requester_conforms_3) <|
  .step (stepS_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .single (stepS_of_commit step20 rfl (τ := .child) (st := xB0) (by rw [ΛB0_data]; rfl) child_conforms)

/-- Type stability on the run: every conforming executor holds data of its initial type. -/
theorem typed_runS : ∀ b c d, (identities M0 k9.J).executor b = some c → Conforming c → k9.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k9.J c = some d0 ∧ IS.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      IS.Init τ st ∧ typeOf IS d = some τ :=
  type_stability_in valid_M0 keptFor_allS initTypedIn_conformingS conforming_runS

/-! ## The contracts on the run (applications of the general theorems) -/

/-- Configured provisioning / the provider contract on the run: the standard provider satisfies contract P
    with the configured role on its retained history at every prefix of the run. -/
theorem configured_satisfies_contract_throughout :
    SatisfiedThroughout (Provider.Contract π ρE cfg.role) creP tr := by
  refine ConfiguredProviderWitness.satisfies_contract_throughout (W := WC) (I := IS) (τ := Ty.prov) coreRun valid_M0
    ⟨fun _ _ => rfl, fun _ => rfl⟩ (fun _ h => h.elim) provGet_enc ?_ ?_
  · intro t ht d hd
    rw [creData_constant (d' := vP) (by decide) ht hd]
    rfl
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP0, 6⟩))
      exact configured_conforms

end Entelia.SEL.Runs.Bootstrap
