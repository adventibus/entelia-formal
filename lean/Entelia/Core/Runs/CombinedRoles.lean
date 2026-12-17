/-
  Entelia-Core — The combined roles run (`spec/core.md`: formalization and verification, witness extension 1)

  One executor with the registry role and the ordinary provider role: Root is the Generic
  Registry witness, one ordinary Standard Program, whose provider part also accepts ordinary
  provisioning requests. On its one retained history both existing contracts hold: R
  (`GenericRegistry.satisfies_contract_throughout`) and P for its provider part (`provider_of_registry`, the
  request classes being disjoint). Registered creation and ordinary provisioning stay distinct: the
  Create adds a table entry; the ordinary provisioning leaves the table unchanged, hands an
  endpoint to the requester and grants the child an access endpoint.

  The instance reuses the composition run's messages, types, User, encodings, environment interpretation and
  child program; it differs from the composition run in two witness choices, not Core concepts:
  * Root's provider part: Create of a requester (kind `2`) as before, and the ordinary
    provisioning request `prov(1)` through any endpoint, accepted at intake, with a child
    whose RegistryRef is `Pending(h)` (a requester's choice of environment) and any access grants. Registry
    requests are `req` messages, provisioning requests `provReq` messages: the classes are disjoint.
  * The requester `A`: phase `0` writes `prov(1)` through its RegistryRef endpoint, to Root
    itself; its intake reads and ignores.

  `M₀ = {u, r}` (bootstrap) as in the realization runs up to composition. The run (9 Concrete Execution
  Model transitions): 1–2. `u` writes `create(2,2)` on `e₀⁺`;
  3–4. Root creates `A`: registered creation, entry `2 ↦ e₂⁺`, RegistryRef `Endpoint(e₂⁻)`;
  5–6. `A` writes `prov(1)` through `e₂⁻`;
  7–9. Root reads it through `e₂⁺` and provisions `B` (ordinary provisioning): data
     `Pending(f₅⁻)`, the access grant of `f₄⁺` (a dup across `e₀⁻`, so `u` holds `f₄⁻`), the
     handover of `f₅⁺` to `A` over `e₂⁺`, the answer `ok [f₅⁺]`; Root's table is unchanged.
-/

import Entelia.Core.Runs.Composition
import Entelia.Core.Contract.Proofs.Roles

namespace Entelia.Core.Runs.CombinedRoles

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness
open Entelia.Core.Runs.Composition (E Msg D S mk Ty St enc decM decM_enc enc_of_decM Init I0 e0 e0p e0n π
  regOf toReq regEnc regGet regGet_enc rqEnc chEnc RqState ChState envRef ρE A pr1 pr1s chP
  WP provGet provGet_enc g0 xR0 M0 creU creR k0 s0 valid_M0 executable_of updR_id lrun payload_M0_empty
  ΛU0 ΛU0_data s1 r2 μ2 m2 It)

/-! ## Root's role with ordinary provisioning, and the requester -/

/-- Root's provider part: Create of a requester (kind `2`, phase `0`, nothing recorded), and
    ordinary provisioning of `prov(1)` with a child whose RegistryRef is `Pending(h)`. Every
    provisioning request is accepted at intake. -/
def regProviderD : Provider.Role E Msg where
  isRequest m := ∃ k, m = .provReq k
  accepts _ _ _ := True
  prov _ r m v ks :=
    (r = none ∧ ks = [] ∧ ∃ n, m = .req (.create n 2) ∧ ∃ p, v = mk [.rq 0 p []]) ∨
    (r ≠ none ∧ m = .provReq 1 ∧ ∃ h, v = mk [.ch (.pending h) false])

/-- Root's role: the composition run's registry policies, with the provider part above. -/
def regRoleD : Registry.Role Nat Nat E Msg where
  request := regOf
  entry d n := (regGet d).bind fun x => entryOf n x.D
  reserved d p := ∃ x, regGet d = some x ∧ p ∈ x.reserved
  allow _ p μ := match μ with
    | .req (.lookup _) => True
    | .req _ => p = e0n
    | _ => False
  provider := regProviderD

/-- The provider part's requests are not registry requests. -/
theorem request_classes_disjoint : ∀ m, regProviderD.isRequest m → regRoleD.request m = none := by
  rintro _ ⟨k, rfl⟩; rfl

def WR : GenericRegistry Nat Nat E Msg where
  π := π
  role := regRoleD
  ρE := ρE
  okMsg := .ok
  refusalMsg := .refused
  enc := regEnc
  get := regGet

/-- The requester: phase `0` writes `prov(1)` through its RegistryRef endpoint; its intake
    reads and ignores. -/
def rqD : StandardProgram I0 Ty.requester where
  X := RqState
  Control := Nat
  control x := x.k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.rq k r got) => some ⟨k, r, got⟩
    | _ => none
  enc := rqEnc
  Init x := x.k = 0 ∧ x.got = []
  Admit _ _ e := ∃ p μ, e = .channel p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .channel p (MessageMultiset.single μ) ∧ x' = x
  T _ x o x' := x.k = 0 ∧ x' = ⟨1, x.r, x.got⟩ ∧
    o = [.compute (rqEnc x + pr1s), .write x.r (rqEnc x) pr1s]
  Rest _ _ := True
  Rt a b := a < b
  Rh a b := a < b

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .user => (A.userProgram I0 Ty.user).Translation
  | .root => (WR.program I0 Ty.root).Translation
  | .prov => (WP.program I0 Ty.prov).Translation
  | .requester => rqD.Translation
  | .child => chP.Translation

/-- The Concrete Execution Model instance of the run. -/
abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

def programOf : (τ : I.T) → StandardProgram I τ
  | .user => A.userProgram I Ty.user
  | .root => WR.program I Ty.root
  | .prov => WP.program I Ty.prov
  | .requester => rqD.reindex I Ty.requester
  | .child => chP.reindex I Ty.child

theorem instance_program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .user => (StandardProgram.reindex_translation (P := A.userProgram I0 Ty.user) (I' := I) (τ' := Ty.user) rfl).symm
  | .root => (StandardProgram.reindex_translation (P := WR.program I0 Ty.root) (I' := I) (τ' := Ty.root) rfl).symm
  | .prov => (StandardProgram.reindex_translation (P := WP.program I0 Ty.prov) (I' := I) (τ' := Ty.prov) rfl).symm
  | .requester => (StandardProgram.reindex_translation (P := rqD) (I' := I) (τ' := Ty.requester) rfl).symm
  | .child => (StandardProgram.reindex_translation (P := chP) (I' := I) (τ' := Ty.child) rfl).symm

theorem dec_iff (d : D) (x : Σ τ : Ty, St τ) : I.dec d = some x ↔ d = MessageMultiset.single (enc x) :=
  cemInstance_dec_iff decM_enc enc_of_decM d x

/-! ## Program refinement: the five are well-formed Standard Programs, hence Typed Program Model types -/

theorem typeOf_single_enc (x : Σ τ : Ty, St τ) : typeOf I (MessageMultiset.single (enc x)) = some x.1 := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_enc]; rfl

theorem user_wellFormed : (A.userProgram I Ty.user).WellFormed :=
  A.user_wellFormed (fun _ => rfl) (fun l => typeOf_single_enc ⟨.user, l⟩)

theorem root_wellFormed : (WR.program I Ty.root).WellFormed := by
  refine WR.wellFormed regGet_enc (fun x => typeOf_single_enc ⟨.root, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩ ?_
  rintro _ _ _ _ _ (⟨-, -, n, -, p, rfl⟩ | ⟨-, -, h, rfl⟩)
  · exact ⟨.requester, ⟨0, p, []⟩, (dec_iff _ ⟨.requester, ⟨0, p, []⟩⟩).2 rfl, ⟨rfl, rfl⟩⟩
  · exact ⟨.child, ⟨.pending h, false⟩, (dec_iff _ ⟨.child, ⟨.pending h, false⟩⟩).2 rfl, rfl⟩

theorem provider_wellFormed : (WP.program I Ty.prov).WellFormed := by
  refine WP.wellFormed provGet_enc (fun x => typeOf_single_enc ⟨.prov, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩ ?_
  rintro _ _ _ _ _ ⟨-, h, rfl⟩
  exact ⟨.child, ⟨.pending h, false⟩, (dec_iff _ ⟨.child, ⟨.pending h, false⟩⟩).2 rfl, rfl⟩

theorem requester_wellFormed : (programOf .requester).WellFormed where
  dec_enc _ := rfl
  typed x := typeOf_single_enc ⟨.requester, x⟩
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ ⟨_, _, rfl⟩ hs
    simp at hs
  no_read := by
    rintro _ x o _ p u v ⟨_, _, rfl⟩ hs
    simp at hs

theorem child_wellFormed : (programOf .child).WellFormed where
  dec_enc _ := rfl
  typed x := typeOf_single_enc ⟨.child, x⟩
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ ⟨_, _, _, _, rfl⟩ hs
    simp at hs
  no_read := by
    rintro _ x o _ p u v ⟨_, _, _, _, rfl⟩ hs
    simp at hs

theorem wellFormed : ∀ τ, (programOf τ).WellFormed
  | .user => user_wellFormed
  | .root => root_wellFormed
  | .prov => provider_wellFormed
  | .requester => requester_wellFormed
  | .child => child_wellFormed

/-- Program refinement for this instance: the five types are Typed Program Model types (executor type,
clauses 1–4). -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf instance_program_eq wellFormed

theorem keptFor_all : TypeKeptFor I (fun _ => True) :=
  StandardProgram.keptFor_of_wellFormed (fun τ _ => programOf τ) (fun τ _ => instance_program_eq τ) (fun τ _ => wellFormed τ)

/-! ## 1–2. `u` writes `create(2,2)` on `e₀⁺` -/

theorem step1 : CEMStep ℓ M0 s0 (.acquire creU 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide)
    (executable_of (cre := creU) (by decide) (by decide) rfl) (fun h => h))
    (fun _ _ _ _ _ h => by cases h)

def l1 : List It := [.send r2]
def dU1 : D := A.userEnc l1

def lwU1 : List (LocalStep E D) :=
  [.compute dU1, .compute (dU1 + m2), .write e0p dU1 m2, .compute (A.userEnc [])]
def ΛU1 : LocalView E D := lrun ΛU0 lwU1
def tU1 : List (GlobalStep Nat E D) :=
  [.compute 0 dU1, .compute 0 (dU1 + m2), .write e0p dU1 m2, .compute 0 (A.userEnc [])]
def k1 : EMState Nat E D := ⟨applyPath k0.M tU1, k0.J ++ [⟨k0.η, creU, tU1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creU (some ⟨0, 0, 1, ΛU1, 0⟩) }

theorem committable_U1 : LocalExecutionAtCount ℓ 0 ΛU0 lwU1 (some ΛU1) :=
  ⟨⟨by simp [lwU1], trivial, trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩,
    trivial, rfl⟩, fun h => by simp [lwU1] at h⟩

theorem user_conforms_1 : (A.userProgram I Ty.user).Translation ΛU0 lwU1 := by
  refine ⟨[], by rw [ΛU0_data]; rfl, Or.inr ⟨[.compute dU1], { ΛU0 with data := dU1 }, l1,
    [.external l1], _, [], [.compute (A.userEnc [])], ?_,
    Or.inr (Or.inl ⟨[r2], by simp, rfl, rfl⟩), Or.inl ⟨rfl, by simp [Bootstrap.UserRootParams.sendFragment]⟩,
    rfl, _, committable_U1.1⟩⟩
  exact StandardProgram.Intake.external (P := A.userProgram I Ty.user) (x1 := l1) trivial rfl (.nil _ _)

theorem realized_U1 : Execution ℓ k0.M 0 tU1 (applyPath k0.M tU1) :=
  ⟨by simp [tU1], ⟨⟨mk [.user []], by decide, trivial⟩, rfl, ⟨dU1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide, ⟨dU1, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creU 0 0 0 lwU1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tU1) (r := some ΛU1) rfl (by decide) committable_U1
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, realized_U1⟩ ⟨creU, realized_U1, by decide, rfl, rfl⟩
    ⟨ΛU1, updR_id _, rfl⟩ (by simp [tU1, PrescribedNames, allocatedName])

/-! ## 3–4. Root creates the requester: registered creation -/

def ΛR0 : LocalView E D := observe k1 1
def s3 : S :=
  { s2 with right := setAt s2.right creR (some ⟨1, 1, 0, ΛR0, 1⟩),
            issued := fun y => s2.issued y ∨ y = 1 }

theorem step3 : CEMStep ℓ M0 s2 (.acquire creR 1 1) s3 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide)
    (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛR0_data : ΛR0.data = regEnc xR0 := by decide

/-- The channel to the requester: canonical name `(1, 0, 4)`. -/
def e2 : E := .allocated 1 0 4
def e2p : Endpoint E := ⟨e2, .pos⟩
def e2n : Endpoint E := ⟨e2, .neg⟩

/-- The requester's initial data: phase `0`, RegistryRef `Endpoint(e₂⁻)` (the creator's environment). -/
def xA0 : RqState := ⟨0, e2n, []⟩
def vA : D := rqEnc xA0
def ok2 : D := MessageMultiset.single (.ok μ2 [])

def xR1 : RegistryState Nat E Msg := xR0.enqueue μ2 e0n
/-- After the Create: the entry `2 ↦ e₂⁺`. -/
def xR2 : RegistryState Nat E Msg := ⟨[(2, e2p)], [e0n], [], 1⟩

def lwR1 : List (LocalStep E D) :=
  [.read e0n 0 m2, .compute (regEnc xR1), .compute (regEnc xR1 + vA), .spawn vA e2 .pos,
    .compute (regEnc xR2 + ok2), .write e0n (regEnc xR2) ok2, .compute (regEnc xR2)]
def ΛR1 : LocalView E D := lrun ΛR0 lwR1
def tR1 : List (GlobalStep Nat E D) :=
  [.read e0p 0 m2, .compute 1 (regEnc xR1), .compute 1 (regEnc xR1 + vA), .spawn 1 2 vA e2 .pos,
    .compute 1 (regEnc xR2 + ok2), .write e0n (regEnc xR2) ok2, .compute 1 (regEnc xR2)]
def k2 : EMState Nat E D := ⟨applyPath k1.M tR1, k1.J ++ [⟨k1.η, creR, tR1, none⟩], k1.η⟩
def s4 : S := { s3 with k := k2, right := setAt s3.right creR (some ⟨1, 1, 1, ΛR1, 1⟩) }

theorem committable_R1 : LocalExecutionAtCount ℓ 0 ΛR0 lwR1 (some ΛR1) := by
  refine ⟨⟨by simp [lwR1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, trivial,
    ⟨⟨regEnc xR1, rfl⟩, ?_⟩, trivial, ⟨Or.inl (by decide : ownerOf k1.M e0n = some 1), rfl⟩, trivial,
    rfl⟩, fun h => by simp [lwR1] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛR0, observe] at h <;> revert h <;> decide

/-- Root's Create: `create(2,2)` read through `e₀⁻`, the requester spawned with RegistryRef
    `Endpoint(e₂⁻)` (the creator's environment), the entry `2 ↦ e₂⁺` added. -/
theorem root_conforms_1 : (WR.program I Ty.root).Translation ΛR0 lwR1 := by
  refine ⟨xR0, by rw [ΛR0_data]; exact regGet_enc xR0, Or.inr ⟨lwR1.take 2,
    lrun ΛR0 (lwR1.take 2), xR1, [.channel e0n m2],
    [.compute (regEnc xR1 + vA), .spawn vA e2 .pos, .compute (regEnc xR2 + ok2),
      .write e0n (regEnc xR2) ok2], xR2, [.compute (regEnc xR2)], ?_,
    Or.inr ⟨μ2, e0n, 0, [], rfl, Or.inr (Or.inr (Or.inl
      ⟨2, 2, vA, e2, .pos, rfl, rfl, by decide, Or.inl ⟨rfl, rfl, 2, rfl, e2n, rfl⟩,
        Or.inr (Or.inr (by decide)), rfl, rfl⟩))⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_R1.1⟩⟩
  refine StandardProgram.Intake.channel (P := WR.program I Ty.root) (x1 := xR1) ⟨e0n, μ2, rfl⟩
    ⟨e0n, μ2, rfl, Or.inr ⟨Or.inl ⟨by decide, rfl⟩, rfl⟩⟩ ?_
  exact .nil _ _

theorem realized_R1 : Execution ℓ k1.M 1 tR1 (applyPath k1.M tR1) :=
  ⟨by simp [tR1], ⟨⟨by decide, by decide, regEnc xR0, by decide⟩, by decide,
    ⟨regEnc xR0 + m2, by decide, trivial⟩, rfl,
    ⟨regEnc xR1, by decide, trivial⟩, rfl,
    ⟨regEnc xR1, by decide, by decide, by decide⟩, rfl,
    ⟨regEnc xR1 + vA, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc xR2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step4 : CEMStep ℓ M0 s3 (.commit creR 1 1 0 lwR1) s4 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR1) (r := some ΛR1) rfl (by decide) committable_R1
    ⟨⟨rfl, rfl, rfl, 2, e2, rfl, rfl, rfl, rfl, (setAt_id_self e2).symm⟩, realized_R1⟩
    ⟨creR, realized_R1, by decide, rfl, rfl⟩ ⟨ΛR1, updR_id _, rfl⟩
    (by simp [tR1, PrescribedNames, allocatedName, e2])

def creA : ExecutorIdentity Nat := .allocated 0 2 4

/-! ## 5–6. The requester writes `prov(1)` through its RegistryRef endpoint, to Root -/

def ΛA0 : LocalView E D := observe k2 2
def s5 : S :=
  { s4 with right := setAt s4.right creA (some ⟨2, 2, 0, ΛA0, 2⟩),
            issued := fun y => s4.issued y ∨ y = 2 }

theorem step5 : CEMStep ℓ M0 s4 (.acquire creA 2 2) s5 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide)
    (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛA0_data : ΛA0.data = rqEnc xA0 := by decide

def xA1 : RqState := ⟨1, e2n, []⟩

def lwA1 : List (LocalStep E D) :=
  [.compute (rqEnc xA0 + pr1s), .write e2n (rqEnc xA0) pr1s, .compute (rqEnc xA1)]
def ΛA1 : LocalView E D := lrun ΛA0 lwA1
def tA1 : List (GlobalStep Nat E D) :=
  [.compute 2 (rqEnc xA0 + pr1s), .write e2n (rqEnc xA0) pr1s, .compute 2 (rqEnc xA1)]
def k3 : EMState Nat E D := ⟨applyPath k2.M tA1, k2.J ++ [⟨k2.η, creA, tA1, none⟩], k2.η⟩
def s6 : S := { s5 with k := k3, right := setAt s5.right creA (some ⟨2, 2, 1, ΛA1, 2⟩) }

theorem committable_A1 : LocalExecutionAtCount ℓ 0 ΛA0 lwA1 (some ΛA1) :=
  ⟨⟨by simp [lwA1], trivial, ⟨(by decide : ownerOf k2.M e2n = some 2), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwA1] at h⟩

theorem requester_conforms_1 : rqD.Translation ΛA0 lwA1 :=
  ⟨xA0, by rw [ΛA0_data]; rfl, Or.inr ⟨[], ΛA0, xA0, [],
    [.compute (rqEnc xA0 + pr1s), .write e2n (rqEnc xA0) pr1s], xA1, [.compute (rqEnc xA1)], .nil _ _,
    Or.inr ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩, rfl, _, committable_A1.1⟩⟩

theorem realized_A1 : Execution ℓ k2.M 2 tA1 (applyPath k2.M tA1) :=
  ⟨by simp [tA1], ⟨⟨rqEnc xA0, by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨rqEnc xA0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step6 : CEMStep ℓ M0 s5 (.commit creA 2 2 0 lwA1) s6 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tA1) (r := some ΛA1) rfl (by decide) committable_A1
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_A1⟩ ⟨creA, realized_A1, by decide, rfl, rfl⟩ ⟨ΛA1, updR_id _, rfl⟩
    (by simp [tA1, PrescribedNames, allocatedName])

/-! ## 7–9. Root provisions the child: ordinary provisioning with an access grant -/

def s7 : S := { s6 with right := setAt s6.right creR none }

theorem step7 : CEMStep ℓ M0 s6 (.release creR 1 1) s7 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛR3 : LocalView E D := observe k3 1
def s8 : S :=
  { s7 with right := setAt s7.right creR (some ⟨1, 3, 0, ΛR3, 3⟩),
            issued := fun y => s7.issued y ∨ y = 3 }

theorem step8 : CEMStep ℓ M0 s7 (.acquire creR 1 3) s8 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide)
    (executable_of (cre := creR) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- `prov(1)` reaches Root on `e₂⁺`. -/
theorem arrivedR : ΛR3.incoming e2p = pr1s := by decide

theorem ΛR3_data : ΛR3.data = regEnc xR2 := by decide

/-- The child's channel `(3, 0, 4)`, the granted channel `(3, 0, 5)` and the handover channel
    `(3, 0, 7)`. -/
def e3 : E := .allocated 3 0 4
def f4 : E := .allocated 3 0 5
def f5 : E := .allocated 3 0 7
def e3p : Endpoint E := ⟨e3, .pos⟩
def e3n : Endpoint E := ⟨e3, .neg⟩
def f4p : Endpoint E := ⟨f4, .pos⟩
def f4n : Endpoint E := ⟨f4, .neg⟩
def f5p : Endpoint E := ⟨f5, .pos⟩
def f5n : Endpoint E := ⟨f5, .neg⟩

/-- The access grant: a dup across `e₀⁻`, the new end `f₄⁺` transferred to the child. -/
def gs : List (Endpoint E × E × Sign) := [(e0n, f4, .pos)]

/-- The child's initial data: RegistryRef `Pending(f₅⁻)`, its handover end (a requester's choice of
environment). -/
def xB0 : ChState := ⟨.pending f5n, false⟩
def vB : D := chEnc xB0

/-- With `prov(1)` queued (sequence number `1`), and after it: the table is the same. -/
def xR3 : RegistryState Nat E Msg := xR2.enqueue pr1 e2p
def xR4 : RegistryState Nat E Msg := ⟨[(2, e2p)], [e0n], [], 2⟩
def okPμ : Msg := .ok pr1 [f5p]
def okP : D := MessageMultiset.single okPμ

def oR : List (LocalStep E D) :=
  WR.providerPart.provisioningSteps (regEnc xR3) (regEnc xR4) vB e3 .pos gs f5 .pos e2p pr1

def lwR2 : List (LocalStep E D) :=
  [.read e2p 0 pr1s, .compute (regEnc xR3), .compute (regEnc xR3 + vB), .spawn vB e3 .pos,
    .duplicate e0n f4 .pos, .transfer f4p e3p, .duplicate e3p f5 .pos, .transfer f5p e2p,
    .compute (regEnc xR4 + okP), .write e2p (regEnc xR4) okP, .compute (regEnc xR4)]
def ΛR4 : LocalView E D := lrun ΛR3 lwR2
def tR2 : List (GlobalStep Nat E D) :=
  [.read e2n 0 pr1s, .compute 1 (regEnc xR3), .compute 1 (regEnc xR3 + vB), .spawn 1 3 vB e3 .pos,
    .duplicate 1 0 e0n f4 .pos, .transfer f4p e3p 3, .duplicate 1 3 e3p f5 .pos, .transfer f5p e2p 2,
    .compute 1 (regEnc xR4 + okP), .write e2p (regEnc xR4) okP, .compute 1 (regEnc xR4)]
def k4 : EMState Nat E D := ⟨applyPath k3.M tR2, k3.J ++ [⟨k3.η, creR, tR2, none⟩], k3.η⟩
def s9 : S := { s8 with k := k4, right := setAt s8.right creR (some ⟨1, 3, 1, ΛR4, 3⟩) }

theorem committable_R2 : LocalExecutionAtCount ℓ 0 ΛR3 lwR2 (some ΛR4) := by
  refine ⟨⟨by simp [lwR2], ⟨(by decide : ownerOf k3.M e2p = some 1), by decide⟩, trivial, trivial,
    ⟨⟨regEnc xR3, rfl⟩, ?_⟩,
    ⟨Or.inl (by decide : ownerOf k3.M e0n = some 1), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (Or.inr rfl))⟩,
    ⟨⟨Or.inl (Or.inl (Or.inr rfl)), Or.inl (by decide)⟩, ?_⟩,
    ⟨Or.inl (Or.inr rfl),
      Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl (by decide : ownerOf k3.M e2p = some 1))),
        Or.inl (by decide)⟩)⟩, trivial,
    ⟨⟨Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl (by decide : ownerOf k3.M e2p = some 1))),
        Or.inl (by decide)⟩), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwR2] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛR3, observe] at h <;> revert h <;> decide

/-- Root's ordinary provisioning is a step of the registry witness: `prov(1)` read through
    `e₂⁺` and accepted by the provider part, then the provider fragment with data
    `Pending(f₅⁻)`, the access grant `(e₀⁻, f₄, +)`, the handover of `f₅⁺` over `e₂⁺` and the
    answer `ok [f₅⁺]`; the table is unchanged. -/
theorem root_conforms_2 : (WR.program I Ty.root).Translation ΛR3 lwR2 := by
  refine ⟨xR2, by rw [ΛR3_data]; exact regGet_enc xR2, Or.inr ⟨lwR2.take 2,
    lrun ΛR3 (lwR2.take 2), xR3, [.channel e2p pr1s], oR, xR4, [.compute (regEnc xR4)], ?_,
    Or.inr ⟨pr1, e2p, 1, [], rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨vB, e3, .pos, gs, f5, .pos, rfl, ⟨1, rfl⟩, (by decide : ownerOf k3.M e2p = some 1), ?_,
        Or.inr ⟨by simp, rfl, f5n, rfl⟩, Or.inr (Or.inr (Or.inr ⟨f5n, rfl, by decide⟩)), rfl,
        rfl⟩)))))⟩,
    Or.inl ⟨rfl, by simp [oR, GenericProvider.provisioningSteps, GenericProvider.handoverSteps, grantSteps, gs,
      GenericRegistry.providerPart, WR]⟩, rfl, _, committable_R2.1⟩⟩
  · refine StandardProgram.Intake.channel (P := WR.program I Ty.root) (x1 := xR3) ⟨e2p, pr1, rfl⟩
      ⟨e2p, pr1, rfl, Or.inr ⟨Or.inr ⟨rfl, ⟨1, rfl⟩, trivial⟩, rfl⟩⟩ ?_
    exact .nil _ _
  · intro g hg
    rw [gs, List.mem_singleton] at hg
    subst hg
    exact (by decide : ownerOf k3.M e0n = some 1)

theorem realized_R2 : Execution ℓ k3.M 1 tR2 (applyPath k3.M tR2) :=
  ⟨by simp [tR2], ⟨⟨by decide, by decide, regEnc xR2, by decide⟩, by decide,
    ⟨regEnc xR2 + pr1s, by decide, trivial⟩, rfl,
    ⟨regEnc xR3, by decide, trivial⟩, rfl,
    ⟨regEnc xR3, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xR3 + vB, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc xR4, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step9 : CEMStep ℓ M0 s8 (.commit creR 1 3 0 lwR2) s9 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tR2) (r := some ΛR4) rfl (by decide) committable_R2
    ⟨⟨rfl, rfl, rfl, 3, e3, rfl, 0, f4, rfl, 3, rfl, 3, f5, rfl, 2, rfl, rfl, rfl, rfl,
      by rw [setAt_id_self, setAt_id_self, setAt_id_self]; rfl⟩, realized_R2⟩
    ⟨creR, realized_R2, by decide, rfl, rfl⟩ ⟨ΛR4, updR_id _, rfl⟩
    (by simp [tR2, PrescribedNames, allocatedName, e3, f4, f5])

/-- The child `3`, created by Root's record `4` at its step `4`. -/
def creB : ExecutorIdentity Nat := .allocated 0 4 4

theorem provisioned :
    (identities M0 k4.J).executor 3 = some creB ∧ k4.M.2.lookup 3 = some vB ∧
      ownerOf k4.M e3n = some 3 ∧ ownerOf k4.M f4p = some 3 ∧ ownerOf k4.M f5n = some 3 ∧
      ownerOf k4.M e3p = some 1 ∧ ownerOf k4.M f4n = some 0 ∧ ownerOf k4.M f5p = some 2 := by
  decide

/-! ## The run conforms: a typed Concrete Execution Model run (type stability) -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creU ∨ c = creR ∨ c = creA ∨ c = creB

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (mk [.user []]) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.user, [], rfl, trivial, rfl⟩
  · have h1 : M0.2.lookup 1 = some (regEnc xR0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.root, xR0, decM_enc ⟨.root, xR0⟩, trivial, ⟨rfl, rfl⟩⟩

def ConformingStep (s s' : S) : Prop := ∃ l, ConformingCEMStep I M0 Conforming (fun _ => True) s l s'

theorem conformingStep_of_not_commit {s s' : S} {l : Label Nat Nat Nat E D} (h : CEMStep ℓ M0 s l s')
    (hl : ∀ cre w x n lw, l ≠ .commit cre w x n lw) : ConformingStep s s' :=
  ⟨l, h, fun cre w x n lw he => absurd he (hl cre w x n lw)⟩

theorem conformingStep_of_commit {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep E D)}
    {r0 : Right Nat Nat E D} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s')
    (hR : s.right cre = some r0) {τ : Ty} {st : St τ}
    (hd : (MessageMultiset.theOnly r0.view.data).bind decM = some ⟨τ, st⟩)
    (hB : I.program τ r0.view lw) : ConformingStep s s' := by
  refine ⟨_, h, fun cre' w' x' n' lw' he => ?_⟩
  injection he with h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  refine ⟨fun _ r hr => by rw [hR] at hr; cases hr; exact ⟨τ, st, hd, hB⟩, ?_⟩
  intro _ _ _ _ v e σ hm
  obtain ⟨τ', s0, h1, h2⟩ := programs.childrenTyped τ _ lw v e σ hB (List.mem_of_getElem? hm)
  exact ⟨τ', s0, h1, trivial, h2⟩

theorem user_instance_program {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (A.userProgram I Ty.user).Translation Λ lw) :
    I.program .user Λ lw := by rw [instance_program_eq .user]; exact h
theorem root_instance_program {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WR.program I Ty.root).Translation Λ lw) :
    I.program .root Λ lw := by rw [instance_program_eq .root]; exact h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s9 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .user) (st := []) (by rw [ΛU0_data]; rfl) (user_instance_program user_conforms_1)) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step4 rfl (τ := .root) (st := xR0) (by rw [ΛR0_data]; exact decM_enc ⟨.root, xR0⟩) (root_instance_program root_conforms_1)) <|
  .step (conformingStep_of_not_commit step5 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step6 rfl (τ := .requester) (st := xA0) (by rw [ΛA0_data]; rfl) requester_conforms_1) <|
  .step (conformingStep_of_not_commit step7 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .single (conformingStep_of_commit step9 rfl (τ := .root) (st := xR2) (by rw [ΛR3_data]; exact decM_enc ⟨.root, xR2⟩) (root_instance_program root_conforms_2))

/-- Type stability on the run: every executor of the conforming set holds data of the type of its
    initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k4.J).executor b = some c → Conforming c → k4.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k4.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creU 0 0, s1⟩,
   ⟨s1, .commit creU 0 0 0 lwU1, s2⟩,
   ⟨s2, .acquire creR 1 1, s3⟩,
   ⟨s3, .commit creR 1 1 0 lwR1, s4⟩,
   ⟨s4, .acquire creA 2 2, s5⟩,
   ⟨s5, .commit creA 2 2 0 lwA1, s6⟩,
   ⟨s6, .release creR 1 1, s7⟩,
   ⟨s7, .acquire creR 1 3, s8⟩,
   ⟨s8, .commit creR 1 3 0 lwR2, s9⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8,
    rfl, step9, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

theorem interpretsState : WR.InterpretsState where
  entry d x n h := by
    change regGet d = some x at h
    show (regGet d).bind _ = _; rw [h]; rfl
  reserved d x p h := by
    change regGet d = some x at h
    exact ⟨fun ⟨x', h', hp⟩ => by rw [h] at h'; cases h'; exact hp, fun hp => ⟨x, h, hp⟩⟩

/-! ## Root's retained history: Create and ordinary provisioning (computed) -/

/-- Root's retained history at the end of the run holds both commits: the Create at `3` and
    the ordinary provisioning at `8`. -/
theorem histR : retainedHistory creR tr = [⟨3, 1, ΛR0, lwR1⟩, ⟨8, 3, ΛR3, lwR2⟩] := rfl

/-- Registered creation: the Create adds the entry `2 ↦ e₂⁺` to an empty table, and the
    created requester holds `e₂⁻`. -/
theorem create_registered :
    xR0.D = [] ∧ k2.M.2.lookup 1 = some (regEnc xR2) ∧ xR2.D = [(2, e2p)] ∧
      (identities M0 k2.J).executor 2 = some creA ∧ k2.M.2.lookup 2 = some vA ∧
      ownerOf k2.M e2n = some 2 ∧ ownerOf k2.M e2p = some 1 := by
  decide

/-- Ordinary provisioning: Root's table is the same before and after the provisioning commit
    (only the queue's sequence number advances), and no entry designates an endpoint of the
    child's channels. -/
theorem ordinary_unregistered :
    k3.M.2.lookup 1 = some (regEnc xR2) ∧ k4.M.2.lookup 1 = some (regEnc xR4) ∧
      xR4.D = xR2.D ∧ ∀ n p, entryOf n xR4.D = some p → p.channel ≠ e3 ∧ p.channel ≠ f4 ∧ p.channel ≠ f5 := by
  refine ⟨by decide, by decide, rfl, fun n p h => ?_⟩
  simp only [xR4, entryOf] at h
  split at h
  · cases h; decide
  · simp at h

/-! ## Both contracts on Root's one retained history (applications of the general theorems) -/

/-- The registry contract on the run: Root satisfies contract R at every prefix
(`GenericRegistry.satisfies_contract_throughout`). -/
theorem registry_satisfies_contract_throughout : SatisfiedThroughout (Registry.Contract regRoleD π ρE ℓ) creR tr := by
  refine WR.satisfies_contract_throughout (I := I) (τ := Ty.root) coreRun valid_M0 ⟨fun _ _ => rfl, fun _ => rfl⟩
    (fun _ h => h.elim) regGet_enc interpretsState ?_ ?_
  · intro t _ d hd
    have hd' : d = regEnc xR0 := by
      have h1 : M0.2.lookup 1 = some (regEnc xR0) := by decide
      exact Option.some.inj (hd.symm.trans h1)
    subst hd'
    exact ⟨xR0, regGet_enc xR0, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s3.right creR = some ⟨1, 1, 0, ΛR0, 1⟩))
      exact root_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s8.right creR = some ⟨1, 3, 0, ΛR3, 3⟩))
      exact root_conforms_2

/-- The provider contract for Root's provider part on the same retained histories (`provider_of_registry`,
    request classes disjoint). -/
theorem provider_satisfies_contract_throughout : SatisfiedThroughout (Provider.Contract π ρE regProviderD) creR tr :=
  fun j hj => Registry.provider_of_registry (registry_satisfies_contract_throughout j hj) request_classes_disjoint

/-- The Generic Registry, one executor with both roles: at every prefix of the run, Root's one retained
    history satisfies contract R and contract P for its provider part. At the end that
    history holds the Create and the ordinary provisioning (`histR`). -/
theorem roles_together : ∀ j ≤ tr.length,
    Registry.Contract regRoleD π ρE ℓ (retainedHistory creR (tr.take j)) ∧
      Provider.Contract π ρE regProviderD (retainedHistory creR (tr.take j)) :=
  fun j hj => ⟨registry_satisfies_contract_throughout j hj, provider_satisfies_contract_throughout j hj⟩

/-! ## Provisioned child/V-2 for the ordinarily provisioned child, with a non-empty grant -/

theorem canonicalNames_R : CanonicalNamesFor creR tr := by
  intro st hst w x n lw hl r hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s3.right creR = some ⟨1, 1, 0, ΛR0, 1⟩))
    simp [CanonicalNames, localAllocatedName, lwR1, e2]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s8.right creR = some ⟨1, 3, 0, ΛR3, 3⟩))
    simp [CanonicalNames, localAllocatedName, lwR2, e3, f4, f5]

theorem lwR2_spawn_shape {i : Nat} {v : D} {e : E} {σ : Sign}
    (h : lwR2[i]? = some (LocalStep.spawn v e σ)) : e = e3 ∧ σ = .pos := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp [lwR2] at h
  exact ⟨h.2.1.symm, h.2.2.symm⟩

theorem lwR2_transfer_shape {j : Nat} {p q : Endpoint E} (h : lwR2[j]? = some (LocalStep.transfer p q)) :
    (p = f4p ∧ q = e3p) ∨ (p = f5p ∧ q = e2p) := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    simp [lwR2] at h
  · exact .inl ⟨h.1.symm, h.2.symm⟩
  · exact .inr ⟨h.1.symm, h.2.symm⟩

/-- The provisioning commit's effect (the provider contract), from the provider witness's
    `provisioningSteps_effect` applied to the registry's provider fragment. -/
theorem provisioning_effect_R : Provider.ProvisioningResult (ProvisioningEnvironment ρE) regProviderD pr1
    (some e2p) [f5p] ΛR3 lwR2 ((2 + 1) :: ((accessGrants (2 + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex]) ++
      [2 + 2 + 2 * gs.length, 2 + 2 + 2 * gs.length + 1])) :=
  GenericProvider.provisioningSteps_effect (W := WR.providerPart) (wi := lwR2.take 2)
    (Λk := lrun ΛR3 (lwR2.take 2)) (dk := regEnc xR3) (d' := regEnc xR4) (v := vB) (e := e3)
    (σ := .pos) (gs := gs) (f := f5) (τ' := .pos) (ρ := e2p) (m := pr1) rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by simp, rfl, f5n, rfl⟩)
    (Or.inr (Or.inr (Or.inr ⟨f5n, rfl, by decide⟩)))

/-- Provisioned child/V-2 on the run, exactly, for the child of an ordinary provisioning by the registry:
    right after the commit, the child `3` is new, its data was allowed by the provider part's
    `Prov` and is a typed initial state, and it owns exactly its spawn end's dual `e₃⁻`, the
    granted end `f₄⁺` and the handover end `f₅⁻` (`provisioning_correctness`). -/
theorem child_exact :
    TypedInitialData I vB ∧ ∀ r, ownerOf k4.M r = some 3 ↔ r = e3n ∨ r = f4p ∨ r = f5n := by
  obtain ⟨i, q, v, acc, hand, heff⟩ := provisioning_effect_R
  obtain ⟨-, hty, b, hq, -, hv, hall⟩ := provisioning_correctness I (fun _ => True) M0
    (ProvisioningEnvironment ρE) regProviderD tr creR 8 ΛR3 lwR2 pr1 (some e2p) [f5p] _ i q v
    acc hand runHypotheses canonicalNames_R ⟨_, 1, 3, 0, _, rfl, rfl, rfl, rfl⟩ heff
    (fun τ _ Λ w v e σ hb hs => programs.childrenTyped τ Λ w v e σ hb hs)
    (fun r hr => by
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s8.right creR = some ⟨1, 3, 0, ΛR3, 3⟩))
      exact ⟨.root, xR2, by rw [ΛR3_data]; exact decM_enc ⟨.root, xR2⟩, trivial, root_instance_program root_conforms_2⟩)
  obtain ⟨hq1, hq2⟩ := lwR2_spawn_shape heff.1
  obtain ⟨qc, qs⟩ := q
  cases hq1; cases hq2
  have hs9 : (stateAt M0 tr (8 + 1)).k = k4 := rfl
  rw [hs9] at hq hall hv
  have hb : b = 3 := Option.some.inj (hq.symm.trans (by decide : ownerOf k4.M e3n = some 3))
  subst hb
  have hvB : v = vB := Option.some.inj (hv.symm.trans (by decide : k4.M.2.lookup 3 = some vB))
  subst hvB
  refine ⟨hty, fun r => ⟨fun h => ?_, ?_⟩⟩
  · rcases (hall r).1 h with h | ⟨a, ha, h⟩ | ⟨hd, hh, h⟩
    · exact .inl h
    · rcases lwR2_transfer_shape (heff.2.2.1 a ha).2 with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact .inr (.inl (h.trans h1))
      · cases h2
    · subst hh
      have hx := heff.2.2.2.1.2.1
      rcases lwR2_transfer_shape hx with ⟨-, h2⟩ | ⟨h1, -⟩
      · cases h2
      · obtain ⟨hf, hσ⟩ := hd
        simp only [Provider.Handover.requesterEnd, f5p, Endpoint.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact .inr (.inr h)
  · rintro (rfl | rfl | rfl) <;> decide

end Entelia.Core.Runs.CombinedRoles
