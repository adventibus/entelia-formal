/-
  Entelia-Core — The runtime registry run (`spec/core.md`: formalization and verification)

  A registry created at run time by an ordinary provider, with a non-empty initial table, and a
  restore with a Worker replacement around the registry's lookup.

  The instance has the five types of the provisioning run (`Core/Runs/Provisioning.lean`); only two programs
  differ, both witness choices: the provider's `Prov` allows registry data whose table has one entry (for
  `prov(2)`, with any access grants), and the scripted client writes `lookup(1)`, `prov(2)` and
  `lookup(7)`, each through an endpoint it owns. The child registry is an executor of the
  registry type with the registry witness and Root's role (Lookup through any endpoint).
  Environment interpretation as in the provisioning run: registry data has RegistryRef `Self` (a self
  environment, an independent registry); every other type has none (the clause is void, which is not a self
  environment).

  `M₀ = {u, r}` (bootstrap), as in the provisioning run. The run (24 Concrete Execution Model transitions):
  1–12. as the provisioning run's first twelve transitions (`u` writes `create(1,1)` and `create(2,2)`; Root
     creates the provider `P` and the client `C`; `C` writes `lookup(1)`; Root answers it by
     fresh binding, `g⁺` to `C` and `g⁻` to `P`; `C` releases and reacquires);
  13. `C` writes `prov(2)` through `g⁺`;
  14–15. `P` reads it through `g⁻` and provisions the registry `Q` (address `4`) with the
     initial table `{7 ↦ f₄⁺}` and one access grant: a dup across `e₁⁻` (its endpoint to Root)
     whose new end `f₄⁺` goes to `Q`; it hands `f₅⁺` to `C` and answers `ok [f₅⁺]`. The entry
     names `f₄⁺` by its canonical name, fixed by the provider's right;
  16–18. `C` reacquires and writes `lookup(7)` through `f₅⁺`;
  19–20. `Q` reads it through `f₅⁻` and answers it by fresh binding across its entry `f₄⁺`:
     `C` gets `h₁⁺`, Root `h₁⁻`;
  21. a restore to the journal prefix of length `8`, before `Q`'s commit: every right ends;
  22–23. `Q` is acquired by another Worker (`9`) under a new right and answers `lookup(7)`
     again, with new canonical names `h₂`;
  24. `C` acquires and holds `h₂⁺`, whose peer Root holds.
-/

import Entelia.Core.Runs.Provisioning
import Entelia.Core.Contract.Proofs.Discovery
import Entelia.Core.Contract.Proofs.Registration

namespace Entelia.Core.Runs.RuntimeRegistry

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness
open Entelia.Core.Runs.Provisioning (E Msg D S mk Ty St enc decM decM_enc enc_of_decM Init I0 e0 e0p e0n π
  regEnc regGet regGet_enc initOf envRef regRole ρE WR provEnc provGet provGet_enc A childP M0
  creU creR creP creC valid_M0 executable_of updR_id lrun xR0 xR3 xR4 interpretsState payload_M0_empty lk1 lk1s
  e1 e1p e1n e2 e2p e2n g gp gn vP k0 k1 k2 k3 k4 k5 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  ΛU0 ΛR0 ΛR1 ΛR3 ΛC0 ΛC2 ΛU0_data ΛR0_data ΛR1_data ΛR3_data ΛC0_data ΛC2_data
  lwU1 lwR1 lwR2 lwR3 lwC1 committable_C1 user_conforms_1 root_conforms_1 root_conforms_2 root_conforms_3
  step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 step11 step12)

/-! ## The two programs that differ from the provisioning run -/

def pr2 : Msg := .provReq 2
def pr2s : D := MessageMultiset.single pr2
def lk7 : Msg := .req (.lookup 7)
def lk7s : D := MessageMultiset.single lk7

/-- The provider's role: every provisioning request is accepted at intake; `Prov` allows, for
    `prov(2)` only, registry data whose table has one entry and nothing reserved, with any
    access grants. -/
def provRole : Provider.Role E Msg where
  isRequest m := ∃ k, m = .provReq k
  accepts _ _ _ := True
  prov _ _ m v _ := m = .provReq 2 ∧ ∃ n p, v = regEnc ⟨[(n, p)], [], [], 0⟩

def WP : GenericProvider E Msg where
  π := π
  role := provRole
  ρE := ρE
  okMsg := .ok
  refusalMsg := .refused
  enc := provEnc
  get := provGet

/-- The client: `lookup(1)`, then `prov(2)`, then `lookup(7)`, each through an endpoint it
    owns. -/
def cliP : StandardProgram I0 Ty.cli where
  X := Nat
  Control := Nat
  control k := k
  Input := Empty
  dec d := match MessageMultiset.theOnly d with
    | some (.cli k) => some k
    | _ => none
  enc k := mk [.cli k]
  Init k := k = 0
  Admit _ _ _ := False
  H _ _ _ _ := False
  T _ x o x' :=
    (x = 0 ∧ x' = 1 ∧ ∃ p, o = [.compute (mk [.cli 0] + lk1s), .write p (mk [.cli 0]) lk1s]) ∨
    (x = 1 ∧ x' = 2 ∧ ∃ p, o = [.compute (mk [.cli 1] + pr2s), .write p (mk [.cli 1]) pr2s]) ∨
    (x = 2 ∧ x' = 3 ∧ ∃ p, o = [.compute (mk [.cli 2] + lk7s), .write p (mk [.cli 2]) lk7s])
  Rest _ _ := True
  Rt a b := b = a + 1
  Rh _ _ := False

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .user => (A.userProgram I0 Ty.user).Translation
  | .root => (WR.program I0 Ty.root).Translation
  | .prov => (WP.program I0 Ty.prov).Translation
  | .cli => cliP.Translation
  | .child => childP.Translation

/-- The Concrete Execution Model instance of the run. -/
abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

def programOf : (τ : I.T) → StandardProgram I τ
  | .user => A.userProgram I Ty.user
  | .root => WR.program I Ty.root
  | .prov => WP.program I Ty.prov
  | .cli => cliP.reindex I Ty.cli
  | .child => childP.reindex I Ty.child

theorem instance_program_eq : ∀ τ, I.program τ = (programOf τ).Translation
  | .user => (StandardProgram.reindex_translation (P := A.userProgram I0 Ty.user) (I' := I) (τ' := Ty.user) rfl).symm
  | .root => (StandardProgram.reindex_translation (P := WR.program I0 Ty.root) (I' := I) (τ' := Ty.root) rfl).symm
  | .prov => (StandardProgram.reindex_translation (P := WP.program I0 Ty.prov) (I' := I) (τ' := Ty.prov) rfl).symm
  | .cli => (StandardProgram.reindex_translation (P := cliP) (I' := I) (τ' := Ty.cli) rfl).symm
  | .child => (StandardProgram.reindex_translation (P := childP) (I' := I) (τ' := Ty.child) rfl).symm

theorem dec_iff (d : D) (x : Σ τ : Ty, St τ) : I.dec d = some x ↔ d = MessageMultiset.single (enc x) :=
  cemInstance_dec_iff decM_enc enc_of_decM d x

/-! ## Program refinement: the five are well-formed Standard Programs, hence Typed Program Model types -/

theorem typeOf_single_enc (x : Σ τ : Ty, St τ) : typeOf I (MessageMultiset.single (enc x)) = some x.1 := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_enc]; rfl

theorem initOf_typed (k : Nat) : TypedInitialData I (initOf k) := by
  match k with
  | 0 => exact ⟨.child, false, rfl, rfl⟩
  | 1 => exact ⟨.prov, [], rfl, rfl⟩
  | 2 => exact ⟨.cli, (0 : Nat), rfl, rfl⟩
  | _ + 3 => exact ⟨.child, false, rfl, rfl⟩

/-- Registry data with a one-entry table and an empty queue is a typed initial state. -/
theorem registryInit_typed (n : Nat) (p : Endpoint E) : TypedInitialData I (regEnc ⟨[(n, p)], [], [], 0⟩) :=
  ⟨.root, ⟨[(n, p)], [], [], 0⟩, (dec_iff _ ⟨.root, ⟨[(n, p)], [], [], 0⟩⟩).2 rfl, ⟨rfl, rfl⟩⟩

theorem user_wellFormed : (A.userProgram I Ty.user).WellFormed :=
  A.user_wellFormed (fun _ => rfl) (fun l => typeOf_single_enc ⟨.user, l⟩)

theorem root_wellFormed : (WR.program I Ty.root).WellFormed :=
  WR.wellFormed regGet_enc (fun x => typeOf_single_enc ⟨.root, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
    (fun _ _ _ _ _ ⟨_, _, _, k, _, _, hv⟩ => hv ▸ initOf_typed k)

theorem provider_wellFormed : (WP.program I Ty.prov).WellFormed :=
  WP.wellFormed provGet_enc (fun x => typeOf_single_enc ⟨.prov, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
    (fun _ _ _ _ _ ⟨_, n, p, hv⟩ => hv ▸ registryInit_typed n p)

theorem client_wellFormed : (programOf .cli).WellFormed where
  dec_enc _ := rfl
  typed k := typeOf_single_enc ⟨.cli, k⟩
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ (⟨_, _, p, rfl⟩ | ⟨_, _, p, rfl⟩ | ⟨_, _, p, rfl⟩) hs <;> simp at hs
  no_read := by
    rintro _ x o _ p u v (⟨_, _, q, rfl⟩ | ⟨_, _, q, rfl⟩ | ⟨_, _, q, rfl⟩) hs <;> simp at hs

theorem child_wellFormed : (programOf .child).WellFormed where
  dec_enc _ := rfl
  typed b := typeOf_single_enc ⟨.child, b⟩
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  spawns_typed := by
    rintro _ x o _ v e σ ⟨_, _, p, rfl⟩ hs
    simp at hs
  no_read := by
    rintro _ x o _ p u v ⟨_, _, q, rfl⟩ hs
    simp at hs

theorem wellFormed : ∀ τ, (programOf τ).WellFormed
  | .user => user_wellFormed
  | .root => root_wellFormed
  | .prov => provider_wellFormed
  | .cli => client_wellFormed
  | .child => child_wellFormed

/-- Program refinement for this instance: the five types are Typed Program Model types (executor type,
clauses 1–4). -/
theorem programs : I.WellFormed := StandardProgram.programs_of_wellFormed programOf instance_program_eq wellFormed

theorem keptFor_all : TypeKeptFor I (fun _ => True) :=
  StandardProgram.keptFor_of_wellFormed (fun τ _ => programOf τ) (fun τ _ => instance_program_eq τ) (fun τ _ => wellFormed τ)

/-! ## 1–12. As the provisioning run; the client's first commit is a step of this run's client -/

/-- The provisioning run's conformance of the User and of Root carries over: the programs are the same, and
    the two instances have the same `ℓ` (`reindex_translation`). -/
theorem user_program_of_instance {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (A.userProgram Provisioning.I Ty.user).Translation Λ lw) :
    (A.userProgram I Ty.user).Translation Λ lw := by
  rw [← StandardProgram.reindex_translation (P := A.userProgram Provisioning.I Ty.user) (I' := I) (τ' := Ty.user) rfl] at h
  exact h

theorem root_program_of_instance {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WR.program Provisioning.I Ty.root).Translation Λ lw) :
    (WR.program I Ty.root).Translation Λ lw := by
  rw [← StandardProgram.reindex_translation (P := WR.program Provisioning.I Ty.root) (I' := I) (τ' := Ty.root) rfl] at h
  exact h

theorem client_conforms_1 : cliP.Translation ΛC0 lwC1 :=
  ⟨(0 : Nat), by rw [ΛC0_data]; rfl, Or.inr ⟨[], ΛC0, (0 : Nat), [],
    [.compute (mk [.cli 0] + lk1s), .write e2n (mk [.cli 0]) lk1s], (1 : Nat),
    [.compute (mk [.cli 1])], .nil _ _, Or.inr (Or.inl ⟨rfl, rfl, e2n, rfl⟩), Or.inl ⟨rfl, by simp⟩,
    rfl, _, committable_C1.1⟩⟩

/-! ## 13. The client writes `prov(2)` through `g⁺` -/

def lwC2 : List (LocalStep E D) :=
  [.compute (mk [.cli 1] + pr2s), .write gp (mk [.cli 1]) pr2s, .compute (mk [.cli 2])]
def ΛC3 : LocalView E D := lrun ΛC2 lwC2
def tC2 : List (GlobalStep Nat E D) :=
  [.compute 3 (mk [.cli 1] + pr2s), .write gp (mk [.cli 1]) pr2s, .compute 3 (mk [.cli 2])]
def k6 : EMState Nat E D := ⟨applyPath k5.M tC2, k5.J ++ [⟨k5.η, creC, tC2, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creC (some ⟨3, 4, 1, ΛC3, 5⟩) }

theorem committable_C2 : LocalExecutionAtCount ℓ 0 ΛC2 lwC2 (some ΛC3) :=
  ⟨⟨by simp [lwC2], trivial, ⟨(by decide : ownerOf k5.M gp = some 3), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwC2] at h⟩

theorem client_conforms_2 : cliP.Translation ΛC2 lwC2 :=
  ⟨(1 : Nat), by rw [ΛC2_data]; rfl, Or.inr ⟨[], ΛC2, (1 : Nat), [],
    [.compute (mk [.cli 1] + pr2s), .write gp (mk [.cli 1]) pr2s], (2 : Nat),
    [.compute (mk [.cli 2])], .nil _ _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, gp, rfl⟩)), Or.inl ⟨rfl, by simp⟩,
    rfl, _, committable_C2.1⟩⟩

theorem realized_C2 : Execution ℓ k5.M 3 tC2 (applyPath k5.M tC2) :=
  ⟨by simp [tC2], ⟨⟨mk [.cli 1], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨mk [.cli 1], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creC 3 4 0 lwC2) s13 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tC2) (r := some ΛC3) rfl (by decide) committable_C2
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C2⟩ ⟨creC, realized_C2, by decide, rfl, rfl⟩ ⟨ΛC3, updR_id _, rfl⟩
    (by simp [tC2, PrescribedNames, allocatedName])

/-! ## 14–15. The provider provisions the registry `Q` with a non-empty initial table -/

def ΛP0 : LocalView E D := observe k6 2
def s14 : S :=
  { s13 with right := setAt s13.right creP (some ⟨2, 5, 0, ΛP0, 6⟩),
             issued := fun y => s13.issued y ∨ y = 5 }

theorem step14 : CEMStep ℓ M0 s13 (.acquire creP 2 5) s14 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide)
    (executable_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem arrived : ΛP0.incoming gn = pr2s := by decide

theorem ΛP0_data : ΛP0.data = provEnc [] := by decide

/-- `Q`'s channel `(5, 0, 4)`, the granted channel `(5, 0, 5)` and the handover channel
    `(5, 0, 7)`: canonical names of the provider's right `5`. -/
def e3 : E := .allocated 5 0 4
def f4 : E := .allocated 5 0 5
def f5 : E := .allocated 5 0 7
def e3p : Endpoint E := ⟨e3, .pos⟩
def e3n : Endpoint E := ⟨e3, .neg⟩
def f4p : Endpoint E := ⟨f4, .pos⟩
def f4n : Endpoint E := ⟨f4, .neg⟩
def f5p : Endpoint E := ⟨f5, .pos⟩
def f5n : Endpoint E := ⟨f5, .neg⟩

/-- `Q`'s initial state: the table `{7 ↦ f₄⁺}`, nothing reserved, no jobs. -/
def xQ0 : RegistryState Nat E Msg := ⟨[(7, f4p)], [], [], 0⟩
def vQ : D := regEnc xQ0
def xP1 : List (Msg × Option (Endpoint E)) := [(pr2, some gn)]
def okP : D := MessageMultiset.single (.ok pr2 [f5p])

/-- The one access grant: a dup across `e₁⁻`, the provider's endpoint to Root. -/
def gs : List (Endpoint E × E × Sign) := [(e1n, f4, .pos)]

def oP1 : List (LocalStep E D) := WP.provisioningSteps (provEnc xP1) (provEnc []) vQ e3 .pos gs f5 .pos gn pr2

def lwP1 : List (LocalStep E D) :=
  [.read gn 0 pr2s, .compute (provEnc xP1), .compute (provEnc xP1 + vQ), .spawn vQ e3 .pos,
    .duplicate e1n f4 .pos, .transfer f4p e3p, .duplicate e3p f5 .pos, .transfer f5p gn, .compute (provEnc [] + okP),
    .write gn (provEnc []) okP, .compute (provEnc [])]
def ΛP1 : LocalView E D := lrun ΛP0 lwP1
def tP1 : List (GlobalStep Nat E D) :=
  [.read gp 0 pr2s, .compute 2 (provEnc xP1), .compute 2 (provEnc xP1 + vQ), .spawn 2 4 vQ e3 .pos,
    .duplicate 2 1 e1n f4 .pos, .transfer f4p e3p 4, .duplicate 2 4 e3p f5 .pos, .transfer f5p gn 3,
    .compute 2 (provEnc [] + okP), .write gn (provEnc []) okP, .compute 2 (provEnc [])]
def k7 : EMState Nat E D := ⟨applyPath k6.M tP1, k6.J ++ [⟨k6.η, creP, tP1, none⟩], k6.η⟩
def s15 : S := { s14 with k := k7, right := setAt s14.right creP (some ⟨2, 5, 1, ΛP1, 6⟩) }

theorem committable_P1 : LocalExecutionAtCount ℓ 0 ΛP0 lwP1 (some ΛP1) := by
  refine ⟨⟨by simp [lwP1], ⟨(by decide : ownerOf k6.M gn = some 2), by decide⟩, trivial, trivial,
    ⟨⟨provEnc xP1, rfl⟩, ?_⟩,
    ⟨Or.inl (by decide : ownerOf k6.M e1n = some 2), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (Or.inr rfl))⟩,
    ⟨⟨Or.inl (Or.inl (Or.inr rfl)), Or.inl (by decide)⟩, ?_⟩,
    ⟨Or.inl (Or.inr rfl),
      Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl (by decide : ownerOf k6.M gn = some 2))),
        Or.inl (by decide)⟩)⟩, trivial,
    ⟨⟨Or.inl (Or.inl ⟨Or.inl (Or.inl (Or.inl (by decide : ownerOf k6.M gn = some 2))),
        Or.inl (by decide)⟩), Or.inl (by decide)⟩, rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwP1] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP0, observe] at h <;> revert h <;> decide

theorem ΛP0_get : provGet ΛP0.data = some [] := by rw [ΛP0_data]; exact provGet_enc []

/-- The provider's commit is a step of the provider witness: `prov(2)` read through `g⁻` and
    accepted, then provisioned with registry data `{7 ↦ f₄⁺}` (a self environment: `Self`), the access grant
    `(e₁⁻, f₄, +)`, the handover of `f₅⁺` over `g⁻` and the answer `ok [f₅⁺]`. -/
theorem provider_conforms_1 : (WP.program I Ty.prov).Translation ΛP0 lwP1 := by
  refine ⟨[], ΛP0_get, Or.inr ⟨lwP1.take 2, lrun ΛP0 (lwP1.take 2), xP1,
    [.channel gn pr2s], oP1, [], [.compute (provEnc [])], ?_,
    Or.inr (Or.inl ⟨pr2, gn, rfl, Or.inr (Or.inr ⟨vQ, e3, .pos, gs, f5, .pos,
      (by decide : ownerOf k6.M gn = some 2), ?_, ⟨rfl, 7, f4p, rfl⟩,
      Or.inr (Or.inl ⟨by decide, trivial⟩), rfl⟩)⟩),
    Or.inl ⟨rfl, by simp [oP1, GenericProvider.provisioningSteps, GenericProvider.handoverSteps, grantSteps, gs]⟩, rfl,
    _, committable_P1.1⟩⟩
  · refine StandardProgram.Intake.channel (P := WP.program I Ty.prov) (x1 := xP1) (.inl ⟨gn, pr2, rfl⟩)
      (.inl ⟨gn, pr2, rfl, Or.inr ⟨⟨2, rfl⟩, trivial, rfl⟩⟩) ?_
    exact .nil _ _
  · intro g hg
    rw [gs, List.mem_singleton] at hg
    subst hg
    exact (by decide : ownerOf k6.M e1n = some 2)

theorem realized_P1 : Execution ℓ k6.M 2 tP1 (applyPath k6.M tP1) :=
  ⟨by simp [tP1], ⟨⟨by decide, by decide, provEnc [], by decide⟩, by decide,
    ⟨provEnc [] + pr2s, by decide, trivial⟩, rfl,
    ⟨provEnc xP1, by decide, trivial⟩, rfl,
    ⟨provEnc xP1, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨provEnc xP1 + vQ, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨provEnc [], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creP 2 5 0 lwP1) s15 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP1) (r := some ΛP1) rfl (by decide) committable_P1
    ⟨⟨rfl, rfl, rfl, 4, e3, rfl, 1, f4, rfl, 4, rfl, 4, f5, rfl, 3, rfl, rfl, rfl, rfl,
      by rw [setAt_id_self, setAt_id_self, setAt_id_self]; rfl⟩, realized_P1⟩
    ⟨creP, realized_P1, by decide, rfl, rfl⟩ ⟨ΛP1, updR_id _, rfl⟩
    (by simp [tP1, PrescribedNames, allocatedName, e3, f4, f5])

/-- The registry `Q` (address `4`), created by the provider's record `7` at its step `4`. -/
def creQ : ExecutorIdentity Nat := .allocated 0 7 4

/-- A registry created at run time: `Q` is new, has the initial table `{7 ↦ f₄⁺}`, and owns
    the entry `f₄⁺`, whose peer `f₄⁻` Root owns; the client holds `f₅⁺`, the peer of `Q`'s
    handover end. -/
theorem registry_created :
    (identities M0 k7.J).executor 4 = some creQ ∧ k7.M.2.lookup 4 = some vQ ∧
      ownerOf k7.M f4p = some 4 ∧ ownerOf k7.M f4n = some 1 ∧
      ownerOf k7.M f5n = some 4 ∧ ownerOf k7.M f5p = some 3 ∧ ownerOf k7.M e3n = some 4 := by
  decide

/-! ## 16–18. The client reacquires and writes `lookup(7)` through `f₅⁺` -/

def s16 : S := { s15 with right := setAt s15.right creC none }

theorem step16 : CEMStep ℓ M0 s15 (.release creC 3 4) s16 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛC4 : LocalView E D := observe k7 3
def s17 : S :=
  { s16 with right := setAt s16.right creC (some ⟨3, 6, 0, ΛC4, 7⟩),
             issued := fun y => s16.issued y ∨ y = 6 }

theorem step17 : CEMStep ℓ M0 s16 (.acquire creC 3 6) s17 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide)
    (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro ((((((h | h) | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The provisioning answer, seen by the client: `ok [f₅⁺]` on `g⁺`, and it owns `f₅⁺`. -/
theorem answered : ΛC4.incoming gp = okP ∧ ΛC4.owned f5p :=
  ⟨by decide, (by decide : ownerOf k7.M f5p = some 3)⟩

theorem ΛC4_data : ΛC4.data = mk [.cli 2] := by decide

def lwC3 : List (LocalStep E D) :=
  [.compute (mk [.cli 2] + lk7s), .write f5p (mk [.cli 2]) lk7s, .compute (mk [.cli 3])]
def ΛC5 : LocalView E D := lrun ΛC4 lwC3
def tC3 : List (GlobalStep Nat E D) :=
  [.compute 3 (mk [.cli 2] + lk7s), .write f5p (mk [.cli 2]) lk7s, .compute 3 (mk [.cli 3])]
def k8 : EMState Nat E D := ⟨applyPath k7.M tC3, k7.J ++ [⟨k7.η, creC, tC3, none⟩], k7.η⟩
def s18 : S := { s17 with k := k8, right := setAt s17.right creC (some ⟨3, 6, 1, ΛC5, 7⟩) }

theorem committable_C3 : LocalExecutionAtCount ℓ 0 ΛC4 lwC3 (some ΛC5) :=
  ⟨⟨by simp [lwC3], trivial, ⟨(by decide : ownerOf k7.M f5p = some 3), rfl⟩, trivial, rfl⟩,
    fun h => by simp [lwC3] at h⟩

theorem client_conforms_3 : cliP.Translation ΛC4 lwC3 :=
  ⟨(2 : Nat), by rw [ΛC4_data]; rfl, Or.inr ⟨[], ΛC4, (2 : Nat), [],
    [.compute (mk [.cli 2] + lk7s), .write f5p (mk [.cli 2]) lk7s], (3 : Nat),
    [.compute (mk [.cli 3])], .nil _ _, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, f5p, rfl⟩)),
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_C3.1⟩⟩

theorem realized_C3 : Execution ℓ k7.M 3 tC3 (applyPath k7.M tC3) :=
  ⟨by simp [tC3], ⟨⟨mk [.cli 2], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide,
    ⟨mk [.cli 2], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step18 : CEMStep ℓ M0 s17 (.commit creC 3 6 0 lwC3) s18 :=
  CEMStep.commit (a := 3) (ρ := id) (t := tC3) (r := some ΛC5) rfl (by decide) committable_C3
    ⟨⟨rfl, rfl, rfl, rfl⟩, realized_C3⟩ ⟨creC, realized_C3, by decide, rfl, rfl⟩ ⟨ΛC5, updR_id _, rfl⟩
    (by simp [tC3, PrescribedNames, allocatedName])

/-! ## 19–20. `Q` answers `lookup(7)` by fresh binding across its initial entry -/

def ΛQ0 : LocalView E D := observe k8 4
def s19 : S :=
  { s18 with right := setAt s18.right creQ (some ⟨4, 7, 0, ΛQ0, 8⟩),
             issued := fun y => s18.issued y ∨ y = 7 }

theorem step19 : CEMStep ℓ M0 s18 (.acquire creQ 4 7) s19 :=
  .other (DEMStep.acquire (a := 4) rfl (by decide)
    (executable_of (cre := creQ) (by decide) (by decide) rfl)
    (by rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> cases h))
    (fun _ _ _ _ _ h => by cases h)

theorem ΛQ0_data : ΛQ0.data = vQ := by decide

/-- The channel `Q` binds: canonical name `(7, 0, 3)`. -/
def h1 : E := .allocated 7 0 3
def h1p : Endpoint E := ⟨h1, .pos⟩
def h1n : Endpoint E := ⟨h1, .neg⟩

def xQ1 : RegistryState Nat E Msg := xQ0.enqueue lk7 f5n
def xQ2 : RegistryState Nat E Msg := ⟨[(7, f4p)], [], [], 1⟩
def okQ1 : D := MessageMultiset.single (.ok lk7 [h1p])

def lwQ1 : List (LocalStep E D) :=
  [.read f5n 0 lk7s, .compute (regEnc xQ1), .duplicate f4p h1 .pos, .transfer h1p f5n,
    .compute (regEnc xQ2 + okQ1), .write f5n (regEnc xQ2) okQ1, .compute (regEnc xQ2)]
def ΛQ1 : LocalView E D := lrun ΛQ0 lwQ1
def tQ1 : List (GlobalStep Nat E D) :=
  [.read f5p 0 lk7s, .compute 4 (regEnc xQ1), .duplicate 4 1 f4p h1 .pos, .transfer h1p f5n 3,
    .compute 4 (regEnc xQ2 + okQ1), .write f5n (regEnc xQ2) okQ1, .compute 4 (regEnc xQ2)]
def k9 : EMState Nat E D := ⟨applyPath k8.M tQ1, k8.J ++ [⟨k8.η, creQ, tQ1, none⟩], k8.η⟩
def s20 : S := { s19 with k := k9, right := setAt s19.right creQ (some ⟨4, 7, 1, ΛQ1, 8⟩) }

theorem committable_Q1 : LocalExecutionAtCount ℓ 0 ΛQ0 lwQ1 (some ΛQ1) := by
  refine ⟨⟨by simp [lwQ1], ⟨(by decide : ownerOf k8.M f5n = some 4), by decide⟩, trivial,
    ⟨(by decide : ownerOf k8.M f4p = some 4), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k8.M f5n = some 4))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (by decide : ownerOf k8.M f5n = some 4)), Or.inl (by decide)⟩, rfl⟩,
    trivial, rfl⟩, fun h => by simp [lwQ1] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛQ0, observe] at h <;> revert h <;> decide

/-- `Q`'s commit is a step of the registry witness: `lookup(7)` read through `f₅⁻`, accepted
    (Lookup through any endpoint), and executed by fresh binding across the entry `f₄⁺` of its
    initial table. -/
theorem registry_Q_conforms_1 : (WR.program I Ty.root).Translation ΛQ0 lwQ1 := by
  refine ⟨xQ0, by rw [ΛQ0_data]; exact regGet_enc xQ0, Or.inr ⟨lwQ1.take 2,
    lrun ΛQ0 (lwQ1.take 2), xQ1, [.channel f5n lk7s],
    [.duplicate f4p h1 .pos, .transfer h1p f5n, .compute (regEnc xQ2 + okQ1), .write f5n (regEnc xQ2) okQ1],
    xQ2, [.compute (regEnc xQ2)], ?_,
    Or.inr ⟨lk7, f5n, 0, [], rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨7, f4p, h1, .pos, rfl, rfl, (by decide : ownerOf k8.M f4p = some 4),
        (by decide : ownerOf k8.M f5n = some 4), rfl, rfl⟩)))))⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_Q1.1⟩⟩
  refine StandardProgram.Intake.channel (P := WR.program I Ty.root) (x1 := xQ1) ⟨f5n, lk7, rfl⟩
    ⟨f5n, lk7, rfl, Or.inr ⟨Or.inl ⟨by decide, trivial⟩, rfl⟩⟩ ?_
  exact .nil _ _

theorem realized_Q1 : Execution ℓ k8.M 4 tQ1 (applyPath k8.M tQ1) :=
  ⟨by simp [tQ1], ⟨⟨by decide, by decide, vQ, by decide⟩, by decide,
    ⟨vQ + lk7s, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xQ1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc xQ2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step20 : CEMStep ℓ M0 s19 (.commit creQ 4 7 0 lwQ1) s20 :=
  CEMStep.commit (a := 4) (ρ := id) (t := tQ1) (r := some ΛQ1) rfl (by decide) committable_Q1
    ⟨⟨rfl, rfl, 1, h1, rfl, 3, rfl, rfl, rfl, rfl, (setAt_id_self h1).symm⟩, realized_Q1⟩
    ⟨creQ, realized_Q1, by decide, rfl, rfl⟩ ⟨ΛQ1, updR_id _, rfl⟩
    (by simp [tQ1, PrescribedNames, allocatedName, h1])

/-- The first answer: the client would hold `h₁⁺` and Root `h₁⁻`. -/
theorem bound_before_restore : ownerOf k9.M h1p = some 3 ∧ ownerOf k9.M h1n = some 1 := by decide

/-! ## 21. A restore before `Q`'s commit -/

/-- A restore to the journal prefix of length `8`: `Q`'s commit is lost, every right ends. -/
def k10 : EMState Nat E D := ⟨replay M0 (k9.J.take 8), k9.J.take 8, k9.η + 1⟩
def s21 : S := { k := k10, right := fun _ => none, issued := s20.issued, forgotten := fun f => s20.forgotten f ∧ f < 8 }

theorem step21 : CEMStep ℓ M0 s20 (.restore 8) s21 :=
  .other (DEMStep.restore ⟨by decide, rfl⟩ id) (fun _ _ _ _ _ h => by cases h)

/-- After the restore, `Q` exists with its initial table and still owns its entry; the
    client's `lookup(7)` is again unread on `f₅⁻`; the channel `h₁` does not exist; no right
    is held. -/
theorem restored :
    (identities M0 k10.J).executor 4 = some creQ ∧ k10.M.2.lookup 4 = some vQ ∧
      ownerOf k10.M f4p = some 4 ∧ (observe k10 4).incoming f5n = lk7s ∧ ownerOf k10.M h1p = none ∧
      ∀ cre, s21.right cre = none :=
  ⟨by decide, by decide, by decide, by decide, by decide, fun _ => rfl⟩

/-! ## 22–23. Another Worker acquires `Q` and answers `lookup(7)` again -/

def ΛQ2 : LocalView E D := observe k10 4
def s22 : S :=
  { s21 with right := setAt s21.right creQ (some ⟨9, 8, 0, ΛQ2, 8⟩),
             issued := fun y => s21.issued y ∨ y = 8 }

theorem step22 : CEMStep ℓ M0 s21 (.acquire creQ 9 8) s22 :=
  .other (DEMStep.acquire (a := 4) rfl (by decide)
    (executable_of (cre := creQ) (by decide) (by decide) rfl)
    (by rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h))
    (fun _ _ _ _ _ h => by cases h)

theorem ΛQ2_data : ΛQ2.data = vQ := by decide

/-- The channel `Q` binds under the new right: canonical name `(8, 0, 3)`. -/
def h2 : E := .allocated 8 0 3
def h2p : Endpoint E := ⟨h2, .pos⟩
def h2n : Endpoint E := ⟨h2, .neg⟩

def okQ2 : D := MessageMultiset.single (.ok lk7 [h2p])

def lwQ2 : List (LocalStep E D) :=
  [.read f5n 0 lk7s, .compute (regEnc xQ1), .duplicate f4p h2 .pos, .transfer h2p f5n,
    .compute (regEnc xQ2 + okQ2), .write f5n (regEnc xQ2) okQ2, .compute (regEnc xQ2)]
def ΛQ3 : LocalView E D := lrun ΛQ2 lwQ2
def tQ2 : List (GlobalStep Nat E D) :=
  [.read f5p 0 lk7s, .compute 4 (regEnc xQ1), .duplicate 4 1 f4p h2 .pos, .transfer h2p f5n 3,
    .compute 4 (regEnc xQ2 + okQ2), .write f5n (regEnc xQ2) okQ2, .compute 4 (regEnc xQ2)]
def k11 : EMState Nat E D := ⟨applyPath k10.M tQ2, k10.J ++ [⟨k10.η, creQ, tQ2, none⟩], k10.η⟩
def s23 : S := { s22 with k := k11, right := setAt s22.right creQ (some ⟨9, 8, 1, ΛQ3, 8⟩) }

theorem committable_Q2 : LocalExecutionAtCount ℓ 0 ΛQ2 lwQ2 (some ΛQ3) := by
  refine ⟨⟨by simp [lwQ2], ⟨(by decide : ownerOf k10.M f5n = some 4), by decide⟩, trivial,
    ⟨(by decide : ownerOf k10.M f4p = some 4), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (by decide : ownerOf k10.M f5n = some 4))⟩, trivial,
    ⟨⟨Or.inl (Or.inl (by decide : ownerOf k10.M f5n = some 4)), Or.inl (by decide)⟩, rfl⟩,
    trivial, rfl⟩, fun h => by simp [lwQ2] at h⟩
  rintro ⟨s, h⟩
  cases s <;> simp only [ΛQ2, observe] at h <;> revert h <;> decide

theorem registry_Q_conforms_2 : (WR.program I Ty.root).Translation ΛQ2 lwQ2 := by
  refine ⟨xQ0, by rw [ΛQ2_data]; exact regGet_enc xQ0, Or.inr ⟨lwQ2.take 2,
    lrun ΛQ2 (lwQ2.take 2), xQ1, [.channel f5n lk7s],
    [.duplicate f4p h2 .pos, .transfer h2p f5n, .compute (regEnc xQ2 + okQ2), .write f5n (regEnc xQ2) okQ2],
    xQ2, [.compute (regEnc xQ2)], ?_,
    Or.inr ⟨lk7, f5n, 0, [], rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨7, f4p, h2, .pos, rfl, rfl, (by decide : ownerOf k10.M f4p = some 4),
        (by decide : ownerOf k10.M f5n = some 4), rfl, rfl⟩)))))⟩,
    Or.inl ⟨rfl, by simp⟩, rfl, _, committable_Q2.1⟩⟩
  refine StandardProgram.Intake.channel (P := WR.program I Ty.root) (x1 := xQ1) ⟨f5n, lk7, rfl⟩
    ⟨f5n, lk7, rfl, Or.inr ⟨Or.inl ⟨by decide, trivial⟩, rfl⟩⟩ ?_
  exact .nil _ _

theorem realized_Q2 : Execution ℓ k10.M 4 tQ2 (applyPath k10.M tQ2) :=
  ⟨by simp [tQ2], ⟨⟨by decide, by decide, vQ, by decide⟩, by decide,
    ⟨vQ + lk7s, by decide, trivial⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨regEnc xQ1, by decide, trivial⟩, rfl,
    ⟨by decide, by decide⟩, by decide,
    ⟨regEnc xQ2, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step23 : CEMStep ℓ M0 s22 (.commit creQ 9 8 0 lwQ2) s23 :=
  CEMStep.commit (a := 4) (ρ := id) (t := tQ2) (r := some ΛQ3) rfl (by decide) committable_Q2
    ⟨⟨rfl, rfl, 1, h2, rfl, 3, rfl, rfl, rfl, rfl, (setAt_id_self h2).symm⟩, realized_Q2⟩
    ⟨creQ, realized_Q2, by decide, rfl, rfl⟩ ⟨ΛQ3, updR_id _, rfl⟩
    (by simp [tQ2, PrescribedNames, allocatedName, h2])

/-! ## 24. The client acquires and holds the endpoint `Q` bound -/

def ΛC6 : LocalView E D := observe k11 3
def s24 : S :=
  { s23 with right := setAt s23.right creC (some ⟨3, 9, 0, ΛC6, 9⟩),
             issued := fun y => s23.issued y ∨ y = 9 }

theorem step24 : CEMStep ℓ M0 s23 (.acquire creC 3 9) s24 :=
  .other (DEMStep.acquire (a := 3) rfl (by decide)
    (executable_of (cre := creC) (by decide) (by decide) rfl)
    (by rintro (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> cases h))
    (fun _ _ _ _ _ h => by cases h)

/-- Lookup through a registry created at run time, after the restore: the client holds `h₂⁺`
    with `Q`'s answer on `f₅⁺`, and Root, the entry's counterpart, holds `h₂⁻`. -/
theorem found : ΛC6.owned h2p ∧ ΛC6.incoming f5p = okQ2 ∧ ownerOf k11.M h2n = some 1 :=
  ⟨(by decide : ownerOf k11.M h2p = some 3), by decide, by decide⟩

/-! ## The run conforms: a typed Concrete Execution Model run (type stability), restore included -/

def Conforming (c : ExecutorIdentity Nat) : Prop := c = creU ∨ c = creR ∨ c = creP ∨ c = creC ∨ c = creQ

theorem initTypedIn_conforming : InitTypedIn I (fun _ => True) M0 Conforming := by
  intro a d hd hA
  rcases hA with h | h | h | h | h <;> cases h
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
theorem provider_instance_program {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WP.program I Ty.prov).Translation Λ lw) :
    I.program .prov Λ lw := by rw [instance_program_eq .prov]; exact h
theorem client_instance_program {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : cliP.Translation Λ lw) : I.program .cli Λ lw := h

theorem conforming_run : StateMachine.Steps ⟨ConformingStep⟩ s0 s24 :=
  .step (conformingStep_of_not_commit step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step2 rfl (τ := .user) (st := []) (by rw [ΛU0_data]; rfl) (user_instance_program (user_program_of_instance user_conforms_1))) <|
  .step (conformingStep_of_not_commit step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step4 rfl (τ := .root) (st := xR0) (by rw [ΛR0_data]; exact decM_enc ⟨.root, xR0⟩) (root_instance_program (root_program_of_instance root_conforms_1))) <|
  .step (conformingStep_of_commit step5 rfl (τ := .root) (st := xR3) (by rw [ΛR1_data]; exact decM_enc ⟨.root, xR3⟩) (root_instance_program (root_program_of_instance root_conforms_2))) <|
  .step (conformingStep_of_not_commit step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step7 rfl (τ := .cli) (st := (0 : Nat)) (by rw [ΛC0_data]; rfl) (client_instance_program client_conforms_1)) <|
  .step (conformingStep_of_not_commit step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step10 rfl (τ := .root) (st := xR4) (by rw [ΛR3_data]; exact decM_enc ⟨.root, xR4⟩) (root_instance_program (root_program_of_instance root_conforms_3))) <|
  .step (conformingStep_of_not_commit step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step13 rfl (τ := .cli) (st := (1 : Nat)) (by rw [ΛC2_data]; rfl) (client_instance_program client_conforms_2)) <|
  .step (conformingStep_of_not_commit step14 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step15 rfl (τ := .prov) (st := ([] : List (Msg × Option (Endpoint E)))) (by rw [ΛP0_data]; exact decM_enc ⟨.prov, []⟩) (provider_instance_program provider_conforms_1)) <|
  .step (conformingStep_of_not_commit step16 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step17 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step18 rfl (τ := .cli) (st := (2 : Nat)) (by rw [ΛC4_data]; rfl) (client_instance_program client_conforms_3)) <|
  .step (conformingStep_of_not_commit step19 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step20 rfl (τ := .root) (st := xQ0) (by rw [ΛQ0_data]; exact decM_enc ⟨.root, xQ0⟩) (root_instance_program registry_Q_conforms_1)) <|
  .step (conformingStep_of_not_commit step21 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_not_commit step22 (fun _ _ _ _ _ h => by cases h)) <|
  .step (conformingStep_of_commit step23 rfl (τ := .root) (st := xQ0) (by rw [ΛQ2_data]; exact decM_enc ⟨.root, xQ0⟩) (root_instance_program registry_Q_conforms_2)) <|
  .single (conformingStep_of_not_commit step24 (fun _ _ _ _ _ h => by cases h))

/-- Type stability on the run, after the restore: every executor of the conforming set holds data of the
    type of its initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k11.J).executor b = some c → Conforming c → k11.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k11.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 keptFor_all initTypedIn_conforming conforming_run

/-! ## The run as a Core run -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creU 0 0, s1⟩,
   ⟨s1, .commit creU 0 0 0 lwU1, s2⟩,
   ⟨s2, .acquire creR 1 1, s3⟩,
   ⟨s3, .commit creR 1 1 0 lwR1, s4⟩,
   ⟨s4, .commit creR 1 1 1 lwR2, s5⟩,
   ⟨s5, .acquire creC 3 2, s6⟩,
   ⟨s6, .commit creC 3 2 0 lwC1, s7⟩,
   ⟨s7, .release creR 1 1, s8⟩,
   ⟨s8, .acquire creR 1 3, s9⟩,
   ⟨s9, .commit creR 1 3 0 lwR3, s10⟩,
   ⟨s10, .release creC 3 2, s11⟩,
   ⟨s11, .acquire creC 3 4, s12⟩,
   ⟨s12, .commit creC 3 4 0 lwC2, s13⟩,
   ⟨s13, .acquire creP 2 5, s14⟩,
   ⟨s14, .commit creP 2 5 0 lwP1, s15⟩,
   ⟨s15, .release creC 3 4, s16⟩,
   ⟨s16, .acquire creC 3 6, s17⟩,
   ⟨s17, .commit creC 3 6 0 lwC3, s18⟩,
   ⟨s18, .acquire creQ 4 7, s19⟩,
   ⟨s19, .commit creQ 4 7 0 lwQ1, s20⟩,
   ⟨s20, .restore 8, s21⟩,
   ⟨s21, .acquire creQ 9 8, s22⟩,
   ⟨s22, .commit creQ 9 8 0 lwQ2, s23⟩,
   ⟨s23, .acquire creC 3 9, s24⟩]

theorem coreRun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8,
    rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15,
    rfl, step16, rfl, step17, rfl, step18, rfl, step19, rfl, step20, rfl, step21, rfl, step22,
    rfl, step23, rfl, step24, trivial⟩

theorem runHypotheses : RunHypotheses ℓ M0 tr := ⟨coreRun, valid_M0, payload_M0_empty⟩

/-! ## Creation data along a run with a restore -/

/-- Every state of a trace is its start or the target of one of its transitions. -/
theorem stateFrom_mem (s : S) : ∀ (tr : List (TraceStep Nat Nat Nat E D)) (t : Nat),
    stateFrom s tr t = s ∨ ∃ st ∈ tr, stateFrom s tr t = st.post
  | [], _ => .inl rfl
  | _ :: _, 0 => .inl rfl
  | st :: tr, t + 1 => by
    rcases stateFrom_mem st.post tr t with h | ⟨st', hm, h⟩
    · exact .inr ⟨st, List.mem_cons_self, h⟩
    · exact .inr ⟨st', List.mem_cons_of_mem _ hm, h⟩

theorem creData_eq_of_none {J : List (Record Nat E D)} {c : ExecutorIdentity Nat} {d v : D} (h : creationData M0 J c = none)
    (hd : creationData M0 J c = some d) : d = v := by rw [h] at hd; cases hd

theorem creData_eq_of_some {J : List (Record Nat E D)} {c : ExecutorIdentity Nat} {d v : D} (h : creationData M0 J c = some v)
    (hd : creationData M0 J c = some d) : d = v := Option.some.inj (hd.symm.trans h)

/-- Creation data of an executor created at run time, along the run: the restore keeps the
    creating record, so the data is the same wherever it is defined. -/
theorem creData_constant {c : ExecutorIdentity Nat} {v : D}
    (h : ∀ st ∈ tr, ∀ d, creationData M0 st.post.k.J c = some d → d = v) (hc : ∃ g i n, c = .allocated g i n)
    (t : Nat) (d : D) (hd : creationData M0 (stateAt M0 tr t).k.J c = some d) : d = v := by
  rcases stateFrom_mem (distributedInit M0) tr t with he | ⟨st, hm, he⟩
  · obtain ⟨g, i, n, rfl⟩ := hc
    change creationData M0 (stateFrom (distributedInit M0) tr t).k.J _ = some d at hd
    rw [he] at hd
    simp [distributedInit, init, creationData] at hd
  · change creationData M0 (stateFrom (distributedInit M0) tr t).k.J c = some d at hd
    rw [he] at hd
    exact h st hm d hd

theorem creData_P : ∀ st ∈ tr, ∀ d, creationData M0 st.post.k.J creP = some d → d = vP := by
  intro st hst d hd
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact creData_eq_of_none (by decide) hd | exact creData_eq_of_some (by decide) hd

theorem creData_Q : ∀ st ∈ tr, ∀ d, creationData M0 st.post.k.J creQ = some d → d = vQ := by
  intro st hst d hd
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact creData_eq_of_none (by decide) hd | exact creData_eq_of_some (by decide) hd

/-! ## The witnesses' contracts on the run, restore included (applications of the general
    theorems) -/

/-- The provider contract on the run: the provider satisfies contract P on its retained history at every
    prefix of the run, across the restore (`GenericProvider.satisfies_contract_throughout`). -/
theorem provider_satisfies_contract_throughout : SatisfiedThroughout (Provider.Contract π ρE provRole) creP tr := by
  refine WP.satisfies_contract_throughout (I := I) (τ := Ty.prov) coreRun valid_M0 ⟨fun _ _ => rfl, fun _ => rfl⟩
    (fun _ h => h.elim) provGet_enc ?_ ?_
  · intro t _ d hd
    rw [creData_constant creData_P ⟨0, 2, 6, rfl⟩ t d hd]
    rfl
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP0, 6⟩))
      exact provider_conforms_1

/-- The registry contract on the run: Root satisfies contract R at every prefix
(`GenericRegistry.satisfies_contract_throughout`). -/
theorem registry_satisfies_contract_throughout : SatisfiedThroughout (Registry.Contract regRole π ρE ℓ) creR tr := by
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
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s3.right creR = some ⟨1, 1, 0, ΛR0, 1⟩))
      exact root_program_of_instance root_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s4.right creR = some ⟨1, 1, 1, ΛR1, 1⟩))
      exact root_program_of_instance root_conforms_2
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s9.right creR = some ⟨1, 3, 0, ΛR3, 4⟩))
      exact root_program_of_instance root_conforms_3

/-- The registry contract on the run for the registry created at run time: `Q` satisfies contract R on its
    retained history at every prefix of the run, across the restore that drops its first
    commit (`GenericRegistry.satisfies_contract_throughout`, from its creation data `{7 ↦ f₄⁺}` with an
    empty queue). -/
theorem registry_Q_satisfies_contract_throughout : SatisfiedThroughout (Registry.Contract regRole π ρE ℓ) creQ tr := by
  refine WR.satisfies_contract_throughout (I := I) (τ := Ty.root) coreRun valid_M0 ⟨fun _ _ => rfl, fun _ => rfl⟩
    (fun _ h => h.elim) regGet_enc interpretsState ?_ ?_
  · intro t _ d hd
    rw [creData_constant creData_Q ⟨0, 7, 4, rfl⟩ t d hd]
    exact ⟨xQ0, regGet_enc xQ0, rfl⟩
  · refine satisfiedThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s19.right creQ = some ⟨4, 7, 0, ΛQ0, 8⟩))
      exact registry_Q_conforms_1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s22.right creQ = some ⟨9, 8, 0, ΛQ2, 8⟩))
      exact registry_Q_conforms_2

/-! ## Canonical names -/

theorem canonicalNames_P : CanonicalNamesFor creP tr := by
  intro st hst w x n lw hl r hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP0, 6⟩))
    simp [CanonicalNames, localAllocatedName, lwP1, e3, f4, f5]

theorem canonicalNames_Q : CanonicalNamesFor creQ tr := by
  intro st hst w x n lw hl r hr
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s19.right creQ = some ⟨4, 7, 0, ΛQ0, 8⟩))
    simp [CanonicalNames, localAllocatedName, lwQ1, h1]
  · cases hl
    obtain rfl := Option.some.inj (hr.symm.trans (rfl : s22.right creQ = some ⟨9, 8, 0, ΛQ2, 8⟩))
    simp [CanonicalNames, localAllocatedName, lwQ2, h2]

/-! ## Provisioned child/V-2: the registry child's exact initial capabilities -/

theorem lwP1_spawn_shape {i : Nat} {v : D} {e : E} {σ : Sign}
    (h : lwP1[i]? = some (LocalStep.spawn v e σ)) : e = e3 ∧ σ = .pos := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp [lwP1] at h
  exact ⟨h.2.1.symm, h.2.2.symm⟩

theorem lwP1_transfer_shape {j : Nat} {p q : Endpoint E} (h : lwP1[j]? = some (LocalStep.transfer p q)) :
    (p = f4p ∧ q = e3p) ∨ (p = f5p ∧ q = gn) := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    simp [lwP1] at h
  · exact .inl ⟨h.1.symm, h.2.symm⟩
  · exact .inr ⟨h.1.symm, h.2.symm⟩

/-- The provisioning commit's effect (the provider contract), from the witness's `provisioning_effect`. -/
theorem provisioning_effect_P : Provider.ProvisioningResult (ProvisioningEnvironment ρE) provRole pr2 (some gn) [f5p]
    ΛP0 lwP1 ((2 + 1) :: ((accessGrants (2 + 2) gs).flatMap (fun a => [a.dupIndex, a.transferIndex]) ++
      [2 + 2 + 2 * gs.length, 2 + 2 + 2 * gs.length + 1])) :=
  GenericProvider.provisioning_effect (W := WP) (wi := lwP1.take 2) (Λk := lrun ΛP0 (lwP1.take 2))
    (xk := xP1) (x' := []) (v := vQ) (e := e3) (σ := .pos) (gs := gs) (f := f5) (τ' := .pos)
    (ρ := gn) (m := pr2) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨rfl, 7, f4p, rfl⟩ (Or.inr (Or.inl ⟨by decide, trivial⟩))

/-- Provisioned child/V-2 for a registry child, exactly: right after the provisioning commit, `Q` is new,
    its data `{7 ↦ f₄⁺}` was allowed by `Prov` and is a typed initial state, and it owns
    exactly `e₃⁻`, the granted end `f₄⁺` and the handover end `f₅⁻`
    (`provisioning_correctness`). -/
theorem registry_child_exact :
    TypedInitialData I vQ ∧ ∀ r, ownerOf k7.M r = some 4 ↔ r = e3n ∨ r = f4p ∨ r = f5n := by
  obtain ⟨i, q, v, acc, hand, heff⟩ := provisioning_effect_P
  obtain ⟨-, hty, b, hq, -, hv, hall⟩ := provisioning_correctness I (fun _ => True) M0
    (ProvisioningEnvironment ρE) provRole tr creP 14 ΛP0 lwP1 pr2 (some gn) [f5p] _ i q v acc hand
    runHypotheses canonicalNames_P ⟨_, 2, 5, 0, _, rfl, rfl, rfl, rfl⟩ heff
    (fun τ _ Λ w v e σ hb hs => programs.childrenTyped τ Λ w v e σ hb hs)
    (fun r hr => by
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP0, 6⟩))
      exact ⟨.prov, [], by rw [ΛP0_data]; exact decM_enc ⟨.prov, []⟩, trivial, provider_instance_program provider_conforms_1⟩)
  obtain ⟨hq1, hq2⟩ := lwP1_spawn_shape heff.1
  obtain ⟨qc, qs⟩ := q
  cases hq1; cases hq2
  have hs15 : (stateAt M0 tr (14 + 1)).k = k7 := rfl
  rw [hs15] at hq hall hv
  have hb : b = 4 := Option.some.inj (hq.symm.trans (by decide : ownerOf k7.M e3n = some 4))
  subst hb
  have hvQ : v = vQ := Option.some.inj (hv.symm.trans (by decide : k7.M.2.lookup 4 = some vQ))
  subst hvQ
  refine ⟨hty, fun r => ⟨fun h => ?_, ?_⟩⟩
  · rcases (hall r).1 h with h | ⟨a, ha, h⟩ | ⟨hd, hh, h⟩
    · exact .inl h
    · rcases lwP1_transfer_shape (heff.2.2.1 a ha).2 with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact .inr (.inl (h.trans h1))
      · cases h2
    · subst hh
      have hx := heff.2.2.2.1.2.1
      rcases lwP1_transfer_shape hx with ⟨-, h2⟩ | ⟨h1, -⟩
      · cases h2
      · obtain ⟨hf, hσ⟩ := hd
        simp only [Provider.Handover.requesterEnd, f5p, Endpoint.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact .inr (.inr h)
  · rintro (rfl | rfl | rfl) <;> decide

/-! ## Registry ownership consistency for the registry created at run time -/

/-- Every endpoint designated by `Q`'s data is owned by `Q`: the statement registry ownership consistency
concludes. -/
def QOwns (s : S) : Prop :=
  ∀ b d, (identities M0 s.k.J).executor b = some creQ → s.k.M.2.lookup b = some d →
    ∀ p, Registry.Designates regRole d p → ownerOf s.k.M p = some b

/-- `Q`'s initial data designates exactly its entry `f₄⁺` (nothing is reserved). -/
theorem designates_vQ {p : Endpoint E} (h : Registry.Designates regRole vQ p) : p = f4p := by
  rcases h with ⟨n, hn⟩ | ⟨x, hx, hp⟩
  · change (regGet vQ).bind (fun x => entryOf n x.D) = some p at hn
    rw [show regGet vQ = some xQ0 from regGet_enc xQ0] at hn
    simp only [Option.bind_some, xQ0, entryOf] at hn
    split at hn
    · exact (Option.some.inj hn).symm
    · cases hn
  · rw [show regGet vQ = some xQ0 from regGet_enc xQ0] at hx
    cases hx
    simp [xQ0] at hp

/-- The provider's record that creates `Q`. -/
def recP : Record Nat E D := ⟨k6.η, creP, tP1, none⟩

theorem qOwns_absent {s : S} (hJ : s.k.J[7 - 1]? = none) : QOwns s := by
  intro b d hb
  obtain ⟨j, hj, -⟩ := identities_executor_allocated hb
  rw [hJ] at hj
  cases hj

theorem qOwns_present {s : S} (hJ : s.k.J[7 - 1]? = some recP) (hd : s.k.M.2.lookup 4 = some vQ)
    (ho : ownerOf s.k.M f4p = some 4) : QOwns s := by
  intro b d hb hbd p hp
  obtain ⟨j, hj, -, a, v, e, σ, hs⟩ := identities_executor_allocated hb
  rw [hJ] at hj
  cases hj
  have hb4 : b = 4 := by
    simp only [recP, tP1] at hs
    cases hs
    rfl
  subst hb4
  rw [hd] at hbd
  cases hbd
  rw [designates_vQ hp]
  exact ho

/-- Registry ownership consistency's hypothesis on initial data, where `Q`'s retained history is empty:
    before `Q` exists it is void; from its creation to its first commit, and again from the restore that
    drops that commit to its next one, `Q` holds its initial table and owns its entry. -/
theorem Q_initial_owned : ∀ j ≤ tr.length,
    (retainedHistory creQ (tr.take j) : List (CommittedExecution E D)) = [] →
      QOwns (stateAt M0 tr j) := by
  intro j hj
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals first
    | exact fun _ => qOwns_absent rfl
    | exact fun _ => qOwns_present rfl (by decide) (by decide)
    | exact fun h => absurd (congrArg List.length h) (by decide)
    | (simp [tr] at hj)

/-- Registry ownership consistency for a registry created at run time (`registration_consistency`), across
    the restore: at every point of the run, every endpoint designated by `Q`'s data is owned by `Q`. -/
theorem registration_consistency_Q : ∀ j ≤ tr.length, QOwns (stateAt M0 tr j) :=
  registration_consistency ℓ M0 regRole tr creQ runHypotheses canonicalNames_Q
    (fun j hj => (registry_Q_satisfies_contract_throughout j hj).1) Q_initial_owned

/-! ## Discovery by lookup through the registry created at run time -/

theorem noOtherMove_Q2 : NoOtherMove lwQ2 [2, 3] [f4n, f5p, h2p, h2n] := by
  intro j t ht hj r _ hm
  rcases j with _ | _ | _ | _ | _ | _ | _ | j
  all_goals simp [lwQ2] at ht
  all_goals first | (subst ht; exact hm) | exact absurd (by simp) hj

/-- Discovery by lookup for the lookup `Q` executes after the restore (`discovery_correctness`): the client,
    which owns `f₅⁺` at the commit, holds `h₂⁺` after it, and Root, which owns `f₄⁻` (the
    peer of `Q`'s initial entry), holds `h₂⁻`; `h₂` is new. -/
theorem discovered_Q :
    OwnerIs M0 (stateAt M0 tr 23) creC h2p ∧ OwnerIs M0 (stateAt M0 tr 23) creR h2n ∧
      h2 ∉ (stateAt M0 tr 22).k.M.1.L :=
  discovery_correctness ℓ M0 regRole tr creQ 22 ΛQ2 lwQ2 lk7 f5n h2p [2, 3] 7 2 3 f4p h2 .pos
    creC creR runHypotheses canonicalNames_Q ⟨_, 9, 8, 0, _, rfl, rfl, rfl, rfl⟩ rfl
    ⟨7, rfl, 2, 3, f4p, h2, .pos, rfl, Or.inl (by rw [ΛQ2_data]; decide), rfl, rfl,
      fun x => by simp⟩
    rfl rfl (by simp) (by simp) noOtherMove_Q2
    ⟨3, (by decide : (identities M0 k10.J).executor 3 = some creC), (by decide : ownerOf k10.M f5p = some 3)⟩
    ⟨1, (by decide : (identities M0 k10.J).executor 1 = some creR), (by decide : ownerOf k10.M f4n = some 1)⟩

end Entelia.Core.Runs.RuntimeRegistry
