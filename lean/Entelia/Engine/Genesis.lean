/-
  Entelia Engine — a valid genesis for the Engine's Kernel instance (E-T1, K-A1)
  Source: `spec/engine.md` E2.2, E8.2; `spec/kernel.md` K4.1.

  For any specification identifiers with two distinct values `s₀ ≠ s₁` and any authority `α`,
  one parameter choice satisfies K-A1: every specification admits every step and only the
  roles differ (`s₀` is the boundary issuer, `s₁` is Root); policy permits everything; genesis
  is `ω` at occurrence `(0, 0)` and `ρ` at `(0, 1)`, linked by the boundary channel `(0, 0)`
  with empty payloads. The proof follows the Kernel's concrete model (`Kernel.Model`), with the
  Engine's fixed encoding and registry.
-/

import Entelia.Engine.Obligations

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Genesis

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth : Type} [DecidableEq Sid] [DecidableEq Auth]
variable (s₀ s₁ : Sid) (α : Auth)

abbrev Env (Sid Auth : Type) := Envelope Sid Auth (Bag Sid Auth)

/-- `s₀` is the boundary issuer, `s₁` is Root and a provider. -/
def roleOf (s : Sid) (r : Role) : Prop :=
  if s = s₀ then r = .issuer else if s = s₁ then r = .provider ∨ r = .root else False

/-- Every specification admits every step; only the roles differ. -/
def spec (s : Sid) : Spec Id Sid Auth Nat (Bag Sid Auth) where
  B _ := True
  I _ := True
  step _ _ _ _ _ := True
  roles := roleOf s₀ s₁ s

def dω : Env Sid Auth := ⟨s₀, α, .omega, 0⟩
def dρ : Env Sid Auth := ⟨s₁, α, .rho, 0⟩

def g0 : SharedState Id Id (Bag Sid Auth) :=
  SharedState.addChannel
    { L := ∅,
      o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp),
      h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp) } (0, 0) (0, 0) (0, 1)

def M0 : RawState4 Id Id (Bag Sid Auth) :=
  (g0, (FinMap.single (0, 0) (enc (dω s₀ α))).insert (0, 1) (enc (dρ s₁ α)))

/-- The parameters. -/
def KP : KParams Sid Auth where
  ℓ _ _ := True
  spec := spec s₀ s₁
  permits _ _ := True
  accepts _ _ := True
  revokeOK _ _ _ := False
  recoveryAuthorized _ _ := True
  M0 := M0 s₀ s₁ α
  boundary := (0, 0)
  grants0 := [(α, .omega), (α, .rho)]
  trusted0 := [.omega]

theorem mem_L0 (e : Id) : e ∈ (M0 s₀ s₁ α).1.L ↔ e = (0, 0) := by
  simp [M0, g0, SharedState.addChannel]

theorem lookup_M0 (x : Id) :
    (M0 s₀ s₁ α).2.lookup x =
      if x = (0, 1) then some (enc (dρ s₁ α)) else if x = (0, 0) then some (enc (dω s₀ α)) else none := by
  simp [M0]

theorem envAt_M0 {a : Id} {d : Env Sid Auth} :
    EnvAt (KP s₀ s₁ α).model (M0 s₀ s₁ α) a d ↔ (a = (0, 0) ∧ d = dω s₀ α) ∨ (a = (0, 1) ∧ d = dρ s₁ α) := by
  unfold EnvAt
  rw [lookup_M0]
  split
  · next h1 =>
    subst h1
    constructor
    · intro h; exact Or.inr ⟨rfl, (enc_injective (Option.some.inj h)).symm⟩
    · rintro (⟨h, _⟩ | ⟨_, rfl⟩)
      · exact absurd h (by decide)
      · rfl
  · next h1 =>
    split
    · next h0 =>
      subst h0
      constructor
      · intro h; exact Or.inl ⟨rfl, (enc_injective (Option.some.inj h)).symm⟩
      · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
        · rfl
        · exact absurd h (by decide)
    · next h0 => simp [h1, h0]

theorem mem_dom_M0 (x : Id) : x ∈ (M0 s₀ s₁ α).2.dom ↔ x = (0, 0) ∨ x = (0, 1) := by
  rw [FinMap.mem_dom, lookup_M0]
  by_cases h1 : x = (0, 1)
  · subst h1; simp
  · by_cases h0 : x = (0, 0)
    · subst h0; simp
    · simp [h1, h0]

variable {s₀ s₁} (hs : s₀ ≠ s₁)
include hs

theorem genesisOK : GenesisOK (KP s₀ s₁ α).model := by
  refine ⟨(0, 0), (0, 1), dω s₀ α, dρ s₁ α, .pos, by decide, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, List.mem_singleton.mpr rfl⟩
  · exact mem_dom_M0 s₀ s₁ α
  · exact mem_L0 s₀ s₁ α
  · exact ⟨(mem_L0 s₀ s₁ α _).mpr rfl, rfl⟩
  · exact ⟨(mem_L0 s₀ s₁ α _).mpr rfl, rfl⟩
  · exact ⟨(mem_L0 s₀ s₁ α _).mpr rfl, rfl⟩
  · exact ⟨(mem_L0 s₀ s₁ α _).mpr rfl, rfl⟩
  · simp [KP, KParams.model, spec, roleOf, dω]
  · simp [KP, KParams.model, spec, roleOf, dω]
  · simp [KP, KParams.model, spec, roleOf, dρ, Ne.symm hs]
  · simp [KP, KParams.model, spec, roleOf, dρ, Ne.symm hs]
  · simp [KP, KParams.model, spec, roleOf, dρ, Ne.symm hs]
  · intro n; simp [KP, KParams.model, registry, dρ]

theorem valid_init : Valid (KP s₀ s₁ α).model (KP s₀ s₁ α).model.init := by
  have hdom := mem_dom_M0 s₀ s₁ α
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨e, σ⟩, he⟩
    have he0 : e = (0, 0) := (mem_L0 s₀ s₁ α e).mp he
    subst he0
    cases σ
    · exact (hdom _).mpr (Or.inl rfl)
    · exact (hdom _).mpr (Or.inr rfl)
  · intro a ha
    rcases (hdom a).mp ha with rfl | rfl
    · exact ⟨dω s₀ α, rfl, trivial⟩
    · exact ⟨dρ s₁ α, rfl, trivial⟩
  · refine ⟨?_, ?_⟩
    · intro a a' d d' h h' hc
      rcases (envAt_M0 s₀ s₁ α).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases (envAt_M0 s₀ s₁ α).mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | rfl | exact absurd hc (by simp only [dω, dρ]; decide)
    · intro a d h
      rcases (envAt_M0 s₀ s₁ α).mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · refine ⟨?_, rfl, ?_⟩
    · intro i rec h; simp [KernelModel.init] at h
    · intro rec h; simp [KernelModel.init] at h
  · refine ⟨⟨(0, 0), (0, 1), ⟨dω s₀ α, rfl, rfl⟩, ⟨dρ s₁ α, rfl, rfl⟩, .pos,
      ⟨(mem_L0 s₀ s₁ α _).mpr rfl, rfl⟩, ⟨(mem_L0 s₀ s₁ α _).mpr rfl, rfl⟩⟩, ?_⟩
    intro a d h hr
    rcases (envAt_M0 s₀ s₁ α).mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp [KP, KParams.model, spec, roleOf, dω] at hr
    · rfl
  · intro a d h hω hρ
    rcases (envAt_M0 s₀ s₁ α).mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd rfl hω
    · exact absurd rfl hρ
  · intro ρ d h _ n cre reg hn
    rcases (envAt_M0 s₀ s₁ α).mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [KP, KParams.model, registry, dω, dρ] at hn
  · refine ⟨?_, ?_⟩
    · intro a d h
      rcases (envAt_M0 s₀ s₁ α).mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inl ⟨0, 0, rfl, rfl⟩
      · exact Or.inl ⟨1, 1, rfl, rfl⟩
    · rintro g c₁ c₂ ⟨i, rec, rq, b0, h, -⟩; simp [KernelModel.init] at h
  · intro rq i j reci recj h; simp [KernelModel.init] at h
  · refine ⟨?_, ?_, ?_⟩
    · rintro r e ⟨i, rec, h, -⟩; simp [KernelModel.init] at h
    · rintro r r' e ⟨i, rec, h, -⟩; simp [KernelModel.init] at h
    · rintro r ⟨i, rec, h, -⟩; simp [KernelModel.init] at h

/-- K-A1 for this parameter choice. -/
theorem k_A1 : K_A1 (KP s₀ s₁ α).model :=
  ⟨enc_injective, genesisOK α hs, valid_init α hs⟩

omit hs in
/-- E-T1 (model). -/
theorem e_T1_model : E_T1_model Sid Auth := by
  rintro ⟨s₀, s₁, hs⟩ ⟨α⟩
  exact ⟨KP s₀ s₁ α, k_A1 α hs⟩

end Entelia.Engine.Genesis
