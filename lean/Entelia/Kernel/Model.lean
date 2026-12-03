/-
  Entelia Kernel — a concrete Kernel model (K-A1)
  Source: `spec/kernel.md` K4.1 (genesis), K8.2 (K-A1).

  One concrete model, used to show the Kernel's definitions can be satisfied:
  - occurrences and channel names are `Nat`; registry names are `Nat`;
  - payloads are `Data = ℕ → ℕ` with pointwise addition. A value is a vector of counters;
    an envelope or a protocol message is laid out in fixed slots, so the encoding is
    injective and every value stays small;
  - four specifications: the boundary peer `ω`, Root `ρ`, a server and a client. Their
    relations admit every step: the model tests the Kernel's own premises, not application
    logic;
  - policy: the operator grant permits everything, a member grant permits requesting,
    operating, moving and binding; every specification accepts moves and binds;
  - genesis: `ω` (occurrence 0) and `ρ` (occurrence 1) linked by the boundary channel 0.

  Proved here: K-A1 (`k_A1`) and, from the general theorems, K-B1–K-B4 (`k_B1_model` …
  `k_B4_model`), K-C3 (`k_C3_model`) and safety (`safety_model`). The concrete run of K-B5 is in `Run.lean`.
-/

import Entelia.Kernel.Preserve

namespace Entelia.Kernel.Model

open Entelia.Foundation Entelia.Kernel

/-! ## Payloads -/

/-- Payloads: counters indexed by `ℕ`, added pointwise. -/
abbrev Data := Nat → Nat

instance : CommMonoid Data where
  zero := fun _ => 0
  add f g := fun i => f i + g i
  add_zero _ := rfl
  zero_add f := funext fun i => Nat.zero_add (f i)
  add_comm f g := funext fun i => Nat.add_comm (f i) (g i)
  add_assoc f g h := funext fun i => Nat.add_assoc (f i) (g i) (h i)

@[simp] theorem Data.add_apply (f g : Data) (i : Nat) : (f + g) i = f i + g i := rfl
@[simp] theorem Data.zero_apply (i : Nat) : (0 : Data) i = 0 := rfl

/-- The values `xs` in slots `0, 1, …`, then `rest` shifted past them. -/
def layout : List Nat → Data → Data
  | [], rest => rest
  | x :: xs, rest => fun i => match i with
    | 0 => x
    | i + 1 => layout xs rest i

/-! ## Specifications, authority, names -/

inductive SpecId where
  | boundary | root | server | client
  deriving DecidableEq, Repr

inductive AuthV where
  | operator | member
  deriving DecidableEq, Repr

def SpecId.code : SpecId → Nat
  | .boundary => 0 | .root => 1 | .server => 2 | .client => 3

def AuthV.code : AuthV → Nat
  | .operator => 0 | .member => 1

def tagCode : Tag → Nat
  | .creation => 0 | .registration => 1 | .request => 2 | .issuance => 3
  | .control => 4 | .service => 5 | .bind => 6 | .chan => 7

/-- Four slots for a creation reference. -/
def creSlots : CreRef → List Nat
  | .genesis j => [0, j, 0, 0]
  | .event r => [1, r.gen, r.idx, tagCode r.tag]

abbrev Env := Envelope SpecId AuthV Data

/-- K1.1: the envelope in slots 0–5, the specification state from slot 6 on. -/
def enc (d : Env) : Data :=
  layout ([d.s.code, d.α.code] ++ creSlots d.cre) d.b

/-- A protocol message: kind and two reference fields. -/
def msg (kind x y : Nat) : Data := layout [kind, x, y] 0

def roleOf : SpecId → Role → Prop
  | .boundary, r => r = .issuer
  | .root, r => r = .provider ∨ r = .root
  | _, _ => False

/-- Every specification admits every step; only the roles differ. -/
def spec (s : SpecId) : Spec Nat SpecId AuthV Nat Data where
  B _ := True
  I _ := True
  step _ _ _ _ _ := True
  roles := roleOf s

/-- Registry entry of name `n` in Root's state: five slots from `5 n` (flag, creation
    generation and index, registration generation and index). -/
def registry (b : Data) (n : Nat) : Option (CreRef × EventRef) :=
  if b (5 * n) = 0 then none
  else some (.event ⟨b (5 * n + 1), b (5 * n + 2), .creation⟩,
             ⟨b (5 * n + 3), b (5 * n + 4), .registration⟩)

/-- Root's state holding exactly one entry, `n ↦ (cre, reg)`. -/
def regOne (n : Nat) (cre reg : EventRef) : Data := fun i =>
  if i = 5 * n then 1
  else if i = 5 * n + 1 then cre.gen
  else if i = 5 * n + 2 then cre.idx
  else if i = 5 * n + 3 then reg.gen
  else if i = 5 * n + 4 then reg.idx
  else 0

def permits : AuthV → Action SpecId Nat → Prop
  | .operator, _ => True
  | .member, .request _ | .member, .operate | .member, .move | .member, .bind _ _ => True
  | .member, _ => False

/-! ## Genesis (K4.1) -/

def dω : Env := ⟨.boundary, .operator, .omega, 0⟩
def dρ : Env := ⟨.root, .operator, .rho, 0⟩

/-- `L = {0}`: the boundary channel, `ω` at `0⁺`, `ρ` at `0⁻`, empty payloads. -/
def g0 : SharedState Nat Nat Data :=
  SharedState.addChannel
    { L := ∅,
      o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp),
      h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp) } 0 0 1

def M0 : RawState4 Nat Nat Data :=
  (g0, (FinMap.single 0 (enc dω)).insert 1 (enc dρ))

/-- The concrete model. -/
def K : KernelModel Nat Nat Data SpecId AuthV Nat where
  ℓ _ _ := True
  enc := enc
  subst _ x := x
  msgSuccess rq _ _ := msg 2 rq.gen rq.idx
  msgReject rq _ := msg 3 rq.gen rq.idx
  msgBound _ b _ := msg 4 b.gen b.idx
  msgRequest rq _ := msg 1 rq.gen rq.idx
  spec := spec
  registry := registry
  permits := permits
  accepts _ _ := True
  revokeOK _ _ _ := False
  recoveryAuthorized _ _ := True
  M0 := M0
  boundary := 0
  grants0 := [(.operator, .omega), (.operator, .rho)]
  trusted0 := [.omega]

/-! ## Contracts -/

theorem layout_cons_zero (x : Nat) (xs : List Nat) (rest : Data) :
    layout (x :: xs) rest 0 = x := rfl

theorem layout_cons_succ (x : Nat) (xs : List Nat) (rest : Data) (i : Nat) :
    layout (x :: xs) rest (i + 1) = layout xs rest i := rfl

theorem SpecId.code_injective : Function.Injective SpecId.code := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [SpecId.code] at h)

theorem AuthV.code_injective : Function.Injective AuthV.code := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [AuthV.code] at h)

theorem tagCode_injective : Function.Injective tagCode := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [tagCode] at h)

/-- K-A1 contract: the envelope encoding is injective. -/
theorem enc_injective : Function.Injective enc := by
  rintro ⟨s, α, cre, b⟩ ⟨s', α', cre', b'⟩ h
  have slot := fun i => congrFun h i
  have hs : s = s' := SpecId.code_injective (slot 0)
  have hα : α = α' := AuthV.code_injective (slot 1)
  have hb : b = b' := by
    funext i
    have := slot (i + 6)
    cases cre <;> cases cre' <;> exact this
  have hcre : cre = cre' := by
    have h2 := slot 2; have h3 := slot 3; have h4 := slot 4; have h5 := slot 5
    cases cre with
    | genesis j =>
      cases cre' with
      | genesis j' => simp only [enc, creSlots] at h3; exact congrArg _ h3
      | event r' => simp [enc, creSlots, layout] at h2
    | event r =>
      cases cre' with
      | genesis j' => simp [enc, creSlots, layout] at h2
      | event r' =>
        obtain ⟨g, i, τ⟩ := r; obtain ⟨g', i', τ'⟩ := r'
        simp only [enc, creSlots] at h3 h4 h5
        change g = g' at h3; change i = i' at h4; change tagCode τ = tagCode τ' at h5
        rw [h3, h4, tagCode_injective h5]
  subst hs hα hb hcre; rfl

/-! ## Genesis facts -/

theorem mem_L0 (e : Nat) : e ∈ M0.1.L ↔ e = 0 := by
  simp [M0, g0, SharedState.addChannel]

theorem lookup_M0 (x : Nat) :
    M0.2.lookup x = if x = 1 then some (enc dρ) else if x = 0 then some (enc dω) else none := by
  simp [M0]

theorem envAt_M0 {a : Nat} {d : Env} :
    EnvAt K M0 a d ↔ (a = 0 ∧ d = dω) ∨ (a = 1 ∧ d = dρ) := by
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

theorem mem_dom_M0 (x : Nat) : x ∈ M0.2.dom ↔ x = 0 ∨ x = 1 := by
  rw [FinMap.mem_dom, lookup_M0]
  by_cases h1 : x = 1
  · subst h1; decide
  · by_cases h0 : x = 0
    · subst h0; decide
    · simp [h1, h0]

/-! ## K-A1 -/

theorem genesisOK : GenesisOK K := by
  refine ⟨0, 1, dω, dρ, .pos, by decide, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, by simp [K, spec, roleOf, dω], Or.inl rfl, Or.inr rfl, by simp [K, spec, roleOf, dρ],
    by intro n; simp [K, registry, dρ], List.mem_singleton.mpr rfl⟩
  · exact mem_dom_M0
  · exact mem_L0
  · exact ⟨(mem_L0 0).mpr rfl, rfl⟩
  · exact ⟨(mem_L0 0).mpr rfl, rfl⟩
  · exact ⟨(mem_L0 0).mpr rfl, rfl⟩
  · exact ⟨(mem_L0 0).mpr rfl, rfl⟩

theorem valid_init : Valid K K.init := by
  have hdom := mem_dom_M0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Valid4: every owner is live
    rintro ⟨⟨e, σ⟩, he⟩
    have he0 : e = 0 := (mem_L0 e).mp he
    subst he0
    cases σ
    · exact (hdom _).mpr (Or.inl rfl)
    · exact (hdom _).mpr (Or.inr rfl)
  · -- EnvelopesOK
    intro a ha
    rcases (hdom a).mp ha with rfl | rfl
    · exact ⟨dω, rfl, trivial⟩
    · exact ⟨dρ, rfl, trivial⟩
  · -- CreationOK
    refine ⟨?_, ?_⟩
    · intro a a' d d' h h' hc
      rcases envAt_M0.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases envAt_M0.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | rfl | exact absurd hc (by decide)
    · intro a d h
      rcases envAt_M0.mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · -- HistoryOK
    refine ⟨?_, rfl, ?_⟩
    · intro i rec h; simp [KernelModel.init] at h
    · intro rec h; simp [KernelModel.init] at h
  · -- RootOK
    refine ⟨⟨0, 1, ⟨dω, rfl, rfl⟩, ⟨dρ, rfl, rfl⟩, .pos, ⟨(mem_L0 0).mpr rfl, rfl⟩,
      ⟨(mem_L0 0).mpr rfl, rfl⟩⟩, ?_⟩
    intro a d h hr
    rcases envAt_M0.mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp [K, spec, roleOf, dω] at hr
    · rfl
  · -- ControlLinksOK: only genesis executors are live
    intro a d h hω hρ
    rcases envAt_M0.mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd rfl hω
    · exact absurd rfl hρ
  · -- RegistryOK: the registry is empty
    intro ρ d h _ n cre reg hn
    rcases envAt_M0.mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [K, registry, dω, dρ] at hn
  · -- AuthorityOK
    refine ⟨?_, ?_⟩
    · intro a d h
      rcases envAt_M0.mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inl ⟨0, 0, rfl, rfl⟩
      · exact Or.inl ⟨1, 1, rfl, rfl⟩
    · rintro g c₁ c₂ ⟨i, rec, rq, b0, h, -⟩; simp [KernelModel.init] at h
  · -- OutcomesOK
    intro rq i j reci recj h; simp [KernelModel.init] at h
  · -- ChannelsOK: no record yet
    refine ⟨?_, ?_, ?_⟩
    · rintro r e ⟨i, rec, h, -⟩; simp [KernelModel.init] at h
    · rintro r r' e ⟨i, rec, h, -⟩; simp [KernelModel.init] at h
    · rintro r ⟨i, rec, h, -⟩; simp [KernelModel.init] at h

/-- K-A1 for the concrete model. -/
theorem k_A1 : K_A1 K := ⟨enc_injective, genesisOK, valid_init⟩

/-- K-B1 for the concrete model, an instance of the general theorem `Kernel.k_B1`. -/
theorem k_B1_model : K_B1 K := k_B1 K

/-- K-B2–K-B4 for the concrete model, instances of the general theorems. -/
theorem k_B2_model : K_B2 K := k_B2 K
theorem k_B3_model : K_B3 K := k_B3 K
theorem k_B4_model : K_B4 K := k_B4 K

/-- K-C3 and safety for the concrete model. -/
theorem k_C3_model : K_C3 K := k_C3 K
theorem safety_model : Safety K := safety k_A1

end Entelia.Kernel.Model
