/-
  Entelia-Core — Acceptance run E (`spec/core.md` C12.3, final completion scope)

  External provisioning and independent decomposition. The Generic Provider witness, exposed
  through the External API (a deployment-level exposure, CEM K4; not a property of every
  provider), provisions a child from an external request with an access grant (E2); the
  child returns every endpoint it holds by `transfer e e` and ends itself by `terminate` in a fresh
  activation from a closed view (D-I, K7); the provider then provisions again.

  The instance reuses run C's messages, types, encodings, environment interpretation, User
  and Root, and run D's requester program (it takes no step here). Two witness choices, not
  Core concepts:
  * the provider's role: every provisioning request is accepted at intake; `Prov` allows, for
    the external request `prov(1)` only, a child whose RegistryRef is `Endpoint(f)` with `f`
    among its granted ends (E2), with any access grants;
  * the child (`lfP`): its intake reads and ignores; in phase `false` it returns endpoints it
    owns by `transfer e e` and moves to phase `true`; in phase `true` it commits `terminate`.

  `M₀ = {u, r}` (C7). The run (15 CEM transitions):
  1–5. as run C's first five (`u` writes `create(1,1)` and `create(2,2)`; Root creates the
     provider `P` (`1 ↦ e₁⁺`) and the requester `A`);
  6–7. `P` takes the external request `prov(1)` and provisions `X` with an access grant, a
     dup across `e₁⁻` (its endpoint to Root) whose new end `f₄⁺` goes to `X`; `X`'s data names
     `Endpoint(f₄⁺)` (E2); nothing is handed over and no answer is written;
  8. `P` releases;
  9–10. `X` returns `e₃⁻` (to `P`, the owner of `e₃⁺`) and `f₄⁺` (to Root, the owner of `f₄⁻`);
  11–13. `X` releases, acquires again under a fresh right with an empty (closed) view, and
     commits `terminate`;
  14–15. `P` takes another external request `prov(1)` and provisions `Y` in the same way.
-/

import Entelia.Core.RunD

namespace Entelia.Core.RunE

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Specialized
open Entelia.CEM Entelia.Core Entelia.Core.Witness
open Entelia.Core.RunC (E Msg D S mk Ty St enc decM decM_enc enc_of_decM Init I0 e0 e0p e0n π
  regEnc regGet regGet_enc chEnc ChState envRef ρE A regRole WR provEnc provGet provGet_enc
  M0 creU creR creP creA k0 k1 k2 k3 s0 s1 s2 s3 s4 s5 valid_M0 exec_of updR_id lrun pl_M0
  xR0 xR3 ΛU0 ΛR0 ΛR1 ΛU0_priv ΛR0_priv ΛR1_priv lwU1 lwR1 lwR2 userB1 rootB1 rootB2
  step1 step2 step3 step4 step5 e1 e1p e1n vP xA0 pr1)
open Entelia.Core.RunD (rqD)

/-! ## The provider's role and the child -/

def pr1s : D := MessageMultiset.single pr1

/-- The provider's role: every provisioning request is accepted at intake; `Prov` allows,
    for the external request `prov(1)` only, a child whose RegistryRef is an endpoint (E2),
    with any access grants. -/
def provRole : Provider.Role E Msg where
  isRequest m := ∃ k, m = .provReq k
  accepts _ _ _ := True
  prov _ r m v _ := r = none ∧ m = .provReq 1 ∧ ∃ f, v = mk [.ch (.endpoint f) false]

def WP : ProviderParams E Msg where
  π := π
  role := provRole
  ρE := ρE
  okMsg := .ok
  refMsg := .refused
  enc := provEnc
  get := provGet

/-- The child: phase `false` returns endpoints it owns, each by `transfer e e`, and moves to
    phase `true`; phase `true` ends the executor. Its intake reads and ignores. -/
def lfP : SProg I0 Ty.child where
  X := ChState
  Ctl := Bool
  ctl x := x.used
  In := Empty
  get d := match MessageMultiset.theOnly d with
    | some (.ch r u) => some ⟨r, u⟩
    | _ => none
  enc := chEnc
  Init x := x.used = false
  Admit _ _ e := ∃ p μ, e = .chan p (MessageMultiset.single μ)
  H _ x e x' := ∃ p μ, e = .chan p (MessageMultiset.single μ) ∧ x' = x
  T Λ x o x' :=
    (x.used = false ∧ x' = ⟨x.r, true⟩ ∧ ∃ es : List (Endpoint E), (∀ e ∈ es, Λ.owned e) ∧
      o = es.map (fun e => LocalStep.transfer e e)) ∨
    (x.used = true ∧ x' = x ∧ o = [.terminate])
  Rest _ _ := True
  Rt a b := a = false ∧ b = true
  Rh _ _ := False

def B : Ty → LocalView E D → List (LocalStep E D) → Prop
  | .user => (A.userP I0 Ty.user).B
  | .root => (WR.prog I0 Ty.root).B
  | .prov => (WP.prog I0 Ty.prov).B
  | .requester => rqD.B
  | .child => lfP.B

/-- The CEM instance of the run. -/
abbrev I : Instance E D := cemInstance E Msg Ty St Init B decM

abbrev ℓ : D → D → Prop := I.ℓ

def Pf : (τ : I.T) → SProg I τ
  | .user => A.userP I Ty.user
  | .root => WR.prog I Ty.root
  | .prov => WP.prog I Ty.prov
  | .requester => rqD.reindex I Ty.requester
  | .child => lfP.reindex I Ty.child

theorem hB : ∀ τ, I.program τ = (Pf τ).B
  | .user => (reindex_B (P := A.userP I0 Ty.user) (I' := I) (τ' := Ty.user) rfl).symm
  | .root => (reindex_B (P := WR.prog I0 Ty.root) (I' := I) (τ' := Ty.root) rfl).symm
  | .prov => (reindex_B (P := WP.prog I0 Ty.prov) (I' := I) (τ' := Ty.prov) rfl).symm
  | .requester => (reindex_B (P := rqD) (I' := I) (τ' := Ty.requester) rfl).symm
  | .child => (reindex_B (P := lfP) (I' := I) (τ' := Ty.child) rfl).symm

theorem dec_iff (d : D) (x : Σ τ : Ty, St τ) : I.dec d = some x ↔ d = MessageMultiset.single (enc x) :=
  cemInstance_dec_iff decM_enc enc_of_decM d x

/-! ## P-1: the five are valid Standard Programs, hence SEM types -/

theorem typed_of (x : Σ τ : Ty, St τ) : typeOf I (MessageMultiset.single (enc x)) = some x.1 := by
  show ((MessageMultiset.theOnly (MessageMultiset.single (enc x))).bind decM).map Sigma.fst = _
  rw [MessageMultiset.theOnly_single, Option.bind_some, decM_enc]; rfl

theorem userV : (A.userP I Ty.user).Valid :=
  A.userValid (fun _ => rfl) (fun l => typed_of ⟨.user, l⟩)

theorem rootV : (WR.prog I Ty.root).Valid := by
  refine WR.valid regGet_enc (fun x => typed_of ⟨.root, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩ ?_
  rintro _ _ _ _ _ ⟨-, -, n, k, -, ⟨-, rfl⟩ | ⟨-, p, rfl⟩⟩
  · exact ⟨.prov, [], (dec_iff _ ⟨.prov, []⟩).2 rfl, rfl⟩
  · exact ⟨.requester, ⟨0, p, []⟩, (dec_iff _ ⟨.requester, ⟨0, p, []⟩⟩).2 rfl, ⟨rfl, rfl⟩⟩

theorem provV : (WP.prog I Ty.prov).Valid := by
  refine WP.valid provGet_enc (fun x => typed_of ⟨.prov, x⟩)
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩ ?_
  rintro _ _ _ _ _ ⟨-, -, f, rfl⟩
  exact ⟨.child, ⟨.endpoint f, false⟩, (dec_iff _ ⟨.child, ⟨.endpoint f, false⟩⟩).2 rfl, rfl⟩

theorem rqV : (Pf .requester).Valid where
  get_enc _ := rfl
  typed x := typed_of ⟨.requester, x⟩
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree _ _ _ _ _ _ h := h
  rest_agree _ _ _ _ h := h
  children := by
    rintro _ x o _ v e σ ⟨_, _, rfl⟩ hs
    simp at hs
  noRead := by
    rintro _ x o _ p u v ⟨_, _, rfl⟩ hs
    simp at hs

theorem lfV : (Pf .child).Valid where
  get_enc _ := rfl
  typed x := typed_of ⟨.child, x⟩
  admit_agree _ _ _ _ _ h := h
  h_agree _ _ _ _ _ _ h := h
  t_agree := by
    rintro Λ1 Λ2 hA x o x' (⟨h1, h2, es, hes, ho⟩ | h)
    · exact .inl ⟨h1, h2, es, fun e he => (hA.owned e).1 (hes e he), ho⟩
    · exact .inr h
  rest_agree _ _ _ _ h := h
  children := by
    rintro _ x o _ v e σ (⟨-, -, es, -, rfl⟩ | ⟨-, -, rfl⟩) hs
    · simp at hs
    · simp at hs
  noRead := by
    rintro _ x o _ p u v (⟨-, -, es, -, rfl⟩ | ⟨-, -, rfl⟩) hs
    · simp at hs
    · simp at hs

theorem valid : ∀ τ, (Pf τ).Valid
  | .user => userV
  | .root => rootV
  | .prov => provV
  | .requester => rqV
  | .child => lfV

/-- P-1 for this instance: the five types are SEM types (S2.2, clauses 1–4). -/
theorem programs : I.WellFormed := programs_of Pf hB valid

theorem kept : TypeKeptFor I (fun _ => True) :=
  keptFor_of (fun τ _ => Pf τ) (fun τ _ => hB τ) (fun τ _ => valid τ)

/-! ## 1–5. Run C's first five transitions -/

theorem userB_of {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (A.userP RunC.I Ty.user).B Λ lw) :
    (A.userP I Ty.user).B Λ lw := by
  rw [← reindex_B (P := A.userP RunC.I Ty.user) (I' := I) (τ' := Ty.user) rfl] at h
  exact h

theorem rootB_of {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WR.prog RunC.I Ty.root).B Λ lw) :
    (WR.prog I Ty.root).B Λ lw := by
  rw [← reindex_B (P := WR.prog RunC.I Ty.root) (I' := I) (τ' := Ty.root) rfl] at h
  exact h

/-! ## 6–7. The provider provisions `X` from an external request (E2) -/

def ΛP0 : LocalView E D := observe k3 2
def s6 : S :=
  { s5 with right := setAt s5.right creP (some ⟨2, 2, 0, ΛP0, 3⟩),
            issued := fun y => s5.issued y ∨ y = 2 }

theorem step6 : CEMStep ℓ M0 s5 (.acquire creP 2 2) s6 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide)
    (exec_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛP0_priv : ΛP0.data = provEnc [] := by decide

theorem ΛP0_get : provGet ΛP0.data = some [] := by rw [ΛP0_priv]; exact provGet_enc []

/-- The child's channel `(2, 0, 3)` and the granted channel `(2, 0, 4)`. -/
def e3 : E := .allocated 2 0 3
def f4 : E := .allocated 2 0 4
def e3p : Endpoint E := ⟨e3, .pos⟩
def e3n : Endpoint E := ⟨e3, .neg⟩
def f4p : Endpoint E := ⟨f4, .pos⟩
def f4n : Endpoint E := ⟨f4, .neg⟩

/-- The access grant: a dup across `e₁⁻`, the new end `f₄⁺` transferred to the child. -/
def gs : List (Endpoint E × E × Sign) := [(e1n, f4, .pos)]

/-- The child's initial data: RegistryRef `Endpoint(f₄⁺)`, its granted end (E2). -/
def xX0 : ChState := ⟨.endpoint f4p, false⟩
def vX : D := chEnc xX0
def xP1 : List (Msg × Option (Endpoint E)) := [(pr1, none)]

def oP1 : List (LocalStep E D) := ProviderParams.extFrag (provEnc xP1) vX e3 .pos gs

def lwP1 : List (LocalStep E D) :=
  [.compute (provEnc xP1), .compute (provEnc xP1 + vX), .spawn vX e3 .pos, .duplicate e1n f4 .pos,
    .transfer f4p e3p, .compute (provEnc [])]
def ΛP1 : LocalView E D := lrun ΛP0 lwP1
def tP1 : List (GlobalStep Nat E D) :=
  [.compute 2 (provEnc xP1), .compute 2 (provEnc xP1 + vX), .spawn 2 4 vX e3 .pos,
    .duplicate 2 1 e1n f4 .pos, .transfer f4p e3p 4, .compute 2 (provEnc [])]
def k4 : EMState Nat E D := ⟨applyPath k3.M tP1, k3.J ++ [⟨k3.η, creP, tP1, none⟩], k3.η⟩
def s7 : S := { s6 with k := k4, right := setAt s6.right creP (some ⟨2, 2, 1, ΛP1, 3⟩) }

theorem lexecP1 : LocalExecutionAtCount ℓ 0 ΛP0 lwP1 (some ΛP1) := by
  refine ⟨⟨by simp [lwP1], trivial, trivial, ⟨⟨provEnc xP1, rfl⟩, ?_⟩,
    ⟨Or.inl (by decide : ownerOf k3.M e1n = some 2), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (Or.inr rfl))⟩, trivial, rfl⟩,
    fun h => by simp [lwP1] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP0, observe] at h <;> revert h <;> decide

/-- The provider's commit is a step of the provider witness: the external request `prov(1)`
    taken in and queued as `(prov(1), ext)`, then the external fragment with data
    `Endpoint(f₄⁺)` and the access grant `(e₁⁻, f₄, +)`: no handover, no answer. -/
theorem provB1 : (WP.prog I Ty.prov).B ΛP0 lwP1 := by
  refine ⟨[], ΛP0_get, Or.inr ⟨lwP1.take 1, lrun ΛP0 (lwP1.take 1), xP1,
    [.ext pr1], oP1, [], [.compute (provEnc [])], ?_,
    Or.inr (Or.inr ⟨pr1, rfl, Or.inr ⟨vX, e3, .pos, gs, ?_, ⟨rfl, rfl, f4p, rfl⟩,
      Or.inr (Or.inr (Or.inl ⟨f4p, by simp [gs, grantEnd, f4p], by decide⟩)), rfl⟩⟩),
    Or.inl ⟨rfl, by simp [oP1, ProviderParams.extFrag, grantSteps, gs]⟩, rfl, _, lexecP1.1⟩⟩
  · exact SProg.Intake.ext (P := WP.prog I Ty.prov) (x1 := xP1) (.inr ⟨pr1, rfl, ⟨1, rfl⟩⟩)
      (.inr ⟨pr1, rfl, rfl⟩) (.nil _ _)
  · intro g hg
    rw [gs, List.mem_singleton] at hg
    subst hg
    exact (by decide : ownerOf k3.M e1n = some 2)

theorem execP1 : Execution ℓ k3.M 2 tP1 (applyPath k3.M tP1) :=
  ⟨by simp [tP1], ⟨⟨provEnc [], by decide, trivial⟩, rfl,
    ⟨provEnc xP1, by decide, trivial⟩, rfl,
    ⟨provEnc xP1, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨provEnc xP1 + vX, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step7 : CEMStep ℓ M0 s6 (.commit creP 2 2 0 lwP1) s7 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP1) (r := some ΛP1) rfl (by decide) lexecP1
    ⟨⟨rfl, rfl, 4, e3, rfl, 1, f4, rfl, 4, rfl, rfl,
      by rw [setAt_id_self, setAt_id_self]; rfl⟩, execP1⟩
    ⟨creP, execP1, by decide, rfl, rfl⟩ ⟨ΛP1, updR_id _, rfl⟩
    (by simp [tP1, PrescribedNames, allocatedName, e3, f4])

/-- The child `4`, created by the provider's record `4` at its step `3`. -/
def creX : ExecutorIdentity Nat := .allocated 0 4 3

/-- Computed: the child is new with data `Endpoint(f₄⁺)`; it holds `e₃⁻` and `f₄⁺`, whose
    peers the provider and Root hold. -/
theorem provisioned :
    (identities M0 k4.J).executor 4 = some creX ∧ k4.M.2.lookup 4 = some vX ∧
      ownerOf k4.M e3n = some 4 ∧ ownerOf k4.M f4p = some 4 ∧
      ownerOf k4.M e3p = some 2 ∧ ownerOf k4.M f4n = some 1 := by
  decide

/-! ## V-1/V-2 for the externally provisioned child (applications of the general theorems) -/

/-- The run up to the external provisioning. -/
def tr7 : List (TraceStep Nat Nat Nat E D) :=
  [⟨s0, .acquire creU 0 0, s1⟩,
   ⟨s1, .commit creU 0 0 0 lwU1, s2⟩,
   ⟨s2, .acquire creR 1 1, s3⟩,
   ⟨s3, .commit creR 1 1 0 lwR1, s4⟩,
   ⟨s4, .commit creR 1 1 1 lwR2, s5⟩,
   ⟨s5, .acquire creP 2 2, s6⟩,
   ⟨s6, .commit creP 2 2 0 lwP1, s7⟩]

theorem hrun7 : CoreRun ℓ M0 tr7 :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, trivial⟩

theorem runHyp7 : RunHypotheses ℓ M0 tr7 := ⟨hrun7, valid_M0, pl_M0⟩

theorem canP7 : CanonicalNamesFor creP tr7 := by
  intro st hst w x n lw hl r hr
  simp only [tr7, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (cases hl; done) | skip
  cases hl
  obtain rfl := Option.some.inj (hr.symm.trans (rfl : s6.right creP = some ⟨2, 2, 0, ΛP0, 3⟩))
  simp [CanonicalNames, localAllocatedName, lwP1, e3, f4]

theorem lwP1_spawn {i : Nat} {v : D} {e : E} {σ : Sign}
    (h : lwP1[i]? = some (LocalStep.spawn v e σ)) : e = e3 ∧ σ = .pos := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [lwP1] at h
  exact ⟨h.2.1.symm, h.2.2.symm⟩

theorem lwP1_xfer {j : Nat} {p q : Endpoint E} (h : lwP1[j]? = some (LocalStep.transfer p q)) :
    p = f4p ∧ q = e3p := by
  rcases j with _ | _ | _ | _ | _ | _ | j <;> simp [lwP1] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- The provider's external commit has the C4.2 effect with `ρ = ext`, no handover and
    `N = []` (`ext_effect`). -/
theorem effP : ∃ S, Provider.ProvisioningResult (ProvisioningEnvironment ρE) provRole pr1 none []
    ΛP0 lwP1 S :=
  ⟨_, ProviderParams.ext_effect (W := WP) (Λ := ΛP0) (Λk := { ΛP0 with data := provEnc xP1 })
    (wi := lwP1.take 1) (dk := provEnc xP1) (d' := provEnc []) (v := vX) (e := e3) (σ := .pos)
    (gs := gs) (m := pr1) rfl lexecP1.1.2.2
    (fun g hg => by
      rw [gs, List.mem_singleton] at hg
      subst hg
      exact (by decide : ownerOf k3.M e1n = some 2))
    ⟨rfl, rfl, f4p, rfl⟩
    (Or.inr (Or.inr (Or.inl ⟨f4p, by simp [gs, grantEnd, f4p], by decide⟩)))⟩

/-- V-1/V-2 for external provisioning, exactly: right after the provider's external commit,
    the child `4` is new, its data was allowed by `Prov` with `ρ = ext` and is a typed initial
    state, and it owns exactly its spawn end's dual `e₃⁻` and the granted end `f₄⁺`; no
    handover end (`provisioning_correctness`). -/
theorem ext_exact :
    TypedInitialData I vX ∧ ∀ r, ownerOf k4.M r = some 4 ↔ r = e3n ∨ r = f4p := by
  obtain ⟨S, i, q, v, acc, hand, heff⟩ := effP
  obtain ⟨-, hty, b, hq, -, hv, hall⟩ := provisioning_correctness I (fun _ => True) M0
    (ProvisioningEnvironment ρE) provRole tr7 creP 6 ΛP0 lwP1 pr1 none [] S i q v
    acc hand runHyp7 canP7 ⟨_, 2, 2, 0, _, rfl, rfl, rfl, rfl⟩ heff
    (fun τ _ Λ w v e σ hb hs => programs.childrenTyped τ Λ w v e σ hb hs)
    (fun r hr => by
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s6.right creP = some ⟨2, 2, 0, ΛP0, 3⟩))
      exact ⟨.prov, [], by rw [ΛP0_priv]; exact decM_enc ⟨.prov, []⟩, trivial,
        by rw [hB .prov]; exact provB1⟩)
  obtain ⟨hq1, hq2⟩ := lwP1_spawn heff.1
  obtain ⟨qc, qs⟩ := q
  cases hq1; cases hq2
  have hs7 : (stateAt M0 tr7 (6 + 1)).k = k4 := rfl
  rw [hs7] at hq hall hv
  have hb : b = 4 := Option.some.inj (hq.symm.trans (by decide : ownerOf k4.M e3n = some 4))
  subst hb
  have hvX : v = vX := Option.some.inj (hv.symm.trans (by decide : k4.M.2.lookup 4 = some vX))
  subst hvX
  refine ⟨hty, fun r => ⟨fun h => ?_, ?_⟩⟩
  · rcases (hall r).1 h with h | ⟨a, ha, h⟩ | ⟨hd, hh, -⟩
    · exact .inl h
    · exact .inr (h.trans (lwP1_xfer (heff.2.2.1 a ha).2).1)
    · subst hh
      exact absurd heff.2.2.2.1 (by simp)
  · rintro (rfl | rfl) <;> decide

/-! ## 8–10. The child returns every endpoint it holds -/

def s8 : S := { s7 with right := setAt s7.right creP none }

theorem step8 : CEMStep ℓ M0 s7 (.release creP 2 2) s8 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛX0 : LocalView E D := observe k4 4
def s9 : S :=
  { s8 with right := setAt s8.right creX (some ⟨4, 3, 0, ΛX0, 4⟩),
            issued := fun y => s8.issued y ∨ y = 3 }

theorem step9 : CEMStep ℓ M0 s8 (.acquire creX 4 3) s9 :=
  .other (DEMStep.acquire (a := 4) rfl (by decide)
    (exec_of (cre := creX) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛX0_priv : ΛX0.data = chEnc xX0 := by decide

def xX1 : ChState := ⟨.endpoint f4p, true⟩

def lwX1 : List (LocalStep E D) := [.transfer e3n e3n, .transfer f4p f4p, .compute (chEnc xX1)]
def ΛX1 : LocalView E D := lrun ΛX0 lwX1
def tX1 : List (GlobalStep Nat E D) := [.transfer e3n e3n 2, .transfer f4p f4p 1, .compute 4 (chEnc xX1)]
def k5 : EMState Nat E D := ⟨applyPath k4.M tX1, k4.J ++ [⟨k4.η, creX, tX1, none⟩], k4.η⟩
def s10 : S := { s9 with k := k5, right := setAt s9.right creX (some ⟨4, 3, 1, ΛX1, 4⟩) }

theorem lexecX1 : LocalExecutionAtCount ℓ 0 ΛX0 lwX1 (some ΛX1) :=
  ⟨⟨by simp [lwX1], ⟨(by decide : ownerOf k4.M e3n = some 4), (by decide : ownerOf k4.M e3n = some 4)⟩,
    ⟨⟨(by decide : ownerOf k4.M f4p = some 4), .inl (by decide)⟩,
      ⟨(by decide : ownerOf k4.M f4p = some 4), .inl (by decide)⟩⟩, trivial, rfl⟩,
    fun h => by simp [lwX1] at h⟩

/-- The child's return is a step of its program: phase `false`, both endpoints it holds
    returned by `transfer e e`. -/
theorem lfB1 : lfP.B ΛX0 lwX1 :=
  ⟨xX0, by rw [ΛX0_priv]; rfl, Or.inr ⟨[], ΛX0, xX0, [], [.transfer e3n e3n, .transfer f4p f4p], xX1,
    [.compute (chEnc xX1)], .nil _ _,
    Or.inr (Or.inl ⟨rfl, rfl, [e3n, f4p], by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (by decide : ownerOf k4.M e3n = some 4)
      · exact (by decide : ownerOf k4.M f4p = some 4), rfl⟩),
    Or.inl ⟨rfl, by simp⟩, rfl, _, lexecX1.1⟩⟩

theorem execX1 : Execution ℓ k4.M 4 tX1 (applyPath k4.M tX1) :=
  ⟨by simp [tX1], ⟨⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨chEnc xX0, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step10 : CEMStep ℓ M0 s9 (.commit creX 4 3 0 lwX1) s10 :=
  CEMStep.commit (a := 4) (ρ := id) (t := tX1) (r := some ΛX1) rfl (by decide) lexecX1
    ⟨⟨2, rfl, 1, rfl, rfl, rfl⟩, execX1⟩ ⟨creX, execX1, by decide, rfl, rfl⟩
    ⟨ΛX1, updR_id _, rfl⟩ (by simp [tX1, PrescribedNames, allocatedName])

/-- Computed: each returned endpoint goes to the owner of its dual (`transfer e e`, Rule 5.6):
    `e₃⁻` to the provider, `f₄⁺` to Root. Neither of them learns from this that the child has
    ended or will end. -/
theorem returned :
    ownerOf k5.M e3n = some 2 ∧ ownerOf k5.M e3p = some 2 ∧
      ownerOf k5.M f4p = some 1 ∧ ownerOf k5.M f4n = some 1 := by
  decide

/-- After the return the child owns nothing: from the exact initial capabilities
    (`ext_exact`, V-2) and the two returns. -/
theorem owns_none (p : Endpoint E) : ownerOf k5.M p ≠ some 4 := by
  intro h
  have hL3 : e3n.channel ∈ (apply k4.M (.transfer e3n e3n 2)).1.L ∧ e3n.channel ∈ k4.M.1.L := by decide
  have hL4 : f4p.channel ∈ (apply k4.M (.transfer e3n e3n 2)).1.L := by decide
  have hk : ownerOf k5.M p = ownerOf (apply (apply k4.M (.transfer e3n e3n 2)) (.transfer f4p f4p 1)) p :=
    rfl
  rw [hk, ownerOf_apply_transfer hL4, ownerOf_apply_transfer hL3.2] at h
  by_cases h1 : p = f4p
  · simp [h1] at h
  · simp only [h1, ite_false] at h
    by_cases h2 : p = e3n
    · simp [h2] at h
    · simp only [h2, ite_false] at h
      rcases (ext_exact.2 p).1 h with h3 | h3
      · exact h2 h3
      · exact h1 h3

/-! ## 11–13. The child ends itself in a fresh activation from a closed view -/

def s11 : S := { s10 with right := setAt s10.right creX none }

theorem step11 : CEMStep ℓ M0 s10 (.release creX 4 3) s11 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

def ΛX2 : LocalView E D := observe k5 4
def s12 : S :=
  { s11 with right := setAt s11.right creX (some ⟨4, 4, 0, ΛX2, 5⟩),
             issued := fun y => s11.issued y ∨ y = 4 }

theorem step12 : CEMStep ℓ M0 s11 (.acquire creX 4 4) s12 :=
  .other (DEMStep.acquire (a := 4) rfl (by decide)
    (exec_of (cre := creX) (by decide) (by decide) rfl)
    (by rintro ((((h | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛX2_priv : ΛX2.data = chEnc xX1 := by decide

/-- The observed view is closed: it is empty. -/
theorem closedX2 : Closed ΛX2 := fun p hp => absurd hp (owns_none p)

theorem owns_noneX : k5.M.1.ownedEndpoints 4 = ∅ := by
  apply FinSet.ext
  intro p
  simp only [SharedState.mem_ownedEndpoints_iff, FinSet.not_mem_empty, iff_false]
  rintro ⟨hp, ho⟩
  exact owns_none p (by rw [ownerOf_eq_some]; exact ⟨hp, ho⟩)

def lwX2 : List (LocalStep E D) := [.terminate]
def tX2 : List (GlobalStep Nat E D) := [.terminate 4]
def k6 : EMState Nat E D := ⟨applyPath k5.M tX2, k5.J ++ [⟨k5.η, creX, tX2, none⟩], k5.η⟩
def s13 : S := { s12 with k := k6, right := setAt s12.right creX none }

theorem lexecX2 : LocalExecutionAtCount ℓ 0 ΛX2 lwX2 none :=
  ⟨⟨by simp [lwX2], fun r hr => owns_none r hr, rfl, rfl⟩, fun _ => ⟨rfl, closedX2⟩⟩

/-- The child's ending is a step of its program: phase `true`, `terminate`. -/
theorem lfB2 : lfP.B ΛX2 lwX2 :=
  ⟨xX1, by rw [ΛX2_priv]; rfl, Or.inr ⟨[], ΛX2, xX1, [], [.terminate], xX1, [], .nil _ _,
    Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), Or.inr ⟨rfl, [], rfl⟩, rfl, _, lexecX2.1⟩⟩

theorem execX2 : Execution ℓ k5.M 4 tX2 (applyPath k5.M tX2) :=
  ⟨by simp [tX2], ⟨⟨by decide, owns_noneX⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s12 (.commit creX 4 4 0 lwX2) s13 :=
  CEMStep.commit (a := 4) (ρ := id) (t := tX2) (r := none) rfl (by decide) lexecX2
    ⟨⟨rfl, rfl⟩, execX2⟩ ⟨creX, execX2, by decide, rfl, rfl⟩ rfl
    (by simp [tX2, PrescribedNames, allocatedName])

/-- Computed: the child has ended (it is no longer an executor and holds no right), while
    the provider, which created it, is still live. -/
theorem ended :
    k6.M.2.lookup 4 = none ∧ s13.right creX = none ∧ k6.M.2.lookup 2 = some (provEnc []) := by
  refine ⟨by decide, rfl, by decide⟩

/-! ## 14–15. The provider provisions again -/

def ΛP2 : LocalView E D := observe k6 2
def s14 : S :=
  { s13 with right := setAt s13.right creP (some ⟨2, 5, 0, ΛP2, 6⟩),
             issued := fun y => s13.issued y ∨ y = 5 }

theorem step14 : CEMStep ℓ M0 s13 (.acquire creP 2 5) s14 :=
  .other (DEMStep.acquire (a := 2) rfl (by decide)
    (exec_of (cre := creP) (by decide) (by decide) rfl)
    (by rintro (((((h | h) | h) | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem ΛP2_priv : ΛP2.data = provEnc [] := by decide

theorem ΛP2_get : provGet ΛP2.data = some [] := by rw [ΛP2_priv]; exact provGet_enc []

/-- The second child's channel `(5, 0, 3)` and its granted channel `(5, 0, 4)`. -/
def e5 : E := .allocated 5 0 3
def f6 : E := .allocated 5 0 4
def e5p : Endpoint E := ⟨e5, .pos⟩
def e5n : Endpoint E := ⟨e5, .neg⟩
def f6p : Endpoint E := ⟨f6, .pos⟩
def f6n : Endpoint E := ⟨f6, .neg⟩

def gs2 : List (Endpoint E × E × Sign) := [(e1n, f6, .pos)]
def xY0 : ChState := ⟨.endpoint f6p, false⟩
def vY : D := chEnc xY0

def oP2 : List (LocalStep E D) := ProviderParams.extFrag (provEnc xP1) vY e5 .pos gs2

def lwP2 : List (LocalStep E D) :=
  [.compute (provEnc xP1), .compute (provEnc xP1 + vY), .spawn vY e5 .pos, .duplicate e1n f6 .pos,
    .transfer f6p e5p, .compute (provEnc [])]
def ΛP3 : LocalView E D := lrun ΛP2 lwP2
def tP2 : List (GlobalStep Nat E D) :=
  [.compute 2 (provEnc xP1), .compute 2 (provEnc xP1 + vY), .spawn 2 5 vY e5 .pos,
    .duplicate 2 1 e1n f6 .pos, .transfer f6p e5p 5, .compute 2 (provEnc [])]
def k7 : EMState Nat E D := ⟨applyPath k6.M tP2, k6.J ++ [⟨k6.η, creP, tP2, none⟩], k6.η⟩
def s15 : S := { s14 with k := k7, right := setAt s14.right creP (some ⟨2, 5, 1, ΛP3, 6⟩) }

theorem lexecP2 : LocalExecutionAtCount ℓ 0 ΛP2 lwP2 (some ΛP3) := by
  refine ⟨⟨by simp [lwP2], trivial, trivial, ⟨⟨provEnc xP1, rfl⟩, ?_⟩,
    ⟨Or.inl (by decide : ownerOf k6.M e1n = some 2), ?_⟩,
    ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl (Or.inr rfl))⟩, trivial, rfl⟩,
    fun h => by simp [lwP2] at h⟩
  all_goals
    rintro ⟨s, h⟩
    cases s <;> simp only [ΛP2, observe] at h <;> revert h <;> decide

/-- The provider's second external commit is a step of the provider witness. -/
theorem provB2 : (WP.prog I Ty.prov).B ΛP2 lwP2 := by
  refine ⟨[], ΛP2_get, Or.inr ⟨lwP2.take 1, lrun ΛP2 (lwP2.take 1), xP1,
    [.ext pr1], oP2, [], [.compute (provEnc [])], ?_,
    Or.inr (Or.inr ⟨pr1, rfl, Or.inr ⟨vY, e5, .pos, gs2, ?_, ⟨rfl, rfl, f6p, rfl⟩,
      Or.inr (Or.inr (Or.inl ⟨f6p, by simp [gs2, grantEnd, f6p], by decide⟩)), rfl⟩⟩),
    Or.inl ⟨rfl, by simp [oP2, ProviderParams.extFrag, grantSteps, gs2]⟩, rfl, _, lexecP2.1⟩⟩
  · exact SProg.Intake.ext (P := WP.prog I Ty.prov) (x1 := xP1) (.inr ⟨pr1, rfl, ⟨1, rfl⟩⟩)
      (.inr ⟨pr1, rfl, rfl⟩) (.nil _ _)
  · intro g hg
    rw [gs2, List.mem_singleton] at hg
    subst hg
    exact (by decide : ownerOf k6.M e1n = some 2)

theorem execP2 : Execution ℓ k6.M 2 tP2 (applyPath k6.M tP2) :=
  ⟨by simp [tP2], ⟨⟨provEnc [], by decide, trivial⟩, rfl,
    ⟨provEnc xP1, by decide, trivial⟩, rfl,
    ⟨provEnc xP1, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨provEnc xP1 + vY, by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step15 : CEMStep ℓ M0 s14 (.commit creP 2 5 0 lwP2) s15 :=
  CEMStep.commit (a := 2) (ρ := id) (t := tP2) (r := some ΛP3) rfl (by decide) lexecP2
    ⟨⟨rfl, rfl, 5, e5, rfl, 1, f6, rfl, 5, rfl, rfl,
      by rw [setAt_id_self, setAt_id_self]; rfl⟩, execP2⟩
    ⟨creP, execP2, by decide, rfl, rfl⟩ ⟨ΛP3, updR_id _, rfl⟩
    (by simp [tP2, PrescribedNames, allocatedName, e5, f6])

/-- The second child `5`, created by the provider's record `7` at its step `3`. -/
def creY : ExecutorIdentity Nat := .allocated 0 7 3

/-- Computed: after the first child ended, the provider provisions again: the second child
    is new with data `Endpoint(f₆⁺)` and holds `e₅⁻` and `f₆⁺`. -/
theorem provisioned2 :
    (identities M0 k7.J).executor 5 = some creY ∧ k7.M.2.lookup 5 = some vY ∧
      ownerOf k7.M e5n = some 5 ∧ ownerOf k7.M f6p = some 5 ∧
      ownerOf k7.M e5p = some 2 ∧ ownerOf k7.M f6n = some 1 ∧ k7.M.2.lookup 4 = none := by
  decide

/-! ## The run conforms: a typed CEM run (S-1) -/

def Aset (c : ExecutorIdentity Nat) : Prop :=
  c = creU ∨ c = creR ∨ c = creP ∨ c = creA ∨ c = creX ∨ c = creY

theorem initTyped : InitTypedIn I (fun _ => True) M0 Aset := by
  intro a d hd hA
  rcases hA with h | h | h | h | h | h <;> cases h
  · have h0 : M0.2.lookup 0 = some (mk [.user []]) := by decide
    rw [h0] at hd; cases hd
    exact ⟨.user, [], rfl, trivial, rfl⟩
  · have h1 : M0.2.lookup 1 = some (regEnc xR0) := by decide
    rw [h1] at hd; cases hd
    exact ⟨.root, xR0, decM_enc ⟨.root, xR0⟩, trivial, ⟨rfl, rfl⟩⟩

def CS (s s' : S) : Prop := ∃ l, ConformingCEMStep I M0 Aset (fun _ => True) s l s'

theorem cs_other {s s' : S} {l : Label Nat Nat Nat E D} (h : CEMStep ℓ M0 s l s')
    (hl : ∀ cre w x n lw, l ≠ .commit cre w x n lw) : CS s s' :=
  ⟨l, h, fun cre w x n lw he => absurd he (hl cre w x n lw)⟩

theorem cs_conf {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep E D)}
    {r0 : Right Nat Nat E D} (h : CEMStep ℓ M0 s (.commit cre w x n lw) s')
    (hR : s.right cre = some r0) {τ : Ty} {st : St τ}
    (hd : (MessageMultiset.theOnly r0.view.data).bind decM = some ⟨τ, st⟩)
    (hB : I.program τ r0.view lw) : CS s s' := by
  refine ⟨_, h, fun cre' w' x' n' lw' he => ?_⟩
  injection he with h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  refine ⟨fun _ r hr => by rw [hR] at hr; cases hr; exact ⟨τ, st, hd, hB⟩, ?_⟩
  intro _ _ _ _ v e σ hm
  obtain ⟨τ', s0, h1, h2⟩ := programs.childrenTyped τ _ lw v e σ hB (List.mem_of_getElem? hm)
  exact ⟨τ', s0, h1, trivial, h2⟩

theorem bu {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (A.userP I Ty.user).B Λ lw) :
    I.program .user Λ lw := by rw [hB .user]; exact h
theorem br {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WR.prog I Ty.root).B Λ lw) :
    I.program .root Λ lw := by rw [hB .root]; exact h
theorem bp {Λ : LocalView E D} {lw : List (LocalStep E D)} (h : (WP.prog I Ty.prov).B Λ lw) :
    I.program .prov Λ lw := by rw [hB .prov]; exact h

theorem runCS : StateMachine.Steps ⟨CS⟩ s0 s15 :=
  .step (cs_other step1 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step2 rfl (τ := .user) (st := []) (by rw [ΛU0_priv]; rfl) (bu (userB_of userB1))) <|
  .step (cs_other step3 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step4 rfl (τ := .root) (st := xR0) (by rw [ΛR0_priv]; exact decM_enc ⟨.root, xR0⟩)
    (br (rootB_of rootB1))) <|
  .step (cs_conf step5 rfl (τ := .root) (st := xR3) (by rw [ΛR1_priv]; exact decM_enc ⟨.root, xR3⟩)
    (br (rootB_of rootB2))) <|
  .step (cs_other step6 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step7 rfl (τ := .prov) (st := []) (by rw [ΛP0_priv]; exact decM_enc ⟨.prov, []⟩)
    (bp provB1)) <|
  .step (cs_other step8 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step9 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step10 rfl (τ := .child) (st := xX0) (by rw [ΛX0_priv]; rfl) lfB1) <|
  .step (cs_other step11 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_other step12 (fun _ _ _ _ _ h => by cases h)) <|
  .step (cs_conf step13 rfl (τ := .child) (st := xX1) (by rw [ΛX2_priv]; rfl) lfB2) <|
  .step (cs_other step14 (fun _ _ _ _ _ h => by cases h)) <|
  .single (cs_conf step15 rfl (τ := .prov) (st := []) (by rw [ΛP2_priv]; exact decM_enc ⟨.prov, []⟩)
    (bp provB2))

/-- S-1 on the run: every executor of the conforming set holds data of the type of its
    initial state. -/
theorem typed_run : ∀ b c d, (identities M0 k7.J).executor b = some c → Aset c → k7.M.2.lookup b = some d →
    ∃ d0 τ st, creationData M0 k7.J c = some d0 ∧ I.dec d0 = some ⟨τ, st⟩ ∧ True ∧
      I.Init τ st ∧ typeOf I d = some τ :=
  type_stability_in valid_M0 kept initTyped runCS

/-! ## The run as a Core run; contract P for the provider -/

def tr : List (TraceStep Nat Nat Nat E D) :=
  tr7 ++
  [⟨s7, .release creP 2 2, s8⟩,
   ⟨s8, .acquire creX 4 3, s9⟩,
   ⟨s9, .commit creX 4 3 0 lwX1, s10⟩,
   ⟨s10, .release creX 4 3, s11⟩,
   ⟨s11, .acquire creX 4 4, s12⟩,
   ⟨s12, .commit creX 4 4 0 lwX2, s13⟩,
   ⟨s13, .acquire creP 2 5, s14⟩,
   ⟨s14, .commit creP 2 5 0 lwP2, s15⟩]

theorem hrun : CoreRun ℓ M0 tr :=
  ⟨rfl, step1, rfl, step2, rfl, step3, rfl, step4, rfl, step5, rfl, step6, rfl, step7, rfl, step8,
    rfl, step9, rfl, step10, rfl, step11, rfl, step12, rfl, step13, rfl, step14, rfl, step15,
    trivial⟩

theorem runHyp : RunHypotheses ℓ M0 tr := ⟨hrun, valid_M0, pl_M0⟩

/-- No restore in the run: every transition only extends the journal. -/
theorem journal_ext : ∀ st ∈ tr, st.pre.k.J <+: st.post.k.J := by
  intro st hst
  simp only [tr, tr7, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact List.prefix_refl _ | exact List.prefix_append _ _

theorem creData_run {c : ExecutorIdentity Nat} {d d' : D} (hf : creationData M0 k7.J c = some d') {t : Nat}
    (ht : t ≤ tr.length) (hd : creationData M0 (stateAt M0 tr t).k.J c = some d) : d = d' := by
  have hp := stateFrom_journal (ℓ := ℓ) (distributedInit M0) tr hrun journal_ext t tr.length ht
  have h' := creData_prefix hp hd
  have he : (stateFrom (distributedInit M0) tr tr.length).k.J = k7.J := rfl
  rw [he, hf] at h'
  exact Option.some.inj h'.symm

/-- C4.2 on the run: the provider satisfies contract P at every prefix (`provider_conforms`).
    Its two commits are external provisionings: they write no ok-answer, so X1 constrains
    nothing in them; the witness's external behaviour is the effect shown by `ext_exact`. -/
theorem provider_run : ConformsThroughout (Provider.Contract π ρE provRole) creP tr := by
  refine WP.provider_conforms (I := I) (τ := Ty.prov) hrun valid_M0 ⟨fun _ _ => rfl, fun _ => rfl⟩
    (fun _ h => h.elim) provGet_enc ?_ ?_
  · intro t ht d hd
    rw [creData_run (d' := vP) (by decide) ht hd]
    rfl
  · refine conformsThroughout_of_commits ?_
    intro st hst a rid n lw r hl hr
    simp only [tr, tr7, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (cases hl; done) | skip
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s6.right creP = some ⟨2, 2, 0, ΛP0, 3⟩))
      exact provB1
    · cases hl
      obtain rfl := Option.some.inj (hr.symm.trans (rfl : s14.right creP = some ⟨2, 5, 0, ΛP2, 6⟩))
      exact provB2

/-- The provider's retained history at the end of the run: its two external provisionings,
    at `6` and `14` (computed). -/
theorem histP : retainedHistory creP tr = [⟨6, 3, ΛP0, lwP1⟩, ⟨14, 6, ΛP2, lwP2⟩] := rfl

end Entelia.Core.RunE
