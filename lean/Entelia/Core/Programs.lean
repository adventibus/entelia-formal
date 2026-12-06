/-
  Entelia-Core — The registry and provider programs (`spec/core.md` C9)

  Ordinary programs, given by the commits they allow; nothing in Core depends on them. A
  program reads its state from its data through a decoding of its own, and every non-empty
  commit ends by writing its new state. Policies are part of the state; here they are left
  as predicates.

  Registry (the role of Root). State: a list of entries `(name, endpoint)`.
  1. create and register: spawn a provider with data `v0`, keep the end `⟨e, σ⟩` of the new
     channel (the provider's end gives it access to the registry), record it;
  2. register: on a request read through an endpoint `p` it owns, record `p`;
  3. lookup and connect: on a request read on `p`, if an entry names `q`, connect the
     requester to the current owner of `q̄` (`connectSteps`);
  4. unregister: drop entries; the endpoints stay owned;
  and it answers a request read on `p` with a message on `p` (reply).

  Provider. State with a provision policy `Prov` and its registry connection `regEnd`. On a
  request `v` read on `p`, provision a child with data `v0` allowed by `Prov`
  (`provisionSteps`). To end, hand every endpoint back over the registry connection, and
  commit `term` in a new activation.
-/

import Entelia.Core.Proofs.Compose

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed

set_option linter.unusedSectionVars false

variable {E0 X C : Type} [DecidableEq E0] [DecidableEq X] [CommMonoid C]

section Registry

variable {N : Type} (decR : C → Option (List (N × Ref (CName E0 X)))) (encR : List (N × Ref (CName E0 X)) → C)

/-- The registry's entries in data `d`. -/
def RegOf (d : C) (q : Ref (CName E0 X)) : Prop :=
  ∃ st, decR d = some st ∧ ∃ nm, (nm, q) ∈ st

/-- C9: the registry's non-empty commits from view `Λ`. -/
inductive RegStep (Λ : LView (CName E0 X) C) : List (LStep (CName E0 X) C) → Prop
  | create (st : List (N × Ref (CName E0 X))) (nm : N) (d1 v0 : C) (e : (CName E0 X)) (σ : Sign) :
      decR Λ.priv = some st →
      RegStep Λ [.comp d1, .spawn v0 e σ, .comp (encR ((nm, ⟨e, σ⟩) :: st))]
  | register (st : List (N × Ref (CName E0 X))) (nm : N) (p : Ref (CName E0 X)) (u v : C) :
      decR Λ.priv = some st →
      RegStep Λ [.read p u v, .comp (encR ((nm, p) :: st))]
  | connect (st : List (N × Ref (CName E0 X))) (nm : N) (p : Ref (CName E0 X)) (u v : C) (q : Ref (CName E0 X)) (f : (CName E0 X))
      (σ : Sign) :
      decR Λ.priv = some st → (nm, q) ∈ st →
      RegStep Λ (connectSteps p u v q f σ (encR st))
  | reply (st : List (N × Ref (CName E0 X))) (p : Ref (CName E0 X)) (u v w : C) :
      decR Λ.priv = some st →
      RegStep Λ [.read p u v, .comp (encR st + w), .write p (encR st) w]
  | unregister (st st' : List (N × Ref (CName E0 X))) :
      decR Λ.priv = some st → (∀ x ∈ st', x ∈ st) →
      RegStep Λ [.comp (encR st')]

variable {decR encR}

theorem regOf_enc (hdec : ∀ st, decR (encR st) = some st) {st : List (N × Ref (CName E0 X))}
    {q : Ref (CName E0 X)} (h : RegOf decR (encR st) q) : ∃ nm, (nm, q) ∈ st := by
  obtain ⟨st0, h0, hq⟩ := h
  rw [hdec] at h0
  cases h0
  exact hq

/-- The registry's program keeps its entries among its endpoints, on its view (C9, used
    by registration consistency). -/
theorem regStep_keep {ℓ : C → C → Prop} (hdec : ∀ st, decR (encR st) = some st)
    {Λ : LView (CName E0 X) C} {lw : List (LStep (CName E0 X) C)} (h : RegStep decR encR Λ lw) :
    RegKeep ℓ (RegOf decR) Λ lw := by
  intro Λ' hlx hown q hq
  obtain ⟨_, hpath⟩ := hlx
  have hst : ∀ st, decR Λ.priv = some st → ∀ nm q, (nm, q) ∈ st → Λ.owned q :=
    fun st hd nm q hm => hown q ⟨st, hd, nm, hm⟩
  cases h with
  | create st nm d1 v0 e σ hd =>
    simp only [LExecPath, lapply] at hpath
    obtain ⟨_, _, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := regOf_enc hdec hq
    rcases List.mem_cons.1 hm with h1 | h1
    · cases h1; exact Or.inr rfl
    · exact Or.inl (hst st hd _ _ h1)
  | register st nm p u v hd =>
    simp only [LExecPath, lapply] at hpath
    obtain ⟨⟨hp, _⟩, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := regOf_enc hdec hq
    rcases List.mem_cons.1 hm with h1 | h1
    · cases h1; exact hp
    · exact hst st hd _ _ h1
  | connect st nm p u v q0 f σ hd hq0 =>
    simp only [connectSteps, LExecPath, lapply] at hpath
    obtain ⟨_, ⟨_, hf⟩, _, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := regOf_enc hdec hq
    have hown' := hst st hd _ _ hm
    refine ⟨Or.inl (Or.inl hown'), Or.inl fun h => hf ⟨σ, ?_⟩⟩
    subst h
    exact hown'
  | reply st p u v w0 hd =>
    simp only [LExecPath, lapply] at hpath
    obtain ⟨_, _, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := regOf_enc hdec hq
    exact hst st hd _ _ hm
  | unregister st st' hd hsub =>
    simp only [LExecPath, lapply] at hpath
    obtain ⟨_, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := regOf_enc hdec hq
    exact hst st hd _ _ (hsub _ hm)

/-- Registration consistency for the registry program: in every state of a Core run in which
    every commit of the registry `gen r0` is empty or a step of its program, with canonical
    names, from an initial state where its entries are its endpoints, every entry of the
    registry's data is an endpoint the registry owns. -/
theorem c_registration_prog {W U : Type} [DecidableEq U] {ℓ : C → C → Prop}
    {M0 : RawState4 U (CName E0 X) C} (hv : Valid4 M0) (hdec : ∀ st, decR (encR st) = some st)
    {r0 : U} (h0 : RegAt M0 (RegOf decR) (.gen r0) []) {s : DState W X U (CName E0 X) C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, CStepL ℓ M0 s l s' ∧
      ∀ w x n lw, l = .commit (.gen r0) w x n lw → ∀ r, s.right (.gen r0) = some r →
        (lw = [] ∨ RegStep decR encR r.view lw) ∧ Canonical r.rid r.count 1 lw⟩ (dinit M0) s) :
    ∀ b d q, (ids M0 s.k.J).exec b = some (.gen r0) → s.k.M.2.lookup b = some d →
      RegOf decR d q → ownerOf s.k.M q = some b := by
  have hmap : ∀ s1 s2 : DState W X U (CName E0 X) C,
      StateMachine.Steps ⟨fun s s' => ∃ l, CStepL ℓ M0 s l s' ∧
        ∀ w x n lw, l = .commit (.gen r0) w x n lw → ∀ r, s.right (.gen r0) = some r →
          (lw = [] ∨ RegStep decR encR r.view lw) ∧ Canonical r.rid r.count 1 lw⟩ s1 s2 →
      StateMachine.Steps ⟨fun s s' => ∃ l, RStepL ℓ M0 (RegOf decR) (.gen r0) s l s'⟩ s1 s2 := by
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
      · exact regStep_keep hdec hp
  exact c_registration hv h0 (hmap _ _ hs)

end Registry

section Provider

variable {S : Type} (decP : C → Option S) (encP : S → C)

/-- C9: the provider's non-empty commits from view `Λ`: provision a child with data `v0`
    allowed by the policy, on a request `v` read on `p`, through its registry connection. -/
inductive ProvStep (Prov : S → C → C → Prop) (regEnd : S → Ref (CName E0 X)) (Λ : LView (CName E0 X) C) :
    List (LStep (CName E0 X) C) → Prop
  | provision (st st' : S) (p : Ref (CName E0 X)) (u v v0 : C) (f e g : (CName E0 X)) (σ1 σ σ2 : Sign) :
      decP Λ.priv = some st → Prov st v v0 →
      ProvStep Prov regEnd Λ
        (provisionSteps p u v (encP st' + v0) (regEnd st) f σ1 v0 e σ g σ2 (encP st'))
  /-- Hand every endpoint `ps` back over the registry connection, then that one. -/
  | handback (st : S) (ps : List (Ref (CName E0 X))) :
      decP Λ.priv = some st →
      ProvStep Prov regEnd Λ
        (ps.map (fun p => .xfer p (regEnd st)) ++ [.xfer (regEnd st) (regEnd st)])
  /-- End, in a new activation from a closed view (DEM D3). -/
  | stop (st : S) : decP Λ.priv = some st → ProvStep Prov regEnd Λ [.term]

end Provider

end Entelia.Core
