/-
  CEM — The registry and provider programs (`spec/cem.md` K9)

  Ordinary programs, given by the commits they allow; nothing in CEM depends on them.
  Registry and provider are roles of programs, not types CEM or the Engine recognizes: the
  registry spawns whatever initial data its parameter `child` allows, and a provider
  whatever typed initial state its policy `Prov` allows, of any type. The composition
  theorems (`Compose.lean`) mention no type at all. A
  program reads its state from its data through a decoding of its own, and every non-empty
  commit ends with its new state as its data. A policy is part of the program: here a
  predicate on request names, the minimal one K9 needs; no authorization framework.

  Registry (the role of Root, `Registry`). State: a list of entries `(name, endpoint)`.
  1. create and register: on a request `create(n)` read on `p`, if the policy allows `n`,
     spawn a provider with initial data `child` allows, keep the end `⟨e, σ⟩` of the new
     channel (the provider owns the other end, a channel to the registry; that its state
     names that end is the choice of the data, as in the run of `Run.lean`), record
     `(n, ⟨e, σ⟩)`;
  2. register: on a request `register(n)` read through an endpoint `p` it owns, if the
     policy allows `n`, record `(n, p)`;
  3. lookup and connect: on a request `lookup(n)` read on `p`, if the policy allows `n` and
     an entry `(n, q)` exists, connect the requester to the current owner of `q̄`
     (`connectSteps`);
  4. unregister: drop entries; the endpoints stay owned;
  5. reply: answer a request read on `p` with a message on `p`; entries unchanged.

  Provider. State with a provision policy `Prov` and its registry connection `regEnd`. On a
  request `v` read on `p`, provision a child with data `v0` allowed by `Prov`
  (`provisionSteps`). To end, hand every endpoint back over the registry connection, and
  commit `terminate` in a new activation.
-/

import Entelia.CEM.Proofs.Compose

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

set_option linter.unusedSectionVars false

variable {E0 X C : Type} [DecidableEq E0] [DecidableEq X] [CommMonoid C]

/-! ## The data after a local execution -/

section Priv

variable {E : Type} [DecidableEq E]

/-- The data a local execution ends with, from data `d`. -/
def lpriv (d : C) : List (LocalStep E C) → C
  | [] => d
  | .compute d' :: w => lpriv d' w
  | .write _ d' _ :: w => lpriv d' w
  | .read _ _ v :: w => lpriv (d + v) w
  | _ :: w => lpriv d w

theorem lexecPath_priv {ℓ : C → C → Prop} :
    ∀ {Λ : LocalView E C} {w : List (LocalStep E C)} {Λ' : LocalView E C}, LocalExecutionPath ℓ Λ w (some Λ') →
      Λ'.data = lpriv Λ.data w
  | Λ, [], Λ', h => by
    have h' : some Λ' = some Λ := h
    cases h'; rfl
  | Λ, t :: w, Λ', ⟨_, h⟩ => by
    cases t with
    | compute => simp only [applyLocalStep] at h; exact (lexecPath_priv (w := w) h).trans rfl
    | write => simp only [applyLocalStep] at h; exact (lexecPath_priv (w := w) h).trans rfl
    | read => simp only [applyLocalStep] at h; exact (lexecPath_priv (w := w) h).trans rfl
    | spawn => simp only [applyLocalStep] at h; exact (lexecPath_priv (w := w) h).trans rfl
    | duplicate => simp only [applyLocalStep] at h; exact (lexecPath_priv (w := w) h).trans rfl
    | transfer => simp only [applyLocalStep] at h; exact (lexecPath_priv (w := w) h).trans rfl
    | close => simp only [applyLocalStep] at h; exact (lexecPath_priv (w := w) h).trans rfl
    | terminate => simp only [applyLocalStep] at h; cases h.2

/-- The data at the end of a local execution that does not end the executor. -/
theorem lexec_priv {ℓ : C → C → Prop} {Λ Λ' : LocalView E C} {w : List (LocalStep E C)}
    (h : LocalExecution ℓ Λ w (some Λ')) : Λ'.data = lpriv Λ.data w :=
  lexecPath_priv h.2

end Priv

section Registry

/-- The registry program's parameters: the decoding and encoding of its state, the request
    messages, the policy on names, and the provider initial states it may spawn. -/
structure Registry (N E C : Type) where
  dec : C → Option (List (N × Endpoint E))
  enc : List (N × Endpoint E) → C
  create : N → C
  register : N → C
  lookup : N → C
  allowCreate : N → Prop
  allowRegister : N → Prop
  allowLookup : N → Prop
  child : C → Prop

variable {N : Type} (R : Registry N (CName E0 X) C)

/-- The registry's entries in data `d`. -/
def RegOf (d : C) (q : Endpoint (CName E0 X)) : Prop :=
  ∃ st, R.dec d = some st ∧ ∃ nm, (nm, q) ∈ st

/-- K9: the registry's non-empty commits from view `Λ`. -/
inductive RegStep (Λ : LocalView (CName E0 X) C) : List (LocalStep (CName E0 X) C) → Prop
  | create (st : List (N × Endpoint (CName E0 X))) (nm : N) (p : Endpoint (CName E0 X)) (u d1 v0 : C)
      (e : CName E0 X) (σ : Sign) :
      R.dec Λ.data = some st → R.allowCreate nm → R.child v0 →
      RegStep Λ [.read p u (R.create nm), .compute d1, .spawn v0 e σ, .compute (R.enc ((nm, ⟨e, σ⟩) :: st))]
  | register (st : List (N × Endpoint (CName E0 X))) (nm : N) (p : Endpoint (CName E0 X)) (u : C) :
      R.dec Λ.data = some st → R.allowRegister nm →
      RegStep Λ [.read p u (R.register nm), .compute (R.enc ((nm, p) :: st))]
  | connect (st : List (N × Endpoint (CName E0 X))) (nm : N) (p : Endpoint (CName E0 X)) (u : C)
      (q : Endpoint (CName E0 X)) (f : CName E0 X) (σ : Sign) :
      R.dec Λ.data = some st → R.allowLookup nm → (nm, q) ∈ st →
      RegStep Λ (connectSteps p u (R.lookup nm) q f σ (R.enc st))
  | reply (st : List (N × Endpoint (CName E0 X))) (p : Endpoint (CName E0 X)) (u v w : C) :
      R.dec Λ.data = some st →
      RegStep Λ [.read p u v, .compute (R.enc st + w), .write p (R.enc st) w]
  | unregister (st st' : List (N × Endpoint (CName E0 X))) :
      R.dec Λ.data = some st → (∀ x ∈ st', x ∈ st) →
      RegStep Λ [.compute (R.enc st')]

variable {R}

theorem regOf_enc (hdec : ∀ st, R.dec (R.enc st) = some st) {st : List (N × Endpoint (CName E0 X))}
    {q : Endpoint (CName E0 X)} (h : RegOf R (R.enc st) q) : ∃ nm, (nm, q) ∈ st := by
  obtain ⟨st0, h0, hq⟩ := h
  rw [hdec] at h0
  cases h0
  exact hq

/-- The registry's steps read the view only through its data (SEM clause 1). -/
theorem regStep_congr {Λ1 Λ2 : LocalView (CName E0 X) C} {lw : List (LocalStep (CName E0 X) C)}
    (h : RegStep R Λ1 lw) (hp : Λ1.data = Λ2.data) : RegStep R Λ2 lw := by
  cases h with
  | create st nm p u d1 v0 e σ hd ha hc => exact .create st nm p u d1 v0 e σ (hp ▸ hd) ha hc
  | register st nm p u hd ha => exact .register st nm p u (hp ▸ hd) ha
  | connect st nm p u q f σ hd ha hq => exact .connect st nm p u q f σ (hp ▸ hd) ha hq
  | reply st p u v w hd => exact .reply st p u v w (hp ▸ hd)
  | unregister st st' hd hs => exact .unregister st st' (hp ▸ hd) hs

/-- Every non-empty commit of the registry ends with a registry state as its data. -/
theorem regStep_priv {Λ : LocalView (CName E0 X) C} {lw : List (LocalStep (CName E0 X) C)}
    (h : RegStep R Λ lw) : ∃ st, ∀ d, lpriv d lw = R.enc st := by
  cases h with
  | create st nm => exact ⟨_, fun _ => rfl⟩
  | register => exact ⟨_, fun _ => rfl⟩
  | connect => exact ⟨_, fun _ => rfl⟩
  | reply => exact ⟨_, fun _ => rfl⟩
  | unregister => exact ⟨_, fun _ => rfl⟩

/-- The registry spawns only provider initial states. -/
theorem regStep_spawn {Λ : LocalView (CName E0 X) C} {lw : List (LocalStep (CName E0 X) C)}
    (h : RegStep R Λ lw) {v : C} {e : CName E0 X} {σ : Sign} (hs : LocalStep.spawn v e σ ∈ lw) :
    R.child v := by
  cases h with
  | create st nm p u d1 v0 e0 σ0 _ _ hc =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h <;> cases h
    exact hc
  | register => simp at hs
  | connect => simp [connectSteps] at hs
  | reply => simp at hs
  | unregister => simp at hs

/-- The registry's program keeps its entries among its endpoints, on its view (K9, used
    by registration consistency). -/
theorem regStep_keep {ℓ : C → C → Prop} (hdec : ∀ st, R.dec (R.enc st) = some st)
    {Λ : LocalView (CName E0 X) C} {lw : List (LocalStep (CName E0 X) C)} (h : RegStep R Λ lw) :
    RegKeep ℓ (RegOf R) Λ lw := by
  intro Λ' hlx hown q hq
  obtain ⟨_, hpath⟩ := hlx
  have hst : ∀ st, R.dec Λ.data = some st → ∀ nm q, (nm, q) ∈ st → Λ.owned q :=
    fun st hd nm q hm => hown q ⟨st, hd, nm, hm⟩
  cases h with
  | create st nm p u d1 v0 e σ hd =>
    simp only [LocalExecutionPath, applyLocalStep] at hpath
    obtain ⟨_, _, _, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := regOf_enc hdec hq
    rcases List.mem_cons.1 hm with h1 | h1
    · cases h1; exact Or.inr rfl
    · exact Or.inl (hst st hd _ _ h1)
  | register st nm p u hd =>
    simp only [LocalExecutionPath, applyLocalStep] at hpath
    obtain ⟨⟨hp, _⟩, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := regOf_enc hdec hq
    rcases List.mem_cons.1 hm with h1 | h1
    · cases h1; exact hp
    · exact hst st hd _ _ h1
  | connect st nm p u q0 f σ hd _ hq0 =>
    simp only [connectSteps, LocalExecutionPath, applyLocalStep] at hpath
    obtain ⟨_, ⟨_, hf⟩, _, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := regOf_enc hdec hq
    have hown' := hst st hd _ _ hm
    refine ⟨Or.inl (Or.inl hown'), Or.inl fun h => hf ⟨σ, ?_⟩⟩
    subst h
    exact hown'
  | reply st p u v w0 hd =>
    simp only [LocalExecutionPath, applyLocalStep] at hpath
    obtain ⟨_, _, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := regOf_enc hdec hq
    exact hst st hd _ _ hm
  | unregister st st' hd hsub =>
    simp only [LocalExecutionPath, applyLocalStep] at hpath
    obtain ⟨_, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := regOf_enc hdec hq
    exact hst st hd _ _ (hsub _ hm)

/-- Registration consistency for the registry program: in every state of a CEM run in which
    every commit of the registry `initial r0` is empty or a step of its program, with canonical
    names, from an initial state where its entries are its endpoints, every entry of the
    registry's data is an endpoint the registry owns. -/
theorem c_registration_prog {W U : Type} [DecidableEq U] {ℓ : C → C → Prop}
    {M0 : RawState4 U (CName E0 X) C} (hv : Valid4 M0) (hdec : ∀ st, R.dec (R.enc st) = some st)
    {r0 : U} (h0 : RegAt M0 (RegOf R) (.initial r0) []) {s : DEMState W X U (CName E0 X) C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, CStepL ℓ M0 s l s' ∧
      ∀ w x n lw, l = .commit (.initial r0) w x n lw → ∀ r, s.right (.initial r0) = some r →
        (lw = [] ∨ RegStep R r.view lw) ∧ Canonical r.id r.count 1 lw⟩ (distributedInit M0) s) :
    ∀ b d q, (identities M0 s.k.J).executor b = some (.initial r0) → s.k.M.2.lookup b = some d →
      RegOf R d q → ownerOf s.k.M q = some b := by
  have hmap : ∀ s1 s2 : DEMState W X U (CName E0 X) C,
      StateMachine.Steps ⟨fun s s' => ∃ l, CStepL ℓ M0 s l s' ∧
        ∀ w x n lw, l = .commit (.initial r0) w x n lw → ∀ r, s.right (.initial r0) = some r →
          (lw = [] ∨ RegStep R r.view lw) ∧ Canonical r.id r.count 1 lw⟩ s1 s2 →
      StateMachine.Steps ⟨fun s s' => ∃ l, RStepL ℓ M0 (RegOf R) (.initial r0) s l s'⟩ s1 s2 := by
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

/-- K9: the provider's non-empty commits from view `Λ`: provision a child with data `v0`
    allowed by the policy, on a request `v` read on `p`, through its registry connection. -/
inductive ProvStep (Prov : S → C → C → Prop) (regEnd : S → Endpoint (CName E0 X)) (Λ : LocalView (CName E0 X) C) :
    List (LocalStep (CName E0 X) C) → Prop
  | provision (st st' : S) (p : Endpoint (CName E0 X)) (u v v0 : C) (f e g : (CName E0 X)) (σ1 σ σ2 : Sign) :
      decP Λ.data = some st → Prov st v v0 →
      ProvStep Prov regEnd Λ
        (provisionSteps p u v (encP st' + v0) (regEnd st) f σ1 v0 e σ g σ2 (encP st'))
  /-- Hand every endpoint `ps` back over the registry connection, then that one. -/
  | handback (st : S) (ps : List (Endpoint (CName E0 X))) :
      decP Λ.data = some st →
      ProvStep Prov regEnd Λ
        (ps.map (fun p => .transfer p (regEnd st)) ++ [.transfer (regEnd st) (regEnd st)])
  /-- End, in a new activation from a closed view (DEM D3). -/
  | stop (st : S) : decP Λ.data = some st → ProvStep Prov regEnd Λ [.terminate]

variable {decP encP}

/-- The provider's steps read the view only through its data (SEM clause 1). -/
theorem provStep_congr {Prov : S → C → C → Prop} {regEnd : S → Endpoint (CName E0 X)}
    {Λ1 Λ2 : LocalView (CName E0 X) C} {lw : List (LocalStep (CName E0 X) C)}
    (h : ProvStep decP encP Prov regEnd Λ1 lw) (hp : Λ1.data = Λ2.data) :
    ProvStep decP encP Prov regEnd Λ2 lw := by
  cases h with
  | provision st st' p u v v0 f e g σ1 σ σ2 hd hP =>
    exact .provision st st' p u v v0 f e g σ1 σ σ2 (hp ▸ hd) hP
  | handback st ps hd => exact .handback st ps (hp ▸ hd)
  | stop st hd => exact .stop st (hp ▸ hd)

theorem lpriv_xfers (ps : List (Endpoint (CName E0 X))) (q : Endpoint (CName E0 X)) (d : C) :
    lpriv d (ps.map (fun p => LocalStep.transfer p q) ++ [.transfer q q]) = d := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Every non-empty commit of the provider ends with a provider state as its data, or keeps
    its data (hand-back, `terminate`). -/
theorem provStep_priv {Prov : S → C → C → Prop} {regEnd : S → Endpoint (CName E0 X)}
    {Λ : LocalView (CName E0 X) C} {lw : List (LocalStep (CName E0 X) C)}
    (h : ProvStep decP encP Prov regEnd Λ lw) :
    (∃ st, ∀ d, lpriv d lw = encP st) ∨ ∀ d, lpriv d lw = d := by
  cases h with
  | provision => exact Or.inl ⟨_, fun _ => rfl⟩
  | handback st ps => exact Or.inr (lpriv_xfers ps _)
  | stop => exact Or.inr fun _ => rfl

/-- The provider spawns only what its policy allows. -/
theorem provStep_spawn {Prov : S → C → C → Prop} {regEnd : S → Endpoint (CName E0 X)}
    {Λ : LocalView (CName E0 X) C} {lw : List (LocalStep (CName E0 X) C)}
    (h : ProvStep decP encP Prov regEnd Λ lw) {v : C} {e : CName E0 X} {σ : Sign}
    (hs : LocalStep.spawn v e σ ∈ lw) : ∃ st r, Prov st r v := by
  cases h with
  | provision st st' p u r v0 f e0 g σ1 σ0 σ2 _ hp =>
    simp only [provisionSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h <;> cases h
    exact ⟨st, r, hp⟩
  | handback st ps =>
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hs
    rcases hs with ⟨_, _, h⟩ | h <;> cases h
  | stop => simp at hs

end Provider

end Entelia.CEM
