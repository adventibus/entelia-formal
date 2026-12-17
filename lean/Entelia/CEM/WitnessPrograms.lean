/-
  Concrete Execution Model — The registry and provider programs (`spec/cem.md`: concrete programs)

  Ordinary programs, given by the commits they allow; nothing in Concrete Execution Model depends on them.
  Registry and provider are roles of programs, not types the Concrete Execution Model or the Engine
  recognizes: the registry spawns whatever initial data its parameter `child` allows, and a provider
  whatever typed initial state its policy `Prov` allows, of any type. The composition
  theorems (`Proofs/Composition.lean`) mention no type at all. A
  program reads its state from its data through a decoding of its own, and every non-empty
  commit ends with its new state as its data. A policy is part of the program: here a
  predicate on request names, the minimal one concrete programs needs; no authorization framework.

  Registry (the role of Root, `RegistryProgram`, `RegistryStep`). State: a list of entries `(name, endpoint)`.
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

import Entelia.CEM.Proofs.Composition

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

set_option linter.unusedSectionVars false

variable {E0 X C : Type} [DecidableEq E0] [DecidableEq X] [CommMonoid C]

/-! ## The data after a local execution -/

section Data

variable {E : Type} [DecidableEq E]

/-- The data a local execution ends with, from data `d`. -/
def dataAfterSteps (d : C) : List (LocalStep E C) → C
  | [] => d
  | .compute d' :: w => dataAfterSteps d' w
  | .write _ d' _ :: w => dataAfterSteps d' w
  | .read _ _ v :: w => dataAfterSteps (d + v) w
  | _ :: w => dataAfterSteps d w

theorem localExecutionPath_data {ℓ : C → C → Prop} :
    ∀ {Λ : LocalView E C} {w : List (LocalStep E C)} {Λ' : LocalView E C}, LocalExecutionPath ℓ Λ w (some Λ') →
      Λ'.data = dataAfterSteps Λ.data w
  | Λ, [], Λ', h => by
    have h' : some Λ' = some Λ := h
    cases h'; rfl
  | Λ, t :: w, Λ', ⟨_, h⟩ => by
    cases t with
    | compute => simp only [applyLocalStep] at h; exact (localExecutionPath_data (w := w) h).trans rfl
    | write => simp only [applyLocalStep] at h; exact (localExecutionPath_data (w := w) h).trans rfl
    | read => simp only [applyLocalStep] at h; exact (localExecutionPath_data (w := w) h).trans rfl
    | spawn => simp only [applyLocalStep] at h; exact (localExecutionPath_data (w := w) h).trans rfl
    | duplicate => simp only [applyLocalStep] at h; exact (localExecutionPath_data (w := w) h).trans rfl
    | transfer => simp only [applyLocalStep] at h; exact (localExecutionPath_data (w := w) h).trans rfl
    | close => simp only [applyLocalStep] at h; exact (localExecutionPath_data (w := w) h).trans rfl
    | terminate => simp only [applyLocalStep] at h; cases h.2

/-- The data at the end of a local execution that does not end the executor. -/
theorem localExecution_data {ℓ : C → C → Prop} {Λ Λ' : LocalView E C} {w : List (LocalStep E C)}
    (h : LocalExecution ℓ Λ w (some Λ')) : Λ'.data = dataAfterSteps Λ.data w :=
  localExecutionPath_data h.2

end Data

section Registry

/-- The registry program's parameters: the decoding and encoding of its state, the request
    messages, the policy on names, and the provider initial states it may spawn. -/
structure RegistryProgram (N E C : Type) where
  dec : C → Option (List (N × Endpoint E))
  enc : List (N × Endpoint E) → C
  create : N → C
  register : N → C
  lookup : N → C
  allowCreate : N → Prop
  allowRegister : N → Prop
  allowLookup : N → Prop
  child : C → Prop

variable {N : Type} (R : RegistryProgram N (ChannelName E0 X) C)

/-- The registry's entries in data `d`. -/
def RegistryEntry (d : C) (q : Endpoint (ChannelName E0 X)) : Prop :=
  ∃ st, R.dec d = some st ∧ ∃ nm, (nm, q) ∈ st

/-- Concrete programs: registry's non-empty commits from view `Λ`. -/
inductive RegistryStep (Λ : LocalView (ChannelName E0 X) C) : List (LocalStep (ChannelName E0 X) C) → Prop
  | create (st : List (N × Endpoint (ChannelName E0 X))) (nm : N) (p : Endpoint (ChannelName E0 X)) (u d1 v0 : C)
      (e : ChannelName E0 X) (σ : Sign) :
      R.dec Λ.data = some st → R.allowCreate nm → R.child v0 →
      RegistryStep Λ [.read p u (R.create nm), .compute d1, .spawn v0 e σ, .compute (R.enc ((nm, ⟨e, σ⟩) :: st))]
  | register (st : List (N × Endpoint (ChannelName E0 X))) (nm : N) (p : Endpoint (ChannelName E0 X)) (u : C) :
      R.dec Λ.data = some st → R.allowRegister nm →
      RegistryStep Λ [.read p u (R.register nm), .compute (R.enc ((nm, p) :: st))]
  | connect (st : List (N × Endpoint (ChannelName E0 X))) (nm : N) (p : Endpoint (ChannelName E0 X)) (u : C)
      (q : Endpoint (ChannelName E0 X)) (f : ChannelName E0 X) (σ : Sign) :
      R.dec Λ.data = some st → R.allowLookup nm → (nm, q) ∈ st →
      RegistryStep Λ (connectSteps p u (R.lookup nm) q f σ (R.enc st))
  | reply (st : List (N × Endpoint (ChannelName E0 X))) (p : Endpoint (ChannelName E0 X)) (u v w : C) :
      R.dec Λ.data = some st →
      RegistryStep Λ [.read p u v, .compute (R.enc st + w), .write p (R.enc st) w]
  | unregister (st st' : List (N × Endpoint (ChannelName E0 X))) :
      R.dec Λ.data = some st → (∀ x ∈ st', x ∈ st) →
      RegistryStep Λ [.compute (R.enc st')]

variable {R}

theorem registryEntry_enc (hdec : ∀ st, R.dec (R.enc st) = some st) {st : List (N × Endpoint (ChannelName E0 X))}
    {q : Endpoint (ChannelName E0 X)} (h : RegistryEntry R (R.enc st) q) : ∃ nm, (nm, q) ∈ st := by
  obtain ⟨st0, h0, hq⟩ := h
  rw [hdec] at h0
  cases h0
  exact hq

/-- The registry's steps read the view only through its data (Typed Program Model clause 1). -/
theorem registryStep_congr {Λ1 Λ2 : LocalView (ChannelName E0 X) C} {lw : List (LocalStep (ChannelName E0 X) C)}
    (h : RegistryStep R Λ1 lw) (hp : Λ1.data = Λ2.data) : RegistryStep R Λ2 lw := by
  cases h with
  | create st nm p u d1 v0 e σ hd ha hc => exact .create st nm p u d1 v0 e σ (hp ▸ hd) ha hc
  | register st nm p u hd ha => exact .register st nm p u (hp ▸ hd) ha
  | connect st nm p u q f σ hd ha hq => exact .connect st nm p u q f σ (hp ▸ hd) ha hq
  | reply st p u v w hd => exact .reply st p u v w (hp ▸ hd)
  | unregister st st' hd hs => exact .unregister st st' (hp ▸ hd) hs

/-- Every non-empty commit of the registry ends with a registry state as its data. -/
theorem registryStep_data {Λ : LocalView (ChannelName E0 X) C} {lw : List (LocalStep (ChannelName E0 X) C)}
    (h : RegistryStep R Λ lw) : ∃ st, ∀ d, dataAfterSteps d lw = R.enc st := by
  cases h with
  | create st nm => exact ⟨_, fun _ => rfl⟩
  | register => exact ⟨_, fun _ => rfl⟩
  | connect => exact ⟨_, fun _ => rfl⟩
  | reply => exact ⟨_, fun _ => rfl⟩
  | unregister => exact ⟨_, fun _ => rfl⟩

/-- The registry spawns only provider initial states. -/
theorem registryStep_spawn {Λ : LocalView (ChannelName E0 X) C} {lw : List (LocalStep (ChannelName E0 X) C)}
    (h : RegistryStep R Λ lw) {v : C} {e : ChannelName E0 X} {σ : Sign} (hs : LocalStep.spawn v e σ ∈ lw) :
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

/-- The registry's program keeps its entries among its endpoints, on its view (concrete programs, used
    by registration consistency). -/
theorem registryStep_keepsEntriesOwned {ℓ : C → C → Prop} (hdec : ∀ st, R.dec (R.enc st) = some st)
    {Λ : LocalView (ChannelName E0 X) C} {lw : List (LocalStep (ChannelName E0 X) C)} (h : RegistryStep R Λ lw) :
    KeepsEntriesOwned ℓ (RegistryEntry R) Λ lw := by
  intro Λ' hlx hown q hq
  obtain ⟨_, hpath⟩ := hlx
  have hst : ∀ st, R.dec Λ.data = some st → ∀ nm q, (nm, q) ∈ st → Λ.owned q :=
    fun st hd nm q hm => hown q ⟨st, hd, nm, hm⟩
  cases h with
  | create st nm p u d1 v0 e σ hd =>
    simp only [LocalExecutionPath, applyLocalStep] at hpath
    obtain ⟨_, _, _, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := registryEntry_enc hdec hq
    rcases List.mem_cons.1 hm with h1 | h1
    · cases h1; exact Or.inr rfl
    · exact Or.inl (hst st hd _ _ h1)
  | register st nm p u hd =>
    simp only [LocalExecutionPath, applyLocalStep] at hpath
    obtain ⟨⟨hp, _⟩, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := registryEntry_enc hdec hq
    rcases List.mem_cons.1 hm with h1 | h1
    · cases h1; exact hp
    · exact hst st hd _ _ h1
  | connect st nm p u q0 f σ hd _ hq0 =>
    simp only [connectSteps, LocalExecutionPath, applyLocalStep] at hpath
    obtain ⟨_, ⟨_, hf⟩, _, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := registryEntry_enc hdec hq
    have hown' := hst st hd _ _ hm
    refine ⟨Or.inl (Or.inl hown'), Or.inl fun h => hf ⟨σ, ?_⟩⟩
    subst h
    exact hown'
  | reply st p u v w0 hd =>
    simp only [LocalExecutionPath, applyLocalStep] at hpath
    obtain ⟨_, _, _, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := registryEntry_enc hdec hq
    exact hst st hd _ _ hm
  | unregister st st' hd hsub =>
    simp only [LocalExecutionPath, applyLocalStep] at hpath
    obtain ⟨_, hΛ⟩ := hpath
    cases hΛ
    obtain ⟨nm', hm⟩ := registryEntry_enc hdec hq
    exact hst st hd _ _ (hsub _ hm)

/-- Registration consistency for the registry program: in every state of a Concrete Execution Model run in
    which every commit of the registry `initial r0` is empty or a step of its program, with canonical
    names, from an initial state where its entries are its endpoints, every entry of the
    registry's data is an endpoint the registry owns. -/
theorem registry_program_entries_owned {W U : Type} [DecidableEq U] {ℓ : C → C → Prop}
    {M0 : RawState4 U (ChannelName E0 X) C} (hv : Valid4 M0) (hdec : ∀ st, R.dec (R.enc st) = some st)
    {r0 : U} (h0 : RegistrationConsistentAt M0 (RegistryEntry R) (.initial r0) []) {s : DEMState W X U (ChannelName E0 X) C}
    (hs : StateMachine.Steps ⟨fun s s' => ∃ l, CEMStep ℓ M0 s l s' ∧
      ∀ w x n lw, l = .commit (.initial r0) w x n lw → ∀ r, s.right (.initial r0) = some r →
        (lw = [] ∨ RegistryStep R r.view lw) ∧ CanonicalNames r.id r.count 1 lw⟩ (distributedInit M0) s) :
    ∀ b d q, (identities M0 s.k.J).executor b = some (.initial r0) → s.k.M.2.lookup b = some d →
      RegistryEntry R d q → ownerOf s.k.M q = some b := by
  have hmap : ∀ s1 s2 : DEMState W X U (ChannelName E0 X) C,
      StateMachine.Steps ⟨fun s s' => ∃ l, CEMStep ℓ M0 s l s' ∧
        ∀ w x n lw, l = .commit (.initial r0) w x n lw → ∀ r, s.right (.initial r0) = some r →
          (lw = [] ∨ RegistryStep R r.view lw) ∧ CanonicalNames r.id r.count 1 lw⟩ s1 s2 →
      StateMachine.Steps ⟨fun s s' => ∃ l, RegistryKeepingStep ℓ M0 (RegistryEntry R) (.initial r0) s l s'⟩ s1 s2 := by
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
      · exact registryStep_keepsEntriesOwned hdec hp
  exact registry_entries_owned hv h0 (hmap _ _ hs)

end Registry

section Provider

variable {S : Type} (decP : C → Option S) (encP : S → C)

/-- Concrete programs: provider's non-empty commits from view `Λ`: provision a child with data `v0`
    allowed by the policy, on a request `v` read on `p`, through its registry connection. -/
inductive ProviderStep (Prov : S → C → C → Prop) (regEnd : S → Endpoint (ChannelName E0 X)) (Λ : LocalView (ChannelName E0 X) C) :
    List (LocalStep (ChannelName E0 X) C) → Prop
  | provision (st st' : S) (p : Endpoint (ChannelName E0 X)) (u v v0 : C) (f e g : (ChannelName E0 X)) (σ1 σ σ2 : Sign) :
      decP Λ.data = some st → Prov st v v0 →
      ProviderStep Prov regEnd Λ
        (provisionSteps p u v (encP st' + v0) (regEnd st) f σ1 v0 e σ g σ2 (encP st'))
  /-- Hand every endpoint `ps` back over the registry connection, then that one. -/
  | handBack (st : S) (ps : List (Endpoint (ChannelName E0 X))) :
      decP Λ.data = some st →
      ProviderStep Prov regEnd Λ
        (ps.map (fun p => .transfer p (regEnd st)) ++ [.transfer (regEnd st) (regEnd st)])
  /-- End, in a new activation from a closed view (local execution). -/
  | terminate (st : S) : decP Λ.data = some st → ProviderStep Prov regEnd Λ [.terminate]

variable {decP encP}

/-- The provider's steps read the view only through its data (Typed Program Model clause 1). -/
theorem providerStep_congr {Prov : S → C → C → Prop} {regEnd : S → Endpoint (ChannelName E0 X)}
    {Λ1 Λ2 : LocalView (ChannelName E0 X) C} {lw : List (LocalStep (ChannelName E0 X) C)}
    (h : ProviderStep decP encP Prov regEnd Λ1 lw) (hp : Λ1.data = Λ2.data) :
    ProviderStep decP encP Prov regEnd Λ2 lw := by
  cases h with
  | provision st st' p u v v0 f e g σ1 σ σ2 hd hP =>
    exact .provision st st' p u v v0 f e g σ1 σ σ2 (hp ▸ hd) hP
  | handBack st ps hd => exact .handBack st ps (hp ▸ hd)
  | terminate st hd => exact .terminate st (hp ▸ hd)

theorem dataAfterSteps_transfers (ps : List (Endpoint (ChannelName E0 X))) (q : Endpoint (ChannelName E0 X)) (d : C) :
    dataAfterSteps d (ps.map (fun p => LocalStep.transfer p q) ++ [.transfer q q]) = d := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Every non-empty commit of the provider ends with a provider state as its data, or keeps
    its data (hand-back, `terminate`). -/
theorem providerStep_data {Prov : S → C → C → Prop} {regEnd : S → Endpoint (ChannelName E0 X)}
    {Λ : LocalView (ChannelName E0 X) C} {lw : List (LocalStep (ChannelName E0 X) C)}
    (h : ProviderStep decP encP Prov regEnd Λ lw) :
    (∃ st, ∀ d, dataAfterSteps d lw = encP st) ∨ ∀ d, dataAfterSteps d lw = d := by
  cases h with
  | provision => exact Or.inl ⟨_, fun _ => rfl⟩
  | handBack st ps => exact Or.inr (dataAfterSteps_transfers ps _)
  | terminate => exact Or.inr fun _ => rfl

/-- The provider spawns only what its policy allows. -/
theorem providerStep_spawn {Prov : S → C → C → Prop} {regEnd : S → Endpoint (ChannelName E0 X)}
    {Λ : LocalView (ChannelName E0 X) C} {lw : List (LocalStep (ChannelName E0 X) C)}
    (h : ProviderStep decP encP Prov regEnd Λ lw) {v : C} {e : ChannelName E0 X} {σ : Sign}
    (hs : LocalStep.spawn v e σ ∈ lw) : ∃ st r, Prov st r v := by
  cases h with
  | provision st st' p u r v0 f e0 g σ1 σ0 σ2 _ hp =>
    simp only [provisionSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h <;> cases h
    exact ⟨st, r, hp⟩
  | handBack st ps =>
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hs
    rcases hs with ⟨_, _, h⟩ | h <;> cases h
  | terminate => simp at hs

end Provider

end Entelia.CEM
