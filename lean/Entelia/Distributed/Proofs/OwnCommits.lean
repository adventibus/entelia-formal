/-
  Entelia Distributed Execution Model — Proofs: the activation's own commit (view advancement by own commits)

  A walk invariant along the realization: the actual state after a prefix of the commit
  relates to the local view reached so far under the current renaming `ρ`, with the
  recorded arrivals `α` equal to the arrivals the final journal assigns, and `ρ` injective
  on the channels of the owned endpoints.
-/

import Entelia.Distributed.Proofs.OtherCommits

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

theorem endpoint_eq {r p : Endpoint E} (h1 : r.channel = p.channel) (h2 : r.sign = p.sign) : r = p := by
  cases r; cases p; simp only at h1 h2; subst h1; subst h2; rfl

theorem ownerOf_of_mem {g : SharedState U E C} {m : FinMap U C} {x : Endpoint E} (hx : x.channel ∈ g.L) :
    ownerOf (g, m) x = some (g.o ⟨x, hx⟩) := by simp [ownerOf, hx]

theorem renameEndpoint_id (r : Endpoint E) : renameEndpoint id r = r := by cases r; rfl

theorem renameEndpoint_dual (ρ : E → E) (r : Endpoint E) : (renameEndpoint ρ r).dual = renameEndpoint ρ r.dual := rfl

/-- No arrivals are counted from an allocation at or after the end of the journal. -/
theorem arrivals_of_late_alloc {J : List (Record U E C)} {obs : Nat} {cre : ExecutorIdentity U}
    {κ : E → Option (ChannelIdentity E)} {p : Endpoint E} {g i n : Nat} (hi : J.length ≤ i)
    (h : κ p.channel = some (.allocated g i n)) : arrivals J obs cre κ p = 0 := by
  unfold arrivals
  rw [h]; simp only [allocIndex]
  rw [List.drop_eq_nil_of_le (Nat.le_trans hi (Nat.le_max_right _ _))]
  rfl

theorem upd_ne {α β : Type} [DecidableEq α] (f : α → Option β) {x y : α} (v : Option β)
    (h : y ≠ x) : updateAt f x v y = f y := by simp [updateAt, h]

theorem upd_self {α β : Type} [DecidableEq α] (f : α → Option β) (x : α) (v : Option β) :
    updateAt f x v x = v := by simp [updateAt]

/-- The walk invariant. `Jf` is the final journal and `ι` the identities so far. -/
structure WalkInvariant (Jf : List (Record U E C)) (obs : Nat) (cre : ExecutorIdentity U) (a : U)
    (Λ : LocalView E C) (M : RawState4 U E C) (ρ : E → E) (α : Endpoint E → C) (ι : Identities U E) : Prop where
  data : M.2.lookup a = some Λ.data
  owner : ∀ r, Λ.owned r → ownerOf M (renameEndpoint ρ r) = some a
  payload : ∀ r, Λ.owned r → payloadOf M (renameEndpoint ρ r).dual = some (Λ.incoming r + α r)
  bothEnds : ∀ r, Λ.owned r → Λ.owned r.dual → α r = 0
  arrivals : ∀ r, Λ.owned r → α r = arrivals Jf obs cre ι.channel (renameEndpoint ρ r)
  channelInjective : ∀ r r', Λ.owned r → Λ.owned r' → ρ r.channel = ρ r'.channel → r.channel = r'.channel

section Walk

variable {Jf : List (Record U E C)} {obs : Nat} {cre : ExecutorIdentity U} {a : U}

theorem WalkInvariant.renameEndpoint_inj {Λ : LocalView E C} {M : RawState4 U E C} {ρ : E → E} {α : Endpoint E → C}
    {ι : Identities U E} (h : WalkInvariant Jf obs cre a Λ M ρ α ι) {r r' : Endpoint E} (hr : Λ.owned r)
    (hr' : Λ.owned r') (he : renameEndpoint ρ r = renameEndpoint ρ r') : r = r' :=
  endpoint_eq (h.channelInjective r r' hr hr' (congrArg Endpoint.channel he)) (by have := congrArg Endpoint.sign he; exact this)

theorem WalkInvariant.renameEndpoint_inj_dual {Λ : LocalView E C} {M : RawState4 U E C} {ρ : E → E} {α : Endpoint E → C}
    {ι : Identities U E} (h : WalkInvariant Jf obs cre a Λ M ρ α ι) {r r' : Endpoint E} (hr : Λ.owned r)
    (hr' : Λ.owned r') (he : renameEndpoint ρ r = renameEndpoint ρ r'.dual) : r = r'.dual :=
  endpoint_eq (h.channelInjective r r' hr hr' (congrArg Endpoint.channel he)) (by have := congrArg Endpoint.sign he; exact this)

theorem WalkInvariant.mem_L {Λ : LocalView E C} {M : RawState4 U E C} {ρ : E → E} {α : Endpoint E → C}
    {ι : Identities U E} (h : WalkInvariant Jf obs cre a Λ M ρ α ι) {r : Endpoint E} (hr : Λ.owned r) :
    ρ r.channel ∈ M.1.L :=
  ownerOf_isSome.1 (by rw [h.owner r hr]; rfl)

/-- The actual peer of a connection `q` is `a` when `q̄` is in the view. -/
theorem WalkInvariant.peer_self {Λ : LocalView E C} {g : SharedState U E C} {m : FinMap U C} {ρ : E → E}
    {α : Endpoint E → C} {ι : Identities U E} (h : WalkInvariant Jf obs cre a Λ (g, m) ρ α ι) {q : Endpoint E} {c : U}
    (hqL : (renameEndpoint ρ q).channel ∈ g.L) (hc : g.o (LiveEndpoint.dual ⟨renameEndpoint ρ q, hqL⟩) = c) :
    Λ.owned q.dual → c = a := fun hd => by
  have h1 := h.owner q.dual hd
  rw [← renameEndpoint_dual, ownerOf_of_mem (x := (renameEndpoint ρ q).dual) hqL] at h1
  exact hc.symm.trans (Option.some.inj h1)

/-- The walk invariant depends on the view only through what agreement fixes. -/
theorem WalkInvariant.agree {Λ Λ' : LocalView E C} {M : RawState4 U E C} {ρ : E → E} {α : Endpoint E → C}
    {ι : Identities U E} (h : WalkInvariant Jf obs cre a Λ M ρ α ι) (hA : Λ.Agree Λ') :
    WalkInvariant Jf obs cre a Λ' M ρ α ι := by
  have ho : ∀ r, Λ'.owned r → Λ.owned r := fun r hr => (hA.owned r).2 hr
  refine ⟨by rw [← hA.data]; exact h.data, fun r hr => h.owner r (ho r hr), fun r hr => ?_,
    fun r hr hd => h.bothEnds r (ho r hr) (ho _ hd), fun r hr => h.arrivals r (ho r hr),
    fun r r' hr hr' => h.channelInjective r r' (ho r hr) (ho r' hr')⟩
  rw [← hA.incoming r (ho r hr)]; exact h.payload r (ho r hr)

/-- An allocation of local name `f` at actual name `f'`: the end of sign `σ` is `a`'s, and
    the other end, owned by `c`, is in the view when `P`, which requires `c = a`. -/
theorem WalkInvariant.alloc_duplicate {Λ : LocalView E C} {g : SharedState U E C} {m m' : FinMap U C} {ρ : E → E}
    {α : Endpoint E → C} {ι ι' : Identities U E} {f f' : E} {σ : Sign} {c : U} {gi i n : Nat} {P : Prop}
    (h : WalkInvariant Jf obs cre a Λ (g, m) ρ α ι) (hf : ¬ Λ.KnowsChannel f) (hf' : f' ∉ g.L)
    (hm : m'.lookup a = m.lookup a) (hi : Jf.length ≤ i)
    (hι : ι'.channel = updateAt ι.channel f' (some (.allocated gi i n))) (hP : P → c = a) :
    WalkInvariant Jf obs cre a
      { Λ with owned := fun r => (Λ.owned r ∨ r = ⟨f, σ⟩) ∨ (r = ⟨f, σ.flip⟩ ∧ P),
               incoming := setAt (setAt Λ.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 }
      ((g.addChannelOrient σ f' a c : SharedState U E C), m') (setAt ρ f f') (zeroAt α f) ι' := by
  have hold : ∀ r, Λ.owned r → r.channel ≠ f := fun r hr he => hf ⟨r.sign, by
    have : r = ⟨f, r.sign⟩ := endpoint_eq he rfl
    rw [← this]; exact hr⟩
  have hρ : ∀ r, Λ.owned r → renameEndpoint (setAt ρ f f') r = renameEndpoint ρ r := fun r hr => by
    simp [renameEndpoint, setAt, hold r hr]
  have hne' : ∀ r, Λ.owned r → ρ r.channel ≠ f' := fun r hr he => hf' (he ▸ h.mem_L hr)
  have hnew : ∀ s, renameEndpoint (setAt ρ f f') ⟨f, s⟩ = ⟨f', s⟩ := fun s => by simp [renameEndpoint, setAt]
  have hz : ∀ r, Λ.owned r → zeroAt α f r = α r := fun r hr => by
    simp [zeroAt, hold r hr]
  have hzn : ∀ s, zeroAt α f ⟨f, s⟩ = 0 := fun s => by simp [zeroAt]
  have hsn : ∀ r s, Λ.owned r → r ≠ ⟨f, s⟩ := fun r s hr he => hold r hr (by rw [he])
  have hxy : (⟨f, σ⟩ : Endpoint E) ≠ ⟨f, σ.flip⟩ := fun he =>
    Sign.flip_ne_self σ (Endpoint.mk.inj he).2.symm
  have hincx : setAt (setAt Λ.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 ⟨f, σ⟩ = 0 := by
    rw [setAt_ne _ _ hxy, setAt_self]
  have hincy : setAt (setAt Λ.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 ⟨f, σ.flip⟩ = 0 := setAt_self _ _ _
  have hinc : ∀ r, Λ.owned r → setAt (setAt Λ.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 r = Λ.incoming r :=
    fun r hr => by rw [setAt_ne _ _ (hsn r _ hr), setAt_ne _ _ (hsn r _ hr)]
  have hnewL : ∀ s, ¬ (⟨f', s⟩ : Endpoint E).channel ∈ g.L := fun _ => hf'
  have hnewArr : ∀ s, zeroAt α f ⟨f, s⟩ = Distributed.arrivals Jf obs cre ι'.channel (renameEndpoint (setAt ρ f f') ⟨f, s⟩) :=
    fun s => by
      rw [hzn, hnew]
      exact (arrivals_of_late_alloc hi (by rw [hι]; exact upd_self _ _ _)).symm
  have hnewPay : ∀ s, payloadOf ((g.addChannelOrient σ f' a c : SharedState U E C), m')
      (renameEndpoint (setAt ρ f f') ⟨f, s⟩).dual = some 0 := fun s => by
    rw [hnew, payloadOf_addChannelOrient]
    simp only [Endpoint.dual_channel, hf', ite_false, ite_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show m'.lookup a = some Λ.data; rw [hm]; exact h.data
  · rintro r ((hr | rfl) | ⟨rfl, hp⟩)
    · rw [hρ r hr, ownerOf_addChannelOrient]
      have hL := h.mem_L hr
      simp only [renameEndpoint] at hL ⊢; simp only [hL, ite_true]
      exact (ownerOf_data g m m' _).trans (h.owner r hr)
    · rw [hnew, ownerOf_addChannelOrient]; simp only [hf', ite_false, ite_true]
      cases σ <;> rfl
    · rw [hnew, ownerOf_addChannelOrient]; simp only [hf', ite_false, ite_true]
      rw [hP hp]; cases σ <;> rfl
  · rintro r ((hr | rfl) | ⟨rfl, _⟩)
    · rw [hρ r hr, payloadOf_addChannelOrient]
      have hL := h.mem_L hr
      simp only [renameEndpoint, Endpoint.dual_channel] at hL ⊢; simp only [hL, ite_true]
      simp only [hinc r hr, hz r hr]
      exact (payloadOf_data g m m' _).trans (h.payload r hr)
    · rw [hnewPay]; simp only [hincx, hzn, CommMonoid.add_zero]
    · rw [hnewPay]; simp only [hincy, hzn, CommMonoid.add_zero]
  · rintro r ((hr | rfl) | ⟨rfl, _⟩) hd
    · rw [hz r hr]
      rcases hd with (hd | hd) | ⟨hd, _⟩
      · exact h.bothEnds r hr hd
      · exact absurd (by rw [← Endpoint.dual_channel r, hd]) (hold r hr)
      · exact absurd (by rw [← Endpoint.dual_channel r, hd]) (hold r hr)
    · exact hzn _
    · exact hzn _
  · rintro r ((hr | rfl) | ⟨rfl, _⟩)
    · rw [hz r hr, hρ r hr, h.arrivals r hr]
      apply arrivals_congr
      show ι.channel (ρ r.channel) = ι'.channel (ρ r.channel)
      rw [hι, upd_ne _ _ (hne' r hr)]
    · exact hnewArr _
    · exact hnewArr _
  · have hcf : ∀ r, ((Λ.owned r ∨ r = ⟨f, σ⟩) ∨ (r = ⟨f, σ.flip⟩ ∧ P)) →
        (Λ.owned r ∨ r.channel = f) := by
      rintro r ((hr | rfl) | ⟨rfl, _⟩)
      · exact Or.inl hr
      · exact Or.inr rfl
      · exact Or.inr rfl
    intro r r' hr hr' he
    rcases hcf r hr with hr | hrf <;> rcases hcf r' hr' with hr' | hrf'
    · simp only [setAt, hold r hr, hold r' hr', ite_false] at he
      exact h.channelInjective r r' hr hr' he
    · simp only [setAt, hold r hr, hrf', ite_false, ite_true] at he
      exact absurd he (hne' r hr)
    · simp only [setAt, hold r' hr', hrf, ite_false, ite_true] at he
      exact absurd he.symm (hne' r' hr')
    · rw [hrf, hrf']

/-- An allocation whose other end is not in the view (spawn). -/
theorem WalkInvariant.alloc_spawn {Λ : LocalView E C} {g : SharedState U E C} {m m' : FinMap U C} {ρ : E → E}
    {α : Endpoint E → C} {ι ι' : Identities U E} {f f' : E} {σ : Sign} {c : U} {gi i n : Nat}
    (h : WalkInvariant Jf obs cre a Λ (g, m) ρ α ι) (hf : ¬ Λ.KnowsChannel f) (hf' : f' ∉ g.L)
    (hm : m'.lookup a = m.lookup a) (hi : Jf.length ≤ i)
    (hι : ι'.channel = updateAt ι.channel f' (some (.allocated gi i n))) :
    WalkInvariant Jf obs cre a
      { Λ with owned := fun r => Λ.owned r ∨ r = ⟨f, σ⟩, incoming := setAt Λ.incoming ⟨f, σ⟩ 0 }
      ((g.addChannelOrient σ f' a c : SharedState U E C), m') (setAt ρ f f') (zeroAt α f) ι' := by
  have hold : ∀ r, Λ.owned r → r.channel ≠ f := fun r hr he => hf ⟨r.sign, by
    have : r = ⟨f, r.sign⟩ := endpoint_eq he rfl
    rw [← this]; exact hr⟩
  have hxy : (⟨f, σ⟩ : Endpoint E) ≠ ⟨f, σ.flip⟩ := fun he =>
    Sign.flip_ne_self σ (Endpoint.mk.inj he).2.symm
  refine (h.alloc_duplicate (P := False) hf hf' hm hi hι (fun h' => h'.elim)).agree
    ⟨rfl, fun r => ⟨fun h' => h'.elim id (fun h'' => h''.2.elim), Or.inl⟩, fun r hr => ?_⟩
  have hry : r ≠ ⟨f, σ.flip⟩ := by
    rcases hr with (hr | rfl) | ⟨_, h'⟩
    · exact fun he => hold r hr (by rw [he])
    · exact hxy
    · exact h'.elim
  show setAt (setAt Λ.incoming ⟨f, σ⟩ 0) ⟨f, σ.flip⟩ 0 r = setAt Λ.incoming ⟨f, σ⟩ 0 r
  rw [setAt_ne _ _ hry]

theorem localExecutionPath_terminate_ne_some {Λ Λ' : LocalView E C} {lw : List (LocalStep E C)} :
    LocalExecutionPath ℓ Λ (.terminate :: lw) (some Λ') → False := by
  intro ⟨_, h⟩; simp [applyLocalStep] at h

end Walk

/-- One step of the realization walk: the global step and the next renaming and
    arrivals. -/
def RealizationWalkStep (a : U) (ρ : E → E) (α : Endpoint E → C) :
    LocalStep E C → GlobalStep U E C → (E → E) → (Endpoint E → C) → Prop
  | .compute d', t, ρ1, α1 => t = .compute a d' ∧ ρ1 = ρ ∧ α1 = α
  | .write p d v, t, ρ1, α1 => t = .write (renameEndpoint ρ p) d v ∧ ρ1 = ρ ∧ α1 = α
  | .read p u v, t, ρ1, α1 => t = .read (renameEndpoint ρ p).dual (u + α p) v ∧ ρ1 = ρ ∧ α1 = α
  | .spawn v e σ, t, ρ1, α1 =>
      ∃ c e', t = .spawn a c v e' σ ∧ ρ1 = setAt ρ e e' ∧ α1 = zeroAt α e
  | .duplicate q f σ, t, ρ1, α1 =>
      ∃ c f', t = .duplicate a c (renameEndpoint ρ q) f' σ ∧ ρ1 = setAt ρ f f' ∧ α1 = zeroAt α f
  | .transfer p q, t, ρ1, α1 => ∃ c, t = .transfer (renameEndpoint ρ p) (renameEndpoint ρ q) c ∧ ρ1 = ρ ∧ α1 = α
  | .close e, t, ρ1, α1 => t = .close (ρ e) ∧ ρ1 = ρ ∧ α1 = α
  | .terminate, t, ρ1, α1 => t = .terminate a ∧ ρ1 = ρ ∧ α1 = α

theorem realizationWalk_cons {a : U} {ρ ρn : E → E} {α : Endpoint E → C} {s : LocalStep E C}
    {lw : List (LocalStep E C)} {t : GlobalStep U E C} {w : List (GlobalStep U E C)} :
    RealizationWalk a ρ α (s :: lw) (t :: w) ρn ↔
      ∃ ρ1 α1, RealizationWalkStep a ρ α s t ρ1 α1 ∧ RealizationWalk a ρ1 α1 lw w ρn := by
  cases s <;> simp only [RealizationWalk, RealizationWalkStep] <;> constructor
  all_goals first
    | (rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨h1, rfl, rfl⟩, h2⟩)
    | (rintro ⟨_, _, ⟨h1, rfl, rfl⟩, h2⟩; exact ⟨h1, h2⟩)
    | (rintro ⟨c, e, h1, h2⟩; exact ⟨_, _, ⟨c, e, h1, rfl, rfl⟩, h2⟩)
    | (rintro ⟨_, _, ⟨c, e, h1, rfl, rfl⟩, h2⟩; exact ⟨c, e, h1, h2⟩)
    | (rintro ⟨c, h1, h2⟩; exact ⟨_, _, ⟨c, h1, rfl, rfl⟩, h2⟩)
    | (rintro ⟨_, _, ⟨c, h1, rfl, rfl⟩, h2⟩; exact ⟨c, h1, h2⟩)

section Step

variable {Jf : List (Record U E C)} {obs : Nat} {cre : ExecutorIdentity U} {a : U}

/-- The walk invariant is kept by one step. -/
theorem walkInvariant_step {gi i n : Nat} (hi : Jf.length ≤ i) {s : LocalStep E C} {t : GlobalStep U E C}
    {Λ Λ1 : LocalView E C} {M : RawState4 U E C} {ρ ρ1 : E → E} {α α1 : Endpoint E → C} {ι : Identities U E}
    (h : WalkInvariant Jf obs cre a Λ M ρ α ι) (hll : LegalLocalStep ℓ Λ s) (hap : applyLocalStep Λ s = some Λ1)
    (hs : RealizationWalkStep a ρ α s t ρ1 α1) (hlt : LegalStep ℓ M t) (hat : actor M t = some a) :
    WalkInvariant Jf obs cre a Λ1 (apply M t) ρ1 α1 (identitiesStep gi i n ι t) := by
  obtain ⟨g, m⟩ := M
  cases s with
  | compute d' =>
    obtain ⟨rfl, h1, h2⟩ := hs; subst ρ1 α1
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    refine ⟨?_, fun r hr => h.owner r hr, fun r hr => h.payload r hr, h.bothEnds, h.arrivals, h.channelInjective⟩
    show (m.insert a d').lookup a = some d'; simp
  | write p d v =>
    obtain ⟨rfl, h1, h2⟩ := hs; subst ρ1 α1
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    obtain ⟨hp, hd⟩ := hll
    obtain ⟨hpL, _⟩ := hlt
    have ho : g.o ⟨renameEndpoint ρ p, hpL⟩ = a := by
      have := hat; simp only [actor] at this
      obtain ⟨_, ho⟩ := ownerOf_eq_some.1 this; exact ho
    simp only [apply, hpL, ↓reduceDIte, ho]
    refine ⟨?_, fun r hr => h.owner r hr, fun r hr => ?_, h.bothEnds, h.arrivals, h.channelInjective⟩
    · show (m.insert a d).lookup a = some d; simp
    · show payloadOf (g.updatePayload _ _, _) _ = _
      rw [payloadOf_updatePayload]
      split
      · next he =>
        have hrp : r = p.dual := h.renameEndpoint_inj_dual hr hp (by
          have := congrArg Endpoint.dual he; simp only [Endpoint.dual_dual] at this; exact this)
        subst hrp
        have hpay := h.payload p.dual hr
        have hh : payloadOf (g, m) (renameEndpoint ρ p) = some (g.h ⟨renameEndpoint ρ p, hpL⟩) := by
          simp [payloadOf, hpL]
        rw [renameEndpoint_dual, Endpoint.dual_dual] at hpay
        rw [hh, Option.some.injEq] at hpay
        simp only [setAt_self, hpay, Option.some.injEq]
        rw [CommMonoid.add_assoc, CommMonoid.add_comm (α p.dual), ← CommMonoid.add_assoc]
      · next he =>
        have hrp : r ≠ p.dual := fun hrp => he (by subst hrp; rw [renameEndpoint_dual, Endpoint.dual_dual])
        simp only [setAt_ne _ _ hrp]
        exact (payloadOf_data g m _ _).trans (h.payload r hr)
  | read p u v =>
    obtain ⟨rfl, h1, h2⟩ := hs; subst ρ1 α1
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    obtain ⟨hp, hu⟩ := hll
    obtain ⟨hpL, _, d, hd⟩ := hlt
    have ho : g.o (LiveEndpoint.dual (⟨(renameEndpoint ρ p).dual, hpL⟩ : LiveEndpoint g.L)) = a := by
      have := hat; simp only [actor] at this
      obtain ⟨_, ho⟩ := ownerOf_eq_some.1 this; exact ho
    have hma : m.lookup a = some Λ.data := h.data
    simp only [apply, hpL, ↓reduceDIte, ho, hma]
    refine ⟨?_, fun r hr => h.owner r hr, fun r hr => ?_, h.bothEnds, h.arrivals, h.channelInjective⟩
    · show (m.insert a (Λ.data + v)).lookup a = some (Λ.data + v); simp
    · show payloadOf (g.updatePayload _ _, _) _ = _
      rw [payloadOf_updatePayload]
      split
      · next he =>
        have hrp : r = p := h.renameEndpoint_inj hr hp (by
          have := congrArg Endpoint.dual he; simp only [Endpoint.dual_dual] at this; exact this)
        subst hrp
        simp only [setAt_self]
      · next he =>
        have hrp : r ≠ p := fun hrp => he (by subst hrp; rfl)
        simp only [setAt_ne _ _ hrp]
        exact (payloadOf_data g m _ _).trans (h.payload r hr)
  | spawn v e σ =>
    obtain ⟨c, e', rfl, rfl, rfl⟩ := hs
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    obtain ⟨_, hne⟩ := hll
    obtain ⟨d, hd, hc, he'⟩ := hlt
    have hd' : m.lookup a = some (d + v) := hd
    have hca : a ≠ c := fun hac => hc (FinMap.mem_dom.2 (by rw [← hac, hd']; rfl))
    exact h.alloc_spawn (m' := m.insert c v) (c := c) hne he' (by simp [hca]) hi rfl
  | duplicate q f σ =>
    obtain ⟨c, f', rfl, rfl, rfl⟩ := hs
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    obtain ⟨_, hne⟩ := hll
    obtain ⟨hqL, _, hoqd, hf'⟩ := hlt
    exact h.alloc_duplicate (c := c) hne hf' rfl hi rfl (h.peer_self hqL hoqd)
  | transfer p q =>
    obtain ⟨c, rfl, h1, h2⟩ := hs; subst ρ1 α1
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    obtain ⟨hp, _⟩ := hll
    obtain ⟨hpL, hqL, _, hoqd⟩ := hlt
    simp only [apply, hpL, ↓reduceDIte]
    refine ⟨h.data, fun r ⟨hr, hrp⟩ => ?_, fun r ⟨hr, _⟩ => h.payload r hr,
      fun r ⟨hr, _⟩ ⟨hd, _⟩ => h.bothEnds r hr hd, fun r ⟨hr, _⟩ => h.arrivals r hr,
      fun r r' ⟨hr, _⟩ ⟨hr', _⟩ => h.channelInjective r r' hr hr'⟩
    show ownerOf (g.reassign _ _, m) _ = _
    rw [ownerOf_reassign]
    split
    · next he =>
      rcases hrp with h1 | h1
      · exact absurd (h.renameEndpoint_inj hr hp he) h1
      · rw [h.peer_self hqL hoqd h1]
    · exact h.owner r hr
  | close e =>
    obtain ⟨rfl, h1, h2⟩ := hs; subst ρ1 α1
    simp only [applyLocalStep, Option.some.injEq] at hap; subst hap
    obtain ⟨hpos, _, _, _⟩ := hll
    have hne : ∀ r, Λ.owned r → r.channel ≠ e → ρ r.channel ≠ ρ e := fun r hr hre he =>
      hre (h.channelInjective r ⟨e, .pos⟩ hr hpos he)
    refine ⟨h.data, fun r ⟨hr, hre⟩ => ?_, fun r ⟨hr, hre⟩ => ?_,
      fun r ⟨hr, _⟩ ⟨hd, _⟩ => h.bothEnds r hr hd, fun r ⟨hr, hre⟩ => ?_,
      fun r r' ⟨hr, _⟩ ⟨hr', _⟩ => h.channelInjective r r' hr hr'⟩
    · show ownerOf (g.removeChannel _, m) _ = _
      rw [ownerOf_removeChannel]
      simp only [renameEndpoint, hne r hr hre, ite_false]; exact h.owner r hr
    · show payloadOf (g.removeChannel _, m) _ = _
      rw [payloadOf_removeChannel]
      simp only [renameEndpoint, Endpoint.dual_channel, hne r hr hre, ite_false]; exact h.payload r hr
    · rw [h.arrivals r hr]
      apply arrivals_congr
      show ι.channel (ρ r.channel) = updateAt ι.channel (ρ e) none (ρ r.channel)
      rw [upd_ne _ _ (hne r hr hre)]
  | terminate => simp [applyLocalStep] at hap

/-- The walk: the invariant holds after the whole commit. -/
theorem walkInvariant_path {gi i : Nat} (hi : Jf.length ≤ i) :
    ∀ (lw : List (LocalStep E C)) (t : List (GlobalStep U E C)) (Λ Λ' : LocalView E C)
      (M : RawState4 U E C) (ρ ρf : E → E) (α : Endpoint E → C) (ι : Identities U E) (n : Nat),
      WalkInvariant Jf obs cre a Λ M ρ α ι → LocalExecutionPath ℓ Λ lw (some Λ') → RealizationWalk a ρ α lw t ρf →
      ExecutionPath ℓ a M t →
      ∃ αf, WalkInvariant Jf obs cre a Λ' (applyPath M t) ρf αf (identitiesPath gi i n ι t)
  | [], [], Λ, Λ', M, ρ, ρf, α, ι, n, h, hl, hr, _ => by
    simp only [LocalExecutionPath, Option.some.injEq] at hl; subst hl
    simp only [RealizationWalk] at hr; subst hr
    exact ⟨α, h⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, hr, _ => by simp [RealizationWalk] at hr
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, hr, _ => by cases ‹LocalStep E C› <;> simp [RealizationWalk] at hr
  | s :: lw, t :: w, Λ, Λ', M, ρ, ρf, α, ι, n, h, hl, hr, ⟨hlt, hat, hw⟩ => by
    obtain ⟨hll, hrest⟩ := hl
    obtain ⟨ρ1, α1, hs, hr⟩ := realizationWalk_cons.1 hr
    cases hap : applyLocalStep Λ s with
    | none => cases s <;> simp [applyLocalStep] at hap; exact absurd ⟨hll, hrest⟩ localExecutionPath_terminate_ne_some
    | some Λ1 =>
      rw [hap] at hrest
      exact walkInvariant_path hi lw w Λ1 Λ' _ ρ1 ρf α1 _ (n + 1)
        (walkInvariant_step hi h hll hap hs hlt hat) hrest hr hw

end Step

/-- View advancement by own commits (own commits). -/
theorem own_commit_keeps_related : OwnCommitKeepsRelated ℓ M0 := by
  intro Λ Λ' Λ'' obs k k' cre a lw t ρ hV hobs ⟨a0, ha0, hpriv, hown⟩ ha hlx hreal hcom hupd
  have ha0a : a0 = a := hV.2.2.2.2.2.1 a0 a cre ha0 ha
  subst ha0a
  obtain ⟨hrp, _⟩ := hreal
  obtain ⟨crec, ⟨_, hw, hM⟩, hcrec, hJ, _⟩ := hcom
  have hcc : crec = cre := Option.some.inj (hcrec.symm.trans ha)
  subst hcc
  have hlen : k'.J.length ≤ k.J.length + 1 := by rw [hJ]; simp
  -- the initial invariant
  have h0 : WalkInvariant k'.J obs crec a0 Λ k.M id (arrivals k.J obs crec (identities M0 k.J).channel)
      (identities M0 k.J) := by
    refine ⟨hpriv, fun r hr => by rw [renameEndpoint_id]; exact (hown r hr).1,
      fun r hr => by rw [renameEndpoint_id]; exact (hown r hr).2.1,
      fun r hr hd => (hown r hr).2.2 hd, fun r hr => ?_, fun r r' _ _ he => he⟩
    have hle : max obs (allocIndex ((identities M0 k.J).channel r.channel)) ≤ k.J.length :=
      Nat.max_le.2 ⟨hobs, allocIndex_le⟩
    rw [renameEndpoint_id, hJ, arrivals_snoc _ _ _ _ _ _ hle]
    simp only [ite_true, CommMonoid.add_zero]
  obtain ⟨αf, hf⟩ := walkInvariant_path (ℓ := ℓ) (gi := k.η) hlen lw t Λ Λ' k.M id ρ _ _ 1 h0
    hlx.2 hrp hw
  rw [← identities_commit (M0 := M0) hJ, ← hM] at hf
  obtain ⟨hup1, hup2, hup3⟩ := hupd
  have hdom : a0 ∈ k.M.2.dom := FinMap.mem_dom.2 (by rw [hpriv]; rfl)
  have hdom' : a0 ∈ k'.M.2.dom := FinMap.mem_dom.2 (by rw [hf.data]; rfl)
  have hT := commit_identities (ℓ := ℓ) (M0 := M0) k k' a0 t ⟨crec, ⟨‹_›, hw, hM⟩, hcrec, hJ, ‹_›⟩
  refine ⟨a0, (hT.1 a0 hdom hdom').trans ha, by rw [hup1]; exact hf.data, fun p hp => ?_⟩
  obtain ⟨r0, hr0, rfl⟩ := (hup2 p).1 hp
  refine ⟨hf.owner r0 hr0, ?_, fun hpd => ?_⟩
  · rw [hf.payload r0 hr0, hf.arrivals r0 hr0, hup3 r0 hr0]
  · obtain ⟨r1, hr1, he⟩ := (hup2 _).1 hpd
    have hr1d : r1 = r0.dual := hf.renameEndpoint_inj_dual hr1 hr0 (by rw [he]; rfl)
    rw [← hf.arrivals r0 hr0]; exact hf.bothEnds r0 hr0 (hr1d ▸ hr1)

end Entelia.Distributed
