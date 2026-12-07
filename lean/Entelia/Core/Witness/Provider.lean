/-
  Entelia-Core — Witness: the Generic Provider (`spec/core.md` C4.1), first stage `G = ∅`

  A Standard Program (C9) that conforms to contract P (C4.2). Implementation choices of this
  witness, not Core requirements (approved 2026-12-07):
  * one request per read step: a handler takes in a payload that is a single message; it
    queues `(m, ρ)` if `m` is a provisioning request accepted by the policy at that read
    (acceptance at intake), or ignores it;
  * one job per transition, first in first out. The head job `(m, ρ)` is executed if, on the
    transition's view, `ρ` is the provider's and `Prov` allows a child for it (eligibility at
    execution): spawn the child, dup across its spawn end and transfer the new end over `ρ`
    (the handover, C4.1 step 3), then write `ok [g]` through `ρ`, all in one commit. Otherwise
    it may be refused with a written refusal, or dropped;
  * no access grants in this first stage (`G = ∅`); C4.1 and contract P keep the general
    finite `G`, and the witness is extended to it later.
  The queue and its history invariant are local to this witness.
-/

import Entelia.Core.Proofs.Program
import Entelia.Core.Contract.Proofs.Linked

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

namespace Witness

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => Msgs Msg

/-- The parameters of the provider witness: the protocol and its answer messages, the
    provider role (requests, acceptance, `Prov`), the environment interpretation, and the
    encoding of the job queue. -/
structure ProviderParams (E Msg : Type) where
  π : Protocol E Msg
  role : Provider.Role E Msg
  ρE : EnvironmentInterpretation E (Msgs Msg)
  okMsg : Msg → List (Ref E) → Msg
  refMsg : Msg → Msg
  enc : List (Msg × Ref E) → Msgs Msg
  get : Msgs Msg → Option (List (Msg × Ref E))

namespace ProviderParams

variable (W : ProviderParams E Msg)

/-- The provisioning fragment for job `(m, ρ)` from data `d` (queue before) to `d'` (queue
    after): spawn the child with `v` (spawn end `⟨e, σ⟩`), dup across the spawn end
    allocating `⟨f, τ⟩`, transfer it over `ρ`, write `ok [⟨f, τ⟩]` through `ρ`. -/
def provFrag (d d' v : C) (e : E) (σ : Sign) (f : E) (τ : Sign) (ρ : Ref E) (m : Msg) :
    List (LStep E C) :=
  [.comp (d + v), .spawn v e σ, .dup ⟨e, σ⟩ f τ, .xfer ⟨f, τ⟩ ρ,
    .comp (d' + Msgs.single (W.okMsg m [⟨f, τ⟩])), .write ρ d' (Msgs.single (W.okMsg m [⟨f, τ⟩]))]

/-- The refusal fragment: write `refused` through `ρ`. -/
def refFrag (d' : C) (ρ : Ref E) (m : Msg) : List (LStep E C) :=
  [.comp (d' + Msgs.single (W.refMsg m)), .write ρ d' (Msgs.single (W.refMsg m))]

/-- The transitions: the head job is executed, refused or dropped. -/
def T (Λ : LView E C) (x : List (Msg × Ref E)) (o : List (LStep E C)) (x' : List (Msg × Ref E)) :
    Prop :=
  ∃ m ρ, x = (m, ρ) :: x' ∧
    (o = [] ∨ o = W.refFrag (W.enc x') ρ m ∨
     ∃ v e σ f τ, Λ.owned ρ ∧ W.role.prov { Λ with priv := W.enc x + v } (some ρ) m v [] ∧
       ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ [] (some ⟨f, τ.flip⟩) ∧
       o = W.provFrag (W.enc x) (W.enc x') v e σ f τ ρ m)

/-- C4.1, `G = ∅`: the provider witness for type `τ` of instance `I`. -/
def prog (I : Instance E C) (τ : I.T) : SProg I τ where
  X := List (Msg × Ref E)
  Ctl := Unit
  ctl _ := ()
  In := Empty
  get := W.get
  enc := W.enc
  Init x := x = []
  Admit _ _ e := ∃ p μ, e = .chan p (Msgs.single μ)
  H Λ x e x' := ∃ p μ, e = .chan p (Msgs.single μ) ∧
    (x' = x ∨ (W.role.isRequest μ ∧ W.role.accepts Λ p μ ∧ x' = x ++ [(μ, p)]))
  T := W.T
  Rest _ _ := True
  Rt _ _ := True
  Rh _ _ := True

end ProviderParams

/-! ## Generic facts -/

theorem lviewAfter_append :
    ∀ (Λ : LView E C) (w1 w2 : List (LStep E C)),
      lviewAfter Λ (w1 ++ w2) = (lviewAfter Λ w1).bind (fun Λ1 => lviewAfter Λ1 w2)
  | _, [], _ => rfl
  | Λ, s :: w1, w2 => by
    show (lapply Λ s).bind (fun Λ' => lviewAfter Λ' (w1 ++ w2)) =
      ((lapply Λ s).bind fun Λ' => lviewAfter Λ' w1).bind _
    cases lapply Λ s with
    | none => rfl
    | some Λ' => exact lviewAfter_append Λ' w1 w2

theorem lexecPath_append {ℓ : C → C → Prop} :
    ∀ {Λ : LView E C} {w1 w2 : List (LStep E C)} {r : Option (LView E C)} {Λ1 : LView E C},
      LExecPath ℓ Λ (w1 ++ w2) r → lviewAfter Λ w1 = some Λ1 → LExecPath ℓ Λ1 w2 r
  | _, [], _, _, _, h, h1 => by cases h1; exact h
  | Λ, s :: w1, w2, r, Λ1, ⟨_, h⟩, h1 => by
    change (lapply Λ s).bind (fun Λ' => lviewAfter Λ' w1) = some Λ1 at h1
    cases hs : lapply Λ s with
    | none => rw [hs] at h1; cases h1
    | some Λ' =>
      rw [hs] at h h1
      exact lexecPath_append h h1

theorem count_single_self (μ : Msg) : Msgs.count μ (Msgs.single μ) = 1 := by
  show [μ].count μ = 1
  simp

theorem count_single_pos {μ ν : Msg} (h : 0 < Msgs.count ν (Msgs.single μ)) : ν = μ := by
  change 0 < [μ].count ν at h
  rw [List.count_singleton] at h
  by_cases he : μ = ν
  · exact he.symm
  · simp [he] at h

theorem take_append_of_le {α : Type} {l1 l2 : List α} {i : Nat} (h : i ≤ l1.length) :
    (l1 ++ l2).take i = l1.take i := List.take_append_of_le_length h

/-! ## The intake of the provider witness -/

namespace ProviderParams

variable {W : ProviderParams E Msg} {I : Instance E (Msgs Msg)} {τ : I.T}


/-- What an intake of the provider witness does: it reaches its last view; it only appends
    jobs, each from a read of its single message through its endpoint, accepted on the view
    at that read; and it writes nothing, dups nothing and transfers nothing. -/
def IntakeFacts (W : ProviderParams E Msg) (Λ : LView E C) (x : List (Msg × Ref E))
    (wi : List (LStep E C)) (Λk : LView E C) (xk : List (Msg × Ref E)) : Prop :=
  lviewAfter Λ wi = some Λk ∧ (∀ p d v, LStep.write p d v ∉ wi) ∧
  (∀ s ∈ wi, ∀ q f σ, s ≠ LStep.dup q f σ) ∧ (∀ s ∈ wi, ∀ p r, s ≠ LStep.xfer p r) ∧
  ∃ new, xk = x ++ new ∧ ∀ j ∈ new, ∃ (i : Nat), ∃ u Λr, i < wi.length ∧
    wi[i]? = some (.read j.2 u (Msgs.single j.1)) ∧ lviewAfter Λ (wi.take i) = some Λr ∧
    W.role.isRequest j.1 ∧ W.role.accepts Λr j.2 j.1

theorem intake {Λ : LView E C} {x : List (Msg × Ref E)} {wi : List (LStep E C)} {Λk : LView E C}
    {xk : List (Msg × Ref E)} {evs : List (Ev E C (W.prog I τ).In)}
    (hi : (W.prog I τ).Intake Λ x wi Λk xk evs) : W.IntakeFacts Λ x wi Λk xk := by
  refine SProg.Intake.rec
    (motive := fun Λ x wi Λk xk _ _ => W.IntakeFacts Λ x wi Λk xk) ?_ ?_ ?_ hi
  · intro Λ x
    refine ⟨rfl, ?_, ?_, ?_, [], (List.append_nil x).symm, ?_⟩
    · intro _ _ _ h; exact absurd h List.not_mem_nil
    · intro _ h; exact absurd h List.not_mem_nil
    · intro _ h; exact absurd h List.not_mem_nil
    · intro _ h; exact absurd h List.not_mem_nil
  · intro Λ x x1 p u m w Λk xk evs _ hh _ ih
    obtain ⟨h1, h2, h3, h4, new, hxk, hnew⟩ := ih
    obtain ⟨p', μ, he, hx1⟩ := hh
    injection he with hp hm
    subst hp hm
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · intro p d v hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      · exact h2 p d v hm
    · intro s hs q f σ he
      subst he
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs
      · exact h3 _ hs q f σ rfl
    · intro s hs p r he
      subst he
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs
      · exact h4 _ hs p r rfl
    -- jobs: those of the rest, shifted by the two steps, and possibly this read's
    have shift : ∀ j ∈ new, ∃ (i : Nat), ∃ u' Λr,
        i < (LStep.read p u (Msgs.single μ) :: LStep.comp ((W.prog I τ).enc x1) :: w).length ∧
        (LStep.read p u (Msgs.single μ) :: LStep.comp ((W.prog I τ).enc x1) :: w)[i]? =
          some (.read j.2 u' (Msgs.single j.1)) ∧
        lviewAfter Λ ((LStep.read p u (Msgs.single μ) :: LStep.comp ((W.prog I τ).enc x1) :: w).take i) =
          some Λr ∧ W.role.isRequest j.1 ∧ W.role.accepts Λr j.2 j.1 := by
      intro j hj
      obtain ⟨i, u', Λr, hlt, hi', hv, hreq, hacc⟩ := hnew j hj
      refine ⟨i + 2, u', Λr, Nat.add_lt_add_right hlt 2, hi', ?_, hreq, hacc⟩
      rw [List.take_succ_cons, List.take_succ_cons]
      exact hv
    rcases hx1 with rfl | ⟨hreq, hacc, rfl⟩
    · exact ⟨new, hxk, shift⟩
    · refine ⟨(μ, p) :: new, ?_, fun j hj => ?_⟩
      · rw [hxk]; exact List.append_assoc (α := Msg × Ref E) x [(μ, p)] new
      rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨0, u, Λ, Nat.zero_lt_succ _, rfl, rfl, hreq, hacc⟩
      · exact shift j hj
  · intro _ _ _ i; exact Empty.elim (i : Empty)

/-- The shape of a non-empty commit of the provider witness: an intake from the decoded
    queue, then no transition or one, then the final Compute of the new queue. -/
theorem commit_shape {Λ : LView E C} {w : List (LStep E C)} (hB : (W.prog I τ).B Λ w)
    (hne : w ≠ []) :
    ∃ x0 wi Λk xk evs o x', W.get Λ.priv = some x0 ∧ (W.prog I τ).Intake Λ x0 wi Λk xk evs ∧
      ((o = [] ∧ x' = xk) ∨ W.T Λk xk o x') ∧ w = wi ++ o ++ [.comp (W.enc x')] ∧
      ∃ r, LExec I.ℓ Λ w r := by
  obtain ⟨x0, hx0, ⟨h0, _⟩ | ⟨wi, Λk, xk, evs, o, x', f, hi, ht, hf, hw, r, hl⟩⟩ := hB
  · exact absurd h0 hne
  refine ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ?_, ?_, r, hl⟩
  · rcases ht with ⟨h1, h2, _⟩ | ht
    · exact .inl ⟨h1, h2⟩
    · exact .inr ht
  · rcases hf with ⟨rfl, _⟩ | ⟨rfl, o', ho⟩
    · exact hw
    · -- no transition of the witness ends the executor
      exfalso
      rcases ht with ⟨rfl, _, _⟩ | ⟨m, ρ, _, hT⟩
      · cases o' <;> simp at ho
      · rcases hT with rfl | rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩
        · cases o' <;> simp at ho
        · simp only [refFrag] at ho
          match o', ho with
          | [_], ho => simp at ho
          | [], ho => simp at ho
          | _ :: _ :: _ :: _, ho => simp at ho
        · simp only [provFrag] at ho
          match o', ho with
          | [_, _, _, _, _], ho => simp at ho
          | [], ho => simp at ho
          | [_], ho => simp at ho
          | [_, _], ho => simp at ho
          | [_, _, _], ho => simp at ho
          | [_, _, _, _], ho => simp at ho
          | _ :: _ :: _ :: _ :: _ :: _ :: _, ho => simp at ho

/-- The view after a non-empty commit of the witness holds the new queue. -/
theorem final_priv {Λ Λ' : LView E C} {wi o : List (LStep E C)} {x' : List (Msg × Ref E)}
    (hl : LExec I.ℓ Λ (wi ++ o ++ [LStep.comp (W.enc x')]) (some Λ')) : Λ'.priv = W.enc x' := by
  rw [CEM.lexec_priv hl, lpriv_append_comp]

/-- The witness's commits do not end the executor. -/
theorem no_term {Λ : LView E C} {wi o : List (LStep E C)} {Λk : LView E C}
    {xk x' : List (Msg × Ref E)} {x0 : List (Msg × Ref E)} {evs : List (Ev E C (W.prog I τ).In)}
    (hi : (W.prog I τ).Intake Λ x0 wi Λk xk evs) (ht : (o = [] ∧ x' = xk) ∨ W.T Λk xk o x')
    {r : Option (LView E C)} (hl : LExec I.ℓ Λ (wi ++ o ++ [LStep.comp (W.enc x')]) r) :
    ∃ Λ', r = some Λ' := by
  cases r with
  | some Λ' => exact ⟨Λ', rfl⟩
  | none =>
    exfalso
    have hterm := lexecPath_none_term hl.2
    rcases List.mem_append.1 hterm with hterm | hterm
    · rcases List.mem_append.1 hterm with hterm | hterm
      · exact intake_no_term hi hterm
      · rcases ht with ⟨rfl, _⟩ | ⟨m, ρ, _, rfl | rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩⟩
        · cases hterm
        · cases hterm
        · simp [refFrag] at hterm
        · simp [provFrag] at hterm
    · simp at hterm
where
  intake_no_term : ∀ {Λ : LView E C} {x : List (Msg × Ref E)} {wi : List (LStep E C)}
      {Λk : LView E C} {xk : List (Msg × Ref E)} {evs : List (Ev E C (W.prog I τ).In)},
      (W.prog I τ).Intake Λ x wi Λk xk evs → LStep.term ∉ wi := by
    intro Λ x wi Λk xk evs hi
    refine SProg.Intake.rec (motive := fun _ _ wi _ _ _ _ => LStep.term ∉ wi) ?_ ?_ ?_ hi
    · intro _ _; exact List.not_mem_nil
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih
      simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih
    · intro _ _ _ i; exact Empty.elim (i : Empty)

/-! ## The queue invariant (local to the witness) -/

/-- Every queued job `(m, ρ)` was read, as the message of a read through `ρ` in a commit
    before `k`, and accepted by the policy on the view at that read. -/
def Jobs (W : ProviderParams E Msg) (h : List (CommittedExecution E C)) (k : Nat)
    (x : List (Msg × Ref E)) : Prop :=
  ∀ j ∈ x, ∃ ro : MessageOccurrence Msg, ro.step.1 < k ∧ ReadOccurrence h ro j.2 ∧
    ro.message = j.1 ∧ ∃ Λ, viewAt h ro.step = some Λ ∧ W.role.accepts Λ j.2 j.1

theorem jobs_mono {h : List (CommittedExecution E C)} {k k' : Nat} {x : List (Msg × Ref E)}
    (hj : W.Jobs h k x) (hk : k ≤ k') : W.Jobs h k' x := by
  intro j hm
  obtain ⟨ro, hlt, hr⟩ := hj j hm
  exact ⟨ro, Nat.lt_of_lt_of_le hlt hk, hr⟩

theorem jobs_sub {h : List (CommittedExecution E C)} {k : Nat} {x y : List (Msg × Ref E)}
    (hj : W.Jobs h k x) (hs : ∀ j ∈ y, j ∈ x) : W.Jobs h k y :=
  fun j hm => hj j (hs j hm)

/-- The intake of commit `k` keeps the invariant, with the jobs it queues read in commit `k`. -/
theorem jobs_intake {h : List (CommittedExecution E C)} {k : Nat} {c : CommittedExecution E C}
    (hk : h[k]? = some c) {wi rest : List (LStep E C)} (hw : c.steps = wi ++ rest)
    {x : List (Msg × Ref E)} {Λk : LView E C} {xk : List (Msg × Ref E)}
    {evs : List (Ev E C (W.prog I τ).In)} (hi : (W.prog I τ).Intake c.view x wi Λk xk evs)
    (hj : W.Jobs h k x) : W.Jobs h (k + 1) xk := by
  obtain ⟨-, -, -, -, new, hxk, hnew⟩ := intake hi
  subst hxk
  intro j hm
  rcases List.mem_append.1 hm with hm | hm
  · exact jobs_mono hj (Nat.le_succ k) j hm
  · obtain ⟨i, u, Λr, hlt, hri, hv, -, hacc⟩ := hnew j hm
    refine ⟨⟨(k, i), j.1, 0⟩, Nat.lt_succ_self k, ⟨u, Msgs.single j.1, ?_, ?_⟩, rfl, Λr, ?_, hacc⟩
    · simp only [stepAt, hk, Option.bind_some, hw]
      rw [List.getElem?_append_left hlt]; exact hri
    · show 0 < Msgs.count j.1 (Msgs.single j.1)
      rw [count_single_self]; exact Nat.one_pos
    · simp only [viewAt, hk, Option.bind_some, hw]
      rw [take_append_of_le (Nat.le_of_lt hlt)]; exact hv

/-- The decoded queue at the start of every commit of a linked history of the witness, from
    an empty queue, satisfies the invariant. -/
theorem jobs_invariant (hget : ∀ x, W.get (W.enc x) = some x) {d0 : C}
    (h0 : W.get d0 = some []) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.prog I τ).B c.view c.steps) :
    ∀ k c, h[k]? = some c → ∃ x, W.get c.view.priv = some x ∧ W.Jobs h k x := by
  obtain ⟨hfirst, hnext⟩ := linked_get hl
  intro k
  induction k with
  | zero =>
    intro c hc
    have := hfirst c hc
    injection this with hd
    exact ⟨[], hd ▸ h0, fun _ hm => absurd hm List.not_mem_nil⟩
  | succ k ih =>
    intro c' hc'
    have hlt : k < h.length := by
      have := (List.getElem?_eq_some_iff.1 hc').1; omega
    have hc : h[k]? = some h[k] := List.getElem?_eq_getElem hlt
    obtain ⟨x, hx, hj⟩ := ih h[k] hc
    have hfin := hnext k h[k] c' hc hc'
    have hBc := hB h[k] (List.getElem_mem hlt)
    by_cases hne : h[k].steps = []
    · simp only [commitFinal, hne, lviewAfter, Option.map_some] at hfin
      injection hfin with hp
      exact ⟨x, hp ▸ hx, jobs_mono hj (Nat.le_succ k)⟩
    · obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ := ProviderParams.commit_shape hBc hne
      rw [hx] at hx0; injection hx0 with hx0; subst hx0
      obtain ⟨Λ', rfl⟩ := no_term hi ht (hw ▸ hlx)
      have hv : commitFinal h[k] = some Λ' := by
        simp only [commitFinal]; exact lexecPath_lviewAfter hlx.2
      rw [hv] at hfin; injection hfin with hp
      have hp : Λ'.priv = c'.view.priv := hp
      have hpr : Λ'.priv = W.enc x' := final_priv (hw ▸ hlx)
      refine ⟨x', by rw [← hp, hpr]; exact hget x', ?_⟩
      have hjk := jobs_intake hc (by rw [hw, List.append_assoc]) hi hj
      rcases ht with ⟨-, rfl⟩ | ⟨m, ρ, hxk, -⟩
      · exact hjk
      · exact jobs_sub hjk (fun j hm => by rw [hxk]; exact List.mem_cons_of_mem _ hm)

end ProviderParams

/-! ## Generic facts on positions and the child's endpoints -/

theorem getElem?_mid {α : Type} (wi L M : List α) {i : Nat} (hi : i < L.length) :
    (wi ++ L ++ M)[wi.length + i]? = L[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem take_mid {α : Type} (wi L M : List α) {i : Nat} (hi : i ≤ L.length) :
    (wi ++ L ++ M).take (wi.length + i) = wi ++ L.take i := by
  rw [List.append_assoc, List.take_append, Nat.add_sub_cancel_left, List.take_append_of_le_length hi,
    List.take_of_length_le (Nat.le_add_right _ _)]

theorem childFold_append (q : Ref E) (i : Nat) :
    ∀ (j : Nat) (Ch : List (Ref E)) (w1 w2 : List (LStep E C)),
      Provider.childFold q i j Ch (w1 ++ w2) =
        Provider.childFold q i (j + w1.length) (Provider.childFold q i j Ch w1) w2
  | _, _, [], _ => rfl
  | j, Ch, t :: w1, w2 => by
    show Provider.childFold q i (j + 1) _ (w1 ++ w2) = _
    rw [childFold_append q i (j + 1) _ w1 w2, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    rfl

theorem childFold_before (q : Ref E) (i : Nat) :
    ∀ (j : Nat) (w : List (LStep E C)), j + w.length ≤ i → Provider.childFold q i j [] w = []
  | _, [], _ => rfl
  | j, t :: w, h => by
    simp only [List.length_cons] at h
    have hj : j ≠ i := fun he => by
      subst he; exact absurd h (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos _)))
    have h' : j + 1 + w.length ≤ i := by rw [Nat.add_assoc, Nat.add_comm 1]; exact h
    show Provider.childFold q i (j + 1) (if j = i then [q.dual] else Provider.childStep [] t) w = []
    simp only [hj, ↓reduceIte]
    have : Provider.childStep ([] : List (Ref E)) t = [] := by cases t <;> simp [Provider.childStep]
    rw [this]
    exact childFold_before q i (j + 1) w h'

namespace ProviderParams

variable {W : ProviderParams E Msg} {I : Instance E (Msgs Msg)} {τ : I.T}

/-! ## The provisioning fragment -/

/-- The local legality of the provisioning fragment: the child's channel and the handover
    channel are fresh, so neither is the channel of the requester's end `ρ`. -/
theorem prov_fresh {Λk : LView E C} {d d' v : C} {e : E} {σ : Sign} {f : E} {τ' : Sign}
    {ρ : Ref E} {m : Msg} {r : Option (LView E C)} {ℓ : C → C → Prop}
    (hp : LExecPath ℓ Λk (W.provFrag d d' v e σ f τ' ρ m ++ [LStep.comp (W.enc x')]) r)
    (hown : Λk.owned ρ) : ρ.chan ≠ e ∧ ρ.chan ≠ f := by
  simp only [provFrag, List.cons_append, LExecPath, lapply, LLegal] at hp
  obtain ⟨-, ⟨-, hsp⟩, ⟨-, hdup⟩, -⟩ := hp
  refine ⟨fun he => hsp ⟨ρ.sign, ?_⟩, fun hf => hdup ⟨ρ.sign, ?_⟩⟩
  · rw [← he]; exact hown
  · rw [← hf]; exact .inl hown

/-- The commit of a provisioning transition has the effect of contract P (C4.2) with
    `G = ∅`: the spawn at `n₀ + 1`, the handover dup at `n₀ + 2` and transfer at `n₀ + 3`,
    and the child holding exactly its spawn end's dual and its handover end. -/
theorem prov_effect {Λ Λk : LView E C} {wi : List (LStep E C)} {xk x' : List (Msg × Ref E)}
    {v : C} {e : E} {σ : Sign} {f : E} {τ' : Sign} {ρ : Ref E} {m : Msg}
    (hwi : lviewAfter Λ wi = some Λk) (hfe : ρ.chan ≠ e) (hff : ρ.chan ≠ f)
    (hprov : W.role.prov { Λk with priv := W.enc xk + v } (some ρ) m v [])
    (henv : ProvisioningEnvironment W.ρE v ⟨e, σ.flip⟩ [] (some ⟨f, τ'.flip⟩)) :
    Provider.ProvisioningResult (ProvisioningEnvironment W.ρE) W.role m (some ρ) [⟨f, τ'⟩] Λ
      (wi ++ W.provFrag (W.enc xk) (W.enc x') v e σ f τ' ρ m ++ [LStep.comp (W.enc x')])
      [wi.length + 1, wi.length + 2, wi.length + 3] := by
  refine ⟨wi.length + 1, ⟨e, σ⟩, v, [], some ⟨wi.length + 2, wi.length + 3, f, τ'⟩,
    ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_, henv, ?_, ?_⟩
  · rw [getElem?_mid _ _ _ (by simp [provFrag])]; rfl
  · refine ⟨{ Λk with priv := W.enc xk + v }, ?_, hprov⟩
    rw [take_mid _ _ _ (by simp [provFrag]), lviewAfter_append, hwi]
    rfl
  · refine ⟨?_, ?_, rfl⟩
    · rw [getElem?_mid _ _ _ (by simp [provFrag])]; rfl
    · rw [getElem?_mid _ _ _ (by simp [provFrag])]; rfl
  · intro j
    constructor
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact .inl h
      rcases List.mem_cons.1 h with h | h
      · exact .inr (.inr ⟨_, rfl, .inl h⟩)
      rcases List.mem_cons.1 h with h | h
      · exact .inr (.inr ⟨_, rfl, .inr h⟩)
      · exact absurd h List.not_mem_nil
    · rintro (h | ⟨a, ha, -⟩ | ⟨hd, hh, h | h⟩)
      · rw [h]; exact List.mem_cons_self
      · exact absurd ha List.not_mem_nil
      · cases hh; rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · cases hh; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro r
    have n2 : wi.length + 1 + 1 ≠ wi.length + 1 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 0))
    have n3 : wi.length + 1 + 1 + 1 ≠ wi.length + 1 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 1))
    have n4 : wi.length + 1 + 1 + 1 + 1 ≠ wi.length + 1 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 2))
    have n5 : wi.length + 1 + 1 + 1 + 1 + 1 ≠ wi.length + 1 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 3))
    have n6 : wi.length + 1 + 1 + 1 + 1 + 1 + 1 ≠ wi.length + 1 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 4))
    have hc : Provider.childHeld ⟨e, σ⟩ (wi.length + 1)
        (wi ++ W.provFrag (W.enc xk) (W.enc x') v e σ f τ' ρ m ++ [LStep.comp (W.enc x')]) =
        [⟨f, τ'.flip⟩, ⟨e, σ.flip⟩] := by
      unfold Provider.childHeld
      rw [List.append_assoc, childFold_append, childFold_before _ _ 0 wi (by rw [Nat.zero_add]; exact Nat.le_succ _), Nat.zero_add]
      have hm1 : (⟨e, σ⟩ : Ref E).dual ∈ [(⟨e, σ⟩ : Ref E).dual] := List.mem_cons_self
      have hm2 : ¬ ρ.dual ∈ [(⟨f, τ'.flip⟩ : Ref E), (⟨e, σ⟩ : Ref E).dual] := by
        intro hm
        rcases List.mem_cons.1 hm with hm | hm
        · exact hff (congrArg Ref.chan hm)
        rcases List.mem_cons.1 hm with hm | hm
        · exact hfe (congrArg Ref.chan hm)
        · exact absurd hm List.not_mem_nil
      simp only [provFrag, List.cons_append, List.nil_append, Provider.childFold, Provider.childStep,
        n2, n3, n4, n5, n6, ↓reduceIte, hm1, hm2]
      rfl
    rw [hc]
    constructor
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact .inr (.inr ⟨_, rfl, h⟩)
      rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact absurd h List.not_mem_nil
    · rintro (h | ⟨a, ha, -⟩ | ⟨hd, hh, h⟩)
      · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact absurd ha List.not_mem_nil
      · cases hh; rw [h]; exact List.mem_cons_self

/-! ## Conformance to contract P -/

/-- The answer messages of the witness are the protocol's answers: `ok N` and `refused`. -/
structure Answers (W : ProviderParams E Msg) : Prop where
  ok : ∀ m N, W.π.ans (W.okMsg m N) = some (m, .ok N)
  refused : ∀ m, W.π.ans (W.refMsg m) = some (m, .refused)

/-- X1 for the provider witness: on a linked history of its commits from an empty queue,
    every ok-answer to one of its requests is grounded in an accepted read of that request
    (acceptance at intake) and in a commit with the effect of contract P (eligibility and
    `Prov` at execution, `G = ∅`, with the handover). -/
theorem answers_grounded (hans : W.Answers) (hget : ∀ x, W.get (W.enc x) = some x) {d0 : C}
    (h0 : W.get d0 = some []) {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.prog I τ).B c.view c.steps) :
    AnswersGrounded W.π W.role.isRequest W.role.accepts
      (fun m cb N Λ lw S => Provider.ProvisioningResult (ProvisioningEnvironment W.ρE) W.role m
        (some cb) N Λ lw S) h := by
  intro mo cb m N ⟨⟨d, v, hst, hcnt⟩, hans'⟩ _
  cases hk : h[mo.step.1]? with
  | none => simp [stepAt, hk] at hst
  | some c =>
  have hs : c.steps[mo.step.2]? = some (LStep.write cb d v) := by simpa [stepAt, hk] using hst
  obtain ⟨x, hx, hj⟩ := jobs_invariant hget h0 hl hB mo.step.1 c hk
  have hne : c.steps ≠ [] := fun he => by rw [he] at hs; simp at hs
  obtain ⟨x0, wi, Λk, xk, evs, o, x', hx0, hi, ht, hw, r, hlx⟩ :=
    ProviderParams.commit_shape (hB c (List.mem_of_getElem? hk)) hne
  rw [hx] at hx0; injection hx0 with hx0; subst hx0
  obtain ⟨hwi, hnw, -, -, -⟩ := intake hi
  have hjk := jobs_intake hk (by rw [hw, List.append_assoc]) hi hj
  have hmem : LStep.write cb d v ∈ c.steps := List.mem_of_getElem? hs
  rw [hw] at hmem
  rcases List.mem_append.1 hmem with hmem | hmem
  · rcases List.mem_append.1 hmem with hmem | hmem
    · exact absurd hmem (hnw cb d v)
    · rcases ht with ⟨rfl, -⟩ | ⟨m0, ρ, hxk, rfl | rfl | ⟨v', e, σ, f, τ', hown, hprov, henv, rfl⟩⟩
      · cases hmem
      · cases hmem
      · simp only [refFrag, List.mem_cons, LStep.write.injEq, List.mem_nil_iff, or_false,
          reduceCtorEq, false_or] at hmem
        obtain ⟨-, -, rfl⟩ := hmem
        rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt), hans.refused] at hans'
        cases hans'
      · simp only [provFrag, List.mem_cons, LStep.write.injEq, List.mem_nil_iff, or_false,
          reduceCtorEq, false_or] at hmem
        obtain ⟨rfl, -, rfl⟩ := hmem
        rw [count_single_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt), hans.ok] at hans'
        injection hans' with hans'
        injection hans' with hm hN
        injection hN with hN
        subst hm hN
        obtain ⟨ro, hlt, hr, hmsg, Λr, hv, hacc⟩ := hjk (m0, cb) (by rw [hxk]; exact List.mem_cons_self)
        have hle : ro.step.1 ≤ mo.step.1 := Nat.le_of_lt_succ hlt
        refine ⟨ro, hr, hmsg, hle, ⟨Λr, hv, hacc⟩, mo.step.1, c,
          [wi.length + 1, wi.length + 2, wi.length + 3], hle, Nat.le_refl _, hk, ?_⟩
        have hp := lexecPath_append (by rw [hw, List.append_assoc] at hlx; exact hlx.2) hwi
        obtain ⟨hfe, hff⟩ := prov_fresh hp hown
        rw [hw]
        exact prov_effect hwi hfe hff hprov henv
  · simp at hmem

/-- C4.2 (contract P) for the provider witness, on a linked history of its commits from an
    empty queue, when the protocol keeps `Stop` out of its requests. -/
theorem provider_contract (hans : W.Answers) (hstop : StopReserved W.π W.role.isRequest)
    (hget : ∀ x, W.get (W.enc x) = some x) {d0 : C} (h0 : W.get d0 = some [])
    {h : List (CommittedExecution E C)} (hl : Linked (some d0) h)
    (hB : ∀ c ∈ h, (W.prog I τ).B c.view c.steps) :
    Provider.Contract W.π W.ρE W.role h :=
  ⟨answers_grounded hans hget h0 hl hB, hstop⟩

end ProviderParams

/-! ## Run-level corollary -/

section Run

variable {Wk X U E0 : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
variable {ℓ : Msgs Msg → Msgs Msg → Prop}

/-- C4.2 along a Core run: a provider executor `cre` whose commits follow the witness
    (conformance, a Worker contract, SEM S3) and whose creation data decode to an empty queue
    satisfies contract P on its retained history at every prefix of the run, restores
    included. -/
theorem ProviderParams.provider_conforms {W : ProviderParams (CName E0 X) Msg}
    {I : Instance (CName E0 X) (Msgs Msg)} {τ : I.T}
    {M0 : RawState4 U (CName E0 X) (Msgs Msg)} {tr : List (TraceStep Wk X U (CName E0 X) (Msgs Msg))}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) (hans : W.Answers)
    (hstop : StopReserved W.π W.role.isRequest) (hget : ∀ x, W.get (W.enc x) = some x)
    {cre : Cre U}
    (hinit : ∀ t ≤ tr.length, ∀ d, creData M0 (stateAt M0 tr t).k.J cre = some d → W.get d = some [])
    (hB : ConformsThroughout (fun h => ∀ c ∈ h, (W.prog I τ).B c.view c.steps) cre tr) :
    ConformsThroughout (Provider.Contract W.π W.ρE W.role) cre tr := by
  intro t ht
  have hl := retained_linked hrun hv t ht cre
  cases hh : retainedHistory cre (tr.take t) with
  | nil =>
    exact ⟨answers_grounded_of_no_answer fun mo _ _ _ _ ⟨⟨_, _, hst, _⟩, _⟩ => by
      simp [stepAt] at hst, hstop⟩
  | cons c h' =>
    rw [hh] at hl
    have hd := hl.1
    have hB' := hB t ht
    rw [hh] at hB'
    exact ProviderParams.provider_contract hans hstop hget (hinit t ht _ hd) (hd ▸ hl) hB'

end Run

end Witness

end Entelia.Core
