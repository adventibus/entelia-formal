/-
  Entelia-SEL — Proofs: resumption from committed state item 1, observable write and the call/reply boundary
  (`spec/sel.md`: the theorems of the library)

  `observable_write : ObservableWrite ℓ M0` and `call_reply_boundary : CallReplyBoundary ℓ M0 P`,
  the stated propositions, unchanged.

  A message in the incoming payload of an endpoint of a right's view was written through the
  peer either in the journal below the right's `observedAt` or by a record of the right's own
  executor (`viewIncomingWritten_run`): at acquire the view is the payload (message provenance,
  `payload_provenance`), and a commit's new view keeps the old view's messages or adds the
  commit's own writes (`incomingFrom_path`; under canonical names the renaming is the identity,
  `rpath_id_of_canonical`). A local read of `μ` through `c` with no own write of `μ` through `c̄`
  reads from the right's view (`incomingFrom_path` again), so the write is below `observedAt`.

  For (c), the earliest write of the reply is by `S`; `originFrom_of_run` gives its retained
  commit, keyed grounding (method and principles) a read of the call at or before it in `S`'s history (journal
  order, `retained_journal_order`), and message provenance on the journal just after that read a write of the
  call through `c` before it, by `a` (C3′).
-/

import Entelia.SEL.Proofs.CallCorrespondence
import Entelia.Core.Contract.Proofs.Linked

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

/-! ## Incoming payloads along a local execution -/

section Local

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

/-- Along a local execution from `Λ0` with steps `lw` so far, ending at `Λ`: a message `μ` in
    the incoming payload of an endpoint of `Λ` was in it, on an endpoint of `Λ0`, or a step of
    `lw` wrote it through the peer. The proof invariant of `incomingFrom_path`. -/
def IncomingFrom (μ : Msg) (Λ0 : LocalView E (MessageMultiset Msg)) (lw : List (LocalStep E (MessageMultiset Msg)))
    (Λ : LocalView E (MessageMultiset Msg)) : Prop :=
  ∀ p, Λ.owned p → 0 < MessageMultiset.count μ (Λ.incoming p) →
    (Λ0.owned p ∧ 0 < MessageMultiset.count μ (Λ0.incoming p)) ∨
    ∃ d v, LocalStep.write p.dual d v ∈ lw ∧ 0 < MessageMultiset.count μ v

theorem incomingFrom_refl (μ : Msg) (Λ0 : LocalView E (MessageMultiset Msg)) : IncomingFrom μ Λ0 [] Λ0 :=
  fun _ hp hc => .inl ⟨hp, hc⟩

theorem IncomingFrom.mono {μ : Msg} {Λ0 Λ : LocalView E (MessageMultiset Msg)} {lw lw' : List (LocalStep E (MessageMultiset Msg))}
    (h : IncomingFrom μ Λ0 lw Λ) (hs : ∀ s ∈ lw, s ∈ lw') : IncomingFrom μ Λ0 lw' Λ := by
  intro p hp hc
  rcases h p hp hc with h1 | ⟨d, v, hm, hv⟩
  · exact .inl h1
  · exact .inr ⟨d, v, hs _ hm, hv⟩

/-- A read of `μ` on a view is a read of a message in the incoming payload of an owned
    endpoint. -/
theorem read_incoming {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {μ : Msg}
    {Λ : LocalView E (MessageMultiset Msg)} {c : Endpoint E} {u v : MessageMultiset Msg}
    (hL : LegalLocalStep ℓ Λ (.read c u v)) (hv : 0 < MessageMultiset.count μ v) :
    Λ.owned c ∧ 0 < MessageMultiset.count μ (Λ.incoming c) := by
  obtain ⟨ho, he⟩ := hL
  refine ⟨ho, ?_⟩
  rw [he, MessageMultiset.count_add]
  omega

/-- One legal local step keeps `IncomingFrom`, with the step added. -/
theorem incomingFrom_step {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {μ : Msg}
    {Λ0 Λ Λ1 : LocalView E (MessageMultiset Msg)} {lw : List (LocalStep E (MessageMultiset Msg))}
    {s : LocalStep E (MessageMultiset Msg)}
    (hI : IncomingFrom μ Λ0 lw Λ) (hL : LegalLocalStep ℓ Λ s) (hs : applyLocalStep Λ s = some Λ1) :
    IncomingFrom μ Λ0 (lw ++ [s]) Λ1 := by
  have hI' : IncomingFrom μ Λ0 (lw ++ [s]) Λ := hI.mono fun t ht => List.mem_append_left _ ht
  have hmem : s ∈ lw ++ [s] := List.mem_append_right _ (List.mem_singleton_self _)
  cases s with
  | compute d' =>
    injection hs with hs; subst hs
    exact hI'
  | write p d v =>
    injection hs with hs; subst hs
    intro q hq hc
    simp only [setAt] at hc
    split at hc
    · next he =>
      subst he
      rw [MessageMultiset.count_add] at hc
      rcases Nat.eq_zero_or_pos (MessageMultiset.count μ v) with hv | hv
      · exact hI' _ hq (by omega)
      · refine .inr ⟨d, v, ?_, hv⟩
        rw [Endpoint.dual_dual]
        exact hmem
    · exact hI' q hq hc
  | read p u v =>
    injection hs with hs; subst hs
    intro q hq hc
    simp only [setAt] at hc
    split at hc
    · next he =>
      subst he
      obtain ⟨_, hinc⟩ := hL
      refine hI' _ hq ?_
      rw [hinc, MessageMultiset.count_add]
      omega
    · exact hI' q hq hc
  | spawn v e σ =>
    injection hs with hs; subst hs
    intro q hq hc
    simp only [setAt] at hc
    split at hc
    · exact absurd hc (Nat.lt_irrefl 0)
    · next hne =>
      rcases hq with hq | hq
      · exact hI' q hq hc
      · exact absurd hq hne
  | duplicate q' f σ =>
    injection hs with hs; subst hs
    intro q hq hc
    simp only [setAt] at hc
    split at hc
    · exact absurd hc (Nat.lt_irrefl 0)
    · next hne1 =>
      split at hc
      · exact absurd hc (Nat.lt_irrefl 0)
      · next hne2 =>
        rcases hq with (hq | hq) | ⟨hq, _⟩
        · exact hI' q hq hc
        · exact absurd hq hne2
        · exact absurd hq hne1
  | transfer p q' =>
    injection hs with hs; subst hs
    intro q hq hc
    exact hI' q hq.1 hc
  | close e =>
    injection hs with hs; subst hs
    intro q hq hc
    exact hI' q hq.1 hc
  | terminate => cases hs

/-- **Incoming payloads along a local execution.** From a view satisfying `IncomingFrom`
    after `pre`, every view the path reaches satisfies it after `pre ++ lw`, and every read of
    `μ` in `lw` through `c` reads a message that was in `Λ0` on an owned `c`, or that a step of
    `pre ++ lw` wrote through `c̄`. -/
theorem incomingFrom_path {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {μ : Msg}
    {Λ0 : LocalView E (MessageMultiset Msg)} :
    ∀ {lw : List (LocalStep E (MessageMultiset Msg))} {Λ : LocalView E (MessageMultiset Msg)}
      {r : Option (LocalView E (MessageMultiset Msg))} {pre : List (LocalStep E (MessageMultiset Msg))},
      IncomingFrom μ Λ0 pre Λ → LocalExecutionPath ℓ Λ lw r →
      (∀ Λ', r = some Λ' → IncomingFrom μ Λ0 (pre ++ lw) Λ') ∧
      (∀ c u v, LocalStep.read c u v ∈ lw → 0 < MessageMultiset.count μ v →
        (Λ0.owned c ∧ 0 < MessageMultiset.count μ (Λ0.incoming c)) ∨
        ∃ d v', LocalStep.write c.dual d v' ∈ pre ++ lw ∧ 0 < MessageMultiset.count μ v')
  | [], Λ, r, pre, hI, hp => by
    refine ⟨fun Λ' hr => ?_, fun c u v hm _ => absurd hm List.not_mem_nil⟩
    have hp' : r = some Λ := hp
    rw [hp'] at hr
    cases hr
    rw [List.append_nil]
    exact hI
  | s :: lw, Λ, r, pre, hI, hp => by
    obtain ⟨hL, hrest⟩ := hp
    have hsub : ∀ t ∈ pre, t ∈ pre ++ s :: lw := fun t ht => List.mem_append_left _ ht
    -- a read at the head reads from `Λ`
    have hhead : ∀ c u v, s = LocalStep.read c u v → 0 < MessageMultiset.count μ v →
        (Λ0.owned c ∧ 0 < MessageMultiset.count μ (Λ0.incoming c)) ∨
        ∃ d v', LocalStep.write c.dual d v' ∈ pre ++ s :: lw ∧ 0 < MessageMultiset.count μ v' := by
      intro c u v hs hv
      subst hs
      obtain ⟨ho, hc⟩ := read_incoming hL hv
      exact (hI.mono hsub) c ho hc
    cases happ : applyLocalStep Λ s with
    | none =>
      rw [happ] at hrest
      obtain ⟨hnil, hr⟩ := hrest
      subst hnil
      refine ⟨fun Λ' h' => (by rw [hr] at h'; cases h'), fun c u v hm hv => ?_⟩
      rw [List.mem_singleton] at hm
      exact hhead c u v hm.symm hv
    | some Λ1 =>
      rw [happ] at hrest
      have hI1 := incomingFrom_step hI hL happ
      obtain ⟨h1, h2⟩ := incomingFrom_path hI1 hrest
      have he : pre ++ [s] ++ lw = pre ++ s :: lw := by simp
      rw [he] at h1 h2
      refine ⟨h1, fun c u v hm hv => ?_⟩
      rcases List.mem_cons.1 hm with hm | hm
      · exact hhead c u v hm.symm hv
      · exact h2 c u v hm hv

end Local

/-! ## Incoming payloads of held views -/

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}
variable {tr : List (TraceStep W X U (ChannelName E0 X) (MessageMultiset Msg))}

/-- The proof invariant of `viewIncomingWritten_run`: a message in the incoming payload of an
    endpoint of a held view was written through the peer by a record below the right's
    `observedAt`, or by a record of the right's executor. -/
def ViewIncomingWritten (s : DEMState W X U (ChannelName E0 X) (MessageMultiset Msg)) : Prop :=
  ∀ cre (r : Right W X (ChannelName E0 X) (MessageMultiset Msg)), s.right cre = some r →
    ∀ p μ, r.view.owned p → 0 < MessageMultiset.count μ (r.view.incoming p) →
      (∃ (k : Nat), ∃ rec, k < r.observedAt ∧ s.k.J[k]? = some rec ∧
        0 < MessageMultiset.count μ (pathWrites p.dual rec.steps)) ∨
      (∃ (k : Nat), ∃ rec : Record U (ChannelName E0 X) (MessageMultiset Msg), s.k.J[k]? = some rec ∧
        rec.actorIdentity = cre ∧ 0 < MessageMultiset.count μ (pathWrites p.dual rec.steps))

theorem written_append {J : List (Record U E C)} {l : List (Record U E C)} {cre : ExecutorIdentity U}
    {obs : Nat} {p : Endpoint E} {μ : Msg}
    (h : (∃ (k : Nat), ∃ rec, k < obs ∧ J[k]? = some rec ∧ 0 < MessageMultiset.count μ (pathWrites p.dual rec.steps)) ∨
      (∃ (k : Nat), ∃ rec : Record U E C, J[k]? = some rec ∧ rec.actorIdentity = cre ∧
        0 < MessageMultiset.count μ (pathWrites p.dual rec.steps))) :
    (∃ (k : Nat), ∃ rec, k < obs ∧ (J ++ l)[k]? = some rec ∧ 0 < MessageMultiset.count μ (pathWrites p.dual rec.steps)) ∨
      (∃ (k : Nat), ∃ rec : Record U E C, (J ++ l)[k]? = some rec ∧ rec.actorIdentity = cre ∧
        0 < MessageMultiset.count μ (pathWrites p.dual rec.steps)) := by
  rcases h with ⟨k, rec, hk, hr, hw⟩ | ⟨k, rec, hr, ha, hw⟩
  · exact .inl ⟨k, rec, hk, by rw [List.getElem?_append_left (Entelia.Core.lt_length_of_getElem?_eq_some hr)]; exact hr, hw⟩
  · exact .inr ⟨k, rec, by rw [List.getElem?_append_left (Entelia.Core.lt_length_of_getElem?_eq_some hr)]; exact hr, ha, hw⟩

theorem payloadOf_getD (M : RawState4 U E C) (p : Endpoint E) : (payloadOf M p).getD 0 = payloadAt M p := by
  unfold payloadOf payloadAt
  split <;> rfl

theorem count_pathWrites_ge {μ : Msg} {q : Endpoint E} :
    ∀ {tg : List (GlobalStep U E C)} {i : Nat} {d v : C}, tg[i]? = some (.write q d v) →
      MessageMultiset.count μ v ≤ MessageMultiset.count μ (pathWrites q tg)
  | [], _, _, _, h => by simp at h
  | t :: tg, 0, d, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    show _ ≤ MessageMultiset.count μ (stepWrites q (.write q d v) + pathWrites q tg)
    rw [MessageMultiset.count_add]
    simp only [stepWrites, ↓reduceIte]
    omega
  | t :: tg, i + 1, d, v, h => by
    have := count_pathWrites_ge (μ := μ) (tg := tg) (by simpa using h)
    show _ ≤ MessageMultiset.count μ (stepWrites q t + pathWrites q tg)
    rw [MessageMultiset.count_add]
    omega

/-- `ViewIncomingWritten` across one Concrete Execution Model transition from a reachable state, given
    canonical names for its commit. -/
theorem viewIncomingWritten_step (hv : Valid4 M0) (h0 : ∀ p, payloadAt M0 p = 0)
    {s s' : DEMState W X U E C} {l : Label W X U E C} (hreach : CEMReachable ℓ M0 s)
    (hI : ViewIncomingWritten s) (hstep : CEMStep ℓ M0 s l s')
    (hcan : ∀ cre w x n lw, l = .commit cre w x n lw → ∀ r, s.right cre = some r → CanonicalNames r.id r.count 1 lw) :
    ViewIncomingWritten s' := by
  cases hstep with
  | other hd hne =>
    cases hd with
    | forget => exact hI
    | @acquire cre w x a _ _ _ _ =>
      intro cre0 r hr p μ hp hc
      simp only [setAt] at hr
      split at hr
      · injection hr with hr
        subst hr
        change 0 < MessageMultiset.count μ ((payloadOf s.k.M p.dual).getD 0) at hc
        rw [payloadOf_getD] at hc
        have hG5 := payload_provenance hv h0 hreach p.dual μ
        obtain ⟨k, rec, hk, hw⟩ := count_wrJ_pos (p := p.dual) (μ := μ) (J := s.k.J) (by omega)
        exact .inl ⟨k, rec, Entelia.Core.lt_length_of_getElem?_eq_some hk, hk, hw⟩
      · exact hI cre0 r hr p μ hp hc
    | release =>
      intro cre0 r hr p μ hp hc
      simp only [setAt] at hr
      split at hr
      · cases hr
      · exact hI cre0 r hr p μ hp hc
    | revoke =>
      intro cre0 r hr p μ hp hc
      simp only [setAt] at hr
      split at hr
      · cases hr
      · exact hI cre0 r hr p μ hp hc
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n obs Λ a V k' hr0 _ _ hce =>
      obtain ⟨_, _, _, _, hJ, _⟩ := hce
      intro cre0 r hr p μ hp hc
      simp only [setAt] at hr
      split at hr
      · next he =>
        subst he
        injection hr with hr
        subst hr
        have := hI cre0 _ hr0 p μ hp hc
        show _ ∨ _
        rw [hJ]
        exact written_append this
      · show _ ∨ _
        rw [hJ]
        exact written_append (hI cre0 r hr p μ hp hc)
    | restore => intro cre0 r hr; cases hr
  | @commit cre w x n obs Λ lw a ρ t ro k' r' hr0 hid hlx hreal hcom hnext hpres =>
    obtain ⟨cre', _, hid', hJ, _⟩ := hcom
    have hcc : cre' = cre := by rw [hid] at hid'; exact (Option.some.inj hid').symm
    subst hcc
    have hcn : CanonicalNames x n 1 lw := hcan cre' w x n lw rfl _ hr0
    intro cre0 r hr p μ hp hc
    show _ ∨ _
    rw [hJ]
    simp only [setAt] at hr
    split at hr
    · next he =>
      subst he
      cases ro with
      | none =>
        have : r' = none := hnext
        rw [this] at hr
        cases hr
      | some Λ' =>
        obtain ⟨Λ'', hvac, hr'⟩ := hnext
        rw [hr'] at hr
        injection hr with hr
        subst hr
        have hρ : ρ = id := rpath_id_of_canonical hreal.1 hcn hpres
        subst hρ
        obtain ⟨-, hown, hinc⟩ := hvac
        obtain ⟨p0, hp0, hpe⟩ := (hown p).1 hp
        rw [renameEndpoint_id] at hpe
        subst hpe
        have hc' : 0 < MessageMultiset.count μ (Λ'.incoming p0) := by
          have := hinc p0 hp0
          rw [renameEndpoint_id] at this
          change 0 < MessageMultiset.count μ (Λ''.incoming p0) at hc
          rwa [this] at hc
        obtain ⟨h1, -⟩ := incomingFrom_path (ℓ := ℓ) (incomingFrom_refl μ Λ) hlx.1.2
        rcases h1 Λ' rfl p0 hp0 hc' with ⟨hΛ, hcΛ⟩ | ⟨d, v, hm, hv⟩
        · exact written_append (hI cre0 _ hr0 p0 μ hΛ hcΛ)
        · rw [List.nil_append] at hm
          obtain ⟨i, hi⟩ := exists_getElem?_of_mem hm
          obtain ⟨-, hall⟩ := rpath_realizes hreal.1 hcn hpres
          obtain ⟨t0, ht0, hrz⟩ := hall i _ hi
          have hrz' : t0 = .write p0.dual d v := hrz
          subst hrz'
          refine .inr ⟨s.k.J.length, ⟨s.k.η, cre0, t, none⟩, by simp, rfl, ?_⟩
          exact Nat.lt_of_lt_of_le hv (count_pathWrites_ge ht0)
    · exact written_append (hI cre0 r hr p μ hp hc)

/-- **Held views read only written messages.** Along a Core run, in every state, a message
    in the incoming payload of an endpoint of a held view was written through the peer by a
    record below the right's `observedAt`, or by a record of the right's executor. -/
theorem viewIncomingWritten_run (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) :
    ∀ j ≤ tr.length, ViewIncomingWritten (stateAt M0 tr j) := by
  intro j
  induction j with
  | zero =>
    intro _ cre r hr
    rw [stateAt_zero] at hr
    cases hr
  | succ j ih =>
    intro hj
    have hlt : j < tr.length := by omega
    obtain ⟨st, hst⟩ : ∃ st, tr[j]? = some st := ⟨tr[j], List.getElem?_eq_getElem hlt⟩
    obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hst
    rw [← hpost]
    have hI := ih (by omega)
    rw [← hpre] at hI
    have hreach : CEMReachable ℓ M0 st.pre := by rw [hpre]; exact coreRun_reachable hrun.1 j
    exact viewIncomingWritten_step hrun.2.1 hrun.2.2 hreach hI hstep
      (fun cre w x n lw hl r hr => hcan cre st (mem_of_getElem?_some hst) w x n lw hl r hr)

/-- A commit's read of `μ` through `c`, with no write of `μ` through `c̄` in the same
    execution, reads from the right's view. -/
theorem commit_reads_view {s s' : DEMState W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {lw : List (LocalStep E C)} {rgt : Right W X E C} {c : Endpoint E} {μ : Msg}
    (hstep : CEMStep ℓ M0 s (.commit cre w x n lw) s') (hr : s.right cre = some rgt)
    (hread : ∃ (i : Nat), ∃ u v, lw[i]? = some (LocalStep.read c u v) ∧ 0 < MessageMultiset.count μ v)
    (hnow : ∀ (i : Nat), ∀ u v, lw[i]? = some (LocalStep.write c.dual u v) → MessageMultiset.count μ v = 0) :
    rgt.view.owned c ∧ 0 < MessageMultiset.count μ (rgt.view.incoming c) := by
  obtain ⟨i, u, v, hi, hv⟩ := hread
  cases hstep with
  | other _ hne =>
    rw [hne _ _ _ _ _ rfl] at hi
    simp at hi
  | commit hr0 _ hlx _ _ _ _ =>
    rw [hr0] at hr
    injection hr with hr
    subst hr
    obtain ⟨-, h2⟩ := incomingFrom_path (ℓ := ℓ) (incomingFrom_refl μ _) hlx.1.2
    rcases h2 c u v (mem_of_getElem?_some hi) hv with h | ⟨d, v', hm, hv'⟩
    · exact h
    · rw [List.nil_append] at hm
      obtain ⟨i', hi'⟩ := exists_getElem?_of_mem hm
      exact absurd (hnow i' d v' hi') (Nat.pos_iff_ne_zero.1 hv')

/-! ## Journal order and the earliest write -/

/-- A retained history is in journal order (Core's `LinkedInvariantAt`, along the run). -/
theorem retained_journal_order (hrun : RunHypotheses ℓ M0 tr) :
    ∀ t ≤ tr.length, ∀ cre,
      (retainedHistory cre (tr.take t)).Pairwise (fun a b => a.journalPosition < b.journalPosition) := by
  have key : ∀ t ≤ tr.length, ∀ cre,
      LinkedInvariantAt M0 (stateAt M0 tr t).k.J cre (retainedHistory cre (tr.take t)) := by
    intro t
    induction t with
    | zero =>
      intro _ cre
      rw [stateAt_zero]
      have he : retainedHistory cre (tr.take 0) = ([] : List (CommittedExecution E C)) := by
        simp [retainedHistory, historyFrom]
      rw [he]
      exact linkedInvariantAt_init M0 cre
    | succ t ih =>
      intro ht
      have hlt : t < tr.length := by omega
      obtain ⟨st, hst⟩ : ∃ st, tr[t]? = some st := ⟨tr[t], List.getElem?_eq_getElem hlt⟩
      obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hst
      intro cre
      rw [retainedHistory_succ cre hst, ← hpost]
      have hI := ih (by omega)
      rw [← hpre] at hI
      exact linkedInvariantAt_step hrun.2.1 (by rw [hpre]; exact coreRun_reachable_distributed hrun.1 t) hstep t hI cre
  intro t ht cre
  exact (key t ht cre).2.1

/-- The earliest record of a journal writing `μ` through `e`, below a bound, or none. -/
theorem exists_first_write (J : List (Record U E C)) (e : Endpoint E) (μ : Msg) :
    ∀ n, (∀ k < n, ∀ rec, J[k]? = some rec → MessageMultiset.count μ (pathWrites e rec.steps) = 0) ∨
      ∃ k < n, ∃ rec, (J[k]? = some rec ∧ 0 < MessageMultiset.count μ (pathWrites e rec.steps)) ∧
        ∀ (k' : Nat), ∀ rec', k' < k → ¬ (J[k']? = some rec' ∧ 0 < MessageMultiset.count μ (pathWrites e rec'.steps))
  | 0 => .inl fun k hk => absurd hk (Nat.not_lt_zero _)
  | n + 1 => by
    rcases exists_first_write J e μ n with hnone | ⟨k, hk, rest⟩
    · cases hJ : J[n]? with
      | none =>
        refine .inl fun k hk rec hr => ?_
        rcases Nat.lt_or_ge k n with h | h
        · exact hnone k h rec hr
        · have : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) h
          subst this
          rw [hJ] at hr
          cases hr
      | some rec =>
        rcases Nat.eq_zero_or_pos (MessageMultiset.count μ (pathWrites e rec.steps)) with h0 | hpos
        · refine .inl fun k hk rec' hr => ?_
          rcases Nat.lt_or_ge k n with h | h
          · exact hnone k h rec' hr
          · have : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) h
            subst this
            rw [hJ] at hr
            injection hr with hr
            subst hr
            exact h0
        · refine .inr ⟨n, Nat.lt_succ_self n, rec, ⟨hJ, hpos⟩, fun k' rec' hk' hw => ?_⟩
          rw [hnone k' hk' rec' hw.1] at hw
          exact Nat.lt_irrefl 0 hw.2
    · exact .inr ⟨k, Nat.lt_succ_of_lt hk, rest⟩

theorem pairwise_getElem? {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {i i' : Nat} {a b : α}
    (ha : l[i]? = some a) (hb : l[i']? = some b) (hlt : i < i') : R a b := by
  have hi := Entelia.Core.lt_length_of_getElem?_eq_some ha
  have hi' := Entelia.Core.lt_length_of_getElem?_eq_some hb
  rw [List.getElem?_eq_getElem hi] at ha
  rw [List.getElem?_eq_getElem hi'] at hb
  injection ha with ha
  injection hb with hb
  subst ha hb
  exact List.pairwise_iff_getElem.1 h i i' hi hi' hlt

end Run

/-! ## Resumption from committed state item 1 (a), (b) -/

section

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

/-- **Resumption from committed state item 1 (a), (b) (observable write)**, the stated proposition
`ObservableWrite`. -/
theorem observable_write (ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop)
    (M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)) :
    ObservableWrite (W := W) ℓ M0 := by
  intro tr j st creA w x n lw rgt c μ hrun hcan hj hl hr hread hnow hnot
  obtain ⟨hpre, -, hstep⟩ := coreRun_at hrun.1 hj
  rw [hl] at hstep
  obtain ⟨ho, hc⟩ := commit_reads_view hstep hr hread hnow
  have hlt : j < tr.length := Entelia.Core.lt_length_of_getElem?_eq_some hj
  have hI := viewIncomingWritten_run hrun hcan j (Nat.le_of_lt hlt)
  rw [← hpre] at hI
  have ha : ∃ (k : Nat), ∃ rec, k < rgt.observedAt ∧ WritesAt M0 tr j k c.dual μ rec ∧ rec.actorIdentity ≠ creA := by
    rcases hI creA rgt hr c μ ho hc with ⟨k, rec, hk, hrec, hw⟩ | ⟨k, rec, hrec, hact, hw⟩
    · have hW : WritesAt M0 tr j k c.dual μ rec := ⟨by rw [← hpre]; exact hrec, hw⟩
      exact ⟨k, rec, hk, hW, hnot k rec hW⟩
    · exact absurd hact (hnot k rec ⟨by rw [← hpre]; exact hrec, hw⟩)
  refine ⟨ha, fun k₂ rec₂ _ hmin => ?_⟩
  obtain ⟨k, rec, hk, hW, -⟩ := ha
  rcases Nat.lt_or_ge k₂ rgt.observedAt with h | h
  · exact h
  · exact absurd hW (hmin k rec (Nat.lt_of_lt_of_le hk h))

end

/-! ## Resumption from committed state item 1 (c) -/

section

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]
variable {Key Req Res : Type}

/-- **Resumption from committed state item 1 (c) (call and reply in different activations)**, the stated
    proposition `CallReplyBoundary`. -/
theorem call_reply_boundary (ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop)
    (M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)) (P : Call.Protocol Msg Key Req Res) :
    CallReplyBoundary (W := W) ℓ M0 P := by
  intro tr j st creA w x n lw rgt c μ κ r q Acc RS hrun hcan hj hl hr hrep hread hnow hnot hC2 hC3
  obtain ⟨ha, hb⟩ := observable_write ℓ M0 tr j st creA w x n lw rgt c μ hrun hcan hj hl hr hread hnow hnot
  obtain ⟨k0, rec0, -, hW0, -⟩ := ha
  have hlt : j < tr.length := Entelia.Core.lt_length_of_getElem?_eq_some hj
  -- the earliest write of the reply through `c̄`
  obtain ⟨k₂, -, rec₂, hW₂, hmin⟩ : ∃ k₂ < k0 + 1, ∃ rec₂, WritesAt M0 tr j k₂ c.dual μ rec₂ ∧
      ∀ (k' : Nat), ∀ rec', k' < k₂ → ¬ WritesAt M0 tr j k' c.dual μ rec' := by
    rcases exists_first_write (stateAt M0 tr j).k.J c.dual μ (k0 + 1) with hnone | h
    · have := hW0.2
      rw [hnone k0 (Nat.lt_succ_self _) rec0 hW0.1] at this
      exact absurd this (Nat.lt_irrefl 0)
    · exact h
  have hk₂ : k₂ < rgt.observedAt := hb k₂ rec₂ hW₂ hmin
  have hS : rec₂.actorIdentity ≠ creA := hnot k₂ rec₂ hW₂
  have hKG := hC2 k₂ rec₂ hW₂ hmin
  -- the replier's retained commit with that write
  have hO := originFrom_of_run hrun hcan 0 j (by rw [Nat.zero_add]; exact Nat.le_of_lt hlt)
  rw [Nat.zero_add] at hO
  have h0 : (stateAt M0 tr 0).k.J.length = 0 := by rw [stateAt_zero]; simp [distributedInit, init]
  obtain ⟨cS, hcS, hposS, -, -, -, iS, uS, vS, hiS, hvS⟩ :=
    hO k₂ rec₂ (by rw [h0]; exact Nat.zero_le _) hW₂.1 c.dual μ hW₂.2
  obtain ⟨mo, hmo, hmsg, hmoS⟩ := writeOccurrence_of_mem hcS hiS hvS
  obtain ⟨ro, q', hro, hcall, hle, -, -⟩ := hKG mo κ r hmo (by rw [hmsg]; exact hrep)
  obtain ⟨u2, v2, hs2, hcopy⟩ := hro
  obtain ⟨cR, hcRi, hcRs⟩ := step_of_stepAt hs2
  have hcR := mem_of_getElem?_some hcRi
  -- journal order: the read is at or before the reply
  have hposR : cR.journalPosition ≤ k₂ := by
    rcases Nat.lt_or_ge ro.step.1 mo.step.1 with h | h
    · rw [← hposS]
      exact Nat.le_of_lt (pairwise_getElem? (retained_journal_order hrun j (Nat.le_of_lt hlt) _) hcRi hmoS h)
    · have he : ro.step.1 = mo.step.1 := Nat.le_antisymm hle h
      rw [he, hmoS] at hcRi
      injection hcRi with hcRi
      rw [← hcRi, hposS]
      exact Nat.le_refl _
  -- the reading record, in the journal just after the reading commit
  obtain ⟨hcom, -⟩ := retained_commitsAt j hcR
  obtain ⟨hpos, hlen, htake⟩ := retained_prefix hrun _ j (Nat.le_of_lt hlt) cR hcR
  have hne : cR.steps ≠ [] := fun h => by rw [h] at hcRs; simp at hcRs
  obtain ⟨a, tg, hida, -, -, hcmt, ⟨-, hreal⟩, -, -, -⟩ := coreRun_commit_realization hrun (hcan _) hcom hne
  obtain ⟨t0, ht0, hrz⟩ := hreal ro.step.2 _ hcRs
  obtain ⟨u', hu'⟩ := hrz
  subst hu'
  rw [Endpoint.dual_dual] at ht0
  obtain ⟨cre', -, hid', hJ, -⟩ := hcmt
  have hcc : cre' = rec₂.actorIdentity := by rw [hida] at hid'; exact (Option.some.inj hid').symm
  have hrecR : (stateAt M0 tr (cR.traceIndex + 1)).k.J[cR.journalPosition]? =
      some ⟨(stateAt M0 tr cR.traceIndex).k.η, cre', tg, none⟩ := by
    rw [hJ, hpos]; simp
  have hreads : 0 < MessageMultiset.count ro.message (journalReads c (stateAt M0 tr (cR.traceIndex + 1)).k.J) :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hcopy)
      (Nat.le_trans (count_pathReads_ge ht0) (count_journalReads_ge (p := c) hrecR))
  have hG5 := payload_provenance hrun.2.1 hrun.2.2 (coreRun_reachable hrun.1 (cR.traceIndex + 1)) c ro.message
  obtain ⟨k, R, hR, hRw⟩ := count_wrJ_pos (p := c) (μ := ro.message)
    (J := (stateAt M0 tr (cR.traceIndex + 1)).k.J) (by rw [← hG5]; exact Nat.lt_of_lt_of_le hreads (Nat.le_add_left _ _))
  have hkl : k < cR.journalPosition + 1 := by rw [← hlen]; exact Entelia.Core.lt_length_of_getElem?_eq_some hR
  have hRj : (stateAt M0 tr j).k.J[k]? = some R := by
    rw [← htake, List.getElem?_take_of_lt hkl] at hR
    exact hR
  obtain ⟨hq, hact⟩ := hC3 k R ro.message q' ⟨hRj, hRw⟩ hcall
  subst hq
  -- the call's record is by `a`, the reading record by `S ≠ a`
  have hkne : k ≠ cR.journalPosition := by
    intro hk
    subst hk
    rw [hrecR] at hR
    injection hR with hR
    rw [← hR] at hact
    exact hS (hcc ▸ hact)
  exact ⟨k, k₂, R, rec₂, ro.message, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hkl) hkne) hposR, hk₂, hW₂, hmin, ⟨hRj, hRw⟩, hact, hcall⟩

end

end Entelia.SEL
