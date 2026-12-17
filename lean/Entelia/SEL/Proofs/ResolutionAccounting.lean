/-
  Entelia-SEL — Proofs: resolution correctness (a), causal non-branching over the journal
  (`spec/sel.md`: hierarchical resolution)

  Occurrence accounting with Core's `MessageOccurrence` multiset counts and message provenance
  (`read_occurrences_written`), with no unique write–read matching assumed.

  * `retained_record`: a retained commit's journal record is in the journal at `t`, at the
    commit's position, with steps aligned index by index with the commit's local steps
    (realization under canonical names).
  * `forward_written_once`: under the forwarding channel facts (`hch`, as in `forward_caller`), a
    forward message with key `κ'` has at most one occurrence among the journal's writes at `d`.
    Every record writing it is a commit of the registry with a forward of that key
    (`originFrom_of_run`, `hch`). `forward_key_unique` gives one commit and one step, and
    `forward_copies` one copy.
  * `forward_read_once`: by message provenance, reads at `d` are at most writes at `d`. So any two
    read steps of that forward message, in any retained commits, are the same journal record and
    step, with one copy. A forward is read at most once upstream. With `forward_nonbranching` (a
    read request causes at most one forward), the forwards caused by one request form a path.
    Combined with `forwarding_chain_bounded`, that path has at most `k` forwards.
-/

import Entelia.SEL.Proofs.ResolutionChain

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

/-! ## Counting over paths and journals -/

section Counting

variable {X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

theorem realizes_stepWrites {a : U} {s : LocalStep E C} {t0 : GlobalStep U E C} (hr : Realizes a s t0)
    {p : Endpoint E} {μ : Msg} (hpos : 0 < MessageMultiset.count μ (stepWrites p t0)) :
    ∃ d0 v, s = LocalStep.write p d0 v ∧ MessageMultiset.count μ (stepWrites p t0) = MessageMultiset.count μ v := by
  cases s with
  | write q d0 v =>
    simp only [Realizes] at hr
    subst hr
    by_cases hq : q = p
    · subst hq; exact ⟨d0, v, rfl, by simp [stepWrites]⟩
    · simp [stepWrites, hq, MessageMultiset.count_zero] at hpos
  | compute d => simp only [Realizes] at hr; subst hr; simp [stepWrites, MessageMultiset.count_zero] at hpos
  | read q u v =>
    obtain ⟨u', hr⟩ := hr; subst hr; simp [stepWrites, MessageMultiset.count_zero] at hpos
  | spawn v e σ =>
    obtain ⟨c, hr⟩ := hr; subst hr; simp [stepWrites, MessageMultiset.count_zero] at hpos
  | duplicate q f σ =>
    obtain ⟨c, hr⟩ := hr; subst hr; simp [stepWrites, MessageMultiset.count_zero] at hpos
  | transfer q r =>
    obtain ⟨c, hr⟩ := hr; subst hr; simp [stepWrites, MessageMultiset.count_zero] at hpos
  | close e => simp only [Realizes] at hr; subst hr; simp [stepWrites, MessageMultiset.count_zero] at hpos
  | terminate => simp only [Realizes] at hr; subst hr; simp [stepWrites, MessageMultiset.count_zero] at hpos

theorem count_pathWrites_zero {a : U} {p : Endpoint E} {μ : Msg} :
    ∀ {lw : List (LocalStep E C)} {tg : List (GlobalStep U E C)}, tg.length = lw.length →
      (∀ (m : Nat) sl, lw[m]? = some sl → ∃ t0, tg[m]? = some t0 ∧ Realizes a sl t0) →
      (∀ (m : Nat) d0 v, lw[m]? = some (LocalStep.write p d0 v) → MessageMultiset.count μ v = 0) →
      MessageMultiset.count μ (pathWrites p tg) = 0
  | [], [], _, _, _ => by simp [pathWrites, MessageMultiset.count_zero]
  | [], _ :: _, hl, _, _ => by simp only [List.length_cons, List.length_nil] at hl; omega
  | _ :: _, [], hl, _, _ => by simp only [List.length_cons, List.length_nil] at hl; omega
  | s :: lw, t0 :: tg, hl, hr, hz => by
    change MessageMultiset.count μ (stepWrites p t0 + pathWrites p tg) = 0
    rw [MessageMultiset.count_add]
    have ht := count_pathWrites_zero (lw := lw) (tg := tg) (by simp only [List.length_cons] at hl; omega)
      (fun m sl h => by
        obtain ⟨t2, h2, h3⟩ := hr (m + 1) sl (by rw [List.getElem?_cons_succ]; exact h)
        rw [List.getElem?_cons_succ] at h2
        exact ⟨t2, h2, h3⟩)
      (fun m d0 v h => hz (m + 1) d0 v (by rw [List.getElem?_cons_succ]; exact h))
    rw [ht, Nat.add_zero]
    obtain ⟨t1, h1, hr0⟩ := hr 0 s rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    rcases Nat.eq_zero_or_pos (MessageMultiset.count μ (stepWrites p t0)) with h0 | hpos
    · exact h0
    · obtain ⟨d0, v, hs, he⟩ := realizes_stepWrites hr0 hpos
      subst hs
      rw [he]; exact hz 0 d0 v rfl

theorem count_pathWrites_le_one {a : U} {p : Endpoint E} {μ : Msg} :
    ∀ {lw : List (LocalStep E C)} {tg : List (GlobalStep U E C)}, tg.length = lw.length →
      (∀ (m : Nat) sl, lw[m]? = some sl → ∃ t0, tg[m]? = some t0 ∧ Realizes a sl t0) →
      (∀ (m m' : Nat) d0 d0' v v', lw[m]? = some (LocalStep.write p d0 v) → lw[m']? = some (LocalStep.write p d0' v') →
        0 < MessageMultiset.count μ v → 0 < MessageMultiset.count μ v' → m = m') →
      (∀ (m : Nat) d0 v, lw[m]? = some (LocalStep.write p d0 v) → MessageMultiset.count μ v ≤ 1) →
      MessageMultiset.count μ (pathWrites p tg) ≤ 1
  | [], [], _, _, _, _ => by simp [pathWrites, MessageMultiset.count_zero]
  | [], _ :: _, hl, _, _, _ => by simp only [List.length_cons, List.length_nil] at hl; omega
  | _ :: _, [], hl, _, _, _ => by simp only [List.length_cons, List.length_nil] at hl; omega
  | s :: lw, t0 :: tg, hl, hr, hone, hcopy => by
    change MessageMultiset.count μ (stepWrites p t0 + pathWrites p tg) ≤ 1
    rw [MessageMultiset.count_add]
    have hr' : ∀ (m : Nat) sl, lw[m]? = some sl → ∃ t0, tg[m]? = some t0 ∧ Realizes a sl t0 :=
      fun m sl h => by
        obtain ⟨t2, h2, h3⟩ := hr (m + 1) sl (by rw [List.getElem?_cons_succ]; exact h)
        rw [List.getElem?_cons_succ] at h2
        exact ⟨t2, h2, h3⟩
    obtain ⟨t1, h1, hr0⟩ := hr 0 s rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    rcases Nat.eq_zero_or_pos (MessageMultiset.count μ (stepWrites p t0)) with h0 | hpos
    · rw [h0, Nat.zero_add]
      exact count_pathWrites_le_one (by simp only [List.length_cons] at hl; omega) hr'
        (fun m m' d0 d0' v v' h h' hv hv' => by
          have := hone (m + 1) (m' + 1) d0 d0' v v' (by rw [List.getElem?_cons_succ]; exact h) (by rw [List.getElem?_cons_succ]; exact h') hv hv'
          omega)
        (fun m d0 v h => hcopy (m + 1) d0 v (by rw [List.getElem?_cons_succ]; exact h))
    · obtain ⟨d0, v, hs, he⟩ := realizes_stepWrites hr0 hpos
      subst hs
      have hz := count_pathWrites_zero (lw := lw) (tg := tg) (by simp only [List.length_cons] at hl; omega) hr'
        (fun m d0' v' h => by
          rcases Nat.eq_zero_or_pos (MessageMultiset.count μ v') with h0 | hp
          · exact h0
          · have := hone 0 (m + 1) d0 d0' v v' rfl (by rw [List.getElem?_cons_succ]; exact h) (by rw [← he]; exact hpos) hp
            omega)
      rw [hz, he, Nat.add_zero]
      exact hcopy 0 d0 v rfl

theorem count_journalWrites_le_one {p : Endpoint E} {μ : Msg} :
    ∀ {J : List (Record U E C)},
      (∀ (k : Nat) r, J[k]? = some r → MessageMultiset.count μ (pathWrites p r.steps) ≤ 1) →
      (∀ (k k' : Nat) r r', J[k]? = some r → J[k']? = some r' → 0 < MessageMultiset.count μ (pathWrites p r.steps) →
        0 < MessageMultiset.count μ (pathWrites p r'.steps) → k = k') →
      MessageMultiset.count μ (journalWrites p J) ≤ 1
  | [], _, _ => by simp [journalWrites, MessageMultiset.count_zero]
  | r :: J, hle, hone => by
    change MessageMultiset.count μ (pathWrites p r.steps + journalWrites p J) ≤ 1
    rw [MessageMultiset.count_add]
    rcases Nat.eq_zero_or_pos (MessageMultiset.count μ (pathWrites p r.steps)) with h0 | hpos
    · rw [h0, Nat.zero_add]
      exact count_journalWrites_le_one (fun k r' h => hle (k + 1) r' (by simpa using h))
        (fun k k' r1 r2 h h' hp hp' => by
          have := hone (k + 1) (k' + 1) r1 r2 (by simpa using h) (by simpa using h') hp hp'
          omega)
    · have hz : MessageMultiset.count μ (journalWrites p J) = 0 := by
        rcases Nat.eq_zero_or_pos (MessageMultiset.count μ (journalWrites p J)) with h0 | hp
        · exact h0
        · obtain ⟨k, r', hk, hr'⟩ := count_wrJ_pos hp
          have := hone 0 (k + 1) r r' rfl (by simpa using hk) hpos hr'
          omega
      rw [hz, Nat.add_zero]
      exact hle 0 r rfl

theorem count_pathReads_two {μ : Msg} {p : Endpoint E} :
    ∀ {tg : List (GlobalStep U E C)} {i i' : Nat} {u u' v v' : C}, tg[i]? = some (.read p u v) →
      tg[i']? = some (.read p u' v') → i ≠ i' →
      MessageMultiset.count μ v + MessageMultiset.count μ v' ≤ MessageMultiset.count μ (pathReads p tg)
  | [], _, _, _, _, _, _, h, _, _ => by simp at h
  | t :: tg, 0, 0, _, _, _, _, _, _, hne => absurd rfl hne
  | t :: tg, 0, i' + 1, u, u', v, v', h, h', _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have := count_pathReads_ge (μ := μ) (tg := tg) (by simpa using h')
    show _ ≤ MessageMultiset.count μ (stepReads p (.read p u v) + pathReads p tg)
    rw [MessageMultiset.count_add]
    simp only [stepReads, ↓reduceIte]
    omega
  | t :: tg, i + 1, 0, u, u', v, v', h, h', _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    subst h'
    have := count_pathReads_ge (μ := μ) (tg := tg) (by simpa using h)
    show _ ≤ MessageMultiset.count μ (stepReads p (.read p u' v') + pathReads p tg)
    rw [MessageMultiset.count_add]
    simp only [stepReads, ↓reduceIte]
    omega
  | t :: tg, i + 1, i' + 1, u, u', v, v', h, h', hne => by
    have := count_pathReads_two (μ := μ) (tg := tg) (by simpa using h) (by simpa using h') (by omega)
    show _ ≤ MessageMultiset.count μ (stepReads p t + pathReads p tg)
    rw [MessageMultiset.count_add]
    omega

theorem count_journalReads_two {μ : Msg} {p : Endpoint E} :
    ∀ {J : List (Record U E C)} {k k' : Nat} {r r' : Record U E C}, J[k]? = some r → J[k']? = some r' → k ≠ k' →
      MessageMultiset.count μ (pathReads p r.steps) + MessageMultiset.count μ (pathReads p r'.steps) ≤
        MessageMultiset.count μ (journalReads p J)
  | [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _, 0, 0, _, _, _, _, hne => absurd rfl hne
  | r0 :: J, 0, k' + 1, r, r', h, h', _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have := count_journalReads_ge (μ := μ) (p := p) (J := J) (by simpa using h')
    show _ ≤ MessageMultiset.count μ (pathReads p r0.steps + journalReads p J)
    rw [MessageMultiset.count_add]
    omega
  | r0 :: J, k + 1, 0, r, r', h, h', _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    subst h'
    have := count_journalReads_ge (μ := μ) (p := p) (J := J) (by simpa using h)
    show _ ≤ MessageMultiset.count μ (pathReads p r0.steps + journalReads p J)
    rw [MessageMultiset.count_add]
    omega
  | r0 :: J, k + 1, k' + 1, r, r', h, h', hne => by
    have := count_journalReads_two (μ := μ) (p := p) (J := J) (by simpa using h) (by simpa using h') (by omega)
    show _ ≤ MessageMultiset.count μ (pathReads p r0.steps + journalReads p J)
    rw [MessageMultiset.count_add]
    omega

end Counting

/-! ## Along a run -/

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}
variable {tr : List (TraceStep W X U (ChannelName E0 X) (MessageMultiset Msg))}
variable {N K Key Req : Type}

/-- A retained commit's record is in the journal at `t`, at the commit's position, with steps
    aligned index by index with the commit's local steps. -/
theorem retained_record (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre : ExecutorIdentity U} {cm : CommittedExecution E C} (hcm : cm ∈ retainedHistory cre (tr.take t))
    (hne : cm.steps ≠ []) :
    ∃ (a : U) (r : Record U E C), (stateAt M0 tr t).k.J[cm.journalPosition]? = some r ∧ r.steps.length = cm.steps.length ∧
      ∀ (m : Nat) sl, cm.steps[m]? = some sl → ∃ t0, r.steps[m]? = some t0 ∧ Realizes a sl t0 := by
  obtain ⟨hcom, -⟩ := retained_commitsAt t hcm
  obtain ⟨hpos, -, htake⟩ := retained_prefix hrun cre t ht cm hcm
  obtain ⟨a, tg, -, -, -, hcmt, ⟨hlen, hreal⟩, -, -, -⟩ := coreRun_commit_realization hrun (hcan cre) hcom hne
  obtain ⟨cre', -, -, hJ, -⟩ := hcmt
  refine ⟨a, ⟨(stateAt M0 tr cm.traceIndex).k.η, cre', tg, none⟩, ?_, hlen, hreal⟩
  rw [← List.getElem?_take_of_lt (Nat.lt_succ_self cm.journalPosition), htake, hJ, hpos]
  simp

namespace StandardRegistry

/-- **A forward is written once**: under the forwarding channel facts on `d` (every retained
    commit writing a call through `d` is a commit of `S` with environment endpoint `d`, writing a
    resolve request), a message carrying a call with key `κ'` has at most one occurrence among the
    writes at `d` of the journal at `t`. -/
theorem forward_written_once (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat}
    (ht : t ≤ tr.length) {S : ExecutorIdentity U} {R : StandardRegistry N K E Msg Key Req}
    (hF : R.ForwardRule (retainedHistory S (tr.take t))) {d : Endpoint E}
    (hch : ∀ cre, ∀ c ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ κ q,
      c.steps[i]? = some (LocalStep.write d u v) → 0 < MessageMultiset.count μ v → R.protocol.call μ = some (κ, q) →
        cre = S ∧ R.ρE.registryRef c.view.data = some (.endpoint d) ∧ ∃ n k, R.resolve q = some (n, k))
    {μ : Msg} {κ' : Key} {qf : Req} (hμ : R.protocol.call μ = some (κ', qf)) :
    MessageMultiset.count μ (journalWrites d (stateAt M0 tr t).k.J) ≤ 1 := by
  have hO := originFrom_of_run hrun hcan 0 t (by omega)
  rw [Nat.zero_add] at hO
  have h0 : (stateAt M0 tr 0).k.J.length = 0 := by rw [stateAt_zero]; simp [distributedInit, init]
  -- every record writing `μ` at `d` is a commit of `S`, at its position, with a forward of `κ'`
  have hrec : ∀ (k : Nat) r, (stateAt M0 tr t).k.J[k]? = some r → 0 < MessageMultiset.count μ (pathWrites d r.steps) →
      ∃ c ∈ retainedHistory S (tr.take t), c.journalPosition = k ∧ ∃ (i : Nat), ∃ u v,
        c.steps[i]? = some (LocalStep.write d u v) ∧ 0 < MessageMultiset.count μ v ∧
        R.ρE.registryRef c.view.data = some (.endpoint d) := by
    intro k r hk hp
    obtain ⟨c, hc, hpos, -, -, -, i, u, v, hi, hv⟩ := hO k r (by rw [h0]; exact Nat.zero_le _) hk d μ hp
    obtain ⟨hcre, hd, -⟩ := hch _ c hc i u v μ κ' qf hi hv hμ
    rw [hcre] at hc
    exact ⟨c, hc, hpos, i, u, v, hi, hv, hd⟩
  have hfw : ∀ c ∈ retainedHistory S (tr.take t), ∀ (i : Nat), ∀ u v,
      c.steps[i]? = some (LocalStep.write d u v) → 0 < MessageMultiset.count μ v →
        R.ρE.registryRef c.view.data = some (.endpoint d) → ∃ n k, R.ForwardWrite c d ⟨(0, i), μ, 0⟩ κ' n k := by
    intro c hc i u v hi hv hd
    obtain ⟨-, -, n, k, hr⟩ := hch S c hc i u v μ κ' qf hi hv hμ
    exact ⟨n, k, hd, ⟨rfl, u, v, by simp [stepAt, hi], hv⟩, qf, hμ, hr⟩
  apply count_journalWrites_le_one
  · intro k r hk
    rcases Nat.eq_zero_or_pos (MessageMultiset.count μ (pathWrites d r.steps)) with h0 | hp
    · omega
    obtain ⟨c, hc, hpos, i, u, v, hi, hv, hd⟩ := hrec k r hk hp
    have hne : c.steps ≠ [] := fun h => by rw [h] at hi; simp at hi
    obtain ⟨a, r', hr', hlen, hreal⟩ := retained_record hrun hcan ht hc hne
    rw [hpos, hk] at hr'
    injection hr' with hr'
    subst hr'
    obtain ⟨j, hj⟩ := exists_getElem?_of_mem hc
    apply count_pathWrites_le_one hlen hreal
    · intro m m' d0 d0' v1 v1' hm hm' hp1 hp1'
      obtain ⟨n1, k1, hw1⟩ := hfw c hc m d0 v1 hm hp1 hd
      obtain ⟨n2, k2, hw2⟩ := hfw c hc m' d0' v1' hm' hp1' hd
      obtain ⟨-, he⟩ := forward_key_unique hF hj hj hw1 hw2
      have := congrArg (fun o : MessageOccurrence Msg => o.step.2) he
      exact this
    · intro m d0 v1 hm
      rcases Nat.eq_zero_or_pos (MessageMultiset.count μ v1) with h0 | hp1
      · omega
      obtain ⟨n1, k1, hw1⟩ := hfw c hc m d0 v1 hm hp1 hd
      have := forward_copies (hF.1 c hc).1 hw1 (d0 := d0) (v := v1) (by simp [stepAt, hm])
      exact Nat.le_of_eq this
  · intro k k' r r' hk hk' hp hp'
    obtain ⟨c, hc, hpos, i, u, v, hi, hv, hd⟩ := hrec k r hk hp
    obtain ⟨c', hc', hpos', i', u', v', hi', hv', hd'⟩ := hrec k' r' hk' hp'
    obtain ⟨n1, k1, hw1⟩ := hfw c hc i u v hi hv hd
    obtain ⟨n2, k2, hw2⟩ := hfw c' hc' i' u' v' hi' hv' hd'
    obtain ⟨j, hj⟩ := exists_getElem?_of_mem hc
    obtain ⟨j', hj'⟩ := exists_getElem?_of_mem hc'
    obtain ⟨hjj, -⟩ := forward_key_unique hF hj hj' hw1 hw2
    subst hjj
    rw [hj] at hj'
    injection hj' with hcc
    subst hcc
    rw [← hpos, ← hpos']

/-- **A forward is read at most once (causal non-branching across hops)**: under the forwarding
    channel facts on `d`, any two read steps through `d̄` of a message carrying a call with key
    `κ'`, in commits retained at `t` (of any executors), are the same journal record and the
    same step, and the read payload holds one copy. -/
theorem forward_read_once (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat}
    (ht : t ≤ tr.length) {S : ExecutorIdentity U} {R : StandardRegistry N K E Msg Key Req}
    (hF : R.ForwardRule (retainedHistory S (tr.take t))) {d : Endpoint E}
    (hch : ∀ cre, ∀ c ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ κ q,
      c.steps[i]? = some (LocalStep.write d u v) → 0 < MessageMultiset.count μ v → R.protocol.call μ = some (κ, q) →
        cre = S ∧ R.ρE.registryRef c.view.data = some (.endpoint d) ∧ ∃ n k, R.resolve q = some (n, k))
    {μ : Msg} {κ' : Key} {qf : Req} (hμ : R.protocol.call μ = some (κ', qf))
    {cre cre' : ExecutorIdentity U} {c c' : CommittedExecution E C}
    (hc : c ∈ retainedHistory cre (tr.take t)) (hc' : c' ∈ retainedHistory cre' (tr.take t))
    {i i' : Nat} {u u' v v' : C} (hi : c.steps[i]? = some (LocalStep.read d.dual u v))
    (hi' : c'.steps[i']? = some (LocalStep.read d.dual u' v'))
    (hv : 0 < MessageMultiset.count μ v) (hv' : 0 < MessageMultiset.count μ v') :
    c.journalPosition = c'.journalPosition ∧ i = i' ∧ MessageMultiset.count μ v = 1 := by
  have hW := forward_written_once hrun hcan ht hF hch hμ
  have hG5 := read_occurrences_written hrun.2.1 hrun.2.2 (coreRun_reachable hrun.1 t)
    (stateAt M0 tr t).k.J.length d μ
  rw [List.take_length] at hG5
  have hR : MessageMultiset.count μ (journalReads d (stateAt M0 tr t).k.J) ≤ 1 := Nat.le_trans hG5 hW
  -- the two read steps in their records
  have rec_of : ∀ {cr : ExecutorIdentity U} {cc : CommittedExecution E C}, cc ∈ retainedHistory cr (tr.take t) →
      ∀ {j : Nat} {uu vv : C}, cc.steps[j]? = some (LocalStep.read d.dual uu vv) →
        ∃ r, (stateAt M0 tr t).k.J[cc.journalPosition]? = some r ∧ ∃ uu', r.steps[j]? = some (.read d uu' vv) := by
    intro cr cc hcc j uu vv hj
    have hne : cc.steps ≠ [] := fun h => by rw [h] at hj; simp at hj
    obtain ⟨a, r, hr, -, hreal⟩ := retained_record hrun hcan ht hcc hne
    obtain ⟨t0, ht0, hrz⟩ := hreal j _ hj
    obtain ⟨uu', hrz⟩ := hrz
    rw [Endpoint.dual_dual] at hrz
    subst hrz
    exact ⟨r, hr, uu', ht0⟩
  obtain ⟨r, hr, w, hrw⟩ := rec_of hc hi
  obtain ⟨r', hr', w', hrw'⟩ := rec_of hc' hi'
  have h1 := Nat.le_trans (count_pathReads_ge (μ := μ) hrw) (count_journalReads_ge (p := d) hr)
  by_cases hk : c.journalPosition = c'.journalPosition
  · rw [hk, hr'] at hr
    injection hr with hr
    subst hr
    by_cases hii : i = i'
    · exact ⟨hk, hii, by omega⟩
    · have := Nat.le_trans (count_pathReads_two (μ := μ) hrw hrw' hii) (count_journalReads_ge (p := d) hr')
      omega
  · have h2 := count_journalReads_two (μ := μ) (p := d) hr hr' hk
    have := count_pathReads_ge (μ := μ) hrw
    have := count_pathReads_ge (μ := μ) hrw'
    omega

end StandardRegistry

end Run

end Entelia.SEL
