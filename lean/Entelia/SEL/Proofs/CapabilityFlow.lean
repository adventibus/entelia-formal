/-
  Entelia-SEL — Proofs: conditional capability flow
  (`spec/sel.md`: confinement, the theorems of the library)

  `capability_flow`: the stated proposition `CapabilityFlow`.

  The invariant is over replayed states, not the Distributed Execution Model states: at every trace index
  `j` of the segment, in the replay of every prefix of the journal at least as long as the journal at
  `t₀` (with that prefix's executor identities), every end of a `K_j` channel is owned by an
  `H_j` executor. The state at `j` is the replay of the whole journal (state at a journal position), so the
  invariant gives the claim; a restore to `i` keeps the journal's prefix of length `i`, so its replayed
  state is one the invariant already covers. Rights, generations and issued identities play no
  part.

  * Freshness (freshness of prescribed names, under `InitialNames`): a name a commit at `j` allocates is
    `(x, n, 1 + i)` for the commit's right `(x, n)` (canonical names), and is live in the
    replay of no prefix of the journal at `j` (`alloc_not_live_prefix`); no two commits of the
    run allocate the same name (`alloc_once`, from `commit_at_most_once`). So a channel that
    enters `K` at `j` is live in none of the replayed states the invariant covers at `j`, and
    a channel of `K_j` is not allocated again at `j`.
  * One commit: along its realized path (only the actor acts), every end of a `K_{j+1}`
    channel is owned by an executor whose identity after the commit is in `H_{j+1}`. A
    transfer to another executor leaves the end with it to the end of the commit, where the
    transfer clause applies; a dup of a protected channel is across an end of a protected
    channel, whose two owners are its two new owners; a protected spawn channel's ends are
    with the child (to the end of the commit, the spawn clause) or the actor, an `H`
    executor by the entry clause.

  The guarantee is at trace indices only: intermediate states inside a commit are not claimed
  (the path invariant uses the identities after the commit).
-/

import Entelia.SEL.Proofs.Delivery

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-! ## Freshness of allocated names -/

/-- Freshness of prescribed names over journal prefixes: under a held right `(x, n)`, no name `(x, n, i)` is
    live in the replay of any prefix of the journal. -/
theorem prescribed_names_fresh_prefix {ℓ : C → C → Prop} {M0 : RawState4 U E C} (hN : InitialNames M0)
    {s : DEMState W X U E C} (h : CEMReachable ℓ M0 s) {cre : ExecutorIdentity U} {r : Right W X E C}
    (hr : s.right cre = some r) (m i : Nat) :
    ChannelName.allocated r.id r.count i ∉ (replay M0 (s.k.J.take m)).1.L := by
  intro hm
  rcases mem_L_replay M0 (s.k.J.take m) _ hm with h0 | ⟨j, hj, t, ht, he⟩
  · obtain ⟨e0, he0⟩ := hN _ h0; cases he0
  · obtain ⟨y, m', i', hy, _, hlt⟩ := freshnessInvariant_of_reachable h j (List.mem_of_mem_take hj) t ht _ he
    cases hy
    exact Nat.lt_irrefl _ (hlt cre r hr rfl)

/-- Consecutive Concrete Execution Model transitions from `stateFrom s tr k` to `stateFrom s tr j`, `k ≤ j`.
-/
theorem traceFrom_steps_between {ℓ : C → C → Prop} {M0 : RawState4 U E C} :
    ∀ {s : DEMState W X U E C} {tr : List (TraceStep W X U E C)}, TraceFrom ℓ M0 s tr →
      ∀ k j, k ≤ j → (cem ℓ M0).Steps (stateFrom s tr k) (stateFrom s tr j)
  | _, [], _, _, _, _ => .refl _
  | _, _ :: _, h, 0, j, _ => traceFrom_steps h j
  | _, _ :: _, _, k + 1, 0, hkj => absurd hkj (Nat.not_succ_le_zero k)
  | _, _ :: _, ⟨_, _, htr⟩, k + 1, j + 1, hkj => traceFrom_steps_between htr k j (Nat.le_of_succ_le_succ hkj)

variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}
  {tr : List (TraceStep W X U (ChannelName E0 X) (MessageMultiset Msg))}

/-- The name a local allocation step of a commit at `j` allocates: `(x, n, 1 + i)`, with
    `(x, n)` the commit's right, held at `j`. -/
theorem alloc_step_name (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {j : Nat}
    {st : TraceStep W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat} {lw : List (LocalStep E C)}
    (hj : tr[j]? = some st) (hl : st.label = .commit cre w x n lw) {i : Nat} {sl : LocalStep E C}
    (hi : lw[i]? = some sl) {e : E} (he : localAllocatedName sl = some e) :
    ∃ r : Right W X E C, (stateAt M0 tr j).right cre = some r ∧ r.id = x ∧ r.count = n ∧
      e = .allocated x n (1 + i) := by
  have hne : lw ≠ [] := fun h0 => by simp [h0] at hi
  obtain ⟨hpre, -, hstep⟩ := coreRun_at hrun.1 hj
  rw [hl] at hstep
  obtain ⟨obs, Λ, a, α, t, ρ, hR, -, -, -, -⟩ := cemStep_commit_realization hstep hne
  have hc := hcan cre st (List.mem_of_getElem? hj) w x n lw hl _ hR
  refine ⟨_, by rw [← hpre]; exact hR, rfl, rfl, canonical_allocName_at hc hi he⟩

/-- A name allocated by a commit at `j` is live in the replay of no prefix of the journal at
    `j`. -/
theorem alloc_not_live_prefix (hrun : RunHypotheses ℓ M0 tr) (hN : InitialNames M0) (hcan : CanonicalNamesAll tr)
    {j : Nat} {st : TraceStep W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat}
    {lw : List (LocalStep E C)} (hj : tr[j]? = some st) (hl : st.label = .commit cre w x n lw) {i : Nat}
    {sl : LocalStep E C} (hi : lw[i]? = some sl) {e : E} (he : localAllocatedName sl = some e) (m : Nat) :
    e ∉ (replay M0 ((stateAt M0 tr j).k.J.take m)).1.L := by
  obtain ⟨r, hr, rfl, rfl, rfl⟩ := alloc_step_name hrun hcan hj hl hi he
  exact prescribed_names_fresh_prefix hN (coreRun_reachable hrun.1 j) hr m _

/-- No two commits of a run allocate the same name (freshness of prescribed names over the whole run). -/
theorem alloc_once (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {k j : Nat} (hkj : k < j)
    {st : TraceStep W X U E C} {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat} {lw : List (LocalStep E C)}
    (hk : tr[k]? = some st) (hl : st.label = .commit cre w x n lw) {i : Nat} {sl : LocalStep E C}
    (hi : lw[i]? = some sl) {e : E} (he : localAllocatedName sl = some e)
    {st' : TraceStep W X U E C} {cre' : ExecutorIdentity U} {w' : W} {x' : X} {n' : Nat}
    {lw' : List (LocalStep E C)} (hj : tr[j]? = some st') (hl' : st'.label = .commit cre' w' x' n' lw')
    {i' : Nat} {sl' : LocalStep E C} (hi' : lw'[i']? = some sl') (he' : localAllocatedName sl' = some e) :
    False := by
  obtain ⟨-, -, -, -, he1⟩ := alloc_step_name hrun hcan hk hl hi he
  obtain ⟨-, -, -, -, he2⟩ := alloc_step_name hrun hcan hj hl' hi' he'
  rw [he1] at he2
  simp only [ChannelName.allocated.injEq] at he2
  obtain ⟨rfl, rfl, -⟩ := he2
  obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hk
  obtain ⟨hpre', -, hstep'⟩ := coreRun_at hrun.1 hj
  rw [hl, hpre, hpost] at hstep
  rw [hl', hpre'] at hstep'
  exact commit_at_most_once (coreRun_reachable hrun.1 k) hstep (traceFrom_steps_between hrun.1 (k + 1) j hkj) hstep'

/-! ## Journals and steps -/

/-- How one Concrete Execution Model transition changes the Atomic Execution Model state: not at all
    (acquire, release, revoke), by an empty commit (journal extended, resources and identities kept), by a
    non-empty commit (journal extended by one record), or by a restore (journal cut to a prefix). -/
theorem cemStep_journal {s s' : DEMState W X U E C} {l : Label W X U E C} (h : CEMStep ℓ M0 s l s') :
    s'.k = s.k ∨
    (∃ cre w x n, l = .commit cre w x n [] ∧ s'.k.M = s.k.M ∧
      identities M0 s'.k.J = identities M0 s.k.J ∧ ∃ rec, s'.k.J = s.k.J ++ [rec]) ∨
    (∃ cre w x n lw, l = .commit cre w x n lw ∧ lw ≠ [] ∧ ∃ rec, s'.k.J = s.k.J ++ [rec]) ∨
    (∃ i, l = .restore i ∧ s'.k.J = s.k.J.take i) := by
  cases h with
  | other h hne =>
    cases h with
    | forget => exact Or.inl rfl
    | acquire => exact Or.inl rfl
    | release => exact Or.inl rfl
    | revoke => exact Or.inl rfl
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n _ _ _ _ _ _ _ _ hce =>
      have hid := identities_emptyCommit hce
      obtain ⟨_, _, _, hM, hJ, _⟩ := hce
      exact Or.inr (Or.inl ⟨cre, w, x, n, rfl, hM, hid, _, hJ⟩)
    | @restore i _ hr =>
      obtain ⟨_, rfl⟩ := hr
      exact Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl⟩))
  | @commit cre w x n _ _ lw _ _ _ _ _ _ _ _ hlx _ hc _ _ =>
    obtain ⟨_, _, _, hJ, _⟩ := hc
    exact Or.inr (Or.inr (Or.inl ⟨cre, w, x, n, lw, rfl, hlx.1.1, _, hJ⟩))

/-- The local step a realized transfer comes from. -/
theorem realizes_transfer_inv {a : U} {sl : LocalStep E C} {p q : Endpoint E} {b : U}
    (h : Realizes a sl (.transfer p q b)) : sl = .transfer p q := by
  cases sl with
  | transfer p' q' => obtain ⟨_, hc⟩ := h; cases hc; rfl
  | compute => cases h
  | write => cases h
  | read => obtain ⟨_, hc⟩ := h; cases hc
  | spawn => obtain ⟨_, hc⟩ := h; cases hc
  | duplicate => obtain ⟨_, hc⟩ := h; cases hc
  | close => cases h
  | terminate => cases h

/-- The local step a realized dup comes from. -/
theorem realizes_duplicate_inv {a a' b : U} {sl : LocalStep E C} {q : Endpoint E} {f : E} {σ : Sign}
    (h : Realizes a sl (.duplicate a' b q f σ)) : sl = .duplicate q f σ := by
  cases sl with
  | duplicate q' f' σ' => obtain ⟨_, hc⟩ := h; cases hc; rfl
  | compute => cases h
  | write => cases h
  | read => obtain ⟨_, hc⟩ := h; cases hc
  | spawn => obtain ⟨_, hc⟩ := h; cases hc
  | transfer => obtain ⟨_, hc⟩ := h; cases hc
  | close => cases h
  | terminate => cases h

/-- The local step a realized spawn comes from. -/
theorem realizes_spawn_inv {a a' b : U} {sl : LocalStep E C} {v : C} {f : E} {σ : Sign}
    (h : Realizes a sl (.spawn a' b v f σ)) : sl = .spawn v f σ := by
  cases sl with
  | spawn v' f' σ' => obtain ⟨_, hc⟩ := h; cases hc; rfl
  | compute => cases h
  | write => cases h
  | read => obtain ⟨_, hc⟩ := h; cases hc
  | duplicate => obtain ⟨_, hc⟩ := h; cases hc
  | transfer => obtain ⟨_, hc⟩ := h; cases hc
  | close => cases h
  | terminate => cases h

theorem live_of_ownerOf {M : RawState4 U E C} {p : Endpoint E} {b : U} (h : ownerOf M p = some b) :
    p.channel ∈ M.1.L :=
  (ownerOf_eq_some.1 h).1

/-- One commit of the segment, at trace index `j`: if at `j` every end of a `K_j` channel is
    with an `H_j` executor, no name the commit allocates is in `K_j`, and the commit satisfies
    the entry and step clauses, then at `j + 1` every end of a `K_{j+1}` channel is with an
    `H_{j+1}` executor. Along the commit's realized path every end of a `K_{j+1}` channel is
    owned by an executor whose identity after the commit is in `H_{j+1}`. -/
theorem commit_confined (hrun : RunHypotheses ℓ M0 tr) (hN : InitialNames M0) (hcan : CanonicalNamesAll tr)
    {Kp : Nat → E → Prop} {Hp : Nat → ExecutorIdentity U → Prop} {j : Nat} {st : TraceStep W X U E C}
    {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat} {lw : List (LocalStep E C)}
    (hst : tr[j]? = some st) (hl : st.label = .commit cre w x n lw) (hne : lw ≠ [])
    (hP : ∀ e σ c, Kp j e → OwnerIs M0 (stateAt M0 tr j) c ⟨e, σ⟩ → Hp j c)
    (hHmono : ∀ c, Hp j c → Hp (j + 1) c)
    (hentry : ∀ e, Kp (j + 1) e →
      Kp j e ∨ ∃ st cre w x n lw, tr[j]? = some st ∧ st.label = .commit cre w x n lw ∧
        ∃ (i : Nat) (sl : LocalStep E C), lw[i]? = some sl ∧ localAllocatedName sl = some e ∧
          ((∃ q σ, sl = .duplicate q e σ ∧ Kp (j + 1) q.channel) ∨
            (Hp j cre ∧ ∃ v σ, sl = .spawn v e σ)))
    (hfresh : ∀ (i : Nat) (sl : LocalStep E C) e, lw[i]? = some sl → localAllocatedName sl = some e → ¬ Kp j e)
    (hsteps : (∀ (i : Nat), ∀ q f σ, lw[i]? = some (LocalStep.duplicate q f σ) → Kp (j + 1) q.channel → Kp (j + 1) f) ∧
      (∀ (i : Nat), ∀ v f σ, lw[i]? = some (LocalStep.spawn v f σ) → Kp (j + 1) f →
        ∀ σ' c, OwnerIs M0 (stateAt M0 tr (j + 1)) c ⟨f, σ'⟩ → Hp (j + 1) c) ∧
      (∀ (i : Nat), ∀ p q, lw[i]? = some (LocalStep.transfer p q) → Kp (j + 1) p.channel →
        ∀ c, OwnerIs M0 (stateAt M0 tr (j + 1)) c p → Hp (j + 1) c)) :
    ∀ e σ c, Kp (j + 1) e → OwnerIs M0 (stateAt M0 tr (j + 1)) c ⟨e, σ⟩ → Hp (j + 1) c := by
  obtain ⟨hpre, -, hstep⟩ := coreRun_at hrun.1 hst
  rw [hl] at hstep
  obtain ⟨obs, Λ, -, -, -, -, hR, -⟩ := cemStep_commit_realization hstep hne
  have hcom : CommitsAt tr j cre Λ lw := ⟨st, w, x, n, _, hst, hl, hR, rfl⟩
  obtain ⟨a, t, ha, hw, hM, hcm, hreal, -, hV, hV'⟩ := coreRun_commit_realization hrun (hcan cre) hcom hne
  obtain ⟨_, _, _, hJ, _⟩ := hcm
  have hId := identities_commit (M0 := M0) hJ
  -- an executor live before and after the commit keeps its identity
  have hidkeep : ∀ b c0 c, (identities M0 (stateAt M0 tr j).k.J).executor b = some c0 →
      (identities M0 (stateAt M0 tr (j + 1)).k.J).executor b = some c → c = c0 := by
    intro b c0 c h0 h1
    have hb0 := mem_dom_of_identities hV h0
    have hb1 : b ∈ (applyPath (stateAt M0 tr j).k.M t).2.dom := by
      rw [← hM]; exact mem_dom_of_identities hV' h1
    rw [hId, path_identities_executor hw hb0 hb1, h0] at h1
    exact (Option.some.inj h1).symm
  -- an endpoint another executor receives stays with it to the end of the commit
  have hkeepEnd : ∀ (k : Nat) t0 p b, t[k]? = some t0 → b ≠ a →
      ownerOf (apply (applyPath (stateAt M0 tr j).k.M (t.take k)) t0) p = some b →
      ownerOf (stateAt M0 tr (j + 1)).k.M p = some b := by
    intro k t0 p b ht0 hba h
    obtain ⟨-, -, hrest, hsplit⟩ := path_split hw ht0
    rw [hM, hsplit]
    exact path_owner_keep hrest hba h
  -- the index of the step that allocates a name
  have hidx : ∀ (k i : Nat) (sl sl' : LocalStep E C) f, lw[k]? = some sl → localAllocatedName sl = some f →
      lw[i]? = some sl' → localAllocatedName sl' = some f → i = k := by
    intro k i sl sl' f hk hsk hi hsi
    obtain ⟨-, -, -, -, h1⟩ := alloc_step_name hrun hcan hst hl hk hsk
    obtain ⟨-, -, -, -, h2⟩ := alloc_step_name hrun hcan hst hl hi hsi
    exact allocated_index_inj (h2.symm.trans h1)
  have hpath : ∀ k, k ≤ t.length → ∀ p : Endpoint E, Kp (j + 1) p.channel → ∀ b,
      ownerOf (applyPath (stateAt M0 tr j).k.M (t.take k)) p = some b →
      ∀ c, (identities M0 (stateAt M0 tr (j + 1)).k.J).executor b = some c → Hp (j + 1) c := by
    intro k
    induction k with
    | zero =>
      intro _ p hp b hb c hc
      change ownerOf (stateAt M0 tr j).k.M p = some b at hb
      rcases hentry p.channel hp with h | ⟨st', cre', w', x', n', lw', hst', hl', i, sl, hi, hsl, -⟩
      · have hbd : b ∈ (stateAt M0 tr j).k.M.2.dom := owner_mem_dom hV.1 hb
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 ((hV.2.2.2.2.1 b).2 hbd)
        rw [hidkeep b c0 c hc0 hc]
        exact hHmono c0 (hP p.channel p.sign c0 h ⟨b, hc0, hb⟩)
      · have hnl := alloc_not_live_prefix hrun hN hcan hst' hl' hi hsl (stateAt M0 tr j).k.J.length
        rw [List.take_length, hV.2.2.1] at hnl
        exact absurd (live_of_ownerOf hb) hnl
    | succ k ih =>
      intro hk p hp b hb c hc
      have hklt : k < t.length := hk
      have ihk := ih (Nat.le_of_lt hklt)
      obtain ⟨t0, ht0⟩ : ∃ t0, t[k]? = some t0 := ⟨_, List.getElem?_eq_getElem hklt⟩
      rw [List.take_add_one, ht0, applyPath_append] at hb
      change ownerOf (apply (applyPath (stateAt M0 tr j).k.M (t.take k)) t0) p = some b at hb
      obtain ⟨-, hleg, -, -⟩ := path_split hw ht0
      have hact := path_actor hw ht0
      obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back hreal ht0
      cases t0 with
      | compute a' d' => rw [ownerOf_apply_compute] at hb; exact ihk p hp b hb c hc
      | write q d v => rw [Provider.ownerOf_write] at hb; exact ihk p hp b hb c hc
      | read q u v => rw [ownerOf_apply_read] at hb; exact ihk p hp b hb c hc
      | terminate a' => rw [Provider.ownerOf_rede] at hb; exact ihk p hp b hb c hc
      | close e' =>
        rw [Provider.ownerOf_redc] at hb
        split at hb
        · cases hb
        · exact ihk p hp b hb c hc
      | transfer p' q' b' =>
        obtain ⟨hpL, -⟩ := transfer_legal_target hleg
        rw [ownerOf_apply_transfer hpL] at hb
        by_cases hpp : p = p'
        · subst hpp
          rw [if_pos rfl] at hb
          have hbb := Option.some.inj hb
          by_cases hba : b = a
          · have hown : ownerOf (applyPath (stateAt M0 tr j).k.M (t.take k)) p = some b := by
              rw [hba]; exact hact
            exact ihk p hp b hown c hc
          · have hend := hkeepEnd k _ p b ht0 hba (by rw [ownerOf_apply_transfer hpL, if_pos rfl, hbb])
            rw [realizes_transfer_inv hrz] at hsl
            exact hsteps.2.2 k p q' hsl hp c ⟨b, hc, hend⟩
        · rw [if_neg hpp] at hb
          exact ihk p hp b hb c hc
      | duplicate a' b' q' f σ =>
        obtain ⟨-, hqa, hqb, -⟩ := duplicate_legal_owners hleg
        rw [ownerOf_apply_duplicate] at hb
        split at hb
        · exact ihk p hp b hb c hc
        · split at hb
          · rename_i _ hpf
            have hbo := Option.some.inj hb
            rw [realizes_duplicate_inv hrz] at hsl
            have hfK : Kp (j + 1) f := by rw [← hpf]; exact hp
            have hqK : Kp (j + 1) q'.channel := by
              rcases hentry f hfK with h | ⟨st', cre', w', x', n', lw', hst', hl', i, sl', hi, hsl', hd⟩
              · exact absurd h (hfresh k _ f hsl rfl)
              · rw [hst] at hst'
                cases hst'
                rw [hl] at hl'
                cases hl'
                have hik := hidx k i _ sl' f hsl rfl hi hsl'
                subst hik
                rw [hsl] at hi
                rcases hd with ⟨q'', σ'', rfl, hq''⟩ | ⟨_, v, σ'', rfl⟩
                · cases hi; exact hq''
                · cases hi
            have hA := ihk q' hqK a' hqa
            have hB := ihk q'.dual hqK b' hqb
            rcases Entelia.Execution.newOwner_cases σ a' b' p.sign with h | h
            · rw [h] at hbo; rw [← hbo] at hc; exact hA c hc
            · rw [h] at hbo; rw [← hbo] at hc; exact hB c hc
          · cases hb
      | spawn a' b' v f σ =>
        rw [ownerOf_apply_spawn] at hb
        split at hb
        · exact ihk p hp b hb c hc
        · split at hb
          · rename_i hnl hpf
            have hbo := Option.some.inj hb
            rw [realizes_spawn_inv hrz] at hsl
            have hfK : Kp (j + 1) f := by rw [← hpf]; exact hp
            by_cases hba : b = a
            · rcases hentry f hfK with h | ⟨st', cre', w', x', n', lw', hst', hl', i, sl', hi, hsl', hd⟩
              · exact absurd h (hfresh k _ f hsl rfl)
              · rw [hst] at hst'
                cases hst'
                rw [hl] at hl'
                cases hl'
                have hik := hidx k i _ sl' f hsl rfl hi hsl'
                subst hik
                rw [hsl] at hi
                rcases hd with ⟨q'', σ'', rfl, -⟩ | ⟨hcre, v', σ'', rfl⟩
                · cases hi
                · rw [hba] at hc
                  rw [hidkeep a cre c ha hc]
                  exact hHmono cre hcre
            · have hend := hkeepEnd k _ p b ht0 hba
                (by rw [ownerOf_apply_spawn, if_neg hnl, if_pos hpf, hbo])
              exact hsteps.2.1 k v f σ hsl hfK p.sign c ⟨b, hc, by rw [← hpf]; exact hend⟩
          · cases hb
  intro e σ c he ⟨b, hbid, hb⟩
  exact hpath t.length (Nat.le_refl _) ⟨e, σ⟩ he b (by rw [List.take_length, ← hM]; exact hb) c hbid

/-! ## Conditional capability flow -/

/-- **Conditional capability flow**, the stated proposition `CapabilityFlow`. -/
theorem capability_flow (ℓ : C → C → Prop) (M0 : RawState4 U E C) : CapabilityFlow (W := W) ℓ M0 := by
  intro tr t₀ Kp Hp hrun hN hcan ht₀ hK0 hH0 hmono hKin hsteps _ hrest
  -- the journal at `t₀`
  have hreach := coreRun_reachable hrun.1
  have hV := stateAt_validE hrun
  -- a channel of `K_{j+1}` is in `K_j` or allocated by a step of the commit at `j`
  have hentry : ∀ j, t₀ ≤ j → j < tr.length → ∀ e, Kp (j + 1) e →
      Kp j e ∨ ∃ st cre w x n lw, tr[j]? = some st ∧ st.label = .commit cre w x n lw ∧
        ∃ (i : Nat) (sl : LocalStep E C), lw[i]? = some sl ∧ localAllocatedName sl = some e ∧
          ((∃ q σ, sl = .duplicate q e σ ∧ Kp (j + 1) q.channel) ∨
            (Hp j cre ∧ ∃ v σ, sl = .spawn v e σ)) := by
    intro j hj0 hj e he
    rcases hKin j hj0 hj e he with h | ⟨st, cre, w, x, n, lw, hst, hl, hd⟩
    · exact Or.inl h
    · refine Or.inr ⟨st, cre, w, x, n, lw, hst, hl, ?_⟩
      rcases hd with ⟨i, q, σ, hi, hq⟩ | ⟨hc, i, v, σ, hi⟩
      · exact ⟨i, _, hi, rfl, Or.inl ⟨q, σ, rfl, hq⟩⟩
      · exact ⟨i, _, hi, rfl, Or.inr ⟨hc, v, σ, rfl⟩⟩
  -- every channel of `K_j` was live at `t₀` or allocated by a commit of the segment before `j`
  have hknown : ∀ d, t₀ + d ≤ tr.length → ∀ e, Kp (t₀ + d) e →
      (∃ σ c, OwnerIs M0 (stateAt M0 tr t₀) c ⟨e, σ⟩) ∨
      ∃ k, t₀ ≤ k ∧ k < t₀ + d ∧ ∃ st cre w x n lw, tr[k]? = some st ∧ st.label = .commit cre w x n lw ∧
        ∃ (i : Nat) (sl : LocalStep E C), lw[i]? = some sl ∧ localAllocatedName sl = some e := by
    intro d
    induction d with
    | zero => intro _ e he; exact Or.inl (hK0 e he)
    | succ d ih =>
      intro hd e he
      have hlt : t₀ + d < tr.length := hd
      rcases hentry (t₀ + d) (Nat.le_add_right _ _) hlt e he with h | ⟨st, cre, w, x, n, lw, hst, hl, i, sl, hi, hsl, -⟩
      · rcases ih (Nat.le_of_lt hlt) e h with h1 | ⟨k, hk0, hk, rest⟩
        · exact Or.inl h1
        · exact Or.inr ⟨k, hk0, Nat.lt_succ_of_lt hk, rest⟩
      · exact Or.inr ⟨t₀ + d, Nat.le_add_right _ _, Nat.lt_succ_self _, st, cre, w, x, n, lw, hst, hl, i, sl, hi, hsl⟩
  -- the invariant over replayed journal prefixes
  have hinv : ∀ d, t₀ + d ≤ tr.length →
      (stateAt M0 tr (t₀ + d)).k.J.take (stateAt M0 tr t₀).k.J.length = (stateAt M0 tr t₀).k.J ∧
      (stateAt M0 tr t₀).k.J.length ≤ (stateAt M0 tr (t₀ + d)).k.J.length ∧
      ∀ i, (stateAt M0 tr t₀).k.J.length ≤ i → i ≤ (stateAt M0 tr (t₀ + d)).k.J.length →
        ∀ e σ b c, Kp (t₀ + d) e → ownerOf (replay M0 ((stateAt M0 tr (t₀ + d)).k.J.take i)) ⟨e, σ⟩ = some b →
          (identities M0 ((stateAt M0 tr (t₀ + d)).k.J.take i)).executor b = some c → Hp (t₀ + d) c := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero]
      intro _
      refine ⟨List.take_length, Nat.le_refl _, fun i hi1 hi2 e σ b c he hb hc => ?_⟩
      have hi : i = (stateAt M0 tr t₀).k.J.length := Nat.le_antisymm hi2 hi1
      subst hi
      rw [List.take_length, (hV t₀).2.2.1] at hb
      rw [List.take_length] at hc
      exact hH0 e σ c he ⟨b, hc, hb⟩
    | succ d ih =>
      rw [← Nat.add_assoc]
      intro hd
      have hlt : t₀ + d < tr.length := hd
      have hj0 : t₀ ≤ t₀ + d := Nat.le_add_right _ _
      obtain ⟨hPre, hLen, hI⟩ := ih (Nat.le_of_lt hlt)
      obtain ⟨st, hst⟩ : ∃ st, tr[t₀ + d]? = some st := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hst
      -- a prefix covered at `t₀ + d`
      have hA : ∀ i i', (stateAt M0 tr t₀).k.J.length ≤ i' → i' ≤ (stateAt M0 tr (t₀ + d)).k.J.length →
          replay M0 ((stateAt M0 tr (t₀ + d + 1)).k.J.take i) = replay M0 ((stateAt M0 tr (t₀ + d)).k.J.take i') →
          identities M0 ((stateAt M0 tr (t₀ + d + 1)).k.J.take i) =
            identities M0 ((stateAt M0 tr (t₀ + d)).k.J.take i') →
          ∀ e σ b c, Kp (t₀ + d + 1) e →
            ownerOf (replay M0 ((stateAt M0 tr (t₀ + d + 1)).k.J.take i)) ⟨e, σ⟩ = some b →
            (identities M0 ((stateAt M0 tr (t₀ + d + 1)).k.J.take i)).executor b = some c → Hp (t₀ + d + 1) c := by
        intro i i' hi1 hi2 hRp hIp e σ b c he hb hc
        rw [hRp] at hb
        rw [hIp] at hc
        rcases hentry (t₀ + d) hj0 hlt e he with h | ⟨st', cre, w, x, n, lw, hst', hl, k, sl, hk, hsl, -⟩
        · exact (hmono (t₀ + d) hj0 hlt).2 c (hI i' hi1 hi2 e σ b c h hb hc)
        · exact absurd (live_of_ownerOf hb) (alloc_not_live_prefix hrun hN hcan hst' hl hk hsl i')
      -- an extension of the journal by one record
      have hext : ∀ rec, (stateAt M0 tr (t₀ + d + 1)).k.J = (stateAt M0 tr (t₀ + d)).k.J ++ [rec] →
          (stateAt M0 tr (t₀ + d + 1)).k.J.take (stateAt M0 tr t₀).k.J.length = (stateAt M0 tr t₀).k.J ∧
          (stateAt M0 tr t₀).k.J.length ≤ (stateAt M0 tr (t₀ + d + 1)).k.J.length := by
        intro rec hJ
        rw [hJ, List.take_append_of_le_length hLen, List.length_append]
        exact ⟨hPre, Nat.le_trans hLen (Nat.le_add_right _ _)⟩
      have hextTake : ∀ rec i, (stateAt M0 tr (t₀ + d + 1)).k.J = (stateAt M0 tr (t₀ + d)).k.J ++ [rec] →
          i ≤ (stateAt M0 tr (t₀ + d)).k.J.length →
          (stateAt M0 tr (t₀ + d + 1)).k.J.take i = (stateAt M0 tr (t₀ + d)).k.J.take i := by
        intro rec i hJ hi
        rw [hJ, List.take_append_of_le_length hi]
      rcases cemStep_journal hstep with hk | ⟨cre, w, x, n, hl, hM, hid, rec, hJ⟩ |
          ⟨cre, w, x, n, lw, hl, hne, rec, hJ⟩ | ⟨i0, hl, hJ⟩
      · -- acquire, release, revoke: The Atomic Execution Model state is kept
        rw [hpre, hpost] at hk
        refine ⟨by rw [hk]; exact hPre, by rw [hk]; exact hLen, fun i hi1 hi2 => ?_⟩
        rw [hk] at hi2
        exact hA i i hi1 hi2 (by rw [hk]) (by rw [hk])
      · -- an empty commit: resources and identities kept
        rw [hpre, hpost] at hJ hM hid
        obtain ⟨hP1, hL1⟩ := hext rec hJ
        refine ⟨hP1, hL1, fun i hi1 hi2 => ?_⟩
        rcases Nat.lt_or_ge i ((stateAt M0 tr (t₀ + d)).k.J.length + 1) with hi | hi
        · have hle := Nat.le_of_lt_succ hi
          exact hA i i hi1 hle (by rw [hextTake rec i hJ hle]) (by rw [hextTake rec i hJ hle])
        · have hfull : (stateAt M0 tr (t₀ + d + 1)).k.J.length ≤ i := by
            rw [hJ, List.length_append]; exact hi
          refine hA i _ hLen (Nat.le_refl _) ?_ ?_
          · rw [List.take_of_length_le hfull, List.take_length, (hV _).2.2.1, (hV _).2.2.1, hM]
          · rw [List.take_of_length_le hfull, List.take_length, hid]
      · -- a non-empty commit
        rw [hpre, hpost] at hJ
        obtain ⟨hP1, hL1⟩ := hext rec hJ
        refine ⟨hP1, hL1, fun i hi1 hi2 => ?_⟩
        rcases Nat.lt_or_ge i ((stateAt M0 tr (t₀ + d)).k.J.length + 1) with hi | hi
        · have hle := Nat.le_of_lt_succ hi
          exact hA i i hi1 hle (by rw [hextTake rec i hJ hle]) (by rw [hextTake rec i hJ hle])
        · have hfull : (stateAt M0 tr (t₀ + d + 1)).k.J.length ≤ i := by
            rw [hJ, List.length_append]; exact hi
          intro e σ b c he hb hc
          rw [List.take_of_length_le hfull, (hV _).2.2.1] at hb
          rw [List.take_of_length_le hfull] at hc
          refine commit_confined hrun hN hcan hst hl hne (fun e' σ' c' he' ⟨b', hb'id, hb'⟩ => ?_)
            (hmono (t₀ + d) hj0 hlt).2 (hentry (t₀ + d) hj0 hlt) (fun k sl f hk hsl hf => ?_)
            (hsteps (t₀ + d) hj0 hlt st cre w x n lw hst hl) e σ c he ⟨b, hc, hb⟩
          · refine hI _ hLen (Nat.le_refl _) e' σ' b' c' he' ?_ ?_
            · rw [List.take_length, (hV _).2.2.1]; exact hb'
            · rw [List.take_length]; exact hb'id
          · -- a name the commit allocates is not in `K_{t₀+d}`
            rcases hknown d (Nat.le_of_lt hlt) f hf with ⟨σ0, c0, b0, -, hb0⟩ | ⟨k', -, hk', st', cre', w', x', n', lw', hst', hl', i', sl', hi', hsl'⟩
            · have hnl := alloc_not_live_prefix hrun hN hcan hst hl hk hsl (stateAt M0 tr t₀).k.J.length
              rw [hPre, (hV t₀).2.2.1] at hnl
              exact hnl (live_of_ownerOf hb0)
            · exact alloc_once hrun hcan hk' hst' hl' hi' hsl' hst hl hk hsl
      · -- a restore to a prefix at least as long as the journal at `t₀`
        rw [hpre, hpost] at hJ
        have hi0 := hrest (t₀ + d) hj0 hlt st i0 hst hl
        refine ⟨by rw [hJ, List.take_take, Nat.min_eq_left hi0]; exact hPre,
          by rw [hJ, List.length_take]; exact Nat.le_min.2 ⟨hi0, hLen⟩, fun i hi1 hi2 => ?_⟩
        rw [hJ, List.length_take] at hi2
        obtain ⟨hii0, hiJ⟩ := Nat.le_min.1 hi2
        exact hA i i hi1 hiJ (by rw [hJ, List.take_take, Nat.min_eq_left hii0])
          (by rw [hJ, List.take_take, Nat.min_eq_left hii0])
  intro j hj0 hj e σ c he ⟨b, hbid, hb⟩
  have hd : t₀ + (j - t₀) = j := Nat.add_sub_of_le hj0
  obtain ⟨-, hLen, hI⟩ := hinv (j - t₀) (by rw [hd]; exact hj)
  rw [hd] at hLen hI
  refine hI _ hLen (Nat.le_refl _) e σ b c he ?_ ?_
  · rw [List.take_length, (hV j).2.2.1]; exact hb
  · rw [List.take_length]; exact hbid

end Run

end Entelia.SEL
