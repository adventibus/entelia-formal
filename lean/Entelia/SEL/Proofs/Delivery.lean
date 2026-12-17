/-
  Entelia-SEL — Proofs: conditional delivery and migration correctness (a) (member migration, the
  transfer) (`spec/sel.md`: the User Executor contract, member migration)

  `conditional_delivery`, `migration_transfer`: the stated propositions.

  * `read_owner` (as Core's `write_owner`): a read through `p` in a commit is by the executor
    that owns `p` at the commit's start; only the actor acts in a commit. Conditional delivery follows: `b`
    owns `p̄` at the reading commit.
  * migration correctness (a): the commit's realization transfers `e` to the owner of `q̄` (Rule 5.6), which
    is not the actor and so still owns `q̄` at that step (F1); no later step moves `e`. Every
    endpoint of another executor keeps its owner and that executor its identity
    (`commit_owner_keep`).
-/

import Entelia.SEL.Proofs.Grounding

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- A read through `p` in a commit is by the executor that owns `p` at the commit's start. -/
theorem read_owner {ℓ : C → C → Prop} {M0 : RawState4 U E C} {tr : List (TraceStep W X U E C)}
    (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat}
    {cre : ExecutorIdentity U} {Λ : LocalView E C} {lw : List (LocalStep E C)} (hcom : CommitsAt tr t cre Λ lw)
    {i : Nat} {p : Endpoint E} {u v : C} (hi : lw[i]? = some (.read p u v)) {creO : ExecutorIdentity U}
    (hO : OwnerIs M0 (stateAt M0 tr t) creO p) : creO = cre := by
  have hne : lw ≠ [] := fun h0 => by simp [h0] at hi
  obtain ⟨a, tt, ha, hw, -, -, ⟨-, hrz⟩, -, -, -⟩ := coreRun_commit_realization hrun (hcan cre) hcom hne
  obtain ⟨t0, ht0, u', ht⟩ := hrz _ _ hi
  subst ht
  obtain ⟨hpre1, -, -, -⟩ := path_split hw ht0
  have hact : actor (applyPath (stateAt M0 tr t).k.M (tt.take i)) (GlobalStep.read p.dual u' v) = some a :=
    path_actor hw ht0
  obtain ⟨aO, haO, hownO⟩ := hO
  by_cases he : aO = a
  · subst he
    rw [ha] at haO
    exact (Option.some.inj haO).symm
  · have hk := path_owner_keep hpre1 he hownO
    have : ownerOf (applyPath (stateAt M0 tr t).k.M (tt.take i)) p.dual.dual = some a := hact
    rw [Endpoint.dual_dual, hk] at this
    exact absurd (Option.some.inj this) he

/-- **Conditional delivery (delivery, conditional on a read)**, the stated proposition
`ConditionalDelivery`. -/
theorem conditional_delivery (ℓ : C → C → Prop) (M0 : RawState4 U E C) :
    ConditionalDelivery (W := W) ℓ M0 := by
  intro tr j j₂ creA creB creR Λ Λ₂ lw lw₂ p μ hrun hcan hjj _ _ hhold hcom₂ hread
  obtain ⟨i, u, v, hi, -⟩ := hread
  exact (read_owner hrun hcan hcom₂ hi (hhold j₂ (Nat.le_of_lt hjj) (Nat.le_refl _))).symm

/-- **Migration correctness (a) (member migration: the transfer)**, the stated proposition
    `MigrationTransfer`. -/
theorem migration_transfer (ℓ : C → C → Prop) (M0 : RawState4 U E C) (ρM : EnvironmentInterpretation E C) :
    MigrationTransfer (W := W) ℓ M0 ρM := by
  intro tr j creR1 creR2 creA Λ lw i e q hrun hcan hcom hi hnm hR2 hne2 hA hneA
  have hne : lw ≠ [] := fun h0 => by simp [h0] at hi
  obtain ⟨a, t, ha, hw, hM, hcm, hreal, -, hV, hV'⟩ := coreRun_commit_realization hrun (hcan creR1) hcom hne
  -- every endpoint of another executor keeps its owner, and that executor its identity
  have hkeep : ∀ p c, OwnerIs M0 (stateAt M0 tr j) c p → c ≠ creR1 → OwnerIs M0 (stateAt M0 tr (j + 1)) c p := by
    intro p c ⟨b, hb, hbp⟩ hc
    obtain ⟨hp', hb'⟩ := commit_owner_keep hV hV' ha hcm hb (fun h => absurd h.symm hc) hbp
    exact ⟨b, hb', hp'⟩
  obtain ⟨cR2, hR2id, hR2own⟩ := hR2
  have hcR2 : cR2 ≠ a := by
    rintro rfl
    rw [ha] at hR2id
    exact hne2 (Option.some.inj hR2id).symm
  -- the transfer moves `e` to the owner of `q̄`
  obtain ⟨t0, ht0, c0, hc0⟩ := hreal.2 _ _ hi
  subst hc0
  obtain ⟨hpre1, hleg, hrest, hsplit⟩ := path_split hw ht0
  have hq : ownerOf (applyPath (stateAt M0 tr j).k.M (t.take i)) q.dual = some cR2 :=
    path_owner_keep hpre1 hcR2 hR2own
  obtain ⟨heL, hpeer⟩ := transfer_legal_target hleg
  rw [hq] at hpeer
  cases hpeer
  have he1 : ownerOf (apply (applyPath (stateAt M0 tr j).k.M (t.take i)) (.transfer e q cR2)) e = some cR2 := by
    rw [ownerOf_apply_transfer heL, if_pos rfl]
  -- no later step moves `e`
  have hnm' : ∀ t1 ∈ t.drop (i + 1), ¬ GlobalStepMoves e t1 := by
    intro t1 ht1 hmv
    obtain ⟨mm, hmm⟩ := List.mem_iff_getElem?.1 ht1
    rw [List.getElem?_drop] at hmm
    obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back hreal hmm
    exact hnm (i + 1 + mm) sl (by omega) hsl e List.mem_cons_self (realizes_moves hrz hmv)
  have hend : ownerOf (stateAt M0 tr (j + 1)).k.M e = some cR2 := by
    rw [hM, hsplit]
    exact ownerOf_keep_path hrest he1 hnm'
  obtain ⟨-, hR2id'⟩ := commit_owner_keep hV hV' ha hcm hR2id (fun h => absurd h hne2.symm) hR2own
  have hR2e : OwnerIs M0 (stateAt M0 tr (j + 1)) creR2 e := ⟨cR2, hR2id', hend⟩
  refine ⟨hR2e, hkeep, fun href => ⟨href, hkeep _ _ hA hneA, by rw [Endpoint.dual_dual]; exact hR2e⟩⟩

end Run

end Entelia.SEL
