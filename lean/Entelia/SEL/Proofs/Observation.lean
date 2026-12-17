/-
  Entelia-SEL — Proofs: observation through another executor (`spec/sel.md`: the theorems of the library)

  `observed_fact_held : ObservedFactHeld …`, the stated proposition. By induction on the
  observer's commits: a fact new in a commit is told by a message it reads, which another
  executor wrote strictly earlier (`read_written_earlier`, message provenance); a fact already in the view
  was in the data at the end of the previous commit (`Linked`) or in the creation data.

  `write_owner`: a write through `p` is by the executor that owns `p` at the commit's start, as
  `read_owner` for reads.
-/

import Entelia.SEL.CompositionStatements
import Entelia.SEL.Proofs.RunOrder
import Entelia.SEL.Proofs.Delivery

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- A write through `p` in a commit is by the executor that owns `p` at the commit's start. -/
theorem write_owner {ℓ : C → C → Prop} {M0 : RawState4 U E C} {tr : List (TraceStep W X U E C)}
    (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat}
    {cre : ExecutorIdentity U} {Λ : LocalView E C} {lw : List (LocalStep E C)} (hcom : CommitsAt tr t cre Λ lw)
    {i : Nat} {p : Endpoint E} {d v : C} (hi : lw[i]? = some (.write p d v)) {creO : ExecutorIdentity U}
    (hO : OwnerIs M0 (stateAt M0 tr t) creO p) : creO = cre := by
  have hne : lw ≠ [] := fun h0 => by simp [h0] at hi
  obtain ⟨a, tt, ha, hw, -, -, ⟨-, hrz⟩, -, -, -⟩ := coreRun_commit_realization hrun (hcan cre) hcom hne
  obtain ⟨t0, ht0, ht⟩ := hrz _ _ hi
  have ht : t0 = .write p d v := ht
  subst ht
  obtain ⟨hpre1, -, -, -⟩ := path_split hw ht0
  have hact : actor (applyPath (stateAt M0 tr t).k.M (tt.take i)) (GlobalStep.write p d v) = some a :=
    path_actor hw ht0
  obtain ⟨aO, haO, hownO⟩ := hO
  by_cases he : aO = a
  · subst he
    rw [ha] at haO
    exact (Option.some.inj haO).symm
  · have hk := path_owner_keep hpre1 he hownO
    have : ownerOf (applyPath (stateAt M0 tr t).k.M (tt.take i)) p = some a := hact
    rw [hk] at this
    exact absurd (Option.some.inj this) he

/-- **Observation through another executor**, the stated proposition `ObservedFactHeld`. -/
theorem observed_fact_held {F : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C)
    (announce : Endpoint E → Msg → Option F) (record : C → F → Prop) (Holds : CommittedExecution E C → F → Prop) :
    ObservedFactHeld (W := W) ℓ M0 announce record Holds := by
  intro tr t cre v hrun hcan ht hl h0 hobs hself hann
  have step : ∀ (k : Nat) cm p μ f, (retainedHistory cre (tr.take t))[k]? = some cm → ReadsMessage cm p μ →
      announce p μ = some f →
      ∃ (i : Nat), ∃ cmr p μ, i ≤ k ∧ (retainedHistory cre (tr.take t))[i]? = some cmr ∧ ReadsMessage cmr p μ ∧
        announce p μ = some f ∧
        ∃ creW, creW ≠ cre ∧ ∃ cw ∈ retainedHistory creW (tr.take t), cw.traceIndex < cmr.traceIndex ∧
          WritesMessage cw p.dual μ ∧ Holds cw f := by
    intro k cm p μ f hk hread ha
    have hm := mem_of_getElem?_some hk
    obtain ⟨i, a, b, hi, hμ⟩ := hread
    obtain ⟨creW, cw, hcw, hne, hlt, hw⟩ := read_written_earlier hrun hcan ht hm hi hμ (fun c' hc' => hself c' hc' p μ f ha)
    exact ⟨k, cm, p, μ, Nat.le_refl _, hk, ⟨i, a, b, hi, hμ⟩, ha, creW, hne, cw, hcw, hlt, hw, hann creW cw hcw p μ f ha hw⟩
  intro k
  induction k with
  | zero =>
    intro cm Λ' f hk hf hr
    rcases hobs cm (mem_of_getElem?_some hk) Λ' hf f hr with hy | ⟨p, μ, hread, ha⟩
    · rcases linked_view_data hl hk with ⟨-, hd⟩ | ⟨_, _, _, h00, _⟩
      · rw [hd] at hy; exact (h0 f hy).elim
      · cases h00
    · exact step 0 cm p μ f hk hread ha
  | succ k ih =>
    intro cm Λ' f hk hf hr
    rcases hobs cm (mem_of_getElem?_some hk) Λ' hf f hr with hy | ⟨p, μ, hread, ha⟩
    · rcases linked_view_data hl hk with ⟨h00, -⟩ | ⟨k0, c, Λ, hk0, hc, hfc, hd⟩
      · cases h00
      · cases hk0
        rw [← hd] at hy
        obtain ⟨i, cmr, p, μ, hik, hrest⟩ := ih c Λ f hc hfc hy
        exact ⟨i, cmr, p, μ, Nat.le_succ_of_le hik, hrest⟩
    · exact step (k + 1) cm p μ f hk hread ha

end Run

end Entelia.SEL
