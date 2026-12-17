/-
  Entelia-SEL — Proofs: response correctness, User Interaction (`spec/sel.md`: the User Interaction
  contract, the theorems of the library)

  * `identity_origin`: the identity a call is recorded under was allocated by the commit that
    asked it (by induction on the history, with `KeptWithEntry`).
  * `identity_unique`: two calls ever recorded under `ι`, by any services of the run with
    histories satisfying the contract, are the same call of the same executor. The two asking
    commits allocate the same channel name, so they are one commit (freshness of prescribed names,
    `alloc_once`), and distinct calls of one commit have distinct identities.
  * `interaction_correctness : InteractionCorrectness`: response correctness (a), (b) at the service, (c).
  * `delegated_response_authorized : DelegatedResponseAuthorized`: response correctness (b) for delegated
    responses, with the admission commit and the owner of the writing end.
  * `resolution_authorized`: every resolution is authorized, directly or through a User executor.
  * `observed_resolution`, `observed_resolutions_agree`, `observed_visible`: an observer's record
    of resolutions (`ObservedFactHeld`) is grounded in the service's resolving commit, two
    recorded resolutions of one identity are equal, and who may see one could see it at the
    service.
-/

import Entelia.SEL.Proofs.Observation
import Entelia.SEL.Proofs.ToolRecord
import Entelia.SEL.Proofs.CapabilityFlow
import Entelia.SEL.Proofs.Grounding
import Entelia.SEL.Proofs.Visibility

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

/-! ## On one history -/

section History

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

namespace UserInteractionService

variable {S Key Qn Usr Ans Inp K Cl Q : Type} {UI : UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q}
variable {v : MessageMultiset Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}

/-- No commit introduces a result for a call with no entry in its view (the class is
    non-repeatable, result introduction). -/
theorem not_done_of_none (hc : UI.Contract h) {cm : CommittedExecution E C} (hm : cm ∈ h)
    {st st' : Tool.State S E Key Qn Ans} (hv : UI.tool.viewState cm = some st) (hf : UI.tool.finalState cm = some st')
    {cb : Endpoint E} {κ : Key} {q : Qn} {r : Ans} (h0 : st.record cb κ = none) : st'.record cb κ ≠ some (.done q r) := by
  intro h1
  have := (hc.tool.introduced cm hm st st' hv hf cb κ q r h1 (by intro _ _ hh; rw [h0] at hh; cases hh)).2 hc.nonRepeatable
  rw [h0] at this; cases this

/-- The view of commit `k` is the creation data's, or the end of the previous commit. -/
theorem view_cases (hl : Linked (some v) h) (h0 : ∃ st0, UI.tool.decode v = some st0 ∧ Tool.RecordEmpty st0)
    (hc : UI.Contract h) {k : Nat} {cm : CommittedExecution E C} (hk : h[k]? = some cm) :
    ∃ st, UI.tool.viewState cm = some st ∧
      (Tool.RecordEmpty st ∨ ∃ k' cp, k = k' + 1 ∧ h[k']? = some cp ∧ UI.tool.finalState cp = some st) := by
  cases k with
  | zero =>
    obtain ⟨st0, hd, he⟩ := h0
    exact ⟨st0, by rw [UI.tool.viewState_zero hl hk, hd], .inl he⟩
  | succ k =>
    obtain ⟨cp, hp⟩ := getElem?_of_le hk (Nat.le_succ k)
    obtain ⟨st, hv, hfp⟩ := Tool.viewState_next hl hc.tool hp hk
    exact ⟨st, hv, .inr ⟨k, cp, rfl, hp, hfp⟩⟩

/-- A call recorded under `ι` at the end of commit `k` was asked under `ι` at or before it. -/
theorem identity_origin (hl : Linked (some v) h) (h0 : ∃ st0, UI.tool.decode v = some st0 ∧ Tool.RecordEmpty st0)
    (hc : UI.Contract h) : ∀ (k : Nat) cm cb κ ι, h[k]? = some cm → UI.RecordedAs cm cb κ ι →
      ∃ (i : Nat), ∃ ci q, i ≤ k ∧ h[i]? = some ci ∧ UI.Asks ci cb κ ι q := by
  intro k
  induction k with
  | zero =>
    intro cm cb κ ι hk ⟨st', hf, hne, hid⟩
    have hm := mem_of_getElem?_some hk
    obtain ⟨st, hv, he | ⟨_, _, h00, _⟩⟩ := view_cases hl h0 hc hk
    · cases h1 : st'.record cb κ with
      | none => exact absurd h1 hne
      | some e =>
        cases e with
        | done q r => exact absurd h1 (not_done_of_none hc hm hv hf (he cb κ))
        | intent q =>
          obtain ⟨ι', hι', hal⟩ := hc.allocated cm hm st st' hv hf cb κ q (he cb κ) h1
          rw [hid] at hι'; cases hι'
          exact ⟨0, cm, q, Nat.le_refl _, hk, ⟨st, st', hv, hf, he cb κ, h1⟩, ⟨st', hf, hne, hid⟩, hal⟩
    · cases h00
  | succ k ih =>
    intro cm cb κ ι hk ⟨st', hf, hne, hid⟩
    have hm := mem_of_getElem?_some hk
    obtain ⟨cp, hp⟩ := getElem?_of_le hk (Nat.le_succ k)
    obtain ⟨st, hv, hfp⟩ := Tool.viewState_next hl hc.tool hp hk
    cases h0' : st.record cb κ with
    | some e =>
      have hne0 : st.record cb κ ≠ none := by rw [h0']; simp
      have hid' := ((hc.kept cm hm st st' hv hf cb κ hne).1 hne0).symm.trans hid
      obtain ⟨i, ci, q, hi, hrest⟩ := ih cp cb κ ι hp ⟨st, hfp, hne0, hid'⟩
      exact ⟨i, ci, q, Nat.le_succ_of_le hi, hrest⟩
    | none =>
      cases h1 : st'.record cb κ with
      | none => exact absurd h1 hne
      | some e =>
        cases e with
        | done q r => exact absurd h1 (not_done_of_none hc hm hv hf h0')
        | intent q =>
          obtain ⟨ι', hι', hal⟩ := hc.allocated cm hm st st' hv hf cb κ q h0' h1
          rw [hid] at hι'; cases hι'
          exact ⟨k + 1, cm, q, Nat.le_refl _, hk, ⟨st, st', hv, hf, h0', h1⟩, ⟨st', hf, hne, hid⟩, hal⟩

/-- A resolution recorded at the end of commit `k` was made by a commit at or before it. -/
theorem resolution_origin (hl : Linked (some v) h) (h0 : ∃ st0, UI.tool.decode v = some st0 ∧ Tool.RecordEmpty st0)
    (hc : UI.Contract h) : ∀ (k : Nat) cm st' cb κ ι q u r, h[k]? = some cm → UI.tool.finalState cm = some st' →
      UI.identity st'.state cb κ = some ι → st'.record cb κ = some (.done q r) → UI.responder st'.state cb κ = some u →
      ∃ (i : Nat), ∃ ci, i ≤ k ∧ h[i]? = some ci ∧ UI.Resolves ci cb κ ι q u r := by
  intro k
  induction k with
  | zero =>
    intro cm st' cb κ ι q u r hk hf hid hd hu
    obtain ⟨st, hv, he | ⟨_, _, h00, _⟩⟩ := view_cases hl h0 hc hk
    · exact absurd hd (not_done_of_none hc (mem_of_getElem?_some hk) hv hf (he cb κ))
    · cases h00
  | succ k ih =>
    intro cm st' cb κ ι q u r hk hf hid hd hu
    have hm := mem_of_getElem?_some hk
    obtain ⟨cp, hp⟩ := getElem?_of_le hk (Nat.le_succ k)
    obtain ⟨st, hv, hfp⟩ := Tool.viewState_next hl hc.tool hp hk
    have hne : st'.record cb κ ≠ none := by rw [hd]; simp
    have new : (∀ q' r', st.record cb κ ≠ some (.done q' r')) →
        ∃ (i : Nat), ∃ ci, i ≤ k + 1 ∧ h[i]? = some ci ∧ UI.Resolves ci cb κ ι q u r := fun hnd =>
      ⟨k + 1, cm, Nat.le_refl _, hk, ⟨st, st', hv, hf, hd, hnd⟩, ⟨st', hf, hne, hid⟩, st', hf, hu⟩
    cases h0' : st.record cb κ with
    | none => exact new (by intro _ _ hh; rw [h0'] at hh; cases hh)
    | some e =>
      cases e with
      | intent q' => exact new (by intro _ _ hh; rw [h0'] at hh; cases hh)
      | done q' r' =>
        have hT := (hc.tool.monotone (k + 1) cm st st' hk hv hf cb κ).2.2.1 q' r' h0'
        have hK := hc.kept cm hm st st' hv hf cb κ hne
        rcases hT with hT | ⟨hT, -⟩
        · rw [hd] at hT; cases hT
          obtain ⟨i, ci, hi, hrest⟩ := ih cp st cb κ ι q u r hp hfp ((hK.1 (by rw [h0']; simp)).symm.trans hid) h0'
            ((hK.2 q r h0').symm.trans hu)
          exact ⟨i, ci, Nat.le_succ_of_le hi, hrest⟩
        · exact absurd hT hne

end UserInteractionService

end History

/-! ## On a run -/

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}
  {tr : List (TraceStep W X U (ChannelName E0 X) (MessageMultiset Msg))}

/-- Two retained commits that allocate the same channel are one commit of one executor. -/
theorem allocates_same (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre cre' : ExecutorIdentity U} {i i' : Nat} {c c' : CommittedExecution E C}
    (hi : (retainedHistory cre (tr.take t))[i]? = some c) (hi' : (retainedHistory cre' (tr.take t))[i']? = some c')
    {ι : E} (ha : CommittedExecution.Allocates c ι) (ha' : CommittedExecution.Allocates c' ι) :
    cre = cre' ∧ i = i' ∧ c = c' := by
  have get : ∀ {d : CommittedExecution E C}, CommittedExecution.Allocates d ι →
      ∃ (n : Nat), ∃ sl, d.steps[n]? = some sl ∧ localAllocatedName sl = some ι := by
    rintro d ⟨j, ⟨p, σ, hs⟩ | ⟨w, σ, hs⟩⟩ <;> exact ⟨j, _, hs, rfl⟩
  have hm := mem_of_getElem?_some hi
  have hm' := mem_of_getElem?_some hi'
  have hti : c.traceIndex = c'.traceIndex := by
    obtain ⟨n, sl, hn, he⟩ := get ha
    obtain ⟨n', sl', hn', he'⟩ := get ha'
    obtain ⟨⟨st, w, x, m, r, hst, hl, -, -⟩, -⟩ := retained_commitsAt t hm
    obtain ⟨⟨st', w', x', m', r', hst', hl', -, -⟩, -⟩ := retained_commitsAt t hm'
    rcases Nat.lt_trichotomy c.traceIndex c'.traceIndex with hlt | heq | hgt
    · exact (alloc_once hrun hcan hlt hst hl hn he hst' hl' hn' he').elim
    · exact heq
    · exact (alloc_once hrun hcan hgt hst' hl' hn' he' hst hl hn he).elim
  have hcre : cre = cre' := by
    obtain ⟨⟨st, w, x, m, r, hst, hl, -, -⟩, -⟩ := retained_commitsAt t hm
    obtain ⟨⟨st', w', x', m', r', hst', hl', -, -⟩, -⟩ := retained_commitsAt t hm'
    rw [hti, hst'] at hst; cases hst
    have h := hl'.symm.trans hl
    injection h with h1
    exact h1.symm
  subst hcre
  have hord := retained_journal_order hrun t ht cre
  obtain ⟨hp, -, -⟩ := retained_prefix hrun cre t ht c hm
  obtain ⟨hp', -, -⟩ := retained_prefix hrun cre t ht c' hm'
  have hii : i = i' := by
    rcases Nat.lt_trichotomy i i' with h | h | h
    · have := pairwise_getElem? hord hi hi' h; rw [hp, hp', hti] at this; exact absurd this (Nat.lt_irrefl _)
    · exact h
    · have := pairwise_getElem? hord hi' hi h; rw [hp, hp', hti] at this; exact absurd this (Nat.lt_irrefl _)
  subst hii
  rw [hi] at hi'; cases hi'
  exact ⟨rfl, rfl, rfl⟩

section Service

variable {S Key Qn Usr Ans Inp K Cl Q : Type} {UI : UserInteractionService (ChannelName E0 X) Msg S Key Qn Usr Ans Inp K Cl Q}

/-- A retained history of a User Interaction service: linked from creation data with an empty
    record, and satisfying the contract. -/
def UserInteractionService.Conforms (UI : UserInteractionService (ChannelName E0 X) Msg S Key Qn Usr Ans Inp K Cl Q)
    (h : List (CommittedExecution E C)) : Prop :=
  (∃ v, Linked (some v) h ∧ ∃ st0, UI.tool.decode v = some st0 ∧ Tool.RecordEmpty st0) ∧ UI.Contract h

/-- **An identity belongs to one call of one executor, for the whole retained history**, whether
    or not the call is still recorded. -/
theorem identity_unique (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre cre' : ExecutorIdentity U} (hc : UI.Conforms (retainedHistory cre (tr.take t)))
    (hc' : UI.Conforms (retainedHistory cre' (tr.take t))) {i j : Nat} {ci cj : CommittedExecution E C}
    (hi : (retainedHistory cre (tr.take t))[i]? = some ci) (hj : (retainedHistory cre' (tr.take t))[j]? = some cj)
    {cb cb' : Endpoint E} {κ κ' : Key} {ι : E} (h1 : UI.RecordedAs ci cb κ ι) (h2 : UI.RecordedAs cj cb' κ' ι) :
    cre = cre' ∧ cb = cb' ∧ κ = κ' := by
  obtain ⟨⟨v, hl, h0⟩, hC⟩ := hc
  obtain ⟨⟨v', hl', h0'⟩, hC'⟩ := hc'
  obtain ⟨a, ca, qa, -, ha, -, ⟨st1, hf1, hn1, hid1⟩, hala⟩ := UserInteractionService.identity_origin hl h0 hC i ci cb κ ι hi h1
  obtain ⟨b, cc, qb, -, hb, -, ⟨st2, hf2, hn2, hid2⟩, halb⟩ := UserInteractionService.identity_origin hl' h0' hC' j cj cb' κ' ι hj h2
  obtain ⟨rfl, rfl, rfl⟩ := allocates_same hrun hcan ht ha hb hala halb
  rw [hf1] at hf2; cases hf2
  exact ⟨rfl, hC.injective ca (mem_of_getElem?_some ha) st1 hf1 cb κ cb' κ' ι hn1 hn2 hid1 hid2⟩

/-- **Response correctness (a), (b) at the service, (c)**, the stated proposition `InteractionCorrectness`. -/
theorem interaction_correctness (ℓ : C → C → Prop) (M0 : RawState4 U E C)
    (UI : UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q) : InteractionCorrectness (W := W) ℓ M0 UI := by
  intro tr t cre v hrun hcan ht hl h0 hc d cd cb κ ι q u r hd hr
  have hcon : UI.Conforms (retainedHistory cre (tr.take t)) := ⟨⟨v, hl, h0⟩, hc⟩
  have hSEL3 := tool_record_correctness UI.tool v _ hl h0 hc.tool
  obtain ⟨hint, hrec, st', hf, hu⟩ := hr
  have hint0 := hint
  obtain ⟨st, stf, hv, hf', hdone, hnd⟩ := hint
  rw [hf] at hf'; cases hf'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, ci, hlt, hi, hin⟩ := (hSEL3 cb κ).2.2.2.2.1 hc.nonRepeatable d cd q r hd hint0
    obtain ⟨a, ca, qa, -, ha, hina, hra⟩ := UserInteractionService.identity_origin hl h0 hc d cd cb κ ι hd hrec
    have := (hSEL3 cb κ).1 i a ci ca _ _ hi ha hin hina
    subst this
    rw [hi] at ha; cases ha
    exact ⟨i, ci, hlt, hi, hin, hra⟩
  · have hmd := mem_of_getElem?_some hd
    obtain ⟨ι', u', hid', hu', hmay, hadm⟩ := hc.admitted cd hmd st st' hv hf cb κ q r hdone hnd
    rw [hu] at hu'; cases hu'
    obtain ⟨st2, hf2, hne2, hid2⟩ := hrec
    rw [hf] at hf2; cases hf2
    have hne : st.record cb κ ≠ none := fun hn =>
      UserInteractionService.not_done_of_none hc hmd hv hf hn hdone
    rw [(hc.kept cd hmd st st' hv hf cb κ hne2).1 hne, hid'] at hid2; cases hid2
    exact ⟨hmay, st', hf, hadm⟩
  · intro d' cd' cb' κ' ι' q' u' r' hd' ⟨hint', hrec', st2, hf2, hu2⟩ hor
    have hkey : cb' = cb ∧ κ' = κ := by
      rcases hor with rfl | h
      · exact (identity_unique hrun hcan ht hcon hcon hd' hd hrec' hrec).2
      · exact h
    obtain ⟨rfl, rfl⟩ := hkey
    have := (hSEL3 cb' κ').2.1 d' d cd' cd _ _ _ _ hd' hd hint' hint0
    subst this
    rw [hd] at hd'; cases hd'
    rw [hf] at hf2; cases hf2
    obtain ⟨_, st3, _, hf3, hdone3, _⟩ := hint'
    rw [hf] at hf3; cases hf3
    rw [hdone] at hdone3; cases hdone3
    rw [hu] at hu2; cases hu2
    obtain ⟨st4, hf4, -, hid4⟩ := hrec
    obtain ⟨st5, hf5, -, hid5⟩ := hrec'
    rw [hf4] at hf5; cases hf5
    rw [hid4] at hid5; cases hid5
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Service

/-! ## Delegated responses -/

/-- **Response correctness (b), delegated responses**, the stated proposition `DelegatedResponseAuthorized`.
-/
theorem delegated_response_authorized {K Usr Cl Q Key Inp Rcpt Act Tgt Ans : Type} (ℓ : C → C → Prop)
    (M0 : RawState4 U E C) (Ux : UserExecutor E Msg K Usr Cl Q Key Inp Rcpt Act Tgt)
    (response : Msg → Option (E × Usr × Ans)) (responseOf : Inp → Option (E × Ans)) (respond : E → Q) :
    DelegatedResponseAuthorized (W := W) ℓ M0 Ux response responseOf respond := by
  intro tr j creI cm p μ ι u r hrun hcan hj hcm hresp hread hU hself
  obtain ⟨i0, u0, w0, hi0, hμ0⟩ := hread
  obtain ⟨creU, cms, hcms, hne, hlt, hw⟩ := read_written_earlier hrun hcan hj hcm hi0 hμ0 hself
  obtain ⟨hRA, hC, v, hl, hv⟩ := hU creU cms hcms p.dual μ ι u r hresp hw
  obtain ⟨κ, e, hrec, hro, hdec, hau⟩ := hRA cms hcms p.dual μ ι u r hresp hw
  refine ⟨creU, hne, cms, hcms, hlt, hw, ?_, ?_⟩
  · intro creO hO
    obtain ⟨iw, dw, vw, hiw, -⟩ := hw
    exact write_owner hrun hcan (retained_commitsAt j hcms).1 hiw hO
  obtain ⟨k, hk⟩ := exists_getElem?_of_mem hcms
  -- the admission commit of an entry at the end of commit `k'`
  have fin : ∀ (k' : Nat) (c0 : CommittedExecution E C) Λ', (retainedHistory creU (tr.take j))[k']? = some c0 →
      commitFinalView c0 = some Λ' → Ux.record Λ'.data κ = some e →
      ∃ (i : Nat), ∃ cma e₁ Λa, i ≤ k' ∧ (retainedHistory creU (tr.take j))[i]? = some cma ∧
        Ux.record cma.view.data κ = none ∧ commitFinalView cma = some Λa ∧ Ux.record Λa.data κ = some e₁ ∧
        e₁.input = e.input ∧ ∃ u₀, Ux.principal v = some u₀ ∧ (u = u₀ ∨ Ux.delegations cma.view.data u (respond ι)) := by
    intro k' c0 Λ' hk0 hf he
    obtain ⟨i, cma, Λa, e₁, hik, hi, hfa, hnone, he₁, hin⟩ := UserExecutor.record_introduced hl hv hC k' c0 Λ' e hk0 hf he
    obtain ⟨u₀, hu₀, hb⟩ := ((hC.monotone cma (mem_of_getElem?_some hi) Λa hfa κ).2.2.1 hnone e₁ he₁).2
    have hp := (principal_constant Ux.principal hl hC.principal i cma hi).1
    obtain ⟨u', c', hau', -, hor⟩ := hb
    obtain ⟨c, hau, -⟩ := hau
    have hin' : e₁.input = e.input := by first | exact hin | exact hin.symm
    rw [hin'] at hau' hor
    rw [hau] at hau'; cases hau'
    rw [hdec] at hor
    exact ⟨i, cma, e₁, Λa, hik, hi, hnone, hfa, he₁, hin', u₀, by rw [← hp]; exact hu₀, hor⟩
  have main : ∃ (i : Nat), ∃ cma e₁ Λa, i ≤ k ∧ (retainedHistory creU (tr.take j))[i]? = some cma ∧
        Ux.record cma.view.data κ = none ∧ commitFinalView cma = some Λa ∧ Ux.record Λa.data κ = some e₁ ∧
        e₁.input = e.input ∧ ∃ u₀, Ux.principal v = some u₀ ∧ (u = u₀ ∨ Ux.delegations cma.view.data u (respond ι)) := by
    rcases hrec with hview | ⟨Λ', hf, he⟩
    · rcases linked_view_data hl hk with ⟨-, hd⟩ | ⟨k0, c0, Λ, hk0, hc0, hfc, hd⟩
      · rw [hd, hv κ] at hview; cases hview
      · rw [← hd] at hview
        obtain ⟨i, cma, e₁, Λa, hik, hrest⟩ := fin k0 c0 Λ hc0 hfc hview
        exact ⟨i, cma, e₁, Λa, by omega, hrest⟩
    · exact fin k cms Λ' hk hf he
  obtain ⟨i, cma, e₁, Λa, hik, hi, hnone, hfa, he₁, hin, u₀, hu₀, hor⟩ := main
  have hma := mem_of_getElem?_some hi
  have hle : cma.traceIndex ≤ cms.traceIndex := by
    rcases Nat.lt_or_eq_of_le hik with h | h
    · exact Nat.le_of_lt (retained_trace_order hrun hj hcms hma (pairwise_getElem? (retained_journal_order hrun j hj creU) hi hk h))
    · subst h; rw [hk] at hi; cases hi; exact Nat.le_refl _
  exact ⟨cma, hma, hle, κ, e₁, Λa, hnone, hfa, he₁, by rw [hin]; exact hro, by rw [hin]; exact hdec,
    by rw [hin]; exact hau, v, u₀, hl, hu₀, hor⟩

/-! ## Every resolution is authorized -/

variable {S Key Qn Usr Ans Inp K Cl Q : Type} {UI : UserInteractionService (ChannelName E0 X) Msg S Key Qn Usr Ans Inp K Cl Q}

/-- **Response correctness (b), composed.** A commit of a User Interaction service that resolves `ι` with
    `(u, r)` does so for a question that lets `u` answer, and the response is authorized:
    directly, by a stored input that submitted `(ι, r)` with a credential verifying to `u`,
    allowed the response; or by a User executor, through a delegation end of the service's view,
    with the admission of `ResponseProvenance`. The question's restriction and the authorization
    both hold; neither stands in for the other. -/
theorem resolution_authorized {Key' Inp' Rcpt Act Tgt : Type}
    (Ux : UserExecutor E Msg K Usr Cl Q Key' Inp' Rcpt Act Tgt) (responseOf' : Inp' → Option (E × Ans))
    (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre : ExecutorIdentity U} (hc : UI.Conforms (retainedHistory cre (tr.take t)))
    (hU : RespondersConform Ux UI.response responseOf' UI.respond tr t)
    (hself : ∀ cm ∈ retainedHistory cre (tr.take t), ∀ p μ x, UI.response μ = some x → ¬ WritesMessage cm p μ)
    {d : Nat} {cd : CommittedExecution E C} (hd : (retainedHistory cre (tr.take t))[d]? = some cd)
    {cb : Endpoint E} {κ : Key} {ι : E} {q : Qn} {u : Usr} {r : Ans} (hr : UI.Resolves cd cb κ ι q u r) :
    UI.mayRespond q u ∧
      ((∃ st' m c, UI.tool.finalState cd = some st' ∧ UI.evidence st'.state cb κ = some m ∧
          UI.responseOf m = some (ι, r) ∧ UI.authorization.auth (UI.cred m) = some (u, c) ∧
          UI.authorization.allow u c (UI.respond ι)) ∨
        ∃ p μ, UI.delegationEnd cd.view.data p ∧ ReadsMessage cd p μ ∧ UI.response μ = some (ι, u, r) ∧
          ResponseProvenance M0 Ux responseOf' UI.respond tr t cre cd p μ ι u r) := by
  obtain ⟨⟨v, hl, h0⟩, hC⟩ := hc
  obtain ⟨-, ⟨hmay, st', hf, hadm⟩, -⟩ := interaction_correctness ℓ M0 UI tr t cre v hrun hcan ht hl h0 hC d cd cb κ ι q u r hd hr
  refine ⟨hmay, ?_⟩
  rcases hadm with ⟨m, c, hrest⟩ | ⟨p, μ, hp, hread, hresp⟩
  · exact .inl ⟨st', m, c, hf, hrest⟩
  · have hm := mem_of_getElem?_some hd
    exact .inr ⟨p, μ, hp, hread, hresp, delegated_response_authorized ℓ M0 Ux UI.response responseOf' UI.respond tr t cre cd
      p μ ι u r hrun hcan ht hm hresp hread hU (fun cm' hm' => hself cm' hm' _ μ _ hresp)⟩

/-! ## Observed resolutions -/

/-- What a User Interaction service tells: the item is recorded in the commit's view or at its
    end. -/
def UserInteractionService.RecordsIn (UI : UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q)
    (cw : CommittedExecution E C) (item : UserInteractionService.Observation E Qn Usr Ans) : Prop :=
  UI.Records cw.view.data item ∨ ∃ Λ', commitFinalView cw = some Λ' ∧ UI.Records Λ'.data item

/-- The hypotheses of an observation of User Interaction services by `cre` at trace index `t`:
    every executor with a retained commit writing a telling message is a User Interaction
    service that tells only what it records; the observer's data record no item at creation,
    items are recorded only as told, and the observer writes no telling message itself. -/
structure ObservesInteractions (UI : UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q)
    (announce : Endpoint E → Msg → Option (UserInteractionService.Observation E Qn Usr Ans))
    (record : C → UserInteractionService.Observation E Qn Usr Ans → Prop)
    (tr : List (TraceStep W X U E C)) (t : Nat) (cre : ExecutorIdentity U) : Prop where
  services : ∀ creS, ∀ cw ∈ retainedHistory creS (tr.take t), ∀ p μ item, announce p μ = some item →
    WritesMessage cw p.dual μ → UI.Conforms (retainedHistory creS (tr.take t))
  announced : ∀ creS, Announced announce UI.RecordsIn (retainedHistory creS (tr.take t))
  initial : ∃ v, Linked (some v) (retainedHistory cre (tr.take t)) ∧ ∀ item, ¬ record v item
  observed : Observed announce record (retainedHistory cre (tr.take t))
  distinct : ∀ cm ∈ retainedHistory cre (tr.take t), ∀ p μ item, announce p μ = some item → ¬ WritesMessage cm p.dual μ

variable {announce : Endpoint (ChannelName E0 X) → Msg → Option (UserInteractionService.Observation (ChannelName E0 X) Qn Usr Ans)}
  {record : MessageMultiset Msg → UserInteractionService.Observation (ChannelName E0 X) Qn Usr Ans → Prop}

/-- **An observed resolution was made.** A resolution of `ι` in the observer's data at the end of
    a commit `h_k` was made by a User Interaction service `creS`, another executor, in a retained
    commit strictly before `h_k`. With `resolution_authorized` at that commit it was authorized.
    It is a fact of the history: nothing says that `creS` still records it. -/
theorem observed_resolution (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre : ExecutorIdentity U} (hO : ObservesInteractions UI announce record tr t cre) {k : Nat}
    {cm : CommittedExecution E C} {Λ' : LocalView E C} {ι : E} {q : Qn} {u : Usr} {r : Ans}
    (hk : (retainedHistory cre (tr.take t))[k]? = some cm) (hf : commitFinalView cm = some Λ')
    (hr : record Λ'.data (.resolved ι q u r)) :
    ∃ creS, creS ≠ cre ∧ UI.Conforms (retainedHistory creS (tr.take t)) ∧
      ∃ (d : Nat), ∃ cd cb κ, (retainedHistory creS (tr.take t))[d]? = some cd ∧ cd.traceIndex < cm.traceIndex ∧
        UI.Resolves cd cb κ ι q u r := by
  obtain ⟨v, hl, h0⟩ := hO.initial
  obtain ⟨i, cmr, p, μ, hik, hi, -, ha, creS, hne, cw, hcw, hlt, hw, hR⟩ :=
    observed_fact_held ℓ M0 announce record UI.RecordsIn tr t cre v hrun hcan ht hl h0 hO.observed hO.distinct hO.announced
      k cm Λ' _ hk hf hr
  have hcon := hO.services creS cw hcw p μ _ ha hw
  obtain ⟨⟨v', hl', h0'⟩, hC⟩ := hcon
  have hmono : ∀ {cre' : ExecutorIdentity U} {a b : Nat} {ca cc : CommittedExecution E C}, a ≤ b →
      (retainedHistory cre' (tr.take t))[a]? = some ca → (retainedHistory cre' (tr.take t))[b]? = some cc →
      ca.traceIndex ≤ cc.traceIndex := by
    intro cre' a b ca cc hab h1 h2
    rcases Nat.lt_or_eq_of_le hab with h | h
    · exact Nat.le_of_lt (retained_trace_order hrun ht (mem_of_getElem?_some h2) (mem_of_getElem?_some h1)
        (pairwise_getElem? (retained_journal_order hrun t ht cre') h1 h2 h))
    · subst h; rw [h1] at h2; cases h2; exact Nat.le_refl _
  have hcm := hmono hik hi hk
  obtain ⟨n, hn⟩ := exists_getElem?_of_mem hcw
  -- a resolution recorded at the end of a commit at or before `cw` has its resolving commit
  have fin : ∀ (n' : Nat) c Λ, n' ≤ n → (retainedHistory creS (tr.take t))[n']? = some c → commitFinalView c = some Λ →
      UI.Records Λ.data (.resolved ι q u r) →
      ∃ (d : Nat), ∃ cd cb κ, (retainedHistory creS (tr.take t))[d]? = some cd ∧ cd.traceIndex < cm.traceIndex ∧
        UI.Resolves cd cb κ ι q u r := by
    intro n' c Λ hn' hc hfc ⟨st, cb, κ, hdec, hid, hrec, hu⟩
    have hfs : UI.tool.finalState c = some st := by simp [Tool.finalState, hfc, hdec]
    obtain ⟨d, cd, hd, hcd, hres⟩ := UserInteractionService.resolution_origin hl' h0' hC n' c st cb κ ι q u r hc hfs hid hrec hu
    have := hmono (Nat.le_trans hd hn') hcd hn
    exact ⟨d, cd, cb, κ, hcd, by omega, hres⟩
  refine ⟨creS, hne, ⟨⟨v', hl', h0'⟩, hC⟩, ?_⟩
  rcases hR with hR | ⟨Λ, hfw, hR⟩
  · rcases linked_view_data hl' hn with ⟨-, hd⟩ | ⟨n0, c, Λ, hn0, hc, hfc, hd⟩
    · rw [hd] at hR
      obtain ⟨st, cb, κ, hdec, -, hrec, -⟩ := hR
      obtain ⟨st0, hd0, he⟩ := h0'
      rw [hd0] at hdec; cases hdec
      rw [he cb κ] at hrec; cases hrec
    · rw [← hd] at hR
      exact fin n0 c Λ (by omega) hc hfc hR
  · exact fin n cw Λ (Nat.le_refl _) hn hfw hR

/-- **Observed resolutions agree.** Two resolutions of one identity, in the data of any two
    observers at any of their commits, are the same resolution: no observer records a second
    outcome, whatever it or the service removed in between. -/
theorem observed_resolutions_agree (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre cre' : ExecutorIdentity U} (hO : ObservesInteractions UI announce record tr t cre)
    (hO' : ObservesInteractions UI announce record tr t cre') {k k' : Nat}
    {cm cm' : CommittedExecution E C} {Λ Λ' : LocalView E C} {ι : E} {q q' : Qn} {u u' : Usr} {r r' : Ans}
    (hk : (retainedHistory cre (tr.take t))[k]? = some cm) (hf : commitFinalView cm = some Λ)
    (hr : record Λ.data (.resolved ι q u r))
    (hk' : (retainedHistory cre' (tr.take t))[k']? = some cm') (hf' : commitFinalView cm' = some Λ')
    (hr' : record Λ'.data (.resolved ι q' u' r')) : q' = q ∧ u' = u ∧ r' = r := by
  obtain ⟨creS, -, hC, d, cd, cb, κ, hd, -, hres⟩ := observed_resolution hrun hcan ht hO hk hf hr
  obtain ⟨creS', -, hC', d', cd', cb', κ', hd', -, hres'⟩ := observed_resolution hrun hcan ht hO' hk' hf' hr'
  obtain ⟨rfl, -, -⟩ := identity_unique hrun hcan ht hC' hC hd' hd hres'.2.1 hres.2.1
  obtain ⟨⟨v, hl, h0⟩, hcon⟩ := hC
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := (interaction_correctness ℓ M0 UI tr t _ v hrun hcan ht hl h0 hcon d cd cb κ ι q u r hd
    hres).2.2 d' cd' cb' κ' ι q' u' r' hd' hres' (.inl rfl)
  exact ⟨h1, h2, h3⟩

/-- **External visibility of an observed resolution.** If the question lets `w` observe it, the
    resolution was visible to `w` in the service's own committed data (the User Interaction contract
    `Visible`) at the end of the commit that made it. So an observer that shows its record only to
    principals the question admits shows nothing the service would not have shown them. -/
theorem observed_visible (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre : ExecutorIdentity U} (hO : ObservesInteractions UI announce record tr t cre) {k : Nat}
    {cm : CommittedExecution E C} {Λ' : LocalView E C} {ι : E} {q : Qn} {u w : Usr} {r : Ans}
    (hk : (retainedHistory cre (tr.take t))[k]? = some cm) (hf : commitFinalView cm = some Λ')
    (hr : record Λ'.data (.resolved ι q u r)) (hw : UI.mayObserve q w) :
    ∃ creS, creS ≠ cre ∧ ∃ cd ∈ retainedHistory creS (tr.take t), cd.traceIndex < cm.traceIndex ∧
      ∃ Λd, commitFinalView cd = some Λd ∧ UI.Visible w Λd.data (.resolved ι q u r) := by
  obtain ⟨creS, hne, -, d, cd, cb, κ, hd, hlt, ⟨-, st, -, hfs, hrec, -⟩, ⟨st1, hf1, -, hid⟩, st2, hf2, hu⟩ :=
    observed_resolution hrun hcan ht hO hk hf hr
  rw [hfs] at hf1 hf2; cases hf1; cases hf2
  cases hfv : commitFinalView cd with
  | none => simp [Tool.finalState, hfv] at hfs
  | some Λd =>
    have hdec : UI.tool.decode Λd.data = some st := by simpa [Tool.finalState, hfv] using hfs
    exact ⟨creS, hne, cd, mem_of_getElem?_some hd, hlt, Λd, hfv, ⟨st, cb, κ, hdec, hid, hrec, hu⟩, hw⟩

end Run

end Entelia.SEL
