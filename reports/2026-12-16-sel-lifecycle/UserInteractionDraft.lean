import Entelia.SEL
set_option linter.unusedSectionVars false
namespace Entelia.SEL.Draft
open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core Entelia.SEL

section Defs
variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]
local notation "C" => MessageMultiset Msg

/-- SEL10 with the status read from the Tool record: the only new data of a call are its identity
    and, once answered, its responder. -/
structure Service (E Msg S Key Qn Usr Ans Inp K Cl Q : Type) where
  tool : Tool E Msg S Key (UserInteraction.Ask Qn Usr) Ans
  identity : S → Endpoint E → Key → Option E
  responder : S → Endpoint E → Key → Option Usr
  evidence : S → E → Option Inp
  responseOf : Inp → Option (E × Ans)
  authorization : ExternalAuthorization K Usr Cl Q
  cred : Inp → K
  respond : E → Q
  delegationEnd : MessageMultiset Msg → Endpoint E → Prop
  response : Msg → Option (E × Usr × Ans)

def Allocates (cm : CommittedExecution E C) (ι : E) : Prop :=
  ∃ (j : Nat), (∃ p σ, cm.steps[j]? = some (LocalStep.duplicate p ι σ)) ∨ ∃ v σ, cm.steps[j]? = some (LocalStep.spawn v ι σ)

namespace Service
variable {S Key Qn Usr Ans Inp K Cl Q : Type} (UI : Service E Msg S Key Qn Usr Ans Inp K Cl Q)

def IdentityAllocated (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' → ∀ cb κ q,
    st.record cb κ = none → st'.record cb κ = some (.intent q) →
      ∃ ι, UI.identity st'.state cb κ = some ι ∧ Allocates cm ι

def IdentityInjective (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st', UI.tool.finalState cm = some st' → ∀ cb κ cb' κ' ι,
    st'.record cb κ ≠ none → st'.record cb' κ' ≠ none →
    UI.identity st'.state cb κ = some ι → UI.identity st'.state cb' κ' = some ι → cb = cb' ∧ κ = κ'

/-- While a call's entry is recorded its identity does not change; while its result is, neither
    does its responder. How long the entry is recorded is T0's. -/
def KeptWithEntry (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' → ∀ cb κ,
    (st.record cb κ ≠ none → st'.record cb κ ≠ none → UI.identity st'.state cb κ = UI.identity st.state cb κ) ∧
    ∀ q r, st.record cb κ = some (.done q r) → st'.record cb κ ≠ none →
      UI.responder st'.state cb κ = UI.responder st.state cb κ

def ResponseAdmitted (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ st st', UI.tool.viewState cm = some st → UI.tool.finalState cm = some st' → ∀ cb κ q r,
    st'.record cb κ = some (.done q r) → (∀ q' r', st.record cb κ ≠ some (.done q' r')) →
      ∃ ι u, UI.identity st.state cb κ = some ι ∧ UI.responder st'.state cb κ = some u ∧ u ∈ q.responders ∧
        ((∃ m c, UI.evidence st'.state ι = some m ∧ UI.responseOf m = some (ι, r) ∧
            UI.authorization.auth (UI.cred m) = some (u, c) ∧ UI.authorization.allow u c (UI.respond ι)) ∨
          ∃ p μ, UI.delegationEnd cm.view.data p ∧ ReadsMessage cm p μ ∧ UI.response μ = some (ι, u, r))

structure Contract (h : List (CommittedExecution E C)) : Prop where
  tool : UI.tool.Contract h
  class_ : UI.tool.effectClass = .nonRepeatable
  allocated : UI.IdentityAllocated h
  injective : UI.IdentityInjective h
  kept : UI.KeptWithEntry h
  admitted : UI.ResponseAdmitted h
end Service

/-! Every history that satisfied the old contract satisfies the new one. -/
variable {S Key Qn Usr Ans Inp K Cl Q : Type}

def ofOld (UI : UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q) : Service E Msg S Key Qn Usr Ans Inp K Cl Q where
  tool := UI.tool
  identity := UI.identity
  responder s cb κ := (UI.identity s cb κ).bind fun ι => (UI.status s ι).bind fun
    | .resolved u _ => some u
    | .pending => none
  evidence := UI.evidence
  responseOf := UI.responseOf
  authorization := UI.authorization
  cred := UI.cred
  respond := UI.respond
  delegationEnd := UI.delegationEnd
  response := UI.response

variable {UI : UserInteractionService E Msg S Key Qn Usr Ans Inp K Cl Q}
variable {v : MessageMultiset Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}

/-- Under the old contract every recorded call has an identity, at every view. -/
theorem old_identity_final (hc : UI.Contract h) (hcl : UI.tool.effectClass = .nonRepeatable)
    {cm : CommittedExecution E (MessageMultiset Msg)} (hm : cm ∈ h) {st st' : Tool.State S E Key (UserInteraction.Ask Qn Usr) Ans}
    (hv : UI.tool.viewState cm = some st) (hf : UI.tool.finalState cm = some st')
    (ih : ∀ cb κ, st.record cb κ ≠ none → ∃ ι, UI.identity st.state cb κ = some ι) :
    ∀ cb κ, st'.record cb κ ≠ none → ∃ ι, UI.identity st'.state cb κ = some ι := by
  intro cb κ hne
  cases h0 : st.record cb κ with
  | some e => obtain ⟨ι, hι⟩ := ih cb κ (by rw [h0]; simp); exact ⟨ι, hc.kept cm hm st st' hv hf cb κ ι hι⟩
  | none =>
    cases h1 : st'.record cb κ with
    | none => exact absurd h1 hne
    | some e =>
      cases e with
      | intent q => obtain ⟨ι, hι, -⟩ := hc.allocated cm hm st st' hv hf cb κ q h0 h1; exact ⟨ι, hι⟩
      | done q r =>
        have := (hc.tool.introduced cm hm st st' hv hf cb κ q r h1 (by intro _ _ hh; rw [h0] at hh; cases hh)).2 hcl
        rw [h0] at this; cases this

theorem old_identity_view (hl : Linked (some v) h) (h0 : ∃ st0, UI.tool.decode v = some st0 ∧ Tool.RecordEmpty st0)
    (hc : UI.Contract h) (hcl : UI.tool.effectClass = .nonRepeatable) :
    ∀ (k : Nat) cm st, h[k]? = some cm → UI.tool.viewState cm = some st →
      ∀ cb κ, st.record cb κ ≠ none → ∃ ι, UI.identity st.state cb κ = some ι := by
  intro k
  induction k with
  | zero =>
    intro cm st hk hv cb κ hne
    obtain ⟨st0, hd, he⟩ := h0
    rw [UI.tool.viewState_zero hl hk, hd] at hv; cases hv
    exact absurd (he cb κ) hne
  | succ k ih =>
    intro cm st hk hv
    obtain ⟨cp, hp⟩ := getElem?_of_le hk (Nat.le_succ k)
    obtain ⟨stp, hvp⟩ := (hc.tool.decode cp (mem_of_getElem?_some hp)).1
    have hfp : UI.tool.finalState cp = some st := by rw [UI.tool.finalState_eq_viewState hl hp hk]; exact hv
    exact old_identity_final hc hcl (mem_of_getElem?_some hp) hvp hfp (ih cp stp hp hvp)

theorem contract_of_old (hl : Linked (some v) h) (h0 : ∃ st0, UI.tool.decode v = some st0 ∧ Tool.RecordEmpty st0)
    (hcl : UI.tool.effectClass = .nonRepeatable) (hc : UI.Contract h) : (ofOld UI).Contract h where
  tool := hc.tool
  class_ := hcl
  allocated := by
    intro cm hm st st' hv hf cb κ q hn hi
    obtain ⟨ι, hι, -, -, hal⟩ := hc.allocated cm hm st st' hv hf cb κ q hn hi
    exact ⟨ι, hι, hal⟩
  injective := fun cm hm st' hf cb κ cb' κ' ι _ _ h1 h2 => hc.injective cm hm st' hf cb κ cb' κ' ι h1 h2
  kept := by
    intro cm hm st st' hv hf cb κ
    obtain ⟨k, hk⟩ := exists_getElem?_of_mem hm
    have hid := old_identity_view hl h0 hc hcl k cm st hk hv
    refine ⟨fun hne _ => ?_, fun q r hd _ => ?_⟩
    · obtain ⟨ι, hι⟩ := hid cb κ hne
      exact (hc.kept cm hm st st' hv hf cb κ ι hι).trans hι.symm
    · obtain ⟨ι, hι⟩ := hid cb κ (by rw [hd]; simp)
      have hι' := hc.kept cm hm st st' hv hf cb κ ι hι
      show (UI.identity st'.state cb κ).bind _ = (UI.identity st.state cb κ).bind _
      rw [hι, hι']
      simp only [Option.bind_some]
      obtain ⟨h1, -⟩ := hc.admitted cm hm st st' hv hf ι
      obtain ⟨h2, h3⟩ := hc.status cm hm st st' hv hf ι
      cases hs : UI.status st.state ι with
      | none =>
        cases hs' : UI.status st'.state ι with
        | none => rfl
        | some s' => obtain ⟨rfl, -⟩ := h2 s' hs hs'; rfl
      | some s =>
        cases s with
        | resolved u r' => rw [h1 u r' hs]
        | pending =>
          cases hs' : UI.status st'.state ι with
          | none => rfl
          | some s' =>
            cases s' with
            | pending => rfl
            | resolved u r' =>
              obtain ⟨cb', κ', q', hi', hrec, hdone, -⟩ := h3 u r' hs hs'
              have hin := hc.injective cm hm st' hf cb κ cb' κ' ι hι' (hc.kept cm hm st st' hv hf cb' κ' ι hi')
              obtain ⟨rfl, rfl⟩ := hin
              rw [hd] at hrec; cases hrec
  admitted := by
    intro cm hm st st' hv hf cb κ q r hd hnd
    obtain ⟨ι, u, hi, hp, hres, hu⟩ := hc.result cm hm st st' hv hf cb κ q r hd hnd
    refine ⟨ι, u, hi, ?_, hu, (hc.admitted cm hm st st' hv hf ι).2 u r hp hres⟩
    show (UI.identity st'.state cb κ).bind _ = _
    rw [hc.kept cm hm st st' hv hf cb κ ι hi]
    simp [hres]

/-! Where a recorded identity comes from. -/
namespace Service
variable {U : Service E Msg S Key Qn Usr Ans Inp K Cl Q}

/-- Commit `k` ends with the call `(c̄, κ)` recorded under the identity `ι`. -/
def RecordedAs (U : Service E Msg S Key Qn Usr Ans Inp K Cl Q) (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key) (ι : E) : Prop :=
  ∃ st', U.tool.finalState cm = some st' ∧ st'.record cb κ ≠ none ∧ U.identity st'.state cb κ = some ι

theorem identity_origin (hl : Linked (some v) h) (h0 : ∃ st0, U.tool.decode v = some st0 ∧ Tool.RecordEmpty st0)
    (hc : U.Contract h) : ∀ (k : Nat) cm cb κ ι, h[k]? = some cm → U.RecordedAs cm cb κ ι →
      ∃ (i : Nat), ∃ ci q, i ≤ k ∧ h[i]? = some ci ∧ U.tool.IntroducesEntry ci cb κ (.intent q) ∧
        U.RecordedAs ci cb κ ι ∧ Allocates ci ι := by
  intro k
  induction k with
  | zero =>
    intro cm cb κ ι hk hr
    obtain ⟨st', hf, hne, hid⟩ := hr
    obtain ⟨st0, hd, he⟩ := h0
    have hv : U.tool.viewState cm = some st0 := by rw [U.tool.viewState_zero hl hk, hd]
    have hm := mem_of_getElem?_some hk
    cases h1 : st'.record cb κ with
    | none => exact absurd h1 hne
    | some e =>
      cases e with
      | done q r =>
        have := (hc.tool.introduced cm hm st0 st' hv hf cb κ q r h1 (by intro _ _ hh; rw [he cb κ] at hh; cases hh)).2 hc.class_
        rw [he cb κ] at this; cases this
      | intent q =>
        obtain ⟨ι', hι', hal⟩ := hc.allocated cm hm st0 st' hv hf cb κ q (he cb κ) h1
        rw [hid] at hι'; cases hι'
        exact ⟨0, cm, q, Nat.le_refl _, hk, ⟨st0, st', hv, hf, he cb κ, h1⟩, ⟨st', hf, hne, hid⟩, hal⟩
  | succ k ih =>
    intro cm cb κ ι hk hr
    obtain ⟨st', hf, hne, hid⟩ := hr
    have hm := mem_of_getElem?_some hk
    obtain ⟨cp, hp⟩ := getElem?_of_le hk (Nat.le_succ k)
    obtain ⟨st, hv, hfp⟩ := Tool.viewState_next hl hc.tool hp hk
    cases h0' : st.record cb κ with
    | some e =>
      have hid' := ((hc.kept cm hm st st' hv hf cb κ).1 (by rw [h0']; simp) hne).symm.trans hid
      obtain ⟨i, ci, q, hi, hrest⟩ := ih cp cb κ ι hp ⟨st, hfp, by rw [h0']; simp, hid'⟩
      exact ⟨i, ci, q, Nat.le_succ_of_le hi, hrest⟩
    | none =>
      cases h1 : st'.record cb κ with
      | none => exact absurd h1 hne
      | some e =>
        cases e with
        | done q r =>
          have := (hc.tool.introduced cm hm st st' hv hf cb κ q r h1 (by intro _ _ hh; rw [h0'] at hh; cases hh)).2 hc.class_
          rw [h0'] at this; cases this
        | intent q =>
          obtain ⟨ι', hι', hal⟩ := hc.allocated cm hm st st' hv hf cb κ q h0' h1
          rw [hid] at hι'; cases hι'
          exact ⟨k + 1, cm, q, Nat.le_refl _, hk, ⟨st, st', hv, hf, h0', h1⟩, ⟨st', hf, hne, hid⟩, hal⟩
end Service
end Defs

section Run
variable {W X Un E0 Msg : Type} [DecidableEq Un] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]
local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg
variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 Un (ChannelName E0 X) (MessageMultiset Msg)}
variable {tr : List (TraceStep W X Un (ChannelName E0 X) (MessageMultiset Msg))}
variable {S Key Qn Usr Ans Inp K Cl Q : Type} {U : Service (ChannelName E0 X) Msg S Key Qn Usr Ans Inp K Cl Q}

theorem allocates_same (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} {cre cre' : ExecutorIdentity Un}
    {c c' : CommittedExecution E C} (hc : c ∈ retainedHistory cre (tr.take t)) (hc' : c' ∈ retainedHistory cre' (tr.take t))
    {ι : E} (ha : Allocates c ι) (ha' : Allocates c' ι) : c.traceIndex = c'.traceIndex := by
  have get : ∀ {d : CommittedExecution E C}, Allocates d ι → ∃ (i : Nat), ∃ sl, d.steps[i]? = some sl ∧ localAllocatedName sl = some ι := by
    rintro d ⟨j, ⟨p, σ, hs⟩ | ⟨w, σ, hs⟩⟩ <;> exact ⟨j, _, hs, rfl⟩
  obtain ⟨i, sl, hi, he⟩ := get ha
  obtain ⟨i', sl', hi', he'⟩ := get ha'
  obtain ⟨⟨st, w, x, n, r, hst, hl, -, -⟩, -⟩ := retained_commitsAt t hc
  obtain ⟨⟨st', w', x', n', r', hst', hl', -, -⟩, -⟩ := retained_commitsAt t hc'
  rcases Nat.lt_trichotomy c.traceIndex c'.traceIndex with hlt | heq | hgt
  · exact (alloc_once hrun hcan hlt hst hl hi he hst' hl' hi' he').elim
  · exact heq
  · exact (alloc_once hrun hcan hgt hst' hl' hi' he' hst hl hi he).elim

/-- **An identity belongs to one call, for the whole retained history**, also after its entry was
    removed: two calls ever recorded under `ι` are the same call. -/
theorem identity_unique (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre : ExecutorIdentity Un} {v : C} (hl : Linked (some v) (retainedHistory cre (tr.take t)))
    (h0 : ∃ st0, U.tool.decode v = some st0 ∧ Tool.RecordEmpty st0) (hc : U.Contract (retainedHistory cre (tr.take t)))
    {i j : Nat} {ci cj : CommittedExecution E C} (hi : (retainedHistory cre (tr.take t))[i]? = some ci)
    (hj : (retainedHistory cre (tr.take t))[j]? = some cj) {cb cb' : Endpoint E} {κ κ' : Key} {ι : E}
    (h1 : U.RecordedAs ci cb κ ι) (h2 : U.RecordedAs cj cb' κ' ι) : cb = cb' ∧ κ = κ' := by
  obtain ⟨a, ca, qa, -, ha, -, hra, hala⟩ := Service.identity_origin hl h0 hc i ci cb κ ι hi h1
  obtain ⟨b, cb0, qb, -, hb, -, hrb, halb⟩ := Service.identity_origin hl h0 hc j cj cb' κ' ι hj h2
  have hma := mem_of_getElem?_some ha
  have hmb := mem_of_getElem?_some hb
  have hti := allocates_same hrun hcan hma hmb hala halb
  have hab : a = b := by
    have hord := retained_journal_order hrun t ht cre
    obtain ⟨hpa, -, -⟩ := retained_prefix hrun cre t ht ca hma
    obtain ⟨hpb, -, -⟩ := retained_prefix hrun cre t ht cb0 hmb
    rcases Nat.lt_trichotomy a b with h | h | h
    · have := pairwise_getElem? hord ha hb h; rw [hpa, hpb, hti] at this; exact absurd this (Nat.lt_irrefl _)
    · exact h
    · have := pairwise_getElem? hord hb ha h; rw [hpa, hpb, hti] at this; exact absurd this (Nat.lt_irrefl _)
  subst hab
  rw [ha] at hb; cases hb
  obtain ⟨st1, hf1, hn1, hid1⟩ := hra
  obtain ⟨st2, hf2, hn2, hid2⟩ := hrb
  rw [hf1] at hf2; cases hf2
  exact hc.injective ca hma st1 hf1 cb κ cb' κ' ι hn1 hn2 hid1 hid2

/-- Commit `cm` resolves `ι` for `(c̄, κ)` with `(u, r)`. -/
def Resolves (U : Service E Msg S Key Qn Usr Ans Inp K Cl Q) (cm : CommittedExecution E C) (cb : Endpoint E) (κ : Key)
    (ι : E) (q : UserInteraction.Ask Qn Usr) (u : Usr) (r : Ans) : Prop :=
  U.tool.IntroducesResult cm cb κ q r ∧ U.RecordedAs cm cb κ ι ∧
    ∃ st', U.tool.finalState cm = some st' ∧ U.responder st'.state cb κ = some u

/-- **SEL-18 (a), (c)**, over the whole retained history and with no "while recorded": a
    resolution of `ι` is of a question that an earlier commit asked under `ι`, its responder is
    allowed, and `ι` is resolved at most once, for one call, whether or not its entry is still
    recorded. -/
theorem response_correctness (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {cre : ExecutorIdentity Un} {v : C} (hl : Linked (some v) (retainedHistory cre (tr.take t)))
    (h0 : ∃ st0, U.tool.decode v = some st0 ∧ Tool.RecordEmpty st0) (hc : U.Contract (retainedHistory cre (tr.take t)))
    {d : Nat} {cd : CommittedExecution E C} (hd : (retainedHistory cre (tr.take t))[d]? = some cd) {cb : Endpoint E} {κ : Key}
    {ι : E} {q : UserInteraction.Ask Qn Usr} {u : Usr} {r : Ans} (hr : Resolves U cd cb κ ι q u r) :
    (∃ (i : Nat), ∃ ci, i < d ∧ (retainedHistory cre (tr.take t))[i]? = some ci ∧
      U.tool.IntroducesEntry ci cb κ (.intent q) ∧ U.RecordedAs ci cb κ ι ∧ Allocates ci ι) ∧
    u ∈ q.responders ∧
    ∀ (d' : Nat) cd' cb' κ' q' u' r', (retainedHistory cre (tr.take t))[d']? = some cd' →
      Resolves U cd' cb' κ' ι q' u' r' → d' = d ∧ cb' = cb ∧ κ' = κ ∧ q' = q ∧ u' = u ∧ r' = r := by
  have hSEL3 := tool_record_correctness U.tool v _ hl h0 hc.tool
  obtain ⟨hint, hrec, st', hf, hu⟩ := hr
  have hint0 := hint
  obtain ⟨st, stf, hv, hf', hdone, hnd⟩ := hint
  rw [hf] at hf'; cases hf'
  have hmd := mem_of_getElem?_some hd
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, ci, hlt, hi, hin⟩ := (hSEL3 cb κ).2.2.2.2.1 hc.class_ d cd q r hd hint0
    obtain ⟨a, ca, qa, -, ha, hina, hra, hala⟩ := Service.identity_origin hl h0 hc d cd cb κ ι hd hrec
    have := (hSEL3 cb κ).1 i a ci ca _ _ hi ha hin hina
    subst this
    rw [hi] at ha; cases ha
    exact ⟨i, ci, hlt, hi, hin, hra, hala⟩
  · obtain ⟨_, u', -, hu', hmem, -⟩ := hc.admitted cd hmd st st' hv hf cb κ q r hdone hnd
    rw [hu] at hu'; cases hu'
    exact hmem
  · intro d' cd' cb' κ' q' u' r' hd' ⟨hint', hrec', st2, hf2, hu2⟩
    obtain ⟨rfl, rfl⟩ := identity_unique hrun hcan ht hl h0 hc hd' hd hrec' hrec
    have := (hSEL3 cb' κ').2.1 d' d cd' cd _ _ _ _ hd' hd hint' hint0
    subst this
    rw [hd] at hd'; cases hd'
    rw [hf] at hf2; cases hf2
    obtain ⟨_, st3, _, hf3, hdone3, _⟩ := hint'
    rw [hf] at hf3; cases hf3
    rw [hdone] at hdone3; cases hdone3
    rw [hu] at hu2; cases hu2
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! Observation through another executor: no new model notion, the message provenance (G5). -/

/-- Every message of the class `announce` is written in a commit where what it says holds. -/
def Announced {F : Type} (announce : Msg → Option F) (Holds : CommittedExecution E C → F → Prop) (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ p μ f, announce μ = some f → WritesMessage cm p μ → Holds cm f

/-- A fact new in an executor's data is read in that commit. -/
def Observed {F : Type} (announce : Msg → Option F) (record : C → F → Prop) (h : List (CommittedExecution E C)) : Prop :=
  ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' → ∀ f, record Λ'.data f → ¬ record cm.view.data f →
    ∃ p μ, ReadsMessage cm p μ ∧ announce μ = some f

theorem observed_fact_held {F : Type} {announce : Msg → Option F} {record : C → F → Prop}
    {Holds : ExecutorIdentity Un → CommittedExecution E C → F → Prop} (hdec : ∀ d f, record d f ∨ ¬ record d f)
    (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length) {cre : ExecutorIdentity Un} {v : C}
    (hl : Linked (some v) (retainedHistory cre (tr.take t))) (h0 : ∀ f, ¬ record v f)
    (hobs : Observed announce record (retainedHistory cre (tr.take t)))
    (hself : ∀ cm ∈ retainedHistory cre (tr.take t), ∀ p μ f, announce μ = some f → ¬ WritesMessage cm p μ)
    (hann : ∀ creW, Announced announce (Holds creW) (retainedHistory creW (tr.take t))) :
    ∀ (k : Nat) cm Λ' f, (retainedHistory cre (tr.take t))[k]? = some cm → commitFinalView cm = some Λ' → record Λ'.data f →
      ∃ creW, creW ≠ cre ∧ ∃ cw ∈ retainedHistory creW (tr.take t), cw.traceIndex < cm.traceIndex ∧ Holds creW cw f := by
  have step : ∀ cm ∈ retainedHistory cre (tr.take t), ∀ Λ' f, commitFinalView cm = some Λ' → record Λ'.data f →
      ¬ record cm.view.data f → ∃ creW, creW ≠ cre ∧ ∃ cw ∈ retainedHistory creW (tr.take t), cw.traceIndex < cm.traceIndex ∧ Holds creW cw f := by
    intro cm hm Λ' f hf hr hn
    obtain ⟨p, μ, ⟨i, a, b, hi, hμ⟩, ha⟩ := hobs cm hm Λ' hf f hr hn
    obtain ⟨creW, cw, hcw, hne, hlt, hw⟩ := read_written_earlier hrun hcan ht hm hi hμ (fun c' hc' => hself c' hc' _ μ f ha)
    exact ⟨creW, hne, cw, hcw, hlt, hann creW cw hcw _ μ f ha hw⟩
  intro k
  induction k with
  | zero =>
    intro cm Λ' f hk hf hr
    refine step cm (mem_of_getElem?_some hk) Λ' f hf hr ?_
    rcases linked_view_data hl hk with ⟨-, hd⟩ | ⟨_, _, _, h00, _⟩
    · rw [hd]; exact h0 f
    · cases h00
  | succ k ih =>
    intro cm Λ' f hk hf hr
    rcases hdec cm.view.data f with hy | hn
    · rcases linked_view_data hl hk with ⟨h00, -⟩ | ⟨k0, c, Λ, hk0, hc, hfc, hd⟩
      · cases h00
      · cases hk0
        rw [← hd] at hy
        obtain ⟨creW, hne, cw, hcw, hlt, hh⟩ := ih c Λ f hc hfc hy
        have hp := pairwise_getElem? (retained_journal_order hrun t ht cre) hc hk (Nat.lt_succ_self k)
        have := retained_trace_order hrun ht (mem_of_getElem?_some hk) (mem_of_getElem?_some hc) hp
        exact ⟨creW, hne, cw, hcw, Nat.lt_trans hlt this, hh⟩
    · exact step cm (mem_of_getElem?_some hk) Λ' f hf hr hn
end Run

#print axioms contract_of_old
#print axioms identity_unique
#print axioms response_correctness
#print axioms observed_fact_held
end Entelia.SEL.Draft
