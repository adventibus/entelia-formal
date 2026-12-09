/-
  Entelia-SEL — Proofs: SEL-3, the Tool record (`spec/sel.md` SEL12)

  `tool_record_correctness : ToolRecordCorrectness T`, the approved proposition, unchanged.

  The history is linked from creation data with an empty record (`Linked`), so commit `k + 1`
  starts from the state commit `k` ended with (`finalState_eq_viewState`) and commit `0` from
  the empty record. T0 (`RecordMonotone`) then gives the forward facts (an entry, once there,
  stays; a `done` entry stays unchanged; an `intent(q)` stays unless a result is introduced),
  and backward induction gives the introducing commits (`result_introduced_before`,
  `intent_introduced_before`). T1 grounds replies in a recorded result, and T2 gives the
  intent before a non-repeatable result. Canonical names are not used.
-/

import Entelia.SEL.Statements

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-! ## List positions -/

theorem lt_of_getElem?_some {α : Type} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  rcases Nat.lt_or_ge k l.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h; cases h

theorem getElem?_of_le {α : Type} {l : List α} {i j : Nat} {a : α} (h : l[j]? = some a) (hij : i ≤ j) :
    ∃ b, l[i]? = some b :=
  ⟨l[i]'(by have := lt_of_getElem?_some h; omega), List.getElem?_eq_getElem _⟩

theorem mem_of_getElem?_some {α : Type} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) : a ∈ l := by
  have hk := lt_of_getElem?_some h
  rw [List.getElem?_eq_getElem hk] at h
  cases h
  exact List.getElem_mem hk

namespace Tool

variable {S Key Req Res : Type} (T : Tool E Msg S Key Req Res)

/-! ## Linked states -/

/-- In a linked history, commit `k + 1` starts from the Tool state commit `k` ended with. -/
theorem finalState_eq_viewState {d : Option C} {h : List (CommittedExecution E C)} (hl : Linked d h)
    {k : Nat} {c c' : CommittedExecution E C} (hk : h[k]? = some c) (hk' : h[k + 1]? = some c') :
    T.finalState c = T.viewState c' := by
  have hlk := (linked_getElem hl).2 k c c' hk hk'
  unfold finalState viewState
  cases hf : commitFinalView c with
  | none => rw [hf] at hlk; cases hlk
  | some Λ =>
    rw [hf] at hlk
    simp only [Option.map_some, Option.some.injEq] at hlk
    simp [hlk]

/-- In a history linked from `v`, the first commit starts from the state of `v`. -/
theorem viewState_zero {v : C} {h : List (CommittedExecution E C)} (hl : Linked (some v) h)
    {c : CommittedExecution E C} (hc : h[0]? = some c) : T.viewState c = T.decode v := by
  have := (linked_getElem hl).1 c hc
  cases this
  rfl

variable {T}
variable {v : MessageMultiset Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}

/-- Under T0, the view of the commit after `k` starts from a state with what `k` ended with. -/
theorem viewState_next (hl : Linked (some v) h) (hc : T.Contract h) {k : Nat} {c c' : CommittedExecution E C}
    (hk : h[k]? = some c) (hk' : h[k + 1]? = some c') :
    ∃ st, T.viewState c' = some st ∧ T.finalState c = some st := by
  obtain ⟨st, hst⟩ := (hc.decode c' (mem_of_getElem?_some hk')).1
  exact ⟨st, hst, by rw [T.finalState_eq_viewState hl hk hk']; exact hst⟩

/-! ## Forward: entries stay -/

/-- A `done(q, r)` entry at the end of commit `i` is at the end of every later commit. -/
theorem done_forward (hl : Linked (some v) h) (hc : T.Contract h) {cb : Endpoint E} {κ : Key} {q : Req} {r : Res}
    {i : Nat} {ci : CommittedExecution E C} {sti : State S E Key Req Res}
    (hi : h[i]? = some ci) (hfi : T.finalState ci = some sti) (hri : sti.record cb κ = some (.done q r)) :
    ∀ (n : Nat) cj stj, h[i + n]? = some cj → T.finalState cj = some stj → stj.record cb κ = some (.done q r) := by
  intro n
  induction n with
  | zero =>
    intro cj stj hj hfj
    rw [Nat.add_zero, hi] at hj; cases hj
    rw [hfi] at hfj; cases hfj
    exact hri
  | succ n ih =>
    intro cj stj hj hfj
    have hj' : h[i + n + 1]? = some cj := hj
    obtain ⟨cp, hp⟩ := getElem?_of_le hj' (Nat.le_succ (i + n))
    obtain ⟨stv, hv, hfp⟩ := viewState_next hl hc hp hj'
    exact (hc.monotone (i + n + 1) cj stv stj hj' hv hfj cb κ).1 q r (ih cp stv hp hfp)

/-- An entry at the end of commit `i` is (some entry) at the end of every later commit. -/
theorem entry_forward (hl : Linked (some v) h) (hc : T.Contract h) {cb : Endpoint E} {κ : Key}
    {i : Nat} {ci : CommittedExecution E C} {sti : State S E Key Req Res} {e : Entry Req Res}
    (hi : h[i]? = some ci) (hfi : T.finalState ci = some sti) (hri : sti.record cb κ = some e) :
    ∀ (n : Nat) cj stj, h[i + n]? = some cj → T.finalState cj = some stj → ∃ e', stj.record cb κ = some e' := by
  intro n
  induction n with
  | zero =>
    intro cj stj hj hfj
    rw [Nat.add_zero, hi] at hj; cases hj
    rw [hfi] at hfj; cases hfj
    exact ⟨e, hri⟩
  | succ n ih =>
    intro cj stj hj hfj
    have hj' : h[i + n + 1]? = some cj := hj
    obtain ⟨cp, hp⟩ := getElem?_of_le hj' (Nat.le_succ (i + n))
    obtain ⟨stv, hv, hfp⟩ := viewState_next hl hc hp hj'
    obtain ⟨e', he'⟩ := ih cp stv hp hfp
    have hm := hc.monotone (i + n + 1) cj stv stj hj' hv hfj cb κ
    cases e' with
    | intent q =>
      rcases hm.2.1 q he' with h1 | ⟨r, h1⟩
      · exact ⟨_, h1⟩
      · exact ⟨_, h1⟩
    | done q r => exact ⟨_, hm.1 q r he'⟩

/-- An `intent(q)` at the end of commit `i` stays at the end of every later commit when no
    commit introduces a result for `(c̄, κ)`. -/
theorem intent_forward (hl : Linked (some v) h) (hc : T.Contract h) {cb : Endpoint E} {κ : Key} {q : Req}
    (hno : ∀ (i : Nat), ∀ cmi q' r, h[i]? = some cmi → ¬ T.IntroducesResult cmi cb κ q' r)
    {i : Nat} {ci : CommittedExecution E C} {sti : State S E Key Req Res}
    (hi : h[i]? = some ci) (hfi : T.finalState ci = some sti) (hri : sti.record cb κ = some (.intent q)) :
    ∀ (n : Nat) cj stj, h[i + n]? = some cj → T.finalState cj = some stj → stj.record cb κ = some (.intent q) := by
  intro n
  induction n with
  | zero =>
    intro cj stj hj hfj
    rw [Nat.add_zero, hi] at hj; cases hj
    rw [hfi] at hfj; cases hfj
    exact hri
  | succ n ih =>
    intro cj stj hj hfj
    have hj' : h[i + n + 1]? = some cj := hj
    obtain ⟨cp, hp⟩ := getElem?_of_le hj' (Nat.le_succ (i + n))
    obtain ⟨stv, hv, hfp⟩ := viewState_next hl hc hp hj'
    have hrv := ih cp stv hp hfp
    rcases (hc.monotone (i + n + 1) cj stv stj hj' hv hfj cb κ).2.1 q hrv with h1 | ⟨r, h1⟩
    · exact h1
    · exact absurd ⟨stv, stj, hv, hfj, h1, fun q' r' h2 => by rw [hrv] at h2; cases h2⟩ (hno _ cj q r hj')

/-! ## Backward: introducing commits -/

/-- A `done(q, r)` at the end of commit `m` was introduced by a commit at or before `m`. -/
theorem result_introduced_before (hl : Linked (some v) h) (hc : T.Contract h)
    (h0 : ∃ st0, T.decode v = some st0 ∧ RecordEmpty st0) {cb : Endpoint E} {κ : Key} {q : Req} {r : Res} :
    ∀ (m : Nat) cm st', h[m]? = some cm → T.finalState cm = some st' → st'.record cb κ = some (.done q r) →
      ∃ (d : Nat), ∃ cmd, d ≤ m ∧ h[d]? = some cmd ∧ T.IntroducesResult cmd cb κ q r := by
  intro m
  induction m with
  | zero =>
    intro cm st' hm hf hr
    obtain ⟨stv, hv⟩ := (hc.decode cm (mem_of_getElem?_some hm)).1
    refine ⟨0, cm, Nat.le_refl 0, hm, stv, st', hv, hf, hr, fun q' r' h2 => ?_⟩
    obtain ⟨st0, hd0, he0⟩ := h0
    rw [T.viewState_zero hl hm, hd0] at hv; cases hv
    rw [he0 cb κ] at h2; cases h2
  | succ m ih =>
    intro cm st' hm hf hr
    obtain ⟨stv, hv⟩ := (hc.decode cm (mem_of_getElem?_some hm)).1
    cases hqr : stv.record cb κ with
    | none => exact ⟨m + 1, cm, Nat.le_refl _, hm, stv, st', hv, hf, hr, fun q' r' h2 => by rw [hqr] at h2; cases h2⟩
    | some e =>
      cases e with
      | intent q' =>
        exact ⟨m + 1, cm, Nat.le_refl _, hm, stv, st', hv, hf, hr, fun q'' r'' h2 => by rw [hqr] at h2; cases h2⟩
      | done q' r' =>
        have hkeep := (hc.monotone (m + 1) cm stv st' hm hv hf cb κ).1 q' r' hqr
        rw [hr] at hkeep; cases hkeep
        obtain ⟨cp, hp⟩ := getElem?_of_le hm (Nat.le_succ m)
        have hfp : T.finalState cp = some stv := by rw [T.finalState_eq_viewState hl hp hm]; exact hv
        obtain ⟨d, cmd, hdm, hd', hint⟩ := ih cp stv hp hfp hqr
        exact ⟨d, cmd, Nat.le_succ_of_le hdm, hd', hint⟩

/-- An `intent(q)` at the end of commit `m` was introduced, as an entry, by a commit at or
    before `m`. -/
theorem intent_introduced_before (hl : Linked (some v) h) (hc : T.Contract h)
    (h0 : ∃ st0, T.decode v = some st0 ∧ RecordEmpty st0) {cb : Endpoint E} {κ : Key} {q : Req} :
    ∀ (m : Nat) cm st', h[m]? = some cm → T.finalState cm = some st' → st'.record cb κ = some (.intent q) →
      ∃ (i : Nat), ∃ cmi, i ≤ m ∧ h[i]? = some cmi ∧ T.IntroducesEntry cmi cb κ (.intent q) := by
  intro m
  induction m with
  | zero =>
    intro cm st' hm hf hr
    obtain ⟨stv, hv⟩ := (hc.decode cm (mem_of_getElem?_some hm)).1
    obtain ⟨st0, hd0, he0⟩ := h0
    have hv0 := hv
    rw [T.viewState_zero hl hm, hd0] at hv0; cases hv0
    exact ⟨0, cm, Nat.le_refl 0, hm, stv, st', hv, hf, he0 cb κ, hr⟩
  | succ m ih =>
    intro cm st' hm hf hr
    obtain ⟨stv, hv⟩ := (hc.decode cm (mem_of_getElem?_some hm)).1
    have hmono := hc.monotone (m + 1) cm stv st' hm hv hf cb κ
    cases he : stv.record cb κ with
    | none => exact ⟨m + 1, cm, Nat.le_refl _, hm, stv, st', hv, hf, he, hr⟩
    | some e =>
      cases e with
      | done q' r' => have := hmono.1 q' r' he; rw [hr] at this; cases this
      | intent q' =>
        rcases hmono.2.1 q' he with h1 | ⟨r', h1⟩
        · rw [hr] at h1; cases h1
          obtain ⟨cp, hp⟩ := getElem?_of_le hm (Nat.le_succ m)
          have hfp : T.finalState cp = some stv := by rw [T.finalState_eq_viewState hl hp hm]; exact hv
          obtain ⟨i, cmi, him, hi', hint⟩ := ih cp stv hp hfp he
          exact ⟨i, cmi, Nat.le_succ_of_le him, hi', hint⟩
        · rw [hr] at h1; cases h1

end Tool

/-! ## SEL-3 -/

variable {S Key Req Res : Type}

/-- **SEL-3 (Tool record)**, the approved proposition `ToolRecordCorrectness`. -/
theorem tool_record_correctness (T : Tool E Msg S Key Req Res) : ToolRecordCorrectness T := by
  intro v h hl h0 hc cb κ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- item 1: at most one commit introduces an entry
    have key : ∀ (i j : Nat), ∀ cmi cmj ei ej, i < j → h[i]? = some cmi → h[j]? = some cmj →
        T.IntroducesEntry cmi cb κ ei → T.IntroducesEntry cmj cb κ ej → False := by
      intro i j cmi cmj ei ej hij hi hj ⟨_, sti', _, hfi, _, hri⟩ ⟨stj, _, hvj, _, hrj, _⟩
      obtain ⟨n, rfl⟩ : ∃ n, j = i + n + 1 := ⟨j - i - 1, by omega⟩
      obtain ⟨cp, hp⟩ := getElem?_of_le hj (Nat.le_succ (i + n))
      obtain ⟨stv, hv, hfp⟩ := Tool.viewState_next hl hc hp hj
      obtain ⟨e', he'⟩ := Tool.entry_forward hl hc hi hfi hri n cp stv hp hfp
      rw [hvj] at hv; cases hv
      rw [hrj] at he'; cases he'
    intro i j cmi cmj ei ej hi hj hei hej
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact (key i j cmi cmj ei ej hij hi hj hei hej).elim
    · exact hij
    · exact (key j i cmj cmi ej ei hij hj hi hej hei).elim
  · -- item 1: at most one commit introduces a result
    have key : ∀ (i j : Nat), ∀ cmi cmj qi ri qj rj, i < j → h[i]? = some cmi → h[j]? = some cmj →
        T.IntroducesResult cmi cb κ qi ri → T.IntroducesResult cmj cb κ qj rj → False := by
      intro i j cmi cmj qi ri qj rj hij hi hj ⟨_, sti', _, hfi, hri, _⟩ ⟨stj, _, hvj, _, _, hnj⟩
      obtain ⟨n, rfl⟩ : ∃ n, j = i + n + 1 := ⟨j - i - 1, by omega⟩
      obtain ⟨cp, hp⟩ := getElem?_of_le hj (Nat.le_succ (i + n))
      obtain ⟨stv, hv, hfp⟩ := Tool.viewState_next hl hc hp hj
      have hd := Tool.done_forward hl hc hi hfi hri n cp stv hp hfp
      rw [hvj] at hv; cases hv
      exact hnj qi ri hd
    intro i j cmi cmj qi ri qj rj hi hj hei hej
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact (key i j cmi cmj qi ri qj rj hij hi hj hei hej).elim
    · exact hij
    · exact (key j i cmj cmi qj rj qi ri hij hj hi hej hei).elim
  · -- item 2: the result is stable
    intro d cmd q r hd ⟨_, std', _, hfd, hrd, _⟩ k cm st' hdk hk hf
    obtain ⟨n, rfl⟩ : ∃ n, k = d + n := ⟨k - d, by omega⟩
    exact Tool.done_forward hl hc hd hfd hrd n cm st' hk hf
  · -- item 3: every ok-reply is in or after the commit introducing its result
    intro mo r' hw hrep
    obtain ⟨_, q, _, _, _, _, cm, hcm, st', hf, hr⟩ := hc.grounded cb mo κ r' hw hrep
    obtain ⟨d, cmd, hdm, hd, hint⟩ := Tool.result_introduced_before hl hc h0 mo.step.1 cm st' hcm hf hr
    exact ⟨d, cmd, q, hd, hint, hdm⟩
  · -- item 4: intent first, for the non-repeatable class
    intro hnr d cmd q r hd hint
    obtain ⟨st, st', hv, hf, hr, hn⟩ := hint
    have hintent := (hc.introduced cmd (mem_of_getElem?_some hd) st st' hv hf cb κ q r hr hn).2 hnr
    cases d with
    | zero =>
      obtain ⟨st0, hd0, he0⟩ := h0
      rw [T.viewState_zero hl hd, hd0] at hv; cases hv
      rw [he0 cb κ] at hintent; cases hintent
    | succ d =>
      obtain ⟨cp, hp⟩ := getElem?_of_le hd (Nat.le_succ d)
      have hfp : T.finalState cp = some st := by rw [T.finalState_eq_viewState hl hp hd]; exact hv
      obtain ⟨i, cmi, hid, hi, hent⟩ := Tool.intent_introduced_before hl hc h0 d cp st hp hfp hintent
      exact ⟨i, cmi, Nat.lt_succ_of_le hid, hi, hent⟩
  · -- item 5: uncertain keys
    intro cm st' hlast hf q
    have hn : h[h.length - 1]? = some cm := by rw [← List.getLast?_eq_getElem?]; exact hlast
    constructor
    · intro hr
      refine ⟨?_, ?_⟩
      · obtain ⟨i, cmi, _, hi, hent⟩ := Tool.intent_introduced_before hl hc h0 _ cm st' hn hf hr
        exact ⟨i, cmi, hi, hent⟩
      · intro i cmi q' r hi ⟨_, sti', _, hfi, hri, _⟩
        have hle : i ≤ h.length - 1 := by have := lt_of_getElem?_some hi; omega
        obtain ⟨n, hn'⟩ : ∃ n, h.length - 1 = i + n := ⟨h.length - 1 - i, by omega⟩
        rw [hn'] at hn
        have hd := Tool.done_forward hl hc hi hfi hri n cm st' hn hf
        rw [hr] at hd; cases hd
    · intro ⟨⟨i, cmi, hi, ⟨_, sti', _, hfi, _, hri⟩⟩, hno⟩
      have hle : i ≤ h.length - 1 := by have := lt_of_getElem?_some hi; omega
      obtain ⟨n, hn'⟩ : ∃ n, h.length - 1 = i + n := ⟨h.length - 1 - i, by omega⟩
      rw [hn'] at hn
      exact Tool.intent_forward hl hc hno hi hfi hri n cm st' hn hf

end

end Entelia.SEL
