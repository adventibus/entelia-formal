/-
  Entelia-SEL — Proofs: scope attenuation (`spec/sel.md`: the theorems of the library)

  `scope_attenuation : ScopeAttenuation W`, the stated proposition, unchanged.

  The history is linked from creation data whose scope record is `scope₀`, so commit `k + 1`
  starts from the scope record commit `k` ended with (`finalScopes_eq_viewScopes`) and commit
  `0` from `scope₀`. Each narrowing link satisfies `σ' ⊑ σ` by narrowing applied to the parent's
  narrowing result (`narrows_le`), hence along every chain (`chain_le`). The invariant
  `Origin` (every entry is initial or set by a narrowing link in an earlier commit, and is
  reached from an initial entry by a chain) holds of every view and every final record, by scope retention
  and narrowing (`origin_final`, `origin_view`). "Set once" holds although an entry may be removed: an
  entry lasts until its end's channel is closed, and none is set for a channel closed earlier
  (scope retention, `scope_forward`); operations within scope and attachment within scope give items 3–4;
  scope compatibility gives item 5. Canonical names are not used.
-/

import Entelia.SEL.Proofs.ToolRecord

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

theorem exists_getElem?_of_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ i : Nat, l[i]? = some a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, List.getElem?_eq_getElem hi⟩

/-- A reflexive–transitive chain extended by one more step. -/
theorem ReflTransGen.tail {α : Type} {R : α → α → Prop} {a b c : α}
    (hab : ReflTransGen R a b) (hbc : R b c) : ReflTransGen R a c := by
  induction hab with
  | refl _ => exact .step hbc (.refl _)
  | step h _ ih => exact .step h (ih hbc)

namespace Workspace

variable {S Key Op Scope Out Cred : Type} (W : Workspace E Msg S Key Op Scope Out Cred)

/-! ## Linked scope records -/

/-- In a linked history, commit `k + 1` starts from the scope record commit `k` ended with. -/
theorem finalScopes_eq_viewScopes {d : Option (MessageMultiset Msg)} {h : List (CommittedExecution E (MessageMultiset Msg))}
    (hl : Linked d h) {k : Nat} {c c' : CommittedExecution E (MessageMultiset Msg)}
    (hk : h[k]? = some c) (hk' : h[k + 1]? = some c') : W.finalScopes c = W.viewScopes c' := by
  have hlk := (linked_getElem hl).2 k c c' hk hk'
  unfold finalScopes viewScopes
  cases hf : commitFinalView c with
  | none => rw [hf] at hlk; cases hlk
  | some Λ =>
    rw [hf] at hlk
    simp only [Option.map_some, Option.some.injEq] at hlk
    simp [hlk]

/-- In a history linked from `v`, the first commit starts from the scope record of `v`. -/
theorem viewScopes_zero {v : MessageMultiset Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}
    (hl : Linked (some v) h) {c : CommittedExecution E (MessageMultiset Msg)} (hc : h[0]? = some c) :
    W.viewScopes c = W.scopeRecord v := by
  have := (linked_getElem hl).1 c hc
  cases this
  rfl

variable {W}
variable {v : MessageMultiset Msg} {h : List (CommittedExecution E (MessageMultiset Msg))}

/-! ## Narrowing links lower the scope -/

/-- A narrowing link `(e, σ) ⟶ (e', σ')` has `σ' ⊑ σ`: narrowing applied to the parent's narrowing
    result, whose view scope for `e` is the link's `σ`. -/
theorem narrows_le (hc : W.Contract h) {p p' : Endpoint E × Scope} (hn : W.Narrows h p p') :
    W.scopes.le p'.2 p.2 := by
  obtain ⟨cm, hm, ⟨κ, hint⟩, _, _, sc, hsc, hp⟩ := hn
  obtain ⟨k, hk⟩ := exists_getElem?_of_mem hm
  obtain ⟨⟨_, _, _, _, _, sc1, _, σ, hsc1, _, _, hσ, hle⟩, _⟩ := hc.narrowing k cm hk _ _ _ _ hint
  rw [hsc] at hsc1; cases hsc1
  rw [hp] at hσ; cases hσ
  exact hle

/-- Along a chain of narrowing links the scope only decreases. -/
theorem chain_le (hc : W.Contract h) {a b : Endpoint E × Scope} (hab : ReflTransGen (W.Narrows h) a b) :
    W.scopes.le b.2 a.2 := by
  induction hab with
  | refl a => exact W.scopes.le_refl _
  | step hxy _ ih => exact W.scopes.le_trans _ _ _ ih (narrows_le hc hxy)

/-! ## The origin invariant -/

/-- Every entry of the scope record `sc` is an entry of `scope₀` or was set by a narrowing link
    in a commit below position `n`, with `σ ⊑ σ_p`, and is reached from an initial entry by a
    chain of narrowing links. -/
def Origin (h : List (CommittedExecution E (MessageMultiset Msg))) (sc0 : Endpoint E → Option Scope)
    (sc : Endpoint E → Option Scope) (n : Nat) : Prop :=
  ∀ e σ, sc e = some σ →
    (sc0 e = some σ ∨
      ∃ (i : Nat), ∃ cmi, i < n ∧ h[i]? = some cmi ∧ ∃ cb σp, W.NarrowsIn cmi (cb, σp) (e, σ) ∧ W.scopes.le σ σp) ∧
    ∃ e0 σ0, sc0 e0 = some σ0 ∧ ReflTransGen (W.Narrows h) (e0, σ0) (e, σ)

theorem origin_initial (sc0 : Endpoint E → Option Scope) : W.Origin h sc0 sc0 0 :=
  fun e σ he => ⟨Or.inl he, e, σ, he, .refl _⟩

/-- If the view of commit `k` satisfies the invariant below `k`, its final record satisfies it
    below `k + 1`: kept entries by scope retention, new entries by scope retention and narrowing. -/
theorem origin_final (hc : W.Contract h) {sc0 : Endpoint E → Option Scope} {k : Nat}
    {cm : CommittedExecution E (MessageMultiset Msg)} (hk : h[k]? = some cm)
    {sc sc' : Endpoint E → Option Scope} (hv : W.viewScopes cm = some sc) (hf : W.finalScopes cm = some sc')
    (ho : W.Origin h sc0 sc k) : W.Origin h sc0 sc' (k + 1) := by
  have hm := mem_of_getElem?_some hk
  have hW0 := hc.kept k cm sc sc' hk hv hf
  intro e σ he
  cases hold : sc e with
  | some σ'' =>
    have h1 : sc' e = some σ'' := (hW0.1 e σ'' hold).resolve_right (fun h => by rw [he] at h; cases h.1)
    rw [he] at h1; cases h1
    obtain ⟨h1, h2⟩ := ho e σ hold
    refine ⟨?_, h2⟩
    rcases h1 with h1 | ⟨i, cmi, hi, hi', hrest⟩
    · exact Or.inl h1
    · exact Or.inr ⟨i, cmi, Nat.lt_succ_of_lt hi, hi', hrest⟩
  | none =>
    obtain ⟨-, j, cb, f, sg, κ, hj, rfl, hint⟩ := hW0.2 e σ hold he
    obtain ⟨⟨_, _, _, _, _, sc1, _, σp, hsc1, _, _, hσp, hle⟩, _⟩ := hc.narrowing k cm hk _ _ _ _ hint
    rw [hv] at hsc1; cases hsc1
    have hlink : W.NarrowsIn cm (cb, σp) (⟨f, sg⟩, σ) :=
      ⟨⟨κ, hint⟩, ⟨sc, sc', hv, hf, hold, he⟩, ⟨j, f, sg, hj, rfl⟩, sc, hv, hσp⟩
    refine ⟨Or.inr ⟨k, cm, Nat.lt_succ_self k, hk, cb, σp, hlink, hle⟩, ?_⟩
    obtain ⟨_, e0, σ0, h0, hch⟩ := ho cb σp hσp
    exact ⟨e0, σ0, h0, ReflTransGen.tail hch ⟨cm, hm, hlink⟩⟩

/-- The view of every commit satisfies the invariant below its position. -/
theorem origin_view (hl : Linked (some v) h) (hc : W.Contract h) {sc0 : Endpoint E → Option Scope}
    (h0 : W.scopeRecord v = some sc0) :
    ∀ (k : Nat) cm sc, h[k]? = some cm → W.viewScopes cm = some sc → W.Origin h sc0 sc k := by
  intro k
  induction k with
  | zero =>
    intro cm sc hk hv
    rw [W.viewScopes_zero hl hk, h0] at hv; cases hv
    exact origin_initial sc0
  | succ k ih =>
    intro cm sc hk hv
    obtain ⟨cp, hp⟩ := getElem?_of_le hk (Nat.le_succ k)
    obtain ⟨scp, hvp⟩ := (hc.scopesDecode cp (mem_of_getElem?_some hp)).1
    have hfp : W.finalScopes cp = some sc := by rw [W.finalScopes_eq_viewScopes hl hp hk]; exact hv
    exact origin_final hc hp hvp hfp (ih cp scp hp hvp)

/-- A scope entry at the end of commit `i` is at the end of every later commit, or its end's channel
    is closed by then and it is not recorded again (scope retention). -/
theorem scope_forward (hl : Linked (some v) h) (hc : W.Contract h) {e : Endpoint E} {σ : Scope}
    {i : Nat} {ci : CommittedExecution E (MessageMultiset Msg)} {sci : Endpoint E → Option Scope}
    (hi : h[i]? = some ci) (hfi : W.finalScopes ci = some sci) (hei : sci e = some σ) :
    ∀ (n : Nat) cj scj, h[i + n]? = some cj → W.finalScopes cj = some scj →
      scj e = some σ ∨ (scj e = none ∧ Tool.ClosedBy h (i + n) e) := by
  intro n
  induction n with
  | zero =>
    intro cj scj hj hfj
    rw [Nat.add_zero, hi] at hj; cases hj
    rw [hfi] at hfj; cases hfj
    exact .inl hei
  | succ n ih =>
    intro cj scj hj hfj
    have hj' : h[i + n + 1]? = some cj := hj
    obtain ⟨cp, hp⟩ := getElem?_of_le hj' (Nat.le_succ (i + n))
    obtain ⟨scv, hv⟩ := (hc.scopesDecode cj (mem_of_getElem?_some hj')).1
    have hfp : W.finalScopes cp = some scv := by rw [W.finalScopes_eq_viewScopes hl hp hj']; exact hv
    have hW0 := hc.kept _ cj scv scj hj' hv hfj
    rcases ih cp scv hp hfp with h1 | ⟨h1, a, ca, ha, hca, hcl⟩
    · exact hW0.1 e σ h1
    · refine .inr ⟨?_, a, ca, Nat.le_succ_of_le ha, hca, hcl⟩
      cases hs : scj e with
      | none => rfl
      | some σ' => exact ((hW0.2 e σ' h1 hs).1 a ca (Nat.lt_succ_of_le ha) hca hcl).elim

end Workspace

/-! ## Scope attenuation -/

variable {S Key Op Scope Out Cred : Type}

/-- **Scope attenuation**, the stated proposition `ScopeAttenuation`. -/
theorem scope_attenuation (W : Workspace E Msg S Key Op Scope Out Cred) : ScopeAttenuation W := by
  intro v h sc0 hl h0 hc
  refine ⟨?_, ?_⟩
  · -- a scope entry is set by at most one commit
    have key : ∀ (i j : Nat), ∀ cmi cmj e σi σj, i < j → h[i]? = some cmi → h[j]? = some cmj →
        W.SetsScope cmi e σi → W.SetsScope cmj e σj → False := by
      intro i j cmi cmj e σi σj hij hi hj ⟨_, sci', _, hfi, _, hei⟩ ⟨scj, scj', hvj, hfj, hej, hej'⟩
      obtain ⟨n, rfl⟩ : ∃ n, j = i + n + 1 := ⟨j - i - 1, by omega⟩
      obtain ⟨cp, hp⟩ := getElem?_of_le hj (Nat.le_succ (i + n))
      have hfp : W.finalScopes cp = some scj := by rw [W.finalScopes_eq_viewScopes hl hp hj]; exact hvj
      rcases Workspace.scope_forward hl hc hi hfi hei n cp scj hp hfp with h1 | ⟨-, a, ca, ha, hca, hcl⟩
      · rw [hej] at h1; cases h1
      · exact ((hc.kept _ cmj scj scj' hj hvj hfj).2 e σj hej hej').1 a ca (Nat.lt_succ_of_le ha) hca hcl
    intro i j cmi cmj e σi σj hi hj hsi hsj
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact (key i j cmi cmj e σi σj hij hi hj hsi hsj).elim
    · exact hij
    · exact (key j i cmj cmi e σj σi hij hj hi hsj hsi).elim
  · intro k cm hk
    obtain ⟨sc, hv⟩ := (hc.scopesDecode cm (mem_of_getElem?_some hk)).1
    have hov := Workspace.origin_view hl hc h0 k cm sc hk hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- items 1, 2: origin and attenuation of recorded scopes
      intro sc' hf e σ he
      obtain ⟨h1, e0, σ0, he0, hch⟩ := Workspace.origin_final hc hk hv hf hov e σ he
      refine ⟨?_, e0, σ0, he0, Workspace.chain_le hc hch⟩
      rcases h1 with h1 | ⟨i, cmi, hi, hi', hrest⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, cmi, Nat.le_of_lt_succ hi, hi', hrest⟩
    · -- item 3: credentials
      intro cb κ σ' r hint
      obtain ⟨sc1, σ, k', hsc1, hσ, hle, hr, hcred⟩ := hc.attachment cm (mem_of_getElem?_some hk) cb κ σ' r hint
      rw [hv] at hsc1; cases hsc1
      obtain ⟨_, e0, σ0, he0, hch⟩ := hov cb σ hσ
      exact ⟨k', hr, hcred, ⟨sc, σ, hv, hσ, hle⟩, e0, σ0, he0,
        W.scopes.le_trans _ _ _ hle (Workspace.chain_le hc hch)⟩
    · -- item 4: operations
      intro cb κ o r hint
      obtain ⟨sc1, σ, hsc1, hσ, hw⟩ := hc.operations cm (mem_of_getElem?_some hk) cb κ o r hint
      rw [hv] at hsc1; cases hsc1
      obtain ⟨_, e0, σ0, he0, hch⟩ := hov cb σ hσ
      exact ⟨sc, σ, hv, hσ, hw, e0, σ0, he0, Workspace.chain_le hc hch⟩
    · -- item 5: operation-level attenuation along every chain
      intro hcomp cb κ o r hint
      obtain ⟨sc1, σ, hsc1, hσ, hw⟩ := hc.operations cm (mem_of_getElem?_some hk) cb κ o r hint
      rw [hv] at hsc1; cases hsc1
      obtain ⟨_, e0, σ0, he0, hch⟩ := hov cb σ hσ
      exact ⟨sc, σ, hv, hσ, ⟨e0, σ0, he0, hch⟩, fun e' σ' hch' =>
        Workspace.Scopes.within_of_le hcomp (Workspace.chain_le hc hch') hw⟩

end

end Entelia.SEL
