/-
  Entelia Engine — abstract semantics: values arriving at a running executor
  Source: `spec/engine.md` E10.5 (A-T5, A-T7), E10.8 (Arrival).

  An arrival is not a new reduction. It is what an ordinary Kernel commit of another executor
  `b` does to an endpoint `p` of a running executor `a`: the incoming payload of `p` grows,
  `h(p̄) ← h(p̄) + v` (`Arrival`), while `a`'s attempt record `f(x)` is unchanged (`att_trace`).
  This module proves that the arrival does not disturb the running attempt:
  - its window rows stay present (`arrival_present`): selected inputs remain available;
  - its stamp stays current (`stamp_kept`, `stamp_kept_valid`), when the commit is not `a`'s
    and leaves `a`'s envelope unchanged: payload is not private data;
  - its endpoints keep their allocations (`alloc_kept`), and so its coverage (`covers_kept`),
    when the commit closes none of the context's channels;
  - so a result computed on the stored context, without the new value, still passes `chk`
    whenever the Kernel admits it at the new state (`arrival_commit`, by `ChkComplete`).
  The commit of that result then removes exactly its selection and leaves the rest of the
  payload, the arrival included (A-T7, `commit_read` / `e_T11`, Kernel-level).
-/

import Entelia.Engine.Semantics.Atomic

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "KM" => KernelModel Id Id (Bag Sid Auth) Sid Auth Nat
local notation "RS" => RawState4 Id Id (Bag Sid Auth)

/-! ## Arrival -/

/-- `Arrival(M, M', p, v)`: from `M` to `M'`, the incoming payload of endpoint `p` grows by
    `v`. -/
def Arrival (M M' : RS) (p : Ref Id) (v : Bag Sid Auth) : Prop :=
  ∃ (hp : p.chan ∈ M.1.L) (hp' : p.chan ∈ M'.1.L),
    M'.1.h (Endpoint.dual ⟨p, hp'⟩) = M.1.h (Endpoint.dual ⟨p, hp⟩) + v

/-- Selected values present before an arrival are present after it. -/
theorem arrival_present {M M' : RS} {p : Ref Id} {v w : Bag Sid Auth}
    (ha : Arrival M M' p v) (hw : Present M p w) : Present M' p w := by
  obtain ⟨hp, hp', he⟩ := ha
  obtain ⟨hp₀, u, hu⟩ := hw
  refine ⟨hp', u + v, ?_⟩
  rw [he, hu, CommMonoid.add_assoc, CommMonoid.add_comm w v, ← CommMonoid.add_assoc]

/-! ## Journal positions before an appended record -/

section Journal
variable {J : List (LRec Sid Auth)} {rec : LRec Sid Auth}

theorem take_app {j : Nat} (hj : j ≤ J.length) : (J ++ [rec]).take j = J.take j :=
  List.take_append_of_le_length hj

theorem get_app {j : Nat} (hj : j < J.length) : (J ++ [rec])[j]? = J[j]? :=
  List.getElem?_append_left hj

theorem stampAt_app {i : Nat} (hi : i ≤ J.length) : stampAt (J ++ [rec]) i = stampAt J i := by
  cases i with
  | zero => rfl
  | succ j => simp only [stampAt, get_app (rec := rec) (by omega : j < J.length)]

/-- Positions up to the old length change an executor in the extended journal exactly when they
    did before. -/
theorem changes_app {K : KM} {cre : CreRef} {i : Nat} (hi : i ≤ J.length) :
    ChangesAt K (J ++ [rec]) cre i ↔ ChangesAt K J cre i := by
  unfold ChangesAt
  constructor
  · rintro ⟨-, h0 | ⟨j, r, rfl, hr, hc⟩ | ⟨j, rfl, he⟩⟩
    · exact ⟨hi, .inl h0⟩
    · exact ⟨hi, .inr (.inl ⟨j, r, rfl, by rwa [get_app (by omega)] at hr, hc⟩)⟩
    · exact ⟨hi, .inr (.inr ⟨j, rfl, by rwa [take_app (by omega), take_app (by omega)] at he⟩)⟩
  · rintro ⟨-, h0 | ⟨j, r, rfl, hr, hc⟩ | ⟨j, rfl, he⟩⟩
    · exact ⟨by simp; omega, .inl h0⟩
    · exact ⟨by simp; omega, .inr (.inl ⟨j, r, rfl, by rwa [get_app (by omega)], hc⟩)⟩
    · exact ⟨by simp; omega, .inr (.inr ⟨j, rfl, by rwa [take_app (by omega), take_app (by omega)]⟩)⟩

end Journal

/-- A commit appends one record, initiated by the proposal's executor. -/
theorem commit_record {K : KM} {k k' : KSt Sid Auth} {r : LRes Sid Auth} (hc : CommitOf K k r k') :
    ∃ rec : LRec Sid Auth, k'.J = k.J ++ [rec] ∧ rec.r.cre = r.cre := by
  cases hc; exact ⟨_, rfl, rfl⟩

/-! ## The stamp stays current -/

/-- A commit of another executor that leaves `cre`'s envelope unchanged keeps `cre`'s stamp. -/
theorem stamp_kept {K : KM} {k k' : KSt Sid Auth} {rb : LRes Sid Auth} {cre : CreRef} {ν : Stamp}
    (hc : CommitOf K k rb k') (hne : rb.cre ≠ cre)
    (henv : EnvSame K (replay K k.J) (replay K k'.J) cre) (hs : StampAt K k cre ν) :
    StampAt K k' cre ν := by
  obtain ⟨rec, hJ, hrec⟩ := commit_record hc
  obtain ⟨i, hν, hch, hlast⟩ := hs
  have hi : i ≤ k.J.length := hch.1
  refine ⟨i, by rw [hJ, stampAt_app hi]; exact hν, by rw [hJ]; exact (changes_app hi).mpr hch, ?_⟩
  intro j hj hch'
  rw [hJ] at hch'
  rcases Nat.lt_or_ge k.J.length j with hgt | hle
  · -- the appended position, or beyond the journal
    obtain ⟨hlen, h0 | ⟨j', r', rfl, hr, hc'⟩ | ⟨j', rfl, he⟩⟩ := hch'
    · omega
    · simp at hlen
      have hj' : j' = k.J.length := by omega
      subst hj'
      simp at hr; subst hr
      exact hne (hrec.symm.trans hc')
    · simp at hlen
      have hj' : j' = k.J.length := by omega
      subst hj'
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
        List.take_of_length_le (by simp)] at he
      exact he (hJ ▸ henv)
  · exact hlast j hj ((changes_app hle).mp hch')

/-- The same, for valid states, with the envelope compared in the current states. -/
theorem stamp_kept_valid {K : KM} {k k' : KSt Sid Auth} {rb : LRes Sid Auth} {cre : CreRef}
    {ν : Stamp} (hv : Valid K k) (hv' : Valid K k') (hc : CommitOf K k rb k') (hne : rb.cre ≠ cre)
    (henv : EnvSame K k.M k'.M cre) (hs : StampAt K k cre ν) : StampAt K k' cre ν := by
  have h1 : replay K k.J = k.M := hv.2.2.2.1.2.1
  have h2 : replay K k'.J = k'.M := hv'.2.2.2.1.2.1
  exact stamp_kept hc hne (by rw [h1, h2]; exact henv) hs

/-! ## Allocations and coverage are kept -/

/-- An appended record that does not close channel `e` keeps `e`'s allocation. -/
theorem alloc_kept {J : List (LRec Sid Auth)} {rec : LRec Sid Auth} {χ : EventRef} {e : Id}
    (hr : TStep.redc e ∉ rec.w) (h : ChanAlloc J χ e) : ChanAlloc (J ++ [rec]) χ e := by
  obtain ⟨i, r₀, hget, hχ, hm, hlast⟩ := h
  have hi : i < J.length := by
    rcases Nat.lt_or_ge i J.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hget; cases hget
  refine ⟨i, r₀, by rw [get_app hi]; exact hget, hχ, hm, ?_⟩
  intro j r' hij hj
  rcases Nat.lt_or_ge j J.length with hlt | hge
  · exact hlast j r' hij (by rwa [get_app hlt] at hj)
  · rcases Nat.lt_or_ge j (J.length + 1) with hlt' | hge'
    · have : j = J.length := by omega
      subst this
      simp at hj; subst hj; exact hr
    · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj

/-- A commit that closes none of the context's channels keeps the context's coverage of a
    proposal. -/
theorem covers_kept {K : KM} {k k' : KSt Sid Auth} {rb : LRes Sid Auth} {A : LAtt Sid Auth WId}
    {r : LRes Sid Auth} (hc : CommitOf K k rb k')
    (hnr : ∀ rec : LRec Sid Auth, k'.J = k.J ++ [rec] → ∀ pc ∈ A.ctx.eps, TStep.redc pc.1.chan ∉ rec.w)
    (hcov : Covers K k A r) : Covers K k' A r := by
  obtain ⟨rec, hJ, -⟩ := commit_record hc
  obtain ⟨h1, h2, h3⟩ := hcov
  refine ⟨?_, ?_, h3⟩
  · intro p hp
    obtain ⟨χ, hm, ha⟩ := h1 p hp
    exact ⟨χ, hm, by rw [hJ]; exact alloc_kept (hnr rec hJ _ hm) ha⟩
  · intro e he
    obtain ⟨p, χ, hm, hpe, ha⟩ := h2 e he
    refine ⟨p, χ, hm, hpe, ?_⟩
    rw [hJ]; exact alloc_kept (by rw [← hpe]; exact hnr rec hJ _ hm) ha

/-! ## A result computed before an arrival still commits -/

/-- A running attempt `A` has a result `r` that its context covers at `k`, with a current
    stamp. Another executor commits from `k` to `k'`, delivering values to `a`'s endpoints but
    leaving `a`'s envelope unchanged and closing none of the context's channels. If the Kernel
    admits `r` at `k'` (bounded, admitted, with acceptable evidence), the Engine's check accepts
    `r` at `k'`: the computation need not be repeated, nor include the new values. -/
theorem arrival_commit {K : KM} {C : Conf Sid Auth WId UId} {adm evOK} {B : Nat}
    (hcomp : ChkComplete K C adm evOK B) {k k' k'' : KSt Sid Auth} {rb r : LRes Sid Auth}
    {A : LAtt Sid Auth WId} {ev : Ev}
    (hv : Valid K k) (hv' : Valid K k')
    (hb : CommitOf K k rb k') (hne : rb.cre ≠ A.job.1) (henv : EnvSame K k.M k'.M A.job.1)
    (hnr : ∀ rec : LRec Sid Auth, k'.J = k.J ++ [rec] → ∀ pc ∈ A.ctx.eps, TStep.redc pc.1.chan ∉ rec.w)
    (hs : StampAt K k A.job.1 A.job.2) (hcov : Covers K k A r) (hcre : r.cre = A.job.1)
    (hk' : CommitOf K k' r k'') (hadm : adm A.ctx r ev) (hev : evOK k' r ev) (hB : BoundedL B r) :
    ∃ k₃, C.chk k' (some A) r ev = some k₃ :=
  hcomp k' A r ev k'' hk' hadm hev hB hcre (stamp_kept_valid hv hv' hb hne henv hs)
    (covers_kept hb hnr hcov)

end Entelia.Engine.Semantics
