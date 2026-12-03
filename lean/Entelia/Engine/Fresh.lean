/-
  Entelia Engine — fresh identifiers: versions and objects are never reused
  Source: `spec/engine.md` E4.5, E5.3.

  Versions and objects are the deletable keys: a collected version or object is removed from
  the Store. Their identifiers are fresh `(ι, seq)` of the Engine's incarnation, so a deleted key
  is never written again with another value. This module proves it as a trace invariant.

  The *sources* of a deletable key `k` along a run `tr` at state `d` are the values `k` had in
  some Store state of `tr`, and the values that Engine requests in flight write to `k`
  (`Src`). The invariant `FJ`:
  - all sources of a key agree (`FJ.agree`): a version or object read at any time in the run
    has the same value whenever it is present;
  - every identifier of a source is below the Engine's next fresh identifier (`Below`);
  - the Engine's own state (`LF`): queued writes are below and agree with every source; the
    version identifier of each pending validation, commit or probe is below and named by one
    pending entry only; a pending validation's version has no source and no queued write.
  Fresh allocation picks the first identifier not below, so it has no source: the commit built
  from a validation is the only writer of its version, and a staging transaction the only
  writer of its object.
-/

import Entelia.Engine.Origin

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => Store Sid Auth WId UId
local notation "VV" => Val Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)

/-! ## Deletable keys and fresh identifiers -/

/-- The identifier of a deletable key: a version or an object. -/
def Key.fid : Key → Option Id
  | .ver v => some v
  | .obj o => some o
  | _ => none

/-- `v` is below the Engine's next fresh identifier `(ι, seq)`. -/
def EState.below (x : EState Sid Auth WId UId) (v : Id) : Prop := v.1 < x.ι ∨ (v.1 = x.ι ∧ v.2 < x.seq)

/-- The version identifier a pending purpose names. -/
def Purpose.ver? : Purpose Sid Auth WId UId → Option Id
  | .val _ _ _ v' _ => some v'
  | .commit _ _ _ v' _ => some v'
  | .probe _ _ _ v' _ => some v'
  | _ => none

/-- A queued write of a value to a deletable key. -/
def OutW (x : EState Sid Auth WId UId) (k : Key) (w : VV) : Prop :=
  k.fid.isSome ∧ ∃ a t, ∃ T : TX, (a, Content.req t T) ∈ x.out ∧ (k, some w) ∈ T.W

/-- `v'` is fresh for `x` and the sources `Src`: no source, no queued write, no pending entry. -/
def FreshFor (Src : Key → VV → Prop) (x : EState Sid Auth WId UId) (v' : Id) : Prop :=
  (∀ w, ¬ Src (.ver v') w) ∧ (∀ w, ¬ OutW x (.ver v') w) ∧
  ∀ e ∈ x.pend, Purpose.ver? e.2 ≠ some v'

/-- The Engine's part of the freshness invariant, for the sources `Src` outside it. -/
structure LF (Src : Key → VV → Prop) (x : EState Sid Auth WId UId) : Prop where
  src : ∀ k w v, Src k w → k.fid = some v → x.below v
  out : ∀ k w, OutW x k w → (∃ v, k.fid = some v ∧ x.below v) ∧
    ∀ w', (Src k w' ∨ OutW x k w') → w' = w
  pend : ∀ e ∈ x.pend, ∀ v', Purpose.ver? e.2 = some v' → x.below v' ∧
    ∀ e' ∈ x.pend, Purpose.ver? e'.2 = some v' → e' = e
  val : ∀ e ∈ x.pend, ∀ o r ev v' rs, e.2 = .val o r ev v' rs →
    (∀ w, ¬ Src (.ver v') w) ∧ ∀ w, ¬ OutW x (.ver v') w

/-! ## Engine lemmas -/

section EngineLemmas

theorem below_mono {x x' : EState Sid Auth WId UId} (hι : x'.ι = x.ι) (hs : x.seq ≤ x'.seq) {v : Id}
    (h : x.below v) : x'.below v := by
  unfold EState.below at *
  rw [hι]
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h1, Nat.lt_of_lt_of_le h2 hs⟩

theorem not_below_fresh (x : EState Sid Auth WId UId) : ¬ x.below (x.ι, x.seq) := by
  unfold EState.below; simp

theorem below_fresh_bump (x : EState Sid Auth WId UId) : ({ x with seq := x.seq + 1 } : EState Sid Auth WId UId).below (x.ι, x.seq) := by
  unfold EState.below; simp

theorem outW_req {x : EState Sid Auth WId UId} {π : Purpose Sid Auth WId UId} {T : TX} {k : Key} {w : VV} :
    OutW (x.req π T) k w ↔ OutW x k w ∨ (k.fid.isSome ∧ (k, some w) ∈ T.W) := by
  unfold OutW
  simp only [EState.req, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, a, t, T', h1 | h1, h2⟩
    · obtain ⟨-, h1⟩ := h1; cases h1; exact .inr ⟨hk, h2⟩
    · exact .inl ⟨hk, a, t, T', h1, h2⟩
  · rintro (⟨hk, a, t, T', h1, h2⟩ | ⟨hk, h2⟩)
    · exact ⟨hk, a, t, T', .inr h1, h2⟩
    · exact ⟨hk, _, _, T, .inl ⟨rfl, rfl⟩, h2⟩

theorem outW_say {x : EState Sid Auth WId UId} {j : Mid WId UId} {m : Msg Sid Auth} {k : Key} {w : VV} :
    OutW (x.say j m) k w ↔ OutW x k w := by
  unfold OutW
  simp only [EState.say, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, a, t, T', h1 | h1, h2⟩
    · obtain ⟨-, h1⟩ := h1; cases h1
    · exact ⟨hk, a, t, T', h1, h2⟩
  · rintro ⟨hk, a, t, T', h1, h2⟩; exact ⟨hk, a, t, T', .inr h1, h2⟩

/-- A transaction writes no value to a deletable key. -/
def NoFW (T : TX) : Prop := ∀ k w, (k, some w) ∈ T.W → k.fid = none

theorem LF.bump {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId} (h : LF Src x) (n : Nat) (hn : x.seq ≤ n) : LF Src { x with seq := n } := by
  have hb : ∀ v, x.below v → ({ x with seq := n } : EState Sid Auth WId UId).below v :=
    fun v => below_mono (x := x) (x' := { x with seq := n }) rfl hn
  refine ⟨fun k w v hs hk => hb _ (h.src k w v hs hk), ?_, ?_, h.val⟩
  · intro k w hw
    obtain ⟨⟨v, hv, hb'⟩, h2⟩ := h.out k w hw
    exact ⟨⟨v, hv, hb _ hb'⟩, h2⟩
  · intro e he v' hv
    obtain ⟨h1, h2⟩ := h.pend e he v' hv
    exact ⟨hb _ h1, h2⟩

theorem LF.say {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId} (h : LF Src x) (j : Mid WId UId) (m : Msg Sid Auth) : LF Src (x.say j m) := by
  refine ⟨h.src, ?_, h.pend, ?_⟩
  · intro k w hw
    rw [outW_say] at hw
    obtain ⟨h1, h2⟩ := h.out k w hw
    exact ⟨h1, fun w' hw' => h2 w' (by rw [outW_say] at hw'; exact hw')⟩
  · intro e he o r ev v' rs hv
    obtain ⟨h1, h2⟩ := h.val e he o r ev v' rs hv
    exact ⟨h1, fun w hw => h2 w (outW_say.mp hw)⟩

theorem LF.foldl_say {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId} (h : LF Src x) (A : AssocRec UId) (κ : Id) (es : List (Nat × Blob)) :
    LF Src (es.foldl (fun x e => x.say (.user A.user) (.deliver κ e.1 e.2)) x) := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih => exact ih (h.say _ _)

/-- Issue a request whose purpose names no version and whose transaction writes no deletable
    key. -/
theorem LF.reqPlain {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId} (h : LF Src x) {π : Purpose Sid Auth WId UId} (hπ : π.ver? = none)
    {T : TX} (hT : NoFW T) : LF Src (x.req π T) := by
  have hb : ∀ v, x.below v → (x.req π T).below v :=
    fun v => below_mono (x := x) (x' := x.req π T) rfl (by simp [EState.req])
  have ho : ∀ k w, OutW (x.req π T) k w ↔ OutW x k w := by
    intro k w; rw [outW_req]
    constructor
    · rintro (h1 | ⟨hk, h2⟩)
      · exact h1
      · rw [hT k w h2] at hk; cases hk
    · exact .inl
  refine ⟨fun k w v hs hk => hb _ (h.src k w v hs hk), ?_, ?_, ?_⟩
  · intro k w hw
    rw [ho] at hw
    obtain ⟨⟨v, hv, hb'⟩, h2⟩ := h.out k w hw
    exact ⟨⟨v, hv, hb _ hb'⟩, fun w' hw' => h2 w' (by rw [ho] at hw'; exact hw')⟩
  · intro e he v' hv
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · rw [hπ] at hv; cases hv
    · obtain ⟨h1, h2⟩ := h.pend e he v' hv
      refine ⟨hb _ h1, fun e' he' hv' => ?_⟩
      simp only [EState.req, List.mem_cons] at he'
      rcases he' with rfl | he'
      · rw [hπ] at hv'; cases hv'
      · exact h2 e' he' hv'
  · intro e he o r ev v' rs hv
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · simp only at hv; subst hv; simp [Purpose.ver?] at hπ
    · obtain ⟨h1, h2⟩ := h.val e he o r ev v' rs hv
      exact ⟨h1, fun w hw => h2 w ((ho _ _).mp hw)⟩

theorem fresh_of_not_below {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId} (h : LF Src x) {v' : Id} (hv : ¬ x.below v') : FreshFor Src x v' := by
  refine ⟨fun w hs => hv (h.src _ w v' hs rfl), fun w hw => ?_, fun e he hev => ?_⟩
  · obtain ⟨⟨v, hk, hb⟩, -⟩ := h.out _ w hw
    simp only [Key.fid, Option.some.injEq] at hk; subst hk; exact hv hb
  · exact hv (h.pend e he v' hev).1

/-- Issue a request for a fresh version `v'`: a validation read, or its commit. -/
theorem LF.reqVer {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId} (h : LF Src x) {v' : Id} (hf : FreshFor Src x v') (hb : x.below v')
    {π : Purpose Sid Auth WId UId} (hπ : π.ver? = some v') {T : TX}
    (hT : ∀ k w, (k, some w) ∈ T.W → k.fid = none ∨ k = .ver v')
    (hT1 : ∀ w w', (Key.ver v', some w) ∈ T.W → (Key.ver v', some w') ∈ T.W → w = w')
    (hval : ∀ o r ev rs, π = .val o r ev v' rs → ∀ w, (Key.ver v', some w) ∉ T.W) :
    LF Src (x.req π T) := by
  have hb' : ∀ v, x.below v → (x.req π T).below v :=
    fun v => below_mono (x := x) (x' := x.req π T) rfl (by simp [EState.req])
  refine ⟨fun k w v hs hk => hb' _ (h.src k w v hs hk), ?_, ?_, ?_⟩
  · intro k w hw
    rw [outW_req] at hw
    rcases hw with hw | ⟨hk, hw⟩
    · obtain ⟨⟨v, hv, hbv⟩, h2⟩ := h.out k w hw
      refine ⟨⟨v, hv, hb' _ hbv⟩, fun w' hw' => ?_⟩
      rcases hw' with hw' | hw'
      · exact h2 w' (.inl hw')
      · rw [outW_req] at hw'
        rcases hw' with hw' | ⟨-, hw'⟩
        · exact h2 w' (.inr hw')
        · rcases hT k w' hw' with hk' | rfl
          · have hk := hw.1; rw [hk'] at hk; cases hk
          · exact absurd hw (hf.2.1 w)
    · rcases hT k w hw with hk' | rfl
      · rw [hk'] at hk; cases hk
      refine ⟨⟨v', rfl, hb' _ hb⟩, fun w' hw' => ?_⟩
      rcases hw' with hw' | hw'
      · exact absurd hw' (hf.1 w')
      · rw [outW_req] at hw'
        rcases hw' with hw' | ⟨-, hw'⟩
        · exact absurd hw' (hf.2.1 w')
        · exact hT1 w' w hw' hw
  · intro e he v₀ hv
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · simp only at hv; rw [hπ] at hv; cases hv
      refine ⟨hb' _ hb, fun e' he' hv' => ?_⟩
      simp only [EState.req, List.mem_cons] at he'
      rcases he' with rfl | he'
      · rfl
      · exact absurd hv' (hf.2.2 e' he')
    · obtain ⟨h1, h2⟩ := h.pend e he v₀ hv
      refine ⟨hb' _ h1, fun e' he' hv' => ?_⟩
      simp only [EState.req, List.mem_cons] at he'
      rcases he' with rfl | he'
      · simp only at hv'; rw [hπ] at hv'; cases hv'
        exact absurd hv (hf.2.2 e he)
      · exact h2 e' he' hv'
  · intro e he o r ev v₀ rs hv
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · simp only at hv; subst hv
      simp only [Purpose.ver?, Option.some.injEq] at hπ; subst hπ
      refine ⟨hf.1, fun w hw => ?_⟩
      rw [outW_req] at hw
      rcases hw with hw | ⟨-, hw⟩
      · exact hf.2.1 w hw
      · exact hval o r ev rs rfl w hw
    · obtain ⟨h1, h2⟩ := h.val e he o r ev v₀ rs hv
      refine ⟨h1, fun w hw => ?_⟩
      rw [outW_req] at hw
      rcases hw with hw | ⟨-, hw⟩
      · exact h2 w hw
      · rcases hT _ w hw with hk | hk
        · cases hk
        · cases hk
          exact hf.2.2 e he (by rw [hv]; rfl)

/-- Issue a staging request for a fresh object `o`. -/
theorem LF.reqObj {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId} (h : LF Src x) {o : Id} (hno : ∀ w, ¬ Src (.obj o) w)
    (hnw : ∀ w, ¬ OutW x (.obj o) w) (hb : x.below o)
    {π : Purpose Sid Auth WId UId} (hπ : π.ver? = none) {T : TX}
    (hT : ∀ k w, (k, some w) ∈ T.W → k.fid = none ∨ k = .obj o)
    (hT1 : ∀ w w', (Key.obj o, some w) ∈ T.W → (Key.obj o, some w') ∈ T.W → w = w') :
    LF Src (x.req π T) := by
  have hb' : ∀ v, x.below v → (x.req π T).below v :=
    fun v => below_mono (x := x) (x' := x.req π T) rfl (by simp [EState.req])
  refine ⟨fun k w v hs hk => hb' _ (h.src k w v hs hk), ?_, ?_, ?_⟩
  · intro k w hw
    rw [outW_req] at hw
    rcases hw with hw | ⟨hk, hw⟩
    · obtain ⟨⟨v, hv, hbv⟩, h2⟩ := h.out k w hw
      refine ⟨⟨v, hv, hb' _ hbv⟩, fun w' hw' => ?_⟩
      rcases hw' with hw' | hw'
      · exact h2 w' (.inl hw')
      · rw [outW_req] at hw'
        rcases hw' with hw' | ⟨-, hw'⟩
        · exact h2 w' (.inr hw')
        · rcases hT k w' hw' with hk' | rfl
          · have hk := hw.1; rw [hk'] at hk; cases hk
          · exact absurd hw (hnw w)
    · rcases hT k w hw with hk' | rfl
      · rw [hk'] at hk; cases hk
      refine ⟨⟨o, rfl, hb' _ hb⟩, fun w' hw' => ?_⟩
      rcases hw' with hw' | hw'
      · exact absurd hw' (hno w')
      · rw [outW_req] at hw'
        rcases hw' with hw' | ⟨-, hw'⟩
        · exact absurd hw' (hnw w')
        · exact hT1 w' w hw' hw
  · intro e he v₀ hv
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · rw [hπ] at hv; cases hv
    · obtain ⟨h1, h2⟩ := h.pend e he v₀ hv
      refine ⟨hb' _ h1, fun e' he' hv' => ?_⟩
      simp only [EState.req, List.mem_cons] at he'
      rcases he' with rfl | he'
      · rw [hπ] at hv'; cases hv'
      · exact h2 e' he' hv'
  · intro e he o' r ev v₀ rs hv
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · simp only at hv; subst hv; simp [Purpose.ver?] at hπ
    · obtain ⟨h1, h2⟩ := h.val e he o' r ev v₀ rs hv
      refine ⟨h1, fun w hw => ?_⟩
      rw [outW_req] at hw
      rcases hw with hw | ⟨-, hw⟩
      · exact h2 w hw
      · rcases hT _ w hw with hk | hk
        · cases hk
        · cases hk

/-- Re-issue a request for a version already pending (a probe after a recovered commit). -/
theorem LF.reqKeep {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId}
    (h : LF Src x) {v' : Id} (hb : x.below v') (hn : ∀ e ∈ x.pend, Purpose.ver? e.2 ≠ some v')
    {π : Purpose Sid Auth WId UId} (hπ : π.ver? = some v')
    (hnv : ∀ o r ev rs, π ≠ .val o r ev v' rs) {T : TX} (hT : NoFW T) : LF Src (x.req π T) := by
  have hb' : ∀ v, x.below v → (x.req π T).below v :=
    fun v => below_mono (x := x) (x' := x.req π T) rfl (by simp [EState.req])
  have ho : ∀ k w, OutW (x.req π T) k w ↔ OutW x k w := by
    intro k w; rw [outW_req]
    constructor
    · rintro (h1 | ⟨hk, h2⟩)
      · exact h1
      · rw [hT k w h2] at hk; cases hk
    · exact .inl
  refine ⟨fun k w v hs hk => hb' _ (h.src k w v hs hk), ?_, ?_, ?_⟩
  · intro k w hw
    rw [ho] at hw
    obtain ⟨⟨v, hv, hbv⟩, h2⟩ := h.out k w hw
    exact ⟨⟨v, hv, hb' _ hbv⟩, fun w' hw' => h2 w' (by rw [ho] at hw'; exact hw')⟩
  · intro e he v₀ hv
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · simp only at hv; rw [hπ] at hv; cases hv
      refine ⟨hb' _ hb, fun e' he' hv' => ?_⟩
      simp only [EState.req, List.mem_cons] at he'
      rcases he' with rfl | he'
      · rfl
      · exact absurd hv' (hn e' he')
    · obtain ⟨h1, h2⟩ := h.pend e he v₀ hv
      refine ⟨hb' _ h1, fun e' he' hv' => ?_⟩
      simp only [EState.req, List.mem_cons] at he'
      rcases he' with rfl | he'
      · simp only at hv'; rw [hπ] at hv'; cases hv'
        exact absurd hv (hn e he)
      · exact h2 e' he' hv'
  · intro e he o r ev v₀ rs hv
    simp only [EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · simp only at hv; subst hv
      simp only [Purpose.ver?, Option.some.injEq] at hπ; subst hπ
      exact absurd rfl (hnv o r ev rs)
    · obtain ⟨h1, h2⟩ := h.val e he o r ev v₀ rs hv
      exact ⟨h1, fun w hw => h2 w ((ho _ _).mp hw)⟩

theorem LF.pend_sub {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId}
    (h : LF Src x) (p : List (Nat × Purpose Sid Auth WId UId)) (hp : ∀ e ∈ p, e ∈ x.pend) :
    LF Src { x with pend := p } :=
  ⟨h.src, h.out, fun e he v' hv => ⟨(h.pend e (hp e he) v' hv).1,
    fun e' he' hv' => (h.pend e (hp e he) v' hv).2 e' (hp e' he') hv'⟩,
   fun e he => h.val e (hp e he)⟩

theorem LF.inbox {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId}
    (h : LF Src x) (i) : LF Src { x with inbox := i } := ⟨h.src, h.out, h.pend, h.val⟩

/-! ## Builders -/

theorem noFW_read (ks : List Key) : NoFW (readTx (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) ks) := by
  intro k w hm; simp [readTx] at hm

theorem noFW_create (x : Id) (A : AttRec Sid Auth WId) (rcs : List (Id × Nat)) :
    NoFW (txCreate (UId := UId) x A rcs) := by
  intro k w hm; simp [txCreate] at hm
  rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ <;> rfl

theorem noFW_colVer (v hv : Id) (η : Nat) (r : VerRec Sid Auth) (p) (rcs) :
    NoFW (txColVer (WId := WId) (UId := UId) v hv η r p rcs) := by
  intro k w hm; simp [txColVer] at hm; rcases hm with ⟨_, _, _, -, rfl, -⟩; rfl

theorem noFW_colObj (o : Id) (m) :
    NoFW (txColObj (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) o m) := by
  intro k w hm; simp [txColObj] at hm

theorem noFW_colAtt (x : Id) (st) (rcs) :
    NoFW (txColAtt (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) x st rcs) := by
  intro k w hm; simp [txColAtt] at hm
  rcases hm with ⟨rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ <;> rfl

theorem noFW_fail (x : Id) (k : WId) :
    NoFW (txFail (Sid := Sid) (Auth := Auth) (UId := UId) x k) := by
  intro k w hm; simp [txFail] at hm; rcases hm with ⟨rfl, -⟩; rfl

theorem noFW_assoc (κ : Id) (A : AssocRec UId) :
    NoFW (txAssoc (Sid := Sid) (Auth := Auth) (WId := WId) κ A) := by
  intro k w hm; simp [txAssoc] at hm; rcases hm with ⟨rfl, -⟩; rfl

theorem noFW_close (κ : Id) (l : UId) :
    NoFW (txClose (Sid := Sid) (Auth := Auth) (WId := WId) κ l) := by
  intro k w hm; simp [txClose] at hm; rcases hm with ⟨rfl, -⟩; rfl

theorem noFW_restore (v : Id) (η : Nat) (t : Id) (i : Nat) (κ : Id) (l : UId) :
    NoFW (txRestore (Sid := Sid) (Auth := Auth) (WId := WId) v η t i κ l) := by
  intro k w hm; simp [txRestore] at hm; rcases hm with ⟨rfl, -⟩; rfl

theorem commit_writes (o : Origin WId UId) (v' : Id) (P : Plan Sid Auth) :
    ∀ k w, (k, some w) ∈ (txCommit o v' P).W → k.fid = none ∨ k = .ver v' := by
  have : ∀ kv ∈ (txCommit o v' P).W, kv.1.fid = none ∨ kv.1 = .ver v' := by
    cases o <;> simp [txCommit, originW, Key.fid] <;>
      rintro a b (⟨_, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩) <;> simp
  exact fun k w hm => this _ hm

theorem commit_writes1 (o : Origin WId UId) (v' : Id) (P : Plan Sid Auth) :
    ∀ w w', (Key.ver v', some w) ∈ (txCommit o v' P).W → (Key.ver v', some w') ∈ (txCommit o v' P).W →
      w = w' := by
  intro w w' h1 h2
  cases o <;> simp [txCommit, originW] at h1 h2 <;> rw [h1, h2]

theorem stage_writes (x : Id) (k : WId) (o : Id) (b : Blob) :
    ∀ k' w, (k', some w) ∈ (txStage (Sid := Sid) (Auth := Auth) (UId := UId) x k o b).W →
      k'.fid = none ∨ k' = .obj o := by
  intro k' w hm; simp [txStage] at hm
  rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inr rfl
  · exact .inl rfl

theorem stage_writes1 (x : Id) (k : WId) (o : Id) (b : Blob) :
    ∀ w w', (Key.obj o, some w) ∈ (txStage (Sid := Sid) (Auth := Auth) (UId := UId) x k o b).W →
      (Key.obj o, some w') ∈ (txStage (Sid := Sid) (Auth := Auth) (UId := UId) x k o b).W → w = w' := by
  intro w w' h1 h2; simp [txStage] at h1 h2; rw [h1, h2]

theorem stageU_writes (κ : Id) (l : UId) (o : Id) (b : Blob) :
    ∀ k' w, (k', some w) ∈ (txStageU (Sid := Sid) (Auth := Auth) (WId := WId) κ l o b).W →
      k'.fid = none ∨ k' = .obj o := by
  intro k' w hm; simp [txStageU] at hm
  rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inr rfl
  · exact .inl rfl

theorem stageU_writes1 (κ : Id) (l : UId) (o : Id) (b : Blob) :
    ∀ w w', (Key.obj o, some w) ∈ (txStageU (Sid := Sid) (Auth := Auth) (WId := WId) κ l o b).W →
      (Key.obj o, some w') ∈ (txStageU (Sid := Sid) (Auth := Auth) (WId := WId) κ l o b).W → w = w' := by
  intro w w' h1 h2; simp [txStageU] at h1 h2; rw [h1, h2]

/-! ## Handlers -/

theorem LF.loop {A : Type} {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId}
    (q : Query Sid Auth WId UId A) (rs)
    {mk : List (Store Sid Auth WId UId) → Purpose Sid Auth WId UId}
    {fin : EState Sid Auth WId UId → A → EState Sid Auth WId UId}
    (hreq : ∀ ks, LF Src (x.req (mk rs) (readTx ks))) (hfin : LF Src (fin x (q.answer rs))) :
    LF Src (loop x q rs mk fin) := by
  unfold Entelia.Engine.loop
  split
  · exact hreq _
  · exact hfin

theorem LF.finVal {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId}
    (h : LF Src x) {v' : Id} (hf : FreshFor Src x v') (hb : x.below v') (o : Origin WId UId)
    (r ev) (P? : Option (Plan Sid Auth)) : LF Src (finVal o r ev v' x P?) := by
  unfold Entelia.Engine.finVal
  split
  · exact h.reqVer hf hb rfl (commit_writes _ _ _) (commit_writes1 _ _ _)
      (fun _ _ _ _ h => by cases h)
  · split
    · exact h.reqPlain rfl (noFW_read _)
    · exact h

theorem LF.startVal (C : Conf Sid Auth WId UId) {Src : Key → Val Sid Auth WId UId → Prop}
    {x : EState Sid Auth WId UId} (h : LF Src x) (o : Origin WId UId) (r ev) :
    LF Src (startVal C x o r ev) := by
  unfold Entelia.Engine.startVal
  have h1 := h.bump (x.seq + 1) (by omega)
  have hf : FreshFor Src { x with seq := x.seq + 1 } (x.ι, x.seq) :=
    fresh_of_not_below h (not_below_fresh x)
  have hb := below_fresh_bump x
  refine LF.loop _ _ (fun ks => h1.reqVer hf hb rfl ?_ ?_ ?_) (h1.finVal hf hb o r ev _)
  · intro k w hm; simp [readTx] at hm
  · intro w w' hm; simp [readTx] at hm
  · intro _ _ _ _ _ w hm; simp [readTx] at hm

theorem LF.afterCommit (C : Conf Sid Auth WId UId) {Src : Key → Val Sid Auth WId UId → Prop}
    {x : EState Sid Auth WId UId} (h : LF Src x) (applied ρ) (o : Origin WId UId) (r ev v' P) :
    LF Src (afterCommit C x applied ρ o r ev v' P) := by
  unfold Entelia.Engine.afterCommit
  split
  · split
    · exact h.say _ _
    · split
      · exact h.say _ _
      · exact h
  · split
    · exact h.startVal C o r ev
    · split
      · exact h.reqPlain rfl (noFW_read _)
      · exact h

theorem LF.finCtx {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId}
    (h : LF Src x) (k : WId) (D?) : LF Src (finCtx k x D?) := by
  unfold Entelia.Engine.finCtx
  split
  · exact (h.bump (x.seq + 1) (by omega)).reqPlain rfl (noFW_read _)
  · exact h

theorem LF.finRestore {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId}
    (h : LF Src x) (i κ) (l : UId) (t?) : LF Src (finRestore i κ l x t?) := by
  unfold Entelia.Engine.finRestore
  split
  · exact h.reqPlain rfl (noFW_restore _ _ _ _ _ _)
  · exact h

/-- What a purpose taken from the pending list keeps. -/
def PFact (Src : Key → Val Sid Auth WId UId → Prop) (x : EState Sid Auth WId UId)
    (π : Purpose Sid Auth WId UId) : Prop :=
  (∀ v', π.ver? = some v' → x.below v' ∧ ∀ e ∈ x.pend, Purpose.ver? e.2 ≠ some v') ∧
  ∀ o r ev v' rs, π = .val o r ev v' rs → FreshFor Src x v'

theorem LF.takePend {Src : Key → Val Sid Auth WId UId → Prop} {x x1 : EState Sid Auth WId UId}
    (h : LF Src x) {t π} (ht : takePend x t = some (π, x1)) : LF Src x1 ∧ PFact Src x1 π := by
  unfold Entelia.Engine.takePend at ht
  split at ht
  · split at ht
    · rename_i e he
      cases ht
      have hem := List.mem_of_find?_eq_some he
      have het : e.1 = t.2 := by simpa using List.find?_some he
      have hsub : ∀ e' ∈ x.pend.filter (fun e' => decide (e'.1 ≠ t.2)), e' ∈ x.pend :=
        fun e' he' => (List.mem_filter.mp he').1
      have hnot : ∀ v', Purpose.ver? e.2 = some v' →
          ∀ e' ∈ x.pend.filter (fun e' => decide (e'.1 ≠ t.2)), Purpose.ver? e'.2 ≠ some v' := by
        intro v' hv e' he' hv'
        have := (h.pend e hem v' hv).2 e' (hsub e' he') hv'
        subst this
        have := (List.mem_filter.mp he').2
        simp [het] at this
      refine ⟨h.pend_sub _ hsub, fun v' hv => ⟨(h.pend e hem v' hv).1, hnot v' hv⟩, ?_⟩
      intro o r ev v' rs hv
      obtain ⟨h1, h2⟩ := h.val e hem o r ev v' rs hv
      exact ⟨h1, h2, hnot v' (by rw [hv]; rfl)⟩
    · cases ht
  · cases ht

/-- Issue a staging request for the next fresh object. -/
theorem LF.stageFresh {Src : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId}
    (h : LF Src x) {π : Purpose Sid Auth WId UId} (hπ : π.ver? = none) {T : TX}
    (hT : ∀ k w, (k, some w) ∈ T.W → k.fid = none ∨ k = .obj (x.ι, x.seq))
    (hT1 : ∀ w w', (Key.obj (x.ι, x.seq), some w) ∈ T.W → (Key.obj (x.ι, x.seq), some w') ∈ T.W →
      w = w') :
    LF Src (({ x with seq := x.seq + 1 } : EState Sid Auth WId UId).req π T) := by
  refine (h.bump (x.seq + 1) (by omega)).reqObj ?_ ?_ (below_fresh_bump x) hπ hT hT1
  · intro w hs; exact not_below_fresh x (h.src _ w _ hs rfl)
  · intro w hw
    obtain ⟨⟨v, hk, hb⟩, -⟩ := h.out _ w hw
    simp only [Key.fid, Option.some.injEq] at hk; subst hk; exact not_below_fresh x hb

end EngineLemmas

/-- Prove `NoFW T` for a builder. -/
macro "nofw" : tactic => `(tactic| first
  | exact noFW_read _ | exact noFW_create _ _ _ | exact noFW_fail _ _ | exact noFW_close _ _
  | exact noFW_colObj _ _ | exact noFW_colVer _ _ _ _ _ _ | exact noFW_colAtt _ _ _
  | exact noFW_restore _ _ _ _ _ _)

set_option hygiene false in
/-- Close a goal `LF Src (…)`, given `h : LF Src x`. -/
macro "lf_close" : tactic => `(tactic| first
  | exact h
  | exact h.say _ _
  | exact (h.say _ _).say _ _
  | exact h.startVal C _ _ _
  | exact h.foldl_say _ _ _
  | exact h.reqPlain rfl (by nofw)
  | exact (h.bump _ (by omega)).reqPlain rfl (noFW_assoc _ _)
  | exact h.stageFresh rfl (stage_writes _ _ _ _) (stage_writes1 _ _ _ _)
  | exact h.stageFresh rfl (stageU_writes _ _ _ _) (stageU_writes1 _ _ _ _)
  | exact LF.loop _ _ (fun ks => h.reqPlain rfl (noFW_read _)) (h.finRestore _ _ _ _)
  | exact LF.loop _ _ (fun ks => h.reqPlain rfl (noFW_read _)) (h.foldl_say _ _ _))

theorem LF.respond (C : Conf Sid Auth WId UId) {Src : Key → Val Sid Auth WId UId → Prop}
    {x : EState Sid Auth WId UId} (h : LF Src x) {π : Purpose Sid Auth WId UId}
    (hπ : PFact Src x π) (ρ applied) : LF Src (respond C x π ρ applied) := by
  cases π with
  | ctx a k rs => exact LF.loop _ _ (fun ks => h.reqPlain rfl (noFW_read _)) (h.finCtx _ _)
  | val o r ev v' rs =>
    have hf := hπ.2 o r ev v' rs rfl
    have hb := (hπ.1 v' rfl).1
    exact LF.loop _ _ (fun ks => h.reqVer hf hb rfl (fun k w hm => by simp [readTx] at hm)
      (fun w w' hm => by simp [readTx] at hm) (fun _ _ _ _ _ w hm => by simp [readTx] at hm))
      (h.finVal hf hb o r ev _)
  | commit o r ev v' P => exact h.afterCommit C _ _ o r ev v' P
  | probe o r ev v' P => exact h.afterCommit C _ _ o r ev v' P
  | restoreQ i κ l rs =>
    exact LF.loop _ _ (fun ks => h.reqPlain rfl (noFW_read _)) (h.finRestore _ _ _ _)
  | out κ A rs => exact LF.loop _ _ (fun ks => h.reqPlain rfl (noFW_read _)) (h.foldl_say _ _ _)
  | _ =>
    simp only [Entelia.Engine.respond, EState.fresh]
    repeat' split
    all_goals lf_close

theorem LF.handle (C : Conf Sid Auth WId UId) {Src : Key → Val Sid Auth WId UId → Prop}
    {x : EState Sid Auth WId UId} (h : LF Src x) (e) : LF Src (handle C x e) := by
  unfold Entelia.Engine.handle
  split
  · split
    · rename_i π x1 hp
      obtain ⟨h1, hf⟩ := h.takePend hp
      unfold Entelia.Engine.onResp
      split <;> exact h1.respond C hf _ _
    · exact h
  all_goals try simp only [EState.fresh]
  all_goals (repeat' split) <;> lf_close

theorem LF.act (C : Conf Sid Auth WId UId) {Src : Key → Val Sid Auth WId UId → Prop}
    {x : EState Sid Auth WId UId} (h : LF Src x) (ch : Choice WId) : LF Src (act C x ch) := by
  cases ch with
  | dispatch a k => exact LF.loop _ _ (fun ks => h.reqPlain rfl (noFW_read _)) (h.finCtx _ _)
  | recover t =>
    simp only [Entelia.Engine.act]
    split
    · rename_i n π he
      have hem := List.mem_of_find?_eq_some he
      have het : n = t := by simpa using List.find?_some he
      have hsub : ∀ e' ∈ x.pend.filter (fun e' => decide (e'.1 ≠ t)), e' ∈ x.pend :=
        fun e' he' => (List.mem_filter.mp he').1
      have hf := h.pend_sub _ hsub
      split
      · rename_i o r ev v' P
        have hv : Purpose.ver? (n, Purpose.commit o r ev v' P).2 = some v' := rfl
        refine hf.reqKeep (h.pend _ hem v' hv).1 ?_ rfl (fun _ _ _ _ h => by cases h) (noFW_read _)
        intro e' he' hv'
        have := (h.pend _ hem v' hv).2 e' (hsub e' he') hv'
        subst this
        have := (List.mem_filter.mp he').2
        simp [het] at this
      · exact hf
    · exact h
  | _ => exact h.reqPlain rfl (noFW_read _)

end Entelia.Engine

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-! ## The Engine keeps its incarnation -/

theorem iota_foldl_say {x : EState Sid Auth WId UId} (A : AssocRec UId) (κ : Id)
    (es : List (Nat × Blob)) :
    (es.foldl (fun x e => x.say (.user A.user) (.deliver κ e.1 e.2)) x).ι = x.ι := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => exact ih

theorem iota_loop {A : Type} {x : EState Sid Auth WId UId} (q : Query Sid Auth WId UId A) (rs)
    {mk : List (Store Sid Auth WId UId) → Purpose Sid Auth WId UId}
    {fin : EState Sid Auth WId UId → A → EState Sid Auth WId UId}
    (hfin : ∀ x a, (fin x a).ι = x.ι) : (loop x q rs mk fin).ι = x.ι := by
  unfold Entelia.Engine.loop; split
  · rfl
  · exact hfin _ _

theorem iota_finVal (o : Origin WId UId) (r : PRes Sid Auth) (ev) (v') (x : EState Sid Auth WId UId)
    (P?) : (finVal o r ev v' x P?).ι = x.ι := by
  unfold Entelia.Engine.finVal; split
  · rfl
  · split <;> rfl

theorem iota_startVal (C : Conf Sid Auth WId UId) (x : EState Sid Auth WId UId) (o : Origin WId UId)
    (r ev) : (startVal C x o r ev).ι = x.ι := by
  unfold Entelia.Engine.startVal
  exact iota_loop _ _ (fun x a => iota_finVal _ _ _ _ _ _)

theorem iota_afterCommit (C : Conf Sid Auth WId UId) (x : EState Sid Auth WId UId) (applied ρ)
    (o : Origin WId UId) (r ev v' P) : (afterCommit C x applied ρ o r ev v' P).ι = x.ι := by
  unfold Entelia.Engine.afterCommit
  split
  · split
    · rfl
    · split <;> rfl
  · split
    · exact iota_startVal C x o r ev
    · split <;> rfl

theorem iota_finCtx (k : WId) (x : EState Sid Auth WId UId) (D?) : (finCtx k x D?).ι = x.ι := by
  unfold Entelia.Engine.finCtx; split <;> rfl

theorem iota_finRestore (i κ) (l : UId) (x : EState Sid Auth WId UId) (t?) :
    (finRestore i κ l x t?).ι = x.ι := by
  unfold Entelia.Engine.finRestore; split <;> rfl

set_option hygiene false in
macro "iota_close" : tactic => `(tactic| first
  | rfl
  | exact iota_startVal C _ _ _ _
  | exact iota_foldl_say _ _ _
  | exact iota_loop _ _ (fun x a => iota_finRestore _ _ _ x a)
  | exact iota_loop _ _ (fun x a => iota_foldl_say _ _ _)
  | exact iota_loop _ _ (fun x a => iota_finCtx _ x a)
  | exact iota_loop _ _ (fun x a => iota_finVal _ _ _ _ x a))

theorem iota_respond (C : Conf Sid Auth WId UId) (x : EState Sid Auth WId UId)
    (π : Purpose Sid Auth WId UId) (ρ applied) : (respond C x π ρ applied).ι = x.ι := by
  cases π with
  | commit o r ev v' P => exact iota_afterCommit C x _ _ o r ev v' P
  | probe o r ev v' P => exact iota_afterCommit C x _ _ o r ev v' P
  | _ =>
    simp only [Entelia.Engine.respond, EState.fresh]
    repeat' split
    all_goals iota_close

theorem iota_handle (C : Conf Sid Auth WId UId) (x : EState Sid Auth WId UId) (e) :
    (handle C x e).ι = x.ι := by
  unfold Entelia.Engine.handle
  split
  · split
    · rename_i π x1 hp
      have : x1.ι = x.ι := by
        unfold Entelia.Engine.takePend at hp
        split at hp
        · split at hp
          · cases hp; rfl
          · cases hp
        · cases hp
      unfold Entelia.Engine.onResp
      split <;> (rw [iota_respond]; exact this)
    · rfl
  all_goals try simp only [EState.fresh]
  all_goals (repeat' split) <;> iota_close

theorem iota_act (C : Conf Sid Auth WId UId) (x : EState Sid Auth WId UId) (ch : Choice WId) :
    (act C x ch).ι = x.ι := by
  cases ch with
  | dispatch a k => exact iota_loop _ _ (fun x a => iota_finCtx _ x a)
  | recover t =>
    simp only [Entelia.Engine.act]
    split
    · split <;> rfl
    · rfl
  | _ => rfl

end Entelia.Engine

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

theorem LF.anti {Src Src' : Key → Val Sid Auth WId UId → Prop} {x : EState Sid Auth WId UId}
    (hs : ∀ k w, Src' k w → Src k w) (h : LF Src x) : LF Src' x :=
  ⟨fun k w v h' hk => h.src k w v (hs k w h') hk,
   fun k w hw => ⟨(h.out k w hw).1, fun w' hw' => (h.out k w hw).2 w' (hw'.imp_left (hs k w'))⟩,
   h.pend,
   fun e he o r ev v' rs hv => ⟨fun w h' => (h.val e he o r ev v' rs hv).1 w (hs _ w h'),
     (h.val e he o r ev v' rs hv).2⟩⟩

theorem LF.init (Src : Key → Val Sid Auth WId UId → Prop) (ι : Nat)
    (hs : ∀ k w v, Src k w → k.fid = some v → v.1 < ι) :
    LF Src (EState.init (Sid := Sid) (Auth := Auth) (WId := WId) (UId := UId) ι) := by
  refine ⟨fun k w v h hk => .inl (hs k w v h hk), ?_, ?_, ?_⟩
  · intro k w ⟨_, _, _, _, h, _⟩; simp [EState.init] at h
  · intro e he; simp [EState.init] at he
  · intro e he; simp [EState.init] at he

/-! ## The system invariant along a run -/

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

/-- The sources of a deletable key along run `tr` at state `d`: its values in the Store states
    of the run, and the values Engine requests in flight write to it. -/
def Src (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)) (k : Key)
    (w : Val Sid Auth WId UId) : Prop :=
  k.fid.isSome ∧ ((∃ d₁ ∈ tr, d₁.s k = some w) ∨
    ∃ p ∈ d.n, p.src = .mach .engine ∧ ∃ t T, p.body = .req t T ∧ (k, some w) ∈ T.W)

/-- The freshness invariant at state `d` of run `tr`. -/
structure FJ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)) : Prop where
  agree : ∀ k w w', Src C W U tr d k w → Src C W U tr d k w' → w = w'
  down : d.p .engine = none → ∀ k w v, Src C W U tr d k w → k.fid = some v → v.1 ≤ d.inc .engine
  eng : ∀ x : EState Sid Auth WId UId, d.p .engine = some x →
    x.ι = d.inc .engine ∧ LF (Src C W U tr d) x

theorem FJ.sub {tr tr' : List (SysState (runtime C W U))} {d d' : SysState (runtime C W U)}
    (h : FJ C W U tr d) (hs : ∀ k w, Src C W U tr' d' k w → Src C W U tr d k w)
    (hp : d'.p .engine = d.p .engine) (hi : d'.inc .engine = d.inc .engine) : FJ C W U tr' d' := by
  refine ⟨fun k w w' h1 h2 => h.agree k w w' (hs k w h1) (hs k w' h2), ?_, ?_⟩
  · intro hn k w v h1 hk; rw [hi]; exact h.down (by rw [← hp]; exact hn) k w v (hs k w h1) hk
  · intro x hx
    obtain ⟨h1, h2⟩ := h.eng x (by rw [← hp]; exact hx)
    exact ⟨by rw [hi]; exact h1, h2.anti hs⟩

theorem FJ.step {tr : List (SysState (runtime C W U))} {d d' : SysState (runtime C W U)}
    (hdt : d ∈ tr) (h : FJ C W U tr d) (hst : Step (runtime C W U) d d') :
    FJ C W U (d' :: tr) d' := by
  -- History: a Store state equal to `d`'s adds no source.
  have hist : ∀ (d₂ : SysState (runtime C W U)), d₂.s = d.s → ∀ k w,
      (∃ d₁ ∈ d₂ :: tr, d₁.s k = some w) → ∃ d₁ ∈ tr, d₁.s k = some w := by
    intro d₂ hs k w ⟨d₁, hd₁, hw⟩
    simp only [List.mem_cons] at hd₁
    rcases hd₁ with rfl | hd₁
    · exact ⟨d, hdt, by rw [← hs]; exact hw⟩
    · exact ⟨d₁, hd₁, hw⟩
  -- Sources at a state with `d`'s Store and a network included in `d`'s.
  have same : ∀ (d₂ : SysState (runtime C W U)), d₂.s = d.s → (∀ p ∈ d₂.n, p ∈ d.n) →
      ∀ k w, Src C W U (d₂ :: tr) d₂ k w → Src C W U tr d k w := by
    intro d₂ hs hn k w ⟨hk, hw⟩
    rcases hw with hw | ⟨p, hp, hsrc, t, T, hb, hw⟩
    · exact ⟨hk, .inl (hist d₂ hs k w hw)⟩
    · exact ⟨hk, .inr ⟨p, hn p hp, hsrc, t, T, hb, hw⟩⟩
  cases hst with
  | @«local» i x x' hx ht =>
    have hs := same { d with p := upd d.p i (some x') } rfl (fun p hp => hp)
    by_cases hi : Mid.engine = i
    · subst hi
      have h0 := h.eng x hx
      refine ⟨fun k w w' h1 h2 => h.agree k w w' (hs k w h1) (hs k w' h2), ?_, ?_⟩
      · intro hn; dsimp only at hn; rw [upd_same] at hn; cases hn
      · intro y hy
        dsimp only at hy; rw [upd_same] at hy; cases hy
        rcases ht with ⟨i₁, e, i₂, hin, rfl⟩ | ⟨ch, rfl⟩
        · exact ⟨(iota_handle C _ e).trans h0.1, ((h0.2.inbox _).handle C e).anti hs⟩
        · exact ⟨(iota_act C x ch).trans h0.1, (h0.2.act C ch).anti hs⟩
    · exact h.sub C W U hs (by dsimp only; rw [upd_ne _ _ hi]) rfl
  | @send i x x' a c hx ht =>
    by_cases hi : Mid.engine = i
    · subst hi
      obtain ⟨o₁, o₂, hout, rfl⟩ := ht
      obtain ⟨hι, hL⟩ := h.eng x hx
      -- A new source is a queued write of the Engine.
      have hs' : ∀ (d₂ : SysState (runtime C W U)), d₂.s = d.s →
          d₂.n = ⟨.mach .engine, a, c⟩ :: d.n → ∀ k w, Src C W U (d₂ :: tr) d₂ k w →
          Src C W U tr d k w ∨ OutW x k w := by
        intro d₂ h2 h3 k w ⟨hk, hw⟩
        rcases hw with hw | ⟨p, hp, hsrc, t, T, hb, hw⟩
        · exact .inl ⟨hk, .inl (hist _ h2 k w hw)⟩
        · rw [h3] at hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · simp only at hb; subst hb
            exact .inr ⟨hk, a, t, T, by rw [hout]; simp, hw⟩
          · exact .inl ⟨hk, .inr ⟨p, hp, hsrc, t, T, hb, hw⟩⟩
      have hsub : ∀ k w, OutW { x with out := o₁ ++ o₂ } k w → OutW x k w := by
        intro k w ⟨hk, a', t, T, hm, hw⟩
        exact ⟨hk, a', t, T, by rw [hout]; exact mem_of_mem_drop hm, hw⟩
      refine ⟨?_, ?_, ?_⟩
      · intro k w w' h1 h2
        rcases hs' _ (by rfl) (by rfl) k w h1 with h1 | h1 <;> rcases hs' _ (by rfl) (by rfl) k w' h2 with h2 | h2
        · exact h.agree k w w' h1 h2
        · exact ((hL.out k w' h2).2 w (.inl h1))
        · exact ((hL.out k w h1).2 w' (.inl h2)).symm
        · exact ((hL.out k w h1).2 w' (.inr h2)).symm
      · intro hn; dsimp only at hn; rw [upd_same] at hn; cases hn
      · intro y hy
        dsimp only at hy; rw [upd_same] at hy; cases hy
        refine ⟨hι, ?_, ?_, hL.pend, ?_⟩
        · intro k w v h1 hk
          rcases hs' _ (by rfl) (by rfl) k w h1 with h1 | h1
          · exact hL.src k w v h1 hk
          · obtain ⟨⟨v', hk', hb⟩, -⟩ := hL.out k w h1
            rw [hk] at hk'; cases hk'; exact hb
        · intro k w hw
          obtain ⟨h1, h2⟩ := hL.out k w (hsub k w hw)
          refine ⟨h1, fun w' hw' => h2 w' ?_⟩
          rcases hw' with hw' | hw'
          · exact hs' _ (by rfl) (by rfl) k w' hw'
          · exact .inr (hsub k w' hw')
        · intro e he o r ev v' rs hv
          obtain ⟨h1, h2⟩ := hL.val e he o r ev v' rs hv
          refine ⟨fun w hw => ?_, fun w hw => h2 w (hsub _ w hw)⟩
          rcases hs' _ (by rfl) (by rfl) _ w hw with hw | hw
          · exact h1 w hw
          · exact h2 w hw
    · refine h.sub C W U ?_ (by dsimp only; rw [upd_ne _ _ hi]) rfl
      intro k w ⟨hk, hw⟩
      rcases hw with hw | ⟨p, hp, hsrc, t, T, hb, hw⟩
      · exact ⟨hk, .inl (hist _ (by rfl) k w hw)⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact absurd (Addr.mach.inj hsrc) (Ne.symm hi)
        · exact ⟨hk, .inr ⟨p, hp, hsrc, t, T, hb, hw⟩⟩
  | @recv j y y' a c n₁ n₂ hnet hy ht =>
    have hs := same { d with p := upd d.p j (some y'), n := n₁ ++ n₂ } rfl
      (fun p hp => by rw [hnet]; exact mem_of_mem_drop hp)
    by_cases hj : Mid.engine = j
    · subst hj
      obtain ⟨hι, hL⟩ := h.eng y hy
      subst ht
      refine ⟨fun k w w' h1 h2 => h.agree k w w' (hs k w h1) (hs k w' h2), ?_, ?_⟩
      · intro hn; dsimp only at hn; rw [upd_same] at hn; cases hn
      · intro z hz
        dsimp only at hz; rw [upd_same] at hz; cases hz
        exact ⟨hι, (hL.inbox _).anti hs⟩
    · exact h.sub C W U hs (by dsimp only; rw [upd_ne _ _ hj]) rfl
  | @store i t T n₁ n₂ hnet ha =>
    have hi : i = .engine := ha
    subst hi
    refine h.sub C W U ?_ rfl rfl
    intro k w ⟨hk, hw⟩
    rcases hw with ⟨d₁, hd₁, hw⟩ | ⟨p, hp, hsrc, t', T', hb, hw⟩
    · simp only [List.mem_cons] at hd₁
      rcases hd₁ with rfl | hd₁
      · change T.apply d.s k = some w at hw
        unfold Txn.apply at hw
        split at hw
        · rcases update_cases d.s T.W k with hu | ⟨v, hv, hu⟩
          · rw [hu] at hw; exact ⟨hk, .inl ⟨d, hdt, hw⟩⟩
          · rw [hu] at hw; subst hw
            exact ⟨hk, .inr ⟨⟨.mach .engine, .store, .req t T⟩, by rw [hnet]; simp, rfl, t, T, rfl, hv⟩⟩
        · exact ⟨hk, .inl ⟨d, hdt, hw⟩⟩
      · exact ⟨hk, .inl ⟨d₁, hd₁, hw⟩⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hsrc
      · exact ⟨hk, .inr ⟨p, by rw [hnet]; exact mem_of_mem_drop hp, hsrc, t', T', hb, hw⟩⟩
  | @denied i t T n₁ n₂ hnet _ =>
    refine h.sub C W U ?_ rfl rfl
    intro k w ⟨hk, hw⟩
    rcases hw with hw | ⟨p, hp, hsrc, t', T', hb, hw⟩
    · exact ⟨hk, .inl (hist _ (by rfl) k w hw)⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hsrc
      · exact ⟨hk, .inr ⟨p, by rw [hnet]; exact mem_of_mem_drop hp, hsrc, t', T', hb, hw⟩⟩
  | @loss m n₁ n₂ hnet =>
    exact h.sub C W U (same _ rfl (fun p hp => by rw [hnet]; exact mem_of_mem_drop hp)) rfl rfl
  | @dup m n₁ n₂ hnet =>
    refine h.sub C W U (same _ rfl ?_) rfl rfl
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rw [hnet]; simp
    · exact hp
  | @crash i x hx =>
    have hs := same { d with p := upd d.p i none } rfl (fun p hp => hp)
    by_cases hi : Mid.engine = i
    · subst hi
      obtain ⟨hι, hL⟩ := h.eng x hx
      refine ⟨fun k w w' h1 h2 => h.agree k w w' (hs k w h1) (hs k w' h2), ?_, ?_⟩
      · intro _ k w v h1 hk
        have := hL.src k w v (hs k w h1) hk
        unfold EState.below at this
        show v.1 ≤ d.inc .engine
        rw [← hι]
        rcases this with h1 | ⟨h1, -⟩
        · exact Nat.le_of_lt h1
        · exact Nat.le_of_eq h1
      · intro y hy; dsimp only at hy; rw [upd_same] at hy; cases hy
    · exact h.sub C W U hs (by dsimp only; rw [upd_ne _ _ hi]) rfl
  | @restart i hx =>
    by_cases hi : Mid.engine = i
    · subst hi
      refine ⟨fun k w w' h1 h2 => h.agree k w w' ((same _ (by rfl) (by intro p hp; exact hp)) k w h1) ((same _ (by rfl) (by intro p hp; exact hp)) k w' h2), ?_, ?_⟩
      · intro hn; dsimp only at hn; rw [upd_same] at hn; cases hn
      · intro y hy
        dsimp only at hy; rw [upd_same] at hy; cases hy
        refine ⟨by simp [upd']; rfl, LF.init _ _ ?_⟩
        intro k w v h1 hk
        have := h.down hx k w v ((same _ (by rfl) (by intro p hp; exact hp)) k w h1) hk
        show v.1 < d.inc .engine + 1
        omega
    · exact h.sub C W U (same _ (by rfl) (by intro p hp; exact hp)) (by dsimp only; rw [upd_ne _ _ hi])
        (by simp only [upd']; rw [if_neg hi])

/-- In the genesis Store the only deletable key is the genesis version. -/
theorem genesis_fid (idx0 : Option NodeId) (cache0 : List (Nat × Node Sid Auth)) (k : Key)
    (v : Id) (hk : k.fid = some v)
    (hs : genesisStore (WId := WId) (UId := UId) idx0 cache0 k ≠ none) : v = genesisId := by
  cases k with
  | ver v₀ =>
    simp only [Key.fid, Option.some.injEq] at hk; subst hk
    by_cases hv : v₀ = genesisId
    · exact hv
    · exfalso; apply hs
      simp only [genesisStore, List.cons_append, update, reduceCtorEq, ite_false,
        Key.ver.injEq, hv, List.nil_append]
      rw [update_map_frame _ _ _ _ (by simp)]
  | obj o =>
    exfalso; apply hs
    simp only [genesisStore, List.cons_append, update, reduceCtorEq, ite_false, List.nil_append]
    rw [update_map_frame _ _ _ _ (by simp)]
  | _ => simp [Key.fid] at hk

/-- The freshness invariant holds along every run. -/
theorem FJ.trace : ∀ (tr : List (SysState (runtime C W U))) d, Trace (runtime C W U) tr →
    tr.head? = some d → FJ C W U tr d := by
  intro tr
  induction tr with
  | nil => intro d h; exact absurd h id
  | cons d' rest ih =>
    intro d htr hh
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst d'
    cases rest with
    | nil =>
      have h0 : d = SysState.init (runtime C W U) := htr
      subst h0
      have hsrc : ∀ k w, Src C W U [SysState.init (runtime C W U)] (SysState.init (runtime C W U)) k w →
          (SysState.init (runtime C W U)).s k = some w := by
        intro k w ⟨_, hw⟩
        rcases hw with ⟨d₁, hd₁, hw⟩ | ⟨p, hp, -⟩
        · simp only [List.mem_singleton] at hd₁; subst hd₁; exact hw
        · simp [SysState.init] at hp
      refine ⟨fun k w w' h1 h2 => ?_, fun hn => by simp [SysState.init] at hn, ?_⟩
      · have := (hsrc k w h1).symm.trans (hsrc k w' h2); cases this; rfl
      · intro x hx
        simp only [SysState.init] at hx; cases hx
        refine ⟨rfl, ⟨?_, ?_, ?_, ?_⟩⟩
        · intro k w v h1 hk
          have hv := genesis_fid C.idx0 C.cache0 k v hk (by
            have := hsrc k w h1; simp only [SysState.init, runtime] at this; rw [this]; simp)
          subst hv; exact .inr ⟨rfl, Nat.zero_lt_one⟩
        · intro k w ⟨_, _, _, _, h, _⟩; cases h
        · intro e he; cases he
        · intro e he; cases he
    | cons d₀ rest' =>
      obtain ⟨hst, htr'⟩ := htr
      exact (ih d₀ htr' rfl).step C W U (List.mem_cons_self ..) hst

/-- Versions and objects never change value along a run: wherever a deletable key is present
    in two Store states of a run, it has the same value. -/
theorem fid_agree (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U))
    (htr : Trace (runtime C W U) tr) (hh : tr.head? = some d) (k : Key) (hk : k.fid.isSome)
    (d₁ d₂ : SysState (runtime C W U)) (h₁ : d₁ ∈ tr) (h₂ : d₂ ∈ tr) (w w' : Val Sid Auth WId UId)
    (hw : d₁.s k = some w) (hw' : d₂.s k = some w') : w = w' :=
  (FJ.trace C W U tr d htr hh).agree k w w' ⟨hk, .inl ⟨d₁, h₁, hw⟩⟩ ⟨hk, .inl ⟨d₂, h₂, hw'⟩⟩

end System

end Entelia.Engine
