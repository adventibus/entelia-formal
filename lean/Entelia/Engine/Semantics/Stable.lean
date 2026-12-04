/-
  Entelia Engine — abstract semantics: input extension stability
  Source: `spec/engine.md` E10.5 (A-T5, A-T7), E10.8 (S7 item 1).

  `arrival_commit` (Arrival) assumed that the Kernel admits a result at the state after an
  arrival. This module proves it, for ordinary results and ordinary arrivals:
  - an ordinary commit of another executor `b` extends the inputs of every other executor `a`
    (`InputExt`): `a`'s private data is unchanged, every endpoint `a` owns stays `a`'s, and its
    incoming payload only grows (`ord_inputExt`);
  - an ordinary result committed at `k` commits again at any state `k'` that extends its
    executor's inputs, keeps its authority and instantiates it the same way (`ord_stable`).
    Its reads are rebuilt from the current payloads: each residual grows by what arrived. The
    computation step and the writes are the same, and so is the record;
  - so a running attempt whose result commits before an ordinary arrival commits after it, and
    the Engine's check accepts it there (`arrival_commit_ord`), with no hypothesis on the state
    after the arrival but the instantiation.

  Not claimed for other kinds: a move, a close, a provision or a binding changes ownership,
  channels or registrations, and authority kinds read the journal in ways an arrival changes.
  A request sent through an endpoint (`via`) writes a message naming this commit's reference,
  so its computation step changes with the commit's position; it is excluded too.
-/

import Entelia.Engine.Semantics.Arrival

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel

section Generic

variable {U E C Sid Auth Name : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop}

/-- `Inc(M, p) = c`: the incoming payload of live endpoint `p` is `c`. -/
def Inc (M : RawState4 U E C) (p : Ref E) (c : C) : Prop :=
  ∃ hp : p.chan ∈ M.1.L, M.1.h (Endpoint.dual ⟨p, hp⟩) = c

/-- `M'` extends `a`'s inputs in `M`: `a`'s private data is the same, every endpoint `a` owns is
    still `a`'s, and its incoming payload has grown. -/
def InputExt (M M' : RawState4 U E C) (a : U) : Prop :=
  M'.2.lookup a = M.2.lookup a ∧
  ∀ p, Owns M a p → Owns M' a p ∧ ∀ c, Inc M p c → ∃ v, Inc M' p (c + v)

theorem inc_of_mem {M : RawState4 U E C} {p : Ref E} (hp : p.chan ∈ M.1.L) :
    Inc M p (M.1.h (Endpoint.dual ⟨p, hp⟩)) := ⟨hp, rfl⟩

theorem present_ext {M M' : RawState4 U E C} {a : U} (h : InputExt M M' a) {p : Ref E} {v : C}
    (ho : Owns M a p) (hv : Present M p v) : Present M' p v := by
  obtain ⟨hp, u, hu⟩ := hv
  obtain ⟨-, hgrow⟩ := h.2 p ho
  obtain ⟨w, hp', hw⟩ := hgrow _ ⟨hp, hu⟩
  refine ⟨hp', u + w, ?_⟩
  rw [hw, CommMonoid.add_assoc, CommMonoid.add_comm v w, ← CommMonoid.add_assoc]

/-! ### Reads, computations and writes of another executor -/

/-- Reads of a selection owned by `b` leave the incoming payload of an endpoint of `a ≠ b`. -/
theorem reads_inc {a b : U} {p : Ref E} {V : IO E C} {reads : List (TStep U E C)}
    (hR : ReadsFor V reads) :
    ∀ (M : RawState4 U E C), LegalPath ℓ M reads → (∀ x ∈ V, Owns M b x.1) → Owns M a p →
    a ≠ b → ∀ c, Inc M p c → Inc (applyPath M reads) p c := by
  induction hR with
  | nil => exact fun _ _ _ _ _ _ h => h
  | @cons x t V reads hx _ ih =>
    intro M hl hV hp hab c hc
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨⟨hx1, -, d, hd⟩, hl'⟩ := hl
    obtain ⟨_, hxo⟩ := hV x (List.mem_cons_self ..)
    have hown : M.1.o (Endpoint.dual (⟨x.1.dual, hx1⟩ : Endpoint M.1.L)) = b := by
      rw [← hxo]; exact owner_congr (Ref.dual_dual x.1) _ _
    have hd' : M.2.lookup b = some d := by rw [← hown]; exact hd
    have hM : apply M (.read x.1.dual u x.2) =
        (M.1.updatePayload ⟨x.1.dual, hx1⟩ u, M.2.insert b (d + x.2)) :=
      apply_read' hx1 hown hd'
    apply ih _ hl'
    · intro z hz; rw [hM]; exact hV z (List.mem_cons_of_mem _ hz)
    · rw [hM]; exact hp
    · exact hab
    · obtain ⟨hpL, hpc⟩ := hc
      rw [hM]
      refine ⟨hpL, ?_⟩
      have hne : (Endpoint.dual (⟨p, hpL⟩ : Endpoint M.1.L)) ≠ ⟨x.1.dual, hx1⟩ := by
        intro h
        have h1 : p = x.1 := Ref.dual_injective (congrArg Subtype.val h)
        subst h1
        obtain ⟨hq, hqo⟩ := hp
        exact hab (hqo.symm.trans hxo)
      simp only [SharedState.updatePayload, hne, ↓reduceIte]
      exact hpc

/-- Writes add to incoming payloads. -/
theorem writes_inc {p : Ref E} (base : C) :
    ∀ (W : IO E C) (M : RawState4 U E C), LegalPath ℓ M (writesFrom base W) →
    ∀ c, Inc M p c → ∃ v, Inc (applyPath M (writesFrom base W)) p (c + v)
  | [], M, _, c, hc => ⟨0, by rw [CommMonoid.add_zero]; exact hc⟩
  | (q, v) :: rest, M, ⟨⟨hq, _⟩, hl⟩, c, ⟨hpL, hpc⟩ => by
    have hM : apply M (.write q (base + outSum rest) v) =
        (M.1.updatePayload ⟨q, hq⟩ (M.1.h ⟨q, hq⟩ + v),
          M.2.insert (M.1.o ⟨q, hq⟩) (base + outSum rest)) := apply_write hq
    by_cases he : (Endpoint.dual (⟨p, hpL⟩ : Endpoint M.1.L)) = ⟨q, hq⟩
    · have h1 : Inc (apply M (.write q (base + outSum rest) v)) p (c + v) := by
        rw [hM]
        refine ⟨hpL, ?_⟩
        simp only [SharedState.updatePayload, he, ↓reduceIte]
        rw [← he, hpc]
      obtain ⟨w, hw⟩ := writes_inc base rest _ hl _ h1
      exact ⟨v + w, by rw [← CommMonoid.add_assoc]; exact hw⟩
    · have h1 : Inc (apply M (.write q (base + outSum rest) v)) p c := by
        rw [hM]
        refine ⟨hpL, ?_⟩
        simp only [SharedState.updatePayload, he, ↓reduceIte]
        exact hpc
      exact writes_inc base rest _ hl _ h1

/-- Reads of a selection owned by `a` add the selected values to `a`'s private data. -/
def readSum (y : C) (V : IO E C) : C := V.foldl (fun acc x => acc + x.2) y

theorem reads_val {a : U} {V : IO E C} {reads : List (TStep U E C)} (hR : ReadsFor V reads) :
    ∀ (M : RawState4 U E C) (y : C), LegalPath ℓ M reads → (∀ x ∈ V, Owns M a x.1) →
    M.2.lookup a = some y → (applyPath M reads).2.lookup a = some (readSum y V) := by
  induction hR with
  | nil => exact fun _ _ _ _ h => h
  | @cons x t V reads hx _ ih =>
    intro M y hl hV hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨⟨hx1, -, d, hd⟩, hl'⟩ := hl
    obtain ⟨_, hxo⟩ := hV x (List.mem_cons_self ..)
    have hown : M.1.o (Endpoint.dual (⟨x.1.dual, hx1⟩ : Endpoint M.1.L)) = a := by
      rw [← hxo]; exact owner_congr (Ref.dual_dual x.1) _ _
    have hM : apply M (.read x.1.dual u x.2) =
        (M.1.updatePayload ⟨x.1.dual, hx1⟩ u, M.2.insert a (y + x.2)) :=
      apply_read' hx1 hown hy
    exact ih _ (y + x.2) hl' (fun z hz => by rw [hM]; exact hV z (List.mem_cons_of_mem _ hz))
      (by rw [hM]; simp)

/-- A plain path of `b`: reads of `b`'s selection, one computation, writes of `b`'s outputs.
    It extends the inputs of every other executor. -/
theorem plain_inputExt {M : RawState4 U E C} {a b : U} {V W : IO E C} {reads : List (TStep U E C)}
    {base : C} (hR : ReadsFor V reads) (hV : ∀ x ∈ V, Owns M b x.1) (hW : ∀ x ∈ W, Owns M b x.1)
    (hl : LegalPath ℓ M (reads ++ [.comp b (base + outSum W)] ++ writesFrom base W)) (hab : a ≠ b) :
    InputExt M (applyPath M (reads ++ [.comp b (base + outSum W)] ++ writesFrom base W)) a := by
  have hq : ∀ t ∈ reads ++ [.comp b (base + outSum W)] ++ writesFrom base W, Quiet t := by
    intro t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | rfl) | ht
    · exact quiet_reads hR t ht
    · exact quiet_comp _ _
    · exact quiet_writes _ _ t ht
  refine ⟨?_, fun p hp => ⟨owns_quiet hl hq hp, fun c hc => ?_⟩⟩
  · rw [plain_core hR hV hW hl]; simp [hab]
  · obtain ⟨hl12, hl3⟩ := legalPath_split hl
    obtain ⟨hl1, -⟩ := legalPath_split hl12
    have h1 := reads_inc hR M hl1 hV hp hab c hc
    have h2 : Inc (applyPath (applyPath M reads) [.comp b (base + outSum W)]) p c := h1
    rw [applyPath_append] at hl3
    rw [applyPath_append, applyPath_append]
    exact writes_inc base W _ hl3 c h2

local notation "KSt" => KState U E C Sid Auth Name
local notation "KM" => KernelModel U E C Sid Auth Name
local notation "Res" => Result E Sid Auth Name C
local notation "Env" => Envelope Sid Auth C

/-- The witness of an ordinary commit is a plain path of its initiator. -/
theorem ord_plain {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List (TStep U E C)} {req}
    (hgen : GenAdm K k r a d) (hadm : AdmKind K k r a d) (hR : Realize K k r a d w)
    (hk : r.kind = .ord req) :
    ∃ reads W', ReadsFor r.V reads ∧ (∀ x ∈ W', Owns k.M a x.1) ∧
      (req.bind (·.via) = none → W' = r.W) ∧
      w = reads ++ [.comp a (K.enc { d with b := r.b' } + outSum W')] ++
        writesFrom (K.enc { d with b := r.b' }) W' := by
  have hW := hgen.2.2.2.2.1
  have hvia : ∀ decl, req = some decl → ∀ p, decl.via = some p → Owns k.M a p := by
    unfold AdmKind at hadm; rw [hk] at hadm; exact hadm.2
  unfold Realize at hR; rw [hk] at hR
  obtain ⟨W', ⟨reads, hRd, rfl⟩, hW'⟩ := hR
  refine ⟨reads, W', hRd, ?_, ?_, rfl⟩
  · rcases req with _ | ⟨_ | p, op⟩
    · rw [hW']; exact hW
    · rw [hW']; exact hW
    · rw [hW']; exact owned_append hW (hvia _ rfl p rfl)
  · intro hn
    rcases req with _ | ⟨_ | p, op⟩
    · exact hW'
    · exact hW'
    · cases hn

/-- An ordinary commit of another executor extends the inputs of every executor but its
    initiator. With an injective encoding, an executor whose envelope has another creation
    reference is not the initiator. -/
theorem ord_inputExt {K : KM} (henc : Function.Injective K.enc) {k k' : KSt} {rb : Res} {req}
    (hb : CommitOf K k rb k') (hk : (inst K k rb).kind = .ord req) {a : U} {d : Env}
    (ha : EnvAt K k.M a d) (hne : d.cre ≠ rb.cre) : InputExt k.M k'.M a := by
  cases hb with
  | @mk b db w γ hgen hadm hR hL hRec =>
    obtain ⟨reads, W', hRd, hW', -, rfl⟩ := ord_plain hgen hadm hR hk
    have hab : a ≠ b := by
      rintro rfl
      have : d = db := henc (Option.some.inj (ha.symm.trans hgen.1))
      subst this
      exact hne hgen.2.1
    exact plain_inputExt hRd (fun x hx => (hgen.2.2.2.1 x hx).1) hW' hL hab

local notation "Rec" => Record U E Sid Auth Name C

theorem getElem?_app {α : Type} {J l : List α} {i : Nat} {x : α} (h : J[i]? = some x) :
    (J ++ l)[i]? = some x := by
  have hi : i < J.length := by
    rcases Nat.lt_or_ge i J.length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at h; cases h
  rw [List.getElem?_append_left hi]; exact h

/-- Authority survives appending a record that revokes nothing. -/
theorem authorized_app {K : KM} {J : List Rec} {rec : Rec} {cre : CreRef} {x : Action Sid Name}
    (hrv : ∀ g, rec.r.kind ≠ .revoke g) (h : Authorized K J cre x) :
    Authorized K (J ++ [rec]) cre x := by
  obtain ⟨gid, α, hH, hU, hp⟩ := h
  refine ⟨gid, α, ?_, ?_, hp⟩
  · rcases hH with h0 | ⟨g, rfl, i, r₀, hi, hg, hk⟩ | ⟨g, rq, s', rfl, ⟨i, r₀, hi, hg, hk⟩, ⟨j, r₁, rq', b0, hj, hk', hc⟩⟩
    · exact .inl h0
    · exact .inr (.inl ⟨g, rfl, i, r₀, getElem?_app hi, hg, hk⟩)
    · exact .inr (.inr ⟨g, rq, s', rfl, ⟨i, r₀, getElem?_app hi, hg, hk⟩,
        ⟨j, r₁, rq', b0, getElem?_app hj, hk', hc⟩⟩)
  · cases gid with
    | genesis _ => trivial
    | issued g =>
      rintro ⟨r₀, hm, hk⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact hU ⟨r₀, hm, hk⟩
      · rw [List.mem_singleton.mp hm] at hk; exact hrv g hk

theorem plain_alloc (κ : Kind E Sid Auth Name C) {V : IO E C} {reads : List (TStep U E C)}
    (hR : ReadsFor V reads) (a : U) (x base : C) (W : IO E C) :
    allocChans κ (reads ++ [.comp a x] ++ writesFrom base W) = [] := by
  rw [allocChans_append, allocChans_append, allocChans_reads κ hR, allocChans_writes]; rfl

/-- Input extension stability, Kernel level: an ordinary result committed at `k`, declaring no
    request through an endpoint, commits at any state `k'` that extends its executor's inputs,
    keeps its authority to operate, and instantiates it the same way. The witness at `k'` reads
    the same selection from the current payloads, so each residual includes what arrived; the
    computation step, the writes and the record are those of `k`. -/
theorem ord_stable {K : KM} {k k' k₁ : KSt} {r : Res} {req : Option (ReqDecl E Sid Name C)}
    (hc : CommitOf K k r k₁) (hk : (inst K k r).kind = .ord req)
    (hvia : ∀ decl, req = some decl → decl.via = none)
    (hinst : inst K k' r = inst K k r)
    (hext : ∀ a, Live K k.M r.cre a → InputExt k.M k'.M a)
    (hauth : Authorized K k.J r.cre .operate → Authorized K k'.J r.cre .operate) :
    ∃ k₂, CommitOf K k' r k₂ := by
  cases hc with
  | @mk a d w γ hgen hadm hR hL hRec =>
    obtain ⟨reads, W', hRd, -, hWeq, rfl⟩ := ord_plain hgen hadm hR hk
    have hWr : W' = (inst K k r).W := hWeq (by
      rcases req with _ | decl
      · rfl
      · simp [hvia decl rfl])
    subst hWr
    have hx : InputExt k.M k'.M a := hext a ⟨d, hgen.1, hgen.2.1⟩
    obtain ⟨hlook, hown⟩ := hx
    generalize hr₀ : inst K k r = r₀ at *
    have hV := hgen.2.2.2.1
    have hW := hgen.2.2.2.2.1
    -- generic admissibility at `k'`
    have hgen' : GenAdm K k' r₀ a d :=
      ⟨by unfold EnvAt; rw [hlook]; exact hgen.1, hgen.2.1, hgen.2.2.1,
        fun x hx => ⟨(hown _ (hV x hx).1).1, present_ext ⟨hlook, hown⟩ (hV x hx).1 (hV x hx).2⟩,
        fun x hx => (hown _ (hW x hx)).1, hgen.2.2.2.2.2⟩
    have hcre : r₀.cre = r.cre := by rw [← hr₀]; rfl
    have hadm' : AdmKind K k' r₀ a d := by
      unfold AdmKind at hadm ⊢; rw [hk] at hadm ⊢
      refine ⟨by rw [hcre] at hadm ⊢; exact hauth hadm.1, ?_⟩
      intro decl hd p hp; rw [hvia decl hd] at hp; cases hp
    -- the computation step at `k` reads `a`'s data after the selection
    obtain ⟨hl12, hl3⟩ := legalPath_split hL
    obtain ⟨hl1, hl2⟩ := legalPath_split hl12
    obtain ⟨dd, hdd, hℓ⟩ := hl2.1
    rw [reads_val hRd k.M _ hl1 (fun x hx => (hV x hx).1) hgen.1] at hdd
    cases hdd
    -- the same reads at `k'`, from the current payloads
    obtain ⟨reads', hRd', hL1', -, hOwn', -, -⟩ :=
      reads_path (ℓ := K.ℓ) (a := a) r₀.V k'.M hgen'.2.2.1 ⟨_, hgen'.1⟩ hgen'.2.2.2.1
    have hv' := reads_val hRd' k'.M _ hL1' (fun x hx => (hgen'.2.2.2.1 x hx).1) hgen'.1
    have hL' : LegalPath K.ℓ k'.M (reads' ++ [.comp a (K.enc { d with b := r₀.b' } + outSum r₀.W)] ++
        writesFrom (K.enc { d with b := r₀.b' }) r₀.W) := by
      refine legalPath_append (legalPath_append hL1' ⟨⟨_, hv', hℓ⟩, trivial⟩) ?_
      rw [applyPath_append]
      apply writes_path
      · intro x hx; exact hOwn' _ _ (hgen'.2.2.2.2.1 x hx)
      · show ((applyPath k'.M reads').2.insert a _).lookup a = _
        simp
    have hR' : Realize K k' r₀ a d (reads' ++ [.comp a (K.enc { d with b := r₀.b' } + outSum r₀.W)] ++
        writesFrom (K.enc { d with b := r₀.b' }) r₀.W) := by
      unfold Realize; rw [hk]
      refine ⟨r₀.W, ⟨reads', hRd', rfl⟩, ?_⟩
      rcases req with _ | ⟨_ | p, op⟩
      · rfl
      · rfl
      · cases hvia _ rfl
    have hRec' : RecOK K k' r₀ d (reads' ++ [.comp a (K.enc { d with b := r₀.b' } + outSum r₀.W)] ++
        writesFrom (K.enc { d with b := r₀.b' }) r₀.W) γ := by
      obtain ⟨h1, h2, h3⟩ := hRec
      refine ⟨by rw [h1, plain_alloc _ hRd, plain_alloc _ hRd'], ?_, ?_⟩
      · rw [hk] at h2 ⊢
        rcases req with _ | ⟨_ | p, op⟩
        · exact h2
        · obtain ⟨target, ht, h⟩ := h2
          refine ⟨target, ht, ?_⟩
          rcases h with h | ⟨p, b, hp, -⟩
          · exact .inl h
          · cases hp
        · cases hvia _ rfl
      · rw [hk] at h3 ⊢; exact h3
    subst hr₀
    rw [← hinst] at hgen' hadm' hR' hL' hRec'
    exact ⟨_, CommitOf.mk hgen' hadm' hR' hL' hRec'⟩

/-- What an ordinary commit changes: its initiator's private data, and one record appended,
    with no channel removed. -/
theorem ord_effect {K : KM} {k k' : KSt} {rb : Res} {req : Option (ReqDecl E Sid Name C)}
    (hb : CommitOf K k rb k') (hk : (inst K k rb).kind = .ord req) :
    ∃ (b : U) (db : Env) (rec : Rec), EnvAt K k.M b db ∧ db.cre = rb.cre ∧
      k'.M.2 = k.M.2.insert b (K.enc { db with b := (inst K k rb).b' }) ∧
      k'.J = k.J ++ [rec] ∧ rec.r = inst K k rb ∧ ∀ e, TStep.redc e ∉ rec.w := by
  cases hb with
  | @mk b db w γ hgen hadm hR hL hRec =>
    obtain ⟨reads, W', hRd, hW', -, rfl⟩ := ord_plain hgen hadm hR hk
    refine ⟨b, db, _, hgen.1, hgen.2.1,
      plain_core hRd (fun x hx => (hgen.2.2.2.1 x hx).1) hW' hL, rfl, rfl, ?_⟩
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | he
    · exact (quiet_reads hRd _ he).2 e rfl
    · cases he
    · exact (quiet_writes _ _ _ he).2 e rfl

/-- An ordinary commit keeps the envelopes of every executor other than its initiator's. -/
theorem ord_envSame {K : KM} (henc : Function.Injective K.enc) {k k' : KSt} {rb : Res}
    {req : Option (ReqDecl E Sid Name C)} (hb : CommitOf K k rb k')
    (hk : (inst K k rb).kind = .ord req) {cre : CreRef} (hne : rb.cre ≠ cre) :
    ∀ a d, d.cre = cre → (EnvAt K k.M a d ↔ EnvAt K k'.M a d) := by
  obtain ⟨b, db, -, hdb, hcre, h2, -⟩ := ord_effect hb hk
  intro a d hd
  by_cases hab : a = b
  · subst hab
    constructor
    · intro ha
      have : d = db := henc (Option.some.inj (ha.symm.trans hdb))
      subst this; exact absurd (hcre.symm.trans hd) hne
    · intro ha
      unfold EnvAt at ha; rw [h2] at ha
      have : { db with b := (inst K k rb).b' } = d := henc (Option.some.inj (by simpa using ha))
      rw [← this] at hd; exact absurd (hcre.symm.trans hd) hne
  · unfold EnvAt; rw [h2]; simp [hab]

end Generic

/-! ## A result computed before an ordinary arrival commits after it -/

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-- Input extension stability: a running attempt `A` has an ordinary result `r` (declaring no
    request through an endpoint) that its context covers at `k`, with a current stamp, and that
    the Kernel commits at `k`. Another executor commits an ordinary result from `k` to `k'`,
    possibly delivering values to `a`'s endpoints. If `r` is instantiated at `k'` as at `k`,
    then the Kernel commits `r` at `k'`, and the Engine's check accepts it there. No condition
    on `k'` is assumed: the envelope, the channels and the authority are kept by the arrival
    itself. -/
theorem arrival_commit_ord {K : KernelModel Id Id (Bag Sid Auth) Sid Auth Nat}
    {C : Conf Sid Auth WId UId} {adm evOK} {B : Nat}
    (hcomp : ChkComplete K C adm evOK B) (henc : Function.Injective K.enc)
    {k k' k₁ : KSt Sid Auth} {rb r : LRes Sid Auth} {A : LAtt Sid Auth WId} {ev : Ev}
    {reqb req : Option (ReqDecl Id Sid Nat (Bag Sid Auth))}
    (hv : Valid K k) (hv' : Valid K k')
    (hb : CommitOf K k rb k') (hbk : (inst K k rb).kind = .ord reqb) (hne : rb.cre ≠ A.job.1)
    (hs : StampAt K k A.job.1 A.job.2) (hcov : Covers K k A r) (hcre : r.cre = A.job.1)
    (hk : CommitOf K k r k₁) (hrk : (inst K k r).kind = .ord req)
    (hvia : ∀ decl, req = some decl → decl.via = none) (hinst : inst K k' r = inst K k r)
    (hadm : adm A.ctx r ev) (hev : evOK k' r ev) (hB : BoundedL B r) :
    (∃ k₂, CommitOf K k' r k₂) ∧ ∃ k₃, C.chk k' (some A) r ev = some k₃ := by
  obtain ⟨b, db, rec, -, -, -, hJ, hrec, hnoredc⟩ := ord_effect hb hbk
  have hext : ∀ a, Live K k.M r.cre a → InputExt k.M k'.M a := by
    rintro a ⟨d, ha, hd⟩
    exact ord_inputExt henc hb hbk ha (by rw [hd, hcre]; exact fun h => hne h.symm)
  have hauth : Authorized K k.J r.cre .operate → Authorized K k'.J r.cre .operate := by
    intro h; rw [hJ]
    refine authorized_app (fun g hg => ?_) h
    rw [hrec, hbk] at hg; cases hg
  obtain ⟨k₂, hk₂⟩ := ord_stable hk hrk hvia hinst hext hauth
  refine ⟨⟨k₂, hk₂⟩, arrival_commit hcomp hv hv' hb hne
    (ord_envSame henc hb hbk hne) ?_ hs hcov hcre hk₂ hadm hev hB⟩
  intro rec' hJ' pc _ hr
  rw [hJ] at hJ'
  have : rec = rec' := by simpa using hJ'
  subst this
  exact hnoredc _ hr

end Entelia.Engine.Semantics
