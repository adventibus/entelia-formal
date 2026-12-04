/-
  Entelia Engine — abstract semantics: bounded Engine control work (A-T6)
  Source: `spec/engine.md` E10.4 (control work per step), E10.5 (A-T6), E10.8 (S4).

  - **Per step** (`a_T6_step`): every Engine step (handling one inbox entry, or one scheduling
    choice) adds at most one Store request and at most `outB + 1` outbox entries in all
    (`Small`). It updates the pending map at one tag and removes one inbox entry. The checks it
    calls (`ctx`, `chk`, `restore`, `outbox`) cost what the `Cost` contract says; their cost is
    not part of this count.
  - **Validation rounds** (`a_T6_round`, `a_T6_round_act`): a validation round is the fixed
    sequence read → `chk` → commit request → response, three Engine steps and two Store round
    trips. A new round starts only on one of the following:
    - a `Result` received from a Worker;
    - the response to a commit request that did not apply (another commit or restore changed
      the head, or the condition failed), handled while the origin may still commit;
    - a User's `Send` or `Ack`, after its association is read;
    - a `recover` choice for a pending commit whose response may be lost.
    So the Engine's work for an attempt is `C_start + Σ C_val` over its rounds plus recovery,
    and every round beyond the first is caused by a conflicting commit or restore, a duplicated
    or resent message, or a recovery. No term depends on the Worker's computation: its steps
    change no Engine state (`a_T5_frame`).
-/

import Entelia.Engine.Semantics.Independence

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]


/-- An outbox entry is a Store request. -/
def isReq : (Addr (Mid WId UId) × RContent Sid Auth WId UId) → Bool
  | (_, .req _ _) => true
  | _ => false

variable (C : Conf Sid Auth WId UId)

/-! ## Per step: at most one request and `outB + 1` entries -/

/-- `x'` adds to `x`'s outbox at most `outB + 1` entries, at most one of them a request. -/
def Small (x x' : EState Sid Auth WId UId) : Prop :=
  ∃ l, x'.out = l ++ x.out ∧ l.length ≤ C.outB + 1 ∧ l.countP isReq ≤ 1

section Lemmas
variable {C} {x y : EState Sid Auth WId UId}

theorem small_refl (h : y.out = x.out) : Small C x y := ⟨[], by simp [h], by simp, by simp⟩

theorem small_req (h : y.out = x.out) (π) (T) : Small C x (y.req π T) :=
  ⟨[(.store, .req (y.ι, y.seq) T)], by simp [EState.req, h], by simp, by simp [isReq]⟩

theorem small_say (h : y.out = x.out) (j) (m : Msg Sid Auth) : Small C x (y.say j m) :=
  ⟨[(.mach j, .msg m)], by simp [EState.say, h], by simp, by simp [isReq]⟩

theorem fold_out (l : UId) (κ : Id) : ∀ (es : List (Nat × Blob)) (y : EState Sid Auth WId UId),
    ∃ L, (es.foldl (fun x e => x.say (.user l) (.deliver κ e.1 e.2)) y).out = L ++ y.out ∧
      L.length = es.length ∧ L.countP isReq = 0
  | [], y => ⟨[], by simp, rfl, rfl⟩
  | e :: es, y => by
    obtain ⟨L, h1, h2, h3⟩ := fold_out l κ es (y.say (.user l) (.deliver κ e.1 e.2))
    refine ⟨L ++ [(.mach (.user l), .msg (.deliver κ e.1 e.2))], ?_, ?_, ?_⟩
    · simp only [List.foldl_cons]; rw [h1]; simp [EState.say]
    · simp [h2]
    · simp [List.countP_append, h3, isReq]

theorem small_fold (h : y.out = x.out) (l : UId) (κ : Id) (es : List (Nat × Blob))
    (hes : es.length ≤ C.outB) :
    Small C x (es.foldl (fun x e => x.say (.user l) (.deliver κ e.1 e.2)) y) := by
  obtain ⟨L, h1, h2, h3⟩ := fold_out l κ es y
  exact ⟨L, by rw [h1, h], by omega, by omega⟩

theorem small_startVal (h : y.out = x.out) (o : Origin WId UId) (r ev) :
    Small C x (startVal y o r ev) := small_req h _ _

theorem small_failOrigin (h : y.out = x.out) (o : Origin WId UId) : Small C x (failOrigin y o) := by
  cases o
  · exact small_req h _ _
  · exact small_refl h

theorem small_okOrigin (h : y.out = x.out) (o : Origin WId UId) : Small C x (okOrigin y o) := by
  cases o with
  | worker => exact small_say h _ _
  | user =>
    simp only [okOrigin]; split
    · exact small_say h _ _
    · exact small_refl h

theorem small_afterCommit (h : y.out = x.out) (applied ρ) (o : Origin WId UId) (r ev) :
    Small C x (afterCommit y applied ρ o r ev) := by
  cases o <;> simp only [Semantics.afterCommit] <;> (repeat' split) <;>
    first | exact small_okOrigin h _ | exact small_startVal h _ _ _ | exact small_failOrigin h _

end Lemmas

set_option hygiene false in
macro "small_close" : tactic => `(tactic| first
  | exact small_refl h
  | exact small_req h _ _
  | exact small_say h _ _
  | exact small_req (by exact h) _ _
  | exact small_startVal h _ _ _
  | exact small_failOrigin h _
  | exact small_afterCommit h _ _ _ _ _)

theorem small_respond {x y : EState Sid Auth WId UId} (h : y.out = x.out) (π : Purpose Sid Auth WId UId) (ρ applied) :
    Small C x (respond C y π ρ applied) := by
  cases π with
  | out κ =>
    simp only [Semantics.respond]; split
    · split
      · exact small_fold h _ _ _ (by simp; omega)
      · exact small_refl h
    · exact small_refl h
  | _ =>
    simp only [Semantics.respond, Semantics.onVal, Semantics.EState.fresh]
    all_goals (repeat' split)
    all_goals first
      | small_close
      | exact small_req (y := { y with seq := _ }) h _ _

/-- A-T6, per step: handling one inbox entry adds at most one Store request and at most
    `outB + 1` outbox entries. -/
theorem small_handle (x : EState Sid Auth WId UId) (e : (Addr (Mid WId UId) × RContent Sid Auth WId UId)) : Small C x (handle C x e) := by
  rcases e with ⟨a, c⟩
  cases a with
  | store =>
    cases c with
    | resp t res =>
      simp only [Semantics.handle]
      split
      · rename_i π x1 hp
        have h1 : x1.out = x.out := by
          unfold Semantics.takePend at hp
          split at hp
          · split at hp
            · cases hp; rfl
            · cases hp
          · cases hp
        unfold Semantics.onResp
        split <;> exact small_respond C h1 _ _ _
      · exact small_refl rfl
    | _ => exact small_refl rfl
  | mach i =>
    cases c with
    | msg m =>
      cases i with
      | engine => exact small_refl rfl
      | worker k =>
        cases m <;> simp only [Semantics.handle]
        all_goals first | exact small_refl rfl | exact small_req rfl _ _
      | user l =>
        cases m <;> simp only [Semantics.handle, Semantics.EState.fresh]
        all_goals first
          | exact small_refl rfl
          | exact small_req rfl _ _
          | (split
             · exact small_req (y := { x with seq := _ }) rfl _ _
             · exact small_refl rfl)
    | _ => cases i <;> exact small_refl rfl

theorem small_act (x : EState Sid Auth WId UId) (ch : Choice WId) : Small C x (act x ch) := by
  cases ch with
  | recover t =>
    simp only [Semantics.act]
    split
    · split
      · exact small_startVal (y := x.drop t) rfl _ _ _
      · exact small_refl rfl
    · exact small_refl rfl
  | _ => exact small_req rfl _ _

/-- A-T6, per step: every local step of the Engine adds at most one Store request and at most
    `outB + 1` outbox entries. -/
theorem a_T6_step {x x' : EState Sid Auth WId UId} (h : (engineMachine C).tau x x') : Small C x x' := by
  rcases h with ⟨i₁, e, i₂, -, rfl⟩ | ⟨ch, rfl⟩
  · obtain ⟨l, h1, h2, h3⟩ := small_handle C { x with inbox := i₁ ++ i₂ } e
    exact ⟨l, h1, h2, h3⟩
  · exact small_act C x ch

/-! ## Validation rounds have a cause -/

/-- No new validation is pending in `y` that was not pending in `x`. -/
def Keep (x y : EState Sid Auth WId UId) : Prop :=
  ∀ n o r ev, y.pend n = some (.val o r ev) → x.pend n = some (.val o r ev)

section KeepLemmas
variable {x y : EState Sid Auth WId UId}

theorem keep_refl : Keep x x := fun _ _ _ _ h => h

theorem keep_req (h : Keep x y) {π : Purpose Sid Auth WId UId} (hπ : ∀ o r ev, π ≠ .val o r ev) (T) :
    Keep x (y.req π T) := by
  intro n o r ev hp
  simp only [EState.req] at hp
  split at hp
  · cases hp; exact absurd rfl (hπ o r ev)
  · exact h n o r ev hp

theorem keep_say (h : Keep x y) (j) (m : Msg Sid Auth) : Keep x (y.say j m) := h

theorem keep_seq (h : Keep x y) (n : Nat) : Keep x { y with seq := n } := h

theorem keep_drop (h : Keep x y) (t : Nat) : Keep x (y.drop t) := by
  intro n o r ev hp
  simp only [EState.drop] at hp
  split at hp
  · cases hp
  · exact h n o r ev hp

theorem keep_fold (h : Keep x y) (l : UId) (κ : Id) (es : List (Nat × Blob)) :
    Keep x (es.foldl (fun x e => x.say (.user l) (.deliver κ e.1 e.2)) y) := by
  induction es generalizing y with
  | nil => exact h
  | cons e es ih => exact ih (keep_say h _ _)

theorem keep_failOrigin (h : Keep x y) (o : Origin WId UId) : Keep x (failOrigin y o) := by
  cases o
  · exact keep_req h (fun _ _ _ h => by cases h) _
  · exact h

theorem keep_okOrigin (h : Keep x y) (o : Origin WId UId) : Keep x (okOrigin y o) := by
  cases o with
  | worker => exact keep_say h _ _
  | user => simp only [okOrigin]; split
            · exact keep_say h _ _
            · exact h

end KeepLemmas

set_option hygiene false in
macro "keep_close" : tactic => `(tactic| first
  | exact h
  | exact keep_say h _ _
  | exact keep_req h (fun _ _ _ h => by cases h) _
  | exact keep_req (keep_seq h _) (fun _ _ _ h => by cases h) _
  | exact keep_failOrigin h _
  | exact keep_fold h _ _ _)

/-- Responses to every purpose other than a commit or a User message start no validation. -/
theorem keep_respond {x y : EState Sid Auth WId UId} (h : Keep x y) (π : Purpose Sid Auth WId UId)
    (hπ : (∀ o r ev, π ≠ .commit o r ev) ∧ ∀ l m, π ≠ .umsg l m) (ρ applied) :
    Keep x (respond C y π ρ applied) := by
  cases π with
  | commit o r ev => exact absurd rfl (hπ.1 o r ev)
  | umsg l m => exact absurd rfl (hπ.2 l m)
  | _ =>
    simp only [Semantics.respond, Semantics.onVal, Semantics.EState.fresh]
    all_goals (repeat' split)
    all_goals keep_close

/-- An applied commit's response starts no validation. -/
theorem keep_commit_applied {x y : EState Sid Auth WId UId} (h : Keep x y) (ρ) (o : Origin WId UId) (r ev) :
    Keep x (respond C y (.commit o r ev) ρ true) := by
  simp only [Semantics.respond, Semantics.afterCommit, Bool.true_or, ite_true]
  exact keep_okOrigin h o

/-- A-T6, rounds: handling an inbox entry starts a new validation only for a `Result` from a
    Worker, for the response to a commit request that did not apply, or for the response to a
    User message (`Send` or `Ack`, after its association is read). -/
theorem a_T6_round (x : EState Sid Auth WId UId) (e : (Addr (Mid WId UId) × RContent Sid Auth WId UId)) :
    Keep x (handle C x e) ∨
    (∃ k xid r ev, e = (.mach (.worker k), .msg (.result xid r ev))) ∨
    (∃ t res π x1, e = (.store, .resp t res) ∧ takePend x t = some (π, x1) ∧
      ((∃ o r ev, π = .commit o r ev) ∧ (∀ ρ b, res = .ok ρ b → b = false) ∨
       (∃ l m, π = .umsg l m))) := by
  rcases e with ⟨a, c⟩
  cases a with
  | store =>
    cases c with
    | resp t res =>
      simp only [Semantics.handle]
      split
      · rename_i π x1 hp
        have h1 : Keep x x1 := by
          unfold Semantics.takePend at hp
          split at hp
          · split at hp
            · cases hp; exact keep_drop keep_refl _
            · cases hp
          · cases hp
        cases π with
        | commit o r ev =>
          cases res with
          | ok ρ b =>
            cases b
            · exact .inr (.inr ⟨t, _, _, x1, rfl, hp, .inl ⟨⟨o, r, ev, rfl⟩, fun ρ' b h => by cases h; rfl⟩⟩)
            · exact .inl (by unfold Semantics.onResp; exact keep_commit_applied C h1 ρ o r ev)
          | denied =>
            exact .inr (.inr ⟨t, _, _, x1, rfl, hp, .inl ⟨⟨o, r, ev, rfl⟩, fun ρ' b h => by cases h⟩⟩)
        | umsg l m => exact .inr (.inr ⟨t, res, _, x1, rfl, hp, .inr ⟨l, m, rfl⟩⟩)
        | _ =>
          refine .inl ?_
          unfold Semantics.onResp
          split <;> exact keep_respond C h1 _ ⟨fun _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩ _ _
      · exact .inl keep_refl
    | _ => exact .inl keep_refl
  | mach i =>
    cases c with
    | msg m =>
      cases i with
      | engine => exact .inl keep_refl
      | worker k =>
        cases m with
        | result xid r ev => exact .inr (.inl ⟨k, xid, r, ev, rfl⟩)
        | _ =>
          simp only [Semantics.handle]
          first | exact .inl keep_refl | exact .inl (keep_req keep_refl (fun _ _ _ h => by cases h) _)
      | user l =>
        cases m <;> simp only [Semantics.handle, Semantics.EState.fresh]
        all_goals first
          | exact .inl keep_refl
          | exact .inl (keep_req keep_refl (fun _ _ _ h => by cases h) _)
          | (split
             · exact .inl (keep_req (keep_seq keep_refl _) (fun _ _ _ h => by cases h) _)
             · exact .inl keep_refl)
    | _ => cases i <;> exact .inl keep_refl

/-- A-T6, rounds: a scheduling choice starts a new validation only when it recovers a pending
    commit. -/
theorem a_T6_round_act (x : EState Sid Auth WId UId) (ch : Choice WId) :
    Keep x (act x ch) ∨ ∃ t o r ev, ch = .recover t ∧ x.pend t = some (.commit o r ev) := by
  cases ch with
  | recover t =>
    simp only [Semantics.act]
    split
    · rename_i π hp
      cases π with
      | commit o r ev => exact .inr ⟨t, o, r, ev, rfl, hp⟩
      | _ =>
        refine .inl ?_
        simp only
        exact keep_drop keep_refl t
    · exact .inl keep_refl
  | _ => exact .inl (keep_req keep_refl (fun _ _ _ h => by cases h) _)

end Entelia.Engine.Semantics
