/-
  Entelia Engine — proofs of obligations that are invariants of the Engine program
  Source: `spec/engine.md` E8.2.

  - User isolation (`e_UserIso`): every pending validation, commit or probe for a User
    connection, and every pending staging of a User's input, carries an association of that
    User. It is a local invariant of the Engine (`machine_invariant`): every handler and choice
    keeps it, whatever the Store answers, and no other machine or fault can break it.
-/

import Entelia.Engine.Obligations

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-! ## User isolation -/

/-- An origin is well-formed: a User origin carries an association of that User. -/
def Origin.ok : Origin WId UId → Prop
  | .worker .. => True
  | .user l _ A _ _ => A.user = l

/-- A purpose is well-formed. -/
def Purpose.ok : Purpose Sid Auth WId UId → Prop
  | .val o _ _ _ _ => o.ok
  | .commit o _ _ _ _ => o.ok
  | .probe o _ _ _ _ => o.ok
  | .ustage l _ A _ _ => A.user = l
  | _ => True

/-- Every pending purpose is well-formed. -/
def UserInv (x : EState Sid Auth WId UId) : Prop := ∀ e ∈ x.pend, e.2.ok

section Lemmas
variable {x : EState Sid Auth WId UId}

theorem UserInv.req (h : UserInv x) {π : Purpose Sid Auth WId UId} (hπ : π.ok) (T) :
    UserInv (x.req π T) := by
  intro e he
  simp only [EState.req, List.mem_cons] at he
  rcases he with rfl | he
  · exact hπ
  · exact h e he

theorem UserInv.say (h : UserInv x) (j) (m : Msg Sid Auth) : UserInv (x.say j m) := h

theorem UserInv.fresh (h : UserInv x) : UserInv x.fresh.2 := h

theorem UserInv.foldl_say (h : UserInv x) (A : AssocRec UId) (κ : Id) (es : List (Nat × Blob)) :
    UserInv (es.foldl (fun x e => x.say (.user A.user) (.deliver κ e.1 e.2)) x) := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih => exact ih (h.say _ _)

theorem UserInv.loop {A : Type} (h : UserInv x) (q : Query Sid Auth WId UId A) (rs)
    {mk : List (Store Sid Auth WId UId) → Purpose Sid Auth WId UId}
    {fin : EState Sid Auth WId UId → A → EState Sid Auth WId UId}
    (hmk : ∀ rs, (mk rs).ok) (hfin : ∀ x a, UserInv x → UserInv (fin x a)) :
    UserInv (loop x q rs mk fin) := by
  unfold Entelia.Engine.loop
  split
  · exact h.req (hmk _) _
  · exact hfin _ _ h

theorem UserInv.startVal (C : Conf Sid Auth WId UId) (h : UserInv x) {o : Origin WId UId}
    (ho : o.ok) (r ev) : UserInv (startVal C x o r ev) := by
  unfold Entelia.Engine.startVal
  refine UserInv.loop h.fresh _ _ (fun _ => ho) ?_
  intro x P? hx
  unfold Entelia.Engine.finVal
  split
  · exact hx.req (by exact ho) _
  · split
    · exact hx.req (by exact trivial) _
    · exact hx

theorem UserInv.afterCommit (C : Conf Sid Auth WId UId) (h : UserInv x) (applied ρ)
    {o : Origin WId UId} (ho : o.ok) (r ev v' P) :
    UserInv (afterCommit C x applied ρ o r ev v' P) := by
  unfold Entelia.Engine.afterCommit
  split
  · split
    · exact h.say _ _
    · split
      · exact h.say _ _
      · exact h
  · split
    · exact h.startVal C ho r ev
    · split
      · exact h.req (by exact trivial) _
      · exact h

end Lemmas

set_option hygiene false in
/-- Close a goal `UserInv (…)` built from requests, messages and plans, given `h : UserInv x`. -/
macro "inv_close" : tactic => `(tactic| first
  | exact h
  | exact h.say _ _
  | exact (h.say _ _).say _ _
  | exact h.req (by simp_all [Purpose.ok, Origin.ok]) _
  | exact h.fresh.req (by simp_all [Purpose.ok, Origin.ok]) _
  | exact h.startVal C (by simp_all [Purpose.ok, Origin.ok]) _ _
  | exact (show UserInv { x with seq := _ } from h).req (by simp_all [Purpose.ok, Origin.ok]) _
  | exact h.loop _ _ (fun _ => by exact trivial) (fun x t? hx => by
      unfold Entelia.Engine.finRestore; split <;> first | exact hx.req (by exact trivial) _ | exact hx)
  | exact h.loop _ _ (fun _ => by exact trivial) (fun x es hx => hx.foldl_say _ _ _))

/-- Every Store response keeps the invariant, for a well-formed purpose. -/
theorem UserInv.respond (C : Conf Sid Auth WId UId) {x : EState Sid Auth WId UId} (h : UserInv x)
    {π : Purpose Sid Auth WId UId} (hπ : π.ok) (ρ applied) : UserInv (respond C x π ρ applied) := by
  cases π with
  | ctx a k rs =>
    refine h.loop _ _ (fun _ => by exact trivial) ?_
    intro x D hx; unfold Entelia.Engine.finCtx; split
    · exact hx.fresh.req (by exact trivial) _
    · exact hx
  | val o r ev v' rs =>
    refine h.loop _ _ (fun _ => hπ) ?_
    intro x P? hx; unfold Entelia.Engine.finVal; split
    · exact hx.req (by exact hπ) _
    · split
      · exact hx.req (by exact trivial) _
      · exact hx
  | commit o r ev v' P => exact h.afterCommit C _ _ (by exact hπ) r ev v' P
  | probe o r ev v' P => exact h.afterCommit C _ _ (by exact hπ) r ev v' P
  | restoreQ i κ l rs =>
    refine h.loop _ _ (fun _ => by exact trivial) ?_
    intro x t? hx; unfold Entelia.Engine.finRestore; split
    · exact hx.req (by exact trivial) _
    · exact hx
  | out κ A rs => exact h.loop _ _ (fun _ => by exact trivial) (fun x es hx => hx.foldl_say _ _ _)
  | _ =>
    simp only [Entelia.Engine.respond, EState.fresh]
    repeat' split
    all_goals inv_close

theorem UserInv.onResp (C : Conf Sid Auth WId UId) {x : EState Sid Auth WId UId} (h : UserInv x)
    {π : Purpose Sid Auth WId UId} (hπ : π.ok) (res) : UserInv (onResp C x π res) := by
  unfold Entelia.Engine.onResp; split <;> exact h.respond C hπ _ _

theorem UserInv.takePend {x x1 : EState Sid Auth WId UId} (h : UserInv x) {t π}
    (ht : takePend x t = some (π, x1)) : π.ok ∧ UserInv x1 := by
  unfold Entelia.Engine.takePend at ht
  split at ht
  · split at ht
    · rename_i e he
      cases ht
      refine ⟨h e (List.mem_of_find?_eq_some he), ?_⟩
      intro e' he'
      exact h e' (List.mem_filter.mp he').1
    · cases ht
  · cases ht

theorem UserInv.handle (C : Conf Sid Auth WId UId) {x : EState Sid Auth WId UId} (h : UserInv x)
    (e) : UserInv (handle C x e) := by
  unfold Entelia.Engine.handle
  split
  · split
    · rename_i π x1 hp
      obtain ⟨hπ, h1⟩ := h.takePend hp
      exact h1.onResp C hπ _
    · exact h
  all_goals try simp only [EState.fresh]
  all_goals (repeat' split) <;> inv_close

theorem UserInv.act (C : Conf Sid Auth WId UId) {x : EState Sid Auth WId UId} (h : UserInv x)
    (ch : Choice WId) : UserInv (act C x ch) := by
  cases ch with
  | dispatch a k =>
    refine h.loop _ _ (fun _ => (by exact trivial)) ?_
    intro x D hx; unfold Entelia.Engine.finCtx; split
    · exact hx.fresh.req (by exact trivial) _
    · exact hx
  | recover t =>
    simp only [Entelia.Engine.act]
    split
    · rename_i e π he
      have hπ : π.ok := h _ (List.mem_of_find?_eq_some he)
      have hf : UserInv { x with pend := x.pend.filter fun e => decide (e.1 ≠ t) } :=
        fun e he => h e (List.mem_filter.mp he).1
      split
      · exact hf.req (by exact hπ) _
      · exact hf
    · exact h
  | _ => exact h.req (by exact trivial) _

/-- User isolation (E6.1). -/
theorem e_UserIso (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
    (U : UId → RMachine Sid Auth WId UId) : E_UserIso C W U := by
  intro d x hd hx e he l κ A seq inp r ev v' rs hcase
  have hinv : UserInv x :=
    machine_invariant (D := runtime C W U) Mid.engine (UserInv (Sid := Sid) (Auth := Auth))
      (fun _ _ he => by cases he)
      (fun x x' hx ht => by
        rcases ht with ⟨i₁, e, i₂, _, rfl⟩ | ⟨ch, rfl⟩
        · exact UserInv.handle C (x := { x with inbox := i₁ ++ i₂ }) hx e
        · exact hx.act C ch)
      (fun x a c x' hx ht => by obtain ⟨_, _, _, rfl⟩ := ht; exact hx)
      (fun x a c x' hx ht => by subst ht; exact hx)
      d hd x hx
  have := hinv e he
  rcases hcase with hc | ⟨P, hc⟩ <;> rw [hc] at this <;> exact this

end Entelia.Engine
