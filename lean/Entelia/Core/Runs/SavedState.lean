/-
  Entelia-Core — run: an executor restores its own saved state, branches, and ends, while
  another continues (`spec/core.md`: formalization and verification)

  The composition witness for a program's own history (no new theory): restoring a program's
  saved state is a commit (M4 compute, Atomic Execution Model commit), branching is a spawn (executor
  lifecycle), and ending is hand-over and termination in a fresh activation (derived system properties,
  executor lifecycle, completeness of closed views). A Concrete Execution Model run of the actual instance's
  execution relation (`ℓ_CEM`, unrestricted computation); the programs are not the subject.

  `M₀ = {A, B}`: `A = 0` with data `{a 0 0}` (current state `0`, saved state `0`), `B = 1` with
  `{b 0}`, one channel `e₀`, `e₀⁺` owned by `A` and `e₀⁻` by `B`.
  1. `A` advances to state `1`, keeping state `0` saved, and writes `sig` to `B`.
  2. `B` reads `sig` and advances to `b 1`: a change of `B` caused by talking with `A`, made by
     `B`'s own commit. `B` keeps its right.
  3. In a new activation, `A` restores its saved state `0` by a commit, spawns a child `C` with
     that state, and hands both its ends to `C`: `e₀⁺`, so `C` continues the conversation with
     `B`, and its end of the new channel.
  4. In a fresh activation from a view with no endpoint, `A` terminates.
  5. `B` commits again (`b 2`) under the right it has held throughout (`b_holds_right`).
  Along the run (`saved_state_run`): the restoration is a new commit, not a Distributed Execution Model
  restore (the generation is unchanged and the journal only grows); `C` starts from the saved state; `A` has
  ended; `B`'s data changes only at `B`'s own commits, and `B` keeps `e₀⁻` and its right
  throughout.
-/

import Entelia.CEM.Proofs.RegistrationConsistency

namespace Entelia.Core.Runs.SavedState

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

/-! ## The instance -/

/-- Messages: `A`'s and the child's state (current, saved), `B`'s state, and a signal. -/
inductive Msg where
  | a (cur saved : Nat)
  | b (n : Nat)
  | sig
  deriving DecidableEq

abbrev E := ChannelName Nat Nat
abbrev D := MessageMultiset Msg
abbrev S := DEMState Nat Nat Nat E D

def mk (l : List Msg) : D := MessageMultiset.mk l

/-- The Concrete Execution Model execution relation (unrestricted computation): every data change is a
Compute result. -/
abbrev ℓ : D → D → Prop := fun _ _ => True

/-! ## The initial configuration -/

def e0 : E := .initial 0
def e0p : Endpoint E := ⟨e0, .pos⟩
def e0n : Endpoint E := ⟨e0, .neg⟩

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def M0 : RawState4 Nat E D :=
  (g0.addChannelOrient .pos e0 0 1, (FinMap.single 0 (mk [.a 0 0])).insert 1 (mk [.b 0]))

def creA : ExecutorIdentity Nat := .initial 0
def creB : ExecutorIdentity Nat := .initial 1

def k0 : EMState Nat E D := init M0
def s0 : S := distributedInit M0

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  have hc : c = e0 := by
    simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using hp
  subst hc
  cases s <;>
    simp only [M0, SharedState.addChannelOrient, SharedState.addChannel, g0,
      FinSet.not_mem_empty, dite_false] <;> decide

theorem executable_of {k : EMState Nat E D} {a : Nat} {cre : ExecutorIdentity Nat} (hd : a ∈ k.M.2.dom)
    (hi : (identities M0 k.J).executor a = some cre) (hl : lastDeclaredContext cre k.J = none) :
    Executable M0 k a :=
  ⟨cre, hd, hi, fun V h => by rw [hl] at h; cases h⟩

theorem updR_id (Λ : LocalView E D) : ViewAfterCommit id Λ Λ :=
  ⟨rfl, fun r => ⟨fun h => ⟨r, h, renameEndpoint_id r⟩, fun ⟨r0, h, e⟩ => by rw [← e, renameEndpoint_id]; exact h⟩,
    fun r0 _ => by rw [renameEndpoint_id]⟩

/-! ## 1. `A` advances, keeping its state saved, and signals `B` -/

def ΛA0 : LocalView E D := observe k0 0
def s1 : S :=
  { s0 with right := setAt s0.right creA (some ⟨0, 0, 0, ΛA0, 0⟩),
            issued := fun y => s0.issued y ∨ y = 0 }

theorem step1 : CEMStep ℓ M0 s0 (.acquire creA 0 0) s1 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (fun h => h)) (fun _ _ _ _ _ h => by cases h)

def lwA1 : List (LocalStep E D) := [.compute (mk [.a 1 0] + mk [.sig]), .write e0p (mk [.a 1 0]) (mk [.sig])]
def ΛA1a : LocalView E D := { ΛA0 with data := mk [.a 1 0] + mk [.sig] }
def ΛA1 : LocalView E D :=
  { ΛA1a with data := mk [.a 1 0], incoming := setAt ΛA1a.incoming e0p.dual (ΛA1a.incoming e0p.dual + mk [.sig]) }
def tA1 : List (GlobalStep Nat E D) := [.compute 0 (mk [.a 1 0] + mk [.sig]), .write e0p (mk [.a 1 0]) (mk [.sig])]
def k1 : EMState Nat E D := ⟨applyPath k0.M tA1, k0.J ++ [⟨k0.η, creA, tA1, none⟩], k0.η⟩
def s2 : S := { s1 with k := k1, right := setAt s1.right creA (some ⟨0, 0, 1, ΛA1, 0⟩) }

theorem lexecA1 : LocalExecutionAtCount ℓ 0 ΛA0 lwA1 (some ΛA1) :=
  ⟨⟨by simp [lwA1], trivial, ⟨(by decide : ownerOf k0.M e0p = some 0), rfl⟩, rfl⟩,
    fun h => by simp [lwA1] at h⟩

theorem execA1 : Execution ℓ k0.M 0 tA1 (applyPath k0.M tA1) :=
  ⟨by simp [tA1], ⟨⟨mk [.a 0 0], by decide, trivial⟩, rfl, ⟨by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step2 : CEMStep ℓ M0 s1 (.commit creA 0 0 0 lwA1) s2 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA1) (r := some ΛA1) rfl (by decide) lexecA1
    ⟨⟨rfl, rfl, rfl⟩, execA1⟩ ⟨creA, execA1, by decide, rfl, rfl⟩ ⟨ΛA1, updR_id _, rfl⟩
    (by simp [tA1, PrescribedNames, allocatedName])

def s3 : S := { s2 with right := setAt s2.right creA none }

theorem step3 : CEMStep ℓ M0 s2 (.release creA 0 0) s3 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 2. `B` reads the signal and advances -/

def ΛB0 : LocalView E D := observe k1 1
def s4 : S :=
  { s3 with right := setAt s3.right creB (some ⟨1, 1, 0, ΛB0, 1⟩),
            issued := fun y => s3.issued y ∨ y = 1 }

theorem step4 : CEMStep ℓ M0 s3 (.acquire creB 1 1) s4 :=
  .other (DEMStep.acquire (a := 1) rfl (by decide) (executable_of (cre := creB) (by decide) (by decide) rfl)
    (by rintro (h | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- Interaction: `A`'s signal is in the view of `B`'s right. -/
theorem signal_arrived : ΛB0.incoming e0n = mk [.sig] := by decide

def lwB1 : List (LocalStep E D) := [.read e0n 0 (mk [.sig]), .compute (mk [.b 1])]
def ΛB1a : LocalView E D :=
  { ΛB0 with data := ΛB0.data + mk [.sig], incoming := setAt ΛB0.incoming e0n 0 }
def ΛB1 : LocalView E D := { ΛB1a with data := mk [.b 1] }
def tB1 : List (GlobalStep Nat E D) := [.read e0p 0 (mk [.sig]), .compute 1 (mk [.b 1])]
def k2 : EMState Nat E D := ⟨applyPath k1.M tB1, k1.J ++ [⟨k1.η, creB, tB1, none⟩], k1.η⟩
def s5 : S := { s4 with k := k2, right := setAt s4.right creB (some ⟨1, 1, 1, ΛB1, 1⟩) }

theorem lexecB1 : LocalExecutionAtCount ℓ 0 ΛB0 lwB1 (some ΛB1) :=
  ⟨⟨by simp [lwB1], ⟨(by decide : ownerOf k1.M e0n = some 1), by decide⟩, trivial, rfl⟩,
    fun h => by simp [lwB1] at h⟩

theorem execB1 : Execution ℓ k1.M 1 tB1 (applyPath k1.M tB1) :=
  ⟨by simp [tB1], ⟨⟨by decide, by decide, mk [.b 0], by decide⟩, by decide,
    ⟨mk [.b 0, .sig], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step5 : CEMStep ℓ M0 s4 (.commit creB 1 1 0 lwB1) s5 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tB1) (r := some ΛB1) rfl (by decide) lexecB1
    ⟨⟨rfl, rfl, rfl⟩, execB1⟩ ⟨creB, execB1, by decide, rfl, rfl⟩ ⟨ΛB1, updR_id _, rfl⟩
    (by simp [tB1, PrescribedNames, allocatedName])


/-! ## 3. `A` restores its saved state by a commit, branches, and hands over its ends -/

def ΛA2 : LocalView E D := observe k2 0
def s7 : S :=
  { s5 with right := setAt s5.right creA (some ⟨0, 2, 0, ΛA2, 2⟩),
            issued := fun y => s5.issued y ∨ y = 2 }

theorem step7 : CEMStep ℓ M0 s5 (.acquire creA 0 2) s7 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro ((h | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

/-- The child's channel: canonical name `(2, 0, 2)`, its actual name. -/
def eC : E := .allocated 2 0 2
def eCp : Endpoint E := ⟨eC, .pos⟩
def eCn : Endpoint E := ⟨eC, .neg⟩

/-- The saved state, as data. -/
def saved : D := mk [.a 0 0]

def lwA2 : List (LocalStep E D) :=
  [.compute saved, .spawn saved eC .pos, .transfer e0p eCp, .transfer eCp eCp]
abbrev ΛA2b : LocalView E D := { ΛA2 with data := saved }
abbrev ΛA2c : LocalView E D :=
  { ΛA2b with owned := fun r => ΛA2b.owned r ∨ r = eCp, incoming := setAt ΛA2b.incoming eCp 0 }
abbrev ΛA2d : LocalView E D := { ΛA2c with owned := fun r => ΛA2c.owned r ∧ (r ≠ e0p ∨ ΛA2c.owned eCp.dual) }
abbrev ΛA2e : LocalView E D := { ΛA2d with owned := fun r => ΛA2d.owned r ∧ (r ≠ eCp ∨ ΛA2d.owned eCp.dual) }
def tA2 : List (GlobalStep Nat E D) :=
  [.compute 0 saved, .spawn 0 2 saved eC .pos, .transfer e0p eCp 2,
    .transfer eCp eCp 2]
def k3 : EMState Nat E D := ⟨applyPath k2.M tA2, k2.J ++ [⟨k2.η, creA, tA2, none⟩], k2.η⟩
def s8 : S := { s7 with k := k3, right := setAt s7.right creA (some ⟨0, 2, 1, ΛA2e, 2⟩) }

theorem fresh_eC : ¬ ΛA2b.KnowsChannel eC := by
  rintro ⟨s, h⟩
  cases s
  · exact absurd h (by decide : ¬ ownerOf k2.M eCp = some 0)
  · exact absurd h (by decide : ¬ ownerOf k2.M eCn = some 0)

theorem lexecA2 : LocalExecutionAtCount ℓ 0 ΛA2 lwA2 (some ΛA2e) :=
  ⟨⟨by simp [lwA2], trivial, ⟨⟨0, by decide⟩, fresh_eC⟩,
    ⟨Or.inl (by decide : ownerOf k2.M e0p = some 0), Or.inr rfl⟩,
    ⟨⟨Or.inr rfl, Or.inl (by decide)⟩, ⟨Or.inr rfl, Or.inl (by decide)⟩⟩, rfl⟩,
    fun h => by simp [lwA2] at h⟩

theorem execA2 : Execution ℓ k2.M 0 tA2 (applyPath k2.M tA2) :=
  ⟨by simp [tA2], ⟨⟨mk [.a 1 0], by decide, trivial⟩, rfl,
    ⟨0, by decide, by decide, by decide⟩, rfl,
    ⟨by decide, by decide, by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by decide, trivial⟩, rfl⟩

theorem step8 : CEMStep ℓ M0 s7 (.commit creA 0 2 0 lwA2) s8 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA2) (r := some ΛA2e) rfl (by decide) lexecA2
    ⟨⟨rfl, 2, eC, rfl, 2, rfl, 2, rfl, (setAt_id_self eC).symm⟩, execA2⟩
    ⟨creA, execA2, by decide, rfl, rfl⟩ ⟨ΛA2e, updR_id _, rfl⟩
    (by simp [tA2, PrescribedNames, allocatedName, eC])

def s9 : S := { s8 with right := setAt s8.right creA none }

theorem step9 : CEMStep ℓ M0 s8 (.release creA 0 2) s9 :=
  .other (DEMStep.release rfl) (fun _ _ _ _ _ h => by cases h)

/-! ## 4. `A` ends in a fresh activation -/

def ΛA3 : LocalView E D := observe k3 0
def s10 : S :=
  { s9 with right := setAt s9.right creA (some ⟨0, 3, 0, ΛA3, 3⟩),
            issued := fun y => s9.issued y ∨ y = 3 }

theorem step10 : CEMStep ℓ M0 s9 (.acquire creA 0 3) s10 :=
  .other (DEMStep.acquire (a := 0) rfl (by decide) (executable_of (cre := creA) (by decide) (by decide) rfl)
    (by rintro (((h | h) | h) | h) <;> cases h)) (fun _ _ _ _ _ h => by cases h)

theorem applyPath_app : ∀ (M : RawState4 Nat E D) (w w' : List (GlobalStep Nat E D)),
    applyPath M (w ++ w') = applyPath (applyPath M w) w'
  | _, [], _ => rfl
  | M, t :: w, w' => applyPath_app (apply M t) w w'

/-- `A` owns no endpoint after the hand-over. -/
theorem none_A (r : Endpoint E) : ownerOf k3.M r ≠ some 0 := by
  obtain ⟨c, sg⟩ := r
  intro h
  have hc : c ∈ k3.M.1.L := ownerOf_isSome.1 (by rw [h]; rfl)
  have hL : c = e0 ∨ c = eC := by
    have hk : k3.M = applyPath k0.M (tA1 ++ tB1 ++ tA2) := by
      simp only [List.append_assoc, applyPath_app]; rfl
    rw [hk] at hc
    rcases mem_L_applyPath k0.M _ c hc with h1 | ⟨t, ht, hte⟩
    · left; simpa [k0, init, M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h1
    · right
      simp only [tA1, tB1, tA2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [allocatedName] at hte
      exact hte.symm
  rcases hL with rfl | rfl <;> cases sg <;> revert h <;> decide

theorem closedA3 : ΛA3.Closed := fun p hp => absurd hp (none_A p)

def lwA3 : List (LocalStep E D) := [.terminate]
def tA3 : List (GlobalStep Nat E D) := [.terminate 0]
def k4 : EMState Nat E D := ⟨applyPath k3.M tA3, k3.J ++ [⟨k3.η, creA, tA3, none⟩], k3.η⟩
def s11 : S := { s10 with k := k4, right := setAt s10.right creA none }

theorem lexecA3 : LocalExecutionAtCount ℓ 0 ΛA3 lwA3 none :=
  ⟨⟨by simp [lwA3], fun r hr => none_A r hr, rfl, rfl⟩, fun _ => ⟨rfl, closedA3⟩⟩

theorem owns_none_A : k3.M.1.ownedEndpoints 0 = ∅ := by
  apply FinSet.ext
  intro p
  simp only [SharedState.mem_ownedEndpoints_iff, FinSet.not_mem_empty, iff_false]
  rintro ⟨hp, ho⟩
  exact none_A p (by rw [ownerOf_eq_some]; exact ⟨hp, ho⟩)

theorem execA3 : Execution ℓ k3.M 0 tA3 (applyPath k3.M tA3) :=
  ⟨by simp [tA3], ⟨⟨by decide, owns_none_A⟩, rfl, trivial⟩, rfl⟩

theorem step11 : CEMStep ℓ M0 s10 (.commit creA 0 3 0 lwA3) s11 :=
  CEMStep.commit (a := 0) (ρ := id) (t := tA3) (r := none) rfl (by decide) lexecA3
    ⟨⟨rfl, rfl⟩, execA3⟩ ⟨creA, execA3, by decide, rfl, rfl⟩ rfl
    (by simp [tA3, PrescribedNames, allocatedName])

/-! ## 5. `B` continues -/

/-- `B` commits again under the right it has held since its first commit, with that right's
    view: `A`'s restoration, branching and ending did not take it away. -/
def lwB2 : List (LocalStep E D) := [.compute (mk [.b 2])]
def ΛB3 : LocalView E D := { ΛB1 with data := mk [.b 2] }
def tB2 : List (GlobalStep Nat E D) := [.compute 1 (mk [.b 2])]
def k5 : EMState Nat E D := ⟨applyPath k4.M tB2, k4.J ++ [⟨k4.η, creB, tB2, none⟩], k4.η⟩
def s13 : S := { s11 with k := k5, right := setAt s11.right creB (some ⟨1, 1, 2, ΛB3, 1⟩) }

theorem lexecB2 : LocalExecutionAtCount ℓ 1 ΛB1 lwB2 (some ΛB3) :=
  ⟨⟨by simp [lwB2], trivial, rfl⟩, fun h => by simp [lwB2] at h⟩

theorem execB2 : Execution ℓ k4.M 1 tB2 (applyPath k4.M tB2) :=
  ⟨by simp [tB2], ⟨⟨mk [.b 1], by decide, trivial⟩, rfl, trivial⟩, rfl⟩

theorem step13 : CEMStep ℓ M0 s11 (.commit creB 1 1 1 lwB2) s13 :=
  CEMStep.commit (a := 1) (ρ := id) (t := tB2) (r := some ΛB3) rfl (by decide) lexecB2
    ⟨⟨rfl, rfl⟩, execB2⟩ ⟨creB, execB2, by decide, rfl, rfl⟩ ⟨ΛB3, updR_id _, rfl⟩
    (by simp [tB2, PrescribedNames, allocatedName])

/-- `B` holds one right from its first commit through all of `A`'s steps. -/
theorem b_holds_right :
    s5.right creB = some ⟨1, 1, 1, ΛB1, 1⟩ ∧ s7.right creB = some ⟨1, 1, 1, ΛB1, 1⟩ ∧
    s8.right creB = some ⟨1, 1, 1, ΛB1, 1⟩ ∧ s9.right creB = some ⟨1, 1, 1, ΛB1, 1⟩ ∧
    s10.right creB = some ⟨1, 1, 1, ΛB1, 1⟩ ∧ s11.right creB = some ⟨1, 1, 1, ΛB1, 1⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The run -/

theorem reachable13 : CEMReachable ℓ M0 s13 :=
  .step ⟨_, step1⟩ <| .step ⟨_, step2⟩ <| .step ⟨_, step3⟩ <| .step ⟨_, step4⟩ <|
  .step ⟨_, step5⟩ <| .step ⟨_, step7⟩ <| .step ⟨_, step8⟩ <|
  .step ⟨_, step9⟩ <| .step ⟨_, step10⟩ <| .step ⟨_, step11⟩ <|
  .step ⟨_, step13⟩ <| .refl _

/-- **The composition witness.**
    * `A`'s restoration is a commit: after it, `A`'s data is the state saved in its earlier
      data; the generation is unchanged and the journal keeps every earlier record;
    * the child `C`, created by `A`'s spawn, starts from the saved state;
    * `A` has ended: it is no longer an executor and holds no right;
    * `B`'s data changes only at `B`'s own commits: it is `b 0` until `B` reads `A`'s signal,
      `b 1` through all of `A`'s restoration, branching and ending, and `b 2` after `B`'s next
      commit; `B` owns `e₀⁻` throughout, and `C` now holds `e₀⁺`. -/
theorem saved_state_run :
    k1.M.2.lookup 0 = some (mk [.a 1 0]) ∧ k3.M.2.lookup 0 = some saved ∧
      k3.η = k0.η ∧ k2.J <+: k3.J ∧
    k3.M.2.lookup 2 = some saved ∧
    0 ∉ k4.M.2.dom ∧ s11.right creA = none ∧
    k0.M.2.lookup 1 = some (mk [.b 0]) ∧ k1.M.2.lookup 1 = some (mk [.b 0]) ∧
      k2.M.2.lookup 1 = some (mk [.b 1]) ∧ k3.M.2.lookup 1 = some (mk [.b 1]) ∧
      k4.M.2.lookup 1 = some (mk [.b 1]) ∧ k5.M.2.lookup 1 = some (mk [.b 2]) ∧
    ownerOf k0.M e0n = some 1 ∧ ownerOf k1.M e0n = some 1 ∧ ownerOf k2.M e0n = some 1 ∧
      ownerOf k3.M e0n = some 1 ∧ ownerOf k4.M e0n = some 1 ∧ ownerOf k5.M e0n = some 1 ∧
    ownerOf k5.M e0p = some 2 := by
  refine ⟨by decide, by decide, rfl, ⟨_, rfl⟩, by decide, by decide, rfl, ?_⟩
  decide

end Entelia.Core.Runs.SavedState
