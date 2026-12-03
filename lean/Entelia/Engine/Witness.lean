/-
  Entelia Engine — non-vacuity witnesses
  Source: `spec/engine.md` E8.3.

  A trivial configuration (every read plan answers at once) and a concrete run of the Runtime
  from its initial state: the Engine makes a collection choice, sends the read request, and
  the Store applies it and answers. So the reduction relates real states, and an Engine
  transaction reaches the Store and is applied (`engine_reaches_store`). The trivial
  configuration keeps every Indexer contract (`trivial_contracts`), so the contracts are
  satisfiable.
-/

import Entelia.Engine.Obligations

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Witness

open Entelia.Foundation Entelia.Kernel Entelia.Engine

abbrev S := Nat
abbrev A := Nat

/-- An empty proposal. -/
def emptyRes : PRes S A := ⟨.omega, [], .rows [], [], .ord none⟩

/-- Every read plan finishes at once with no answer. -/
def trivialConf : Conf S A Nat Nat where
  ctxQ _ := ⟨fun _ => none, fun _ => none⟩
  valQ _ _ _ _ := ⟨fun _ => none, fun _ => none⟩
  restoreQ _ := ⟨fun _ => none, fun _ => none⟩
  outQ _ := ⟨fun _ => none, fun _ => []⟩
  omegaIn _ _ _ := emptyRes
  omegaAck _ _ := emptyRes
  admit _ _ := none
  idx0 := none
  cache0 := []

/-- The Runtime with the trivial configuration and contract-keeping Workers and Users. -/
abbrev Rt := runtime trivialConf (fun _ => simpleWorker) (fun _ => simpleWorker)

/-- The Engine's state after choosing to collect object `(0, 5)`. -/
def x1 : EState S A Nat Nat := act trivialConf (EState.init 0) (.colObj (0, 5))

/-- The read request it issues. -/
def T1 : Txn Key (Val S A Nat Nat) := readTx [.rc (0, 5), .stage (0, 5), .obj (0, 5)]

theorem x1_out : x1.out = [(.store, .req (0, 1) T1)] := rfl

/-- Step 1: the Engine makes the choice. -/
def d1 : SysState Rt :=
  { SysState.init Rt with p := upd (SysState.init Rt).p .engine (some x1) }

/-- Step 2: the Engine sends the request. -/
def d2 : SysState Rt :=
  { d1 with p := upd d1.p .engine (some { x1 with out := [] }),
            n := ⟨.mach .engine, .store, .req (0, 1) T1⟩ :: d1.n }

/-- Step 3: the Store applies it. -/
def d3 : SysState Rt :=
  { d2 with s := T1.apply d2.s,
            n := ⟨.store, .mach .engine, .resp (0, 1) (T1.resp d2.s)⟩ :: ([] ++ []) }

theorem step1 : Step Rt (SysState.init Rt) d1 := by
  have h : (engineMachine trivialConf).tau (EState.init 0) x1 := Or.inr ⟨Choice.colObj (0, 5), rfl⟩
  exact Step.local (D := Rt) (d := SysState.init Rt) (i := Mid.engine)
    (x := (EState.init 0 : EState S A Nat Nat)) (x' := x1) rfl h

theorem step2 : Step Rt d1 d2 := by
  refine Step.send (D := Rt) (d := d1) (i := Mid.engine) (x := x1) (a := .store) (c := .req (0, 1) T1) ?_ ?_
  · simp [d1, upd_same]
  · exact ⟨[], [], x1_out, rfl⟩

theorem step3 : Step Rt d2 d3 :=
  Step.store (D := Rt) (d := d2) (i := Mid.engine) (t := (0, 1)) (T := T1) (n₁ := []) (n₂ := []) rfl rfl

/-- An Engine transaction reaches the Store and is answered, from the initial state. -/
theorem engine_reaches_store :
    Rt.Reach d3 ∧ ⟨.store, .mach .engine, .resp (0, 1) (T1.resp d2.s)⟩ ∈ d3.n :=
  ⟨.step (.step (.step (.init rfl) step1) step2) step3, List.Mem.head _⟩

/-- The initial Store of this Runtime decodes to the Kernel's `k₀`, for any Kernel
    parameters. -/
theorem init_decodes (KP : KParams S A) :
    decode KP.model (SysState.init Rt).s = some KP.model.init :=
  decode_genesis _ _ _

/-! ## The contracts are satisfiable -/

/-- The genesis Store of the trivial configuration is valid. -/
theorem genesis_valid (KP : KParams S A) :
    SValid KP.model (fun _ => True) (genesisStore (WId := Nat) (UId := Nat) trivialConf.idx0 trivialConf.cache0) := by
  refine ⟨⟨_, decode_genesis _ _ _⟩, ?_, ?_, trivial⟩
  · intro η l h n hn
    simp [headChain, genesisStore, update, headOf, verOf, chain, trivialConf] at h
    obtain ⟨-, rfl⟩ := h
    have : n = 0 := by simp at hn; omega
    subst this
    simp [genesisStore, update, ptrOf, genesisId, trivialConf]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro v r h
      by_cases hv : v = genesisId
      · subst hv
        simp [genesisStore, update, verOf, trivialConf, genesisId] at h
        subst h
        simp
      · simp [genesisStore, update, verOf, trivialConf, hv] at h
    · intro x a h
      simp [genesisStore, update, attOf, trivialConf] at h
    · intro o m h
      simp [genesisStore, update, markOf, trivialConf] at h
    · refine ⟨[.head, .pos 0, .ver genesisId], ⟨by simp [genesisId], ?_⟩, ?_⟩
      · intro k hk
        cases k <;> simp_all [genesisStore, update, trivialConf]
      · intro o
        simp [genesisStore, update, refersTo, verOf, cnt, trivialConf, List.filter]

/-- The trivial configuration keeps every Indexer contract, in the checked modes, with the
    trivial cache invariant. -/
theorem trivial_contracts (KP : KParams S A) :
    Contracts KP.model trivialConf (fun _ => True) (fun _ _ _ => True) where
  val := by intro _ _ _ _ _ _ _ _ _ _ h; exact absurd h.2 (by simp [trivialConf])
  faithful := by intro _ _ _ _ _ _ _ _ _ h; exact absurd h.2 (by simp [trivialConf])
  window := by intro _ _ _ _ _ _ _ _ _ _ h; exact absurd h.2 (by simp [trivialConf])
  stamp := by intro _ _ _ _ _ _ _ _ _ _ h; exact absurd h.2 (by simp [trivialConf])
  boundary := by
    refine ⟨fun _ _ _ => ⟨rfl, by simp [trivialConf, emptyRes]⟩,
            fun _ _ => ⟨rfl, by simp [trivialConf, emptyRes]⟩, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ h
    simp [trivialConf] at h
  ctx := by intro _ _ _ _ _ _ h; exact absurd h.2 (by simp [trivialConf])
  restore := by intro _ _ _ _ _ _ _ _ _ _ h; exact absurd h.2 (by simp [trivialConf])
  frame := by intro _ _ _ _ _; trivial
  genesis := genesis_valid KP

/-- The trivial configuration's outbox plan keeps `OutSound` for any outbox view. -/
theorem trivial_outSound (KP : KParams S A) (outbox : KState Id Id (Bag S A) S A Nat → Ref Id → List (Nat × Blob)) :
    OutSound (WId := Nat) KP.model trivialConf (fun _ => True) outbox := by
  intro s _ _ hs _ _
  obtain ⟨k, hk⟩ := hs.1
  exact ⟨k, hk, by simp [trivialConf]⟩

end Entelia.Engine.Witness
