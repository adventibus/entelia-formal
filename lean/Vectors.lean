/-
  Entelia reference — generator of execution vectors

  Not part of the specification and not imported by the library. It writes the Concrete Execution Model runs
  as data in the Engine's run-vector format, for conformance tests that the implementation repositories run.

      lake env lean --run Vectors.lean <directory> <first seed> <count> <commands per run>

  A run is chosen by a fixed pseudorandom sequence of its seed, so the same arguments give the same
  files. The choice decides nothing about correctness:
  * every accepted command is a transition computed by `State.next`, hence a Concrete Execution Model
    transition (`next_sound`), and its expected record and view are read from the computed state;
  * every refused command satisfies `State.refuses`, hence no Distributed Execution Model transition has its
    label (`refuses_sound`); the reason given is which premise fails;
  * a command for which neither holds is not written.
  The runs use the instance of the concrete instance (free multisets, computation unrestricted), from `m0`.
-/

import Entelia.Reference.Executable

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core Entelia.Reference

namespace Vectors

/-! ## The instance: messages are the numbers below `alphabet` -/

abbrev D := MessageMultiset Nat
abbrev E := ChannelName Nat Nat
abbrev S := State Nat Nat Nat E D
abbrev Cmd := Command Nat Nat Nat E D

def alphabet : Nat := 4

def counts (d : D) : List Nat := (List.range alphabet).map fun m => MessageMultiset.count m d

def ofCounts (l : List Nat) : D := MessageMultiset.mk ((l.zipIdx).flatMap fun (c, m) => List.replicate c m)

/-- `d` without `part`, which is below it. -/
def minus (d part : D) : D := ofCounts ((counts d).zip (counts part) |>.map fun (a, b) => a - b)

def g0 : SharedState Nat E D where
  L := ∅
  o := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)
  h := fun ⟨_, hp⟩ => False.elim (FinSet.not_mem_empty _ hp)

def names0 : List E := [.initial 0, .initial 1, .initial 2]

/-- Three executors: `e₀` joins `0` and `1`, `e₁` joins `1` and `2`, and `0` holds both ends of `e₂`. -/
def M0 : RawState4 Nat E D :=
  (((g0.addChannelOrient .pos (.initial 0) 0 1).addChannelOrient .pos (.initial 1) 1 2).addChannelOrient .pos (.initial 2) 0 0,
    ((FinMap.single 0 (ofCounts [2, 1])).insert 1 (ofCounts [0, 1, 1])).insert 2 (ofCounts [1, 0, 0, 1]))

theorem live_M0 {e : E} (h : e ∈ M0.1.L) : e = .initial 2 ∨ e = .initial 1 ∨ e = .initial 0 := by
  simpa [M0, SharedState.addChannelOrient, SharedState.addChannel, g0] using h

theorem names0_complete : ∀ e ∈ M0.1.L, e ∈ names0 := by
  intro e h
  rcases live_M0 h with rfl | rfl | rfl <;> simp [names0]

theorem valid_M0 : Valid4 M0 := by
  rintro ⟨⟨c, s⟩, hp⟩
  rcases live_M0 hp with h | h | h <;> cases h <;> cases s <;> revert hp <;> decide +kernel

/-- What a written run is: if the commands run, they are a Concrete Execution Model run from `M0`. -/
theorem written_run {cs : List Cmd} {ss : List S} (h : run M0 names0 (initial M0) cs = some ss) :
    CoreRun (fun _ _ => True) M0 (traceOf (initial M0) cs ss) :=
  run_sound (fun _ _ => trivial) valid_M0 names0_complete h

/-! ## JSON -/

def arr (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"
def obj (l : List (String × String)) : String := "{" ++ ", ".intercalate (l.map fun (k, v) => s!"\"{k}\": {v}") ++ "}"
def str (s : String) : String := s!"\"{s}\""

def jData (d : D) : String :=
  arr (((counts d).zipIdx.filter (·.1 ≠ 0)).map fun (c, m) => s!"[\"m{m}\", {c}]")
def jCre : ExecutorIdentity Nat → String
  | .initial a => str s!"gen:{a}"
  | .allocated g i n => str s!"at:{g}:{i}:{n}"
def jChan : E → String
  | .initial k => obj [("init", toString k)]
  | .allocated x n i => obj [("alloc", s!"[{x}, {n}, {i}]")]
def jSign : Sign → String
  | .pos => str "+"
  | .neg => str "-"
def jEnd (p : Endpoint E) : String := obj [("chan", jChan p.channel), ("sign", jSign p.sign)]

def jLocal : LocalStep E D → String
  | .compute d => obj [("op", str "comp"), ("data", jData d)]
  | .write p d v => obj [("op", str "write"), ("ep", jEnd p), ("rest", jData d), ("value", jData v)]
  | .read p u v => obj [("op", str "read"), ("ep", jEnd p), ("rest", jData u), ("value", jData v)]
  | .spawn v e σ => obj [("op", str "spawn"), ("init", jData v), ("chan", jChan e), ("sign", jSign σ)]
  | .duplicate q f σ => obj [("op", str "dup"), ("via", jEnd q), ("chan", jChan f), ("sign", jSign σ)]
  | .transfer p q => obj [("op", str "xfer"), ("ep", jEnd p), ("via", jEnd q)]
  | .close e => obj [("op", str "close"), ("chan", jChan e)]
  | .terminate => obj [("op", str "term")]

/-- A realized step; `id` gives an executor's identity after the record. -/
def jGlobal (id : Nat → String) : GlobalStep Nat E D → String
  | .compute a d => obj [("op", str "comp"), ("actor", id a), ("data", jData d)]
  | .write p d v => obj [("op", str "write"), ("ep", jEnd p), ("rest", jData d), ("value", jData v)]
  | .read p u v => obj [("op", str "read"), ("ep", jEnd p), ("rest", jData u), ("value", jData v)]
  | .spawn a c v e σ =>
    obj [("op", str "spawn"), ("actor", id a), ("child", id c), ("init", jData v), ("chan", jChan e), ("sign", jSign σ)]
  | .duplicate a c q f σ =>
    obj [("op", str "dup"), ("actor", id a), ("target", id c), ("via", jEnd q), ("chan", jChan f), ("sign", jSign σ)]
  | .transfer p q c => obj [("op", str "xfer"), ("ep", jEnd p), ("via", jEnd q), ("target", id c)]
  | .close e => obj [("op", str "close"), ("chan", jChan e)]
  | .terminate a => obj [("op", str "term"), ("actor", id a)]

def jView (v : View E D) : String :=
  obj [("data", jData v.data), ("endpoints", arr (v.ends.map fun p => obj [("ep", jEnd p), ("incoming", jData (v.incoming p))]))]

/-! ## Choices -/

structure Gen where
  seed : UInt64
  state : S := initial M0
  nextName : Nat := 3
  nextRight : Nat := 0
  horizon : Nat := 0
  /-- Rights that ended, and the count they had reached. -/
  ended : List (Nat × ExecutorIdentity Nat × Nat × Nat) := []
  out : List String := []

abbrev G := StateM Gen

/-- A number below `n` (splitmix64). -/
def pick (n : Nat) : G Nat := do
  let g ← get
  let s := g.seed + 0x9E3779B97F4A7C15
  set { g with seed := s }
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  return (z ^^^ (z >>> 31)).toNat % max n 1

def oneOf {α : Type} (l : List α) : G (Option α) := do return l[← pick l.length]?

/-- A part of `d`: one message, or all of it. -/
def partOf (d : D) : G D := do
  let present := (counts d).zipIdx.filter (·.1 ≠ 0)
  match ← pick 3, ← oneOf present with
  | 0, _ => return d
  | _, some (_, m) => return MessageMultiset.single m
  | _, none => return 0

def identity (s : S) (a : Nat) : Option (ExecutorIdentity Nat) := (identities M0 s.k.J).executor a

/-- The live executors, by name. -/
def live (g : Gen) : List (Nat × ExecutorIdentity Nat) :=
  (List.range g.nextName).filterMap fun a =>
    if (g.state.k.M.2.lookup a).isSome then (identity g.state a).map (a, ·) else none

def held (g : Gen) : List (Nat × ExecutorIdentity Nat × HeldRight Nat Nat E D) :=
  (live g).filterMap fun (a, c) => (g.state.right c).map (a, c, ·)

/-- A step of the kind `t` on the view, named for position `i` of commit `n` under right `x`. -/
def stepOf (t x n i : Nat) (v : View E D) : G (Option (LocalStep E D)) := do
  let fresh : E := .allocated x n i
  let σ : Sign := if (← pick 2) = 0 then .pos else .neg
  let p ← oneOf v.ends
  let q ← oneOf v.ends
  match t, p, q with
  | 0, _, _ => return some (.compute (ofCounts [← pick 3, ← pick 2, ← pick 2, ← pick 2]))
  | 1, some p, _ | 2, some p, _ => do let m ← partOf v.data; return some (.write p (minus v.data m) m)
  | 3, some p, _ | 4, some p, _ => do let m ← partOf (v.incoming p); return some (.read p (minus (v.incoming p) m) m)
  | 5, _, _ => do let m ← partOf v.data; return some (.spawn m fresh σ)
  | 6, some q, _ => return some (.duplicate q fresh σ)
  | 7, some p, some q => return some (.transfer p q)
  | 8, some p, _ => return some (.close p.channel)
  | _, _, _ => return none

/-- A local execution of at most `fuel` steps and the remainder of its spawn (at most one). -/
def execution (x n : Nat) : Nat → Nat → D → Bool → View E D → G (List (LocalStep E D) × D)
  | 0, _, rest, _, _ => return ([], rest)
  | fuel + 1, i, rest, spawned, v => do
    match ← stepOf (← pick 9) x n i v with
    | none => execution x n fuel i rest spawned v
    | some s =>
      let isSpawn := match s with | .spawn .. => true | _ => false
      if isSpawn && spawned then execution x n fuel i rest spawned v else
      let rest' := match s with | .spawn m _ _ => minus v.data m | _ => rest
      if !legalLocal rest' v s then execution x n fuel i rest spawned v else
      match applyLocal v s with
      | none => return ([], rest)
      | some v' => do
        let (w, r) ← execution x n fuel (i + 1) rest' (spawned || isSpawn) v'
        return (s :: w, r)

/-! ## Writing a command -/

def emit (fields : List (String × String)) : G Unit := modify fun g => { g with out := obj fields :: g.out }

def refused (reason : String) : String × String := ("expect", obj [("refused", str reason)])

/-- Why a command is refused: the premise that fails. -/
def reason (s : S) : Cmd → String
  | .acquire cre _ _ _ => if (s.right cre).isSome then "right_held" else "right_issued"
  | .restore i | .forget i => if s.k.J.length < i then "beyond_journal" else "forgotten"
  | _ => "stale_right"

def endRight (cre : ExecutorIdentity Nat) (a : Nat) : G Unit := modify fun g =>
  match g.state.right cre with
  | some r => { g with ended := (a, cre, r.id, r.count) :: g.ended }
  | none => g

/-- Carry out a command and write it: the transition if it is computed, its refusal if it is certain. -/
def perform (c : Cmd) : G Bool := do
  let g ← get
  let s := g.state
  let common : List (String × String) := match c with
    | .acquire cre _ w x => [("op", str "acquire"), ("executor", jCre cre), ("worker", str (toString w)), ("right", toString x)]
    | .release cre w x => [("op", str "release"), ("executor", jCre cre), ("worker", str (toString w)), ("right", toString x)]
    | .revoke cre => [("op", str "revoke"), ("executor", jCre cre)]
    | .commit cre _ w x n lw _ _ => [("op", str "commit"), ("executor", jCre cre), ("worker", str (toString w)),
        ("right", toString x), ("n", toString n), ("steps", arr (lw.map jLocal))]
    | .commitEmpty cre _ w x n => [("op", str "commit"), ("executor", jCre cre), ("worker", str (toString w)),
        ("right", toString x), ("n", toString n), ("steps", "[]")]
    | .restore i => [("op", str "restore"), ("prefix", toString i)]
    | .forget i => [("op", str "forget"), ("position", toString i)]
  match s.next M0 names0 c with
  | some s' =>
    -- an executor that ended has its identity before the record only
    let record := match s'.k.J.getLast? with
      | some j => obj [("index", toString s'.k.J.length), ("generation", toString j.generation), ("actor", jCre j.actorIdentity),
          ("steps", arr (j.steps.map (jGlobal fun a => (((identity s' a) <|> (identity s a)).map jCre).getD "null")))]
      | none => "null"
    let expect := match c with
      | .acquire cre .. => [("expect", obj [("view", ((s'.right cre).map (jView ·.view)).getD "null"),
          ("observed_at", toString s.k.J.length)])]
      | .commit cre .. | .commitEmpty cre .. =>
        [("expect", obj [("record", record), ("view", ((s'.right cre).map (jView ·.view)).getD "null")])]
      | .restore _ => [("expect", obj [("generation", toString s'.k.η)])]
      | _ => []
    emit (common ++ expect)
    modify fun g => { g with state := s' }
    return true
  | none =>
    if s.refuses c then emit (common ++ [refused (reason s c)])
    return false

/-! ## One command, chosen -/

def acquire : G Unit := do
  let g ← get
  let free := (live g).filter fun (_, c) => (g.state.right c).isNone
  if let some (a, c) ← oneOf free then
    if ← perform (.acquire c a (← pick 4) g.nextRight) then modify fun g => { g with nextRight := g.nextRight + 1 }

def commit : G Unit := do
  let g ← get
  if let some (a, c, r) ← oneOf (held g) then
    let closed := r.view.ends.all fun p => r.view.ends.contains p.dual
    if r.count = 0 && closed && (← pick 3) = 0 then
      -- close every channel, then end
      let chans := (r.view.ends.filter fun p => p.sign = .pos).map (·.channel)
      let lw := chans.map LocalStep.close ++ [LocalStep.terminate]
      if ← perform (.commit c a r.holder r.id 0 lw g.nextName 0) then return
    let (lw, rest) ← execution r.id r.count (2 + (← pick 5)) 1 0 false r.view
    if lw.isEmpty then discard <| perform (.commitEmpty c a r.holder r.id r.count)
    else if ← perform (.commit c a r.holder r.id r.count lw g.nextName rest) then
      let spawned := lw.any fun s => match s with | .spawn .. => true | _ => false
      if spawned then modify fun g => { g with nextName := g.nextName + 1 }

/-- The end of a right by its Worker, or by revoke. -/
def stop : G Unit := do
  let g ← get
  if let some (a, c, r) ← oneOf (held g) then
    endRight c a
    discard <| perform (if (← pick 3) = 0 then .revoke c else .release c r.holder r.id)

/-- A command that must be refused: a commit under an ended right or with an earlier count, a second
    acquisition, a restore to a forgotten or missing position. -/
def stale : G Unit := do
  let g ← get
  let steps : List (LocalStep E D) := [.compute (ofCounts [1])]
  match ← pick 4 with
  | 0 => if let some (a, c, x, n) ← oneOf g.ended then discard <| perform (.commit c a (← pick 4) x n steps g.nextName 0)
  | 1 => if let some (a, c, r) ← oneOf ((held g).filter (·.2.2.count ≠ 0)) then
      discard <| perform (.commit c a r.holder r.id (r.count - 1) steps g.nextName 0)
  | 2 => if let some (a, c, _) ← oneOf (held g) then discard <| perform (.acquire c a (← pick 4) g.nextRight)
  | _ => do
    let k ← pick 1000
    discard <| perform (.restore (if g.horizon ≠ 0 && k % 2 = 0 then k / 2 % g.horizon else g.state.k.J.length + 1))

/-- Forget every position below a new horizon, one transition each. -/
def forget : G Unit := do
  let g ← get
  let h := g.horizon + (← pick 3) + 1
  if h ≤ g.state.k.J.length then
    for i in List.range' g.horizon (h - g.horizon) do discard <| perform (.forget i)
    modify fun g => { g with horizon := h }

def restore : G Unit := do
  let g ← get
  let i := g.horizon + (← pick (g.state.k.J.length + 1 - g.horizon))
  for (a, c, _) in held g do endRight c a
  discard <| perform (.restore i)

def command : G Unit := do
  match ← pick 40 with
  | 0 => restore
  | 1 => forget
  | 2 | 3 | 4 | 5 => stale
  | 6 | 7 | 8 | 9 | 10 | 11 => stop
  | k => if k < 22 then acquire else commit

/-! ## A run -/

/-- The state at the end: what an implementation's snapshot must equal. -/
def jFinal (g : Gen) : String :=
  let s := g.state
  let owner (p : Endpoint E) := (((ownerOf s.k.M p).bind (identity s)).map jCre).getD "null"
  let half (p : Endpoint E) := obj [("owner", owner p), ("payload", jData ((payloadOf s.k.M p).getD 0))]
  let chans := (namesOf names0 s.k.J).filter fun e => decide (e ∈ s.k.M.1.L)
  obj [("generation", toString s.k.η), ("journal_length", toString s.k.J.length), ("horizon", toString g.horizon),
    ("executors", arr ((live g).map fun (a, c) => obj [("cre", jCre c), ("data", jData ((s.k.M.2.lookup a).getD 0))])),
    ("channels", arr (chans.map fun e => obj [("name", jChan e), ("plus", half ⟨e, .pos⟩), ("minus", half ⟨e, .neg⟩)])),
    ("rights", arr ((held g).map fun (_, c, r) => obj [("executor", jCre c), ("worker", str (toString r.holder)),
      ("right", toString r.id), ("n", toString r.count)]))]

def vector (seed length : Nat) : String :=
  let g0 : Gen := { seed := seed.toUInt64 * 0xD1342543DE82EF95 + 1 }
  let m0 := jFinal g0
  let (_, g) := ((List.range length).forM fun _ => command).run g0
  "{\n" ++ s!"\"source\": {obj [("repository", str "adventibus/entelia-formal"), ("file", str "lean/Vectors.lean"),
      ("seed", toString seed), ("commands", toString length)]},\n" ++
    s!"\"messages\": {obj ((List.range alphabet).map fun m => (s!"m{m}", str (toString m)))},\n" ++
    s!"\"m0\": {m0},\n\"transitions\": [\n" ++ ",\n".intercalate g.out.reverse ++ s!"\n],\n\"final\": {jFinal g}\n" ++ "}\n"

end Vectors

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir, first, count, length] =>
    let some first := first.toNat? | return 2
    let some count := count.toNat? | return 2
    let some length := length.toNat? | return 2
    IO.FS.createDirAll dir
    for seed in List.range' first count do
      IO.FS.writeFile (System.FilePath.mk dir / s!"run-{seed}.json") (Vectors.vector seed length)
    return 0
  | _ =>
    IO.eprintln "usage: lake env lean --run Vectors.lean <directory> <first seed> <count> <commands per run>"
    return 2
