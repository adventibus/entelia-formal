import Lean
open Lean

/-!
  Prints every constant of the library, for `coverage.py`: kind, name, module, the axioms it depends
  on and a fingerprint. The fingerprint is a hash of the constant's type, its value if it is a
  definition, and, transitively, of every type and definition of the library these refer to; proofs are not part of it. So it
  changes when a statement changes, directly or through a definition, and not when a proof does.
-/

/-- An expression without binder names and metadata. -/
partial def ser : Expr → StateM String Unit
  | .bvar i => modify (· ++ s!"#{i}")
  | .fvar _ | .mvar _ => modify (· ++ "?")
  | .sort u => modify (· ++ s!"(S {u})")
  | .const n ls => modify (· ++ s!"⟪{n} {ls}⟫")
  | .app f a => do modify (· ++ "("); ser f; modify (· ++ " "); ser a; modify (· ++ ")")
  | .lam _ t b _ => do modify (· ++ "(λ"); ser t; modify (· ++ "."); ser b; modify (· ++ ")")
  | .forallE _ t b _ => do modify (· ++ "(Π"); ser t; modify (· ++ "."); ser b; modify (· ++ ")")
  | .letE _ t v b _ => do modify (· ++ "(l"); ser t; modify (· ++ "="); ser v; modify (· ++ "."); ser b; modify (· ++ ")")
  | .lit (.natVal n) => modify (· ++ s!"{n}")
  | .lit (.strVal s) => modify (· ++ s!"{repr s}")
  | .mdata _ e => ser e
  | .proj s i e => do modify (· ++ s!"(p {s} {i} "); ser e; modify (· ++ ")")

/-- FNV-1a, 64 bits. -/
def fnv (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

/-- What a statement refers to in a constant: its type, the value of a definition, the constructors. -/
def meaning (ci : ConstantInfo) : List Expr :=
  ci.type :: match ci with
    | .defnInfo d => [d.value]
    | .opaqueInfo d => [d.value]
    | _ => []

def related : ConstantInfo → List Name
  | .inductInfo i => i.ctors
  | _ => []

structure Memo where
  own : Std.HashMap Name UInt64 := {}
  axioms : Std.HashMap Name (Array Name) := {}

abbrev M := StateT Memo IO

def own (ci : ConstantInfo) : M UInt64 := do
  if let some h := (← get).own[ci.name]? then return h
  let h := fnv (((meaning ci).forM ser).run "").2
  modify fun m => { m with own := m.own.insert ci.name h }
  return h

partial def axiomsOf (env : Environment) (n : Name) : M (Array Name) := do
  if let some a := (← get).axioms[n]? then return a
  modify fun m => { m with axioms := m.axioms.insert n #[] }
  let some ci := env.find? n | return #[]
  let mut acc : Array Name := match ci with | .axiomInfo _ => #[n] | _ => #[]
  for m in ci.getUsedConstantsAsSet.toList do
    for a in ← axiomsOf env m do
      unless acc.contains a do acc := acc.push a
  modify fun m => { m with axioms := m.axioms.insert n acc }
  return acc

partial def reach (env : Environment) (lib : Name → Bool) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: todo =>
    if seen.contains n || !lib n then reach env lib todo seen else
    match env.find? n with
    | none => reach env lib todo seen
    | some ci =>
      let used := (meaning ci).foldl (fun acc e => e.getUsedConstants.toList ++ acc) (related ci)
      reach env lib (used ++ todo) (seen.insert n)

def fingerprint (env : Environment) (lib : Name → Bool) (ci : ConstantInfo) : M UInt64 := do
  let deps := (reach env lib ((meaning ci).foldl (fun acc e => e.getUsedConstants.toList ++ acc) (related ci)) {}).toArray.qsort (·.toString < ·.toString)
  let mut s := s!"{← own ci}"
  for d in deps do
    if let some di := env.find? d then s := s ++ s!";{d}={← own di}"
  return fnv s

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"

/-- Arguments: the names to fingerprint, one per line of the file given. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Entelia }] {} (loadExts := true)
  let moduleOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let lib (n : Name) : Bool := (moduleOf n).any (`Entelia).isPrefixOf
  let text ← match args with | [f] => IO.FS.readFile f | _ => pure ""
  let wanted : Std.HashSet String := Std.HashSet.ofList (text.splitOn "\n")
  let names := (env.constants.map₁.toList.map (·.1)).filter lib
  let out ← IO.getStdout
  let go : M Unit := do
    for n in names do
      let some ci := env.find? n | continue
      let ax := (← axiomsOf env n).map toString |>.qsort (· < ·)
      let fp ← if wanted.contains n.toString then pure (toString (← fingerprint env lib ci)) else pure "-"
      out.putStrLn s!"{kind ci}\t{n}\t{(moduleOf n).getD .anonymous}\t{",".intercalate ax.toList}\t{fp}"
  let _ ← go.run {}
