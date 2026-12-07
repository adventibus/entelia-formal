import Lean
open Lean

/-- Serialize an elaborated expression: binder names and metadata dropped, constant and
    projection names delimited with ⟪⟫, universe levels as they are. -/
partial def ser : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar f => s!"(fvar {f.name})"
  | .mvar m => s!"(mvar {m.name})"
  | .sort u => s!"(Sort {u})"
  | .const n ls => s!"⟪{n}⟫" ++ (if ls.isEmpty then "" else s!".\{{",".intercalate (ls.map toString)}}")
  | .app f a => s!"({ser f} {ser a})"
  | .lam _ t b bi => s!"(λ{repr bi} {ser t} => {ser b})"
  | .forallE _ t b bi => s!"(Π{repr bi} {ser t} -> {ser b})"
  | .letE _ t v b _ => s!"(let {ser t} := {ser v}; {ser b})"
  | .lit (.natVal n) => s!"{n}"
  | .lit (.strVal s) => s!"{repr s}"
  | .mdata _ e => ser e
  | .proj s i e => s!"(proj ⟪{s}⟫ {i} {ser e})"

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"

partial def axiomsOf (env : Environment) (n : Name) : StateT (Std.HashMap Name (Array Name)) IO (Array Name) := do
  if let some a := (← get)[n]? then return a
  modify (·.insert n #[])   -- cycle guard
  let some ci := env.find? n | return #[]
  let mut acc : Std.HashSet Name := {}
  if let .axiomInfo _ := ci then acc := acc.insert n
  for m in ci.getUsedConstantsAsSet.toList do
    if m != n then
      for a in (← axiomsOf env m) do acc := acc.insert a
  let r := acc.toArray.qsort (·.toString < ·.toString)
  modify (·.insert n r)
  return r

unsafe def main (args : List String) : IO Unit := do
  let out := args.head!
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Entelia }] {} (loadExts := true)
  let h ← IO.FS.Handle.mk out .write
  let mut ax : Std.HashMap Name (Array Name) := {}
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      if (`Entelia).isPrefixOf env.header.moduleNames[idx.toNat]! then names := names.push n
    | none => pure ()
  names := names.qsort (·.toString < ·.toString)
  for n in names do
    let ci := env.find? n |>.get!
    let modName := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    h.putStrLn s!"@@ ⟪{n}⟫ {kindOf ci} module={modName}"
    h.putStrLn s!"type {ser ci.type}"
    match ci with
    | .defnInfo d => h.putStrLn s!"value {ser d.value}"
    | .opaqueInfo d => h.putStrLn s!"value {ser d.value}"
    | .inductInfo i =>
      h.putStrLn s!"inductive params={i.numParams} indices={i.numIndices} ctors={" ".intercalate (i.ctors.map (s!"⟪{·}⟫"))}"
      if let some si := getStructureInfo? env n then
        h.putStrLn s!"fields {" ".intercalate (si.fieldNames.toList.map (fun f => s!"⟪{n ++ f}⟫"))}"
    | .ctorInfo c => h.putStrLn s!"ctor of=⟪{c.induct}⟫ idx={c.cidx} params={c.numParams} fields={c.numFields}"
    | _ => pure ()
    let (a, ax') ← (axiomsOf env n).run ax
    ax := ax'
    h.putStrLn s!"axioms {" ".intercalate (a.toList.map (s!"⟪{·}⟫"))}"
  IO.println s!"dumped {names.size} constants"
