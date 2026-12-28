import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean

/- Check every declaration used in the selected results, beginning with
   the imported libraries and an empty project namespace. -/
structure Item where
  tag : String
  key : Name
  data : ModuleData

def refs (ci : ConstantInfo) : NameSet := Id.run do
  let mut s := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo i =>
    for n in i.all ++ i.ctors do s := s.insert n
  | .ctorInfo c => s := s.insert c.induct
  | .recInfo r =>
    for n in r.all do s := s.insert n
  | _ => pure ()
  return s

abbrev Edges := Std.HashMap Name NameSet

def descendants (graph : Edges) (roots : NameSet) (stop : NameSet := {}) : NameSet := Id.run do
  let mut todo := roots.toList
  let mut visited : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if visited.contains n || stop.contains n then continue
    visited := visited.insert n
    if let some children := graph[n]? then
      for child in children do
        if !visited.contains child && !stop.contains child then todo := child :: todo
  return visited

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def project (n : Name) : Bool :=
  (`SharedGK).isPrefixOf n || (`AlgebraicFPP).isPrefixOf n ||
  (`ClassicalFPP).isPrefixOf n || (`LanglandsLean).isPrefixOf n

def main (args : List String) : IO Unit := do
  let [dir, mode] := args | throw <| IO.userError "directory and mode required"
  let dest := System.FilePath.mk dir
  initSearchPath (← findSysroot)
  let mut items : Array Item := #[]
  let mut keys : NameSet := {}
  let mut names : NameSet := {}
  let mut extSeen : NameSet := {}
  let mut external := #[]
  for line in (← IO.FS.lines (dest / "plan.tsv")) do
    if line.isEmpty then continue
    let [tag, modName, path, expected] := line.splitOn "\t" |
      throw <| IO.userError s!"invalid input {line}"
    let key := modName.toName
    if !project key || keys.contains key then throw <| IO.userError s!"bad import {key}"
    let full := System.FilePath.mk (path ++ ".private")
    let split ← full.pathExists
    let files : Array System.FilePath := if split then
      #[⟨path⟩, ⟨path ++ ".server"⟩, full] else #[⟨path⟩]
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw <| IO.userError s!"missing module {key}"
    unless data.isModule == split do throw <| IO.userError s!"missing private data in {key}"
    let mut observed := #[]
    for imp in data.imports do
      if project imp.module then
        if !keys.contains imp.module then throw <| IO.userError s!"missing {imp.module} in {key}"
        observed := observed.push imp.module.toString
      else if !extSeen.contains imp.module then
        external := external.push imp
        extSeen := extSeen.insert imp.module
    let actual := String.intercalate "," observed.toList
    unless actual == expected do
      throw <| IO.userError s!"import mismatch in {key}, {actual} / {expected}"
    keys := keys.insert key
    items := items.push ⟨tag, key, data⟩
    for n in data.constNames do names := names.insert n
  say s!"OBJECTS\t{items.size}\t{external.size}"
  let mut graph : Edges := {}
  let nodes ← IO.FS.Handle.mk (dest / "edges.tsv") .write
  for ⟨tag, key, data⟩ in items do
    if data.constNames.size != data.constants.size then throw <| IO.userError s!"name table {key}"
    for n in data.constNames, ci in data.constants do
      if n != ci.name then throw <| IO.userError s!"invalid declaration in {key}"
      let mut links := #[]
      let mut children := graph.getD n {}
      let used := refs ci
      for child in used do
        if names.contains child then
          links := links.push child.toString
          children := children.insert child
      graph := graph.insert n children
      let kind := match ci with
        | .axiomInfo _ => "axiom"
        | .thmInfo _ => "theorem"
        | _ => if ci.isUnsafe || ci.isPartial then "unsafe" else "other"
      let kind := if used.contains `sorryAx then "sorryAx" else kind
      nodes.putStrLn (String.intercalate "\t" ([tag, key.toString, n.toString, kind] ++ links.toList))
  nodes.flush
  let mut roots : NameSet := {}
  for line in (← IO.FS.lines (dest / "roots.txt")) do
    if line.isEmpty then continue
    let n := line.toName
    unless names.contains n do throw <| IO.userError s!"missing root {n}"
    roots := roots.insert n
  if roots.isEmpty then throw <| IO.userError "no roots requested"
  let needed := descendants graph roots
  say s!"NEEDED\t{needed.toList.length}\t{names.toList.length}"
  for n in [`Langlands.RealCoveringGroups.IsHarishChandraModule,
            `Langlands.RealCoveringGroups.IsGKModule,
            `Langlands.RealCoveringGroups.HarishChandraPair,
            `Langlands.HarishChandra.GK,
            `Langlands.HarishChandra.HC,
            `Langlands.HarishChandra.comoduleEquivalence,
            `Langlands.HarishChandra.GKModuleCat,
            `ClassicalFPP.HarishChandraAction,
            `ClassicalFPP.PairModule,
            `ClassicalFPP.GKModule,
            `ClassicalFPP.PairCoordinates,
            `ClassicalFPP.ABPTV.standardEquivalence,
            `ClassicalFPP.Representations,
            `Langlands.HarishChandra.ofActions,
            `ClassicalFPP.ABPTV.rightInduction,
            `ClassicalFPP.ABPTV.leftInduction,
            `ClassicalFPP.ABPTV.inCoordinates,
            `ClassicalFPP.ABPTV.theorem23,
            `ClassicalFPP.theorem23] do
    say s!"REFERENCE\t{n}\t{needed.contains n}\t{names.contains n}"
  if mode == "list" then return
  let mut env ← importModules external {} (trustLevel := 0)
  if env.header.moduleNames.any project then throw <| IO.userError "preloaded dependency"
  say s!"BASE\t{env.header.moduleNames.size}"
  let mut total := 0
  let mut nc := 0
  let mut nth := 0
  for ⟨tag, key, data⟩ in items do
    let mut selected : Std.HashMap Name ConstantInfo := {}
    let mut proofs := 0
    let mut skipped := 0
    for ci in data.constants do
      let n := ci.name
      if !needed.contains n && mode != "all" then continue
      match ci with
      | .axiomInfo _ => throw <| IO.userError s!"axiom {n} in {key}"
      | .thmInfo _ =>
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe theorem {n}"
        proofs := proofs + 1
      | _ =>
        if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
      if ci.getUsedConstantsAsSet.contains `sorryAx then throw <| IO.userError s!"placeholder {n}"
      selected := selected.insert n ci
    if selected.isEmpty then continue
    let start ← IO.monoMsNow
    try
      env ← env.replay selected
    catch err =>
      say s!"REJECTED\t{tag}\t{key}\t{err}"
      throw err
    say s!"CHECKED\t{tag}\t{key}\t{selected.size-skipped}\t{proofs}\t{skipped}\t{(← IO.monoMsNow) - start}"
    total := total + 1
    nc := nc + selected.size - skipped
    nth := nth + proofs
  let ctx : Core.Context := { fileName := "<checked>", fileMap := default }
  for n in roots do
    if (env.toKernelEnv.find? n).isNone then throw <| IO.userError s!"missing theorem {n}"
    let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx {env}
    for a in axs do
      if a != `Classical.choice && a != `Quot.sound && a != `propext then
        throw <| IO.userError s!"unexpected axiom {a}"
    say s!"AXIOMS\t{n}\t{axs}"
  say s!"COMPLETE\t{mode}\t{total}\t{nc}\t{nth}"
