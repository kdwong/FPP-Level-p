import SharedGK.Modules.Basic
import Lean.Elab.Tactic.AsAuxLemma
import Lean.Util.CollectFVars
import Lean.Meta.Closure

/-! A scoped tactic for retaining a checked auxiliary proof. -/

open Lean Meta Elab Tactic

namespace ClassicalFPP.SectionFour

/-- Check the displayed proof as an auxiliary theorem, retaining shared local
definitions when closing its context. -/
elab "checked_auxiliary" " => " steps:tacticSeq : tactic => withMainContext do
  let line := ((← getFileMap).toPosition ((← getRef).getPos?.getD 0)).line
  let eventFile ← IO.getEnv "FPP45_KERNEL_EVENTS"
  let goal ← getMainGoal
  let remaining ← Tactic.run goal (evalTactic steps)
  let body ← instantiateMVars (mkMVar goal)
  if !remaining.isEmpty || body.hasSorry then
    if let some path := eventFile then
      let messages ← Core.getMessageLog
      IO.FS.withFile path .append fun handle ↦ do
        handle.putStrLn s!"Unresolved local theorem at line {line}"
        for message in (messages.toList.reverse.filter (fun m ↦ m.severity == .error)).take 3 do
          let detail ← message.toString
          handle.putStrLn (detail.take 850).toString
    throwError "The auxiliary proof has unresolved terms"
  let type ← instantiateMVars (← goal.getType)
  let context ← getLCtx
  let supported ← context.foldrM (fun decl used ↦ do
    if !used.fvarSet.contains decl.fvarId then
      return used
    let used := collectFVars used (← instantiateMVars decl.type)
    match decl.value? with
    | some value => return collectFVars used (← instantiateMVars value)
    | none => return used) (collectFVars (collectFVars {} type) body)
  let localIds := context.getFVarIds.filter supported.fvarSet.contains
  let locals := localIds.map mkFVar
  let args := (localIds.filter fun id ↦ !(context.get! id).isLet).map mkFVar
  let closedType ← mkForallFVars locals type (usedLetOnly := false)
  let closedBody ← mkLambdaFVars locals body (usedLetOnly := false)
  let traceKernel := (← getOptions).getBool `trace.Kernel false
  if let some path := eventFile then
    IO.FS.withFile path .append fun handle ↦ handle.putStrLn s!"Checking local theorem at line {line}"
  let result ← withOptions (fun opts ↦ if traceKernel then opts.setBool `Elab.async false else opts) do
    mkAuxTheorem closedType closedBody (zetaDelta := true) (cache := false)
  if let some path := eventFile then
    IO.FS.withFile path .append fun handle ↦ handle.putStrLn s!"Kernel accepted local theorem at line {line}"
  goal.assign (mkAppN result args)
  replaceMainGoal []

elab "proof_checkpoint" label:str : tactic => do
  if let some path ← IO.getEnv "FPP45_KERNEL_EVENTS" then
    IO.FS.withFile path .append fun handle ↦ handle.putStrLn label.getString

end ClassicalFPP.SectionFour
