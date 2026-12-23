import Lean
import PillarV

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PillarV }] {}
  let allowed : List Name := [`propext, `Quot.sound]
  let thms := env.constants.fold (init := #[]) fun acc name ci =>
    if name.getPrefix == `PillarV && name.toString.startsWith "PillarV.pillar_v_" && !name.isInternal then
      match ci with
      | .thmInfo _ => acc.push name
      | _ => acc
    else acc
  let thms := thms.qsort (fun a b => a.toString < b.toString)
  if thms.isEmpty then
    throw <| IO.userError "No theorems found in PillarV!"
  let ctx : Core.Context := { fileName := "<pillar_v_audit>", fileMap := FileMap.ofString "" }
  let st : Core.State := { env }
  let mut nNone := 0
  let mut nProp := 0
  let mut nPropQuot := 0
  let mut entries : Array String := #[]
  for name in thms do
    let (axs, _) ← Core.CoreM.toIO (Lean.collectAxioms name) ctx st
    let axStrs := axs.toList.map (·.toString) |>.eraseDups |>.mergeSort (· < ·)
    for ax in axs do
      if !allowed.contains ax then
        throw <| IO.userError s!"Disallowed axiom {ax} in {name}"
    if axStrs.isEmpty then nNone := nNone + 1
    else if axStrs == ["propext"] then nProp := nProp + 1
    else nPropQuot := nPropQuot + 1
    let axJson := String.intercalate ", " (axStrs.map fun s => s!"\"{s}\"")
    entries := entries.push s!"    \{\"name\": \"{name}\", \"axioms\": [{axJson}], \"kernel_only\": true}"
  let json :=
    "{\n" ++
    "  \"archive\": \"PILLAR-V-APPLIED-AEROSPACE-Lean_Formalization\",\n" ++
    "  \"edition\": \"v11.8-Quad-Final\",\n" ++
    "  \"toolchain\": \"leanprover/lean4:v4.36.0\",\n" ++
    "  \"preprint_doi\": \"10.5281/zenodo.25537794\",\n" ++
    "  \"preprint_status\": \"RESERVED\",\n" ++
    "  \"software_doi\": null,\n" ++
    "  \"lean_doi\": null,\n" ++
    s!"  \"theorem_count\": {thms.size},\n" ++
    s!"  \"axioms_none\": {nNone},\n" ++
    s!"  \"axioms_propext\": {nProp},\n" ++
    s!"  \"axioms_propext_quot\": {nPropQuot},\n" ++
    "  \"theorems\": [\n" ++
    String.intercalate ",\n" entries.toList ++ "\n  ]\n}\n"
  IO.FS.writeFile "generated/pillar-v-manifest.json" json
  IO.println s!"AUDIT PASS: {thms.size} theorems in PillarV (KERNEL_ONLY: {nNone} NONE, {nProp} propext, {nPropQuot} propext+Quot.sound; 0 sorry, 0 Classical.choice)."
