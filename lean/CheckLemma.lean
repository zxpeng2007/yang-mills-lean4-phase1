import Lean

/-!
# CheckLemma — Hardened Kernel Replay, Provenance, Statement-Hash & Axiom Auditor

Invoked via:
  `lake env lean --run CheckLemma.lean <ModuleName> <TheoremName> <ExpectedStmtConst>`

Verifies at the Lean 4 kernel level that:
1. Full `Kernel.Environment.replay` succeeds across all imported project modules
   (`YangMillsMassGap*`), blocking `debug.skipKernelTC` / `run_cmd addDecl` tampering (`RT3-1`).
2. Both `<TheoremName>` (defined in `<ModuleName>`) and `<ExpectedStmtConst>` (defined in a
   non-`Outside` `YangMillsMassGap` module `≠ <ModuleName>`) pass owning-module provenance (`RT3-2`).
3. `<TheoremName>` type is definitionally equal to `<ExpectedStmtConst>`.
4. Its transitive axiom footprint contains **only** `[propext, Classical.choice, Quot.sound]`.
5. Emits a delimited, newline-escaped canonical DAG payload over all project constants (matched by
   owning module rather than name prefix, `RT3-5`) in `<ExpectedStmtConst>`'s closure (`RT3-4`),
   hashing types and definition bodies while excluding theorem proof terms (`RT3-8`).
-/

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def isProjectModule (m : Name) : Bool :=
  m == `YangMillsMassGap || m.toString.startsWith "YangMillsMassGap."

private def moduleOfName? (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]?
  | none => none

private def isProjectConst (env : Environment) (n : Name) : Bool :=
  match moduleOfName? env n with
  | some m => isProjectModule m
  | none => true

private partial def collectStmtConsts (env : Environment) (roots : List Name) : List Name :=
  let rec go (queue : List Name) (seen : NameSet) : NameSet :=
    match queue with
    | [] => seen
    | n :: rest =>
      if seen.contains n || !isProjectConst env n then
        go rest seen
      else
        let seen' := seen.insert n
        match env.find? n with
        | none => go rest seen'
        | some info =>
          let deps1 := info.type.getUsedConstants.toList
          let deps2 := match info with
            | .thmInfo _ => []
            | _ => match info.value? with
              | some v => v.getUsedConstants.toList
              | none => []
          let deps3 := match info with
            | .inductInfo val => val.ctors
            | .ctorInfo val => [val.induct]
            | .recInfo val => [val.getMajorInduct]
            | _ => []
          go (deps1 ++ deps2 ++ deps3 ++ rest) seen'
  (go roots {}).toList.mergeSort (fun a b => a.toString < b.toString)

private partial def collectAllProjectConsts (env : Environment) :
    IO (Std.HashMap Name ConstantInfo × Array Import) := do
  let mut declMap : Std.HashMap Name ConstantInfo := {}
  let mut neededNonProj : NameSet := {}
  for idx in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]!
    let mdata := env.header.moduleData[idx]!
    if isProjectModule m then
      for i in [:mdata.constNames.size] do
        declMap := declMap.insert mdata.constNames[i]! mdata.constants[i]!
      for imp in mdata.imports do
        if !isProjectModule imp.module then
          neededNonProj := neededNonProj.insert imp.module
  let imports := neededNonProj.toList.toArray.map
    (fun m => { module := m, importAll := true : Import })
  return (declMap, imports)

private def escapeField (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '<' => acc ++ "\\x3c"
    | '>' => acc ++ "\\x3e"
    | _ => acc.push c) ""

private def hasUnsafeDelimChars (s : String) : Bool :=
  s.contains '\n' || s.contains '\r' || (s.splitOn "<<<").length > 1 || (s.splitOn ">>>").length > 1

private structure DagState where
  seen : Std.HashMap Expr Nat := {}
  lines : Array String := #[]
  nextId : Nat := 0

private def internExpr (tag : String) (body : String) (e : Expr) : StateM DagState Nat := do
  let st ← get
  let id := st.nextId
  set { st with
    seen := st.seen.insert e id
    lines := st.lines.push s!"N{id}:{tag}({body})"
    nextId := id + 1 }
  return id

private partial def serExpr (e : Expr) : StateM DagState Nat := do
  if let some id := (← get).seen[e]? then
    return id
  match e with
  | .bvar i => internExpr "B" (toString i) e
  | .fvar fv => internExpr "F" (escapeField fv.name.toString) e
  | .mvar mv => internExpr "M" (escapeField mv.name.toString) e
  | .sort u => internExpr "S" (escapeField (toString u)) e
  | .const n us => internExpr "C" (escapeField s!"{n}{us}") e
  | .app f a =>
    let fi ← serExpr f
    let ai ← serExpr a
    internExpr "A" s!"{fi},{ai}" e
  | .lam n t b bi =>
    let ti ← serExpr t
    let bi' ← serExpr b
    internExpr "L" s!"{escapeField n.toString},{ti},{bi'},{repr bi}" e
  | .forallE n t b bi =>
    let ti ← serExpr t
    let bi' ← serExpr b
    internExpr "P" s!"{escapeField n.toString},{ti},{bi'},{repr bi}" e
  | .letE n t v b nd =>
    let ti ← serExpr t
    let vi ← serExpr v
    let bi' ← serExpr b
    internExpr "Z" s!"{escapeField n.toString},{ti},{vi},{bi'},{nd}" e
  | .lit l => internExpr "T" (escapeField (reprStr l)) e
  | .mdata _ x => serExpr x
  | .proj t i s =>
    let si ← serExpr s
    internExpr "J" s!"{escapeField t.toString},{i},{si}" e

private def renderStmtPayload (env : Environment) (consts : List Name) : String :=
  let (entries, st) := (do
    let mut out : Array String := #[]
    for cname in consts do
      if let some info := env.find? cname then
        let tid ← serExpr info.type
        let (hasVal, vid) ← match info with
          | .thmInfo _ => pure (false, 0)
          | _ => match info.value? with
            | some v =>
              let vi ← serExpr v
              pure (true, vi)
            | none => pure (false, 0)
        out := out.push s!"K:{escapeField cname.toString}:T={tid}:V={hasVal}:{vid}"
    return out).run {}
  String.intercalate "\n" (st.lines.toList ++ entries.toList)

def main (args : List String) : IO UInt32 := do
  match args with
  | [modStr, thmStr, expectedStr] =>
    initSearchPath (← findSysroot)
    let modName := modStr.toName
    let thmName := thmStr.toName
    let expectedName := expectedStr.toName
    let env ← importModules #[{ module := modName, importAll := true }] {}

    -- 1. Owning-module provenance checks for theorem and expected statement (RT3-2)
    let some thmInfo := env.find? thmName
      | do
        IO.eprintln s!"FAIL: Theorem `{thmName}` not found in module `{modName}`."
        return 1
    let some thmMod := moduleOfName? env thmName
      | do
        IO.eprintln s!"FAIL: Theorem `{thmName}` has no owning module."
        return 1
    if thmMod != modName then
      IO.eprintln s!"FAIL: Theorem `{thmName}` belongs to `{thmMod}`, expected `{modName}`."
      return 1
    let some _ := env.find? expectedName
      | do
        IO.eprintln s!"FAIL: Expected statement `{expectedName}` not found in environment."
        return 1
    let some expectedMod := moduleOfName? env expectedName
      | do
        IO.eprintln s!"FAIL: Expected statement `{expectedName}` has no owning module."
        return 1
    if !isProjectModule expectedMod then
      IO.eprintln s!"FAIL: Expected statement `{expectedName}` belongs to non-project module `{expectedMod}`."
      return 1
    if expectedMod == modName || expectedMod.toString.startsWith "YangMillsMassGap.Outside." then
      IO.eprintln s!"FAIL: Provenance violation: expected statement `{expectedName}` cannot be defined in `{expectedMod}`."
      return 1

    -- 2. Full Lean kernel replay of every project module declaration (RT3-1)
    let (declMap, nonProjImports) ← collectAllProjectConsts env
    let baseEnv ← importModules nonProjImports {}
    let _ ← Kernel.Environment.replay declMap baseEnv.toKernelEnv

    -- 3. Axiom footprint & definitional equality check
    let ctx : Core.Context := { fileName := "<CheckLemma>", fileMap := default }
    let coreState : Core.State := { env := env }
    let audit : Meta.MetaM (List Name × Bool) := do
      let axioms ← Lean.collectAxioms thmName
      let isEq ← Meta.isDefEq thmInfo.type (mkConst expectedName)
      return (axioms.toList, isEq)
    let (usedAxioms, isEq) ← audit.run'.toIO' ctx coreState
    let forbidden := usedAxioms.filter (fun ax => !allowedAxioms.contains ax)
    if !forbidden.isEmpty then
      IO.eprintln s!"FAIL: Forbidden axioms detected in `{thmName}`: {forbidden}"
      return 1
    if !isEq then
      IO.eprintln s!"FAIL: Type of `{thmName}` is NOT definitionally equal to `{expectedName}`."
      return 1

    -- 4. Statement closure extraction with delimiter-injection guard (RT3-4, RT3-5, RT3-8)
    let stmtConsts := collectStmtConsts env [expectedName]
    for cname in stmtConsts do
      if hasUnsafeDelimChars cname.toString then
        IO.eprintln s!"FAIL: Unsafe delimiter/control characters in closure constant `{escapeField cname.toString}`."
        return 1

    IO.println s!"PASS: `{thmName}` verified against `{expectedName}`."
    IO.println s!"REPLAY: verified ({declMap.size} project decls)"
    IO.println s!"EXPECTED_MOD: {expectedMod}"
    IO.println s!"AXIOMS: {usedAxioms}"
    IO.println "<<<STMT_PAYLOAD_BEGIN>>>"
    IO.println (renderStmtPayload env stmtConsts)
    IO.println "<<<STMT_PAYLOAD_END>>>"
    return 0
  | _ =>
    IO.eprintln "Usage: lake env lean --run CheckLemma.lean <ModuleName> <TheoremName> <ExpectedStmtConst>"
    return 2
