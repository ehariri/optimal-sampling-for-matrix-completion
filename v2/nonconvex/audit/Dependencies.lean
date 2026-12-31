import Lean

/-!
# Export the module graph and declaration references for dependencies.py

The normal invocation imports the completed Fast library. Names supplied
on the command line permit inspection of a smaller set during development.
The exporter never elaborates the proof sources or adds any declarations
to the imported environment. A reference in a value is kept separate from
a reference in a type. This lets the report trace proof bodies directly.
-/

open Lean

private def kind (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo .. => "axiom"
  | .thmInfo .. => "theorem"
  | .defnInfo .. => "def"
  | .opaqueInfo .. => "opaque"
  | .inductInfo .. => "inductive"
  | .ctorInfo .. => "constructor"
  | .recInfo .. => "recursor"
  | .quotInfo .. => "quotient"

private def emit (fields : Array Json) : IO Unit :=
  IO.println (Json.arr fields).compress

def main (args : List String) : IO Unit := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let roots := if args.isEmpty then ["Fast"] else args
  let env ← importModules (roots.toArray.map fun s => { module := s.toName }) {}
  let mut baseImports : Array Import := #[]
  for m in env.header.modules do
    unless (`Fast).isPrefixOf m.module do baseImports := baseImports.push { module := m.module }
  let base ← importModules baseImports {}
  emit #[toJson "toolchain", toJson Lean.versionString, toJson sysroot.toString]
  let mut names : Std.HashSet Name := {}
  for m in env.header.modules, data in env.header.moduleData do
    let isProject := (`Fast).isPrefixOf m.module
    let path ← findOLean m.module
    let imports := if isProject then data.imports.map (fun x => x.module.toString) else #[]
    emit #[toJson "module", toJson m.module.toString, toJson path.toString, toJson imports]
    if isProject then
      for c in data.constants do names := names.insert c.name
  let refs (e : Expr) := (e.getUsedConstants.filter names.contains).map Name.toString
  for m in env.header.modules, data in env.header.moduleData do
    unless (`Fast).isPrefixOf m.module do continue
    for c in data.constants do
      if let some old := base.toKernelEnv.find? c.name then
        unless old.levelParams == c.levelParams && old.type == c.type && old.value? true == c.value? true do
          throw (IO.userError s!"mismatch on {c.name}")
        emit #[toJson "base_copy", toJson c.name.toString]
      let safety := if c.isUnsafe then "unsafe" else if c.isPartial then "partial" else "safe"
      let valueRefs := match c.value? true with
        | some e => refs e
        | none => #[]
      emit #[toJson "declaration", toJson m.module.toString, toJson c.name.toString,
        toJson (kind c), toJson safety, toJson (refs c.type), toJson valueRefs]
