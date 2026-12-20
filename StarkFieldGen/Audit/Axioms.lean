import Lean.Util.Path
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.Old
import StarkFieldGen.Cert.VerifiedOp
import StarkFieldGen.Cert.Inputs

/-!
# The axiom and attribute gate

`lake exe axiomcheck [MODULE REGISTRY]` is the gate of SPEC §4.2 and §4.3. It imports the roots
`StarkFieldGen`, `StarkFieldGen.Cert.Manifest` (the `manifest` executable), and this module,
together with `MODULE` if given, and reads the certificate registry `REGISTRY` (default
`StarkFieldGen.allCerts`). Modules outside the toolchain and the packages pinned by
`lake-manifest.json` are *audited*. It fails, naming the declaration, when

* `[module]`: a `.lean` file under `StarkFieldGen/` is not imported by any root, so it would be
  hashed into `inputsDigest` without being audited;
* `[decl]`: a declaration of an audited module depends on an axiom other than `propext`,
  `Classical.choice`, and `Quot.sound`, or states `@f = @g`. This covers every public theorem
  and every other declaration of the library;
* `[cert]`: a registered certificate depends on such an axiom, or reaches a constant of an
  audited module that is `unsafe`, `partial`, `opaque`, `@[implemented_by]`, or `@[extern]`.
  The manifest serializes certificates with compiled code, and these are the ways compiled code
  can differ from the definition the kernel checked;
* `[registry]`: an entry of the registry was not built by `cert% c`, or the registry, or a
  constant it reaches outside the certificates, is one of those constants. The manifest iterates
  the compiled registry, so a swapped registry would export certificates other than the audited
  ones.

`@f = @g` is the only statement `@[csimp]` accepts. Such a lemma makes compiled code call `g`
where the kernel term has `f`, so it could reach an `@[implemented_by]` constant that no walk
sees. The gate rejects the statement rather than the attribute because `attribute [local csimp]`
leaves no trace in the `.olean`.

Axioms are recomputed from the kernel terms, not read from the summaries stored in `.olean`
files. `StarkFieldGen/Check/Axioms.lean` pins the axioms of the headline theorems at build time;
this executable is the exhaustive check. Its `main` is in `AxiomCheck.lean`, outside
`StarkFieldGen/`, because importing this module next to the `manifest` root would otherwise put
two `main`s in one environment. Run it from the repository root after `lake build`, which builds
every root.
-/

namespace StarkFieldGen.Audit

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Roots of the toolchain and of the packages pinned by `lake-manifest.json`, which are part of
the TCB (SPEC §4.2). Every other module is audited, so a new dependency is audited until it is
added here. -/
def trustedRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
    `ImportGraph, `LeanSearchClient]

def isAuditedModule (mod : Name) : Bool := !trustedRoots.contains mod.getRoot

def isAudited (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => isAuditedModule env.header.moduleNames[i.toNat]!
  | none => true

/-- Constants that `info` refers to. An inductive type also refers to its constructors. -/
def refs : ConstantInfo → Array Name
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | info => info.type.getUsedConstants

/-- Axioms `c` depends on, memoized in the state. As in `#print axioms`, a constant on a cycle
(an inductive type and its constructors) sees the partial result of the others. -/
partial def axiomsOf (env : Environment) (c : Name) : StateM (NameMap NameSet) NameSet := do
  if let some s := (← get).find? c then return s
  modify (·.insert c {})
  let some info := env.find? c | return {}
  let mut acc : NameSet := if info matches .axiomInfo _ then {c} else {}
  for d in refs info do
    acc := acc ∪ (← axiomsOf env d)
  modify (·.insert c acc)
  return acc

/-- Why compiled code for `c` may differ from the definition the kernel checked. A `partial def`
is an `opaque` constant whose code comes from an auxiliary `_unsafe_rec` definition. Structural
and well-founded recursion also get an `_unsafe_rec` for the compiler, so only an `opaque` one
marks `partial`. -/
def compiledMismatch? (env : Environment) (c : Name) (info : ConstantInfo) : Option String :=
  if info.isUnsafe then some "unsafe"
  else if info.isPartial then some "partial"
  else if isExtern env c then some "@[extern]"
  else if (Compiler.getImplementedBy? env c).isSome then some "@[implemented_by]"
  else if info matches .opaqueInfo _ then
    some (if env.contains (Compiler.mkUnsafeRecName c) then "partial" else "opaque")
  else none

/-- Audited constants reachable from `c` whose compiled code may differ from their definition.
The walk stops at trusted constants, which cannot refer to audited modules. -/
partial def mismatches (env : Environment) (c : Name) :
    StateM (NameSet × Array (Name × String)) Unit := do
  if (← get).1.contains c || !isAudited env c then return
  modify fun (seen, found) => (seen.insert c, found)
  let some info := env.find? c | return
  if let some why := compiledMismatch? env c info then
    modify fun (seen, found) => (seen, found.push (c, why))
  for d in refs info do
    mismatches env d

/-- Read the kernel form of a list literal. Lean shares long literal tails with local lets. -/
partial def listElems (e : Expr) : Option (List Expr) :=
  if let .letE _ _ value body _ := e then listElems (body.instantiate1 value)
  else if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then (e.appFn!.appArg! :: ·) <$> listElems e.appArg!
  else none

/-- The certificate constants of `registry`. Each entry must be `cert% c`, that is
`CertEntry.mk` applied to the name of `c`, the indices, and the constant `c` itself. -/
def registryCerts (env : Environment) (registry : Name) : Except String (List Name) := do
  let some (.defnInfo v) := env.find? registry | throw s!"`{registry}` is not a definition"
  let some elems := listElems v.value | throw s!"`{registry}` is not a list literal"
  elems.mapM fun e => do
    let args := e.getAppArgs
    match e.isAppOfArity ``CertEntry.mk 6, args.back? with
    | true, some (.const c []) =>
      if args[0]! == toExpr c then pure c else throw s!"the entry for `{c}` records another name"
    | _, _ => throw s!"entry {e} is not `cert% c` for a constant `c`"

structure Violation where
  scope : String
  decl : Name
  detail : String

def axiomViolations (scope : String) (env : Environment) (decls : Array Name) :
    StateM (NameMap NameSet) (Array Violation) :=
  decls.foldlM (init := #[]) fun out c => do
    let bad := (← axiomsOf env c).toList.filter (!allowedAxioms.contains ·)
    return out ++ bad.toArray.map fun ax => ⟨scope, c, s!"depends on axiom `{ax}`"⟩

/-- The constants `mismatches` finds from `root`, skipping those in `seen`. -/
def walkViolations (scope : String) (env : Environment) (root : Name) (seen : NameSet := {}) :
    Array Violation :=
  let ((), (_, found)) := (mismatches env root).run (seen, #[])
  found.map fun (c, why) =>
    ⟨scope, root, if c == root then s!"is {why}" else s!"reaches `{c}`, which is {why}"⟩

/-- Declarations stating `@f = @g` for constants `f` and `g`, the form `@[csimp]` accepts. -/
def csimpViolations (env : Environment) (decls : Array Name) : Array Violation :=
  decls.filterMap fun c => do
    let (_, .const f _, .const g _) ← (← env.find? c).type.eq? | none
    return ⟨"decl", c, s!"states `@{f} = @{g}`, which `@[csimp]` can use to redirect compiled code"⟩

/-- The library and the roots of the `manifest` and `axiomcheck` executables. -/
def defaultRoots : Array Name :=
  #[`StarkFieldGen, `StarkFieldGen.Cert.Manifest, `StarkFieldGen.Audit.Axioms]

/-- The module that the repository-relative `.lean` file `path` defines. -/
def moduleOf (path : String) : Name :=
  ((path : System.FilePath).withExtension "").components.foldl .str .anonymous

/-- Project modules that no root imports. They are hashed into `inputsDigest`, so each must be
audited. -/
def unauditedModules (env : Environment) : IO (Array Violation) := do
  let modules := (← Inputs.paths).filter (·.endsWith ".lean") |>.map moduleOf
  return modules.filter (!env.header.moduleNames.contains ·) |>.map
    (Violation.mk "module" · "is not imported by any root, so it is not audited")

def run (extraRoots : Array Name) (registry : Name) (jsonReport : Bool := false) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules ((defaultRoots ++ extraRoots).map ({ module := · })) {}
  let moduleViolations ← unauditedModules env
  let audited := (List.range env.header.moduleNames.size).filter fun i =>
    isAuditedModule env.header.moduleNames[i]!
  let decls := audited.toArray.flatMap (env.header.moduleData[·]!.constNames)
  let registryResult : Array Name × Array Violation := match registryCerts env registry with
    | .ok certs => (certs.toArray, #[])
    | .error msg => (#[], #[⟨"registry", registry, msg⟩])
  let (certs, registryViolations) := registryResult
  let check : StateM (NameMap NameSet) (Array Violation) := do
    let declViolations ← axiomViolations "decl" env decls
    let certAxiomViolations ← axiomViolations "cert" env certs
    -- Each certificate is walked under its own name, so the registry walk skips them and covers
    -- the registry value, `CertEntry`, and the indices.
    let registryWalk := walkViolations "registry" env registry (certs.foldl (·.insert ·) {})
    return moduleViolations ++ registryViolations ++ declViolations ++
      csimpViolations env decls ++ certAxiomViolations ++
      certs.flatMap (walkViolations "cert" env ·) ++ registryWalk ++
      walkViolations "constants" env `StarkFieldGen.Manifest.babyBearConstants ++
      walkViolations "extensions" env `StarkFieldGen.Manifest.babyBearExtensions ++
      walkViolations "constants" env `StarkFieldGen.Manifest.koalaBearConstants ++
      walkViolations "extensions" env `StarkFieldGen.Manifest.koalaBearExtensions ++
      walkViolations "constants" env `StarkFieldGen.Manifest.mersenne31Constants ++
      walkViolations "extensions" env `StarkFieldGen.Manifest.mersenne31Extensions ++
      (if env.contains `StarkFieldGen.CustomField.constants then
        walkViolations "constants" env `StarkFieldGen.CustomField.constants else #[])
  let violations := (check.run {}).1
  for v in violations do
    IO.eprintln s!"FAIL [{v.scope}] {v.decl}: {v.detail}"
  let summary := s!"{decls.size} declarations in {audited.length} audited modules, " ++
    s!"{certs.size} certificate(s) in {registry}"
  if violations.isEmpty then
    if jsonReport then
      let theorems := decls.filter fun name => match env.find? name with
        | some (.thmInfo _) => true
        | _ => false
      let unique := (theorems ++ certs).foldl (fun (seen : NameSet) name => seen.insert name) {}
      let names := unique.toList.toArray.qsort fun x y => x.toString < y.toString
      let report : StateM (NameMap NameSet) (Array Json) := names.mapM fun decl => do
        let axioms := (← axiomsOf env decl).toList.map Name.toString |>.mergeSort
        return Json.mkObj [("declaration", toJson decl.toString), ("axioms", toJson axioms)]
      IO.println (Json.mkObj [("version", toJson (1 : Nat)),
        ("declarations", .arr (report.run {}).1)]).compress
    else
      IO.println s!"axiomcheck: OK, {summary}"
    return 0
  IO.eprintln s!"axiomcheck: {violations.size} violation(s), {summary}"
  return 1

def main : List String → IO UInt32
  | [] => run #[] ``StarkFieldGen.allCerts
  | ["--json"] => run #[] ``StarkFieldGen.allCerts true
  | ["--json", module, registry] => run #[module.toName] registry.toName true
  | [module, registry] => run #[module.toName] registry.toName
  | _ => do
    IO.eprintln "usage: lake exe axiomcheck [--json] [MODULE REGISTRY]"
    return 2

end StarkFieldGen.Audit
