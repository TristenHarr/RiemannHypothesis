import RiemannHypothesis.Deprecated.StrippingMonolith
open Lean

-- Walk the environment; for every user-written `OverflowResidueRH` declaration emit one JSON
-- object to /tmp/depgraph.jsonl:
--   n     : decl name
--   m     : module it lives in
--   d     : OverflowResidueRH constants used in its type + value (dependency edges)
--   concl : head constant of its conclusion type (what it constructs/proves)
--   hyps  : OverflowResidueRH head constants of its argument (hypothesis) types
-- `concl`/`hyps` give the PROVIDER relation needed to spine a modular proof (decl X with
-- `concl = T` inhabits hypothesis-type T that another decl lists in `hyps`).
-- Skips auto-generated decls (.rec/.mk/.casesOn/.injEq/...). Run: lake env lean depgraph_extract.lean

/-- Strip leading `∀`-binders, accumulating the head constants of the binder (argument)
    types; return (argument-type heads, conclusion expr). No instantiation: we only read
    head constants, which are unaffected by loose bvars. -/
partial def stripHyps (isO : Name → Bool) : Expr → Array Name → Array Name × Expr
  | .forallE _ t b _, acc =>
      let acc := match t.getAppFn.constName? with
        | some c => if isO c then acc.push c else acc
        | none   => acc
      stripHyps isO b acc
  | e, acc => (acc, e)

/-- Resolve raw used-constants to real dependency NODES, transitively expanding through Lean's
    auto-generated internal aux decls (`._proof_N`, `.match_N`, …). Those aux decls carry genuine
    proof-obligation dependencies but are filtered out as nodes, so without expansion a decl's
    proof-only deps that live inside its `_proof_N` lemma are invisible. Recurse ONLY through
    internal-detail aux decls — a normal decl dep is kept as-is, never transitively closed. -/
partial def expandDeps (env : Environment) (isO : Name → Bool)
    : List Name → NameSet → Array Name → Array Name
  | [], _, acc => acc
  | c :: rest, seen, acc =>
      if seen.contains c then expandDeps env isO rest seen acc
      else
        let seen := seen.insert c
        if !isO c then expandDeps env isO rest seen acc
        else if c.isInternalDetail then
          match env.find? c with
          | some cci =>
              let vu := match cci.value? (allowOpaque := true) with
                | some v => v.getUsedConstants
                | none => #[]
              let u := cci.type.getUsedConstants ++ vu
              expandDeps env isO (u.toList ++ rest) seen acc
          | none => expandDeps env isO rest seen acc
        else expandDeps env isO rest seen (acc.push c)

run_cmd do
  let env ← getEnv
  let pfx : Name := `OverflowResidueRH
  let isO := fun (n : Name) => pfx.isPrefixOf n
  let autoSuffix : List String :=
    ["rec", "recOn", "casesOn", "brecOn", "below", "ibelow", "binductionOn", "mk",
     "noConfusion", "noConfusionType", "injEq", "sizeOf", "toCtorIdx", "rawCast", "ofNat"]
  let isAuto := fun (n : Name) =>
    match n with
    | .str _ s => autoSuffix.contains s
    | _ => false
  let q := fun (n : Name) => "\"" ++ toString n ++ "\""
  let mods := env.allImportedModuleNames
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    let skipKind := match ci with
      | .ctorInfo _ => true
      | .recInfo _ => true
      | _ => false
    if isO n && !n.isInternalDetail && !isAuto n && !skipKind then
      let modName : String :=
        match env.getModuleIdxFor? n with
        | some idx => toString (mods[idx.toNat]!)
        | none => "current"
      let tdeps := ci.type.getUsedConstants
      -- `allowOpaque := true` is ESSENTIAL: `value?` hides theorem/opaque proofs by default
      -- (`thmInfo => if allowOpaque then some value else none`), so without it every theorem's
      -- proof-only dependencies are invisible and the spine under-counts edges.
      let vdeps := match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstants | none => #[]
      -- For a structure/inductive, the field types live in its constructor, not its `: Type`
      -- type. Fold the constructor's deps + argument-type heads (the fields) into this decl so
      -- that `structure Foo where f : Bar` records the dependency on `Bar`.
      let (ctorDeps, ctorHyps) := match ci with
        | .inductInfo iv =>
            iv.ctors.foldl (fun (ds, hs) c =>
              match env.find? c with
              | some cci => let (h2, _) := stripHyps isO cci.type #[]
                            (ds ++ cci.type.getUsedConstants, hs ++ h2)
              | none => (ds, hs)) ((#[] : Array Name), (#[] : Array Name))
        | _ => (#[], #[])
      -- Expand through `._proof_N`/`.match_N` aux decls so proof-obligation deps are not lost.
      let deps := (expandDeps env isO (tdeps ++ vdeps ++ ctorDeps).toList {} #[]
                    |>.filter (fun d => d != n)).toList.eraseDups
      let (hyps0, conclE) := stripHyps isO ci.type #[]
      let hypsU := ((hyps0 ++ ctorHyps).filter (fun h => h != n)).toList.eraseDups
      let concl := match conclE.getAppFn.constName? with
        | some c => if isO c then "\"" ++ toString c ++ "\"" else "null"
        | none   => "null"
      let dj := String.intercalate "," (deps.map q)
      let hj := String.intercalate "," (hypsU.map q)
      lines := lines.push
        ("{\"n\":" ++ q n ++ ",\"m\":\"" ++ modName ++ "\",\"d\":[" ++ dj ++
         "],\"concl\":" ++ concl ++ ",\"hyps\":[" ++ hj ++ "]}")
  IO.FS.writeFile "/tmp/depgraph.jsonl" (String.intercalate "\n" lines.toList ++ "\n")
  logInfo s!"wrote {lines.size} OverflowResidueRH decls to /tmp/depgraph.jsonl"
