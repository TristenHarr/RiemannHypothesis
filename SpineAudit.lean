import RiemannHypothesis.Deprecated.StrippingMonolith

open Lean Elab Command in
elab "#rhmd_audit" : command => do
  let env ← getEnv
  let monoMod : Name := `RiemannHypothesis.Deprecated.StrippingMonolith
  let some monoIdx := env.getModuleIdx? monoMod | throwError "no mono"
  let isMono (n : Name) : Bool :=
    match env.getModuleIdxFor? n with | some i => i == monoIdx | none => false
  -- all monolith user decls + a fast lookup set of their string forms
  let allMono := env.constants.toList.filterMap (fun (n,_) =>
    if isMono n && !n.isInternal && (env.find? n).isSome then some n else none)
  let fullSet : Std.HashSet String := allMono.foldl (fun s n => s.insert n.toString) {}
  -- resolve a candidate string to monolith Names: exact, OverflowResidueRH-prefixed,
  -- or (fallback) any monolith name ending in "." ++ candidate.
  let resolve (c : String) : Array Name := Id.run do
    if fullSet.contains c then return #[c.toName]
    let pref := "OverflowResidueRH." ++ c
    if fullSet.contains pref then return #[pref.toName]
    -- suffix fallback
    let mut out : Array Name := #[]
    if c.length ≥ 8 then
      for n in allMono do
        if n.toString.endsWith ("." ++ c) then out := out.push n
    return out
  let rootsRaw := (← IO.FS.readFile "docs/rhmd-roots.txt").splitOn "\n"
  let mut roots : Array Name := #[]
  let mut resolved := 0
  for c in rootsRaw do
    let c := c.trim
    if c.isEmpty then continue
    let rs := resolve c
    if !rs.isEmpty then resolved := resolved + 1
    for r in rs do roots := roots.push r
  -- BFS transitive closure over getUsedConstants (type + value)
  let mut visited : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do
        if !visited.contains c then stack := stack.push c
      if let some v := ci.value? then
        for c in v.getUsedConstants do
          if !visited.contains c then stack := stack.push c
  let keep := allMono.filter (fun n => visited.contains n)
  let keepSet : NameSet := keep.foldl (·.insert ·) {}
  let move := allMono.filter (fun n => !keepSet.contains n)
  let lineOf (n : Name) : CommandElabM (Option (Nat × Nat)) := do
    match ← findDeclarationRanges? n with
    | some r => return some (r.range.pos.line, r.range.endPos.line)
    | none => return none
  let mut keepLines := 0
  let mut keepStr := "# KEEP (closure of rh.md-named decls)\n"
  for n in keep do
    if let some (a,b) := ← lineOf n then
      keepLines := keepLines + (b+1-a); keepStr := keepStr ++ s!"{a}\t{b}\t{n}\n"
  let mut moveLines := 0
  let mut moveStr := "# MOVE -> Deprecated/Orphans.lean\n"
  for n in move do
    if let some (a,b) := ← lineOf n then
      moveLines := moveLines + (b+1-a); moveStr := moveStr ++ s!"{a}\t{b}\t{n}\n"
  -- safety: private KEEP decls referenced by a MOVE decl would break cross-file
  let privKeep := keep.filter (fun n => isPrivateName n)
  IO.FS.writeFile "docs/spine-audit.keep.txt" keepStr
  IO.FS.writeFile "docs/spine-audit.drop.txt" moveStr
  logInfo m!"rh.md candidates resolved : {resolved}\n\
    KEEP (mono, in slim file) : {keep.length} decls, ~{keepLines} src-lines\n\
    MOVE (-> Orphans.lean)    : {move.length} decls, ~{moveLines} src-lines\n\
    private KEEP decls        : {privKeep.length} (if >0, check они not used by MOVE)"

#rhmd_audit
