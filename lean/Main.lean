import TIV

/-!
`tiv` command line (subset of spec §6.2).

  tiv check FILE.generic.mlir [--contract CONTRACT.json]
      Imports MLIR generic form and prints a JSON verdict on one line.
        {"status": "OK", ...}             parsed, round-tripped, in the fragment, well typed
        {"status": "UNSUPPORTED", ...}    outside TIV-Core-13.5 (spec §4, §4.6)
        {"status": "INVALID_INPUT", ...}  parse, round-trip, typing or contract failure
      Exit code 0 for OK, 1 for UNSUPPORTED, 2 for INVALID_INPUT.
  tiv roundtrip FILE.generic.mlir
-/

open TIV Lean

def verdict (status stage reason : String) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("status", Json.str status), ("stage", Json.str stage), ("reason", Json.str reason)] ++ extra)

partial def countOps (o : Op) : Nat :=
  1 + (o.regions.map fun r => (r.blocks.map fun b => (b.ops.map countOps).sum).sum).sum

def entryInfo (root : Op) : Option (String × List Ty) := do
  let e ← (Fragment.moduleShape root).toOption
  let name := ((e.attr? "sym_name").join.getD "\"\"").replace "\"" ""
  let b ← (e.regions.head?.bind (·.blocks.head?))
  return (name, b.args.map (·.2))

def check (path : String) (contract : Option String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let out (j : Json) (code : UInt32) : IO UInt32 := do IO.println j.compress; return code
  match Print.roundTrip text with
  | .error e =>
    let stage := if (Parse.parseModule text).toBool then "roundtrip" else "parse"
    out (verdict "INVALID_INPUT" stage e) 2
  | .ok root =>
    match Fragment.coverage root with
    | .error e => out (verdict "UNSUPPORTED" "coverage" e [("ops", Json.num (countOps root))]) 1
    | .ok () =>
      match Fragment.typecheck root with
      | .error e => out (verdict "INVALID_INPUT" "typecheck" e) 2
      | .ok () =>
        match contract with
        | none => out (verdict "OK" "typecheck" "" [("ops", Json.num (countOps root))]) 0
        | some cpath =>
          let ctext ← IO.FS.readFile cpath
          match Json.parse ctext with
          | .error e => out (verdict "INVALID_INPUT" "contract" s!"JSON parse error: {e}") 2
          | .ok j =>
            let some (name, params) := entryInfo root | out (verdict "INVALID_INPUT" "contract" "no entry") 2
            match Contract.validate j name params ((Sem.globalDefs root).map fun g => (g.name, g.elem, g.bits, g.writable)) ((Sem.allocaDefs root).map fun a => (a.res, a.elem, a.stride)) with
            | .error e => out (verdict "INVALID_INPUT" "contract" e) 2
            | .ok c => out (verdict "OK" "contract" "" [("ops", Json.num (countOps root)),
                                                         ("grid", Json.num c.grid),
                                                         ("relations", Json.num c.relations.length)]) 0

/-! ### `tiv run FILE --launch L.json` -/

def elemOfName (s : String) : Option ElemTy :=
  match s with
  | "i1" => some (.int 1) | "i8" => some (.int 8) | "i16" => some (.int 16) | "i32" => some (.int 32) | "i64" => some (.int 64)
  | "f16" | "bf16" | "f32" | "f64" | "tf32" | "f8E4M3FN" | "f8E5M2" | "f8E8M0FNU" | "f8E5M3FNU" => some (.float s)
  | _ => none

/-- Launch JSON: {"grid": n, "allocations": [{"elem": "i32", "values": [bit patterns], "writable": b}],
"args": [{"ptr": [alloc, element_offset]} | {"int": bit pattern}]}. -/
def parseLaunch (j : Json) : Except String Sem.Launch := do
  let grid ← j.getObjValAs? Nat "grid"
  let as ← j.getObjValAs? (Array Json) "allocations"
  let allocs ← as.toList.mapM fun a => do
    let e ← a.getObjValAs? String "elem"
    let some et := elemOfName e | throw s!"unknown elem {e}"
    let vals ← a.getObjValAs? (Array Nat) "values"
    let wr ← a.getObjValAs? Bool "writable"
    pure (et, vals.toList, wr)
  let args ← (← j.getObjValAs? (Array Json) "args").toList.mapM fun a => do
    match a.getObjValAs? (Array Nat) "ptr" with
    | .ok #[i, off] => pure (Sem.LArg.ptr i off)
    | _ => pure (Sem.LArg.int (← a.getObjValAs? Nat "int"))
  return { grid, allocs, args }

def runCmd (path lpath : String) (fuel : Nat) (o : Sem.Oracle := Sem.Oracle.canonical) : IO UInt32 := do
  let out (j : Json) (code : UInt32) : IO UInt32 := do IO.println j.compress; return code
  let text ← IO.FS.readFile path
  match Parse.parseModule text with
  | .error e => out (verdict "INVALID_INPUT" "parse" e) 2
  | .ok root =>
    match (Json.parse (← IO.FS.readFile lpath)) >>= parseLaunch with
    | .error e => out (verdict "INVALID_INPUT" "launch" e) 2
    | .ok L =>
      match Sem.handleB o fuel (Sem.program Sem.execModel root L) L.initState with
      | none => out (Json.mkObj [("status", Json.str "unsupported"), ("reason", Json.str "step budget exhausted"),
          ("memory", Json.arr #[]), ("race", Json.null), ("consistent", Json.bool true), ("events", Json.num 0)]) 0
      | some r =>
        let tr := r.2.trace
        let race := Sem.race? tr
        let consistent := Sem.consistentRF tr L.init
        let (status, reason) := match r.1 with
          | .ok () => ("ok", "")
          | .error (.ub m) => ("ub", m)
          | .error (.unsupported m) => ("unsupported", m)
          | .error .diverge => ("unsupported", "loop iteration bound exceeded (divergence, MD-26)")
        let mem := Json.arr ((Sem.Outcome.memory L r).toArray.map fun xs => Json.arr (xs.toArray.map fun (x : Nat) => toJson x))
        let raceJ := match race with
          | some (a, b) => Json.str s!"{repr a.kind} inst {a.inst} blk {a.blk} vs {repr b.kind} inst {b.inst} blk {b.blk} at {a.addr}"
          | none => Json.null
        out (Json.mkObj [("status", Json.str status), ("reason", Json.str reason), ("memory", mem),
                         ("race", raceJ), ("consistent", Json.bool consistent), ("events", Json.num tr.size)]) 0

/-! ### Lean-syntax emitter for certificates -/

def lit [Repr α] (x : α) : String := (reprArg x).pretty 100000000

mutual
  partial def emitOp : Op → String
    | .mk r n os a rs d i o =>
      s!"(TIV.Op.mk {lit r} {lit n} {lit os} {lit a} [{", ".intercalate (rs.map emitRegion)}] {lit d} {lit i} {lit o})"
  partial def emitRegion : Region → String
    | .mk bs => s!"(TIV.Region.mk [{", ".intercalate (bs.map emitBlock)}])"
  partial def emitBlock : Block → String
    | .mk l args ops => s!"(TIV.Block.mk {lit l} {lit args} [{", ".intercalate (ops.map emitOp)}])"
end

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", f] => check f none
  -- one line per file of the list: path, then the import status and reason (corpus-wide import audits)
  | ["check-batch", lst] => do
    for f in (← IO.FS.lines lst) do
      if f.isEmpty then continue
      let text ← IO.FS.readFile f
      let st := match Print.roundTrip text with
        | .error e => s!"INVALID_INPUT\t{e.take 100}"
        | .ok root => match Fragment.coverage root with
          | .error e => s!"UNSUPPORTED\t{e.take 100}"
          | .ok () => match Fragment.typecheck root with
            | .error e => s!"INVALID_INPUT\t{e.take 100}"
            | .ok () => "OK\t"
      IO.println s!"{f}\t{st}"
    return 0
  | ["check", f, "--contract", c] => check f (some c)
  | ["run", f, "--launch", l] => runCmd f l 5000000
  -- every unspecified lane (MD-3) takes the value v; comparing two choices shows which outputs depend on them
  | ["run", f, "--launch", l, "--unspec", v] => runCmd f l 5000000 { unspec := fun _ => v.toNat! }
  | ["verify", fp, fq] => do
    -- both programs must pass import (round trip, coverage, typing) as in `check`, so that a verdict is
    -- never given on a spelling the importer rejects
    for f in [fp, fq] do
      let st := match Print.roundTrip (← IO.FS.readFile f) with
        | .error e => some ("INVALID_INPUT", e)
        | .ok root => match Fragment.coverage root with
          | .error e => some ("UNSUPPORTED", e)
          | .ok () => match Fragment.typecheck root with
            | .error e => some ("INVALID_INPUT", e)
            | .ok () => none
      if let some (v, e) := st then
        IO.println (Json.mkObj [("verdict", Json.str v), ("reason", Json.str s!"{f}: {e}"), ("md2", Json.bool false)]).compress
        return 1
    match Parse.parseModule (← IO.FS.readFile fp), Parse.parseModule (← IO.FS.readFile fq) with
    | .ok P, .ok Q =>
      let ok := Check.check P Q
      -- `md2`: verified for the MD-2 poison semantics only (not under strict_ub)
      let md2 := ok || Check.checkLax P Q
      IO.println (Json.mkObj [("verdict", Json.str (if ok then "VERIFIED" else "UNKNOWN")),
        ("reason", Json.str (if ok then "" else Check.checkWhy P Q)), ("md2", Json.bool md2)]).compress
      return (if ok then 0 else 1)
    | _, _ => IO.println "parse error"; return 2
  -- whether no pure operation of the kernel reads `strictUB` (`Meta.strictFreeP`: no overflow flags)
  | ["strict-free", f] => do
    match Parse.parseModule (← IO.FS.readFile f) with
    | .ok P => IO.println (Json.mkObj [("strict_free", Json.bool (Meta.strictFreeP P))]).compress; return 0
    | .error e => IO.println e; return 2
  | ["emit", f] => do
    match Parse.parseModule (← IO.FS.readFile f) with
    | .ok P => IO.println (emitOp P); return 0
    | .error e => IO.println e; return 2
  | ["defined", f, "--launch", l] => do
    match Parse.parseModule (← IO.FS.readFile f), (Json.parse (← IO.FS.readFile l)) >>= parseLaunch with
    | .ok P, .ok L => IO.println (Json.mkObj [("defined", Json.bool (Meta.definedC Sem.execModel P L))]).compress; return 0
    | _, _ => IO.println "input error"; return 2
  | ["refute", fp, fq, "--launch", l] => do
    match Parse.parseModule (← IO.FS.readFile fp), Parse.parseModule (← IO.FS.readFile fq),
        (Json.parse (← IO.FS.readFile l)) >>= parseLaunch with
    | .ok P, .ok Q, .ok L =>
      IO.println (Json.mkObj [("obs", Json.bool (Meta.refutesB Sem.execModel P Q L)),
        ("ub", Json.bool (Meta.refutesUB Sem.execModel P Q L))]).compress
      return 0
    | _, _, _ => IO.println "input error"; return 2
  | ["refute-batch", fp, fq, "--launches", l] => do
    -- first launch (in file order) on which P is defined and Q is refuted; also the first on which P is defined
    match Parse.parseModule (← IO.FS.readFile fp), Parse.parseModule (← IO.FS.readFile fq),
        Json.parse (← IO.FS.readFile l) with
    | .ok P, .ok Q, .ok (Json.arr ls) =>
      let mut firstDefined : Option Nat := none
      for h : i in [0:ls.size] do
        match parseLaunch ls[i] with
        | .error _ => pure ()
        | .ok L =>
          if Meta.definedC Sem.execModel P L then
            if firstDefined.isNone then firstDefined := some i
            -- immediate undefined behavior (or a race) in Q is the more specific diagnosis (spec §7)
            let ub := Meta.refutesUB Sem.execModel P Q L
            let obs := !ub && Meta.refutesB Sem.execModel P Q L
            if obs || ub then
              IO.println (Json.mkObj [("index", Json.num i), ("kind", Json.str (if ub then "UB" else "OBS")),
                ("first_defined", match firstDefined with | some j => Json.num j | none => Json.null)]).compress
              return 0
      IO.println (Json.mkObj [("index", Json.null), ("first_defined",
        match firstDefined with | some j => Json.num j | none => Json.null)]).compress
      return 0
    | _, _, _ => IO.println "input error"; return 2
  | ["emit-contract", cj, f] => do
    match Parse.parseModule (← IO.FS.readFile f), Json.parse (← IO.FS.readFile cj) with
    | .ok root, .ok j =>
      let some (name, params) := entryInfo root | IO.println "no entry"; return 2
      match Contract.validate j name params ((Sem.globalDefs root).map fun g => (g.name, g.elem, g.bits, g.writable)) ((Sem.allocaDefs root).map fun a => (a.res, a.elem, a.stride)) with
      | .ok c => IO.println ((repr c).pretty 100000000); return 0
      | .error e => IO.println s!"contract error: {e}"; return 2
    | _, _ => IO.println "input error"; return 2
  | ["emit-contract-json", cj, f] => do
    -- the elaborated contract (globals, allocas and multicast replicas expanded, hidden arguments
    -- bound), for the driver's witness launches
    match Parse.parseModule (← IO.FS.readFile f), Json.parse (← IO.FS.readFile cj) with
    | .ok root, .ok j =>
      let some (name, params) := entryInfo root | IO.println "no entry"; return 2
      match Contract.validate j name params ((Sem.globalDefs root).map fun g => (g.name, g.elem, g.bits, g.writable)) ((Sem.allocaDefs root).map fun a => (a.res, a.elem, a.stride)) with
      | .ok c =>
        let al := c.allocs.map fun a => Json.mkObj ([("id", Json.str a.id), ("element_type", Json.str a.elem.render),
          ("element_count", toJson a.count), ("writable", Json.bool a.writable)] ++
          (match a.init with | some bs => [("init", Json.arr (bs.toArray.map toJson))] | none => []))
        let ar := c.args.map fun (i, b) => match b with
          | .pointer id off => Json.mkObj [("index", toJson i), ("kind", Json.str "pointer"), ("allocation", Json.str id), ("element_offset", toJson off)]
          | .integer w lo hi => Json.mkObj ([("index", toJson i), ("kind", Json.str "integer"), ("type", Json.str s!"i{w}")] ++
              (match lo, hi with | some l, some h => [("signed_min", toJson l), ("signed_max", toJson h)] | _, _ => []))
        IO.println (Json.mkObj [("allocations", Json.arr al.toArray), ("arguments", Json.arr ar.toArray)]).compress
        return 0
      | .error e => IO.println s!"contract error: {e}"; return 2
    | _, _ => IO.println "input error"; return 2
  | ["vacuous", cj, f] => do
    match Parse.parseModule (← IO.FS.readFile f), Json.parse (← IO.FS.readFile cj) with
    | .ok root, .ok j =>
      let some (name, params) := entryInfo root | IO.println "no entry"; return 2
      match Contract.validate j name params ((Sem.globalDefs root).map fun g => (g.name, g.elem, g.bits, g.writable)) ((Sem.allocaDefs root).map fun a => (a.res, a.elem, a.stride)) with
      | .ok c => IO.println (Json.mkObj [("vacuous", Json.bool (Contract.vacuousB c))]).compress; return 0
      | .error e => IO.println s!"contract error: {e}"; return 2
    | _, _ => IO.println "input error"; return 2
  | ["locksafe", cj, f] => do
    -- full-model safety for kernels with zero-initialized i32 lock words (`Meta.LockSafe.lock_safe`)
    match Parse.parseModule (← IO.FS.readFile f), Json.parse (← IO.FS.readFile cj) with
    | .ok root, .ok j =>
      let some (name, params) := entryInfo root | IO.println "no entry"; return 2
      match Contract.validate j name params ((Sem.globalDefs root).map fun g => (g.name, g.elem, g.bits, g.writable)) ((Sem.allocaDefs root).map fun a => (a.res, a.elem, a.stride)) with
      | .ok c =>
        IO.println (Json.mkObj [("locksafe", Json.bool (Meta.LockSafe.lockSafeB c root (.int 32))),
          ("bounded", Json.bool (Meta.boundedC c)), ("launches", Json.num (Meta.argCands c).length)]).compress; return 0
      | .error e => IO.println s!"contract error: {e}"; return 2
    | _, _ => IO.println "input error"; return 2
  | ["locksafe-why", cj, f] => do
    match Parse.parseModule (← IO.FS.readFile f), Json.parse (← IO.FS.readFile cj) with
    | .ok root, .ok j =>
      let some (name, params) := entryInfo root | IO.println "no entry"; return 2
      match Contract.validate j name params ((Sem.globalDefs root).map fun g => (g.name, g.elem, g.bits, g.writable)) ((Sem.allocaDefs root).map fun a => (a.res, a.elem, a.stride)), Sem.elabKernel root with
      | .ok c, some K =>
        IO.println s!"tchkA: {(Meta.DIA.tchkA K.body (fun _ => false)).isSome}"
        for args in Meta.argCands c do
          let L := Meta.zeroLaunch c args
          IO.println s!"admits zero launch: {c.admitsLaunch L}"
          for k in List.range L.grid do
            let r := Meta.Disj.canonRun Sem.execModel K L k Meta.LockSafe.b0
            let st := match r.1 with
              | .ok (cc, _) => s!"ok {repr cc}"
              | .error (.ub m) => s!"ub: {m}"
              | .error (.unsupported m) => s!"unsupported: {m}"
              | .error .diverge => "diverge"
            let tr := r.2.trace.toList
            let bad := tr.filter (fun e => !Meta.LockSafe.sideEvB (.int 32) r.2.allocs e)
            IO.println s!"block {k}: {st}; events {tr.length}; racefreeA {Meta.raceFreeFastA tr}; unspec {r.2.nunspec}; reduce {r.2.nreduce}; side violations {bad.length}"
        return 0
      | _, _ => IO.println "contract or elaboration error"; return 2
    | _, _ => IO.println "input error"; return 2
  | ["safe", cj, f] => do
    -- TIVSafe for contracts with bounded integer arguments (`Meta.safe_of_safeB`)
    match Parse.parseModule (← IO.FS.readFile f), Json.parse (← IO.FS.readFile cj) with
    | .ok root, .ok j =>
      let some (name, params) := entryInfo root | IO.println "no entry"; return 2
      match Contract.validate j name params ((Sem.globalDefs root).map fun g => (g.name, g.elem, g.bits, g.writable)) ((Sem.allocaDefs root).map fun a => (a.res, a.elem, a.stride)) with
      | .ok c =>
        -- bounded contracts: `safe_of_safeB`; unbounded integer arguments: `safe_of_safeTC`
        if Meta.boundedC c then
          IO.println (Json.mkObj [("safe", Json.bool (Meta.safeB c root)), ("bounded", Json.bool true),
            ("launches", Json.num (Meta.argCands c).length), ("method", Json.str "enumerate")]).compress
        else
          let ctl := match Sem.elabKernel root with
            | some kn => (Meta.tchkC kn.body (Meta.freeIdx c) (Meta.paramK kn)).isSome
            | none => false
          IO.println (Json.mkObj [("safe", Json.bool (Meta.safeTC c root)), ("bounded", Json.bool (Meta.boundedT c)),
            ("taint_check", Json.bool ctl),
            ("launches", Json.num (Meta.argCandsT c).length), ("method", Json.str "taint")]).compress
        return 0
      | .error e => IO.println s!"contract error: {e}"; return 2
    | _, _ => IO.println "input error"; return 2
  | ["admits", cj, f, "--launch", l] => do
    match Parse.parseModule (← IO.FS.readFile f), Json.parse (← IO.FS.readFile cj),
        (Json.parse (← IO.FS.readFile l)) >>= parseLaunch with
    | .ok root, .ok j, .ok L =>
      let some (name, params) := entryInfo root | IO.println "no entry"; return 2
      match Contract.validate j name params ((Sem.globalDefs root).map fun g => (g.name, g.elem, g.bits, g.writable)) ((Sem.allocaDefs root).map fun a => (a.res, a.elem, a.stride)) with
      | .ok c => IO.println (Json.mkObj [("admits", Json.bool (c.admitsLaunch L))]).compress; return 0
      | .error e => IO.println s!"contract error: {e}"; return 2
    | _, _, _ => IO.println "input error"; return 2
  | ["taint", f] => do
    match Parse.parseModule (← IO.FS.readFile f) with
    | .ok P =>
      let r := match Sem.elabKernel P with
        | none => "no kernel"
        | some K => match Meta.tchk K.body (fun _ => false) with
          | some _ => "ok"
          | none => match Meta.tchkWhy K.body (fun _ => false) with
            | .error e => s!"rejected: {e}"
            | .ok _ => "rejected (fixpoint)"
      IO.println (Json.mkObj [("taint", Json.str r)]).compress; return 0
    | _ => IO.println "input error"; return 2
  | ["canon-run", f, "--launch", l] => do
    -- diagnostic only (no claim): the canonical-oracle execution, choices taken canonically
    match Parse.parseModule (← IO.FS.readFile f), (Json.parse (← IO.FS.readFile l)) >>= parseLaunch with
    | .ok P, .ok L =>
      let r := Sem.handle Sem.Oracle.canonical (Sem.program Sem.execModel P L) L.initState
      let msg := match r with
        | (.ok (), s) =>
          if Meta.raceFreeFast s.trace.toList then s!"ok (unspec {s.nunspec})" else
            let tr := s.trace.toList.mergeSort Meta.addrLe
            let bad := (tr.zip (tr.drop 1)).find? fun (a, b) => a.addr == b.addr && Sem.conflict a b && !(Sem.hb a b || Sem.hb b a)
            match bad with
            | some (a, b) => s!"race at {a.addr}: {repr a.kind} blk {a.blk} inst {a.inst} / {repr b.kind} blk {b.blk} inst {b.inst} deps {b.deps}"
            | none => "race (not adjacent)"
        | (.error (.ub m), _) => s!"ub: {m}"
        | (.error (.unsupported m), _) => s!"unsupported: {m}"
        | (.error .diverge, _) => "unsupported: loop iteration bound exceeded (divergence, MD-26)"
      IO.println (Json.mkObj [("canon", Json.str msg)]).compress; return 0
    | _, _ => IO.println "input error"; return 2
  | ["explain", f, "--launch", l] => do
    -- why `definedB` holds or fails for this launch (canonical, choice-free execution)
    match Parse.parseModule (← IO.FS.readFile f), (Json.parse (← IO.FS.readFile l)) >>= parseLaunch with
    | .ok P, .ok L =>
      let r := Meta.handleNC (Sem.program Sem.execModel P L) L.initState
      let msg := match r with
        | none => "needs an unspecified value or a reduction order (masked load without padding, or reduce)"
        | some (.ok (), s) => if Meta.raceFreeFast s.trace.toList then "defined" else s!"race in {s.trace.size} events"
        | some (.error (.ub m), _) => s!"ub: {m}"
        | some (.error (.unsupported m), _) => s!"unsupported: {m}"
        | some (.error .diverge, _) => "unsupported: loop iteration bound exceeded (divergence, MD-26)"
      IO.println (Json.mkObj [("explain", Json.str msg)]).compress; return 0
    | _, _ => IO.println "input error"; return 2
  | ["decisions"] =>
    IO.println (Json.arr (Decisions.all.toArray.map fun d => Json.mkObj [("id", Json.str d.id),
      ("summary", Json.str d.summary), ("implemented_by", Json.arr (d.implementedBy.toArray.map fun n => Json.str n.toString))])).pretty
    return 0
  | ["roundtrip", f] =>
    match Print.roundTrip (← IO.FS.readFile f) with
    | .ok _ => IO.println "OK"; return 0
    | .error e => IO.println s!"FAIL {e}"; return 1
  | _ =>
    IO.eprintln "usage: tiv check FILE [--contract C] | tiv roundtrip FILE"
    return 3
