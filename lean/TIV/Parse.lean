/-
Parser for CUDA Tile IR in MLIR generic form, as printed by `cuda-tile-opt --mlir-print-op-generic`
at NVIDIA/cuda-tile v13.5.0 (spec §6.1). The parser is line based: the generic printer puts each
operation header on one line, opens regions with `({`, separates regions with `}, {`, and closes
them with `})` followed by the function type.
-/
import TIV.Syntax

namespace TIV.Parse

open TIV

abbrev P := Except String

/-! ### Character-level helpers -/

def isOpen (c : Char) : Bool := c == '(' || c == '<' || c == '[' || c == '{'
def isClose (c : Char) : Bool := c == ')' || c == '>' || c == ']' || c == '}'

/-- Split `s` on `sep` at nesting depth 0, ignoring separators inside double-quoted strings.
`->` is not treated as a closing angle bracket. Pieces are trimmed. -/
def splitTop (s : String) (sep : Char) : List String := Id.run do
  let cs := s.toList
  let mut out : Array String := #[]
  let mut cur : Array Char := #[]
  let mut depth : Int := 0
  let mut inStr := false
  let mut prev : Char := ' '
  for c in cs do
    if inStr then
      cur := cur.push c
      if c == '"' && prev != '\\' then inStr := false
    else if c == '"' then
      inStr := true; cur := cur.push c
    else if c == sep && depth == 0 then
      out := out.push (String.ofList cur.toList).trimAscii.toString; cur := #[]
    else
      if isOpen c then depth := depth + 1
      else if isClose c && !(c == '>' && prev == '-') then depth := depth - 1
      cur := cur.push c
    prev := c
  let last := (String.ofList cur.toList).trimAscii.toString
  if !last.isEmpty then out := out.push last
  return out.toList

/-- Index of the bracket closing the one opened at position `i` of `cs` (which must hold `o`). -/
def matchClose (cs : List Char) (i : Nat) (o c : Char) : Option Nat := Id.run do
  let mut depth : Int := 0
  let mut inStr := false
  let mut prev : Char := ' '
  let arr := cs.toArray
  for j in [i:arr.size] do
    let ch := arr[j]!
    if inStr then
      if ch == '"' && prev != '\\' then inStr := false
    else if ch == '"' then inStr := true
    else if ch == o then depth := depth + 1
    else if ch == c && !(c == '>' && prev == '-') then
      depth := depth - 1
      if depth == 0 then return some j
    prev := ch
  return none

def sub (cs : List Char) (a b : Nat) : String := String.ofList ((cs.drop a).take (b - a))

def strip (s : String) (pre : String) : Option String :=
  if s.startsWith pre then some (s.drop pre.length).toString else none

/-! ### Types -/

partial def parseElem (s : String) : P ElemTy := do
  let s := s.trimAscii.toString
  match strip s "ptr<" with
  | some rest =>
    if !rest.endsWith ">" then throw s!"bad pointer type {s}"
    let inner := (rest.dropEnd 1).toString
    match splitTop inner ',' with
    | [e] => return .ptr (← parseElem e) none
    | e :: more => return .ptr (← parseElem e) (some (", ".intercalate more))
    | [] => throw s!"empty pointer type {s}"
  | none =>
    match strip s "i" with
    | some w => match w.toNat? with
      | some n => return .int n
      | none => return .float s
    | none => return .float s

/-- Parse a leading `AxBx...` prefix (digits or `?` when `allowQ`) and return dims and the remainder. -/
def parseDims (s : String) (allowQ : Bool) : List Dim × String := Id.run do
  let mut rest := s
  let mut dims : Array Dim := #[]
  let mut go := true
  while go do
    let tok := (rest.takeWhile (fun c => c.isDigit || (allowQ && c == '?'))).toString
    let after := (rest.drop tok.length).toString
    if !tok.isEmpty && after.startsWith "x" then
      dims := dims.push (if tok == "?" then none else tok.toNat?)
      rest := (after.drop 1).toString
    else go := false
  return (dims.toList, rest)

def parseDimList (s : String) : P (List Dim) :=
  (splitTop s ',').mapM fun d =>
    if d == "?" then pure none else match d.toNat? with
      | some n => pure (some n)
      | none => throw s!"bad dimension {d}"

def parseTensorView (body : String) : P TensorViewTy := do
  let (dims, rest) := parseDims body true
  let parts := splitTop rest ','
  let mc := parts.getLast?.map (·.trimAscii.toString == "#cuda_tile.ptr_attr<multicast>") |>.getD false
  let parts := if mc then parts.dropLast else parts
  let r : TensorViewTy ← match parts with
  | [e] => pure { dims, elem := ← parseElem e, strides := none }
  | [e, st] =>
    match strip st "strides=[" with
    | some x => pure { dims, elem := ← parseElem e, strides := some (← parseDimList (x.dropEnd 1).toString) }
    | none => throw s!"bad tensor_view strides {st}"
  | _ => throw s!"bad tensor_view {body}"
  return { r with mc }

def parseTy (s : String) : P Ty := do
  let s := s.trimAscii.toString
  if s == "!cuda_tile.token" then return .token
  match strip s "!cuda_tile.tile<" with
  | some b =>
    let b := (b.dropEnd 1).toString
    let (dims, rest) := parseDims b false
    return .tile (dims.map (·.getD 0)) (← parseElem rest)
  | none =>
  match strip s "!cuda_tile.tensor_view<" with
  | some b => return .tensorView (← parseTensorView (b.dropEnd 1).toString)
  | none =>
  let view := match strip s "!cuda_tile.partition_view<" with
    | some b => some (b, 0)
    | none => match strip s "!cuda_tile.strided_view<" with
      | some b => some (b, 1)
      | none => (strip s "!cuda_tile.gather_scatter_view<").map (·, 2)
  match view with
  | some (b, kind) =>
    let parts := splitTop (b.dropEnd 1).toString ','
    let mut tile : List Nat := []
    let mut pad : Option String := none
    let mut tv : Option TensorViewTy := none
    let mut dm : Option (List Nat) := none
    let mut steps : Option (List Nat) := none
    let mut sparse : Option Nat := none
    for p in parts do
      if let some t := strip p "tile=(" then
        tile := ((t.dropEnd 1).toString.splitOn "x").filterMap String.toNat?
      else if let some v := strip p "padding_value = " then pad := some v
      else if let some v := strip p "tensor_view<" then tv := some (← parseTensorView (v.dropEnd 1).toString)
      else if let some v := strip p "dim_map=[" then
        dm := some ((splitTop (v.dropEnd 1).toString ',').filterMap String.toNat?)
      else if let some v := strip p "traversal_strides=[" then
        if kind != 1 then throw s!"traversal_strides outside a strided_view: {s}"
        steps := some ((splitTop (v.dropEnd 1).toString ',').filterMap String.toNat?)
      else if let some v := strip p "sparse_dim=" then
        if kind != 2 then throw s!"sparse_dim outside a gather_scatter_view: {s}"
        sparse := v.toNat?
      else throw s!"unknown view field {p}"
    if kind == 1 && steps.isNone then throw s!"strided_view without traversal_strides: {s}"
    if kind == 2 && sparse.isNone then throw s!"gather_scatter_view without sparse_dim: {s}"
    match tv with
    | some t => return .partitionView { tile, padding := pad, tv := t, dimMap := dm, steps, sparse }
    | none => throw s!"view without tensor_view: {s}"
  | none => return .other s

/-- Parse a function type `(a, b) -> c` or `(a) -> (b, c)` or `() -> ()`. -/
def parseSig (s : String) : P (List Ty × List Ty) := do
  let cs := s.trimAscii.toString.toList
  if cs.isEmpty then return ([], [])
  let some j := matchClose cs 0 '(' ')' | throw s!"bad signature {s}"
  let ins ← (splitTop (sub cs 1 j) ',').mapM parseTy
  let rest := (sub cs (j + 1) cs.length).trimAscii.toString
  let some r := strip rest "->" | throw s!"bad signature {s}"
  let r := r.trimAscii.toString
  let rc := r.toList
  if r.startsWith "(" && matchClose rc 0 '(' ')' == some (rc.length - 1) then
    return (ins, ← (splitTop (sub rc 1 (rc.length - 1)) ',').mapM parseTy)
  return (ins, [← parseTy r])

def parseAttrs (body : String) : List Attr :=
  (splitTop body ',').map fun e =>
    match splitTop e '=' with
    | [k] => { key := k, value := none }
    | k :: v => { key := k, value := some ("=".intercalate v) }
    | [] => { key := e, value := none }

/-! ### Operations -/

structure Header where
  results : Option Results
  name : String
  operands : List String
  attrs : Option (List Attr)
  rest : String

def parseHeader (line : String) : P Header := do
  let (res, line) ← do
    if line.startsWith "%" then
      let cs := line.toList
      match (line.splitOn " = ").head? with
      | some lhs =>
        let lhs := lhs.trimAscii.toString
        let rest := (line.drop (lhs.length + 3)).toString
        match lhs.splitOn ":" with
        | [n] => pure (some { name := n, count := 1 : Results }, rest)
        | [n, k] => pure (some { name := n, count := k.toNat! : Results }, rest)
        | _ => throw s!"bad result list {lhs} in {String.ofList (cs.take 80)}"
      | none => throw "bad header"
    else pure (none, line)
  let cs := line.toList
  if cs.head? != some '"' then throw s!"expected quoted op name: {(line.take 100).toString}"
  let some q := (cs.drop 1).idxOf? '"' | throw "unterminated op name"
  let name := sub cs 1 (q + 1)
  let i := q + 2
  if cs[i]? != some '(' then throw s!"expected operand list after {name}"
  let some j := matchClose cs i '(' ')' | throw "unbalanced operands"
  let ops := (splitTop (sub cs (i + 1) j) ',')
  let mut rest := (sub cs (j + 1) cs.length).trimAscii.toString
  let mut attrs : Option (List Attr) := none
  if rest.startsWith "<{" then
    let rc := rest.toList
    let some k := matchClose rc 1 '{' '}' | throw "unbalanced attributes"
    attrs := some (parseAttrs (sub rc 2 k))
    rest := (sub rc (k + 2) rc.length).trimAscii.toString
  return { results := res, name, operands := ops, attrs, rest }

/-- Parse a trailing `{discardable} : signature` or `: signature`. -/
def parseTail (s : String) : P (Option (List Attr) × List Ty × List Ty) := do
  let mut rest := s.trimAscii.toString
  let mut disc : Option (List Attr) := none
  if rest.startsWith "{" then
    let rc := rest.toList
    let some k := matchClose rc 0 '{' '}' | throw "unbalanced discardable attributes"
    disc := some (parseAttrs (sub rc 1 k))
    rest := (sub rc (k + 1) rc.length).trimAscii.toString
  let some sig := strip rest ":" | throw s!"expected ':' before signature, got {(rest.take 80).toString}"
  let (i, o) ← parseSig sig
  return (disc, i, o)

def cleanLine (l : String) : String :=
  let l := l.trimAscii.toString
  -- drop a trailing location `loc(...)`
  match (l.splitOn " loc(").head? with
  | some h => if l.endsWith ")" && (l.splitOn " loc(").length > 1 then h.trimAscii.toString else l
  | none => l

partial def parseOps (lines : Array String) (pos : Nat) : P (List Op × Nat) := do
  let mut ops : Array Op := #[]
  let mut p := pos
  while p < lines.size && !(lines[p]!.startsWith "}") do
    let (op, p') ← parseOp lines p
    ops := ops.push op
    p := p'
  return (ops.toList, p)
where
  parseOp (lines : Array String) (pos : Nat) : P (Op × Nat) := do
    let h ← parseHeader lines[pos]!
    let mut p := pos + 1
    let mut regions : Array Region := #[]
    let mut tail := h.rest
    if h.rest.startsWith "({" then
      let mut more := true
      while more do
        -- one block per region (the fragment has single-block regions)
        let mut label : Option String := none
        let mut args : List (String × Ty) := []
        if p < lines.size && lines[p]!.startsWith "^" then
          let l := lines[p]!
          let lc := l.toList
          match lc.idxOf? '(' with
          | some a =>
            label := some (sub lc 0 a)
            let some b := matchClose lc a '(' ')' | throw s!"bad block header {l}"
            args ← (splitTop (sub lc (a + 1) b) ',').mapM fun x => do
              match x.splitOn ": " with
              | n :: t => pure (n.trimAscii.toString, ← parseTy (": ".intercalate t))
              | [] => throw s!"bad block argument {x}"
          | none => label := some (l.dropEnd 1).toString
          p := p + 1
        let (body, p') ← parseOps lines p
        regions := regions.push (.mk [.mk label args body])
        p := p'
        if p ≥ lines.size then throw "unterminated region"
        let closing := lines[p]!
        p := p + 1
        if closing.startsWith "}, {" then pure ()
        else if closing.startsWith "})" then
          tail := (closing.drop 2).toString
          more := false
        else throw s!"bad region close {closing}"
    let (disc, ins, outs) ← parseTail tail
    return (.mk h.results h.name h.operands h.attrs regions.toList disc ins outs, p)

def parseModule (text : String) : P Op := do
  let lines := (text.splitOn "\n").map cleanLine |>.filter (fun l => !l.isEmpty && !l.startsWith "//" && !l.startsWith "#loc")
  let arr := lines.toArray
  let (ops, p) ← parseOps arr 0
  if p != arr.size then throw s!"trailing input at line {p}: {(arr[p]!.take 80).toString}"
  match ops with
  | [op] => return op
  | _ => throw s!"expected one top-level op, got {ops.length}"

end TIV.Parse
