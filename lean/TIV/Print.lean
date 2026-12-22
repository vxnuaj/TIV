/-
Printer from the TIV AST back to MLIR generic form (spec §6.1). Lines are printed without
indentation. The round trip compares against the input after the normalization in
`normalize`: each line trimmed, blank lines and location lines dropped, trailing `loc(...)` removed.
-/
import TIV.Syntax
import TIV.Parse

namespace TIV.Print

open TIV

def attrs (as : List Attr) : String :=
  ", ".intercalate (as.map fun a => match a.value with
    | some v => s!"{a.key} = {v}"
    | none => a.key)

def sig (ins outs : List Ty) : String :=
  let i := "(" ++ ", ".intercalate (ins.map Ty.render) ++ ")"
  let o := match outs with
    | [t] => t.render
    | ts => "(" ++ ", ".intercalate (ts.map Ty.render) ++ ")"
  s!"{i} -> {o}"

mutual
  partial def op (o : Op) : List String :=
    match o with
    | .mk res name operands as regions disc ins outs =>
      let lhs := match res with
        | some r => if r.count == 1 then s!"{r.name} = " else s!"{r.name}:{r.count} = "
        | none => ""
      let props := match as with | some l => s!" <\{{attrs l}}>" | none => ""
      let d := match disc with | some l => s!" \{{attrs l}}" | none => ""
      let head := s!"{lhs}\"{name}\"(" ++ ", ".intercalate operands ++ ")" ++ props
      match regions with
      | [] => [head ++ d ++ " : " ++ sig ins outs]
      | r :: rs =>
        let body := region r ++ (rs.foldl (fun acc x => acc ++ ["}, {"] ++ region x) [])
        [head ++ " ({"] ++ body ++ ["})" ++ d ++ " : " ++ sig ins outs]
  partial def region (r : Region) : List String :=
    r.blocks.foldl (fun acc b => acc ++ block b) []
  partial def block (b : Block) : List String :=
    match b with
    | .mk label args ops =>
      let hdr := match label with
        | some l =>
          if args.isEmpty then [l ++ ":"]
          else [l ++ "(" ++ ", ".intercalate (args.map fun (n, t) => s!"{n}: {t.render}") ++ "):"]
        | none => []
      hdr ++ ops.foldl (fun acc x => acc ++ op x) []
end

def normalize (text : String) : List String :=
  (text.splitOn "\n").map Parse.cleanLine |>.filter (fun l => !l.isEmpty && !l.startsWith "//" && !l.startsWith "#loc")

/-- Round trip check: parse, print, and compare with the normalized input. On failure returns the
first differing line pair. -/
def roundTrip (text : String) : Except String Op := do
  let m ← Parse.parseModule text
  let printed := op m
  let expected := normalize text
  if printed == expected then return m
  let pairs := (printed.zip expected).zipIdx
  match pairs.find? (fun ((a, b), _) => a != b) with
  | some ((a, b), i) => throw s!"round trip mismatch at line {i + 1}:\n  input:   {(b.take 200).toString}\n  printed: {(a.take 200).toString}"
  | none => throw s!"round trip length mismatch: printed {printed.length} lines, input {expected.length}"

end TIV.Print
