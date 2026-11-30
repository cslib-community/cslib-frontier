/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import CslibFrontier.Languages.SQL.JoinSize
import CslibFrontier.Languages.SQL.Simplify
import Lean.Data.Json.Basic
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer

/-!
# The verified SQL evaluator and simplifier on JSON specifications

`lake exe sql_eval [options] [INPUT.json | -]` reads a JSON specification of a typed SQL database
schema, bag table instances and a resolved query (or scalar expression), type-checks and evaluates
it directly through the formalized `Cslib.SQL` definitions (`Query.typeOf`, `Query.eval`,
`Expr.typeOf`, `Expr.eval`, `resolveColumn`), and prints deterministic JSON on standard output.

With `--simplify`, it also runs the proof-producing simplifier (`Cslib.SQL.Query.simplify` or
`Cslib.SQL.Expr.simplify`, certified by `Query.equiv_simplify` and `Expr.equiv_simplify`) and
includes the simplified AST, node count, evaluation result, bag multiplicities and whether the raw
and simplified evaluations agree identically. With `--join-size` (or automatically on equijoin nodes
when `--simplify` is set), it computes `Cslib.Streaming.joinSize` on the non-null key streams of
every equijoin `q₁ JOIN q₂ ON q₁.i = q₂.j` (`Query.eval_join_eqCols_length_eq_joinSize_filterMap`).

Options:
* `--simplify`: evaluate both the input and its `Cslib.SQL` simplification.
* `--join-size`: report `Cslib.Streaming.joinSize` for every equijoin node in a query.
* `--allow-ill-typed`: evaluate queries or expressions even when `typeOf` returns `none`.
* `--batch`: evaluate newline-delimited JSON specifications, printing one JSON line per input.
* `--pretty`: pretty-print JSON output instead of single-line compact JSON.
* `--self-test`: run the built-in regression checks covering every `Expr` and `Query` constructor.
* `--help`: print usage and schema summary.

Exit codes: `0` on successful evaluation (or passing `--self-test`), `1` on a reported SQL typing
or evaluation error (or failed `--self-test`), and `2` on bad command-line arguments, I/O errors or
malformed JSON specifications. The JSON parser, serializer, I/O and exit-code wrapper are not
verified; evaluation, typing, simplification and join-size computation are those of `Cslib.SQL` and
`Cslib.Streaming`.
-/

open Cslib.SQL Cslib.Streaming Lean

namespace SqlEval

/-! ### Command-line flags -/

/-- Options parsed from the command line. -/
structure Flags where
  simplify : Bool := false
  joinSize : Bool := false
  allowIllTyped : Bool := false
  batch : Bool := false
  pretty : Bool := false
  selfTest : Bool := false
  help : Bool := false
  input : Option String := none

def usageText : String :=
  "usage: sql_eval [--simplify] [--join-size] [--allow-ill-typed] [--batch] [--pretty]\n" ++
  "                [INPUT.json | -]\n" ++
  "       sql_eval --self-test | --help\n\n" ++
  "Evaluate a JSON-encoded Cslib.SQL query or expression against typed bag tables.\n\n" ++
  "Query JSON:\n" ++
  "  {\"tables\": [{\"name\": \"t\", \"columns\": [{\"name\": \"c\"," ++
  " \"type\": \"int|text|bool\",\n              \"qualifier\"?: \"t\"}]," ++
  " \"rows\": [[1, \"a\", true, null], ...]}],\n" ++
  "   \"query\": <query>}\n\n" ++
  "Query nodes (`op`):\n" ++
  "  table (name) | select (from, where) | project (from, exprs) |\n" ++
  "  join (left, right, on? | eq_cols?: [i, j]) | union_all (left, right) | distinct (from)\n\n" ++
  "Expr nodes (`op`):\n" ++
  "  lit (value) | null (type) | col (index) | col_name (name, qualifier?) |\n" ++
  "  unary (unop: not|neg|is_null|is_not_null, arg) | not/neg/is_null/is_not_null (arg) |\n" ++
  "  binary (binop: add|sub|mul|div|mod|eq|ne|lt|le|gt|ge|and|or|concat, left, right) |\n" ++
  "  in (arg, list) | case (when, then, else)\n\n" ++
  "Standalone expression JSON:\n" ++
  "  {\"context\": [\"int\", \"bool\"], \"row\": [7, null], \"expr\": <expr>}"

def parseArgs : List String → Flags → Except String Flags
  | [], fl => .ok fl
  | arg :: rest, fl =>
    match arg with
    | "--simplify" => parseArgs rest { fl with simplify := true }
    | "--join-size" => parseArgs rest { fl with joinSize := true }
    | "--allow-ill-typed" => parseArgs rest { fl with allowIllTyped := true }
    | "--batch" => parseArgs rest { fl with batch := true }
    | "--pretty" => parseArgs rest { fl with pretty := true }
    | "--self-test" => parseArgs rest { fl with selfTest := true }
    | "--help" | "-h" => parseArgs rest { fl with help := true }
    | "-" =>
      if fl.input.isSome then .error "at most one input file may be specified"
      else parseArgs rest { fl with input := some "-" }
    | s =>
      if s.startsWith "--" then .error s!"unknown flag '{s}'"
      else if fl.input.isSome then .error s!"unexpected extra argument '{s}'"
      else parseArgs rest { fl with input := some s }

/-! ### Deterministic JSON encoding -/

/-- Build a JSON object from `(key, value)` pairs; `Json.render` prints keys in sorted order. -/
def mkObj (fields : List (String × Json)) : Json :=
  Json.mkObj fields

def encodeSqlType : SqlType → String
  | .int => "int"
  | .text => "text"
  | .bool => "bool"

def encodeValue : Value → Json
  | .int z => .num ⟨z, 0⟩
  | .text s => .str s
  | .bool b => .bool b

def encodeDatum : Datum → Json
  | none => .null
  | some v => encodeValue v

def encodeEvalError : EvalError → String
  | .typeMismatch => "typeMismatch"
  | .divisionByZero => "divisionByZero"

def encodeResolveError : ResolveError → String
  | .unknownColumn => "unknownColumn"
  | .ambiguousColumn => "ambiguousColumn"

def encodeRow {n : ℕ} (r : Row n) : Json :=
  .arr <| Array.ofFn fun i : Fin n => encodeDatum (r i)

/-- Total order on `Datum` for canonical, deterministic bag output (`NULL < bool < int < text`). -/
def compareDatum : Datum → Datum → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some (.bool a), some (.bool b) => compare a b
  | some (.bool _), some _ => .lt
  | some _, some (.bool _) => .gt
  | some (.int a), some (.int b) => compare a b
  | some (.int _), some (.text _) => .lt
  | some (.text _), some (.int _) => .gt
  | some (.text a), some (.text b) => compare a b

def rowLe {n : ℕ} (r s : Row n) : Bool :=
  let rec go (k : ℕ) : Bool :=
    if h : k < n then
      match compareDatum (r ⟨k, h⟩) (s ⟨k, h⟩) with
      | .lt => true
      | .gt => false
      | .eq => go (k + 1)
    else true
  go 0

/-- Canonical bag representation: distinct rows sorted deterministically with exact multiplicity. -/
def encodeBag {n : ℕ} (rows : List (Row n)) : Json :=
  let distinctSorted := rows.dedup.mergeSort rowLe
  .arr <| distinctSorted.toArray.map fun r =>
    mkObj [("count", .num ⟨rows.count r, 0⟩), ("row", encodeRow r)]

def encodeColumn (c : Column) : Json :=
  let base := [("name", Json.str c.name), ("type", Json.str (encodeSqlType c.type))]
  mkObj <| match c.qualifier with
    | some q => ("qualifier", .str q) :: base
    | none => base

def encodeSchema {n : ℕ} (cols : Fin n → Column) (Γ : Fin n → SqlType) : Json :=
  .arr <| Array.ofFn fun i : Fin n =>
    encodeColumn { (cols i) with type := Γ i }

/-! ### AST serialization and size metrics -/

def encodeUnOp : UnOp → String
  | .not => "not"
  | .neg => "neg"
  | .isNull => "is_null"
  | .isNotNull => "is_not_null"

def encodeArithOp : ArithOp → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .mod => "mod"

def encodeCmpOp : CmpOp → String
  | .eq => "eq"
  | .ne => "ne"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"

def encodeBinOp : BinOp → String
  | .arith op => encodeArithOp op
  | .cmp op => encodeCmpOp op
  | .and => "and"
  | .or => "or"
  | .concat => "concat"

def exprNodeCount {n : ℕ} : Expr n → ℕ
  | .lit _ | .null _ | .col _ => 1
  | .unary _ e => 1 + exprNodeCount e
  | .binary _ e₁ e₂ => 1 + exprNodeCount e₁ + exprNodeCount e₂
  | .inList e _ => 1 + exprNodeCount e
  | .caseWhen c a b => 1 + exprNodeCount c + exprNodeCount a + exprNodeCount b

def encodeExpr {n : ℕ} : Expr n → Json
  | .lit v => mkObj [("op", .str "lit"), ("value", encodeValue v)]
  | .null τ => mkObj [("op", .str "null"), ("type", .str (encodeSqlType τ))]
  | .col i => mkObj [("index", .num ⟨i.val, 0⟩), ("op", .str "col")]
  | .unary op e =>
    mkObj [("arg", encodeExpr e), ("op", .str "unary"), ("unop", .str (encodeUnOp op))]
  | .binary op e₁ e₂ =>
    mkObj [("binop", .str (encodeBinOp op)), ("left", encodeExpr e₁), ("op", .str "binary"),
      ("right", encodeExpr e₂)]
  | .inList e vs =>
    mkObj [("arg", encodeExpr e), ("list", .arr (vs.toArray.map encodeDatum)), ("op", .str "in")]
  | .caseWhen c a b =>
    mkObj [("else", encodeExpr b), ("op", .str "case"), ("then", encodeExpr a),
      ("when", encodeExpr c)]

def queryNodeCount {S : DbSchema} : {n : ℕ} → Query S n → ℕ
  | _, .table _ => 1
  | _, .select p q => 1 + exprNodeCount p + queryNodeCount q
  | _, .project (k := k) es q =>
    1 + ((List.finRange k).map fun i => exprNodeCount (es i)).sum + queryNodeCount q
  | _, .join θ q₁ q₂ => 1 + exprNodeCount θ + queryNodeCount q₁ + queryNodeCount q₂
  | _, .unionAll q₁ q₂ => 1 + queryNodeCount q₁ + queryNodeCount q₂
  | _, .distinct q => 1 + queryNodeCount q

def encodeQuery {S : DbSchema} (tableName : S.Table → String) : {n : ℕ} → Query S n → Json
  | _, .table t => mkObj [("name", .str (tableName t)), ("op", .str "table")]
  | _, .select p q =>
    mkObj [("from", encodeQuery tableName q), ("op", .str "select"), ("where", encodeExpr p)]
  | _, .project es q =>
    mkObj [("exprs", .arr (Array.ofFn fun i => encodeExpr (es i))),
      ("from", encodeQuery tableName q), ("op", .str "project")]
  | _, .join θ q₁ q₂ =>
    mkObj [("left", encodeQuery tableName q₁), ("on", encodeExpr θ), ("op", .str "join"),
      ("right", encodeQuery tableName q₂)]
  | _, .unionAll q₁ q₂ =>
    mkObj [("left", encodeQuery tableName q₁), ("op", .str "union_all"),
      ("right", encodeQuery tableName q₂)]
  | _, .distinct q =>
    mkObj [("from", encodeQuery tableName q), ("op", .str "distinct")]

/-! ### Equijoin size inspection via `Cslib.Streaming.joinSize` -/

/-- Detect whether a join predicate `θ : Expr (n + m)` is an equijoin `q₁.i = q₂.j` (or swapped). -/
def asEquijoinCols {n m : ℕ} : Expr (n + m) → Option (Fin n × Fin m)
  | .binary (.cmp .eq) (.col a) (.col b) =>
    if ha : a.val < n then
      if hb : n ≤ b.val then some (⟨a.val, ha⟩, ⟨b.val - n, by omega⟩) else none
    else if hb : b.val < n then
      if ha' : n ≤ a.val then some (⟨b.val, hb⟩, ⟨a.val - n, by omega⟩) else none
    else none
  | _ => none

/-- Compute `Cslib.Streaming.joinSize` on the non-null keys of every equijoin in `q` whose inputs
succeed, alongside the actual row count returned by `Query.eval`. -/
def collectEquijoinSizes {S : DbSchema} (D : Database S) : {n : ℕ} → Query S n → List Json
  | _, .table _ => []
  | _, .select _ q => collectEquijoinSizes D q
  | _, .project _ q => collectEquijoinSizes D q
  | _, .unionAll q₁ q₂ => collectEquijoinSizes D q₁ ++ collectEquijoinSizes D q₂
  | _, .distinct q => collectEquijoinSizes D q
  | _, .join θ q₁ q₂ =>
    let sub := collectEquijoinSizes D q₁ ++ collectEquijoinSizes D q₂
    match asEquijoinCols θ, q₁.eval D, q₂.eval D, (Query.join θ q₁ q₂).eval D with
    | some (i, j), .ok rs, .ok ss, .ok ts =>
      let js := joinSize (rs.filterMap (· i)) (ss.filterMap (· j))
      let entry := mkObj [
        ("joinRows", .num ⟨ts.length, 0⟩),
        ("joinSize", .num ⟨js, 0⟩),
        ("leftCol", .num ⟨i.val, 0⟩),
        ("leftRows", .num ⟨rs.length, 0⟩),
        ("matchesJoinRows", .bool (ts.length == js)),
        ("rightCol", .num ⟨j.val, 0⟩),
        ("rightRows", .num ⟨ss.length, 0⟩)
      ]
      sub ++ [entry]
    | _, _, _, _ => sub

/-! ### JSON parsing into `Cslib.SQL` types -/

def getField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k

def getOptField (j : Json) (k : String) : Option Json :=
  (j.getObjVal? k).toOption

def parseExactInt : Json → Except String ℤ
  | .num n =>
    if n.exponent == 0 then .ok n.mantissa
    else .error s!"expected integer, got non-integer number {Json.num n}"
  | .str s =>
    match s.toInt? with
    | some z => .ok z
    | none => .error s!"expected integer string, got '{s}'"
  | j => .error s!"expected integer, got {j.compress}"

def parseExactNat (j : Json) : Except String ℕ := do
  let z ← parseExactInt j
  if z < 0 then .error s!"expected non-negative integer, got {z}"
  else .ok z.toNat

def parseSqlType : Json → Except String SqlType
  | .str s =>
    match s.toLower with
    | "int" | "integer" => .ok .int
    | "text" | "string" | "varchar" => .ok .text
    | "bool" | "boolean" => .ok .bool
    | _ => .error s!"unknown SQL type '{s}' (expected int, text, or bool)"
  | j => .error s!"expected SQL type string, got {j.compress}"

/-- Parse a non-null `Value` from plain JSON (`42`, `"hi"`, `true`) or a tagged object
(`{"int": 42}`, `{"text": "hi"}`, `{"string": "hi"}`, `{"bool": true}`). -/
def parseValue : Json → Except String Value
  | .bool b => .ok (.bool b)
  | .num n =>
    if n.exponent == 0 then .ok (.int n.mantissa)
    else .error s!"decimal/floating numbers are not in Cslib.SQL: {Json.num n}"
  | .str s => .ok (.text s)
  | .null => .error "expected non-null SQL value, got null (use `null` expr node for NULL literal)"
  | j@(.obj _) =>
    if let some v := getOptField j "int" then .int <$> parseExactInt v
    else if let some v := getOptField j "text" then .text <$> v.getStr?
    else if let some v := getOptField j "string" then .text <$> v.getStr?
    else if let some v := getOptField j "bool" then .bool <$> v.getBool?
    else .error s!"unrecognized value object {j.compress}"
  | j => .error s!"expected SQL scalar value, got {j.compress}"

/-- Parse a `Datum` (`Option Value`): `null` or `{"null": true}` yields `none`. -/
def parseDatum : Json → Except String Datum
  | .null => .ok none
  | j@(.obj _) =>
    if let some b := getOptField j "null" then
      match b with
      | .bool true | .null => .ok none
      | _ => some <$> parseValue j
    else some <$> parseValue j
  | j => some <$> parseValue j

def parseUnOp (s : String) : Except String UnOp :=
  match s with
  | "not" | "NOT" => .ok .not
  | "neg" | "NEG" => .ok .neg
  | "is_null" | "isNull" | "IS NULL" => .ok .isNull
  | "is_not_null" | "isNotNull" | "IS NOT NULL" => .ok .isNotNull
  | _ => .error s!"unknown unary operator '{s}'"

def parseBinOp (s : String) : Except String BinOp :=
  match s with
  | "add" | "+" => .ok (.arith .add)
  | "sub" | "-" => .ok (.arith .sub)
  | "mul" | "*" => .ok (.arith .mul)
  | "div" | "/" => .ok (.arith .div)
  | "mod" | "%" => .ok (.arith .mod)
  | "eq" | "=" => .ok (.cmp .eq)
  | "ne" | "<>" | "!=" => .ok (.cmp .ne)
  | "lt" | "<" => .ok (.cmp .lt)
  | "le" | "<=" => .ok (.cmp .le)
  | "gt" | ">" => .ok (.cmp .gt)
  | "ge" | ">=" => .ok (.cmp .ge)
  | "and" | "AND" => .ok .and
  | "or" | "OR" => .ok .or
  | "concat" | "||" => .ok .concat
  | _ => .error s!"unknown binary operator '{s}'"

def parseOptQualifier (j : Json) : Except String (Option String) :=
  match getOptField j "qualifier" with
  | none | some .null => .ok none
  | some q => some <$> q.getStr?

/-- Parse an expression over `n` columns, resolving `col_name` references through
`Cslib.SQL.resolveColumn`. -/
partial def parseExpr {n : ℕ} (cols : Fin n → Column) (j : Json) : Except String (Expr n) := do
  -- Shorthand single-key objects: `{"lit": v}`, `{"null": "int"}`, `{"col": i}`.
  if (getOptField j "op").isNone then
    if let some v := getOptField j "lit" then return .lit (← parseValue v)
    if let some τ := getOptField j "null" then return .null (← parseSqlType τ)
    if let some idxJ := getOptField j "col" then
      let idx ← parseExactNat idxJ
      if h : idx < n then return .col ⟨idx, h⟩
      else throw s!"column index {idx} out of bounds for arity {n}"
  let op ← (← getField j "op").getStr?
  match op with
  | "lit" => .lit <$> parseValue (← getField j "value")
  | "null" => .null <$> parseSqlType (← getField j "type")
  | "col" =>
    let idx ← parseExactNat (← getField j "index")
    if h : idx < n then .ok (.col ⟨idx, h⟩)
    else .error s!"column index {idx} out of bounds for arity {n}"
  | "col_name" | "colName" =>
    let name ← (← getField j "name").getStr?
    let qual ← parseOptQualifier j
    match resolveColumn cols qual name with
    | .ok i => .ok (.col i)
    | .error err =>
      let ref := match qual with | some q => s!"{q}.{name}" | none => name
      .error s!"column resolution failed for '{ref}': {encodeResolveError err}"
  | "unary" =>
    let uop ← parseUnOp (← (← getField j "unop").getStr?)
    let arg ← parseExpr cols (← getField j "arg")
    .ok (.unary uop arg)
  | "not" | "neg" | "is_null" | "isNull" | "is_not_null" | "isNotNull" =>
    let uop ← parseUnOp op
    let arg ← parseExpr cols (← getField j "arg")
    .ok (.unary uop arg)
  | "binary" =>
    let bop ← parseBinOp (← (← getField j "binop").getStr?)
    let lhs ← parseExpr cols (← getField j "left")
    let rhs ← parseExpr cols (← getField j "right")
    .ok (.binary bop lhs rhs)
  | "in" | "in_list" | "inList" =>
    let arg ← parseExpr cols (← getField j "arg")
    let rawList ← (← getField j "list").getArr?
    let vs ← rawList.toList.mapM parseDatum
    .ok (.inList arg vs)
  | "case" | "case_when" | "caseWhen" =>
    let c ← parseExpr cols (← getField j "when")
    let a ← parseExpr cols (← getField j "then")
    let b ← parseExpr cols (← getField j "else")
    .ok (.caseWhen c a b)
  | other =>
    let bop ← parseBinOp other
    let lhs ← parseExpr cols (← getField j "left")
    let rhs ← parseExpr cols (← getField j "right")
    .ok (.binary bop lhs rhs)

def parseColumn (j : Json) : Except String Column := do
  let name ← (← getField j "name").getStr?
  let τ ← parseSqlType (← getField j "type")
  let qual ← parseOptQualifier j
  return { qualifier := qual, name := name, type := τ }

def parseRow (n : ℕ) (j : Json) : Except String (Row n) := do
  let cells ← j.getArr?
  if h : cells.size = n then
    let ds ← cells.mapM parseDatum
    if hd : ds.size = n then
      return fun i : Fin n => ds[i.val]'(by omega)
    else
      throw "internal row size mismatch"
  else
    throw s!"expected row of {n} columns, got {cells.size}"

/-- A parsed table definition with its typed rows. -/
structure ParsedTable where
  name : String
  cols : Array Column
  rows : List (Row cols.size)

def parseTable (j : Json) : Except String ParsedTable := do
  let name ← (← getField j "name").getStr?
  let colArr ← (← getField j "columns").getArr?
  let cols ← colArr.mapM parseColumn
  let rowArr ← match getOptField j "rows" with
    | none => pure #[]
    | some r => r.getArr?
  let rows ← rowArr.toList.mapM (parseRow cols.size)
  return { name, cols, rows }

/-- Build a `Cslib.SQL.DbSchema` and `Database` from an array of parsed tables. -/
abbrev buildSchema (tables : Array ParsedTable) : DbSchema where
  Table := Fin tables.size
  arity t := tables[t].cols.size
  columns t i := tables[t].cols[i]

def buildDatabase (tables : Array ParsedTable) : Database (buildSchema tables) :=
  fun t : Fin tables.size => tables[t].rows

def findTable (tables : Array ParsedTable) (name : String) : Except String (Fin tables.size) :=
  match (List.finRange tables.size).find? fun i => tables[i].name == name with
  | some i => .ok i
  | none => .error s!"unknown table '{name}'"

/-- A parsed query bundled with its output arity and column metadata. -/
structure SomeQuery (S : DbSchema) where
  arity : ℕ
  query : Query S arity
  cols : Fin arity → Column

def parseProjectItem {n : ℕ} (inCols : Fin n → Column) (idx : ℕ) (j : Json) :
    Except String (Expr n × Column) := do
  let (e, aliasName, qual) ←
    match getOptField j "expr" with
    | some ej =>
      let e ← parseExpr inCols ej
      let a ← match getOptField j "alias" with
        | some aj => some <$> aj.getStr?
        | none => pure none
      let q ← parseOptQualifier j
      pure (e, a, q)
    | none =>
      let e ← parseExpr inCols j
      pure (e, none, none)
  let baseCol : Column := match e with
    | .col i => inCols i
    | _ => { qualifier := none, name := s!"col_{idx}", type := .bool }
  let inferredType := (e.typeOf fun i => (inCols i).type).getD baseCol.type
  let outCol : Column := {
    qualifier := match aliasName with | some _ => qual | none => baseCol.qualifier
    name := aliasName.getD baseCol.name
    type := inferredType
  }
  return (e, outCol)

/-- Parse a `Query` over `buildSchema tables` covering all six `Cslib.SQL.Query` constructors. -/
partial def parseQuery (tables : Array ParsedTable) (j : Json) :
    Except String (SomeQuery (buildSchema tables)) := do
  let S := buildSchema tables
  let op ← (← getField j "op").getStr?
  match op with
  | "table" =>
    let name ← (← getField j "name").getStr?
    let t : (buildSchema tables).Table ← findTable tables name
    return ⟨S.arity t, .table t, S.columns t⟩
  | "select" | "filter" =>
    let sub ← parseQuery tables (← getField j "from")
    let predJson ← match getOptField j "where" with
      | some w => pure w
      | none => getField j "predicate"
    let p ← parseExpr sub.cols predJson
    return ⟨sub.arity, .select p sub.query, sub.cols⟩
  | "project" =>
    let sub ← parseQuery tables (← getField j "from")
    let rawExprs ← (← getField j "exprs").getArr?
    let items ← (List.range rawExprs.size).toArray.mapM fun idx => do
      if h : idx < rawExprs.size then parseProjectItem sub.cols idx rawExprs[idx]
      else throw "internal index error"
    let k := items.size
    let es : Fin k → Expr sub.arity := fun i => (items[i]).1
    let outCols : Fin k → Column := fun i => (items[i]).2
    return ⟨k, .project es sub.query, outCols⟩
  | "join" =>
    let lhs ← parseQuery tables (← getField j "left")
    let rhs ← parseQuery tables (← getField j "right")
    let joinedCols : Fin (lhs.arity + rhs.arity) → Column := Fin.append lhs.cols rhs.cols
    let θ : Expr (lhs.arity + rhs.arity) ←
      match getOptField j "eq_cols" with
      | some eqJ =>
        let pair ← eqJ.getArr?
        if hp : pair.size = 2 then
          let li ← parseExactNat pair[0]
          let rj ← parseExactNat pair[1]
          if hli : li < lhs.arity then
            if hrj : rj < rhs.arity then
              pure (Expr.eqCols ⟨li, hli⟩ ⟨rj, hrj⟩)
            else throw s!"right equijoin column {rj} out of bounds for arity {rhs.arity}"
          else throw s!"left equijoin column {li} out of bounds for arity {lhs.arity}"
        else throw "`eq_cols` must be a two-element array [leftCol, rightCol]"
      | none =>
        match getOptField j "on" with
        | none => pure (.lit (.bool true))
        | some onJ => parseExpr joinedCols onJ
    return ⟨lhs.arity + rhs.arity, .join θ lhs.query rhs.query, joinedCols⟩
  | "union_all" | "unionAll" =>
    let lhs ← parseQuery tables (← getField j "left")
    let rhs ← parseQuery tables (← getField j "right")
    if h : rhs.arity = lhs.arity then
      return ⟨lhs.arity, .unionAll lhs.query (h ▸ rhs.query), lhs.cols⟩
    else
      throw s!"union_all arity mismatch: left has {lhs.arity} columns, right has {rhs.arity}"
  | "distinct" =>
    let sub ← parseQuery tables (← getField j "from")
    return ⟨sub.arity, .distinct sub.query, sub.cols⟩
  | other => .error s!"unknown query operator '{other}'"

/-! ### Evaluation drivers -/

/-- Run a single query `q` on `D` and return `(exitCode, fields)`. -/
def evalQuerySummary {S : DbSchema} {n : ℕ} (D : Database S) (cols : Fin n → Column)
    (q : Query S n) (allowIllTyped : Bool) : UInt32 × List (String × Json) :=
  let ds := q.divSafe
  let safe := decide q.IsSafe
  match q.typeOf with
  | none =>
    if !allowIllTyped then
      (1, [
        ("arity", .num ⟨n, 0⟩),
        ("divSafe", .bool ds),
        ("error", .str "illTypedQuery"),
        ("safe", .bool false),
        ("status", .str "type_error"),
        ("wellTyped", .bool false)
      ])
    else
      match q.eval D with
      | .ok rows =>
        (0, [
          ("arity", .num ⟨n, 0⟩),
          ("bag", encodeBag rows),
          ("divSafe", .bool ds),
          ("rowCount", .num ⟨rows.length, 0⟩),
          ("rows", .arr (rows.toArray.map encodeRow)),
          ("safe", .bool false),
          ("status", .str "ok"),
          ("wellTyped", .bool false)
        ])
      | .error err =>
        (1, [
          ("arity", .num ⟨n, 0⟩),
          ("divSafe", .bool ds),
          ("error", .str (encodeEvalError err)),
          ("safe", .bool false),
          ("status", .str "eval_error"),
          ("wellTyped", .bool false)
        ])
  | some Γ =>
    let schemaJson := encodeSchema cols Γ
    match q.eval D with
    | .ok rows =>
      (0, [
        ("arity", .num ⟨n, 0⟩),
        ("bag", encodeBag rows),
        ("divSafe", .bool ds),
        ("rowCount", .num ⟨rows.length, 0⟩),
        ("rows", .arr (rows.toArray.map encodeRow)),
        ("safe", .bool safe),
        ("schema", schemaJson),
        ("status", .str "ok"),
        ("wellTyped", .bool true)
      ])
    | .error err =>
      (1, [
        ("arity", .num ⟨n, 0⟩),
        ("divSafe", .bool ds),
        ("error", .str (encodeEvalError err)),
        ("safe", .bool safe),
        ("schema", schemaJson),
        ("status", .str "eval_error"),
        ("wellTyped", .bool true)
      ])

/-- Execute a JSON query specification. -/
def runQuerySpec (fl : Flags) (doc : Json) : Except String (UInt32 × Json) := do
  let rawTables ← (← getField doc "tables").getArr?
  let tables ← rawTables.mapM parseTable
  -- Reject duplicate table names so lookup is unambiguous.
  let names := tables.toList.map (·.name)
  unless names.Nodup do
    throw "duplicate table name in `tables`"
  let D := buildDatabase tables
  let allowNonConf := match getOptField doc "allowNonConforming" with
    | some (.bool b) => b
    | _ => false
  let conforms := decide D.Conforms
  if !conforms && !allowNonConf then
    return (1, mkObj [
      ("conforms", .bool false),
      ("error", .str "databaseDoesNotConform"),
      ("status", .str "schema_error")
    ])
  let sq ← parseQuery tables (← getField doc "query")
  let tableName : Fin tables.size → String := fun t => tables[t].name
  let (code, baseFields) := evalQuerySummary D sq.cols sq.query fl.allowIllTyped
  let mut fields := ("conforms", Json.bool conforms) :: baseFields
  if fl.simplify then
    let qSimp := sq.query.simplify
    let rawEval := sq.query.eval D
    let simpEval := qSimp.eval D
    let allowSimp := fl.allowIllTyped || sq.query.typeOf.isNone
    let (_, simpBase) := evalQuerySummary D sq.cols qSimp allowSimp
    let simpObj := mkObj <| [
      ("ast", encodeQuery tableName qSimp),
      ("astNodes", .num ⟨queryNodeCount qSimp, 0⟩),
      ("matchesRaw", .bool (decide (rawEval = simpEval))),
      ("rawAstNodes", .num ⟨queryNodeCount sq.query, 0⟩)
    ] ++ simpBase
    fields := ("simplified", simpObj) :: fields
  if fl.joinSize || fl.simplify then
    let joins := collectEquijoinSizes D sq.query
    if fl.joinSize || !joins.isEmpty then
      fields := ("equijoinSizes", .arr joins.toArray) :: fields
  return (code, mkObj fields)

/-- Execute a standalone scalar expression specification (`context`, `row`, `expr`). -/
def runExprSpec (fl : Flags) (doc : Json) : Except String (UInt32 × Json) := do
  let ctxArr ← (← getField doc "context").getArr?
  let types ← ctxArr.mapM parseSqlType
  let n := types.size
  let Γ : Fin n → SqlType := fun i => types[i]
  let cols : Fin n → Column := fun i =>
    { qualifier := none, name := s!"c{i.val}", type := Γ i }
  let r ← parseRow n (← getField doc "row")
  let rowOk := decide (r.Conforms Γ)
  if !rowOk then
    return (1, mkObj [
      ("conforms", .bool false),
      ("error", .str "rowDoesNotConform"),
      ("status", .str "schema_error")
    ])
  let e ← parseExpr cols (← getField doc "expr")
  let evalOne (x : Expr n) (allowBad : Bool) : UInt32 × List (String × Json) :=
    let ds := x.divSafe
    let safe := decide (x.IsSafe Γ)
    match x.typeOf Γ with
    | none =>
      if !allowBad then
        (1, [
          ("divSafe", .bool ds),
          ("error", .str "illTypedExpr"),
          ("safe", .bool false),
          ("status", .str "type_error"),
          ("wellTyped", .bool false)
        ])
      else
        match x.eval r with
        | .ok d =>
          (0, [("divSafe", .bool ds), ("safe", .bool false), ("status", .str "ok"),
            ("value", encodeDatum d), ("wellTyped", .bool false)])
        | .error err =>
          (1, [("divSafe", .bool ds), ("error", .str (encodeEvalError err)),
            ("safe", .bool false), ("status", .str "eval_error"), ("wellTyped", .bool false)])
    | some τ =>
      match x.eval r with
      | .ok d =>
        (0, [("divSafe", .bool ds), ("safe", .bool safe), ("status", .str "ok"),
          ("type", .str (encodeSqlType τ)), ("value", encodeDatum d), ("wellTyped", .bool true)])
      | .error err =>
        (1, [("divSafe", .bool ds), ("error", .str (encodeEvalError err)),
          ("safe", .bool safe), ("status", .str "eval_error"),
          ("type", .str (encodeSqlType τ)), ("wellTyped", .bool true)])
  let (code, base) := evalOne e fl.allowIllTyped
  let mut fields := ("conforms", Json.bool true) :: base
  if fl.simplify then
    let eSimp := e.simplify Γ
    let (_, sBase) := evalOne eSimp (fl.allowIllTyped || (e.typeOf Γ).isNone)
    let simpObj := mkObj <| [
      ("ast", encodeExpr eSimp),
      ("astNodes", .num ⟨exprNodeCount eSimp, 0⟩),
      ("matchesRaw", .bool (decide (e.eval r = eSimp.eval r))),
      ("rawAstNodes", .num ⟨exprNodeCount e, 0⟩)
    ] ++ sBase
    fields := ("simplified", simpObj) :: fields
  return (code, mkObj fields)

def runSpec (fl : Flags) (text : String) : Except String (UInt32 × Json) := do
  let doc ← Json.parse text
  if (getOptField doc "query").isSome then runQuerySpec fl doc
  else if (getOptField doc "expr").isSome then runExprSpec fl doc
  else .error "JSON input must contain either a `query` field or an `expr` field"

def renderJson (pretty : Bool) (j : Json) : String :=
  if pretty then j.pretty else j.compress

/-! ### Built-in self-test suite -/

/-- Run built-in end-to-end checks exercising every `Expr` and `Query` constructor, Kleene 3VL,
bag multiplicities, `DISTINCT` over `NULL`s, `Query.simplify`, `Cslib.Streaming.joinSize`,
`resolveColumn`, ill-typed query rejection and `divisionByZero`. -/
def runSelfTest (pretty : Bool) : IO UInt32 := do
  let mut passed := 0
  let mut failures : Array String := #[]
  let fl : Flags := { simplify := true, joinSize := true }
  let check (name : String) (flags : Flags) (spec : String) (wantCode : UInt32)
      (pred : Json → Bool) : Except String Unit := do
    let (code, out) ← runSpec flags spec
    if code != wantCode then
      throw s!"{name}: exit {code} (wanted {wantCode}), output={out.compress}"
    unless pred out do
      throw s!"{name}: predicate failed on output={out.compress}"
    match getOptField out "simplified" with
    | some s =>
      unless s.getObjValAs? Bool "matchesRaw" == .ok true do
        throw s!"{name}: simplified result diverged from raw: {out.compress}"
    | none => pure ()
  let cases : Array (String × Flags × String × UInt32 × (Json → Bool)) := #[
    -- 1. Kleene 3-valued logic (`NULL AND FALSE = FALSE`, `NULL OR TRUE = TRUE`, `NULL = NULL`).
    ("kleene_3vl_and_in_case", fl,
      "{\"context\": [\"int\", \"bool\", \"text\"], \"row\": [null, null, \"ab\"]," ++
      " \"expr\": {\"op\": \"case\"," ++
      "   \"when\": {\"op\": \"or\"," ++
      "     \"left\": {\"op\": \"and\", \"left\": {\"col\": 1}, \"right\": {\"lit\": false}}," ++
      "     \"right\": {\"op\": \"not\", \"arg\": {\"op\": \"in\", \"arg\": {\"col\": 0}," ++
      "       \"list\": [1, null]}}}," ++
      "   \"then\": {\"lit\": \"bad\"}," ++
      "   \"else\": {\"op\": \"concat\", \"left\": {\"col\": 2}, \"right\": {\"lit\": \"cd\"}}}}",
      0, fun j => j.getObjValAs? String "value" == .ok "abcd"),
    -- 2. All arithmetic operators (truncating div/mod on negatives), unary minus and IS NOT NULL.
    ("arith_tdiv_tmod_neg", fl,
      "{\"context\": [\"int\"], \"row\": [-7]," ++
      " \"expr\": {\"op\": \"add\"," ++
      "   \"left\": {\"op\": \"mul\"," ++
      "     \"left\": {\"op\": \"div\", \"left\": {\"col\": 0}, \"right\": {\"lit\": 2}}," ++
      "     \"right\": {\"lit\": 10}}," ++
      "   \"right\": {\"op\": \"sub\"," ++
      "     \"left\": {\"op\": \"mod\", \"left\": {\"col\": 0}, \"right\": {\"lit\": 2}}," ++
      "     \"right\": {\"op\": \"neg\", \"arg\": {\"lit\": 0}}}}}",
      0, fun j => j.getObjValAs? Int "value" == .ok (-31)),
    -- 3. Equijoin with duplicate and NULL keys + WHERE pushdown + projection fusion + joinSize.
    ("equijoin_bag_simplify_joinsize", fl,
      "{\"tables\": [" ++
      "  {\"name\": \"r\", \"columns\": [" ++
      "    {\"name\": \"k\", \"type\": \"int\", \"qualifier\": \"r\"}," ++
      "    {\"name\": \"v\", \"type\": \"text\", \"qualifier\": \"r\"}]," ++
      "   \"rows\": [[1, \"a\"], [1, \"b\"], [null, \"n\"], [2, \"c\"]]}," ++
      "  {\"name\": \"s\", \"columns\": [" ++
      "    {\"name\": \"k\", \"type\": \"int\", \"qualifier\": \"s\"}," ++
      "    {\"name\": \"flag\", \"type\": \"bool\", \"qualifier\": \"s\"}]," ++
      "   \"rows\": [[1, true], [1, false], [null, true], [3, true]]}]," ++
      " \"query\": {\"op\": \"project\"," ++
      "   \"exprs\": [{\"op\": \"col_name\", \"qualifier\": \"r\", \"name\": \"k\"}]," ++
      "   \"from\": {\"op\": \"select\"," ++
      "     \"where\": {\"op\": \"and\"," ++
      "       \"left\": {\"op\": \"is_not_null\", \"arg\": {\"col\": 0}}," ++
      "       \"right\": {\"lit\": true}}," ++
      "     \"from\": {\"op\": \"join\", \"eq_cols\": [0, 0]," ++
      "       \"left\": {\"op\": \"table\", \"name\": \"r\"}," ++
      "       \"right\": {\"op\": \"table\", \"name\": \"s\"}}}}}",
      0, fun j =>
        j.getObjValAs? Nat "rowCount" == .ok 4 &&
        match (j.getObjVal? "equijoinSizes").bind Json.getArr? with
        | .ok #[e] =>
          e.getObjValAs? Nat "joinSize" == .ok 4 &&
          e.getObjValAs? Bool "matchesJoinRows" == .ok true
        | _ => false),
    -- 4. UNION ALL + DISTINCT treating rows with NULLs in identical positions as duplicates.
    ("union_all_distinct_nulls", fl,
      "{\"tables\": [{\"name\": \"t\", \"columns\": [" ++
      "  {\"name\": \"x\", \"type\": \"int\"}, {\"name\": \"y\", \"type\": \"bool\"}]," ++
      "  \"rows\": [[null, true], [1, null], [null, true]]}]," ++
      " \"query\": {\"op\": \"distinct\", \"from\": {\"op\": \"union_all\"," ++
      "   \"left\": {\"op\": \"table\", \"name\": \"t\"}," ++
      "   \"right\": {\"op\": \"select\"," ++
      "     \"where\": {\"op\": \"is_null\", \"arg\": {\"col\": 0}}," ++
      "     \"from\": {\"op\": \"table\", \"name\": \"t\"}}}}}",
      0, fun j => j.getObjValAs? Nat "rowCount" == .ok 2),
    -- 5. Zero-column projection preserves bag row count.
    ("zero_column_projection", fl,
      "{\"tables\": [{\"name\": \"t\", \"columns\": [{\"name\": \"x\", \"type\": \"int\"}]," ++
      "  \"rows\": [[1], [2], [3]]}]," ++
      " \"query\": {\"op\": \"project\", \"exprs\": []," ++
      "   \"from\": {\"op\": \"table\", \"name\": \"t\"}}}",
      0, fun j => j.getObjValAs? Nat "rowCount" == .ok 3 && j.getObjValAs? Nat "arity" == .ok 0),
    -- 6. Ill-typed query rejected cleanly with status `type_error`.
    ("ill_typed_query_rejected", fl,
      "{\"tables\": [{\"name\": \"t\", \"columns\": [{\"name\": \"x\", \"type\": \"int\"}]," ++
      "  \"rows\": [[1]]}]," ++
      " \"query\": {\"op\": \"select\"," ++
      "   \"where\": {\"op\": \"eq\", \"left\": {\"col\": 0}, \"right\": {\"lit\": \"str\"}}," ++
      "   \"from\": {\"op\": \"table\", \"name\": \"t\"}}}",
      1, fun j => j.getObjValAs? String "status" == .ok "type_error"),
    -- 7. Division by zero fails strictly on non-null dividend, while `NULL / 0` yields `NULL`.
    ("division_by_zero_and_null_div", fl,
      "{\"context\": [\"int\"], \"row\": [0]," ++
      " \"expr\": {\"op\": \"div\", \"left\": {\"lit\": 5}, \"right\": {\"col\": 0}}}",
      1, fun j => j.getObjValAs? String "error" == .ok "divisionByZero"),
    ("null_div_zero_is_null", fl,
      "{\"context\": [\"int\"], \"row\": [0]," ++
      " \"expr\": {\"op\": \"div\", \"left\": {\"null\": \"int\"}, \"right\": {\"col\": 0}}}",
      0, fun j => match j.getObjVal? "value" with | .ok .null => true | _ => false)
  ]
  for (name, flags, spec, wantCode, pred) in cases do
    match check name flags spec wantCode pred with
    | .ok () => passed := passed + 1
    | .error msg => failures := failures.push msg
  let ok := failures.isEmpty
  let report := mkObj [
    ("failed", .num ⟨failures.size, 0⟩),
    ("failures", .arr (failures.map Json.str)),
    ("passed", .num ⟨passed, 0⟩),
    ("status", .str (if ok then "ok" else "failed")),
    ("total", .num ⟨cases.size, 0⟩)
  ]
  IO.println (renderJson pretty report)
  return if ok then 0 else 1

end SqlEval

open SqlEval in
def main (args : List String) : IO UInt32 := do
  let fl ← match parseArgs args {} with
    | .ok fl => pure fl
    | .error e => IO.eprintln s!"sql_eval: {e}"; return 2
  if fl.help then
    IO.println usageText
    return 0
  if fl.selfTest then
    return ← runSelfTest fl.pretty
  let text ←
    try
      match fl.input with
      | none | some "-" => (← IO.getStdin).readToEnd
      | some path => IO.FS.readFile path
    catch e =>
      IO.eprintln s!"sql_eval: {e}"
      return 2
  if fl.batch then
    for rawLine in text.splitOn "\n" do
      let line := rawLine.trimAscii.toString
      if line.isEmpty then continue
      match runSpec fl line with
      | .ok (code, out) =>
        let tagged : Json := match out with
          | .obj kvs => .obj (kvs.insert "exitCode" (.num ⟨code.toNat, 0⟩))
          | other => other
        IO.println tagged.compress
      | .error e =>
        let errObj := mkObj [
          ("error", .str e),
          ("exitCode", .num ⟨2, 0⟩),
          ("status", .str "parse_error")
        ]
        IO.println errObj.compress
    return 0
  match runSpec fl text with
  | .ok (code, out) =>
    IO.println (renderJson fl.pretty out)
    return code
  | .error e =>
    IO.eprintln s!"sql_eval: {e}"
    return 2
