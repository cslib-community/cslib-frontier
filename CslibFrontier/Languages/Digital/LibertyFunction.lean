/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.BoolExpr

/-!
# Liberty `function` strings as Boolean expressions

Standard-cell libraries in the Liberty format give each output pin's logic as a `function`
attribute, a string such as `"(A0&!S) | (A1&S)"`. `Cslib.Digital.Liberty.parse pins s` reads such
a string into a `Cslib.Digital.BoolExpr` whose variable `k` is the pin `pins[k]`, so that a table
of cells can be written with the library's own strings and the expressions derived from them.

The grammar is that of Liberty functions: pin names (letters, digits and `_`), the constants `0`
and `1`, parentheses, and the operators, by decreasing precedence:

* inversion `!x` (prefix) and `x'` (postInv);
* exclusive or `x ^ y`;
* conjunction `x & y`, `x * y`, or juxtaposition `x y`;
* disjunction `x | y` and `x + y`.

Binary operators associate to the left; spaces and tabs separate tokens. A string that is not a
whole expression, or that names a pin outside `pins`, is rejected. Disjunction is written with
the operators of `BoolExpr` as `!(!x & !y)` (`Cslib.Digital.Liberty.or`).

The reader is the definition of what a string means here; it is not proved against a separate
semantics of the Liberty format. The examples below check it on the forms that occur in
libraries.

## Main definitions

* `Cslib.Digital.Liberty.parse`: the reader.
* `Cslib.Digital.Liberty.or`: disjunction of expressions.
-/

@[expose] public section

namespace Cslib.Digital.Liberty

/-- A token of a function string. -/
inductive Token where
  /-- A pin name. -/
  | name (s : List Char)
  /-- An operator or a parenthesis. -/
  | sym (c : Char)
  deriving DecidableEq, Repr

/-- Characters of pin names. -/
def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The tokens of a string, with the characters of the name being read (reversed) in `cur`. -/
def lexAux : List Char → List Char → Option (List Token)
  | [], cur => some (if cur.isEmpty then [] else [.name cur.reverse])
  | c :: cs, cur =>
    if isNameChar c then lexAux cs (c :: cur)
    else
      let pre := if cur.isEmpty then [] else [Token.name cur.reverse]
      if c == ' ' || c == '\t' then (lexAux cs []).map (pre ++ ·)
      else if "!'^&*|+()".toList.contains c then (lexAux cs []).map (pre ++ .sym c :: ·)
      else none

/-- Disjunction, written with negation and conjunction. -/
def or (a b : BoolExpr) : BoolExpr := .not (.and (.not a) (.not b))

/-- Whether a token can start an operand (for conjunction by juxtaposition). -/
def startsOperand : Token → Bool
  | .name _ => true
  | .sym c => c == '!' || c == '('

mutual

/-- An operand: a constant, a pin, `!x` or a parenthesized expression, with postInv `'`. -/
def atom (pins : List String) : ℕ → List Token → Option (BoolExpr × List Token)
  | 0, _ => none
  | fuel + 1, .sym '!' :: ts => (atom pins fuel ts).map fun (e, r) => (.not e, r)
  | fuel + 1, .sym '(' :: ts =>
    match disj pins fuel ts with
    | some (e, .sym ')' :: r) => postInv e r
    | _ => none
  | _ + 1, .name s :: ts =>
    if s = ['0'] then postInv (.const false) ts
    else if s = ['1'] then postInv (.const true) ts
    else match pins.idxOf? (String.ofList s) with
      | some k => postInv (.var k) ts
      | none => none
  | _ + 1, _ => none

/-- Postfix inversions. -/
def postInv : BoolExpr → List Token → Option (BoolExpr × List Token)
  | e, .sym '\'' :: ts => postInv (.not e) ts
  | e, ts => some (e, ts)

/-- Exclusive or of operands. -/
def xorRest (pins : List String) : ℕ → BoolExpr → List Token → Option (BoolExpr × List Token)
  | 0, _, _ => none
  | fuel + 1, e, .sym '^' :: ts =>
    match atom pins fuel ts with
    | some (e', r) => xorRest pins fuel (.xor e e') r
    | none => none
  | _ + 1, e, ts => some (e, ts)

/-- Conjunction of exclusive ors. -/
def andRest (pins : List String) : ℕ → BoolExpr → List Token → Option (BoolExpr × List Token)
  | 0, _, _ => none
  | fuel + 1, e, t :: ts =>
    let (go, rest) := if t = .sym '&' ∨ t = .sym '*' then (true, ts)
      else (startsOperand t, t :: ts)
    if go then
      match atom pins fuel rest with
      | some (a, r) =>
        match xorRest pins fuel a r with
        | some (e', r') => andRest pins fuel (.and e e') r'
        | none => none
      | none => none
    else some (e, t :: ts)
  | _ + 1, e, [] => some (e, [])

/-- Disjunction of conjunctions: a whole expression. -/
def disj (pins : List String) : ℕ → List Token → Option (BoolExpr × List Token)
  | 0, _ => none
  | fuel + 1, ts =>
    match atom pins fuel ts with
    | some (a, r) =>
      match xorRest pins fuel a r with
      | some (x, r) =>
        match andRest pins fuel x r with
        | some (e, r) => disjRest pins fuel e r
        | none => none
      | none => none
    | none => none

/-- The disjunctions after the first operand. -/
def disjRest (pins : List String) : ℕ → BoolExpr → List Token → Option (BoolExpr × List Token)
  | 0, _, _ => none
  | fuel + 1, e, .sym c :: ts =>
    if c == '|' || c == '+' then
      match atom pins fuel ts with
      | some (a, r) =>
        match xorRest pins fuel a r with
        | some (x, r) =>
          match andRest pins fuel x r with
          | some (e', r) => disjRest pins fuel (or e e') r
          | none => none
        | none => none
      | none => none
    else some (e, .sym c :: ts)
  | _ + 1, e, ts => some (e, ts)

end

/-- **The expression of a Liberty function string** over the pins `pins` (variable `k` is
`pins[k]`), if the whole string is an expression. -/
def parse (pins : List String) (s : String) : Option BoolExpr :=
  match lexAux s.toList [] with
  | some ts =>
    match disj pins (4 * ts.length + 4) ts with
    | some (e, []) => some e
    | _ => none
  | none => none

/-! ### Examples -/

private example : parse ["A0", "A1", "S"] "(A0&!S) | (A1&S)" =
    some (or (.and (.var 0) (.not (.var 2))) (.and (.var 1) (.var 2))) := by decide +kernel

/-- Precedence: `^` binds tighter than `&`, which binds tighter than `|`; juxtaposition and
postInv `'` are conjunction and inversion. -/
private example : parse ["A", "B", "C"] "A B' + A^B C" =
    some (or (.and (.var 0) (.not (.var 1))) (.and (.xor (.var 0) (.var 1)) (.var 2))) := by
  decide +kernel

/-- An unknown pin, an unbalanced parenthesis and a trailing operator are rejected. -/
private example : parse ["A"] "A&B" = none ∧ parse ["A"] "(A" = none ∧ parse ["A"] "A|" = none := by
  decide +kernel

/-- A three-input exclusive or in sum-of-products form has the truth table of `A ^ B ^ C`
(variables `0 1 2`, bit `a` of the word is the value for the assignment `a`). -/
private example :
    ((parse ["A", "B", "C"] "(A&!B&!C) | (!A&B&!C) | (!A&!B&C) | (A&B&C)").map
        (BoolExpr.evalWord 8 (Netlist.varWord 3))) =
      some ((BoolExpr.xor (.xor (.var 0) (.var 1)) (.var 2)).evalWord 8 (Netlist.varWord 3)) := by
  decide +kernel

end Cslib.Digital.Liberty
