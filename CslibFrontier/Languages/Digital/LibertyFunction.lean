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

* inversion `!x` (prefix) and `x'` (postfix);
* exclusive or `x ^ y`;
* conjunction `x & y`, `x * y`, or juxtaposition `x y`;
* disjunction `x | y` and `x + y` (`Cslib.Digital.BoolExpr.or`).

Binary operators associate to the left; spaces and tabs separate tokens. A string that is not a
whole expression, or that names a pin outside `pins`, is rejected.

The reader is the definition of what a string means here; it is not proved against a separate
semantics of the Liberty format. What is proved is that it only ever produces expressions over
the given pins (`Cslib.Digital.Liberty.varsLt_of_parse`: every variable is below
`pins.length`), and the examples below check it on the forms that occur in libraries, on the
precedence and associativity of every operator, and on rejected strings.

## Main definitions

* `Cslib.Digital.Liberty.parse`: the reader.

## Main results

* `Cslib.Digital.Liberty.varsLt_of_parse`: the variables of a parsed expression are pins.

## Implementation notes

The reader is a lexer (`Cslib.Digital.Liberty.lexAux`) and a recursive-descent parser on fuel
(`Cslib.Digital.Liberty.atom` to `Cslib.Digital.Liberty.disjRest`), all exposed: clients evaluate
`parse` on concrete strings with `decide +kernel`, across modules, which needs every helper it
unfolds to be exposed.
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

/-- Whether a token can start an operand (for conjunction by juxtaposition). -/
def startsOperand : Token → Bool
  | .name _ => true
  | .sym c => c == '!' || c == '('

/-- Whether a token is an explicit conjunction (`&` or `*`). -/
def isAnd (t : Token) : Bool := t == .sym '&' || t == .sym '*'

/-- Postfix inversions `'` after an operand. -/
def postInv : BoolExpr → List Token → Option (BoolExpr × List Token)
  | e, [] => some (e, [])
  | e, t :: ts => if t = .sym '\'' then postInv (.not e) ts else some (e, t :: ts)

mutual

/-- An operand: a constant, a pin, `!x` or a parenthesized expression, with postfix `'`. -/
def atom (pins : List String) : ℕ → List Token → Option (BoolExpr × List Token)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, t :: ts =>
    if t = .sym '!' then (atom pins fuel ts).map fun (e, r) => (.not e, r)
    else if t = .sym '(' then
      match disj pins fuel ts with
      | some (e, .sym ')' :: r) => postInv e r
      | _ => none
    else
      match t with
      | .name s =>
        if s = ['0'] then postInv (.const false) ts
        else if s = ['1'] then postInv (.const true) ts
        else match pins.idxOf? (String.ofList s) with
          | some k => postInv (.var k) ts
          | none => none
      | .sym _ => none

/-- Exclusive or of operands. -/
def xorRest (pins : List String) : ℕ → BoolExpr → List Token → Option (BoolExpr × List Token)
  | 0, _, _ => none
  | _ + 1, e, [] => some (e, [])
  | fuel + 1, e, t :: ts =>
    if t = .sym '^' then
      match atom pins fuel ts with
      | some (e', r) => xorRest pins fuel (.xor e e') r
      | none => none
    else some (e, t :: ts)

/-- Conjunction of exclusive ors (explicit, or by juxtaposition). -/
def andRest (pins : List String) : ℕ → BoolExpr → List Token → Option (BoolExpr × List Token)
  | 0, _, _ => none
  | _ + 1, e, [] => some (e, [])
  | fuel + 1, e, t :: ts =>
    if isAnd t || startsOperand t then
      match atom pins fuel (if isAnd t then ts else t :: ts) with
      | some (a, r) =>
        match xorRest pins fuel a r with
        | some (e', r') => andRest pins fuel (.and e e') r'
        | none => none
      | none => none
    else some (e, t :: ts)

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
  | _ + 1, e, [] => some (e, [])
  | fuel + 1, e, t :: ts =>
    if t = .sym '|' ∨ t = .sym '+' then
      match atom pins fuel ts with
      | some (a, r) =>
        match xorRest pins fuel a r with
        | some (x, r) =>
          match andRest pins fuel x r with
          | some (e', r) => disjRest pins fuel (.or e e') r
          | none => none
        | none => none
      | none => none
    else some (e, t :: ts)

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

/-! ### The variables of a parsed expression are pins -/

section Vars

variable {n : ℕ}

private theorem postInv_varsLt {e e' : BoolExpr} {ts r : List Token}
    (he : e.varsLt n = true) (h : postInv e ts = some (e', r)) : e'.varsLt n = true := by
  induction ts generalizing e with
  | nil => simp only [postInv, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ he
  | cons t ts ih =>
    simp only [postInv] at h
    split_ifs at h
    · exact ih (by simpa [BoolExpr.varsLt] using he) h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ he

private theorem some_varsLt {e e' : BoolExpr} {ts r : List Token} (he : e.varsLt n = true)
    (h : (some (e, ts) : Option (BoolExpr × List Token)) = some (e', r)) : e'.varsLt n = true := by
  simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ he

/-- The five parts of the parser keep the variables below `pins.length`. -/
private theorem parts_varsLt (pins : List String) : ∀ fuel : ℕ,
    (∀ ts e r, atom pins fuel ts = some (e, r) → e.varsLt pins.length = true) ∧
    (∀ e ts e' r, e.varsLt pins.length = true → xorRest pins fuel e ts = some (e', r) →
      e'.varsLt pins.length = true) ∧
    (∀ e ts e' r, e.varsLt pins.length = true → andRest pins fuel e ts = some (e', r) →
      e'.varsLt pins.length = true) ∧
    (∀ ts e r, disj pins fuel ts = some (e, r) → e.varsLt pins.length = true) ∧
    (∀ e ts e' r, e.varsLt pins.length = true → disjRest pins fuel e ts = some (e', r) →
      e'.varsLt pins.length = true)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [atom, xorRest, andRest, disj, disjRest]
  | fuel + 1 => by
    obtain ⟨ihA, ihX, ihN, ihD, ihR⟩ := parts_varsLt pins fuel
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ts e r h
      rcases ts with _ | ⟨t, ts⟩
      · simp [atom] at h
      simp only [atom] at h
      split_ifs at h with h1 h2
      · obtain ⟨⟨e₀, r₀⟩, h₀, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        rw [← he.1]
        simpa [BoolExpr.varsLt] using ihA _ _ _ h₀
      · split at h
        · next e₀ r₀ h₀ => exact postInv_varsLt (ihD _ _ _ h₀) h
        · simp at h
      · rcases t with s | c
        · simp only at h
          split_ifs at h
          · exact postInv_varsLt (by simp [BoolExpr.varsLt]) h
          · exact postInv_varsLt (by simp [BoolExpr.varsLt]) h
          · split at h
            · next k hk =>
              exact postInv_varsLt (by simpa [BoolExpr.varsLt] using
                (List.idxOf?_eq_some_iff.1 hk).1) h
            · simp at h
        · simp at h
    · intro e ts e' r he h
      rcases ts with _ | ⟨t, ts⟩
      · simp only [xorRest] at h; exact some_varsLt he h
      simp only [xorRest] at h
      split_ifs at h
      · split at h
        · next e₀ r₀ h₀ =>
          exact ihX _ _ _ _ (by simp [BoolExpr.varsLt, he, ihA _ _ _ h₀]) h
        · simp at h
      · exact some_varsLt he h
    · intro e ts e' r he h
      rcases ts with _ | ⟨t, ts⟩
      · simp only [andRest] at h; exact some_varsLt he h
      simp only [andRest] at h
      split_ifs at h
      all_goals first
        | exact some_varsLt he h
        | split at h
          · next a₀ r₀ h₀ =>
            split at h
            · next x₀ r₁ h₁ =>
              exact ihN _ _ _ _ (by simp [BoolExpr.varsLt, he, ihX _ _ _ _ (ihA _ _ _ h₀) h₁]) h
            · simp at h
          · simp at h
    · intro ts e r h
      simp only [disj] at h
      split at h
      · next a₀ r₀ h₀ =>
        split at h
        · next x₀ r₁ h₁ =>
          split at h
          · next e₀ r₂ h₂ =>
            exact ihR _ _ _ _ (ihN _ _ _ _ (ihX _ _ _ _ (ihA _ _ _ h₀) h₁) h₂) h
          · simp at h
        · simp at h
      · simp at h
    · intro e ts e' r he h
      rcases ts with _ | ⟨t, ts⟩
      · simp only [disjRest] at h; exact some_varsLt he h
      simp only [disjRest] at h
      split_ifs at h
      · split at h
        · next a₀ r₀ h₀ =>
          split at h
          · next x₀ r₁ h₁ =>
            split at h
            · next e₀ r₂ h₂ =>
              exact ihR _ _ _ _ (by simp [BoolExpr.or, BoolExpr.varsLt, he,
                ihN _ _ _ _ (ihX _ _ _ _ (ihA _ _ _ h₀) h₁) h₂]) h
            · simp at h
          · simp at h
        · simp at h
      · exact some_varsLt he h

/-- **A parsed expression is over the pins**: every variable of `parse pins s` is below
`pins.length`. -/
theorem varsLt_of_parse {pins : List String} {s : String} {e : BoolExpr}
    (h : parse pins s = some e) : e.varsLt pins.length = true := by
  unfold parse at h
  split at h
  · split at h
    · next e₀ h₀ =>
      simp only [Option.some.injEq] at h
      exact h ▸ (parts_varsLt pins _).2.2.2.1 _ _ _ h₀
    · simp at h
  · simp at h

end Vars

/-! ### Examples -/

private example : parse ["A0", "A1", "S"] "(A0&!S) | (A1&S)" =
    some (.or (.and (.var 0) (.not (.var 2))) (.and (.var 1) (.var 2))) := by decide +kernel

/-- Precedence: `^` binds tighter than `&`, which binds tighter than `|`; juxtaposition and
postfix `'` are conjunction and inversion. -/
private example : parse ["A", "B", "C"] "A B' + A^B C" =
    some (.or (.and (.var 0) (.not (.var 1))) (.and (.xor (.var 0) (.var 1)) (.var 2))) := by
  decide +kernel

/-- `^` on the right binds tighter than `&` and juxtaposition; `*` is conjunction; the constants
`0` and `1`. -/
private example :
    parse ["A", "B", "C"] "A & B ^ C" = some (.and (.var 0) (.xor (.var 1) (.var 2))) ∧
    parse ["A", "B", "C"] "A B^C" = some (.and (.var 0) (.xor (.var 1) (.var 2))) ∧
    parse ["A", "B"] "A * B" = some (.and (.var 0) (.var 1)) ∧
    parse ["A"] "A | 0 & 1" = some (.or (.var 0) (.and (.const false) (.const true))) := by
  decide +kernel

/-- Left associativity of `^`, `&` and `|`. -/
private example :
    parse ["A", "B", "C"] "A ^ B ^ C" = some (.xor (.xor (.var 0) (.var 1)) (.var 2)) ∧
    parse ["A", "B", "C"] "A & B & C" = some (.and (.and (.var 0) (.var 1)) (.var 2)) ∧
    parse ["A", "B", "C"] "A | B | C" = some (.or (.or (.var 0) (.var 1)) (.var 2)) := by
  decide +kernel

/-- Prefix and postfix inversion together, and postfix inversion of a group. -/
private example : parse ["A"] "!A'" = some (.not (.not (.var 0))) ∧
    parse ["A", "B"] "(A&B)'" = some (.not (.and (.var 0) (.var 1))) := by
  decide +kernel

/-- Rejected: an unknown pin, an unbalanced parenthesis, a trailing operator, the empty string,
a stray `)`, empty parentheses, a leading `'`, a doubled `&` and an illegal character. -/
private example : parse ["A"] "A&B" = none ∧ parse ["A"] "(A" = none ∧ parse ["A"] "A|" = none ∧
    parse ["A"] "" = none ∧ parse ["A"] "A)" = none ∧ parse ["A"] "()" = none ∧
    parse ["A"] "'A" = none ∧ parse ["A", "B"] "A&&B" = none ∧ parse ["A", "B"] "A@B" = none := by
  decide +kernel

/-- A three-input exclusive or in sum-of-products form has the truth table of `A ^ B ^ C`
(variables `0 1 2`, bit `a` of the word is the value for the assignment `a`). -/
private example :
    ((parse ["A", "B", "C"] "(A&!B&!C) | (!A&B&!C) | (!A&!B&C) | (A&B&C)").map
        (BoolExpr.evalWord 8 (Netlist.varWord 3))) =
      some ((BoolExpr.xor (.xor (.var 0) (.var 1)) (.var 2)).evalWord 8 (Netlist.varWord 3)) := by
  decide +kernel

end Cslib.Digital.Liberty
