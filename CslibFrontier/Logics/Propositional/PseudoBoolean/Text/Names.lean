/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.ToDigits
public import CslibFrontier.Logics.Propositional.CNF

/-!
# Lexing and variable names for the VeriPB text front end

Character-level lexing (`splitChars`, `lexLine`, `lexChars`, `tokens`, `lines`) and variable-name
tables (`Names`, `opbNames`) for the OPB and VeriPB 3.0 text formats, separated from the compiled
checker (`CslibFrontier.Logics.Propositional.PseudoBoolean.Fast`) so that the formula/proof
parsers, printer, and graph readers depend only on lightweight text infrastructure.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Text.tokens`, `Cslib.Logic.PL.VeriPB.Text.lines`: linear-time lexers.
* `Cslib.Logic.PL.VeriPB.Text.isOPBName`, `Cslib.Logic.PL.VeriPB.Text.isName`: valid variable names.
* `Cslib.Logic.PL.VeriPB.Text.Names`, `Cslib.Logic.PL.VeriPB.Text.opbNames`: variable name tables.

## Main results

* `Cslib.Logic.PL.VeriPB.Text.lines_eq_spec`, `Cslib.Logic.PL.VeriPB.Text.tokens_eq_spec`:
  agreement between the tail-recursive lexers and their structural specifications.
* `Cslib.Logic.PL.VeriPB.Text.Names.name_injective`, `Cslib.Logic.PL.VeriPB.Text.Names.var?_name`,
  `Cslib.Logic.PL.VeriPB.Text.opbNames_wf`, `Cslib.Logic.PL.VeriPB.Text.opbNames_var?`:
  well-formedness and round-trip properties of variable names.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Text

/-! ### Tokens -/

/-! The lexer works on the characters of a text, without `String.splitOn`, `String.toNat?` and
the other `String` operations that the kernel cannot evaluate, so that `decide` can check concrete
texts. It is one tail-recursive pass over the characters (`lexChars`, `linesAux`), linear in the
text; the structurally recursive specification (`splitChars`, `lexLine`) computes the same tokens
(`tokens_eq_spec`, `lines_eq_spec`). -/

/-- The pieces of a list of characters between the characters satisfying `p`. -/
@[expose] def splitChars (p : Char → Bool) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if p c then [] :: splitChars p cs
    else
      match splitChars p cs with
      | l :: ls => (c :: l) :: ls
      | [] => [[c]]

/-- The token in progress, its characters reversed, if any. -/
def flushToken (cur : List Char) : List String :=
  if cur.isEmpty then [] else [String.ofList cur.reverse]

theorem flushToken_def (cur : List Char) :
    flushToken cur = if cur.isEmpty then [] else [String.ofList cur.reverse] := by rfl

/-- The tokens of a line without its comment: whitespace-separated, with `;` a token of its own.
`cur` is the token in progress, reversed. -/
def lexLine : List Char → List Char → List String
  | [], cur => flushToken cur
  | c :: cs, cur =>
    if c.isWhitespace then flushToken cur ++ lexLine cs []
    else if c == ';' then flushToken cur ++ ";" :: lexLine cs []
    else lexLine cs (c :: cur)

theorem lexLine_nil (cur : List Char) : lexLine [] cur = flushToken cur := by rfl

theorem lexLine_cons (c : Char) (cs cur : List Char) :
    lexLine (c :: cs) cur =
      if c.isWhitespace then flushToken cur ++ lexLine cs []
      else if c == ';' then flushToken cur ++ ";" :: lexLine cs []
      else lexLine cs (c :: cur) := by rfl

/-- The token in progress `cur`, reversed, if any, onto the tokens `acc`, reversed. -/
@[expose] def flushTo (cur : List Char) (acc : List String) : List String :=
  if cur.isEmpty then acc else String.ofList cur.reverse :: acc

/-- The tokens of the characters `cs`, in one pass: `cur` is the token in progress, reversed,
`com` says that the rest of the line is a comment, and `acc` holds the tokens so far, reversed. -/
@[expose] def lexChars : List Char → List Char → Bool → List String → List String
  | [], cur, _, acc => (flushTo cur acc).reverse
  | c :: cs, cur, com, acc =>
    if c == '\n' then lexChars cs [] false (flushTo cur acc)
    else if com then lexChars cs [] true acc
    else if c == '%' then lexChars cs [] true (flushTo cur acc)
    else if c.isWhitespace then lexChars cs [] false (flushTo cur acc)
    else if c == ';' then lexChars cs [] false (";" :: flushTo cur acc)
    else lexChars cs (c :: cur) false acc

/-- The tokens of a text: whitespace-separated, with `;` a token of its own and everything after
`%` on a line a comment. -/
@[expose] def tokens (s : String) : List String := lexChars s.toList [] false []

/-- The lines of the characters `cs`, in one pass: `cur` is the line in progress, reversed, and
`acc` holds the lines so far, reversed. -/
@[expose] def linesAux : List Char → List Char → List String → List String
  | [], cur, acc => (String.ofList cur.reverse :: acc).reverse
  | c :: cs, cur, acc =>
    if c == '\n' then linesAux cs [] (String.ofList cur.reverse :: acc)
    else linesAux cs (c :: cur) acc

/-- The lines of a text. -/
@[expose] def lines (s : String) : List String := linesAux s.toList [] []

private theorem splitChars_ne_nil (p : Char → Bool) (cs : List Char) : splitChars p cs ≠ [] := by
  cases cs with
  | nil => simp [splitChars]
  | cons c cs =>
    unfold splitChars
    split
    · simp
    · split <;> simp

private theorem linesAux_eq (cs cur : List Char) (acc : List String) :
    linesAux cs cur acc = acc.reverse ++
      ((splitChars (· == '\n') cs).modifyHead (cur.reverse ++ ·)).map String.ofList := by
  induction cs generalizing cur acc with
  | nil => simp [linesAux, splitChars]
  | cons c cs ih =>
    unfold linesAux splitChars
    by_cases hc : c = '\n'
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, ih, List.reverse_nil, List.nil_append,
        List.reverse_cons, List.append_assoc, List.cons_append]
      cases splitChars (· == '\n') cs <;> simp
    · have hc' : (c == '\n') = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte, ih]
      have := splitChars_ne_nil (· == '\n') cs
      rcases h : splitChars (· == '\n') cs with _ | ⟨l, ls⟩
      · exact absurd h this
      · simp

theorem lines_eq_spec (s : String) :
    lines s = (splitChars (· == '\n') s.toList).map String.ofList := by
  rw [lines, linesAux_eq]
  have := splitChars_ne_nil (· == '\n') s.toList
  rcases h : splitChars (· == '\n') s.toList with _ | ⟨l, ls⟩
  · exact absurd h this
  · simp

/-- The tokens of the lines of `ls`, comments removed. -/
def lineTokens (ls : List (List Char)) : List String :=
  ls.flatMap fun line => lexLine (line.takeWhile (· != '%')) []

theorem lineTokens_def (ls : List (List Char)) :
    lineTokens ls = ls.flatMap fun line => lexLine (line.takeWhile (· != '%')) [] := by rfl

private theorem reverse_flushTo (cur : List Char) (acc : List String) :
    (flushTo cur acc).reverse = acc.reverse ++ flushToken cur := by
  unfold flushTo flushToken
  split <;> simp

private theorem lexChars_eq (cs cur : List Char) (acc : List String) :
    lexChars cs cur false acc = acc.reverse ++
        (match splitChars (· == '\n') cs with
          | [] => []
          | l :: ls => lexLine (l.takeWhile (· != '%')) cur ++ lineTokens ls) ∧
      lexChars cs [] true acc = acc.reverse ++
        (match splitChars (· == '\n') cs with
          | [] => []
          | _ :: ls => lineTokens ls) := by
  induction cs generalizing cur acc with
  | nil => simp [lexChars, splitChars, lexLine, reverse_flushTo, lineTokens, flushToken]
  | cons c cs ih =>
    have hne := splitChars_ne_nil (· == '\n') cs
    by_cases hn : c = '\n'
    · subst hn
      have h₀ : ∀ acc, lexChars cs [] false acc = acc.reverse ++ lineTokens
          (splitChars (· == '\n') cs) := fun acc => by
        rw [(ih [] acc).1]
        rcases h : splitChars (· == '\n') cs with _ | ⟨l, ls⟩
        · exact absurd h hne
        · simp [lineTokens]
      refine ⟨?_, ?_⟩
      · simp only [lexChars, splitChars, beq_self_eq_true, ↓reduceIte, h₀, reverse_flushTo,
          List.takeWhile_nil, lexLine]
        simp [lineTokens, List.append_assoc]
      · have := h₀ acc
        simp only [lexChars, splitChars, beq_self_eq_true, ↓reduceIte, flushTo, List.isEmpty_nil]
        simpa [lineTokens] using this
    · have hn' : (c == '\n') = false := by simpa using hn
      rcases h : splitChars (· == '\n') cs with _ | ⟨l, ls⟩
      · exact absurd h hne
      have hsplit : splitChars (· == '\n') (c :: cs) = (c :: l) :: ls := by
        simp [splitChars, hn', h]
      rw [hsplit]
      refine ⟨?_, ?_⟩
      · simp only [lexChars, hn', Bool.false_eq_true, ↓reduceIte]
        by_cases hp : c = '%'
        · subst hp
          simp [(ih [] _).2, h, reverse_flushTo, lexLine]
        · have hp' : (c == '%') = false := by simpa using hp
          have htw : (c :: l).takeWhile (· != '%') = c :: l.takeWhile (· != '%') := by
            simp [hp]
          simp only [hp', Bool.false_eq_true, ↓reduceIte, htw, lexLine]
          by_cases hw : c.isWhitespace
          · simp [hw, (ih [] _).1, h, reverse_flushTo]
          · by_cases hs : c = ';'
            · subst hs
              simp [hw, (ih [] _).1, h, reverse_flushTo]
            · have hs' : (c == ';') = false := by simpa using hs
              simp [hw, hs', (ih _ _).1, h]
      · simp only [lexChars, hn', Bool.false_eq_true, ↓reduceIte, (ih [] acc).2, h]

theorem tokens_eq_spec (s : String) :
    tokens s = lineTokens (splitChars (· == '\n') s.toList) := by
  rw [tokens, (lexChars_eq _ [] []).1]
  have := splitChars_ne_nil (· == '\n') s.toList
  rcases h : splitChars (· == '\n') s.toList with _ | ⟨l, ls⟩
  · exact absurd h this
  · simp [lineTokens]

/-- A natural number: one or more decimal digits (`Nat.ofDecimal?`). -/
@[expose] def nat? (t : String) : Option ℕ := Nat.ofDecimal? t.toList

/-- The rest of `t` after its first character, if that is `c`. -/
@[expose] def dropChar? (c : Char) (t : String) : Option String :=
  match t.toList with
  | d :: cs => if d == c then some (String.ofList cs) else none
  | [] => none

/-- `t` starts with the character `c`. -/
@[expose] def startsWithChar (c : Char) (t : String) : Bool := t.toList.head? == some c

/-- An integer, with an optional sign `+` or `-`. -/
@[expose] def int? (t : String) : Option ℤ :=
  match dropChar? '+' t, dropChar? '-' t with
  | some r, _ => (nat? r).map Int.ofNat
  | none, some r => (nat? r).map fun n => -(n : ℤ)
  | none, none => (nat? t).map Int.ofNat

/-- A positive constraint number. -/
@[expose] def id? (t : String) : Option ℕ :=
  match nat? t with
  | some (n + 1) => some (n + 1)
  | _ => none

/-- The number `N - 1` of a standard variable name `xN`, `N ≥ 1` written without leading zeros. A
name such as `x01` is not standard: VeriPB tells it apart from `x1`. -/
@[expose] def stdVar? (t : String) : Option ℕ :=
  match dropChar? 'x' t with
  | some r =>
    match nat? r with
    | some (n + 1) => if Nat.toDecimal (n + 1) == r.toList then some n else none
    | _ => none
  | none => none

/-- A character that may follow the first one of a variable name: an ASCII letter or digit, or one
of `_ [ ] { } ^ -`. -/
@[expose] def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '[' || c == ']' || c == '{' || c == '}' || c == '^' || c == '-'

/-- **An OPB variable name** (§3.3 of the documentation, as VeriPB 3.0.2 reads an instance): at
least two characters, the first an ASCII letter or `_`, the others name characters
(`Cslib.Logic.PL.VeriPB.Text.isNameChar`). This is the rule
`[a-zA-Z_][_a-zA-Z0-9\-\^\[\]\{\}]+` of `OPBToken::Var` in `opb_token.rs` of `veripb-parser`
0.1.2, the version VeriPB 3.0.2 locks. VeriPB also allows `-` after the first character, which
the documentation does not list. -/
@[expose] def isOPBName (t : String) : Bool :=
  match t.toList with
  | c :: d :: cs => (c.isAlpha || c == '_') && (d :: cs).all isNameChar
  | _ => false

/-- **A variable name of a proof**: an OPB name (`Cslib.Logic.PL.VeriPB.Text.isOPBName`), or the
name `$a` of an auxiliary variable of an order (§5.3), a `$` followed by name characters. VeriPB
3.0.2 starts an identifier of a proof so (`is_start_of_identifier_symbol` and
`is_identifier_symbol` in its `src/parser/lexer.rs`); an instance and an output formula have OPB
names only. -/
@[expose] def isName (t : String) : Bool :=
  match t.toList with
  | c :: d :: cs => (c.isAlpha || c == '_' || c == '$') && (d :: cs).all isNameChar
  | _ => false

/-- An OPB name is a name. -/
theorem isName_of_isOPBName {t : String} (h : isOPBName t = true) : isName t = true := by
  unfold isOPBName at h
  unfold isName
  split at h
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨.inl h.1, h.2⟩
  · cases h

/-- **The variable names of an instance and its proof.** A standard name `xN` with `N - 1` below
`base` is the variable `N - 1`, as in `Cslib.Logic.PL.Literal.ofDIMACS`; the other names are the
variables `base`, `base + 1`, …, in the order of `others`. -/
structure Names where
  /-- The other names, in order of first appearance. -/
  others : List String
  /-- The standard names `xN` with `N - 1` below `base` are the variables below `base`. -/
  base : ℕ
  deriving @[expose] DecidableEq, Repr

/-- The number of a variable name. -/
@[expose] def Names.var? (N : Names) (t : String) : Option ℕ :=
  match stdVar? t with
  | some v => if v < N.base then some v else (N.others.idxOf? t).map (N.base + ·)
  | none => (N.others.idxOf? t).map (N.base + ·)

/-- The first variable after the named ones. -/
@[expose] def Names.next (N : Names) : ℕ := N.base + N.others.length

/-- The characters of the name of the variable `v`: `x(v + 1)` below `base`, the name of `others`
from there, and `#v`, not a name, from `Cslib.Logic.PL.VeriPB.Text.Names.next` on. -/
@[expose] def Names.nameChars (N : Names) (v : ℕ) : List Char :=
  if v < N.base then 'x' :: Nat.toDecimal (v + 1)
  else
    match N.others[v - N.base]? with
    | some s => s.toList
    | none => '#' :: Nat.toDecimal v

/-- **The name of the variable `v`** (`Cslib.Logic.PL.VeriPB.Text.Names.nameChars`). -/
@[expose] def Names.name (N : Names) (v : ℕ) : String := String.ofList (N.nameChars v)

/-- **Well-formed names**: the other names are distinct names, and none is a standard name below
`base`. Then distinct variables have distinct names
(`Cslib.Logic.PL.VeriPB.Text.Names.name_injective`), and the name of a variable below
`Cslib.Logic.PL.VeriPB.Text.Names.next` reads back as that variable
(`Cslib.Logic.PL.VeriPB.Text.Names.var?_name`). -/
structure Names.WF (N : Names) : Prop where
  /-- The other names are distinct. -/
  nodup : N.others.Nodup
  /-- The other names are names. -/
  name_ok : ∀ s ∈ N.others, isName s = true
  /-- No other name is a standard name below `base`. -/
  base_le : ∀ s ∈ N.others, ∀ v, stdVar? s = some v → N.base ≤ v

instance (N : Names) : Decidable N.WF :=
  decidable_of_iff (N.others.Nodup ∧ (∀ s ∈ N.others, isName s = true) ∧
      ∀ s ∈ N.others, ∀ v ∈ stdVar? s, N.base ≤ v)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- `N` extends `M`: the same base, and the other names of `M` first. Then the variables named by
`M` have the same names in `N`. -/
def Names.Extends (N M : Names) : Prop := N.base = M.base ∧ M.others <+: N.others

/-- A literal token `x` or `~x`. -/
@[expose] def Names.lit? (N : Names) (t : String) : Option (Literal ℕ) :=
  match dropChar? '~' t with
  | some r => (N.var? r).map ((·, false))
  | none => (N.var? t).map ((·, true))

/-- A token without the `~` of a negative literal. -/
@[expose] def bareName (t : String) : String := (dropChar? '~' t).getD t

/-- A literal token `x` or `~x` of an instance, with `x` an OPB name
(`Cslib.Logic.PL.VeriPB.Text.isOPBName`): not the name `$a` of an auxiliary variable. -/
@[expose] def Names.opbLit? (N : Names) (t : String) : Option (Literal ℕ) :=
  if isOPBName (bareName t) then N.lit? t else none

/-- The elements of `l` not in `acc`, after `acc`, each once, in order of first appearance. -/
@[expose] def addNew (acc : List String) : List String → List String
  | [] => acc
  | t :: ts => addNew (if acc.contains t then acc else acc ++ [t]) ts

/-- **The names `N` extended by the tokens `ts`**: the names of `ts` that `N` does not know are
the next variables, in order of first appearance. A standard name `xK` with `K - 1` at least
`N.base` is such a name. So a name of a proof that its formula does not mention is a fresh
variable. -/
@[expose] def Names.extend (N : Names) (ts : List String) : Names :=
  ⟨addNew N.others ((ts.map bareName).filter fun t => isName t && (N.var? t).isNone), N.base⟩

/-- The token lines of an OPB text, without the comment lines (starting with `*`) and the empty
lines. -/
@[expose] def opbTokenLines (s : String) : List (List String) :=
  ((lines s).map tokens).filter fun l =>
    match l.head? with
    | none => false
    | some t => !startsWithChar '*' t

/-- **The variable names of an OPB text**: the standard names `xN` are the variables `N - 1`, below
one more than the largest of them, and the other OPB names
(`Cslib.Logic.PL.VeriPB.Text.isOPBName`), in order of first appearance, the variables from there
on. A name `$a` of an auxiliary variable is not one of them. -/
@[expose] def opbNames (s : String) : Names :=
  let ts := (opbTokenLines s).flatten.filter fun t => isOPBName (bareName t)
  (⟨[], ((ts.map bareName).filterMap stdVar?).foldr (fun v m => max (v + 1) m) 0⟩ : Names).extend
    ts

/-! #### Well-formed names -/

/-- Every element of a list is strictly below `foldr (fun v m => max (v + 1) m) 0`. -/
theorem lt_foldr_max_succ {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    v < l.foldr (fun u m => max (u + 1) m) 0 := by
  induction l with
  | nil => cases hv
  | cons u l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Nat.lt_of_succ_le (Nat.le_max_left _ _)
    · exact (ih hv).trans_le (Nat.le_max_right _ _)

theorem dropChar?_ofList (c d : Char) (ds : List Char) :
    dropChar? c (String.ofList (d :: ds)) = if d == c then some (String.ofList ds) else none := by
  rw [dropChar?, String.toList_ofList]

/-- The standard name `x(n + 1)` is the variable `n`. -/
theorem stdVar?_std (n : ℕ) : stdVar? (String.ofList ('x' :: Nat.toDecimal (n + 1))) = some n := by
  rw [stdVar?, dropChar?_ofList]
  simp [nat?, String.toList_ofList, Nat.ofDecimal?_toDecimal]

private theorem mem_addNew {acc l : List String} {t : String} :
    t ∈ addNew acc l ↔ t ∈ acc ∨ t ∈ l := by
  induction l generalizing acc with
  | nil => simp [addNew]
  | cons u l ih =>
    rw [addNew, ih]
    split
    · rename_i hu
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl (List.contains_iff_mem.1 hu)
        · exact .inr h
    · simp only [List.mem_append, List.mem_cons]
      tauto

private theorem nodup_addNew {acc : List String} (h : acc.Nodup) (l : List String) :
    (addNew acc l).Nodup := by
  induction l generalizing acc with
  | nil => exact h
  | cons u l ih =>
    rw [addNew]
    split
    · exact ih h
    · rename_i hu
      exact ih (List.nodup_append.2 ⟨h, List.nodup_singleton u, fun a ha b hb hab =>
        hu (List.contains_iff_mem.2 (by simp_all))⟩)

private theorem prefix_addNew (acc l : List String) : acc <+: addNew acc l := by
  induction l generalizing acc with
  | nil => exact List.prefix_refl _
  | cons u l ih =>
    rw [addNew]
    split
    · exact ih acc
    · exact (List.prefix_append _ _).trans (ih _)

/-- Extending well-formed names keeps them well formed. -/
theorem Names.WF.extend {N : Names} (hN : N.WF) (ts : List String) : (N.extend ts).WF where
  nodup := nodup_addNew hN.nodup _
  name_ok s hs := by
    rcases mem_addNew.1 hs with hs | hs
    · exact hN.name_ok s hs
    · exact (Bool.and_eq_true _ _ ▸ (List.mem_filter.1 hs).2).1
  base_le s hs v hv := by
    rcases mem_addNew.1 hs with hs | hs
    · exact hN.base_le s hs v hv
    · have h := (Bool.and_eq_true _ _ ▸ (List.mem_filter.1 hs).2).2
      simp only [Names.var?, hv, Option.isNone_iff_eq_none] at h
      dsimp only [Names.extend]
      by_contra hlt
      simp [not_le.1 hlt] at h

/-- Extended names extend. -/
theorem Names.extends_extend (N : Names) (ts : List String) : (N.extend ts).Extends N :=
  ⟨rfl, prefix_addNew _ _⟩

/-- **The names of an OPB text are well formed.** -/
theorem opbNames_wf (s : String) : (opbNames s).WF :=
  Names.WF.extend ⟨List.nodup_nil, by simp, by simp⟩ _

/-- **The name of a variable below `next` reads back as that variable.** -/
theorem Names.var?_name {N : Names} (hN : N.WF) {v : ℕ} (hv : v < N.next) :
    N.var? (N.name v) = some v := by
  unfold Names.name Names.nameChars
  split
  · rename_i hlt
    rw [Names.var?, stdVar?_std]
    simp [hlt]
  · rename_i hle
    have hi : v - N.base < N.others.length := by
      unfold Names.next at hv
      omega
    rw [List.getElem?_eq_getElem hi]
    simp only [String.ofList_toList]
    have hidx : N.others.idxOf? N.others[v - N.base] = some (v - N.base) :=
      List.idxOf?_eq_some_iff.2 ⟨hi, rfl, fun j hj h =>
        hj.ne ((hN.nodup.getElem_inj_iff (i := j) (j := v - N.base)).1 h)⟩
    have hmap : (N.others.idxOf? N.others[v - N.base]).map (N.base + ·) = some v := by
      rw [hidx]
      simp
      omega
    unfold Names.var?
    split
    · rename_i u hu
      simp [Nat.not_lt.2 (hN.base_le _ (List.getElem_mem hi) u hu), hmap]
    · exact hmap

/-- A standard name is written without leading zeros: it is `x(n + 1)` for its variable `n`. -/
theorem eq_of_stdVar? {t : String} {n : ℕ} (h : stdVar? t = some n) :
    t = String.ofList ('x' :: Nat.toDecimal (n + 1)) := by
  unfold stdVar? at h
  split at h
  · rename_i r hr
    split at h
    · rename_i m _
      split at h
      · rename_i heq
        cases h
        unfold dropChar? at hr
        split at hr
        · rename_i d cs hcs
          split at hr
          · rename_i hd
            cases hr
            rw [beq_iff_eq] at hd heq
            subst hd
            rw [String.toList_ofList] at heq
            rw [← heq] at hcs
            rw [← hcs, String.ofList_toList]
          · cases hr
        · cases hr
      · cases h
    · cases h
  · cases h

/-- **A name read as a variable is the name of that variable.** -/
theorem Names.name_of_var? {N : Names} {t : String} {w : ℕ} (h : N.var? t = some w) :
    N.name w = t := by
  have hlook : ∀ {w}, (N.others.idxOf? t).map (N.base + ·) = some w → N.name w = t := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hw
    obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.1 hi
    simp only [Names.name, Names.nameChars, Nat.not_lt.2 (Nat.le_add_right N.base i), ↓reduceIte,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hlt, hget, String.ofList_toList]
  unfold Names.var? at h
  split at h
  · rename_i v hv
    split at h
    · rename_i hlt
      cases h
      simp only [Names.name, Names.nameChars, hlt, ↓reduceIte]
      exact (eq_of_stdVar? hv).symm
    · exact hlook h
  · exact hlook h

/-- Distinct variables below `next` have distinct names. -/
theorem Names.name_injOn {N : Names} (hN : N.WF) : Set.InjOn N.name {v | v < N.next} :=
  fun _ hv _ hw h => Option.some.inj ((var?_name hN hv).symm.trans (h ▸ var?_name hN hw))

private theorem isNameChar_of_isDigit {c : Char} (h : c.isDigit = true) : isNameChar c = true := by
  simp [isNameChar, Char.isAlphanum, h]

/-- A standard name is an OPB name. -/
private theorem isOPBName_std (n : ℕ) :
    isOPBName (String.ofList ('x' :: Nat.toDecimal (n + 1))) = true := by
  obtain ⟨d, ds, h, -⟩ := Nat.exists_toDecimal_eq_cons (n + 1)
  rw [h, isOPBName, String.toList_ofList]
  simp only [show ('x' : Char).isAlpha = true by decide, Bool.true_or, Bool.true_and,
    List.all_eq_true]
  intro c hc
  exact isNameChar_of_isDigit (Nat.isDigit_of_mem_toDecimal (h ▸ hc))

/-- The name of a variable below `next` is its standard name or one of the other names. -/
private theorem Names.name_eq_or_mem {N : Names} {v : ℕ} (hv : v < N.next) :
    N.name v = String.ofList ('x' :: Nat.toDecimal (v + 1)) ∨ N.name v ∈ N.others := by
  unfold Names.name Names.nameChars
  split
  · exact .inl rfl
  · have hi : v - N.base < N.others.length := by
      unfold Names.next at hv
      omega
    rw [List.getElem?_eq_getElem hi]
    simp only [String.ofList_toList]
    exact .inr (List.getElem_mem hi)

/-- **The name of a variable below `next` is a name.** -/
theorem Names.isName_name {N : Names} (hN : N.WF) {v : ℕ} (hv : v < N.next) :
    isName (N.name v) = true := by
  rcases N.name_eq_or_mem hv with h | h
  · exact h ▸ isName_of_isOPBName (isOPBName_std v)
  · exact hN.name_ok _ h

/-- **The name of a variable below `next` is an OPB name** when the other names are. -/
theorem Names.isOPBName_name {N : Names} (hN : ∀ s ∈ N.others, isOPBName s = true) {v : ℕ}
    (hv : v < N.next) : isOPBName (N.name v) = true := by
  rcases N.name_eq_or_mem hv with h | h
  · exact h ▸ isOPBName_std v
  · exact hN _ h

private theorem nameChars_of_le {N : Names} {v : ℕ} (hv : N.next ≤ v) :
    N.nameChars v = '#' :: Nat.toDecimal v := by
  unfold Names.nameChars Names.next at *
  simp only [show ¬ v < N.base by omega, ↓reduceIte]
  rw [List.getElem?_eq_none (by omega)]

/-- **Distinct variables have distinct names**, for well-formed names: from `next` on, the
variable `v` is named `#v`, which is not a name. -/
theorem Names.name_injective {N : Names} (hN : N.WF) : Function.Injective N.name := by
  have hfar : ∀ {v w}, v < N.next → N.next ≤ w → N.name v ≠ N.name w := @fun v w hv hw h => by
    have := Names.isName_name hN hv
    rw [h, Names.name, nameChars_of_le hw, isName, String.toList_ofList] at this
    obtain ⟨d, ds, hd, -⟩ := Nat.exists_toDecimal_eq_cons w
    rw [hd] at this
    simp at this
  intro v w h
  rcases lt_or_ge v N.next with hv | hv <;> rcases lt_or_ge w N.next with hw | hw
  · exact Names.name_injOn hN hv hw h
  · exact absurd h (hfar hv hw)
  · exact absurd h.symm (hfar hw hv)
  · have h' := congrArg String.toList h
    simp only [Names.name, String.toList_ofList, nameChars_of_le hv, nameChars_of_le hw,
      List.cons.injEq, true_and] at h'
    have := congrArg Nat.ofDecimal? h'
    simpa [Nat.ofDecimal?_toDecimal] using this

/-- A name read as a variable is read below `next`. -/
theorem Names.lt_next_of_var? {N : Names} {t : String} {w : ℕ} (h : N.var? t = some w) :
    w < N.next := by
  have hlook : ∀ {w}, (N.others.idxOf? t).map (N.base + ·) = some w → w < N.next := fun hw => by
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact Nat.add_lt_add_left (List.idxOf?_eq_some_iff.1 hi).1 N.base
  unfold Names.var? at h
  split at h
  · split at h
    · cases h
      unfold Names.next
      omega
    · exact hlook h
  · exact hlook h

/-- Names that extend `M` name the variables below `M.next` as `M` does. -/
theorem Names.Extends.name_eq {N M : Names} (h : N.Extends M) {v : ℕ} (hv : v < M.next) :
    N.name v = M.name v := by
  obtain ⟨hb, l, hl⟩ := h
  unfold Names.name Names.nameChars
  rw [hb]
  split
  · rfl
  · have hi : v - M.base < M.others.length := by
      unfold Names.next at hv
      omega
    rw [← hl, List.getElem?_append_left hi]

/-- **The names of an OPB text read each of its OPB names**: a standard name as its number. -/
theorem opbNames_var? {s t : String} (ht : t ∈ (opbTokenLines s).flatten)
    (hn : isOPBName (bareName t) = true) :
    ∃ w, (opbNames s).var? (bareName t) = some w ∧ ∀ v, stdVar? (bareName t) = some v → w = v := by
  have hmem : bareName t ∈ ((opbTokenLines s).flatten.filter fun t => isOPBName (bareName t)).map
      bareName := List.mem_map_of_mem (List.mem_filter.2 ⟨ht, hn⟩)
  set ts := ((opbTokenLines s).flatten.filter fun t => isOPBName (bareName t)).map bareName
  set b := (ts.filterMap stdVar?).foldr (fun v m => max (v + 1) m) 0
  have hb : (opbNames s).base = b := rfl
  cases hv : stdVar? (bareName t) with
  | some v =>
    have hlt : v < b := lt_foldr_max_succ (List.mem_filterMap.2 ⟨_, hmem, hv⟩)
    exact ⟨v, by simp [Names.var?, hv, hb, hlt], fun _ h => Option.some.inj h⟩
  | none =>
    have hin : bareName t ∈ (opbNames s).others := by
      refine mem_addNew.2 (.inr (List.mem_filter.2 ⟨hmem, ?_⟩))
      simp [isName_of_isOPBName hn, Names.var?, hv]
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1
      (List.isSome_idxOf?.2 hin : ((opbNames s).others.idxOf? (bareName t)).isSome)
    exact ⟨(opbNames s).base + i, by simp [Names.var?, hv, hi], fun _ h => by cases h⟩

end Cslib.Logic.PL.VeriPB.Text

end
