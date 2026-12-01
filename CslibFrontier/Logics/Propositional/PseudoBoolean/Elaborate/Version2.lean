/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Version 2.0 of the VeriPB proof format: a front end

`Cslib.Logic.PL.VeriPB.Elab.toVersion3` rewrites a proof of version 2.0 of the VeriPB proof
format, the version that the pseudo-Boolean solver RoundingSat writes, into a proof of version 3.0,
rule by rule, for the reader of the augmented format (`Cslib.Logic.PL.VeriPB.Elab.Parse`). A text
whose first line other than a blank line or a `*` comment is not the header
`pseudo-Boolean proof version 2.0` is left unchanged. The constraints, literals, witnesses and
constraint references of a rule are copied unchanged, and read by the reader of version 3.0: the
rewritten proof has the syntax tree (`Cslib.Logic.PL.VeriPB.Elab.AStep`) that the 3.0 reader gives
for the same rules written in version 3.0, so that the elaborator and the kernel checker are those
of version 3.0. Each line becomes one line, so the line numbers of the reader's error messages are
those of the proof of version 2.0.

The two versions differ in their lexical structure: a rule of version 2.0 ends at the end of its
line, a constraint ends with `;`, and the optional arguments after it are separated by `;`, where
version 3.0 ends each rule with `;`, separates optional arguments by `:` and reads newlines as
whitespace (VeriPB's `migration_guide.md`). The front end is therefore a rewriting of lines, ahead
of the lexer of version 3.0, rather than a second reader of tokens.

**The supported rules.** The rules that RoundingSat writes (`src/Logger.cpp`,
`src/ProofBuffer.cpp` and `src/ConstrExp.cpp` of RoundingSat, commit `d4edbf7`), with the syntax
that VeriPB 3.0.2 (commit `f50be284`) reads for version 2.0 (`veripb-parser/src/pbp_parser/
legacy_v2`), each rewritten to the rule of version 3.0 on the right:
* `pseudo-Boolean proof version 2.0` to `pseudo-Boolean proof version 3.0`;
* a blank line or a comment, a line starting with `*`, to a blank line;
* `f N` to `f N;`;
* `p ops` and `pol ops` to `pol ops;`, the operations being those of version 2.0: constraint
  references, literals, `+`, `k *`, `k d`, `s` and `x w`. The operations `c`, `m`, `n` and `-` of
  version 3.0 are rejected wherever the reader of version 3.0 would read them as tokens, so also in
  `2c` or `c+`, and with them a variable named `c`, `m` or `n`;
* `rup C; [hints]` to `rup C [: hints];`, where `C;` is a constraint with the `;` that ends it in
  version 2.0, and without hints the rule searches for them;
* `ia C; [id]` to `ia C [: id];`, and `e C; [id]` to `e C [: id];`;
* `soli lits` to `soli lits;`;
* `del id ids`, with an optional `;` after the references, to `del id ids;`, the repeated
  references dropped, as VeriPB does;
* `red C; ω`, with an optional `;` after a nonempty witness `ω`, to `red C : ω;`, and
  `red C; ω; begin` to `red C : ω : subproof`, which opens a subproof; in it, `proofgoal g`, a
  line of its own, opens a proof goal, and `end [id]` closes the goal or the subproof, as
  `qed [: id];`. A subproof or proof goal still open at `output`, `conclusion`, the end of the
  proof or the end of the text is rejected;
* `red` with an empty witness, a proof by contradiction, which version 3.0 writes as `pbc`
  (VeriPB's `migration_guide.md`): `red C; ;` to `pbc C;`, in which `C` takes the next number
  and its negation none, as in VeriPB, and `red C; ; begin` to
  `pbc C : subproof`, with `end [id]` to `qed [: id];`. RoundingSat writes the latter for the cuts
  of its LP solver (`src/LpSolver.cpp`), with the derivation directly in the subproof. A
  `proofgoal` in it, which the subproof of `pbc` does not have, is rejected;
* `output G [T]` to `output G [T];`;
* `conclusion` with `NONE`, `UNSAT [: id]`, `SAT [: lits]` or `BOUNDS lb [: id] ub [: lits]`
  (each bound an integer or `INF`), with `;` appended;
* `end pseudo-Boolean proof` to `end pseudo-Boolean proof;`, after which the text is not read.

Every other rule of version 2.0 is rejected with an error naming it: the short forms `u`, `d`,
`v`, `o`, `#` and `w` (of `rup`, `del id`, `solx`, `soli`, `setlvl` and `wiplvl`), `a`, `i`, `ea`,
`dom`, `core`, `delc`, `deld`, `del` by `range`, `spec` or `find`, checked deletion, `obju`,
`pre_order` and `def_order` with their sections, `load_order`, `is_deleted`, `eobj`, `fail`,
`strengthening_to_core` and the timers. So is a `%` or a `:` outside a conclusion, which the
reader of version 3.0 would read as a comment or a separator. A proof that uses those rules can
be translated by VeriPB, which reads version 2.0: `veripb --elaborate OUT.pbp FORMULA PROOF`
writes it in the kernel format of version 3.0, which the reader of version 3.0 reads.

Like the reader, the front end is untrusted: the elaborated proof is checked by the kernel
checker against the parsed instance.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab

namespace Version2

/-- The words of a line, separated by whitespace. -/
private def words (l : String) : List String :=
  (l.split Char.isWhitespace).toList.filterMap fun w =>
    if w.isEmpty then none else some w.toString

/-- `s` split at its first `;`: the text before it, and the text after it if there is a `;`. -/
private def splitSemi (s : String) : String × Option String :=
  match s.splitOn ";" with
  | p :: ps@(_ :: _) => (p, some (";".intercalate ps))
  | _ => (s, none)

/-- Whether `c` starts an identifier for the lexer of version 3.0 (`Lexer.isIdStart`). -/
private def idStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '@' || c == '$'

/-- Whether `c` continues an identifier for the lexer of version 3.0 (`Lexer.isIdChar`). -/
private def idChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '[' || c == ']' || c == '{' || c == '}' || c == '^' || c == '-'

/-- The tokens of `s`, split where the lexer of version 3.0 splits them (`Lexer.scan`, and
`Parse.polFast`, which splits at the same places): an identifier, a number with its sign, `->`,
`#` with its digits, a run of `<`, `=` and `>`, or any other character on its own. So `2c` is the
two tokens `2` and `c`, and `c+` the two tokens `c` and `+`. -/
private def tokens (s : String) : List String :=
  go (s.length + 1) s.toList []
where
  /-- The tokens of `cs`, after the tokens `acc` in reverse order, with fuel above the length. -/
  go : ℕ → List Char → List String → List String
  | 0, _, acc | _, [], acc => acc.reverse
  | fuel + 1, c :: cs, acc =>
    let tok (t r : List Char) := go fuel r (String.ofList t :: acc)
    if c == ' ' || c == '\t' || c == '\r' || c == '\n' then go fuel cs acc
    else if idStart c then tok (c :: cs.takeWhile idChar) (cs.dropWhile idChar)
    else if c.isDigit || ((c == '+' || c == '-') && (cs.head?.any Char.isDigit)) then
      let num (d : Char) := d.isDigit || d == '.'
      tok (c :: cs.takeWhile num) (cs.dropWhile num)
    else if c == '-' && cs.head? == some '>' then tok ['-', '>'] cs.tail
    else if c == '#' then tok (c :: cs.takeWhile Char.isDigit) (cs.dropWhile Char.isDigit)
    else if c == '<' || c == '=' || c == '>' then
      let cmp (d : Char) := d == '<' || d == '=' || d == '>'
      tok (c :: cs.takeWhile cmp) (cs.dropWhile cmp)
    else tok [c] cs

/-- Whether `s` is only whitespace. -/
private def blank (s : String) : Bool := s.all Char.isWhitespace

/-- Fail with a message naming the line `n`, as the reader of version 3.0 does. -/
private def fail {α : Type} (n : ℕ) (msg : String) : Except String α :=
  .error s!"line {n}: {msg}"

/-- The rules of version 2.0 that the front end reads, for error messages. -/
private def supported : String :=
  "f, p, pol, rup, ia, e, soli, del id, red, proofgoal, end, output, conclusion"

/-- A block open at a line of a proof of version 2.0: the subproof of a `red` with a witness, the
subproof of a `red` with an empty witness (a `pbc` in version 3.0), or a proof goal. -/
private inductive Block
  | red
  | pbc
  | goal

/-- The line of version 3.0 for the line `l`, number `n`, of a proof of version 2.0, after its
header, inside the open blocks `blocks`, innermost first; with the open blocks after it, and
whether it ends the proof. -/
private def rule (n : ℕ) (blocks : List Block) (l : String) :
    Except String (String × List Block × Bool) := do
  let t := l.trimAscii
  if t.isEmpty || t.startsWith "*" then return ("", blocks, false)
  let ws := words l
  let w := ws.headD ""
  -- The text after the first word, with the whitespace before it.
  let rest := (t.drop w.length).toString
  if l.contains '%' then fail n "unexpected `%` in a proof of version 2.0"
  if w != "conclusion" && l.contains ':' then
    fail n "unexpected `:` in a proof of version 2.0"
  let noSemi : Except String Unit :=
    if rest.contains ';' then fail n s!"unexpected `;` after `{w}`" else pure ()
  match w with
  | "f" => noSemi; return (s!"f{rest};", blocks, false)
  | "p" | "pol" =>
    noSemi
    -- `c`, `m`, `n` and `-` are read as tokens of their own, as the reader of version 3.0 reads
    -- them, so that `2c` and `c+` are rejected too.
    if let some o := (tokens rest).find? (["c", "m", "n", "-"].contains ·) then
      fail n s!"the operation `{o}` of `pol` is not in version 2.0"
    return (s!"pol{rest};", blocks, false)
  | "rup" | "ia" | "e" =>
    let (c, h) := splitSemi rest
    let some h := h | fail n s!"expected `;` after the constraint of `{w}`"
    if h.contains ';' then fail n s!"unexpected `;` after the hints of `{w}`"
    return (if blank h then s!"{w}{c};" else s!"{w}{c}:{h};", blocks, false)
  | "soli" => noSemi; return (s!"soli{rest};", blocks, false)
  | "del" =>
    match words rest with
    | "id" :: _ =>
      let (ids, after) := splitSemi (((rest.trimAscii).drop 2).toString)
      if !blank (after.getD "") then
        fail n "checked deletion (a witness after `del id`) is not supported in version 2.0"
      return (s!"del id {" ".intercalate (words ids).eraseDups};", blocks, false)
    | k :: _ => fail n s!"the deletion `del {k}` of version 2.0 is not supported"
    | [] => fail n "expected `id` after `del`"
  | "red" =>
    let (c, r) := splitSemi rest
    let some r := r | fail n "expected `;` after the constraint of `red`"
    let (ω, r) := splitSemi r
    -- With an empty witness, the rule is a proof by contradiction, `pbc` in version 3.0, which
    -- does not allow an empty witness in `red` (VeriPB's `migration_guide.md`).
    let empty := blank ω
    match r.map words with
    | none | some [] =>
      -- Without a `;` after the witness, a last word `begin` is a `begin` without its `;`; after
      -- a `;`, a word `begin` of the witness is the name of a variable.
      if r.isNone && (words ω).getLast? == some "begin" then
        fail n "expected `;` before `begin`"
      return (if empty then s!"pbc{c};" else s!"red{c}:{ω};", blocks, false)
    | some ["begin"] =>
      return if empty then (s!"pbc{c}: subproof", .pbc :: blocks, false)
        else (s!"red{c}:{ω}: subproof", .red :: blocks, false)
    | some _ => fail n "expected `begin` or the end of the line after the witness of `red`"
  | "proofgoal" =>
    noSemi
    -- A proof goal of version 2.0 is the goal on a line of its own, the rule that proves it on
    -- the next lines.
    let [_, g] := ws | fail n "expected a goal and the end of the line after `proofgoal`"
    match blocks with
    | .red :: _ => return (s!"proofgoal {g}", .goal :: blocks, false)
    | .pbc :: _ =>
      fail n "`proofgoal` in the subproof of a `red` with an empty witness is not supported"
    | _ => fail n "`proofgoal` outside the subproof of a `red`"
  | "end" =>
    noSemi
    match ws with
    | ["end", "pseudo-Boolean", "proof"] =>
      if !blocks.isEmpty then fail n "the proof ends inside a subproof"
      return ("end pseudo-Boolean proof;", [], true)
    | ["end"] =>
      if blocks.isEmpty then fail n "`end` outside a subproof"
      return ("qed;", blocks.tail, false)
    | ["end", h] =>
      if blocks.isEmpty then fail n "`end` outside a subproof"
      return (s!"qed : {h};", blocks.tail, false)
    | _ => fail n "expected a constraint reference or the end of the line after `end`"
  | "output" =>
    noSemi
    if !blocks.isEmpty then fail n "`output` inside a subproof"
    return (s!"output{rest};", blocks, false)
  | "conclusion" =>
    noSemi
    if !blocks.isEmpty then fail n "`conclusion` inside a subproof"
    match words rest with
    | k :: _ =>
      if !["NONE", "UNSAT", "SAT", "BOUNDS"].contains k then
        fail n s!"the conclusion `{k}` is not in version 2.0"
      return (s!"conclusion{rest};", blocks, false)
    | [] => fail n "expected a conclusion after `conclusion`"
  | "pseudo-Boolean" => fail n "a second header"
  | _ => fail n s!"the rule `{w}` of version 2.0 is not supported (supported: {supported})"

/-- The header of a proof of version 2.0, as words. -/
private def header : List String := ["pseudo-Boolean", "proof", "version", "2.0"]

end Version2

open Version2 in
/-- **The front end of version 2.0**: for the text `pbp` of a proof of version 2.0 of the VeriPB
format, its rewriting into version 3.0, line by line, or an error naming the first line it does not
read; any other text unchanged. A text is of version 2.0 when its first line other than a blank
line or a `*` comment is `pseudo-Boolean proof version 2.0`.

Only the rules and spellings listed in the module documentation, those that RoundingSat writes,
are read, each into the rule of version 3.0 that VeriPB's migration guide gives for it (`red`
with an empty witness into `pbc`); every other line is rejected. The arguments of a rule
(constraints, literals, witnesses, references) are copied, not checked, so the result is a text for
the local reader of version 3.0 (`Cslib.Logic.PL.VeriPB.Elab.Parse`), which checks them; it is not
claimed to be the same proof for any other reader. Untrusted, as that reader is. -/
def toVersion3 (pbp : String) : Except String String := do
  let first := pbp.lines.find? fun l => let t := l.trimAscii; !t.isEmpty && !t.startsWith "*"
  let some h := first | return pbp
  if words h.toString != header then return pbp
  let mut out : Array String := #[]
  let mut blocks : List Block := []
  let mut seen := false
  let mut n := 0
  for l in pbp.lines do
    n := n + 1
    let l := l.toString
    if !seen && words l == header then
      seen := true
      out := out.push "pseudo-Boolean proof version 3.0"
      continue
    let (l', d, stop) ← rule n blocks l
    out := out.push l'
    blocks := d
    if stop then break
  if !blocks.isEmpty then fail n "the proof ends inside a subproof"
  return "\n".intercalate out.toList

end Cslib.Logic.PL.VeriPB.Elab

end
