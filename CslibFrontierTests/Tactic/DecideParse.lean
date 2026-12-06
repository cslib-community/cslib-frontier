/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Tactic.DecideParse

/-! # Tests for `decide_parse`

`decide_parse` proves the results of a reader by `decide +kernel`. When the claimed result is
wrong, it reports what the reader returned: its error message when it rejects the text (here
`ac 2`, an input port of gain other than `1`), or that it accepted the text with another
result. The tactic applies to any reader into `Except ε α`, as the last tests show for a reader
of digits.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DecideParse

open Cslib.Electrical Cslib.Electrical.Text

/-- A source line with an input port, `ac 1`. -/
example : parse "t\nV1 in 0 ac 1\n.end\n" =
    .ok ⟨⟨1, 1, [⟨1, 0, .voltageSource 0 (some 0)⟩]⟩, [], ["in".toList], ["V1".toList]⟩ := by
  decide_parse

/-- An input port of gain `2` is rejected, with a message. -/
example : parse "t\nV1 in 0 ac 2\n.end\n" =
    .error "unsupported source: only `ac 1` input ports" := by
  decide_parse

/-- A message built from the text. -/
example : parse "t\nR1 a 0 1kohm\n.end\n" = .error "malformed value: 1kohm" := by
  decide_parse

/--
error: decide_parse: the reader returned the error
"unsupported source: only `ac 1` input ports"
-/
#guard_msgs (whitespace := lax) in
example : parse "t\nV1 in 0 ac 2\n.end\n" =
    .ok ⟨⟨1, 1, [⟨1, 0, .voltageSource 0 (some 0)⟩]⟩, [], ["in".toList], ["V1".toList]⟩ := by
  decide_parse

/-- error: decide_parse: the reader succeeded, but its result differs from the expected value -/
#guard_msgs in
example : parse "t\nV1 in 0 ac 1\n.end\n" =
    .ok ⟨⟨1, 1, [⟨1, 0, .voltageSource 5 (some 0)⟩]⟩, [], ["in".toList], ["V1".toList]⟩ := by
  decide_parse

/-- error: decide_parse: the reader returned the error "malformed value: 1kohm", not the expected
"malformed value: 1k" -/
#guard_msgs (whitespace := lax) in
example : parse "t\nR1 a 0 1kohm\n.end\n" = .error "malformed value: 1k" := by
  decide_parse

/-! ### Other readers -/

/-- A reader of a single digit. -/
def digit : String → Except String ℕ
  | "0" => .ok 0
  | "1" => .ok 1
  | s => .error ("not a digit: " ++ s)

example : digit "1" = .ok 1 := by decide_parse

example : digit "x" = .error "not a digit: x" := by decide_parse

/-- error: decide_parse: the reader returned the error "not a digit: 2" -/
#guard_msgs in
example : digit "2" = .ok 2 := by decide_parse

/-- error: decide_parse: the reader succeeded, but the error "not a digit: 1" was expected -/
#guard_msgs in
example : digit "1" = .error "not a digit: 1" := by decide_parse

end CslibFrontierTests.DecideParse
