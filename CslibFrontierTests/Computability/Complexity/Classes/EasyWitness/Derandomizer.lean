/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomizer

/-!
# Tests for the derandomizing language of an easy-witness argument

A degenerate `Cslib.Complexity.EasyWitness.TableDerandomizer` with no coins, no proof and
one-bit tables (`coinLen = 0`, `proofLen = 0`, `tableBits = 0`), whose domain is the words of
length one, whose check accepts exactly the table `[true]` and whose test always accepts:

* `accepts` is true on a word in the domain with a certificate that passes the check;
* `accepts` is false when the certificate fails the check, and when the word is outside the
  domain;
* `language` contains `[true]` and `[false]` but not `[true, true]` or `[]`: outside the domain the
  certificate has length `0` and is not accepted;
* with a test that always rejects, no certificate is accepted: the vote of the seeds is counted.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.Derandomizer

open Cslib.Complexity.EasyWitness

/-- The degenerate derandomizer: words of length one, tables `[true]`, no coins. -/
def degenerate : TableDerandomizer where
  domain w := decide (w.length = 1)
  tableBits _ := 0
  check _ T := decide (T = [true])
  proofLen _ := 0
  test _ _ _ := true
  testSize _ := 0
  coinLen _ := 0
  seedBits _ := 0

/-- A certificate of the right length has length `1` on words in the domain. -/
example : degenerate.certLength [true] = 1 ∧ degenerate.certLength [true, true] = 0 := by
  decide

/-- The word `[true]` with the table `[true]` is accepted. -/
example : degenerate.accepts [true] [true] = true := by decide

/-- The word `[true]` with the table `[false]` fails the check. -/
example : degenerate.accepts [true] [false] = false := by decide

/-- The word `[true, true]` is outside the domain. -/
example : degenerate.accepts [true, true] [true] = false := by decide

/-- The language contains `[true]`. -/
example : [true] ∈ degenerate.language := ⟨[true], by decide, by decide⟩

/-- The language does not contain `[true, true]`: its only certificate is empty. -/
example : [true, true] ∉ degenerate.language := by
  rintro ⟨c, hc, h⟩
  have hc' : c = [] := by simpa using hc.trans (by decide : degenerate.certLength _ = 0)
  subst hc'
  revert h
  decide

/-- The certificate need not be the word: `[false]` is accepted with the table `[true]`. -/
example : [false] ∈ degenerate.language := ⟨[true], by decide, by decide⟩

/-- The empty word is outside the domain, so it is not in the language. -/
example : ([] : List Bool) ∉ degenerate.language := by
  rintro ⟨c, hc, h⟩
  have hc' : c = [] := by simpa using hc.trans (by decide : degenerate.certLength [] = 0)
  subst hc'
  revert h
  decide

/-- The same derandomizer with a test that always rejects. -/
def rejecting : TableDerandomizer := { degenerate with test := fun _ _ _ => false }

/-- The verifier rejects the word `[true]` with the table `[true]`: the single seed gives a
rejected run of Arthur's test. -/
example : rejecting.accepts [true] [true] = false := by decide

/-- The language does not contain `[true]`, although a certificate of the right length passes the
check. -/
example : [true] ∉ rejecting.language := by
  rintro ⟨c, hc, h⟩
  have hc1 : c.length = 1 := hc.trans (by decide : rejecting.certLength [true] = 1)
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hc1
  revert h
  cases b <;> decide

end CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.Derandomizer
