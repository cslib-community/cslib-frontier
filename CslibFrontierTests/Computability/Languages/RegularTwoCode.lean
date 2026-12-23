/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Computability.Languages.Code.RegularTwoCode
meta import CslibFrontier.Computability.Languages.Code.RegularTwoCode

/-!
# Executable checks for the regular `2`-code decision procedure

Runs `Cslib.Language.instDecidableIsNCodeTwoAccepts` (Jürgensen–Konstantinidis, Table 9.1) on
small DFAs over `Bool`. `2`-codes: `0*1` (a prefix code), `{0, 01, 10}` (a `2`-code that is not a
`3`-code) and `{01, 10}`. Not `2`-codes: `0⁺` (contains `0` and `00`), `(01)⁺` (contains `01`
and `0101`, powers of a word that is not a letter), `{01, 010101}` (the powers `(01)¹` and
`(01)³`, found only after exploring the orbit past an intermediate rejecting state) and
`{ε, 1}` (contains the empty word).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.RegularTwoCode

open Cslib.Language

/-- A DFA for `0*1`: state `0` reads zeros, `1` accepts, `2` is a sink. -/
def zeroStarOne : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 then (if b then 1 else 0) else 2, 0, {1}⟩

instance : DecidablePred (· ∈ zeroStarOne.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA over the words of length at most two: state `1` is `0`, `2` is `1`, `3` is `01`,
`4` is `10` and `5` is a sink. -/
def upToTwo (acc : Set (Fin 6)) : DFA Bool (Fin 6) :=
  ⟨fun q b => match q.val, b with
    | 0, false => 1 | 0, true => 2 | 1, true => 3 | 2, false => 4 | _, _ => 5, 0, acc⟩

/-- A DFA for `{0, 01, 10}`. -/
def zeroOneTen : DFA Bool (Fin 6) := upToTwo {1, 3, 4}

instance : DecidablePred (· ∈ zeroOneTen.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1 ∨ q = 3 ∨ q = 4))

/-- A DFA for `{01, 10}`. -/
def oneTen : DFA Bool (Fin 6) := upToTwo {3, 4}

instance : DecidablePred (· ∈ oneTen.accept) :=
  fun q => inferInstanceAs (Decidable (q = 3 ∨ q = 4))

/-- A DFA for `{ε, 1}`. -/
def emptyOrOne : DFA Bool (Fin 6) := upToTwo {0, 2}

instance : DecidablePred (· ∈ emptyOrOne.accept) :=
  fun q => inferInstanceAs (Decidable (q = 0 ∨ q = 2))

/-- A DFA for `0⁺`: state `1` accepts and reads zeros, `2` is a sink. -/
def zeroPlus : DFA Bool (Fin 3) :=
  ⟨fun q b => if b then 2 else if q = 2 then 2 else 1, 0, {1}⟩

instance : DecidablePred (· ∈ zeroPlus.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA for `(01)ⁿ` with `n` in a set `ns ⊆ {1, 2, 3}`: state `2k` has read `(01)ᵏ`, state
`2k + 1` has read `(01)ᵏ0`, and `7` is a sink. -/
def zeroOnePowers (acc : Set (Fin 8)) : DFA Bool (Fin 8) :=
  ⟨fun q b => if q.val < 6 ∧ (q.val % 2 == 0) = !b then q + 1 else 7, 0, acc⟩

/-- A DFA for `{01, 010101}`. -/
def zeroOneOneThree : DFA Bool (Fin 8) := zeroOnePowers {2, 6}

instance : DecidablePred (· ∈ zeroOneOneThree.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2 ∨ q = 6))

/-- A DFA for `{01}`. -/
def zeroOneOnly : DFA Bool (Fin 8) := zeroOnePowers {2}

instance : DecidablePred (· ∈ zeroOneOnly.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2))

/-- A DFA for `(01)⁺`: state `1` has read an odd-length prefix, `2` accepts, `3` is a sink. -/
def zeroOnePlus : DFA Bool (Fin 4) :=
  ⟨fun q b => match q.val, b with
    | 0, false => 1 | 2, false => 1 | 1, true => 2 | _, _ => 3, 0, {2}⟩

instance : DecidablePred (· ∈ zeroOnePlus.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2))

#guard decide (IsNCode 2 (zeroStarOne.accepts : Set (List Bool)))
#guard decide (IsNCode 2 (zeroOneTen.accepts : Set (List Bool)))
#guard decide (IsNCode 2 (oneTen.accepts : Set (List Bool)))
#guard decide (IsNCode 2 (zeroOneOnly.accepts : Set (List Bool)))
#guard !decide (IsNCode 2 (emptyOrOne.accepts : Set (List Bool)))
#guard !decide (IsNCode 2 (zeroPlus.accepts : Set (List Bool)))
#guard !decide (IsNCode 2 (zeroOnePlus.accepts : Set (List Bool)))
#guard !decide (IsNCode 2 (zeroOneOneThree.accepts : Set (List Bool)))

end CslibFrontierTests.RegularTwoCode
