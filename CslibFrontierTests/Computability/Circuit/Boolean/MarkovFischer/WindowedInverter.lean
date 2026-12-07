/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter

/-!
# Tests for windowed truncated Markov–Fischer inverters

Tests correctness and size bounds of `windowedInverter`
and `markovFischer_inverter` on concrete parameters.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MarkovFischer

example : (windowedInverter 1 0 (1 + 1)).program.cost notCost = Nat.clog 2 (1 + 1) :=
  (markovFischer_inverter 1).1

example : (windowedInverter 2 0 (2 + 1)).program.cost notCost = Nat.clog 2 (2 + 1) :=
  (markovFischer_inverter 2).1

example : (windowedInverter 1 0 1).program.cost notCost = 0 :=
  (berkowitz_slice_inverter (n := 1) (t₁ := 0) (by omega)).1

end CslibFrontierTests.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter
