/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Foundations.BooleanAnalysis.MajorityApproximation

/-!
# Tests: functions of low degree over `F₂` do not approximate majority

Lemma 40 applies to a single bit, at lengths of either parity, and to constants at every positive
length.

Lengths are kept symbolic: at a concrete length the kernel may try to enumerate all inputs.
-/

namespace CslibFrontierTests.MajorityApproximation

open Cslib Cslib.BitString Finset

/-- A single bit differs from the majority of `n ≥ 16` bits, of either parity, on at least a
quarter of the inputs. -/
example {n : ℕ} (hn : 16 ≤ n) (i : Fin n) :
    2 ^ n ≤ 4 * #{x : BitString n | bitVal (ZMod 2) (x i) ≠ bitVal (ZMod 2) (majority n x)} :=
  two_pow_le_four_mul_card_ne_majority (d := 1) (by omega) (by simpa using hn)
    (bitVal_mem_lowDegree i)

/-- At every positive length a constant differs from majority on at least a quarter of the
inputs. -/
example {n : ℕ} (hn : n ≠ 0) (c : ZMod 2) :
    2 ^ n ≤ 4 * #{x : BitString n | c ≠ bitVal (ZMod 2) (majority n x)} :=
  two_pow_le_four_mul_card_ne_majority (d := 0) hn (by simp) (const_mem_lowDegree 0 c)

end CslibFrontierTests.MajorityApproximation
