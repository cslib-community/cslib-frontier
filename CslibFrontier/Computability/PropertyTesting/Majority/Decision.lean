/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PropertyTesting.Majority
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Binary arithmetic for the strict-majority tester

The decision after sampling in [Goldreich2007DraftR5, Exercise 10.9, p. 498] is computable
in time polynomial in the binary input length and binary sample count. For a fixed sample
budget, the count has bounded length. The input-addressing and fair-coin stages require
their own realization in the direct-access model of Definition 10.10.
-/

public section

namespace Cslib.BitString

open Turing.MultiTapeTM

attribute [local fun_prop] ComputableInPolyTime.binary_mul'

/-- For fixed probe budget and tolerance, the comparison on the binary length and number of
sampled ones has a uniform deterministic polynomial-time realization. -/
theorem computableInPolyTime_majoritySampleAccepts (k : ℕ) (δ : ℚ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (majoritySampleAccepts p.1 k δ p.2))
      (encProd encNat encNat) encBool := by
  unfold majoritySampleAccepts
  exact .binary_le' (by polytime) (by polytime)

end Cslib.BitString
