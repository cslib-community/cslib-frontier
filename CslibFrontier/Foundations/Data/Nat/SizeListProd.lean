/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Data.Nat.Size
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Binary length of the product of a list

Iterating `Nat.size_mul_le`, the binary length of the product of a list of natural numbers is at
most the sum of the binary lengths of its entries, plus one for the empty product.

## Main results

* `Cslib.ForMathlib.Nat.size_list_prod_le`: `l.prod.size ≤ (l.map Nat.size).sum + 1`.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- The binary length of the product of a list is at most the sum of the binary lengths of its
entries, plus one for the empty product. -/
theorem size_list_prod_le (l : List ℕ) : l.prod.size ≤ (l.map Nat.size).sum + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have := _root_.Nat.size_mul_le a l.prod
    omega

end Cslib.ForMathlib.Nat
