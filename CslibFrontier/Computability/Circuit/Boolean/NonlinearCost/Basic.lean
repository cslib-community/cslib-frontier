/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Signature
public import CslibFrontier.Foundations.Data.BitString.Affine

/-!
# Counting nonaffine operations

The weight `nonlinearCost` depends only on the truth table of an operation.
For fan-in at most two the nonaffine operations are exactly the conjunctions
with optional input and output negations. A circuit pays for each such gate
once, independently of its fan-out.
-/

public section

namespace Cslib.Circuits.Boolean

open BitString

universe u

variable {σ : Signature.{u}}

/-- Charge one for a nonaffine Boolean operation, and zero for an affine operation.
For fan-in at most two this is the number of AND-type gates, with XOR and negation free. -/
@[expose] def nonlinearCost (I : Interpretation σ Bool) (op : σ.Op) : ℕ :=
  if IsAffine (I op) then 0 else 1

/-- Exactly the affine operations have zero nonlinear cost. -/
@[simp] theorem nonlinearCost_eq_zero_iff (I : Interpretation σ Bool) (op : σ.Op) :
    nonlinearCost I op = 0 ↔ IsAffine (I op) := by
  simp [nonlinearCost]

end Cslib.Circuits.Boolean
