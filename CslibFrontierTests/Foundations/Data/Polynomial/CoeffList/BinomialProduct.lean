/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.Data.Polynomial.CoeffList.BinomialProduct

/-! Check the signed coefficients on either side of the cutoff for `X² - 1`. -/

open Polynomial.CoeffList

example : binomialProductTrunc 1 [(2, 0)] = [-1, 0] ∧
    binomialProductTrunc 2 [(2, 0)] = [-1, 0, 1] := by decide
