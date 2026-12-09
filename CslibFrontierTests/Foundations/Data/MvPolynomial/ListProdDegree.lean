/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.MvPolynomial.ListProdDegree

/-!
# Tests for ListProdDegree
-/

public section

namespace MvPolynomial

theorem test_listProd_degree :
    let L : List (MvPolynomial ℕ ℤ) := [X 1, X 2]
    L.prod ≠ 0 → L.prod.totalDegree = (L.map MvPolynomial.totalDegree).sum := by
  intro L hne
  exact totalDegree_listProd_of_ne_zero L hne

end MvPolynomial
