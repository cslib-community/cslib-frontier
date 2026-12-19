/-
Copyright (c) 2026 PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich, Terence Tao, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.PerronFormula.Rectangle
public import CslibFrontier.Foundations.Analysis.Complex.PerronFormula.RectangleResidues
public import CslibFrontier.Foundations.Analysis.Complex.PerronFormula.PerronFormula

/-!
# Cauchy rectangle residues and Perron's vertical integral formula

Umbrella module re-exporting:

* `CslibFrontier.Foundations.Analysis.Complex.PerronFormula.Rectangle`: rectangle border and
  interior-neighborhood lemmas extending Mathlib's `Complex.Rectangle`.
* `CslibFrontier.Foundations.Analysis.Complex.PerronFormula.RectangleResidues`: Cauchy-Goursat
  rectangle vanishing, Cauchy's simple-pole residue theorem on rectangles (single pole and
  meromorphic functions with finitely many simple poles), and vertical contour shifts.
* `CslibFrontier.Foundations.Analysis.Complex.PerronFormula.PerronFormula`: Perron's vertical
  contour formulas for the smoothed kernel `x ^ s / (s * (s + 1))` (`Perron.formulaLeOne` and
  `Perron.formulaGtOne`).

## References

* [Perron1908], §4–§5 (pp. 114–131).
* Adapted from `PrimeNumberTheoremAnd` (commit
  `471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0).
-/
