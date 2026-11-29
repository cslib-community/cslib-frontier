/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
import CslibFrontier.Computability.Circuit.Arithmetic.VNPFormula.Comb
import CslibFrontier.Computability.Circuit.Arithmetic.VNPFormula.Slice

open Cslib.Circuits Cslib.Circuits.Arithmetic

/-! Ordinary-import degree-two client connecting `progHomog_eq_bilinear` and
`sum_sliceCfg_eq_homog`. -/

/-- For any arithmetic program `p` and wire `w`, applying `sum_sliceCfg_eq_homog` to the bilinear
recurrence `progHomog_eq_bilinear` over the two-leaf interval `[0, 1]` recovers the degree-2
homogeneous component `progHomog p w 2`. -/
example {K : Type*} [CommRing K] {N s : ℕ}
    (p : Program (arithSignature K) N s) (w : Wire N s) :
    letI : Nonempty (Wire N s) := ⟨w⟩
    (∑ c : SliceCfg (Wire N s) 0 1,
      if c.inBounds then
        algebraMap K (MvPolynomial (Fin N) K) (intervalRootInd c.l c.r c.Wint c.Wleaf 0 1 w *
          ∏ m ∈ Finset.Ico 0 1, intervalNodeWeight (progBeta p) c.l c.r c.Wint c.Wleaf m) *
        ∏ i ∈ Finset.Icc 0 1, progHomog p (c.Wleaf i) 1
      else 0) = progHomog p w 2 := by
  let : Nonempty (Wire N s) := ⟨w⟩
  exact sum_sliceCfg_eq_homog (K := K) (P := MvPolynomial (Fin N) K)
    (progHomog p) (progBeta p)
    (fun w' {d} hd => by
      simpa only [MvPolynomial.algebraMap_eq] using progHomog_eq_bilinear p w' hd)
    1 0 1 rfl (by omega) w
