/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonNormalForm
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonClassification
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.AlternatingForms
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.SymplecticFrames
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.SloaneBerlekamp
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.BentDuality
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.MaioranaMcFarland
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.CoveringRadius

/-!
# Dickson Uniqueness, Sloane–Berlekamp `RM(2, n)`, Bent Classification, and `RM(1, n)` Radius

Umbrella module re-exporting the pure-algebraic, zero-`Real` theory of quadratic Boolean functions
(`RM(2, n)`), bent functions, and the covering radius of first-order binary Reed–Muller codes
`RM(1, n)`:

* `CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic`: core
  definitions (`boolAnfCoeff`, `boolAlgDeg`, `boolHammingWeight`, `boolWalshSum`, `IsAffineEquiv`,
  `IsBent`, `quadPolarForm`, `polarRadical`, `ValidDicksonTriple`, `dicksonNormalForm`) and
  ANF/Walsh/polar foundations.
* `CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonNormalForm`:
  affine invariance and canonical invariants (`dickson_invariants_and_weight`).
* `CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonClassification`:
  Dickson symplectic classification with complete uniqueness (`existsUnique_dicksonNormalForm`) and
  exact flat-on-support Walsh spectrum of `RM(2, n)` (`quadratic_boolWalshSum_spectrum`).
* `CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.AlternatingForms`:
  `RM(2, n)` cardinality (`card_boolAlgDeg_le_two`), alternating bilinear forms, and fiber counts.
* `CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.SymplecticFrames`:
  symplectic frame double counting and exact Sloane–Berlekamp divisibility
  (`sloaneBerlekamp_den_dvd_num`).
* `CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.SloaneBerlekamp`:
  Sloane–Berlekamp `RM(2, n)` weight enumerator (`sloaneBerlekampCount`,
  `card_rm2_weight_sloaneBerlekamp`, `card_rm2_weight_balanced`, `exists_quadratic_weight_iff`) and
  exact quadratic bent count (`card_quadratic_bent`).
* `CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.BentDuality`: bent
  existence parity (`exists_isBent_iff_even`), dual bent involution (`bentDual`,
  `isBent_bentDual_and_involutive`), Rothaus degree bound (`boolAlgDeg_le_of_isBent`), Hou
  dual-degree law (`mul_boolAlgDeg_bentDual_le`), and extreme-degree preservation
  (`boolAlgDeg_bentDual_extremes_iff`).
* `CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.MaioranaMcFarland`:
  Maiorana–McFarland bent family (`maioranaMcFarland`, `isBent_and_dual_maioranaMcFarland`,
  `maioranaMcFarland_injective`), degree attainment (`exists_isBent_boolAlgDeg_eq`), and strict
  separation from quadratic bent functions (`card_quadratic_bent_lt_card_isBent`).
* `CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.CoveringRadius`: exact
  `RM(1, n)` covering radii (`rm1Dist`, `rm1CoveringRadius`,
  `rm1CoveringRadius_even_and_iff_isBent`, `rm1CoveringRadius_odd_pincer`,
  `titsworth_fourth_moment`, `rm1CoveringRadius_one`, `rm1CoveringRadius_three`,
  `rm1CoveringRadius_five`, and their bundle `rm1CoveringRadius_one_three_five`).

## References

* L. E. Dickson, *Linear Groups: With an Exposition of the Galois Field Theory*, Teubner, 1901.
* N. J. A. Sloane and E. R. Berlekamp, *Weight enumerator for second-order Reed–Muller codes*,
  IEEE Trans. Inform. Theory 16 (1970), 745–751.
* O. S. Rothaus, *On "bent" functions*, J. Combin. Theory Ser. A 20 (1976), 300–305.
* R. L. McFarland, *A family of difference sets in non-cyclic groups*, J. Combin. Theory Ser. A 15
  (1973), 1–10.
* X.-D. Hou, *Cubic bent functions*, Discrete Math. 189 (1998), 149–161.
* E. R. Berlekamp and L. R. Welch, *Weight distributions of the cosets of the `(32, 6)`
  Reed–Muller code*, IEEE Trans. Inform. Theory 18 (1972), 203–207.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, Chapters 14–15.
-/

assert_not_exists Real
