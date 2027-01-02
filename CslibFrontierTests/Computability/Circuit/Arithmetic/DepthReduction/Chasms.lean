/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.GKKSDepthThree
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Subsystem boundary and non-vacuity tests for algebraic depth chasms

Permanent external-module (`module`, using only exported public interfaces) boundary and
non-vacuity witnesses spanning the Track A depth-reduction pipeline (`Balanced`,
`TavenasDepthFour`, `DepthFivePowering`, `SaxenaDuality`, `FieldDescent`, and `GKKSDepthThree`):

* Small-degree end-to-end compilation of `X 0 * X 1` over `ℚ` across Tavenas depth-4 (with
  `SPCircuit` and `SPFormula` bridges), GKKS depth-5 powering (with `PoweringCircuit` bridge),
  char-0 depth-3 chasm (with `DepthThreeCircuit.toSPCircuit`), and GKKS §5.2 converse.
* Degenerate boundary checks (`b = 0` depth-5 base compilation, `d = 0` homogeneous ABP
  compilation, and `D = 0` field descent) plus concrete `d = 2` determinant chasm non-vacuity.
* Concrete `ℚ(√2) → ℚ` quadratic field-descent witness (`X 0 ^ 2 - 2 * X 1 ^ 2` descending from
  `topFanIn = 1` over `ℚ(√2)` to exact `topFanIn = 3`, `fanIn ≤ 2`, `totalSize ≤ 9` over `ℚ`).
-/

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.DepthReduction.Chasms

open Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.ABP
open Cslib.Circuits.Arithmetic.DepthReduction
open MvPolynomial

/-- Small-degree end-to-end compilation witness over `ℚ`: `X 0 * X 1` compiles through Tavenas
depth-4 (preserving homogeneity and `SPCircuit`/`SPFormula` bridges), GKKS depth-5 powering
(`PoweringCircuit` of `prodDepth ≤ 2`), GKKS depth-3 (`SPCircuit` of `productDepth ≤ 1`), and back
to depth-5 powering via the §5.2 converse. -/
example :
    ∃ (D4 : HomogDepthFourCircuit ℚ 2) (C5 : DepthFivePoweringCircuit ℚ 2)
      (D3 : DepthThreeCircuit ℚ (Fin 2)) (C5' : DepthFivePoweringCircuit ℚ 2),
      D4.polynomial = X 0 * X 1 ∧ D4.IsHomogeneous 2 ∧
      D4.toSPCircuit.productDepth ≤ 2 ∧ D4.toSPFormula.HasBottomProdFanInLe D4.bottomDeg ∧
      C5.polynomial = X 0 * X 1 ∧ C5.toPoweringCircuit.prodDepth ≤ 2 ∧
      D3.polynomial = X 0 * X 1 ∧ D3.toSPCircuit.productDepth ≤ 1 ∧
      C5'.polynomial = X 0 * X 1 ∧ C5'.outerDeg ≤ 2 ∧ C5'.innerDeg ≤ 2 := by
  let c : Circuit (arithSignature ℚ) 2 1 := Circuit.oneGate ArithOp.mul fun i : Fin 2 => i
  have hc : c.polynomial 0 = (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
    simp [c, Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith]
  have hhom : (c.polynomial 0).IsHomogeneous 2 :=
    hc ▸ (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)
  have hdeg : (c.polynomial 0).totalDegree ≤ 2 := hhom.totalDegree_le
  obtain ⟨D4, hD4p, hD4h, -, -, -⟩ := exists_homogDepthFourCircuit_of_circuit c (by omega) hdeg
  obtain ⟨C5, hC5p, -, -, -, -, -, -⟩ :=
    exists_depthFivePoweringCircuit_of_homogDepthFour D4 le_rfl le_rfl
  obtain ⟨D3, hD3p, -, hD3pd, -⟩ := exists_depthThreeCircuit_of_circuit c (by omega) hdeg
  obtain ⟨C5', hC5'p, hC5'o, hC5'i, -⟩ :=
    exists_depthFivePoweringCircuit_of_depthThree_rpow (d := 2) D3 (hD3p ▸ hdeg)
  exact ⟨D4, C5, D3, C5', hD4p.trans hc, hD4h hhom, D4.productDepth_toSPCircuit_le,
    D4.hasBottomProdFanInLe_toSPFormula, hC5p.trans (hD4p.trans hc),
    C5.prodDepth_toPoweringCircuit_le, hD3p.trans hc, hD3pd,
    hC5'p.trans (hD3p.trans hc), hC5'o, hC5'i⟩

/-- Boundary witnesses: `b = 0` depth-5 base compilation, `d = 0` homogeneous ABP compilation,
`D = 0` field descent, and `d = 2` determinant chasm non-vacuity over `ℚ`. -/
example :
    (∃ C3 : DepthThreeCircuit ℚ (Fin 1),
      C3.polynomial = MvPolynomial.C 5 ∧ C3.topFanIn ≤ 1 ∧ C3.totalSize ≤ 2) ∧
    (∃ D : DepthThreeCircuit ℚ (Fin 1),
      D.polynomial = (1 : MvPolynomial (Fin 1) ℚ) ∧ (D.totalSize : ℝ) ≤ 1) ∧
    (∃ C0 : DepthThreeCircuit ℚ (Fin 0),
      C0.polynomial = MvPolynomial.C 2 ∧ C0.topFanIn = 2 ∧ ∀ T ∈ C0.terms, T.fanIn ≤ 0) ∧
    (∃ (D4 : HomogDepthFourCircuit ℚ 4) (D3 : DepthThreeCircuit ℚ (Fin 4)),
      D4.polynomial = (genericMatrix ℚ 2).det ∧ D4.IsHomogeneous 2 ∧
      D3.polynomial = (detFamily ℚ).poly 2 ∧ D3.toSPCircuit.productDepth ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let C5 : DepthFivePoweringCircuit ℚ 1 :=
      ⟨1, fun _ => 0, fun _ _ => 1, fun _ => 0, 1, fun _ => [(1, 0)], fun _ => 0, fun _ => 5⟩
    obtain ⟨C3, hpoly, htop, _, htot⟩ := exists_depthThreeCircuit_of_depthFive_base (a := 0)
      (b := 0) C5 (fun _ _ h => Or.inl
        (by simpa [C5] using congrArg Prod.fst (by simpa [C5] using h)))
      ⟨fun _ => rfl, fun _ => rfl⟩
    exact ⟨C3, by simpa [C5, DepthFivePoweringCircuit.polynomial,
        DepthFivePoweringCircuit.outerPowPoly] using hpoly,
      by simpa [C5, DepthFivePoweringCircuit.innerFanIn] using htop,
      by simpa [C5, DepthFivePoweringCircuit.innerFanIn] using htot⟩
  · let P : MatrixABP ℚ 1 0 := ⟨fun e => absurd (Fin.eq_zero e.col ▸ e.lt) (Fin.not_lt_zero _)⟩
    have hP : P.poly = 1 := by simp [MatrixABP.poly]
    obtain ⟨D, hDp, hDsz⟩ := exists_depthThreeCircuit_of_homogMatrixABP (d := 0) P
      (fun e => absurd (Fin.eq_zero e.col ▸ e.lt) (Fin.not_lt_zero _))
      (by simpa [hP] using MvPolynomial.isHomogeneous_one (Fin 1) ℚ)
    exact ⟨D, hDp.trans hP, by simpa using hDsz⟩
  · let C : DepthThreeCircuit ℚ (Fin 0) :=
      ⟨[⟨0, ⟨Fin.elim0, Fin.elim0⟩⟩, ⟨0, ⟨Fin.elim0, Fin.elim0⟩⟩]⟩
    have hf : MvPolynomial.map (algebraMap ℚ ℚ) (MvPolynomial.C 2 : MvPolynomial (Fin 0) ℚ) =
        C.polynomial := by
      simp [C, DepthThreeCircuit.polynomial, DepthThreeTerm.polynomial,
        Cslib.Circuits.DepthThree.Term.polynomial]
      norm_num
      rfl
    obtain ⟨C0, hpoly, htop, hfan, _⟩ := exists_depthThreeCircuit_descent (K := ℚ) (L := ℚ)
      (D := 0) C (MvPolynomial.C 2) hf
      (fun T hT => by rcases List.mem_cons.mp hT with rfl | hT <;> simp_all)
    exact ⟨C0, hpoly, by simpa [C, DepthThreeCircuit.topFanIn] using htop, hfan⟩
  · obtain ⟨⟨_, _, hdet4⟩, _⟩ := det_depthFour_tight ℚ
    obtain ⟨D4, hD4p, hD4h, -, -, -⟩ := hdet4 2 (by omega)
    obtain ⟨_, _, hdet3⟩ := exists_depthThreeCircuit_det ℚ
    obtain ⟨D3, hD3p, -, hD3pd, -⟩ := hdet3 2 (by omega)
    exact ⟨D4, D3, hD4p, hD4h, hD3p, hD3pd⟩

/-- Concrete `ℚ(√2) → ℚ` quadratic field-descent witness: `X 0 ^ 2 - 2 * X 1 ^ 2` factors as
`(X 0 + √2 * X 1) * (X 0 - √2 * X 1)` (`topFanIn = 1`, `fanIn = 2`) over `AdjoinRoot (X ^ 2 - 2)`
and descends via `exists_depthThreeCircuit_descent` to exact `topFanIn = 3`, `fanIn ≤ 2`, and
`totalSize ≤ 9` over `ℚ`. -/
example :
    ∃ C' : DepthThreeCircuit ℚ (Fin 2),
      C'.polynomial = (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 - MvPolynomial.C 2 * X 1 ^ 2 ∧
      C'.topFanIn = 3 ∧ (∀ T ∈ C'.terms, T.fanIn ≤ 2) ∧ C'.totalSize ≤ 9 := by
  let qZ : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C 2
  have hqZ_monic : qZ.Monic := Polynomial.monic_X_pow_sub_C 2 (by omega)
  have hqZ_deg : qZ.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (2 : ℤ)
  have hqZ_degree : qZ.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hqZ_monic.ne_zero, hqZ_deg]
    rfl
  have hqZ_irr : Irreducible qZ := by
    apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    · exact (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
    · rw [hqZ_monic.leadingCoeff]
      exact Ideal.IsPrime.ne_top ((Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two) ∘
        fun h => Ideal.eq_top_of_isUnit_mem _ h isUnit_one
    · intro k hk
      rw [hqZ_degree] at hk
      have hk2 : k < 2 := WithBot.coe_lt_coe.mp hk
      interval_cases k <;> simp [qZ, Polynomial.coeff_X_pow]
    · rw [hqZ_degree]
      decide
    · simp only [qZ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
        OfNat.zero_ne_ofNat, ↓reduceIte, zero_sub, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      omega
    · exact hqZ_monic.isPrimitive
  let q : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hq_map : qZ.map (algebraMap ℤ ℚ) = q := by
    simp [qZ, q, map_ofNat]
  have hq_irr : Irreducible q :=
    hq_map ▸ (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hqZ_monic.isPrimitive).mp hqZ_irr
  have hq_deg : q.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (2 : ℚ)
  have hq_ne : q ≠ 0 := fun h => by simpa [hq_deg] using congrArg Polynomial.natDegree h
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let L := AdjoinRoot q
  let θ : L := AdjoinRoot.root q
  have hθsq : θ ^ 2 = algebraMap ℚ L 2 := by
    have h0 : Polynomial.aeval θ q = 0 := AdjoinRoot.aeval_eq q ▸ AdjoinRoot.mk_self
    simpa [q, sub_eq_zero] using h0
  let pb : PowerBasis ℚ L := AdjoinRoot.powerBasis hq_ne
  have : FiniteDimensional ℚ L := pb.finite
  have hrank : Module.finrank ℚ L = 2 := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, hq_deg]
  let C : DepthThreeCircuit L (Fin 2) :=
    ⟨[⟨2, ⟨fun j v => if v = 0 then 1 else if j = 0 then θ else -θ, fun _ => 0⟩⟩]⟩
  have hf : MvPolynomial.map (algebraMap ℚ L)
      ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 - MvPolynomial.C 2 * X 1 ^ 2) = C.polynomial := by
    simp only [C, DepthThreeCircuit.polynomial, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial,
      Fin.prod_univ_two, Fin.sum_univ_two, smul_eq_C_mul, map_sub, map_pow, map_mul,
      MvPolynomial.map_C, MvPolynomial.map_X, map_zero, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, map_one, map_neg, one_mul]
    have hsq : MvPolynomial.C (σ := Fin 2) θ * MvPolynomial.C θ =
        MvPolynomial.C (algebraMap ℚ L 2) := by rw [← map_mul, ← sq, hθsq]
    linear_combination X (1 : Fin 2) ^ 2 * hsq
  obtain ⟨C', hpoly, htop, hfan, htot⟩ := exists_depthThreeCircuit_descent (K := ℚ) (L := L)
    (D := 2) C _ hf (fun T' hT' => by simp_all [C])
  exact ⟨C', hpoly, by simpa [C, DepthThreeCircuit.topFanIn, hrank] using htop, hfan,
    by simpa [C, DepthThreeCircuit.topFanIn, hrank] using htot⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.DepthReduction.Chasms
