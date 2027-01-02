/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.KaehlerForms.Basic
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.Logarithmic
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.LogPoles
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.PoincareResidue
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Tactic.FinCases

/-!
# Composite Lexicographic Valuations, DVR Chains, and Iterated Poincaré Residues

This module develops `ℤ^d`-valued lexicographic valuations on field extensions `K / F`
(O. Zariski and P. Samuel, *Commutative Algebra*, Vol. II, Chapter VI, Section 10), composite
valuations built from a discrete valuation ring and a valuation on its residue field, iterated
chains of discrete valuation rings (`DVRStep` and `DVRChain`), and iterated multivariate Poincaré
residues along a `DVRChain` [Deligne1970, Chapter II, Section 3; StacksProject, Tag 0FMW].

## Main definitions

* `Cslib.ForMathlib.KaehlerForms.LexValuation`: named-field structure for a `ℤ^d`-valued
  lexicographic valuation on a field extension `K / F` trivial on `Fˣ` (totalized to `0` at `0`).
* `Cslib.ForMathlib.KaehlerForms.LexValuation.valMatrix`: the `d × d` integer valuation matrix
  whose `j`-th column is `ofLex (ν.val (f j))`.
* `Cslib.ForMathlib.KaehlerForms.LexValuation.trivial`, `LexValuation.ofDVR`,
  `LexValuation.comp`: base `0`-dimensional and `1`-dimensional DVR valuations and composite
  valuation `ν_R ∘_u ν'` from a DVR uniformizer `u` and residue valuation `ν'`.
* `Cslib.ForMathlib.KaehlerForms.LexValuation.lowerUnipotentGL`: explicit lower-triangular
  unipotent `GL_{d+1}(ℤ)` matrix expressing uniformizer change on `LexValuation.comp`.
* `Cslib.ForMathlib.KaehlerForms.DVRStep`, `Cslib.ForMathlib.KaehlerForms.DVRChain`: single DVR
  steps and length-`d` iterated chains of DVRs with `HasLogPoleBasis`.
* `Cslib.ForMathlib.KaehlerForms.DVRChain.lexValuation`,
  `Cslib.ForMathlib.KaehlerForms.DVRChain.iteratedLogDiffForms`,
  `Cslib.ForMathlib.KaehlerForms.DVRChain.iteratedPoincareResidue`: composite `LexValuation`,
  iterated logarithmic-pole `F`-submodule, and iterated Poincaré residue map along a `DVRChain`.

## Main results

* `LexValuation.val_add_eq_left_of_lt`, `LexValuation.val_add_eq_min_of_ne`,
  `LexValuation.sum_ne_zero_and_val_eq_of_unique_min`: strict ultrametric equality.
* `LexValuation.algebraicIndependent_of_linearIndependent_val`,
  `LexValuation.algebraicIndependent_of_linearIndependent_rat_val`,
  `LexValuation.algebraicIndependent_of_det_valMatrix_ne_zero`: characteristic-free
  valuation-to-algebraic-independence criterion.
* `LexValuation.comp_uniformizer_change`,
  `LexValuation.lowerUnipotentGL_strictMono_lex`,
  `LexValuation.det_valMatrix_comp_eq_of_irreducible`: uniformizer change acts by a
  lexicographic-order-preserving lower-triangular unimodular `GL_{d+1}(ℤ)` automorphism.
* `DVRChain.dlogWedge_mem_iteratedLogDiffForms`,
  `DVRChain.iteratedPoincareResidue_dlogWedge_eq_det`,
  `DVRChain.iteratedPoincareResidue_dlogWedge_matrix_zpow`,
  `DVRChain.iteratedPoincareResidue_dlogWedge_of_lowerTriangular`,
  `DVRChain.algebraicIndependent_of_iteratedPoincareResidue_dlogWedge_ne_zero`: iterated
  logarithmic residue determinant identity and unimodular / sequential unit-reduction corollaries.

## References

* O. Zariski and P. Samuel, *Commutative Algebra*, Vol. II, D. Van Nostrand (1960);
  reprinted Springer GTM 29 (1975), Chapter VI, Section 10 (composite valuations).
* [P. Deligne, *Equations Différentielles à Points Singuliers Réguliers*, LNM 163,
  Chapter II, Section 3.7][Deligne1970]
* [The Stacks project authors, *The Stacks project*, Section 50.15
  (Tags 0FMU, 0FMV, 0FMW)][StacksProject]
* [Z. Guo, *Deterministic Depth-4 Polynomial Identity Testing I: Logarithmic Differentials and
  Residues*, ECCC TR26-377 (unrefereed motivating preprint)][Guo2026DepthFourPIT]
* Direct in-repo Kähler-form imports by Samuel Schlesinger:
  `CslibFrontier/Foundations/RingTheory/KaehlerForms/Basic.lean`,
  `CslibFrontier/Foundations/RingTheory/KaehlerForms/Logarithmic.lean`,
  `CslibFrontier/Foundations/RingTheory/KaehlerForms/LogPoles.lean`, and
  `CslibFrontier/Foundations/RingTheory/KaehlerForms/PoincareResidue.lean`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Cslib.ForMathlib.KaehlerForms

/-! ### `ℤ^d`-valued lexicographic valuations and strict ultrametric equality -/

/-- A `ℤ^d`-valued lexicographic valuation on a field extension `K / F` trivial on `Fˣ`
(Zariski-Samuel, *Commutative Algebra*, Vol. II, Chapter VI, Section 10). The underlying map
`val : K → Lex (Fin d → ℤ)` is totalized to `0` at `0 : K`. -/
structure LexValuation (F K : Type*) [CommRing F] [Field K] [Algebra F K] (d : ℕ) where
  /-- Valuation map `K → Lex (Fin d → ℤ)`, totalized to `0` at `0 : K`. -/
  val : K → Lex (Fin d → ℤ)
  /-- Totalization at `0`. -/
  val_zero : val 0 = 0
  /-- Multiplicativity on nonzero elements: `ν(x * y) = ν(x) + ν(y)`. -/
  val_mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → val (x * y) = val x + val y
  /-- Non-Archimedean ultrametric inequality for nonzero sums. -/
  val_add_ge_min : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (val x) (val y) ≤ val (x + y)
  /-- Triviality on nonzero scalars from the base ring `F`. -/
  val_algebraMap : ∀ {c : F}, algebraMap F K c ≠ 0 → val (algebraMap F K c) = 0

namespace LexValuation

attribute [simp, scoped grind =] LexValuation.val_zero

section BasicLaws

variable {F K : Type*} [CommRing F] [Field K] [Algebra F K] {d : ℕ} (ν : LexValuation F K d)

/-- `ν.val 1 = 0`. -/
@[simp, scoped grind =]
theorem val_one : ν.val 1 = 0 := by
  have h1 : algebraMap F K 1 ≠ 0 := by simp
  simpa using ν.val_algebraMap h1

/-- `ν.val (-x) = ν.val x` unconditionally. -/
@[simp, scoped grind =]
theorem val_neg (x : K) : ν.val (-x) = ν.val x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hm1 : algebraMap F K (-1) ≠ 0 := by simp
    have hneg1 : ν.val (-1) = 0 := by simpa using ν.val_algebraMap hm1
    rw [neg_eq_neg_one_mul, ν.val_mul (by simp) hx, hneg1, zero_add]

/-- `ν.val (x⁻¹) = -ν.val x` unconditionally (including at `0`). -/
@[simp, scoped grind =]
theorem val_inv (x : K) : ν.val x⁻¹ = -ν.val x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have h := ν.val_mul hx (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx, ν.val_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm

/-- `ν.val (x / y) = ν.val x - ν.val y` for nonzero `x` and `y`. -/
theorem val_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ν.val (x / y) = ν.val x - ν.val y := by
  rw [div_eq_mul_inv, ν.val_mul hx (inv_ne_zero hy), ν.val_inv, sub_eq_add_neg]

/-- `ν.val (x ^ n) = n • ν.val x` unconditionally for every `n : ℕ`. -/
@[simp, scoped grind =]
theorem val_pow (x : K) (n : ℕ) : ν.val (x ^ n) = n • ν.val x := by
  by_cases hx : x = 0
  · subst hx
    cases n <;> simp
  · induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ν.val_mul (pow_ne_zero k hx) hx, ih, succ_nsmul]

/-- `ν.val (x ^ k) = k • ν.val x` unconditionally for every `k : ℤ`. -/
@[simp, scoped grind =]
theorem val_zpow (x : K) (k : ℤ) : ν.val (x ^ k) = k • ν.val x := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ν.val_pow, natCast_zsmul]
  | negSucc n =>
    rw [zpow_negSucc, ν.val_inv, ν.val_pow, negSucc_zsmul]

/-- `ν.val` turns finite products of nonzero elements into finite sums. -/
theorem val_prod {ι : Type*} {s : Finset ι} {f : ι → K} (hf : ∀ i ∈ s, f i ≠ 0) :
    ν.val (∏ i ∈ s, f i) = ∑ i ∈ s, ν.val (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, ν.val_mul ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0,
      Finset.sum_insert ha]

/-- **Strict ultrametric equality (left minimum):** if `x ≠ 0` and `ν.val x < ν.val y`,
then `x + y ≠ 0` and `ν.val (x + y) = ν.val x`. -/
theorem val_add_eq_left_of_lt {x y : K} (hx : x ≠ 0) (hlt : ν.val x < ν.val y) :
    x + y ≠ 0 ∧ ν.val (x + y) = ν.val x := by
  by_cases hy : y = 0
  · subst hy
    simpa using hx
  · have hne : x + y ≠ 0 := by
      intro h0
      have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
      rw [hyx, ν.val_neg] at hlt
      exact lt_irrefl _ hlt
    refine ⟨hne, le_antisymm ?_ ?_⟩
    · by_contra hgt
      push Not at hgt
      have hmin : min (ν.val (x + y)) (ν.val (-y)) ≤ ν.val ((x + y) + (-y)) :=
        ν.val_add_ge_min hne (neg_ne_zero.mpr hy) (by simpa using hx)
      rw [add_neg_cancel_right, ν.val_neg] at hmin
      exact not_lt_of_ge hmin (lt_min hgt hlt)
    · simpa [min_eq_left hlt.le] using ν.val_add_ge_min hx hy hne

/-- **Strict ultrametric equality (right minimum):** if `y ≠ 0` and `ν.val y < ν.val x`,
then `x + y ≠ 0` and `ν.val (x + y) = ν.val y`. -/
theorem val_add_eq_right_of_lt {x y : K} (hy : y ≠ 0) (hlt : ν.val y < ν.val x) :
    x + y ≠ 0 ∧ ν.val (x + y) = ν.val y := by
  simpa [add_comm] using ν.val_add_eq_left_of_lt hy hlt

/-- **Strict ultrametric equality:** if `x ≠ 0`, `y ≠ 0`, and `ν.val x ≠ ν.val y`, then `x + y ≠ 0`
and `ν.val (x + y) = min (ν.val x) (ν.val y)`. -/
theorem val_add_eq_min_of_ne {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hne : ν.val x ≠ ν.val y) :
    x + y ≠ 0 ∧ ν.val (x + y) = min (ν.val x) (ν.val y) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa [min_eq_left hlt.le] using ν.val_add_eq_left_of_lt hx hlt
  · simpa [min_eq_right hgt.le] using ν.val_add_eq_right_of_lt hy hgt

private theorem sum_eq_zero_or_lt_val {ι : Type*} (s : Finset ι) (g : ι → K)
    (v : Lex (Fin d → ℤ)) (h : ∀ i ∈ s, g i = 0 ∨ v < ν.val (g i)) :
    ∑ i ∈ s, g i = 0 ∨ v < ν.val (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => exact Or.inl Finset.sum_empty
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rcases ha' with ha0 | halt
    · rw [ha0, zero_add]
      exact hs'
    · rcases hs' with hs0 | hslt
      · rw [hs0, add_zero]
        exact Or.inr halt
      · by_cases hsum0 : g a + ∑ i ∈ s, g i = 0
        · exact Or.inl hsum0
        · by_cases hga0 : g a = 0
          · rw [hga0, zero_add]
            exact Or.inr hslt
          · by_cases hgs0 : ∑ i ∈ s, g i = 0
            · rw [hgs0, add_zero]
              exact Or.inr halt
            · exact Or.inr (lt_of_lt_of_le (lt_min halt hslt) (ν.val_add_ge_min hga0 hgs0 hsum0))

/-- **Finite-sum strict ultrametric principle:** if a unique term `g i₀ ≠ 0` in `s` strictly
minimizes `ν.val`, then the sum `∑ i ∈ s, g i` is nonzero and has valuation `ν.val (g i₀)`. -/
theorem sum_ne_zero_and_val_eq_of_unique_min {ι : Type*} (s : Finset ι)
    (g : ι → K) {i₀ : ι} (hi₀ : i₀ ∈ s) (hg₀ : g i₀ ≠ 0)
    (hmin : ∀ i ∈ s, i ≠ i₀ → g i = 0 ∨ ν.val (g i₀) < ν.val (g i)) :
    ∑ i ∈ s, g i ≠ 0 ∧ ν.val (∑ i ∈ s, g i) = ν.val (g i₀) := by
  classical
  have hsplit : ∑ i ∈ s, g i = g i₀ + ∑ i ∈ s.erase i₀, g i := (Finset.add_sum_erase s g hi₀).symm
  rw [hsplit]
  rcases ν.sum_eq_zero_or_lt_val (s.erase i₀) g (ν.val (g i₀))
      (fun i hi => hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)) with
    hrest0 | hrestlt
  · rw [hrest0, add_zero]
    exact ⟨hg₀, rfl⟩
  · exact ν.val_add_eq_left_of_lt hg₀ hrestlt

/-- The `d × d` integer valuation matrix associated to `ν : LexValuation F K d` and `f : Fin d → K`,
with column `j` equal to `ofLex (ν.val (f j))`. -/
def valMatrix (f : Fin d → K) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ofLex (ν.val (f j)) i

/-- Entry formula `(ν.valMatrix f) i j = ν.val (f j) i`. -/
@[simp, scoped grind =]
theorem valMatrix_apply (f : Fin d → K) (i j : Fin d) :
    ν.valMatrix f i j = ν.val (f j) i := by
  rw [valMatrix, Matrix.of_apply]
  rfl

/-- Multiplicative integer-matrix transformations on a tuple of nonzero elements act on
`ν.valMatrix` by right matrix multiplication. -/
theorem valMatrix_matrix_zpow {f : Fin d → K} (hf : ∀ i, f i ≠ 0)
    (M : Matrix (Fin d) (Fin d) ℤ) :
    ν.valMatrix (fun j => ∏ i : Fin d, (f i) ^ M i j) = ν.valMatrix f * M := by
  ext r j
  rw [valMatrix_apply, Matrix.mul_apply,
    ν.val_prod fun i _ => zpow_ne_zero (M i j) (hf i)]
  have hsum : (∑ i : Fin d, ν.val ((f i) ^ M i j)) r =
      ∑ i : Fin d, ν.val ((f i) ^ M i j) r := by
    change (∑ i : Fin d, ofLex (ν.val ((f i) ^ M i j))) r = _
    rw [Finset.sum_apply]
    rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ν.val_zpow, valMatrix_apply, mul_comm]
  rfl

end BasicLaws

/-! ### Valuation-to-algebraic-independence criterion -/

section AlgebraicIndependence

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {d : ℕ} (ν : LexValuation F K d)

/-- **Valuation-to-algebraic-independence criterion (integer form):** in arbitrary characteristic,
if the valuation vectors `fun i => ofLex (ν.val (f i))` are `ℤ`-linearly independent, then
`f : ι → K` is algebraically independent over `F`. -/
theorem algebraicIndependent_of_linearIndependent_val {ι : Type*} {f : ι → K}
    (hli : LinearIndependent ℤ (fun i => ofLex (ν.val (f i)))) :
    AlgebraicIndependent F f := by
  classical
  have hf0 : ∀ i : ι, f i ≠ 0 := fun i hfi =>
    hli.ne_zero i (by simp [hfi])
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  let term : (ι →₀ ℕ) → K := fun e =>
    algebraMap F K (P.coeff e) * ∏ i ∈ e.support, (f i) ^ (e i)
  have hterm_ne : ∀ e ∈ P.support, term e ≠ 0 := fun e he =>
    mul_ne_zero ((map_ne_zero_iff _ (algebraMap F K).injective).mpr
      (MvPolynomial.mem_support_iff.mp he))
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf0 i))
  have hterm_val : ∀ e ∈ P.support,
      ofLex (ν.val (term e)) = e.sum fun i n => (n : ℤ) • ofLex (ν.val (f i)) := fun e he => by
    have hcoeff : algebraMap F K (P.coeff e) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F K).injective).mpr (MvPolynomial.mem_support_iff.mp he)
    have hprod : ∏ i ∈ e.support, (f i) ^ (e i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf0 i)
    have hval := ν.val_mul hcoeff hprod
    rw [ν.val_algebraMap hcoeff, zero_add,
      ν.val_prod fun i _ => pow_ne_zero _ (hf0 i)] at hval
    change ofLex (ν.val (term e)) = _
    rw [hval]
    ext r
    change (∑ i ∈ e.support, ofLex (ν.val ((f i) ^ e i))) r =
      (∑ i ∈ e.support, (e i : ℤ) • ofLex (ν.val (f i))) r
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ν.val_pow]
    rfl
  have hinj : ∀ e₁ ∈ P.support, ∀ e₂ ∈ P.support, ν.val (term e₁) = ν.val (term e₂) → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    have hsub : (e₁.mapRange (Int.ofNat) rfl - e₂.mapRange (Int.ofNat) rfl).sum
        (fun i k => k • ofLex (ν.val (f i))) = 0 := by
      rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _), sub_eq_zero,
        Finsupp.sum_mapRange_index (fun i => zero_smul ℤ (ofLex (ν.val (f i)))),
        Finsupp.sum_mapRange_index (fun i => zero_smul ℤ (ofLex (ν.val (f i))))]
      exact (hterm_val e₁ he₁).symm.trans ((congrArg ofLex heq).trans (hterm_val e₂ he₂))
    have h0 := (linearIndependent_iff.mp hli) _ hsub
    ext i
    have hi := congrArg (fun g => g i) h0
    simp only [sub_apply, Finsupp.mapRange_apply, zero_apply, sub_eq_zero,
      Int.ofNat_eq_natCast, Nat.cast_inj] at hi
    exact hi
  obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image P.support (fun e => ν.val (term e))
    (MvPolynomial.support_nonempty.mpr hP0)
  have haeval : MvPolynomial.aeval f P = ∑ e ∈ P.support, term e := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  have hsum_ne := (ν.sum_ne_zero_and_val_eq_of_unique_min P.support term he₀ (hterm_ne e₀ he₀)
    fun e he hne => Or.inr (lt_of_le_of_ne (hmin e he) fun heq =>
      hne (hinj e₀ he₀ e he heq).symm)).1
  exact hsum_ne (haeval ▸ hP)

/-- **Valuation-to-algebraic-independence criterion (rational form):** `ℚ`-linear independence of
the valuation vectors implies algebraic independence over `F`. -/
theorem algebraicIndependent_of_linearIndependent_rat_val {ι : Type*} {f : ι → K}
    (hli : LinearIndependent ℚ (fun i => fun j : Fin d => (ofLex (ν.val (f i)) j : ℚ))) :
    AlgebraicIndependent F f := by
  refine ν.algebraicIndependent_of_linearIndependent_val (linearIndependent_iff'.mpr ?_)
  intro s c hc i hi
  have hq : ∑ k ∈ s, (c k : ℚ) • (fun j : Fin d => (ofLex (ν.val (f k)) j : ℚ)) = 0 := by
    ext j
    have hj := congrArg (fun g : Fin d → ℤ => (g j : ℚ)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Int.cast_sum,
      Int.cast_zero, smul_eq_mul] at hj ⊢
    simpa [Int.cast_mul] using hj
  exact Int.cast_eq_zero.mp (linearIndependent_iff'.mp hli s (fun k => (c k : ℚ)) hq i hi)

/-- **Determinant valuation criterion:** if `(ν.valMatrix f).det ≠ 0`, then `f : Fin d → K` is
algebraically independent over `F`. -/
theorem algebraicIndependent_of_det_valMatrix_ne_zero {f : Fin d → K}
    (hdet : (ν.valMatrix f).det ≠ 0) :
    AlgebraicIndependent F f := by
  refine ν.algebraicIndependent_of_linearIndependent_val (Fintype.linearIndependent_iff.mpr ?_)
  intro c hc
  have hmul : ν.valMatrix f *ᵥ c = 0 := by
    ext r
    have hr := congrArg (fun g : Fin d → ℤ => g r) hc
    simp only [Finset.sum_apply, zsmul_eq_mul, Pi.zero_apply] at hr
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simpa [mul_comm] using hr
  have hadj := congrArg (fun v => (ν.valMatrix f).adjugate *ᵥ v) hmul
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hadj
  intro i
  have hi := congrArg (fun v => v i) hadj
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hdet

end AlgebraicIndependence

/-! ### Base and composite valuations (`LexValuation.comp`) and uniformizer change -/

section CompositeValuation

/-- The trivial `0`-dimensional lexicographic valuation on any field extension `K / F`. -/
def trivial (F K : Type*) [CommRing F] [Field K] [Algebra F K] : LexValuation F K 0 where
  val _ := 0
  val_zero := rfl
  val_mul _ _ := by simp
  val_add_ge_min _ _ _ := by simp
  val_algebraMap _ := rfl

/-- Evaluation of `LexValuation.trivial F K`. -/
@[simp, scoped grind =]
theorem trivial_val (F K : Type*) [CommRing F] [Field K] [Algebra F K] (x : K) :
    (LexValuation.trivial F K).val x = 0 := by
  rw [trivial]

section DVRHelpers

open IsLocalRing

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

private theorem dvrUnitPartWith_mul {u : R} (hu : Irreducible u) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    dvrUnitPartWith R K hu (x * y) = dvrUnitPartWith R K hu x * dvrUnitPartWith R K hu y := by
  have huK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu.ne_zero
  refine dvrUnitPartWith_eq_of_eq_mul_zpow R K hu _ (dvrOrder R K x + dvrOrder R K y) ?_
  rw [Units.val_mul, map_mul, zpow_add₀ huK, mul_mul_mul_comm,
    dvrUnitPartWith_mul_zpow R K hu hx, dvrUnitPartWith_mul_zpow R K hu hy]

private theorem dvr_add_of_lt {u : R} (hu : Irreducible u) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : dvrOrder R K x < dvrOrder R K y) :
    x + y ≠ 0 ∧ dvrOrder R K (x + y) = dvrOrder R K x ∧
      residue R (dvrUnitPartWith R K hu (x + y) : R) =
        residue R (dvrUnitPartWith R K hu x : R) := by
  let ex := dvrOrder R K x
  let ey := dvrOrder R K y
  let cx := dvrUnitPartWith R K hu x
  let cy := dvrUnitPartWith R K hu y
  let k : ℕ := (ey - ex).toNat
  have hk_pos : 0 < k := by omega
  have hk_eq : (k : ℤ) = ey - ex := Int.toNat_of_nonneg (by omega)
  let w : R := (cx : R) + (cy : R) * u ^ k
  have hres_u : residue R u = 0 :=
    (residue_eq_zero_iff u).mpr (hu.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self u)
  have hres_w : residue R w = residue R (cx : R) := by
    simp [w, map_add, map_mul, map_pow, hres_u, zero_pow hk_pos.ne']
  have hw_unit : IsUnit w := by
    by_contra hnu
    have h0 : residue R w = 0 :=
      (residue_eq_zero_iff w).mpr ((IsLocalRing.mem_maximalIdeal w).mpr hnu)
    rw [hres_w] at h0
    exact (Units.map (residue R : R →* ResidueField R) cx).ne_zero h0
  have huK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu.ne_zero
  have hfac : algebraMap R K (hw_unit.unit : R) * algebraMap R K u ^ ex = x + y := by
    change algebraMap R K ((cx : R) + (cy : R) * u ^ k) * algebraMap R K u ^ ex = x + y
    rw [map_add, map_mul, map_pow, add_mul, dvrUnitPartWith_mul_zpow R K hu hx, mul_assoc,
      ← zpow_natCast, ← zpow_add₀ huK, hk_eq, sub_add_cancel,
      dvrUnitPartWith_mul_zpow R K hu hy]
  have hne : x + y ≠ 0 := hfac ▸ mul_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hw_unit.unit.ne_zero)
    (zpow_ne_zero ex huK)
  refine ⟨hne, dvrOrder_eq_of_eq_mul_zpow R K hu hw_unit.unit ex hfac, ?_⟩
  rw [dvrUnitPartWith_eq_of_eq_mul_zpow R K hu hw_unit.unit ex hfac]
  exact hres_w

private theorem dvr_add_of_eq {u : R} (hu : Irreducible u) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) (heq : dvrOrder R K x = dvrOrder R K y) :
    (dvrOrder R K x < dvrOrder R K (x + y)) ∨
      (dvrOrder R K (x + y) = dvrOrder R K x ∧
        residue R (dvrUnitPartWith R K hu (x + y) : R) =
          residue R (dvrUnitPartWith R K hu x : R) + residue R (dvrUnitPartWith R K hu y : R)) := by
  let e := dvrOrder R K x
  let cx := dvrUnitPartWith R K hu x
  let cy := dvrUnitPartWith R K hu y
  let w : R := (cx : R) + (cy : R)
  have huK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu.ne_zero
  have hy_fac : algebraMap R K (cy : R) * algebraMap R K u ^ e = y := by
    change algebraMap R K (cy : R) * algebraMap R K u ^ dvrOrder R K x = y
    rw [heq]
    exact dvrUnitPartWith_mul_zpow R K hu hy
  have hxy_eq : algebraMap R K w * algebraMap R K u ^ e = x + y := by
    rw [map_add, add_mul, dvrUnitPartWith_mul_zpow R K hu hx, hy_fac]
  by_cases hw : IsUnit w
  · refine Or.inr ⟨dvrOrder_eq_of_eq_mul_zpow R K hu hw.unit e hxy_eq, ?_⟩
    rw [dvrUnitPartWith_eq_of_eq_mul_zpow R K hu hw.unit e hxy_eq]
    exact map_add (residue R) (cx : R) (cy : R)
  · left
    have hw_mem : w ∈ Ideal.span {u} :=
      hu.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal w).mpr hw
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hw_mem
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at ha
      rw [← ha, map_zero, zero_mul] at hxy_eq
      exact hxy hxy_eq.symm
    obtain ⟨m, c, hc⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hu
    have hfac :
        algebraMap R K ((c⁻¹ : Rˣ) : R) * algebraMap R K u ^ (e + (m : ℤ) + 1) = x + y := by
      have ha' : a = ((c⁻¹ : Rˣ) : R) * u ^ m := by
        rw [← hc, mul_comm a (c : R), ← mul_assoc, Units.inv_mul, one_mul]
      rw [← hxy_eq, ← ha, ha', map_mul, map_mul, map_pow, mul_assoc, mul_assoc, ← zpow_natCast]
      congr 1
      calc
        algebraMap R K u ^ (e + (m : ℤ) + 1)
            = algebraMap R K u ^ ((m : ℤ) + (1 + e)) := by
              congr 1
              omega
        _ = algebraMap R K u ^ (m : ℤ) * (algebraMap R K u * algebraMap R K u ^ e) := by
              rw [zpow_add₀ huK, zpow_add₀ huK, zpow_one]
    rw [dvrOrder_eq_of_eq_mul_zpow R K hu c⁻¹ (e + (m : ℤ) + 1) hfac]
    omega

end DVRHelpers

section DVRBase

open IsLocalRing

variable (F R K : Type*) [Field F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra F R] [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private lemma exists_unit_algebraMap_field {c : F} (hc : algebraMap F K c ≠ 0) :
    ∃ u : Rˣ, algebraMap R K (u : R) = algebraMap F K c ∧ (u : R) = algebraMap F R c := by
  have hc0 : c ≠ 0 := fun h => hc (by rw [h, map_zero])
  refine ⟨Units.map (algebraMap F R : F →* R) (Units.mk0 c hc0), ?_, rfl⟩
  simp [← IsScalarTower.algebraMap_apply]

private theorem dvrOrder_algebraMap_field {c : F} (hc : algebraMap F K c ≠ 0) :
    dvrOrder R K (algebraMap F K c) = 0 := by
  obtain ⟨u, heq, _⟩ := exists_unit_algebraMap_field F R K hc
  rw [← heq, dvrOrder_algebraMap_unit]

private theorem dvrUnitPartWith_algebraMap_field {u : R} (hu : Irreducible u) {c : F}
    (hc : algebraMap F K c ≠ 0) :
    residue R (dvrUnitPartWith R K hu (algebraMap F K c) : R) =
      algebraMap F (ResidueField R) c := by
  obtain ⟨uc, heq, hval⟩ := exists_unit_algebraMap_field F R K hc
  rw [← heq, dvrUnitPartWith_algebraMap_unit, hval]
  simp [ResidueField.algebraMap_eq, IsScalarTower.algebraMap_apply F R (ResidueField R)]

/-- The `1`-dimensional valuation `LexValuation F K 1` attached to a discrete valuation ring `R`
over a field `F` with fraction field `K`. -/
def ofDVR : LexValuation F K 1 where
  val x := toLex ![dvrOrder R K x]
  val_zero := ofLex.injective <| by
    ext i
    fin_cases i
    exact dvrOrder_zero R K
  val_mul hx hy := ofLex.injective <| by
    ext i
    fin_cases i
    exact dvrOrder_mul R K hx hy
  val_add_ge_min {x y} hx hy hxy := by
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
    rw [min_le_iff, Pi.lex_le_iff_of_unique, Pi.lex_le_iff_of_unique]
    change dvrOrder R K x ≤ dvrOrder R K (x + y) ∨ dvrOrder R K y ≤ dvrOrder R K (x + y)
    rcases lt_trichotomy (dvrOrder R K x) (dvrOrder R K y) with hlt | heq | hgt
    · exact Or.inl (by rw [(dvr_add_of_lt R K hu hx hy hlt).2.1])
    · rcases dvr_add_of_eq R K hu hx hy hxy heq with hlt' | ⟨heq', _⟩
      · exact Or.inl hlt'.le
      · exact Or.inl heq'.ge
    · exact Or.inr (by rw [add_comm, (dvr_add_of_lt R K hu hy hx hgt).2.1])
  val_algebraMap hc := ofLex.injective <| by
    ext i
    fin_cases i
    exact dvrOrder_algebraMap_field F R K hc

/-- Coordinate `0` of `(LexValuation.ofDVR F R K).val x` is `dvrOrder R K x`. -/
@[simp, scoped grind =]
theorem ofDVR_val_apply (x : K) :
    (LexValuation.ofDVR F R K).val x 0 = dvrOrder R K x := by
  rw [ofDVR]
  rfl

private theorem lex_cons_lt_cons_of_lt {d : ℕ} {a b : ℤ} {v w : Fin d → ℤ} (h : a < b) :
    toLex (Fin.cons a v : Fin (d + 1) → ℤ) < toLex (Fin.cons b w : Fin (d + 1) → ℤ) :=
  ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa using h⟩

private theorem lex_cons_le_cons_of_eq {d : ℕ} {a : ℤ} {v w : Fin d → ℤ}
    (h : toLex v ≤ toLex w) :
    toLex (Fin.cons a v : Fin (d + 1) → ℤ) ≤ toLex (Fin.cons a w : Fin (d + 1) → ℤ) := by
  rcases h.eq_or_lt with heq | ⟨j, hlt, hj⟩
  · have hvw : v = w := toLex.injective heq
    rw [hvw]
  · exact le_of_lt ⟨j.succ, fun k hk => by
      cases k using Fin.cases with
      | zero => rfl
      | succ m => exact hlt m (Fin.succ_lt_succ_iff.mp hk), hj⟩

open Classical in
private def compVal {d : ℕ} {u : R} (hu : Irreducible u)
    (ν' : LexValuation F (ResidueField R) d) (x : K) : Lex (Fin (d + 1) → ℤ) :=
  if x = 0 then 0
  else toLex (Fin.cons (dvrOrder R K x)
    (ofLex (ν'.val (residue R (dvrUnitPartWith R K hu x : R)))) : Fin (d + 1) → ℤ)

omit [Algebra F K] [IsScalarTower F R K] in
private theorem compVal_mul {d : ℕ} {u : R} (hu : Irreducible u)
    (ν' : LexValuation F (ResidueField R) d) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    compVal F R K hu ν' (x * y) = compVal F R K hu ν' x + compVal F R K hu ν' y := by
  classical
  simp only [compVal, ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy]
  have hcx : residue R (dvrUnitPartWith R K hu x : R) ≠ 0 :=
    (Units.map (residue R : R →* ResidueField R) (dvrUnitPartWith R K hu x)).ne_zero
  have hcy : residue R (dvrUnitPartWith R K hu y : R) ≠ 0 :=
    (Units.map (residue R : R →* ResidueField R) (dvrUnitPartWith R K hu y)).ne_zero
  apply ofLex.injective
  ext i
  cases i using Fin.cases with
  | zero => exact dvrOrder_mul R K hx hy
  | succ j =>
    change ofLex (ν'.val (residue R (dvrUnitPartWith R K hu (x * y) : R))) j =
      ofLex (ν'.val (residue R (dvrUnitPartWith R K hu x : R))) j +
        ofLex (ν'.val (residue R (dvrUnitPartWith R K hu y : R))) j
    rw [dvrUnitPartWith_mul R K hu hx hy, Units.val_mul, map_mul, ν'.val_mul hcx hcy]
    rfl

omit [Algebra F K] [IsScalarTower F R K] in
private theorem compVal_add_ge_min {d : ℕ} {u : R} (hu : Irreducible u)
    (ν' : LexValuation F (ResidueField R) d) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y ≠ 0) :
    min (compVal F R K hu ν' x) (compVal F R K hu ν' y) ≤ compVal F R K hu ν' (x + y) := by
  classical
  simp only [compVal, ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy]
  rcases lt_trichotomy (dvrOrder R K x) (dvrOrder R K y) with hlt | heq | hgt
  · obtain ⟨_, hord, hres⟩ := dvr_add_of_lt R K hu hx hy hlt
    rw [hord, hres]
    exact min_le_left _ _
  · rcases dvr_add_of_eq R K hu hx hy hxy heq with hlt' | ⟨hord, hres⟩
    · exact le_trans (min_le_left _ _) (le_of_lt (lex_cons_lt_cons_of_lt hlt'))
    · have hcx : residue R (dvrUnitPartWith R K hu x : R) ≠ 0 :=
        (Units.map (residue R : R →* ResidueField R) (dvrUnitPartWith R K hu x)).ne_zero
      have hcy : residue R (dvrUnitPartWith R K hu y : R) ≠ 0 :=
        (Units.map (residue R : R →* ResidueField R) (dvrUnitPartWith R K hu y)).ne_zero
      have hcxy : residue R (dvrUnitPartWith R K hu (x + y) : R) ≠ 0 :=
        (Units.map (residue R : R →* ResidueField R) (dvrUnitPartWith R K hu (x + y))).ne_zero
      have hmin' := ν'.val_add_ge_min hcx hcy (hres ▸ hcxy)
      rw [hord, hres]
      rcases le_total (ν'.val (residue R (dvrUnitPartWith R K hu x : R)))
          (ν'.val (residue R (dvrUnitPartWith R K hu y : R))) with hle | hle
      · rw [min_eq_left hle] at hmin'
        exact le_trans (min_le_left _ _) (lex_cons_le_cons_of_eq hmin')
      · rw [min_eq_right hle] at hmin'
        rw [heq]
        exact le_trans (min_le_right _ _) (lex_cons_le_cons_of_eq hmin')
  · obtain ⟨_, hord, hres⟩ := dvr_add_of_lt R K hu hy hx hgt
    rw [add_comm x y, hord, hres]
    exact min_le_right _ _

private theorem compVal_algebraMap {d : ℕ} {u : R} (hu : Irreducible u)
    (ν' : LexValuation F (ResidueField R) d) {c : F} (hc : algebraMap F K c ≠ 0) :
    compVal F R K hu ν' (algebraMap F K c) = 0 := by
  classical
  simp only [compVal, ite_eq_right hc]
  have hcκ : algebraMap F (ResidueField R) c ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F (ResidueField R)).injective).mpr
      (fun h => hc (by rw [h, map_zero]))
  apply ofLex.injective
  ext i
  cases i using Fin.cases with
  | zero => exact dvrOrder_algebraMap_field F R K hc
  | succ j =>
    change ofLex (ν'.val (residue R (dvrUnitPartWith R K hu (algebraMap F K c) : R))) j = 0
    rw [dvrUnitPartWith_algebraMap_field F R K hu hc, ν'.val_algebraMap hcκ]
    rfl

/-- **Composite lexicographic valuation** `ν_R ∘_u ν' : LexValuation F K (d + 1)` built from a
DVR `R` (with uniformizer `u` and fraction field `K`) and a `ℤ^d`-valuation `ν'` on `ResidueField R`
(Zariski-Samuel, Vol. II, Chapter VI, Section 10). -/
def comp {d : ℕ} {u : R} (hu : Irreducible u) (ν' : LexValuation F (ResidueField R) d) :
    LexValuation F K (d + 1) where
  val := compVal F R K hu ν'
  val_zero := by simp [compVal]
  val_mul hx hy := compVal_mul F R K hu ν' hx hy
  val_add_ge_min hx hy hxy := compVal_add_ge_min F R K hu ν' hx hy hxy
  val_algebraMap hc := compVal_algebraMap F R K hu ν' hc

/-- Coordinate `0` of `(LexValuation.comp F R K hu ν').val x` is unconditionally
`dvrOrder R K x`. -/
@[simp, scoped grind =]
theorem comp_val_zero_coord {d : ℕ} {u : R} (hu : Irreducible u)
    (ν' : LexValuation F (ResidueField R) d) (x : K) :
    (LexValuation.comp F R K hu ν').val x 0 = dvrOrder R K x := by
  classical
  by_cases hx : x = 0
  · subst hx
    rw [LexValuation.val_zero, dvrOrder_zero]
    rfl
  · change (compVal F R K hu ν' x) 0 = _
    simp [compVal, hx]

/-- Coordinate `j.succ` of `(LexValuation.comp F R K hu ν').val x` is unconditionally
`ν'.val (residue R (dvrUnitPartWith R K hu x)) j`. -/
@[simp, scoped grind =]
theorem comp_val_succ_coord {d : ℕ} {u : R} (hu : Irreducible u)
    (ν' : LexValuation F (ResidueField R) d) (x : K) (j : Fin d) :
    (LexValuation.comp F R K hu ν').val x j.succ =
      ν'.val (residue R (dvrUnitPartWith R K hu x : R)) j := by
  classical
  by_cases hx : x = 0
  · subst hx
    rw [LexValuation.val_zero, dvrUnitPartWith_zero, Units.val_one, map_one, LexValuation.val_one]
    rfl
  · change (compVal F R K hu ν' x) j.succ = _
    simp [compVal, hx]

/-- On a unit `c : Rˣ`, `comp F R K hu ν'` has first coordinate `0` and tail
`ν'.val (residue c)`. -/
@[simp, scoped grind =]
theorem comp_val_algebraMap_unit {d : ℕ} {u : R} (hu : Irreducible u)
    (ν' : LexValuation F (ResidueField R) d) (c : Rˣ) :
    (LexValuation.comp F R K hu ν').val (algebraMap R K (c : R)) =
      toLex (Fin.cons 0 (ofLex (ν'.val (residue R (c : R)))) : Fin (d + 1) → ℤ) := by
  apply ofLex.injective
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Pi.ofLex_apply, comp_val_zero_coord, dvrOrder_algebraMap_unit]
    rfl
  | succ j =>
    rw [Pi.ofLex_apply, comp_val_succ_coord, dvrUnitPartWith_algebraMap_unit]
    rfl

/-- On the uniformizer `u`, `comp F R K hu ν'` evaluates to `(1, 0, ..., 0)`. -/
@[simp, scoped grind =]
theorem comp_val_uniformizer {d : ℕ} {u : R} (hu : Irreducible u)
    (ν' : LexValuation F (ResidueField R) d) :
    (LexValuation.comp F R K hu ν').val (algebraMap R K u) =
      toLex (Fin.cons 1 (0 : Fin d → ℤ) : Fin (d + 1) → ℤ) := by
  apply ofLex.injective
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Pi.ofLex_apply, comp_val_zero_coord, dvrOrder_uniformizer R K hu]
    rfl
  | succ j =>
    rw [Pi.ofLex_apply, comp_val_succ_coord, dvrUnitPartWith_uniformizer]
    simp only [Units.val_one, map_one, LexValuation.val_one, Pi.ofLex_apply, Pi.toLex_apply,
      Fin.cons_succ]
    rfl

private def lowerUnipotentMat {d : ℕ} (a : Fin d → ℤ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun i j =>
    if i = j then 1
    else Fin.cases 0 (fun r => if j = 0 then a r else 0) i

private theorem lowerUnipotentMat_mul {d : ℕ} (a b : Fin d → ℤ) :
    lowerUnipotentMat a * lowerUnipotentMat b = lowerUnipotentMat (a + b) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      have h0 : ∀ k : Fin d, lowerUnipotentMat a 0 k.succ * lowerUnipotentMat b k.succ 0 = 0 :=
        fun k => by simp [lowerUnipotentMat, (Fin.succ_ne_zero k).symm]
      rw [Finset.sum_eq_zero (fun k _ => h0 k), add_zero]
      simp [lowerUnipotentMat]
    | succ m =>
      have h0 : ∀ k : Fin d,
          lowerUnipotentMat a 0 k.succ * lowerUnipotentMat b k.succ m.succ = 0 :=
        fun k => by simp [lowerUnipotentMat, (Fin.succ_ne_zero k).symm]
      rw [Finset.sum_eq_zero (fun k _ => h0 k), add_zero]
      simp [lowerUnipotentMat, (Fin.succ_ne_zero m).symm]
  | succ r =>
    cases j using Fin.cases with
    | zero =>
      have hsum : ∑ k : Fin d,
          lowerUnipotentMat a r.succ k.succ * lowerUnipotentMat b k.succ 0 = b r := by
        rw [Finset.sum_eq_single r]
        · simp [lowerUnipotentMat, Fin.succ_ne_zero]
        · intro k _ hkr
          simp [lowerUnipotentMat, Fin.succ_inj, hkr.symm]
        · intro hr
          exact absurd (Finset.mem_univ r) hr
      rw [hsum]
      simp [lowerUnipotentMat, Fin.succ_ne_zero]
    | succ m =>
      have hsum : ∑ k : Fin d,
          lowerUnipotentMat a r.succ k.succ * lowerUnipotentMat b k.succ m.succ =
          if r = m then 1 else 0 := by
        rw [Finset.sum_eq_single r]
        · simp [lowerUnipotentMat, Fin.succ_inj, Fin.succ_ne_zero]
        · intro k _ hkr
          simp [lowerUnipotentMat, Fin.succ_inj, hkr.symm]
        · intro hr
          exact absurd (Finset.mem_univ r) hr
      rw [hsum]
      simp [lowerUnipotentMat, Fin.succ_inj, Fin.succ_ne_zero, (Fin.succ_ne_zero m).symm]

private theorem lowerUnipotentMat_zero {d : ℕ} :
    lowerUnipotentMat (0 : Fin d → ℤ) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [lowerUnipotentMat, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- Lower-triangular unipotent `(d + 1) × (d + 1)` integer matrix with column `0` subdiagonal
entries `a : Fin d → ℤ`, bundled in `GL_{d+1}(ℤ)`. -/
def lowerUnipotentGL {d : ℕ} (a : Fin d → ℤ) : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ where
  val := lowerUnipotentMat a
  inv := lowerUnipotentMat (-a)
  val_inv := by rw [lowerUnipotentMat_mul, add_neg_cancel, lowerUnipotentMat_zero]
  inv_val := by rw [lowerUnipotentMat_mul, neg_add_cancel, lowerUnipotentMat_zero]

/-- Entry formula for `lowerUnipotentGL a`. -/
theorem lowerUnipotentGL_apply {d : ℕ} (a : Fin d → ℤ) (i j : Fin (d + 1)) :
    (lowerUnipotentGL a : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) i j =
      if i = j then 1 else Fin.cases 0 (fun r => if j = 0 then a r else 0) i := by
  rfl

/-- `lowerUnipotentGL a` is lower triangular (`∀ i j, i < j → M i j = 0`). -/
theorem lowerUnipotentGL_isLowerTriangular {d : ℕ} (a : Fin d → ℤ) :
    ((lowerUnipotentGL a : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)).BlockTriangular
      OrderDual.toDual :=
  fun i j hij => by
    have hlt : i < j := hij
    have hne : i ≠ j := hlt.ne
    have hj0 : j ≠ 0 := fun h0 => by
      subst h0
      exact Fin.not_lt_zero i hlt
    change (if i = j then (1 : ℤ) else Fin.cases 0 (fun r => if j = 0 then a r else 0) i) = 0
    cases i using Fin.cases <;> simp [hne, hj0]

/-- `lowerUnipotentGL a` has determinant `1`. -/
@[simp, scoped grind =]
theorem lowerUnipotentGL_det {d : ℕ} (a : Fin d → ℤ) :
    ((lowerUnipotentGL a : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (lowerUnipotentGL_isLowerTriangular a)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [lowerUnipotentGL, lowerUnipotentMat]

/-- Action of `lowerUnipotentGL a` on a vector `y : Fin (d + 1) → ℤ`. -/
@[simp, scoped grind =]
theorem lowerUnipotentGL_mulVec_zero {d : ℕ} (a : Fin d → ℤ) (y : Fin (d + 1) → ℤ) :
    ((lowerUnipotentGL a : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ y) 0 = y 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have h0 : ∀ k : Fin d, lowerUnipotentMat a 0 k.succ * y k.succ = 0 :=
    fun k => by simp [lowerUnipotentMat, (Fin.succ_ne_zero k).symm]
  change lowerUnipotentMat a 0 0 * y 0 + ∑ k : Fin d, lowerUnipotentMat a 0 k.succ * y k.succ = y 0
  rw [Finset.sum_eq_zero (fun k _ => h0 k), add_zero]
  simp [lowerUnipotentMat]

/-- Action of `lowerUnipotentGL a` on coordinate `j.succ`. -/
@[simp, scoped grind =]
theorem lowerUnipotentGL_mulVec_succ {d : ℕ} (a : Fin d → ℤ) (y : Fin (d + 1) → ℤ) (j : Fin d) :
    ((lowerUnipotentGL a : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ y) j.succ =
      a j * y 0 + y j.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  change lowerUnipotentMat a j.succ 0 * y 0 +
      ∑ k : Fin d, lowerUnipotentMat a j.succ k.succ * y k.succ = a j * y 0 + y j.succ
  have hsum : ∑ k : Fin d, lowerUnipotentMat a j.succ k.succ * y k.succ = y j.succ := by
    rw [Finset.sum_eq_single j]
    · simp [lowerUnipotentMat]
    · intro k _ hkj
      simp [lowerUnipotentMat, Fin.succ_inj, hkj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum]
  simp [lowerUnipotentMat, Fin.succ_ne_zero]

/-- `lowerUnipotentGL a` preserves the strict lexicographic order on `Lex (Fin (d + 1) → ℤ)`. -/
theorem lowerUnipotentGL_strictMono_lex {d : ℕ} (a : Fin d → ℤ) :
    StrictMono fun y : Lex (Fin (d + 1) → ℤ) =>
      toLex ((lowerUnipotentGL a : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ ofLex y) := by
  intro x y ⟨k, hk_eq, hk_lt⟩
  cases k using Fin.cases with
  | zero =>
    exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa using hk_lt⟩
  | succ r =>
    have h0 : ofLex x 0 = ofLex y 0 := hk_eq 0 (Fin.succ_pos r)
    refine ⟨r.succ, fun j hj => ?_, ?_⟩
    · cases j using Fin.cases with
      | zero => simpa using h0
      | succ m =>
        have hm := hk_eq m.succ hj
        simp [h0, hm]
    · change ((lowerUnipotentGL a : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ ofLex x) r.succ <
        ((lowerUnipotentGL a : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ ofLex y) r.succ
      rw [lowerUnipotentGL_mulVec_succ, lowerUnipotentGL_mulVec_succ, h0]
      exact Int.add_lt_add_left hk_lt (a r * ofLex y 0)

/-- **Uniformizer-change action on composite valuations:** changing the uniformizer from `u` to `v`
transforms `LexValuation.comp F R K hu ν'` into `LexValuation.comp F R K hv ν'` via a
lexicographic-order-preserving lower-triangular unipotent matrix `T ∈ GL_{d+1}(ℤ)` of determinant
`1`. -/
theorem comp_uniformizer_change {d : ℕ} {u v : R} (hu : Irreducible u) (hv : Irreducible v)
    (ν' : LexValuation F (ResidueField R) d) :
    ∃ a : Fin d → ℤ, ∀ x : K,
      ofLex ((LexValuation.comp F R K hv ν').val x) =
        (lowerUnipotentGL a : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ
          ofLex ((LexValuation.comp F R K hu ν').val x) := by
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible R hv hu
  refine ⟨fun j => ofLex (ν'.val (residue R (w : R))) j, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp
  · let e : ℤ := dvrOrder R K x
    let cu := dvrUnitPartWith R K hu x
    have hfac_v : algebraMap R K ((cu * w ^ e : Rˣ) : R) * algebraMap R K v ^ e = x := by
      have hwz : algebraMap R K ((w ^ e : Rˣ) : R) = algebraMap R K (w : R) ^ e := by
        change ((Units.map (algebraMap R K : R →* K) (w ^ e) : Kˣ) : K) = _
        rw [map_zpow, Units.val_zpow_eq_zpow_val]
        rfl
      rw [Units.val_mul, map_mul, hwz, mul_assoc, ← mul_zpow, ← map_mul, mul_comm (w : R) v, hw]
      exact dvrUnitPartWith_mul_zpow R K hu hx
    have hcv : dvrUnitPartWith R K hv x = cu * w ^ e :=
      dvrUnitPartWith_eq_of_eq_mul_zpow R K hv (cu * w ^ e) e hfac_v
    have hcu_res : residue R (cu : R) ≠ 0 :=
      (Units.map (residue R : R →* ResidueField R) cu).ne_zero
    have hw_res : residue R (w : R) ≠ 0 :=
      (Units.map (residue R : R →* ResidueField R) w).ne_zero
    have hwz_res : residue R ((w ^ e : Rˣ) : R) = residue R (w : R) ^ e := by
      change ((Units.map (residue R : R →* ResidueField R) (w ^ e) : (ResidueField R)ˣ) :
        ResidueField R) = _
      rw [map_zpow, Units.val_zpow_eq_zpow_val]
      rfl
    ext i
    cases i using Fin.cases with
    | zero =>
      rw [lowerUnipotentGL_mulVec_zero, Pi.ofLex_apply, Pi.ofLex_apply, comp_val_zero_coord,
        comp_val_zero_coord]
    | succ j =>
      rw [lowerUnipotentGL_mulVec_succ]
      simp only [Pi.ofLex_apply]
      rw [comp_val_zero_coord, comp_val_succ_coord, comp_val_succ_coord, hcv, Units.val_mul,
        map_mul, hwz_res, ν'.val_mul hcu_res (zpow_ne_zero e hw_res), ν'.val_zpow]
      change ofLex (ν'.val (residue R (cu : R))) j +
          (e • ofLex (ν'.val (residue R (w : R)))) j =
        ofLex (ν'.val (residue R (w : R))) j * e + ofLex (ν'.val (residue R (cu : R))) j
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
      ring

/-- The determinant of the valuation matrix of `LexValuation.comp` is independent of the chosen
uniformizer of `R`. -/
theorem det_valMatrix_comp_eq_of_irreducible {d : ℕ} {u v : R} (hu : Irreducible u)
    (hv : Irreducible v) (ν' : LexValuation F (ResidueField R) d) (f : Fin (d + 1) → K) :
    ((LexValuation.comp F R K hv ν').valMatrix f).det =
      ((LexValuation.comp F R K hu ν').valMatrix f).det := by
  obtain ⟨a, ha⟩ := comp_uniformizer_change F R K hu hv ν'
  have hmat : (LexValuation.comp F R K hv ν').valMatrix f =
      (lowerUnipotentGL a : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *
        (LexValuation.comp F R K hu ν').valMatrix f := by
    ext i j
    change ofLex ((LexValuation.comp F R K hv ν').val (f j)) i = _
    rw [ha (f j), Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rfl
  rw [hmat, Matrix.det_mul, lowerUnipotentGL_det, one_mul]

end DVRBase

end CompositeValuation

end LexValuation

/-- Multiplicativity of `dvrOrder` on finite products of integer powers of nonzero elements. -/
theorem dvrOrder_prod_zpow {R K ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (s : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ s, f i ≠ 0) (e : ι → ℤ) :
    dvrOrder R K (∏ i ∈ s, (f i) ^ e i) = ∑ i ∈ s, e i * dvrOrder R K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dvrOrder_one]
  | insert a s ha ih =>
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      dvrOrder_mul R K (zpow_ne_zero _ (hf a (Finset.mem_insert_self a s)))
        (Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hs0 i hi)),
      dvrOrder_zpow, ih hs0]

/-! ### Iterated DVR chains (`DVRStep`, `DVRChain`) and iterated Poincaré residues -/

section DVRChains

universe u v

open IsLocalRing

/-- A single discrete valuation ring step over a field extension `K / F`: a DVR `Ring` with
fraction field `K` satisfying `HasLogPoleBasis F Ring`, together with a chosen uniformizer. -/
structure DVRStep (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] where
  /-- The underlying discrete valuation ring. -/
  Ring : Type v
  /-- Commutative ring structure on `Ring`. -/
  [commRing : CommRing Ring]
  /-- Domain structure on `Ring`. -/
  [isDomain : IsDomain Ring]
  /-- Discrete valuation ring structure on `Ring`. -/
  [isDVR : IsDiscreteValuationRing Ring]
  /-- Base `F`-algebra structure on `Ring`. -/
  [algebraF : Algebra F Ring]
  /-- Algebra embedding `Ring → K`. -/
  [algebraK : Algebra Ring K]
  /-- Compatibility of `F → Ring → K`. -/
  [isScalarTower : IsScalarTower F Ring K]
  /-- `K` is the fraction field of `Ring`. -/
  [isFractionRing : IsFractionRing Ring K]
  /-- Logarithmic-pole basis property `HasLogPoleBasis F Ring` [StacksProject, Tag 0FMV]. -/
  [hasLogPoleBasis : HasLogPoleBasis F Ring]
  /-- A chosen uniformizer of `Ring`. -/
  uniformizer : Ring
  /-- Proof that `uniformizer` is irreducible in `Ring`. -/
  irreducible_uniformizer : Irreducible uniformizer

attribute [instance] DVRStep.commRing DVRStep.isDomain DVRStep.isDVR DVRStep.algebraF
  DVRStep.algebraK DVRStep.isScalarTower DVRStep.isFractionRing DVRStep.hasLogPoleBasis

/-- An iterated chain of `d` discrete valuation rings from an initial field `K / F` to a terminal
residue field `L / F`, modeling a flag of codimension-`1` divisors / normal-crossing coordinate
chains: each step passes from `K` to `ResidueField step.Ring`. -/
inductive DVRChain (F : Type u) [Field F] :
    (K : Type v) → [Field K] → [Algebra F K] →
    (L : Type v) → [Field L] → [Algebra F L] → ℕ → Type (max u (v + 1)) where
  /-- Empty DVR chain of length `0` at field `K`. -/
  | nil (K : Type v) [Field K] [Algebra F K] : DVRChain F K K 0
  /-- Prepend a DVR step `step : DVRStep F K` onto a chain `tail` on `ResidueField step.Ring`. -/
  | cons {K L : Type v} [Field K] [Algebra F K] [Field L] [Algebra F L] {d : ℕ}
      (step : DVRStep.{u, v} F K)
      (tail : DVRChain F (ResidueField step.Ring) L d) :
      DVRChain F K L (d + 1)

namespace DVRChain

variable {F : Type u} [Field F]

/-- The composite `ℤ^d`-valued lexicographic valuation associated to a `DVRChain F K L d`. -/
def lexValuation {K L : Type v} [Field K] [Algebra F K] [Field L] [Algebra F L] {d : ℕ} :
    DVRChain F K L d → LexValuation F K d
  | @DVRChain.nil _ _ K _ _ => LexValuation.trivial F K
  | @DVRChain.cons _ _ K _ _ _ _ _ _ step tail =>
    LexValuation.comp F step.Ring K step.irreducible_uniformizer (lexValuation tail)

/-- `lexValuation` of `DVRChain.nil K` is `LexValuation.trivial F K`. -/
@[simp, scoped grind =]
theorem lexValuation_nil (K : Type v) [Field K] [Algebra F K] :
    (DVRChain.nil (F := F) K).lexValuation = LexValuation.trivial F K := by
  rw [lexValuation]

/-- `lexValuation` of `DVRChain.cons step tail` is `LexValuation.comp` of `step` and `tail`. -/
@[simp, scoped grind =]
theorem lexValuation_cons {K L : Type v} [Field K] [Algebra F K] [Field L] [Algebra F L] {d : ℕ}
    (step : DVRStep.{u, v} F K) (tail : DVRChain F (ResidueField step.Ring) L d) :
    (DVRChain.cons step tail).lexValuation =
      LexValuation.comp F step.Ring K step.irreducible_uniformizer tail.lexValuation := by
  rw [lexValuation]

/-- The `F`-submodule of `DiffForm F K d` consisting of forms whose successive Poincaré residues
along `C : DVRChain F K L d` remain logarithmic at every step. -/
def iteratedLogDiffForms {K L : Type v} [Field K] [Algebra F K] [Field L] [Algebra F L] {d : ℕ} :
    DVRChain F K L d → Submodule F (DiffForm F K d)
  | @DVRChain.nil _ _ _ _ _ => ⊤
  | @DVRChain.cons _ _ K _ _ _ _ _ d step tail =>
    let L₀ : Submodule F (DiffForm F K (d + 1)) :=
      (logDiffForms F step.Ring K (d + 1)).restrictScalars F
    let res₀ : L₀ →ₗ[F] DiffForm F (ResidueField step.Ring) d :=
      (poincareResidue F step.Ring K d).restrictScalars F
    ((iteratedLogDiffForms tail).comap res₀).map L₀.subtype

/-- Every `0`-form lies in `(DVRChain.nil K).iteratedLogDiffForms`. -/
@[simp, scoped grind =]
theorem iteratedLogDiffForms_nil (K : Type v) [Field K] [Algebra F K] :
    (DVRChain.nil (F := F) K).iteratedLogDiffForms = ⊤ := by
  rw [iteratedLogDiffForms]

/-- Membership characterization for `(DVRChain.cons step tail).iteratedLogDiffForms`. -/
theorem mem_iteratedLogDiffForms_cons_iff {K L : Type v} [Field K] [Algebra F K] [Field L]
    [Algebra F L] {d : ℕ} (step : DVRStep.{u, v} F K)
    (tail : DVRChain F (ResidueField step.Ring) L d) (ω : DiffForm F K (d + 1)) :
    ω ∈ (DVRChain.cons step tail).iteratedLogDiffForms ↔
      ∃ hmem : ω ∈ logDiffForms F step.Ring K (d + 1),
        poincareResidue F step.Ring K d ⟨ω, hmem⟩ ∈ tail.iteratedLogDiffForms := by
  rw [iteratedLogDiffForms, Submodule.mem_map]
  constructor
  · rintro ⟨⟨x, hx⟩, hcomap, rfl⟩
    exact ⟨hx, hcomap⟩
  · rintro ⟨hmem, htail⟩
    exact ⟨⟨ω, hmem⟩, htail, rfl⟩

/-- Any form in `(DVRChain.cons step tail).iteratedLogDiffForms` lies in `logDiffForms` at the
first step `step.Ring`. -/
theorem mem_logDiffForms_of_mem_iteratedLogDiffForms_cons {K L : Type v} [Field K] [Algebra F K]
    [Field L] [Algebra F L] {d : ℕ} {step : DVRStep.{u, v} F K}
    {tail : DVRChain F (ResidueField step.Ring) L d} {ω : DiffForm F K (d + 1)}
    (hω : ω ∈ (DVRChain.cons step tail).iteratedLogDiffForms) :
    ω ∈ logDiffForms F step.Ring K (d + 1) :=
  ((mem_iteratedLogDiffForms_cons_iff step tail ω).mp hω).1

/-- The first-step Poincaré residue of a form in `(DVRChain.cons step tail).iteratedLogDiffForms`
lies in `tail.iteratedLogDiffForms`. -/
theorem poincareResidue_mem_iteratedLogDiffForms_tail {K L : Type v} [Field K] [Algebra F K]
    [Field L] [Algebra F L] {d : ℕ} {step : DVRStep.{u, v} F K}
    {tail : DVRChain F (ResidueField step.Ring) L d} {ω : DiffForm F K (d + 1)}
    (hω : ω ∈ (DVRChain.cons step tail).iteratedLogDiffForms) :
    poincareResidue F step.Ring K d
        ⟨ω, mem_logDiffForms_of_mem_iteratedLogDiffForms_cons hω⟩ ∈
      tail.iteratedLogDiffForms :=
  ((mem_iteratedLogDiffForms_cons_iff step tail ω).mp hω).2

/-- The **iterated multivariate Poincaré residue** `F`-linear map
`Res_{R_{d-1}} ∘ ⋯ ∘ Res_{R_0} : C.iteratedLogDiffForms →ₗ[F] L` along a `DVRChain F K L d`. -/
def iteratedPoincareResidue {K L : Type v} [Field K] [Algebra F K] [Field L] [Algebra F L]
    {d : ℕ} : ∀ (C : DVRChain F K L d), C.iteratedLogDiffForms →ₗ[F] L
  | @DVRChain.nil _ _ K _ _ =>
    ((exteriorPower.zeroEquiv K Ω[K⁄F]).toLinearMap.restrictScalars F).comp
      (Submodule.subtype (DVRChain.nil (F := F) K).iteratedLogDiffForms)
  | @DVRChain.cons _ _ K _ _ _ _ _ d step tail =>
    { toFun := fun ω =>
        iteratedPoincareResidue tail
          ⟨poincareResidue F step.Ring K d
              ⟨ω.val, mem_logDiffForms_of_mem_iteratedLogDiffForms_cons ω.property⟩,
            poincareResidue_mem_iteratedLogDiffForms_tail ω.property⟩
      map_add' := fun ω₁ ω₂ => by
        rw [← map_add]
        congr 1
        apply Subtype.ext
        change poincareResidue F step.Ring K d
            (⟨ω₁.val, mem_logDiffForms_of_mem_iteratedLogDiffForms_cons ω₁.property⟩ +
              ⟨ω₂.val, mem_logDiffForms_of_mem_iteratedLogDiffForms_cons ω₂.property⟩) =
          poincareResidue F step.Ring K d
              ⟨ω₁.val, mem_logDiffForms_of_mem_iteratedLogDiffForms_cons ω₁.property⟩ +
            poincareResidue F step.Ring K d
              ⟨ω₂.val, mem_logDiffForms_of_mem_iteratedLogDiffForms_cons ω₂.property⟩
        exact map_add (poincareResidue F step.Ring K d) _ _
      map_smul' := fun c ω => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        apply Subtype.ext
        have hsm : (poincareResidue F step.Ring K d).restrictScalars F
            (c • (⟨ω.val, mem_logDiffForms_of_mem_iteratedLogDiffForms_cons ω.property⟩ :
              (logDiffForms F step.Ring K (d + 1)).restrictScalars F)) =
            c • (poincareResidue F step.Ring K d).restrictScalars F
              ⟨ω.val, mem_logDiffForms_of_mem_iteratedLogDiffForms_cons ω.property⟩ :=
          map_smul _ c _
        exact hsm }

/-- Evaluation of `iteratedPoincareResidue` on `DVRChain.nil K`. -/
@[simp, scoped grind =]
theorem iteratedPoincareResidue_nil (K : Type v) [Field K] [Algebra F K]
    (ω : (DVRChain.nil (F := F) K).iteratedLogDiffForms) :
    (DVRChain.nil (F := F) K).iteratedPoincareResidue ω =
      exteriorPower.zeroEquiv K Ω[K⁄F] ω.val := by
  rw [iteratedPoincareResidue]
  rfl

/-- Evaluation of `iteratedPoincareResidue` on `DVRChain.cons step tail`. -/
@[simp, scoped grind =]
theorem iteratedPoincareResidue_cons {K L : Type v} [Field K] [Algebra F K] [Field L]
    [Algebra F L] {d : ℕ} (step : DVRStep.{u, v} F K)
    (tail : DVRChain F (ResidueField step.Ring) L d)
    (ω : (DVRChain.cons step tail).iteratedLogDiffForms) :
    (DVRChain.cons step tail).iteratedPoincareResidue ω =
      tail.iteratedPoincareResidue
        ⟨poincareResidue F step.Ring K d
            ⟨ω.val, mem_logDiffForms_of_mem_iteratedLogDiffForms_cons ω.property⟩,
          poincareResidue_mem_iteratedLogDiffForms_tail ω.property⟩ := by
  rw [iteratedPoincareResidue]
  rfl

/-- Every logarithmic wedge `dlogWedge F K f` lies in `C.iteratedLogDiffForms` for every
`C : DVRChain F K L d` (unconditionally, including when some `f i = 0`). -/
@[simp]
theorem dlogWedge_mem_iteratedLogDiffForms {K L : Type v} [Field K] [Algebra F K] [Field L]
    [Algebra F L] {d : ℕ} :
    ∀ (C : DVRChain F K L d) (f : Fin d → K), dlogWedge F K f ∈ C.iteratedLogDiffForms
  | @DVRChain.nil _ _ _ _ _, _ => by simp
  | @DVRChain.cons _ _ K _ _ _ _ _ d step tail, f => by
    rw [mem_iteratedLogDiffForms_cons_iff]
    refine ⟨dlogWedge_mem_logDiffForms F step.Ring K f, ?_⟩
    rw [poincareResidue_dlogWedge F step.Ring K step.irreducible_uniformizer d f]
    refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
    have hu : dlogWedgeUnits F (ResidueField step.Ring)
        (fun j => Units.map (residue step.Ring : step.Ring →* ResidueField step.Ring)
          (dvrUnitPartWith step.Ring K step.irreducible_uniformizer (f (i.succAbove j)))) =
        dlogWedge F (ResidueField step.Ring)
          (fun j => residue step.Ring
            (dvrUnitPartWith step.Ring K step.irreducible_uniformizer (f (i.succAbove j)) :
              step.Ring)) := by
      rw [← dlogWedge_units]
      rfl
    rw [hu]
    exact dlogWedge_mem_iteratedLogDiffForms tail _

private theorem poincareResidue_dlogWedge_sub_eq {K L : Type v} [Field K] [Algebra F K]
    [Field L] [Algebra F L] {d : ℕ} (step : DVRStep.{u, v} F K)
    (tail : DVRChain F (ResidueField step.Ring) L d) (f : Fin (d + 1) → K) :
    (⟨poincareResidue F step.Ring K d
        ⟨dlogWedge F K f, dlogWedge_mem_logDiffForms F step.Ring K f⟩,
      poincareResidue_mem_iteratedLogDiffForms_tail
        ((DVRChain.cons step tail).dlogWedge_mem_iteratedLogDiffForms f)⟩ :
        tail.iteratedLogDiffForms) =
    ∑ i : Fin (d + 1), ((-1 : ℤ) ^ (i : ℕ) * dvrOrder step.Ring K (f i)) •
      (⟨dlogWedge F (ResidueField step.Ring)
          (fun j => residue step.Ring
            (dvrUnitPartWith step.Ring K step.irreducible_uniformizer (f (i.succAbove j)) :
              step.Ring)),
        tail.dlogWedge_mem_iteratedLogDiffForms _⟩ : tail.iteratedLogDiffForms) := by
  apply Subtype.ext
  change poincareResidue F step.Ring K d
      ⟨dlogWedge F K f, dlogWedge_mem_logDiffForms F step.Ring K f⟩ = _
  rw [poincareResidue_dlogWedge F step.Ring K step.irreducible_uniformizer d f, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub_zsmul :
      tail.iteratedLogDiffForms.subtype
        (((-1 : ℤ) ^ (i : ℕ) * dvrOrder step.Ring K (f i)) •
          ⟨dlogWedge F (ResidueField step.Ring)
              (fun j => residue step.Ring
                (dvrUnitPartWith step.Ring K step.irreducible_uniformizer (f (i.succAbove j)) :
                  step.Ring)),
            tail.dlogWedge_mem_iteratedLogDiffForms _⟩) =
      ((-1 : ℤ) ^ (i : ℕ) * dvrOrder step.Ring K (f i)) •
        dlogWedge F (ResidueField step.Ring)
          (fun j => residue step.Ring
            (dvrUnitPartWith step.Ring K step.irreducible_uniformizer (f (i.succAbove j)) :
              step.Ring)) :=
    map_zsmul tail.iteratedLogDiffForms.subtype _ _
  rw [← Submodule.coe_subtype, hsub_zsmul, ← dlogWedge_units]
  rfl

private theorem valMatrix_comp_submatrix_eq {K L : Type v} [Field K] [Algebra F K] [Field L]
    [Algebra F L] {d : ℕ} (step : DVRStep.{u, v} F K)
    (tail : DVRChain F (ResidueField step.Ring) L d) (f : Fin (d + 1) → K) (i : Fin (d + 1)) :
    ((LexValuation.comp F step.Ring K step.irreducible_uniformizer tail.lexValuation).valMatrix
        f).submatrix Fin.succ i.succAbove =
      tail.lexValuation.valMatrix
        (fun j => residue step.Ring
          (dvrUnitPartWith step.Ring K step.irreducible_uniformizer (f (i.succAbove j)) :
            step.Ring)) := by
  ext r j
  simp only [Matrix.submatrix_apply, LexValuation.valMatrix_apply]
  exact LexValuation.comp_val_succ_coord F step.Ring K step.irreducible_uniformizer
    tail.lexValuation (f (i.succAbove j)) r

/-- **Iterated logarithmic residue determinant identity:** for every `C : DVRChain F K L d` and
every `f : Fin d → K` (unconditionally, in arbitrary characteristic, including when some `f i = 0`),
`Res_{R_{d-1}} ∘ ⋯ ∘ Res_{R_0}(dlog f₀ ∧ ⋯ ∧ dlog f_{d-1}) = det(ν_C(f₀), ..., ν_C(f_{d-1}))`
in `L`. -/
theorem iteratedPoincareResidue_dlogWedge_eq_det {K L : Type v} [Field K] [Algebra F K] [Field L]
    [Algebra F L] {d : ℕ} :
    ∀ (C : DVRChain F K L d) (f : Fin d → K),
      C.iteratedPoincareResidue ⟨dlogWedge F K f, C.dlogWedge_mem_iteratedLogDiffForms f⟩ =
        ((C.lexValuation.valMatrix f).det : L)
  | @DVRChain.nil _ _ K _ _, f => by
    rw [iteratedPoincareResidue_nil, Matrix.det_fin_zero, Int.cast_one, dlogWedge_eq_ιMulti,
      exteriorPower.zeroEquiv_ιMulti]
  | @DVRChain.cons _ _ K _ _ _ _ _ d step tail, f => by
    rw [iteratedPoincareResidue_cons, poincareResidue_dlogWedge_sub_eq step tail f,
      map_sum, lexValuation_cons]
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
      (LexValuation.comp F step.Ring K step.irreducible_uniformizer tail.lexValuation).valMatrix f
    change ∑ i : Fin (d + 1), tail.iteratedPoincareResidue _ = (M.det : L)
    rw [Matrix.det_succ_row_zero M, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : M 0 i = dvrOrder step.Ring K (f i) := by
      simp only [M, LexValuation.valMatrix_apply, LexValuation.comp_val_zero_coord]
    have hsubmat := valMatrix_comp_submatrix_eq step tail f i
    calc
      tail.iteratedPoincareResidue _
          = ((-1 : ℤ) ^ (i : ℕ) * dvrOrder step.Ring K (f i)) •
              tail.iteratedPoincareResidue _ :=
            map_zsmul tail.iteratedPoincareResidue _ _
      _ = ((-1 : ℤ) ^ (i : ℕ) * dvrOrder step.Ring K (f i)) •
            ((tail.lexValuation.valMatrix _).det : L) := by
            rw [iteratedPoincareResidue_dlogWedge_eq_det tail _]
      _ = ((((-1 : ℤ) ^ (i : ℕ) * M 0 i *
            (M.submatrix Fin.succ i.succAbove).det : ℤ)) : L) := by
            rw [h0, hsubmat, zsmul_eq_mul]
            push_cast
            ring

/-- Under any integer-matrix monomial transformation `M : Matrix (Fin d) (Fin d) ℤ` on any
tuple `f : Fin d → K`, `iteratedPoincareResidue` scales by `(M.det : L)`. -/
theorem iteratedPoincareResidue_dlogWedge_matrix_zpow {K L : Type v} [Field K] [Algebra F K]
    [Field L] [Algebra F L] {d : ℕ} (C : DVRChain F K L d) (f : Fin d → K)
    (M : Matrix (Fin d) (Fin d) ℤ) :
    C.iteratedPoincareResidue
        ⟨dlogWedge F K (fun j => ∏ i : Fin d, (f i) ^ M i j),
          C.dlogWedge_mem_iteratedLogDiffForms _⟩ =
      (M.det : L) *
        C.iteratedPoincareResidue ⟨dlogWedge F K f, C.dlogWedge_mem_iteratedLogDiffForms f⟩ := by
  have hsub : (⟨dlogWedge F K (fun j => ∏ i : Fin d, (f i) ^ M i j),
      C.dlogWedge_mem_iteratedLogDiffForms _⟩ : C.iteratedLogDiffForms) =
      M.det • ⟨dlogWedge F K f, C.dlogWedge_mem_iteratedLogDiffForms f⟩ := Subtype.ext <| by
    change dlogWedge F K _ = M.det • dlogWedge F K f
    rw [dlogWedge_matrix_zpow F K f M, Int.cast_smul_eq_zsmul K M.det (dlogWedge F K f)]
  rw [hsub, map_zsmul C.iteratedPoincareResidue, zsmul_eq_mul]

/-- **Sequential unit-reduction corollary:** if `f : Fin d → K` is sequentially unit-reduced along
`C : DVRChain F K L d` (`∀ i j, i < j → ofLex (C.lexValuation.val (f j)) i = 0`, so `valMatrix` is
lower triangular), then `iteratedPoincareResidue` equals the product of the diagonal orders. -/
theorem iteratedPoincareResidue_dlogWedge_of_lowerTriangular {K L : Type v} [Field K] [Algebra F K]
    [Field L] [Algebra F L] {d : ℕ} (C : DVRChain F K L d) {f : Fin d → K}
    (htri : ∀ i j : Fin d, i < j → ofLex (C.lexValuation.val (f j)) i = 0) :
    C.iteratedPoincareResidue ⟨dlogWedge F K f, C.dlogWedge_mem_iteratedLogDiffForms f⟩ =
      ∏ i : Fin d, (ofLex (C.lexValuation.val (f i)) i : L) := by
  have hbt : (C.lexValuation.valMatrix f).BlockTriangular OrderDual.toDual :=
    fun i j hij => htri i j hij
  rw [iteratedPoincareResidue_dlogWedge_eq_det,
    Matrix.det_of_isLowerTriangular _ hbt, Int.cast_prod]
  rfl

/-- Nonvanishing of `iteratedPoincareResidue` on `dlogWedge F K f` implies
`AlgebraicIndependent F f` in arbitrary characteristic. -/
theorem algebraicIndependent_of_iteratedPoincareResidue_dlogWedge_ne_zero {K L : Type v} [Field K]
    [Algebra F K] [Field L] [Algebra F L] {d : ℕ} (C : DVRChain F K L d) {f : Fin d → K}
    (hne : C.iteratedPoincareResidue
      ⟨dlogWedge F K f, C.dlogWedge_mem_iteratedLogDiffForms f⟩ ≠ 0) :
    AlgebraicIndependent F f := by
  rw [iteratedPoincareResidue_dlogWedge_eq_det] at hne
  exact C.lexValuation.algebraicIndependent_of_det_valMatrix_ne_zero fun h0 =>
    hne (by rw [h0, Int.cast_zero])

end DVRChain

end DVRChains

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

open scoped PowerSeries LaurentSeries

/-- Boundary witness (`d = 0`): `DVRChain.nil ℚ ℚ` evaluates the empty `dlogWedge` to `1`. -/
private example :
    (DVRChain.nil (F := ℚ) ℚ).iteratedPoincareResidue
      ⟨dlogWedge ℚ ℚ Fin.elim0,
        (DVRChain.nil (F := ℚ) ℚ).dlogWedge_mem_iteratedLogDiffForms Fin.elim0⟩ = 1 := by
  rw [DVRChain.iteratedPoincareResidue_dlogWedge_eq_det, Matrix.det_fin_zero, Int.cast_one]

/-- Non-vacuity witness (`d = 1`): length-1 `DVRChain` on `ℚ⸨X⸩` via `ℚ⟦X⟧` evaluates
`iteratedPoincareResidue` on `dlog (X^3)` to `3` and certifies `AlgebraicIndependent ℚ ![X^3]`. -/
private example :
    let step : DVRStep ℚ ℚ⸨X⸩ :=
      { Ring := ℚ⟦X⟧
        uniformizer := PowerSeries.X
        irreducible_uniformizer := PowerSeries.irreducible_X }
    let C : DVRChain ℚ ℚ⸨X⸩ (IsLocalRing.ResidueField ℚ⟦X⟧) 1 :=
      DVRChain.cons step (DVRChain.nil _)
    let f : Fin 1 → ℚ⸨X⸩ := ![(algebraMap ℚ⟦X⟧ ℚ⸨X⸩ PowerSeries.X) ^ (3 : ℤ)]
    C.iteratedPoincareResidue ⟨dlogWedge ℚ ℚ⸨X⸩ f, C.dlogWedge_mem_iteratedLogDiffForms f⟩ = 3 ∧
      AlgebraicIndependent ℚ f := by
  intro step C f
  have hres : C.iteratedPoincareResidue
      ⟨dlogWedge ℚ ℚ⸨X⸩ f, C.dlogWedge_mem_iteratedLogDiffForms f⟩ = 3 := by
    rw [DVRChain.iteratedPoincareResidue_dlogWedge_eq_det, Matrix.det_fin_one,
      LexValuation.valMatrix_apply, DVRChain.lexValuation_cons, LexValuation.comp_val_zero_coord]
    simp only [f, step, Matrix.cons_val_zero, dvrOrder_zpow,
      dvrOrder_uniformizer ℚ⟦X⟧ ℚ⸨X⸩ PowerSeries.irreducible_X]
    norm_num
  refine ⟨hres, C.algebraicIndependent_of_iteratedPoincareResidue_dlogWedge_ne_zero ?_⟩
  rw [hres]
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  have hne : (algebraMap ℚ (IsLocalRing.ResidueField ℚ⟦X⟧) 3) ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ (IsLocalRing.ResidueField ℚ⟦X⟧))
      (algebraMap ℚ (IsLocalRing.ResidueField ℚ⟦X⟧)).injective).mpr h3
  rw [map_ofNat] at hne
  exact hne

/-- Non-vacuity witness (`d = 2`): valuation-to-algebraic-independence and strict ultrametric
equality on a composite `ℤ²`-valuation over `ℚ`. -/
private example {K : Type*} [Field K] [Algebra ℚ K] (ν : LexValuation ℚ K 2)
    {x y : K} (hx : ν.val x = toLex ![1, 0]) (hy : ν.val y = toLex ![0, 1]) :
    AlgebraicIndependent ℚ ![x ^ 2 * y, x * y ^ 3] ∧
      (x + y ≠ 0 ∧ ν.val (x + y) = toLex ![0, 1]) := by
  have hx0 : x ≠ 0 := fun h => by
    have h0 := congrArg (fun v : Lex (Fin 2 → ℤ) => ofLex v 0)
      (hx.symm.trans (by rw [h, ν.val_zero]))
    change (1 : ℤ) = 0 at h0
    norm_num at h0
  have hy0 : y ≠ 0 := fun h => by
    have h1 := congrArg (fun v : Lex (Fin 2 → ℤ) => ofLex v 1)
      (hy.symm.trans (by rw [h, ν.val_zero]))
    change (1 : ℤ) = 0 at h1
    norm_num at h1
  have hv0 : ν.val (x ^ 2 * y) = toLex ![2, 1] := by
    rw [ν.val_mul (pow_ne_zero 2 hx0) hy0, ν.val_pow, hx, hy]
    apply ofLex.injective
    ext i
    fin_cases i <;> decide
  have hv1 : ν.val (x * y ^ 3) = toLex ![1, 3] := by
    rw [ν.val_mul hx0 (pow_ne_zero 3 hy0), ν.val_pow, hx, hy]
    apply ofLex.injective
    ext i
    fin_cases i <;> decide
  have hdet : (ν.valMatrix ![x ^ 2 * y, x * y ^ 3]).det = 5 := by
    rw [Matrix.det_fin_two]
    simp only [LexValuation.valMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hv0, hv1]
    decide
  have hlt : ν.val y < ν.val x := by
    rw [hx, hy]
    exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by decide⟩
  have hdet_ne : (ν.valMatrix ![x ^ 2 * y, x * y ^ 3]).det ≠ 0 := by
    rw [hdet]
    norm_num
  exact ⟨ν.algebraicIndependent_of_det_valMatrix_ne_zero hdet_ne,
    by simpa [hy] using ν.val_add_eq_right_of_lt hy0 hlt⟩

end Witnesses

end Cslib.ForMathlib.KaehlerForms
