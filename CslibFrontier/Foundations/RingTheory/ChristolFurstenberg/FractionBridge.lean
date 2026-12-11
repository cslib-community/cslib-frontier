/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FormalSeries
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.FieldTheory.Finite.Basic

/-!
# Fraction-Field Bridge for Formal Power Series

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) localization infrastructure
embedding `FractionRing (Polynomial F)` into `FractionRing (FormalSeries F)` via `polyToSeries`,
supporting finite-dimensionality arguments in Christol's theorem (`Christol`), arbitrary-field
algebraic ring closure (`Furstenberg`), and Baum–Sweet degree-3 irreducibility
(`AutomaticExamples`).

## Main definitions

* `Cslib.RingTheory.ChristolAutomaticSeries.polyFracToSeriesFrac`: Canonical field embedding
  `FractionRing (Polynomial F) →+* FractionRing (FormalSeries F)`.
* `Cslib.RingTheory.ChristolAutomaticSeries.ChristolSeriesFrac.instAlgebraPolyFracSeriesFrac`:
  Scoped algebra structure on `FractionRing (FormalSeries F)` over `FractionRing (Polynomial F)`.

## Main results

* `Cslib.RingTheory.ChristolAutomaticSeries.polyFracToSeriesFrac_algebraMap`: Compatibility with
  the localization `algebraMap`s.
* `Cslib.RingTheory.ChristolAutomaticSeries.algebraMap_series_eval`: Compatibility of
  `evalSeriesPoly` with `Polynomial.aeval` in `FractionRing (FormalSeries F)`.
* `Cslib.RingTheory.ChristolAutomaticSeries.exists_poly_rel_of_mem_finset_span`: Denominator
  clearing turning a finite-dimensional `F(X)`-span membership into a nontrivial `F[X]`-linear
  relation.
* `Cslib.RingTheory.ChristolAutomaticSeries.exists_monic_aeval_zero_of_isAlgebraicSeries`: Every
  algebraic series is annihilated over `FractionRing (Polynomial F)` by a monic polynomial of
  positive degree.
* `Cslib.RingTheory.ChristolAutomaticSeries.pow_mem_span_of_monic_aeval`: Powers of a root of a
  monic polynomial lie in the finite span of lower powers.

## Implementation notes

Keeping this localization bridge in its own module lets `Christol`, `Furstenberg`, and
`AutomaticExamples` import it privately, preserving the lightweight public import surface of
`ChristolAutomaticAlgebraicSeriesAndFurstenberg`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.ChristolAutomaticSeries

open scoped BigOperators

universe u

section FractionFieldBridge

variable {F : Type u} [Field F]

private theorem polyToSeries_maps_nonZeroDivisors :
    nonZeroDivisors (Polynomial F) ≤
      Submonoid.comap (polyToSeries (R := F)).toMonoidHom (nonZeroDivisors (FormalSeries F)) := by
  intro x hx
  have hx' : x ≠ 0 := (mem_nonZeroDivisors_iff_ne_zero (M₀ := Polynomial F)).mp hx
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero (M₀ := FormalSeries F)]
  intro hzero
  exact hx' ((polyToSeries_spec (R := F)).injective (hzero.trans (map_zero polyToSeries).symm))

/-- Canonical field homomorphism embedding `FractionRing (Polynomial F)` into
`FractionRing (FormalSeries F)`. -/
noncomputable def polyFracToSeriesFrac :
    FractionRing (Polynomial F) →+* FractionRing (FormalSeries F) :=
  IsLocalization.map (FractionRing (FormalSeries F)) polyToSeries
    (polyToSeries_maps_nonZeroDivisors (F := F))

/-- Compatibility of `polyFracToSeriesFrac` with the localization `algebraMap`s. -/
theorem polyFracToSeriesFrac_algebraMap (p : Polynomial F) :
    polyFracToSeriesFrac (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p) =
      algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) (polyToSeries p) :=
  IsLocalization.map_eq (polyToSeries_maps_nonZeroDivisors (F := F)) p

namespace ChristolSeriesFrac

noncomputable section

/-- Scoped algebra structure on `FractionRing (FormalSeries F)` over `FractionRing (Polynomial F)`
induced by `polyFracToSeriesFrac`. -/
scoped instance instAlgebraPolyFracSeriesFrac {F : Type u} [Field F] :
    Algebra (FractionRing (Polynomial F)) (FractionRing (FormalSeries F)) :=
  (polyFracToSeriesFrac (F := F)).toAlgebra

end

end ChristolSeriesFrac

open scoped ChristolSeriesFrac

private theorem clear_denominators_fin {m : ℕ}
    (a : Fin (m + 1) → FractionRing (Polynomial F)) :
    ∃ (D : Polynomial F) (c : Fin (m + 1) → Polynomial F),
      D ≠ 0 ∧
      ∀ i : Fin (m + 1),
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) (c i) =
          algebraMap (Polynomial F) (FractionRing (Polynomial F)) D * a i := by
  have hsurj : ∀ i : Fin (m + 1),
      ∃ p : Polynomial F, ∃ d : nonZeroDivisors (Polynomial F),
        IsLocalization.mk' (FractionRing (Polynomial F)) p d = a i := fun i => by
    obtain ⟨⟨p, d⟩, hpd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial F)) (a i)
    exact ⟨p, d, hpd⟩
  choose num den hnd using hsurj
  let D : Polynomial F := ∏ j : Fin (m + 1), (den j).val
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    (mem_nonZeroDivisors_iff_ne_zero (M₀ := Polynomial F)).mp (den j).property
  let c : Fin (m + 1) → Polynomial F :=
    fun i => (∏ j ∈ Finset.univ.erase i, (den j).val) * num i
  refine ⟨D, c, hD_ne, fun i => ?_⟩
  have hmul_den :
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) (den i).val * a i =
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) (num i) := by
    rw [← hnd i]
    exact IsLocalization.mk'_spec' (FractionRing (Polynomial F)) (num i) (den i)
  have hD_split : D = (∏ j ∈ Finset.univ.erase i, (den j).val) * (den i).val := by
    dsimp only [D]
    rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j : Fin (m + 1) => (den j).val)
      (Finset.mem_univ i)]
  dsimp only [c]
  rw [hD_split, map_mul, map_mul, mul_assoc, hmul_den]

/-- Evaluating `P ∈ F[X][Y]` in `FractionRing (FormalSeries F)` agrees with mapping
`evalSeriesPoly P f`. -/
theorem algebraMap_series_eval (P : Polynomial (Polynomial F)) (f : FormalSeries F) :
    Polynomial.aeval (algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) f)
        (P.map (algebraMap (Polynomial F) (FractionRing (Polynomial F)))) =
      algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) (evalSeriesPoly P f) := by
  have hcomp :
      (algebraMap (FractionRing (Polynomial F)) (FractionRing (FormalSeries F))).comp
          (algebraMap (Polynomial F) (FractionRing (Polynomial F))) =
        (algebraMap (FormalSeries F) (FractionRing (FormalSeries F))).comp polyToSeries :=
    RingHom.ext fun p => polyFracToSeriesFrac_algebraMap p
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  exact (Polynomial.hom_eval₂ P polyToSeries
    (algebraMap (FormalSeries F) (FractionRing (FormalSeries F))) f).symm

/-- Any `N + 1` formal series whose fraction-field images lie in an `≤ N`-generator
`F(X)`-subspace satisfy a nontrivial `F[X]`-linear relation. -/
theorem exists_poly_rel_of_mem_finset_span {N : ℕ}
    (t : Finset (FractionRing (FormalSeries F))) (ht : t.card ≤ N)
    (g : Fin (N + 1) → FormalSeries F)
    (hmem : ∀ i : Fin (N + 1),
      algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) (g i) ∈
        Submodule.span (FractionRing (Polynomial F)) (t : Set (FractionRing (FormalSeries F)))) :
    ∃ c : Fin (N + 1) → Polynomial F,
      (∃ i : Fin (N + 1), c i ≠ 0) ∧
      ∑ i : Fin (N + 1), polyToSeries (c i) * g i = 0 := by
  let K := FractionRing (Polynomial F)
  let L := FractionRing (FormalSeries F)
  let W : Submodule K L := Submodule.span K (t : Set L)
  have hfin_W : Module.Finite K W := Module.Finite.span_of_finite K t.finite_toSet
  have hrank_le : Module.finrank K W ≤ N :=
    le_trans (finrank_span_finset_le_card (R := K) t) ht
  -- Find a nontrivial `K`-linear dependence among the `N + 1` vectors in `W`.
  let v : Fin (N + 1) → W := fun i => ⟨algebraMap (FormalSeries F) L (g i), hmem i⟩
  have hnot_ind : ¬ LinearIndependent K v := fun hind => by
    have hle := hind.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_ind
  rcases hnot_ind with ⟨a, hsum_a, i0, ha_i0⟩
  -- Clear denominators from `a : Fin (N + 1) → K` to obtain polynomial coefficients `c`.
  obtain ⟨D, c, hD_ne, hc_eq⟩ := clear_denominators_fin a
  have hci0 : c i0 ≠ 0 := fun h0 => by
    have h1 := hc_eq i0
    rw [h0, map_zero] at h1
    have hD_K : algebraMap (Polynomial F) K D ≠ 0 := fun hD0 =>
      hD_ne (IsFractionRing.injective (Polynomial F) K (by rw [hD0, map_zero]))
    exact mul_ne_zero hD_K ha_i0 h1.symm
  have hsum_L : ∑ i : Fin (N + 1),
      polyFracToSeriesFrac (a i) * algebraMap (FormalSeries F) L (g i) = 0 := by
    have hval := congrArg W.subtype hsum_a
    rw [map_sum, map_zero] at hval
    exact hval
  have hsum_poly : ∑ i : Fin (N + 1), polyToSeries (c i) * g i = 0 := by
    apply IsFractionRing.injective (FormalSeries F) L
    rw [map_zero, map_sum]
    have hscaled :
        polyFracToSeriesFrac (algebraMap (Polynomial F) K D) *
            (∑ i : Fin (N + 1),
              polyFracToSeriesFrac (a i) * algebraMap (FormalSeries F) L (g i)) = 0 := by
      rw [hsum_L, mul_zero]
    rw [← hscaled, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← polyFracToSeriesFrac_algebraMap, hc_eq i, map_mul, mul_assoc]
  exact ⟨c, ⟨i0, hci0⟩, hsum_poly⟩

/-- Every algebraic formal series is annihilated over `FractionRing (Polynomial F)` by a monic
polynomial of positive degree. -/
theorem exists_monic_aeval_zero_of_isAlgebraicSeries
    {f : FormalSeries F} (hf : IsAlgebraicSeries f) :
    ∃ M : Polynomial (FractionRing (Polynomial F)),
      M.Monic ∧ 0 < M.natDegree ∧
      Polynomial.aeval (algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) f) M = 0 := by
  rcases hf with ⟨P, hP_ne, hPf⟩
  set K := FractionRing (Polynomial F)
  set L := FractionRing (FormalSeries F)
  set PK : Polynomial K := P.map (algebraMap (Polynomial F) K)
  have hPK_ne : PK ≠ 0 := fun h0 =>
    hP_ne (Polynomial.map_injective _ (IsFractionRing.injective (Polynomial F) K)
      (h0.trans (Polynomial.map_zero _).symm))
  have haeval : Polynomial.aeval (algebraMap (FormalSeries F) L f) PK = 0 := by
    rw [algebraMap_series_eval P f, hPf, map_zero]
  set M : Polynomial K := PK * Polynomial.C (PK.leadingCoeff⁻¹)
  have hM_monic : M.Monic := Polynomial.monic_mul_leadingCoeff_inv hPK_ne
  have hM_aeval : Polynomial.aeval (algebraMap (FormalSeries F) L f) M = 0 := by
    rw [map_mul, haeval, zero_mul]
  have hd_pos : 0 < M.natDegree := by
    by_contra h0
    have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM_monic (by omega)
    rw [hM1, map_one] at hM_aeval
    exact one_ne_zero hM_aeval
  exact ⟨M, hM_monic, hd_pos, hM_aeval⟩

/-- If `x` is a root of a monic polynomial `M` of positive degree, then every power `x ^ n` lies
in the `K`-span of `{1, x, …, x ^ (M.natDegree - 1)}`. -/
theorem pow_mem_span_of_monic_aeval {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    {x : L} {M : Polynomial K} (hM : M.Monic) (hd : 0 < M.natDegree)
    (hx : Polynomial.aeval x M = 0) (n : ℕ) :
    x ^ n ∈ Submodule.span K (Set.range fun j : Fin M.natDegree => x ^ j.val) := by
  let r : Polynomial K := (Polynomial.X ^ n : Polynomial K) %ₘ M
  have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial K) M
  have hxn : x ^ n = Polynomial.aeval x r := by
    have h := congrArg (Polynomial.aeval x) hdiv
    rw [map_add, map_mul, hx, zero_mul, add_zero, map_pow, Polynomial.aeval_X] at h
    exact h.symm
  rw [hxn]
  have hr_deg : r.degree < M.degree := Polynomial.degree_modByMonic_lt _ hM
  have hr_sum : r = ∑ j : Fin M.natDegree, Polynomial.monomial j.val (r.coeff j.val) := by
    have hlt : r.natDegree < M.natDegree := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]
        exact hd
      · exact Polynomial.natDegree_lt_natDegree hr0 hr_deg
    conv_lhs => rw [Polynomial.as_sum_range' r M.natDegree hlt]
    exact (Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (r.coeff i)) M.natDegree).symm
  rw [hr_sum, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, ← Algebra.smul_def]
  exact Submodule.smul_mem _ (r.coeff j.val)
    (Submodule.subset_span (s := Set.range fun j : Fin M.natDegree => x ^ j.val) ⟨j, rfl⟩)

end FractionFieldBridge

end Cslib.RingTheory.ChristolAutomaticSeries
