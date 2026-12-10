/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial.DepthFourBound
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kayal sum-of-powers and characteristic-free depth-four lower bounds

This module proves characteristic-free lower bounds on the shifted partial derivative dimension
`shiftedPartialDim` for multilinear Nisan–Wigderson design polynomials `nwDesignPoly` and
instantiates them with the Reed–Solomon design `Cslib.rsDesign` over `ZMod q`
(`CslibFrontier/Foundations/Combinatorics/Design/ReedSolomon.lean`) to obtain
[KayalSaptharishi2014], [Saptharishi2026Survey]:

1. **Kayal's exponential sum-of-powers lower bound** over any field `F` of arbitrary characteristic
   (`kayal_sum_pow_lower_bound`).
2. **Explicit depth-four `ΣΠΣΠ^{[t]}` lower bounds** for sums of bounded-fan-in products,
   unbounded-fan-in `SPFormula`s of `productDepth ≤ 2`, and `LaurentSeries` border approximations
   (`nwDesignPoly_sigmaPiSigmaPi_lower_bound`, `nwDesignPoly_spFormula_depth4_lower_bound`,
   `nwDesignPoly_border_spFormula_depth4_lower_bound`).
3. **Asymptotic superpolynomial and subexponential depth-four lower bounds** valid over every field
   `F` and for every prime `q ∈ [100 * d, 200 * d]` (which exists for every `d ≥ 1` by Bertrand's
   postulate), for both exact and border depth-four formulas
   (`eventually_pow_lt_border_spFormula_depth4_nwDesignPoly`,
   `eventually_pow_lt_spFormula_depth4_nwDesignPoly`,
   `eventually_two_pow_le_border_spFormula_depth4_nwDesignPoly`,
   `eventually_two_pow_le_spFormula_depth4_nwDesignPoly`).

The polynomial `rsDesignPoly F q d k` (`NW_{q, d, k}`) is the canonical degree-`d` multilinear
Nisan–Wigderson polynomial in `d * q` variables, independent of the bottom fan-in parameter `t`.

## Main definitions

* `Cslib.Circuits.Arithmetic.nwDesignPoly`: multilinear design polynomial
  `∑ u ∈ U, C (c u) * ∏ i ∈ S u, X i`.
* `Cslib.Circuits.Arithmetic.rsDesignFin`: Reed–Solomon design blocks transported to `Fin (d * q)`.
* `Cslib.Circuits.Arithmetic.rsDesignPoly`: canonical Nisan–Wigderson polynomial `NW_{q, d, k}` in
  `MvPolynomial (Fin (d * q)) F`.

## Main results

* `Cslib.Circuits.Arithmetic.isHomogeneous_nwDesignPoly`,
  `Cslib.Circuits.Arithmetic.totalDegree_nwDesignPoly_le`: homogeneity and degree of design
  polynomials.
* `Cslib.Circuits.Arithmetic.mvHasseDeriv_indicator_nwDesignPoly`: characteristic-free block
  isolation via divided-power Hasse derivatives.
* `Cslib.Circuits.Arithmetic.nwDesignPoly_shiftedPartialDim_ge`: monomial-distance lower bound
  `m * choose (n + ℓ) n ≤ 2 * Γ_{k, ℓ}(nwDesignPoly S U c)`.
* `Cslib.Circuits.Arithmetic.kayal_sum_pow_lower_bound`: exponential lower bound for sums of powers
  of degree-`≤ t` polynomials over any field `F`.
* `Cslib.Circuits.Arithmetic.nwDesignPoly_sigmaPiSigmaPi_lower_bound`,
  `Cslib.Circuits.Arithmetic.nwDesignPoly_spFormula_depth4_lower_bound`,
  `Cslib.Circuits.Arithmetic.nwDesignPoly_border_spFormula_depth4_lower_bound`: explicit depth-four
  `ΣΠΣΠ^{[t]}` and border lower bounds over any field `F`.
* `Cslib.Circuits.Arithmetic.eventually_pow_lt_border_spFormula_depth4_nwDesignPoly`,
  `Cslib.Circuits.Arithmetic.eventually_pow_lt_spFormula_depth4_nwDesignPoly`,
  `Cslib.Circuits.Arithmetic.eventually_two_pow_le_border_spFormula_depth4_nwDesignPoly`,
  `Cslib.Circuits.Arithmetic.eventually_two_pow_le_spFormula_depth4_nwDesignPoly`: asymptotic
  superpolynomial and subexponential depth-four lower bounds over any field `F`.

## References

* [N. Nisan, A. Wigderson, *Hardness vs Randomness*][NisanWigderson1994]
* [N. Kayal, R. Saptharishi, *A Selection of Lower Bounds for Arithmetic
  Circuits*][KayalSaptharishi2014]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib Cslib.Combinatorics.Kakeya
open scoped LaurentSeries

/-! ### 1. Multilinear design polynomials and shifted partial derivative lower bound -/

section NWDesignPoly

/-- Multilinear Nisan–Wigderson design polynomial `∑ u ∈ U, C (c u) * ∏ i ∈ S u, X i`. -/
@[expose] noncomputable def nwDesignPoly {R : Type*} [CommSemiring R] {σ ι : Type*}
    (S : ι → Finset σ) (U : Finset ι) (c : ι → R) : MvPolynomial σ R :=
  ∑ u ∈ U, MvPolynomial.C (c u) * ∏ i ∈ S u, MvPolynomial.X i

private theorem sum_single_one_apply {σ : Type*} [DecidableEq σ] (A : Finset σ) (x : σ) :
    (∑ i ∈ A, Finsupp.single i (1 : ℕ)) x = if x ∈ A then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · simp [hxa, Ne.symm hxa]

private theorem sum_single_one_degree {σ : Type*} (A : Finset σ) :
    (∑ i ∈ A, Finsupp.single i (1 : ℕ)).degree = A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, Finsupp.degree_single, Finset.card_insert_of_notMem ha, ih]
    omega

private theorem prod_X_eq_monomial {R : Type*} [CommSemiring R] {σ : Type*} (B : Finset σ) :
    (∏ i ∈ B, (MvPolynomial.X i : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ B, Finsupp.single i 1) 1 := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

/-- When every block `S u` (`u ∈ U`) has cardinality `d`, `nwDesignPoly S U c` is homogeneous
of degree `d`. -/
theorem isHomogeneous_nwDesignPoly {R : Type*} [CommSemiring R] {σ ι : Type*}
    {S : ι → Finset σ} {U : Finset ι} {c : ι → R} {d : ℕ}
    (hS : ∀ u ∈ U, (S u).card = d) : (nwDesignPoly S U c).IsHomogeneous d := by
  classical
  refine Finset.sum_induction _ (fun p : MvPolynomial σ R => p.IsHomogeneous d)
    (fun _ _ hp hq => hp.add hq) (MvPolynomial.isHomogeneous_zero _ _ _) fun u hu => ?_
  rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  exact MvPolynomial.isHomogeneous_monomial (c u) (by rw [sum_single_one_degree, hS u hu])

/-- When every block `S u` (`u ∈ U`) has cardinality at most `d`, `nwDesignPoly S U c` has total
degree at most `d`. -/
theorem totalDegree_nwDesignPoly_le {R : Type*} [CommSemiring R] {σ ι : Type*}
    {S : ι → Finset σ} {U : Finset ι} {c : ι → R} {d : ℕ}
    (hS : ∀ u ∈ U, (S u).card ≤ d) : (nwDesignPoly S U c).totalDegree ≤ d := by
  classical
  refine Finset.sum_induction _ (fun p : MvPolynomial σ R => p.totalDegree ≤ d)
    (fun _ _ hp hq => by total_degree) (by simp) fun u hu => ?_
  rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  refine (MvPolynomial.totalDegree_monomial_le _ (c u)).trans ?_
  change (∑ i ∈ S u, Finsupp.single i (1 : ℕ)).degree ≤ d
  rw [sum_single_one_degree]
  exact hS u hu

private theorem mvHasseDeriv_sum {R : Type*} [CommSemiring R] {σ ι : Type*}
    (α : σ →₀ ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    mvHasseDeriv α (∑ i ∈ s, f i) = ∑ i ∈ s, mvHasseDeriv α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvHasseDeriv_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mvHasseDeriv_add, ih]

private theorem mvHasseDeriv_indicator_prod_X {R : Type*} [CommSemiring R] {σ : Type*}
    [DecidableEq σ] (A B : Finset σ) :
    mvHasseDeriv (∑ i ∈ A, Finsupp.single i 1) (∏ j ∈ B, (MvPolynomial.X j : MvPolynomial σ R)) =
      if A ⊆ B then ∏ j ∈ B \ A, (MvPolynomial.X j : MvPolynomial σ R) else 0 := by
  rw [prod_X_eq_monomial, mvHasseDeriv_monomial]
  by_cases hAB : A ⊆ B
  · simp only [hAB, ↓reduceIte]
    have hsub : (∑ j ∈ B, Finsupp.single j 1) - (∑ i ∈ A, Finsupp.single i 1) =
        ∑ j ∈ B \ A, Finsupp.single j 1 := by
      ext x
      rw [Finsupp.tsub_apply, sum_single_one_apply, sum_single_one_apply, sum_single_one_apply]
      by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A
      · simp [hxB, hxA]
      · simp [hxB, hxA]
      · exact False.elim (hxB (hAB hxA))
      · simp [hxB, hxA]
    have hcoeff : (∏ i ∈ (∑ i ∈ A, Finsupp.single i 1).support,
        ((∑ j ∈ B, Finsupp.single j 1) i).choose ((∑ j ∈ A, Finsupp.single j 1) i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hiA : i ∈ A := by
        by_contra hni
        exact Finsupp.mem_support_iff.mp hi (by simp [sum_single_one_apply, hni])
      simp [sum_single_one_apply, hiA, hAB hiA]
    rw [hsub, hcoeff, Nat.cast_one, one_mul, prod_X_eq_monomial]
  · simp only [hAB, ↓reduceIte]
    obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hAB
    have ha_supp : a ∈ (∑ i ∈ A, Finsupp.single i 1).support := by
      simp [Finsupp.mem_support_iff, sum_single_one_apply, haA]
    have hcoeff0 : (∏ i ∈ (∑ i ∈ A, Finsupp.single i 1).support,
        ((∑ j ∈ B, Finsupp.single j 1) i).choose ((∑ j ∈ A, Finsupp.single j 1) i)) = 0 :=
      Finset.prod_eq_zero ha_supp (by simp [sum_single_one_apply, haA, haB])
    rw [hcoeff0, Nat.cast_zero, zero_mul, MvPolynomial.monomial_zero]

/-- **Block-isolation identity**: for a `(d, s)`-design `S` (`Cslib.IsDesign S d s`), if `A ⊆ S u`
has cardinality `> s`, then `mvHasseDeriv (∑ i ∈ A, single i 1) (nwDesignPoly S U c)` annihilates
every other block `v ≠ u` and equals `C (c u) * ∏ j ∈ S u \ A, X j` in every characteristic. -/
theorem mvHasseDeriv_indicator_nwDesignPoly {R : Type*} [CommSemiring R] {σ ι : Type*}
    [DecidableEq σ] {S : ι → Finset σ} {U : Finset ι} {c : ι → R} {d s : ℕ}
    (hS : IsDesign S d s) {u : ι} (hu : u ∈ U) {A : Finset σ}
    (hAu : A ⊆ S u) (hAs : s < A.card) :
    mvHasseDeriv (∑ i ∈ A, Finsupp.single i 1) (nwDesignPoly S U c) =
      MvPolynomial.C (c u) * ∏ j ∈ S u \ A, MvPolynomial.X j := by
  classical
  rw [nwDesignPoly, mvHasseDeriv_sum, Finset.sum_eq_single u]
  · simp only [← MvPolynomial.smul_eq_C_mul, mvHasseDeriv_smul, mvHasseDeriv_indicator_prod_X,
      hAu, ↓reduceIte]
  · intro v _ hvu
    simp only [← MvPolynomial.smul_eq_C_mul, mvHasseDeriv_smul, mvHasseDeriv_indicator_prod_X]
    have hnot : ¬ (A ⊆ S v) := fun hAv => by
      have hle := Finset.card_le_card (Finset.subset_inter hAu hAv)
      have hcap := hS.2 u v hvu.symm
      omega
    simp [hnot]
  · intro hnu; exact False.elim (hnu hu)

private theorem biUnion_card_lower_bound {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (M : ι → Finset α) (C B : ℕ) (hC : ∀ u ∈ s, (M u).card = C)
    (hB : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (M u ∩ M v).card ≤ B) :
    2 * s.card * C ≤ 2 * (s.biUnion M).card + s.card * (s.card - 1) * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hih := ih (fun u hu => hC u (Finset.mem_insert_of_mem hu))
      (fun u hu v hv huv => hB u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) huv)
    have hinter : (M a ∩ s.biUnion M).card ≤ s.card * B := by
      rw [Finset.inter_biUnion]
      calc
        (s.biUnion fun v => M a ∩ M v).card ≤ ∑ v ∈ s, (M a ∩ M v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ s, B := Finset.sum_le_sum fun v hv =>
            hB a (Finset.mem_insert_self a s) v (Finset.mem_insert_of_mem hv) fun h => ha (h ▸ hv)
        _ = s.card * B := by simp [Finset.sum_const]
    have hunion : (M a).card + (s.biUnion M).card ≤
        ((insert a s).biUnion M).card + (M a ∩ s.biUnion M).card := by
      rw [Finset.biUnion_insert]
      exact (Finset.card_union_add_card_inter (M a) (s.biUnion M)).symm.le
    have hMa : (M a).card = C := hC a (Finset.mem_insert_self a s)
    rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
    have hcalc : s.card * (s.card - 1) + 2 * s.card = (s.card + 1) * s.card := by
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · simp [h0]
      · zify [hpos]; ring
    nlinarith

private theorem card_shift_inter_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Tu Tv : Finset σ} {ℓ r Δ : ℕ}
    (hTu : Tu.card = r) (hunion : r + Δ ≤ (Tu ∪ Tv).card) :
    let Bset : Finset (σ →₀ ℕ) :=
      (Finset.range (ℓ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
    let ind : Finset σ → (σ →₀ ℕ) := fun T => ∑ j ∈ T, Finsupp.single j 1
    ((Bset.image (· + ind Tu)) ∩ (Bset.image (· + ind Tv))).card ≤
      if Δ ≤ ℓ then Nat.choose (Fintype.card σ + ℓ - Δ) (Fintype.card σ) else 0 := by
  intro Bset ind
  let I := (Bset.image (· + ind Tu)) ∩ (Bset.image (· + ind Tv))
  have hle_ind : ∀ δ ∈ I, ∀ x : σ, ind (Tu ∪ Tv) x ≤ δ x := fun δ hδ x => by
    obtain ⟨βu, _, hδu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hδ).1
    obtain ⟨βv, _, hδv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hδ).2
    dsimp only [ind]
    rw [sum_single_one_apply]
    split_ifs with hx
    · rcases Finset.mem_union.mp hx with hxu | hxv
      · rw [← hδu, Finsupp.coe_add, Pi.add_apply]
        have : ind Tu x = 1 := by simp [ind, sum_single_one_apply, hxu]
        omega
      · rw [← hδv, Finsupp.coe_add, Pi.add_apply]
        have : ind Tv x = 1 := by simp [ind, sum_single_one_apply, hxv]
        omega
    · exact Nat.zero_le _
  have hdeg_le : ∀ δ ∈ I, δ.degree ≤ ℓ + r := fun δ hδ => by
    obtain ⟨βu, hβu, hδu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hδ).1
    obtain ⟨e, he, heq⟩ := Finset.mem_biUnion.mp hβu
    have hβu_le : βu.degree ≤ ℓ := by
      rw [Finsupp.degree_eq_sum, (Finset.mem_finsuppAntidiag.mp heq).1]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    rw [← hδu, map_add, sum_single_one_degree, hTu]
    exact Nat.add_le_add_right hβu_le r
  by_cases hΔ : Δ ≤ ℓ
  · simp only [hΔ, ↓reduceIte]
    let Rset : Finset (σ →₀ ℕ) :=
      (Finset.range (ℓ - Δ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
    have hsub_R : I.image (fun δ => δ - ind (Tu ∪ Tv)) ⊆ Rset := fun γ hγ => by
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hγ
      have hsub_deg : (δ - ind (Tu ∪ Tv)).degree + (ind (Tu ∪ Tv)).degree = δ.degree := by
        rw [← map_add]
        exact congrArg Finsupp.degree (Finsupp.ext fun x => Nat.sub_add_cancel (hle_ind δ hδ x))
      have hle_R : (δ - ind (Tu ∪ Tv)).degree ≤ ℓ - Δ := by
        have := hdeg_le δ hδ
        rw [sum_single_one_degree] at hsub_deg
        omega
      exact Finset.mem_biUnion.mpr ⟨(δ - ind (Tu ∪ Tv)).degree,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hle_R),
        Finset.mem_finsuppAntidiag.mpr ⟨by rw [← Finsupp.degree_eq_sum], Finset.subset_univ _⟩⟩
    have hinj : Set.InjOn (fun δ => δ - ind (Tu ∪ Tv)) (I : Set (σ →₀ ℕ)) := fun δ₁ h₁ δ₂ h₂ heq =>
      Finsupp.ext fun x => by
        have hx := congrArg (fun f : σ →₀ ℕ => f x) heq
        simp only [Finsupp.tsub_apply] at hx
        have := hle_ind δ₁ (Finset.mem_coe.mp h₁) x
        have := hle_ind δ₂ (Finset.mem_coe.mp h₂) x
        omega
    calc
      I.card = (I.image (fun δ => δ - ind (Tu ∪ Tv))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Rset.card := Finset.card_le_card hsub_R
      _ = Nat.choose (Fintype.card σ + ℓ - Δ) (Fintype.card σ) := by
          rw [card_biUnion_finsuppAntidiag, show Fintype.card σ + (ℓ - Δ) =
            Fintype.card σ + ℓ - Δ by omega]
  · simp only [hΔ, ↓reduceIte]
    have hemp : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun δ hδ => by
      have hind_le : (ind (Tu ∪ Tv)).degree ≤ δ.degree := by
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        exact Finset.sum_le_sum fun x _ => hle_ind δ hδ x
      have := hdeg_le δ hδ
      rw [sum_single_one_degree] at hind_le
      omega
    simp [I, hemp]

/-- **Nisan–Wigderson monomial-distance lower bound on `Γ_{k, ℓ}`**: for any field `F`, finite
variable type `σ` of cardinality `n`, `(d, s)`-design `S` (`Cslib.IsDesign S d s`), index subset
`U` with `c u ≠ 0` on `U`, `s < k`, `k + s ≤ d`, `Δ = d - k - s`, and `m ≤ U.card` satisfying
`m * choose (n + ℓ - Δ) n ≤ choose (n + ℓ) n` (when `Δ ≤ ℓ`), we have
`m * choose (n + ℓ) n ≤ 2 * shiftedPartialDim F k ℓ (nwDesignPoly S U c)`. -/
theorem nwDesignPoly_shiftedPartialDim_ge {F : Type*} [Field F] {σ ι : Type*} [Fintype σ]
    [DecidableEq σ] {S : ι → Finset σ} {U : Finset ι} {c : ι → F} {d s k ℓ m : ℕ}
    (hS : IsDesign S d s) (hc : ∀ u ∈ U, c u ≠ 0)
    (hsk : s < k) (hks : k + s ≤ d) (hmU : m ≤ U.card)
    (hcond : d - k - s ≤ ℓ →
      m * Nat.choose (Fintype.card σ + ℓ - (d - k - s)) (Fintype.card σ) ≤
        Nat.choose (Fintype.card σ + ℓ) (Fintype.card σ)) :
    m * Nat.choose (Fintype.card σ + ℓ) (Fintype.card σ) ≤
      2 * shiftedPartialDim F k ℓ (nwDesignPoly S U c) := by
  classical
  let n := Fintype.card σ
  let Δ := d - k - s
  obtain ⟨U', hU'U, hU'card⟩ := Finset.exists_subset_card_eq hmU
  have hA_ex : ∀ u : ι, ∃ A : Finset σ, u ∈ U' → A ⊆ S u ∧ A.card = k := fun u => by
    by_cases hu : u ∈ U'
    · obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq (by rw [hS.1 u]; omega : k ≤ (S u).card)
      exact ⟨A, fun _ => ⟨hAS, hAc⟩⟩
    · exact ⟨∅, fun h => (hu h).elim⟩
  choose A hA using hA_ex
  let T : ι → Finset σ := fun u => S u \ A u
  let Bset : Finset (σ →₀ ℕ) :=
    (Finset.range (ℓ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
  let indT : ι → (σ →₀ ℕ) := fun u => ∑ j ∈ T u, Finsupp.single j 1
  let M : ι → Finset (σ →₀ ℕ) := fun u => Bset.image (· + indT u)
  have hM_mem : ∀ u ∈ U', ∀ δ ∈ M u,
      MvPolynomial.monomial δ (1 : F) ∈ shiftedPartialSpace F k ℓ (nwDesignPoly S U c) := by
    intro u hu δ hδ
    obtain ⟨β, hβB, rfl⟩ := Finset.mem_image.mp hδ
    obtain ⟨e, he, heq⟩ := Finset.mem_biUnion.mp hβB
    have hβ_deg : β.degree ≤ ℓ := by
      rw [Finsupp.degree_eq_sum, (Finset.mem_finsuppAntidiag.mp heq).1]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    have hderiv := mvHasseDeriv_indicator_nwDesignPoly (R := F) (c := c) hS
      (hU'U hu) (hA u hu).1 (by rw [(hA u hu).2]; exact hsk)
    have hsp := monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace (nwDesignPoly S U c)
      (by rw [sum_single_one_degree, (hA u hu).2]) hβ_deg
    rw [hderiv] at hsp
    have heq_mon : MvPolynomial.monomial (β + indT u) (1 : F) =
        (c u)⁻¹ • (MvPolynomial.monomial β (1 : F) *
          (MvPolynomial.C (c u) * ∏ j ∈ T u, MvPolynomial.X j)) := by
      rw [prod_X_eq_monomial (T u), ← MvPolynomial.smul_eq_C_mul, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ (hc u (hU'U hu)), one_smul, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [heq_mon]
    exact Submodule.smul_mem _ _ hsp
  let M_all : Finset (σ →₀ ℕ) := U'.biUnion M
  have hdim_ge : M_all.card ≤ shiftedPartialDim F k ℓ (nwDesignPoly S U c) := by
    have hind : LinearIndependent F (fun δ : M_all => MvPolynomial.monomial δ.val (1 : F)) := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum δ
      have hcoeff := congrArg (fun p : MvPolynomial σ F => p.coeff δ.val) hsum
      simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        smul_eq_mul, MvPolynomial.coeff_monomial,
        show (0 : MvPolynomial σ F).coeff δ.val = 0 from rfl] at hcoeff
      rw [Finset.sum_eq_single δ
        (fun x _ hxne => by simp [show x.val ≠ δ.val from fun h => hxne (Subtype.ext h)])
        (fun h => (h (Finset.mem_univ δ)).elim)] at hcoeff
      simpa using hcoeff
    let b_sub : M_all → shiftedPartialSpace F k ℓ (nwDesignPoly S U c) := fun δ =>
      ⟨MvPolynomial.monomial δ.val (1 : F), by
        obtain ⟨u, hu, hδu⟩ := Finset.mem_biUnion.mp δ.property
        exact hM_mem u hu δ.val hδu⟩
    exact (Fintype.card_coe M_all).symm.trans_le
      (LinearIndependent.of_comp (shiftedPartialSpace F k ℓ (nwDesignPoly S U c)).subtype
        hind : LinearIndependent F b_sub).fintype_card_le_finrank
  let B := if Δ ≤ ℓ then Nat.choose (n + ℓ - Δ) n else 0
  have hbi := biUnion_card_lower_bound U' M (Nat.choose (n + ℓ) n) B
    (fun u _ => by rw [Finset.card_image_of_injective _ (add_left_injective _),
      card_biUnion_finsuppAntidiag])
    (fun u hu v hv huv => by
      have hTu : (T u).card = d - k := by
        have := hS.1 u
        have := (hA u hu).1
        have := (hA u hu).2
        dsimp only [T]
        finset_card
      have hTv : (T v).card = d - k := by
        have := hS.1 v
        have := (hA v hv).1
        have := (hA v hv).2
        dsimp only [T]
        finset_card
      have hcap : (T u ∩ T v).card ≤ s := by
        have := hS.2 u v huv
        dsimp only [T]
        finset_card
      exact card_shift_inter_le hTu (by finset_card))
  rw [hU'card] at hbi
  have hmB : m * B ≤ Nat.choose (n + ℓ) n := by
    dsimp only [B]
    split_ifs with hΔ
    · exact hcond hΔ
    · simp
  have hm1B : m * (m - 1) * B ≤ m * Nat.choose (n + ℓ) n := by
    calc m * (m - 1) * B = (m - 1) * (m * B) := by ring
      _ ≤ (m - 1) * Nat.choose (n + ℓ) n := Nat.mul_le_mul_left _ hmB
      _ ≤ m * Nat.choose (n + ℓ) n := Nat.mul_le_mul_right _ (Nat.sub_le m 1)
  exact (show m * Nat.choose (n + ℓ) n ≤ 2 * M_all.card by linarith).trans
    (Nat.mul_le_mul_left 2 hdim_ge)

end NWDesignPoly

/-! ### 2. Canonical Reed–Solomon Nisan–Wigderson polynomial `rsDesignPoly` -/

section RSDesignPoly

private def zmodFinEquiv (q : ℕ) [NeZero q] : ZMod q ≃ Fin q where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.val : ZMod q)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- Canonical bijection `Fin d × ZMod q ≃ Fin (d * q)` indexing the `d * q` variables of the
Reed–Solomon design polynomial. -/
private def rsVarEquiv (q d : ℕ) [NeZero q] : Fin d × ZMod q ≃ Fin (d * q) :=
  (Equiv.prodCongr (Equiv.refl (Fin d)) (zmodFinEquiv q)).trans finProdFinEquiv

/-- The Reed–Solomon design `Cslib.rsDesign q d k` transported to `Fin (d * q)`. -/
noncomputable def rsDesignFin (q d k : ℕ) [NeZero q] (c : Fin k → ZMod q) :
    Finset (Fin (d * q)) :=
  (rsDesign q d k c).map (rsVarEquiv q d).toEmbedding

theorem isDesign_rsDesignFin {q d k : ℕ} [Fact q.Prime] (hd : d ≤ q) :
    IsDesign (rsDesignFin q d k) d (k - 1) := by
  have hRS := isDesign_rsDesign (q := q) (m := d) (k := k) hd
  refine ⟨fun c => by rw [rsDesignFin, Finset.card_map, hRS.1 c], fun c c' hne => ?_⟩
  rw [rsDesignFin, rsDesignFin, ← Finset.map_inter, Finset.card_map]
  exact hRS.2 c c' hne

/-- The canonical multilinear Nisan–Wigderson polynomial `NW_{q, d, k}` over any commutative
semiring `R` in `d * q` variables, summing the `q ^ k` degree-`d` monomials of
`rsDesignFin q d k`. -/
noncomputable def rsDesignPoly (R : Type*) [CommSemiring R] (q d k : ℕ) [NeZero q] :
    MvPolynomial (Fin (d * q)) R :=
  nwDesignPoly (rsDesignFin q d k) Finset.univ (fun _ => (1 : R))

end RSDesignPoly

/-! ### 3. Elementary binomial ratio estimates and explicit depth-four lower bounds -/

section KayalBounds

private theorem succ_mul_choose_add_eq (b n : ℕ) :
    (b + 1) * Nat.choose (b + n + 1) n = (b + n + 1) * Nat.choose (b + n) n := by
  have h1 : (b + n + 1).choose n = (b + n + 1).choose (b + 1) := by
    rw [← Nat.choose_symm (by omega : b + 1 ≤ b + n + 1), show b + n + 1 - (b + 1) = n by omega]
  have h2 : (b + n).choose n = (b + n).choose b := by
    rw [← Nat.choose_symm (by omega : b ≤ b + n), show b + n - b = n by omega]
  have hrec := Nat.choose_succ_right_eq (b + n) b
  rw [show b + n - b = n by omega] at hrec
  rw [h1, h2, Nat.choose_succ_succ (b + n) b]
  simp only [Nat.succ_eq_add_one] at hrec ⊢
  linarith

private theorem choose_add_sub_mul_pow_le {n ℓ Δ : ℕ} (hΔ : Δ ≤ ℓ) :
    Nat.choose (n + ℓ - Δ) n * (n + ℓ) ^ Δ ≤ Nat.choose (n + ℓ) n * ℓ ^ Δ := by
  induction Δ with
  | zero => simp
  | succ Δ ih =>
    have hΔ' : Δ ≤ ℓ := Nat.le_of_succ_le hΔ
    have hchoose_id : (n + ℓ - Δ) * Nat.choose (n + ℓ - (Δ + 1)) n =
        (ℓ - Δ) * Nat.choose (n + ℓ - Δ) n := by
      have hid := succ_mul_choose_add_eq (ℓ - (Δ + 1)) n
      rw [show ℓ - (Δ + 1) + 1 = ℓ - Δ by omega,
        show ℓ - (Δ + 1) + n + 1 = n + ℓ - Δ by omega,
        show ℓ - (Δ + 1) + n = n + ℓ - (Δ + 1) by omega] at hid
      exact hid.symm
    have hcross : (n + ℓ) * (ℓ - Δ) ≤ (n + ℓ - Δ) * ℓ := by
      have hΔnl : Δ ≤ n + ℓ := by omega
      zify [hΔ', hΔnl]; nlinarith
    have hmul : (n + ℓ - Δ) * (Nat.choose (n + ℓ - (Δ + 1)) n * (n + ℓ) ^ (Δ + 1)) ≤
        (n + ℓ - Δ) * (Nat.choose (n + ℓ) n * ℓ ^ (Δ + 1)) := by
      calc
        _ = ((n + ℓ - Δ) * Nat.choose (n + ℓ - (Δ + 1)) n) * (n + ℓ) ^ Δ * (n + ℓ) := by
              rw [pow_succ]; ring
        _ = (ℓ - Δ) * (Nat.choose (n + ℓ - Δ) n * (n + ℓ) ^ Δ) * (n + ℓ) := by
              rw [hchoose_id]; ring
        _ ≤ (ℓ - Δ) * (Nat.choose (n + ℓ) n * ℓ ^ Δ) * (n + ℓ) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ih hΔ'))
        _ = Nat.choose (n + ℓ) n * ℓ ^ Δ * ((n + ℓ) * (ℓ - Δ)) := by ring
        _ ≤ Nat.choose (n + ℓ) n * ℓ ^ Δ * ((n + ℓ - Δ) * ℓ) := Nat.mul_le_mul_left _ hcross
        _ = (n + ℓ - Δ) * (Nat.choose (n + ℓ) n * ℓ ^ (Δ + 1)) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

private theorem choose_add_add_mul_pow_le (n ℓ M : ℕ) :
    Nat.choose (n + ℓ + M) n * ℓ ^ M ≤ Nat.choose (n + ℓ) n * (n + ℓ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hchoose_id : (ℓ + M + 1) * Nat.choose (n + ℓ + M + 1) n =
        (n + ℓ + M + 1) * Nat.choose (n + ℓ + M) n := by
      have hid := succ_mul_choose_add_eq (ℓ + M) n
      rwa [show ℓ + M + n + 1 = n + ℓ + M + 1 by omega,
        show ℓ + M + n = n + ℓ + M by omega] at hid
    have hmul : (ℓ + M + 1) * (Nat.choose (n + ℓ + (M + 1)) n * ℓ ^ (M + 1)) ≤
        (ℓ + M + 1) * (Nat.choose (n + ℓ) n * (n + ℓ) ^ (M + 1)) := by
      calc
        _ = ((ℓ + M + 1) * Nat.choose (n + ℓ + M + 1) n) * ℓ ^ M * ℓ := by
              rw [show n + ℓ + (M + 1) = n + ℓ + M + 1 by omega, pow_succ]; ring
        _ = (n + ℓ + M + 1) * (Nat.choose (n + ℓ + M) n * ℓ ^ M) * ℓ := by rw [hchoose_id]; ring
        _ ≤ (n + ℓ + M + 1) * (Nat.choose (n + ℓ) n * (n + ℓ) ^ M) * ℓ :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
        _ = Nat.choose (n + ℓ) n * (n + ℓ) ^ M * ((n + ℓ + M + 1) * ℓ) := by ring
        _ ≤ Nat.choose (n + ℓ) n * (n + ℓ) ^ M * ((n + ℓ) * (ℓ + M + 1)) :=
              Nat.mul_le_mul_left _ (by nlinarith)
        _ = (ℓ + M + 1) * (Nat.choose (n + ℓ) n * (n + ℓ) ^ (M + 1)) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

private theorem pow_succ_ge_two_mul {t : ℕ} (ht : 1 ≤ t) : 2 * t ^ t ≤ (t + 1) ^ t := by
  rw [add_pow]
  have hsub : {t - 1, t} ⊆ Finset.range (t + 1) := fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
    rcases hj with rfl | rfl <;> omega
  have hsum := Finset.sum_le_sum_of_subset (f := fun j => t ^ j * 1 ^ (t - j) * t.choose j) hsub
  rw [Finset.sum_pair (by omega : t - 1 ≠ t)] at hsum
  have ht1 : t ^ (t - 1) * 1 ^ (t - (t - 1)) * t.choose (t - 1) = t ^ t := by
    have hch : t.choose (t - 1) = t := by
      simpa using (Nat.choose_symm ht).trans (Nat.choose_one_right t)
    rw [one_pow, mul_one, hch, ← pow_succ, Nat.sub_add_cancel ht]
  have ht2 : t ^ t * 1 ^ (t - t) * t.choose t = t ^ t := by simp
  rw [ht1, ht2] at hsum
  simpa [two_mul] using hsum

private theorem pow_le_three_mul (t : ℕ) : (t + 1) ^ (t - 1) ≤ 3 * t ^ (t - 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · decide
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hstep : (t + 1 : ℝ) / t ≤ Real.exp (1 / t) := by
    rw [add_div, div_self htR.ne', add_comm]
    exact Real.add_one_le_exp (1 / (t : ℝ))
  have hdiv : ((t + 1 : ℝ) / t) ^ (t - 1) ≤ 3 := calc
    ((t + 1 : ℝ) / t) ^ (t - 1) ≤ Real.exp (1 / t) ^ (t - 1) :=
      pow_le_pow_left₀ (by positivity) hstep (t - 1)
    _ = Real.exp (((t - 1 : ℕ) : ℝ) * (1 / t)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
        rw [mul_one_div, div_le_one htR]; exact_mod_cast Nat.sub_le t 1)
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [div_pow, div_le_iff₀ (pow_pos htR (t - 1))] at hdiv
  exact_mod_cast hdiv

private theorem rsDesignPoly_gamma_ge_at_tn {F : Type*} [Field F]
    {q d k t : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) * Nat.choose (d * q + t * (d * q)) (d * q) ≤
      2 * shiftedPartialDim F k (t * (d * q)) (rsDesignPoly F q d k) := by
  let n := d * q
  let Δ := d + 1 - 2 * k
  let m := min (q ^ k) (2 ^ (Δ / t))
  have hcardU : m ≤ (Finset.univ : Finset (Fin k → ZMod q)).card := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact min_le_left _ _
  have hcond : d - k - (k - 1) ≤ t * n →
      m * Nat.choose (Fintype.card (Fin n) + t * n - (d - k - (k - 1))) (Fintype.card (Fin n)) ≤
        Nat.choose (Fintype.card (Fin n) + t * n) (Fintype.card (Fin n)) := by
    intro hΔle
    rw [Fintype.card_fin n]
    rw [show d - k - (k - 1) = Δ by omega] at hΔle ⊢
    have hdiv : t * (Δ / t) ≤ Δ := Nat.mul_div_le Δ t
    have hpow_t : 2 ^ (Δ / t) * t ^ Δ ≤ (t + 1) ^ Δ := calc
      2 ^ (Δ / t) * t ^ Δ = (2 * t ^ t) ^ (Δ / t) * t ^ (Δ - t * (Δ / t)) := by
          rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' hdiv]
      _ ≤ ((t + 1) ^ t) ^ (Δ / t) * (t + 1) ^ (Δ - t * (Δ / t)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (pow_succ_ge_two_mul ht) _)
            (Nat.pow_le_pow_left (Nat.le_succ t) _)
      _ = (t + 1) ^ Δ := by rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hdiv]
    have hpow_ge : 2 ^ (Δ / t) * (t * n) ^ Δ ≤ (n + t * n) ^ Δ := by
      rw [show n + t * n = (t + 1) * n by ring, mul_pow (t + 1) n Δ, mul_pow t n Δ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hpow_t
    have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) (Fact.out : q.Prime).pos
    have hmain : (n + t * n) ^ Δ * (m * Nat.choose (n + t * n - Δ) n) ≤
        (n + t * n) ^ Δ * Nat.choose (n + t * n) n := calc
      _ = m * (Nat.choose (n + t * n - Δ) n * (n + t * n) ^ Δ) := by ring
      _ ≤ 2 ^ (Δ / t) * (Nat.choose (n + t * n) n * (t * n) ^ Δ) :=
          Nat.mul_le_mul (min_le_right _ _) (choose_add_sub_mul_pow_le hΔle)
      _ = Nat.choose (n + t * n) n * (2 ^ (Δ / t) * (t * n) ^ Δ) := by ring
      _ ≤ Nat.choose (n + t * n) n * (n + t * n) ^ Δ := Nat.mul_le_mul_left _ hpow_ge
      _ = (n + t * n) ^ Δ * Nat.choose (n + t * n) n := by ring
    exact Nat.le_of_mul_le_mul_left hmain (Nat.one_le_pow Δ (n + t * n) (by omega))
  simpa only [Fintype.card_fin, rsDesignPoly, m, n, Δ] using
    nwDesignPoly_shiftedPartialDim_ge (F := F) (isDesign_rsDesignFin hd) (fun _ _ => one_ne_zero)
      (by omega) (by omega) hcardU hcond

private theorem choose_tn_shift_le_three_pow {n t k : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    Nat.choose (n + (t * n + k * (t - 1))) n ≤ 3 ^ k * Nat.choose (n + t * n) n := by
  have hpow : (n + t * n) ^ (k * (t - 1)) ≤ 3 ^ k * (t * n) ^ (k * (t - 1)) := by
    have h3 : (t + 1) ^ (k * (t - 1)) ≤ 3 ^ k * t ^ (k * (t - 1)) := by
      rw [mul_comm k (t - 1), pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (pow_le_three_mul t) k
    rw [show n + t * n = (t + 1) * n by ring, mul_pow, mul_pow]
    exact (Nat.mul_le_mul_right _ h3).trans_eq (by ring)
  have hmul : (t * n) ^ (k * (t - 1)) * Nat.choose (n + (t * n + k * (t - 1))) n ≤
      (t * n) ^ (k * (t - 1)) * (3 ^ k * Nat.choose (n + t * n) n) := calc
    _ = Nat.choose (n + t * n + k * (t - 1)) n * (t * n) ^ (k * (t - 1)) := by rw [add_assoc]; ring
    _ ≤ Nat.choose (n + t * n) n * (n + t * n) ^ (k * (t - 1)) :=
        choose_add_add_mul_pow_le n (t * n) (k * (t - 1))
    _ ≤ Nat.choose (n + t * n) n * (3 ^ k * (t * n) ^ (k * (t - 1))) := Nat.mul_le_mul_left _ hpow
    _ = (t * n) ^ (k * (t - 1)) * (3 ^ k * Nat.choose (n + t * n) n) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.one_le_pow _ _ (Nat.mul_pos ht hn))

private theorem design_lower_bound_of_shiftedPartialDim_le {F : Type*} [Field F]
    {q d k t M : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1)
    (hub : shiftedPartialDim F k (t * (d * q)) (rsDesignPoly F q d k) ≤
      M * Nat.choose (d * q + (t * (d * q) + k * (t - 1))) (d * q)) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * M := by
  let n := d * q
  have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) (Fact.out : q.Prime).pos
  have hub2 : shiftedPartialDim F k (t * n) (rsDesignPoly F q d k) ≤
      M * (3 ^ k * Nat.choose (n + t * n) n) :=
    hub.trans (Nat.mul_le_mul_left _ (choose_tn_shift_le_three_pow ht hn_pos))
  have hmain : Nat.choose (n + t * n) n * min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤
      Nat.choose (n + t * n) n * (2 * 3 ^ k * M) := calc
    _ = min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) * Nat.choose (n + t * n) n := by ring
    _ ≤ 2 * shiftedPartialDim F k (t * n) (rsDesignPoly F q d k) :=
        rsDesignPoly_gamma_ge_at_tn (F := F) hd ht hk h2k
    _ ≤ 2 * (M * (3 ^ k * Nat.choose (n + t * n) n)) := Nat.mul_le_mul_left 2 hub2
    _ = Nat.choose (n + t * n) n * (2 * 3 ^ k * M) := by ring
  exact Nat.le_of_mul_le_mul_left hmain (Nat.choose_pos (Nat.le_add_right n (t * n)))

/-- **Kayal's exponential lower bound for sums of powers**: over any field `F` of arbitrary
characteristic, for any prime `q ≥ d`, `t ≥ 1`, `k ≥ 1`, and `2 * k ≤ d + 1`, any representation of
`rsDesignPoly F q d k` as `∑ i ∈ s, c i • Q i ^ m i` with `(Q i).totalDegree ≤ t` requires
`min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * s.card`. -/
theorem kayal_sum_pow_lower_bound {F : Type*} [Field F] {ι : Type*}
    {q d k t : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1)
    (s : Finset ι) (c : ι → F) (Q : ι → MvPolynomial (Fin (d * q)) F) (m : ι → ℕ)
    (hQ : ∀ i ∈ s, (Q i).totalDegree ≤ t)
    (hrep : rsDesignPoly F q d k = ∑ i ∈ s, c i • Q i ^ m i) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * s.card := by
  have hub := shiftedPartialDim_sum_pow_le s c Q m hQ k (t * (d * q))
  rw [← hrep, Fintype.card_fin] at hub
  exact design_lower_bound_of_shiftedPartialDim_le hd ht hk h2k hub

/-- **Explicit depth-four `ΣΠΣΠ^{[t]}` lower bound** for sums of bounded-fan-in products over any
field `F`: if `rsDesignPoly F q d k = ∑ i ∈ s, c i • (L i).prod` with at most `a` factors of
degree `≤ t`, then `min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * choose a k * s.card`. -/
theorem nwDesignPoly_sigmaPiSigmaPi_lower_bound {F : Type*} [Field F] {ι : Type*}
    {q d a k t : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (hka : k ≤ a)
    (h2k : 2 * k ≤ d + 1) (s : Finset ι) (c : ι → F) (L : ι → List (MvPolynomial (Fin (d * q)) F))
    (ha : ∀ i ∈ s, (L i).length ≤ a) (hdeg : ∀ i ∈ s, ∀ Q ∈ L i, Q.totalDegree ≤ t)
    (hrep : rsDesignPoly F q d k = ∑ i ∈ s, c i • (L i).prod) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * Nat.choose a k * s.card := by
  have hub := shiftedPartialDim_sum_prod_le s c L ha hdeg hka (t * (d * q))
  rw [← hrep, Fintype.card_fin] at hub
  exact (design_lower_bound_of_shiftedPartialDim_le hd ht hk h2k hub).trans_eq (by ring)

/-- **Explicit border depth-four `ΣΠΣΠ^{[t]}` formula lower bound** over any field `F`: if an
`SPFormula` `C` over `F⸨X⸩` of `productDepth ≤ 2`, bottom product fan-in `≤ t`, and
`formalDegree ≤ D` border-approximates `rsDesignPoly F q d k`, then
`min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t))` is bounded by
`2 * 3 ^ k * choose (2 * D / (t + 1) + 1) k * C.nodeCount`. -/
theorem nwDesignPoly_border_spFormula_depth4_lower_bound {F : Type*} [Field F]
    {q d D k t : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1)
    (hka : k ≤ 2 * D / (t + 1) + 1) {C : SPFormula F⸨X⸩ (d * q)}
    (hdepth : SPFormula.productDepth C ≤ 2) (hbot : SPFormula.HasBottomProdFanInLe t C)
    (hdeg : SPFormula.formalDegree C ≤ D)
    (happrox : Approximates (SPFormula.polynomial C) (rsDesignPoly F q d k)) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤
      2 * 3 ^ k * Nat.choose (2 * D / (t + 1) + 1) k * C.nodeCount := by
  have hub := SPFormula.border_shiftedPartialDim_le
    (K := F) (n := d * q) (ℓ := t * (d * q)) ht hdepth hbot hdeg hka happrox
  exact (design_lower_bound_of_shiftedPartialDim_le hd ht hk h2k hub).trans_eq (by ring)

/-- **Explicit exact depth-four `ΣΠΣΠ^{[t]}` formula lower bound** over any field `F`. -/
theorem nwDesignPoly_spFormula_depth4_lower_bound {F : Type*} [Field F]
    {q d D k t : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1)
    (hka : k ≤ 2 * D / (t + 1) + 1) {C : SPFormula F (d * q)}
    (hdepth : SPFormula.productDepth C ≤ 2) (hbot : SPFormula.HasBottomProdFanInLe t C)
    (hdeg : SPFormula.formalDegree C ≤ D)
    (hpoly : SPFormula.polynomial C = rsDesignPoly F q d k) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤
      2 * 3 ^ k * Nat.choose (2 * D / (t + 1) + 1) k * C.nodeCount := by
  have hub := SPFormula.shiftedPartialDim_le_depth4
    (K := F) (n := d * q) (ℓ := t * (d * q)) ht hdepth hbot hdeg hka
  rw [hpoly] at hub
  exact (design_lower_bound_of_shiftedPartialDim_le hd ht hk h2k hub).trans_eq (by ring)

end KayalBounds

/-! ### 4. Asymptotic superpolynomial and subexponential depth-four lower bounds -/

section Asymptotics

private theorem two_pow_le_of_explicit_depth4_bound {q d k t M : ℕ}
    (hd1 : 1 ≤ d) (hq_lo : 100 * d ≤ q) (ht : 1 ≤ t)
    (hk_def : k = d / (4 * t * (Nat.log 2 (6 * d) + 3))) (hk1 : 1 ≤ k)
    (hlb : min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤
      2 * 3 ^ k * Nat.choose (2 * d / (t + 1) + 1) k * M) :
    2 ^ k ≤ M := by
  let L := Nat.log 2 (6 * d) + 1
  have hk_mul : 4 * t * (L + 2) * k ≤ d := by
    rw [hk_def]; exact Nat.mul_div_le d (4 * t * (Nat.log 2 (6 * d) + 3))
  have hk_4t : 4 * t * k ≤ d :=
    (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ L + 2)).trans (by linarith)
  have h3ch : 3 ^ k * Nat.choose (2 * d / (t + 1) + 1) k ≤ (6 * d) ^ k := by
    have hdiv : 2 * d / (t + 1) ≤ d :=
      (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
    calc
      3 ^ k * Nat.choose (2 * d / (t + 1) + 1) k
        ≤ 3 ^ k * (2 * d) ^ k := Nat.mul_le_mul_left _
            ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) k))
      _ = (6 * d) ^ k := by rw [← mul_pow]; ring_nf
  have hbranch1 : 2 ^ (k + 1) * (6 * d) ^ k ≤ q ^ k := calc
    2 ^ (k + 1) * (6 * d) ^ k
      ≤ 2 ^ (4 * k) * (6 * d) ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (2 ^ 4 * (6 * d)) ^ k := by rw [pow_mul, ← mul_pow]
    _ ≤ q ^ k := Nat.pow_le_pow_left (by omega) k
  have hbranch2 : 2 ^ (k + 1) * (6 * d) ^ k ≤ 2 ^ ((d + 1 - 2 * k) / t) := by
    have h6dk : (6 * d) ^ k ≤ 2 ^ (k * L) :=
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (b := 2) (by decide) (6 * d)).le k).trans_eq
        (by rw [← pow_mul, mul_comm])
    have hkl : k * L + 2 * k ≤ d / (4 * t) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
    have hΔt : d / (2 * t) ≤ (d + 1 - 2 * k) / t := by
      have ht1 : 4 * 1 * k ≤ 4 * t * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 ht)
      calc d / (2 * t) ≤ (2 * (d + 1 - 2 * k)) / (2 * t) := Nat.div_le_div_right (by omega)
        _ = (d + 1 - 2 * k) / t := Nat.mul_div_mul_left _ _ (by omega)
    have hhalf : 2 * (d / (4 * t)) ≤ d / (2 * t) := (Nat.le_div_iff_mul_le (by positivity)).mpr
      (by calc 2 * (d / (4 * t)) * (2 * t) = (4 * t) * (d / (4 * t)) := by ring
          _ ≤ d := Nat.mul_div_le d (4 * t))
    calc
      2 ^ (k + 1) * (6 * d) ^ k ≤ 2 ^ (k + 1) * 2 ^ (k * L) := Nat.mul_le_mul_left _ h6dk
      _ = 2 ^ (k + 1 + k * L) := by rw [← pow_add]
      _ ≤ 2 ^ ((d + 1 - 2 * k) / t) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcmp : 2 * (6 * d) ^ k * 2 ^ k ≤ 2 * (6 * d) ^ k * M := calc
    2 * (6 * d) ^ k * 2 ^ k = 2 ^ (k + 1) * (6 * d) ^ k := by rw [pow_succ]; ring
    _ ≤ min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) := le_min hbranch1 hbranch2
    _ ≤ 2 * 3 ^ k * Nat.choose (2 * d / (t + 1) + 1) k * M := hlb
    _ ≤ 2 * (6 * d) ^ k * M := by
        rw [mul_assoc 2 (3 ^ k)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h3ch)
  exact Nat.le_of_mul_le_mul_left hcmp (by positivity)

private theorem k_depth4_admissible {d k t : ℕ} (ht : 1 ≤ t)
    (hk_def : k = d / (4 * t * (Nat.log 2 (6 * d) + 3))) :
    2 * k ≤ d + 1 ∧ k ≤ 2 * d / (t + 1) + 1 := by
  have hk_4t : 4 * t * k ≤ d := by
    have hmul : 4 * t * (Nat.log 2 (6 * d) + 3) * k ≤ d := by rw [hk_def]; exact Nat.mul_div_le d _
    exact (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ Nat.log 2 (6 * d) + 3)).trans (by linarith)
  have ht1 : 4 * 1 * k ≤ 4 * t * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 ht)
  have hdiv : k ≤ 2 * d / (t + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  exact ⟨by omega, by omega⟩

private theorem border_spFormula_nodeCount_ge_two_pow {F : Type*} [Field F]
    {q d k t : ℕ} [Fact q.Prime] (hd1 : 1 ≤ d) (hq_lo : 100 * d ≤ q) (ht : 1 ≤ t)
    (hk_def : k = d / (4 * t * (Nat.log 2 (6 * d) + 3))) (hk1 : 1 ≤ k)
    {C : SPFormula F⸨X⸩ (d * q)}
    (hdepth : SPFormula.productDepth C ≤ 2) (hbot : SPFormula.HasBottomProdFanInLe t C)
    (hdeg : SPFormula.formalDegree C ≤ d)
    (happrox : Approximates (SPFormula.polynomial C) (rsDesignPoly F q d k)) :
    2 ^ k ≤ C.nodeCount := by
  have ⟨h2k, hka⟩ := k_depth4_admissible ht hk_def
  exact two_pow_le_of_explicit_depth4_bound hd1 hq_lo ht hk_def hk1
    (nwDesignPoly_border_spFormula_depth4_lower_bound (by omega) ht hk1 h2k hka
      hdepth hbot hdeg happrox)

private theorem spFormula_nodeCount_ge_two_pow {F : Type*} [Field F]
    {q d k t : ℕ} [Fact q.Prime] (hd1 : 1 ≤ d) (hq_lo : 100 * d ≤ q) (ht : 1 ≤ t)
    (hk_def : k = d / (4 * t * (Nat.log 2 (6 * d) + 3))) (hk1 : 1 ≤ k)
    {C : SPFormula F (d * q)}
    (hdepth : SPFormula.productDepth C ≤ 2) (hbot : SPFormula.HasBottomProdFanInLe t C)
    (hdeg : SPFormula.formalDegree C ≤ d)
    (hpoly : SPFormula.polynomial C = rsDesignPoly F q d k) :
    2 ^ k ≤ C.nodeCount := by
  have ⟨h2k, hka⟩ := k_depth4_admissible ht hk_def
  exact two_pow_le_of_explicit_depth4_bound hd1 hq_lo ht hk_def hk1
    (nwDesignPoly_spFormula_depth4_lower_bound (by omega) ht hk1 h2k hka
      hdepth hbot hdeg hpoly)

private theorem log_two_add_three_le_rpow {d : ℕ} {η : ℝ} (hd : 1 ≤ d) (hη : 0 < η) (hη1 : η ≤ 1) :
    (Nat.log 2 (6 * d) + 3 : ℝ) ≤ (12 / η + 3) * (d : ℝ) ^ η := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog2 : (Nat.log 2 (6 * d) : ℝ) ≤ Real.log (6 * d) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (6 * d) : ℝ) ≤ (6 * d : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hle := Real.log_le_log (by positivity) hpow
    rw [Real.log_rpow (by norm_num)] at hle
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hle
  have hlog2_pos : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h6dη : (6 * (d : ℝ)) ^ η ≤ 6 * (d : ℝ) ^ η := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1).trans_eq (Real.rpow_one 6))
      (by positivity)
  have hdiv_le : Real.log (6 * (d : ℝ)) / Real.log 2 ≤ ((6 * (d : ℝ)) ^ η / η) / (1 / 2) :=
    div_le_div₀ (by positivity) (Real.log_le_rpow_div (by positivity) hη) (by norm_num) hlog2_pos
  have hdη : (1 : ℝ) ≤ (d : ℝ) ^ η := Real.one_le_rpow hd_real hη.le
  calc
    (Nat.log 2 (6 * d) + 3 : ℝ)
      ≤ Real.log (6 * d) / Real.log 2 + 3 := by linarith
    _ ≤ ((6 * (d : ℝ)) ^ η / η) / (1 / 2) + 3 * (d : ℝ) ^ η := by linarith
    _ = 2 * ((6 * (d : ℝ)) ^ η / η) + 3 * (d : ℝ) ^ η := by ring
    _ ≤ 2 * (6 * (d : ℝ) ^ η / η) + 3 * (d : ℝ) ^ η := by gcongr
    _ = (12 / η + 3) * (d : ℝ) ^ η := by ring

private theorem eventually_mul_log_pow_four_lt_self (A : ℕ) :
    ∀ᶠ d in Filter.atTop, A * (Nat.log 2 d + 10) ^ 4 < d := by
  have hpow := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually (Filter.eventually_gt_atTop ((A : ℝ) * 106 ^ 4))
  filter_upwards [hpow, Filter.eventually_ge_atTop 1] with d hMd hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h1 : (Nat.log 2 d + 10 : ℝ) ≤ 106 * (d : ℝ) ^ (1 / 8 : ℝ) := by
    have hlog := log_two_add_three_le_rpow (d := d) hd1 (η := 1 / 8) (by norm_num) (by norm_num)
    have hmono : Nat.log 2 d ≤ Nat.log 2 (6 * d) := Nat.log_mono_right (by omega)
    have hd18 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 8 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hd1) (by norm_num)
    cast_linarith
  have hreal : ((A * (Nat.log 2 d + 10) ^ 4 : ℕ) : ℝ) < (d : ℝ) := by
    dsimp only [Function.comp_apply] at hMd
    push_cast
    calc
      (A : ℝ) * ((Nat.log 2 d : ℝ) + 10) ^ 4
        ≤ (A : ℝ) * (106 * (d : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := by gcongr
      _ = (A : ℝ) * 106 ^ 4 * ((d : ℝ) ^ (1 / 8 : ℝ)) ^ (4 : ℕ) := by rw [mul_pow]; ring
      _ = (A : ℝ) * 106 ^ 4 * (d : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((d : ℝ) ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hd_pos.le]; norm_num
      _ < (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = (d : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
  exact_mod_cast hreal

private theorem eventually_pow_lt_two_pow_k (c : ℕ) (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_sqrt : ∀ᶠ d in Filter.atTop, t d ≤ Nat.sqrt d) :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
      1 ≤ d ∧ 1 ≤ k ∧ ∀ q, q ≤ 200 * d → (d * q) ^ c < 2 ^ k := by
  have hbig := eventually_mul_log_pow_four_lt_self ((16 * c + 32) ^ 2)
  filter_upwards [ht_sqrt, hbig, Filter.eventually_ge_atTop 10] with d hts hlog hd10
  let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
  have hL_le : Nat.log 2 (6 * d) + 3 ≤ Nat.log 2 d + 10 := by
    have hlt : 6 * d < 2 ^ (Nat.log 2 d + 4) := calc
      6 * d < 8 * d := by omega
      _ < 8 * 2 ^ (Nat.log 2 d + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) d) (by decide)
      _ = 2 ^ (Nat.log 2 d + 4) := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; ring_nf
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
    omega
  have hk_bound : 2 * c * (Nat.log 2 (200 * d ^ 2) + 2) + 1 ≤ k := by
    have hn_log : Nat.log 2 (200 * d ^ 2) + 2 ≤ 2 * (Nat.log 2 d + 10) := by
      have hlt : 200 * d ^ 2 < 2 ^ (2 * Nat.log 2 d + 10) := calc
        200 * d ^ 2 < 256 * d ^ 2 := by nlinarith
        _ < 256 * (2 ^ (Nat.log 2 d + 1)) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) d) (by decide)) (by decide)
        _ = 2 ^ (2 * Nat.log 2 d + 10) := by
            rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul, ← pow_add]; congr 1; omega
      have := (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr hlt
      omega
    have hmul_lt_sqrt : (16 * c + 32) * (Nat.log 2 d + 10) ^ 2 ≤ Nat.sqrt d :=
      Nat.le_sqrt.mpr (by calc _ = (16 * c + 32) ^ 2 * (Nat.log 2 d + 10) ^ 4 := by ring
          _ ≤ d := hlog.le)
    have hprod_le_d :
        (4 * t d * (Nat.log 2 (6 * d) + 3)) * (2 * c * (Nat.log 2 (200 * d ^ 2) + 2) + 1) ≤ d := by
      have hA : 2 * c * (Nat.log 2 (200 * d ^ 2) + 2) + 1 ≤ (4 * c + 8) * (Nat.log 2 d + 10) := by
        nlinarith [hn_log]
      calc
        _ ≤ (4 * Nat.sqrt d * (Nat.log 2 d + 10)) * ((4 * c + 8) * (Nat.log 2 d + 10)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hts) hL_le) hA
        _ = Nat.sqrt d * ((16 * c + 32) * (Nat.log 2 d + 10) ^ 2) := by ring
        _ ≤ Nat.sqrt d * Nat.sqrt d := Nat.mul_le_mul_left _ hmul_lt_sqrt
        _ ≤ d := Nat.sqrt_le d
    have hden_pos : 0 < 4 * t d * (Nat.log 2 (6 * d) + 3) := by have := ht1 d; positivity
    exact (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hprod_le_d)
  refine ⟨by omega, le_trans (Nat.le_add_left 1 _) hk_bound, fun q hq_hi => ?_⟩
  have hn_le : d * q ≤ 2 ^ (Nat.log 2 (200 * d ^ 2) + 1) :=
    ((Nat.mul_le_mul_left d hq_hi).trans_eq (by ring)).trans
      (Nat.lt_pow_succ_log_self (by decide) (200 * d ^ 2)).le
  calc
    (d * q) ^ c ≤ (2 ^ (Nat.log 2 (200 * d ^ 2) + 1)) ^ c := Nat.pow_le_pow_left hn_le c
    _ = 2 ^ ((Nat.log 2 (200 * d ^ 2) + 1) * c) := by rw [← pow_mul]
    _ < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by nlinarith [hk_bound])

/-- **Asymptotic superpolynomial border depth-four `ΣΠΣΠ^{[t]}` lower bound** over any field `F`:
for any exponent `c : ℕ` and bottom product fan-in schedule `1 ≤ t(d) ≤ √d`, for all sufficiently
large `d` and every prime `q ∈ [100 * d, 200 * d]` (existing for every `d ≥ 1` by Bertrand's
postulate), every `SPFormula` over `F⸨X⸩` in `n = d * q` variables of `productDepth ≤ 2`, bottom
product fan-in `≤ t(d)`, and `formalDegree ≤ d` border-approximating `rsDesignPoly F q d k`
(with `k = d / (4 * t d * (Nat.log 2 (6 * d) + 3))`) has `(d * q) ^ c < C.nodeCount`. -/
theorem eventually_pow_lt_border_spFormula_depth4_nwDesignPoly {F : Type*} [Field F]
    (c : ℕ) (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_sqrt : ∀ᶠ d in Filter.atTop, t d ≤ Nat.sqrt d) :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
      1 ≤ k ∧
      ∀ (q : ℕ) [Fact q.Prime], 100 * d ≤ q → q ≤ 200 * d →
        ∀ (C : SPFormula F⸨X⸩ (d * q)),
          SPFormula.productDepth C ≤ 2 → SPFormula.HasBottomProdFanInLe (t d) C →
          SPFormula.formalDegree C ≤ d →
          Approximates (SPFormula.polynomial C) (rsDesignPoly F q d k) →
          (d * q) ^ c < C.nodeCount := by
  filter_upwards [eventually_pow_lt_two_pow_k c t ht1 ht_sqrt] with d ⟨hd1, hk1, hlt⟩
  exact ⟨hk1, fun q _ hq_lo hq_hi C hdepth hbot hdeg happrox =>
    (hlt q hq_hi).trans_le
      (border_spFormula_nodeCount_ge_two_pow hd1 hq_lo (ht1 d) rfl hk1 hdepth hbot hdeg happrox)⟩

/-- **Asymptotic superpolynomial exact depth-four `ΣΠΣΠ^{[t]}` lower bound** over any field `F`. -/
theorem eventually_pow_lt_spFormula_depth4_nwDesignPoly {F : Type*} [Field F]
    (c : ℕ) (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_sqrt : ∀ᶠ d in Filter.atTop, t d ≤ Nat.sqrt d) :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
      1 ≤ k ∧
      ∀ (q : ℕ) [Fact q.Prime], 100 * d ≤ q → q ≤ 200 * d →
        ∀ (C : SPFormula F (d * q)),
          SPFormula.productDepth C ≤ 2 → SPFormula.HasBottomProdFanInLe (t d) C →
          SPFormula.formalDegree C ≤ d →
          SPFormula.polynomial C = rsDesignPoly F q d k →
          (d * q) ^ c < C.nodeCount := by
  filter_upwards [eventually_pow_lt_two_pow_k c t ht1 ht_sqrt] with d ⟨hd1, hk1, hlt⟩
  exact ⟨hk1, fun q _ hq_lo hq_hi C hdepth hbot hdeg hpoly =>
    (hlt q hq_hi).trans_le
      (spFormula_nodeCount_ge_two_pow hd1 hq_lo (ht1 d) rfl hk1 hdepth hbot hdeg hpoly)⟩

private theorem eventually_rpow_le_two_pow_k
    {ε δ C₀ : ℝ} (hε0 : 0 ≤ ε) (hC₀ : 0 < C₀) (hδ0 : 0 < δ) (hδε : δ < 1 / 2 - ε)
    (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_ub : ∀ᶠ d in Filter.atTop, (t d : ℝ) ≤ C₀ * (d : ℝ) ^ (2 * ε)) :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
      1 ≤ d ∧ 1 ≤ k ∧
      ∀ q, q ≤ 200 * d → (2 : ℝ) ^ (((d * q : ℕ) : ℝ) ^ δ) ≤ ((2 ^ k : ℕ) : ℝ) := by
  let η : ℝ := (1 / 2 - ε - δ) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  let α : ℝ := 1 - 2 * ε - η
  have hα_pos : 0 < α - 2 * δ := by dsimp only [η, α]; linarith
  let M : ℝ := 8 * C₀ * (12 / η + 3) * ((200 : ℝ) ^ δ + 1)
  have hpow_big : ∀ᶠ d : ℕ in Filter.atTop, M ≤ (d : ℝ) ^ (α - 2 * δ) :=
    ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop M)
  filter_upwards [ht_ub, hpow_big, Filter.eventually_ge_atTop 10] with d htd hMd hd10
  let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let D_nat := 4 * t d * (Nat.log 2 (6 * d) + 3)
  have hD_pos : 0 < D_nat := by have := ht1 d; positivity
  have hD_le : (D_nat : ℝ) ≤ 4 * C₀ * (12 / η + 3) * (d : ℝ) ^ (2 * ε + η) := by
    have hlog_nat : ((Nat.log 2 (6 * d) + 3 : ℕ) : ℝ) ≤ (12 / η + 3) * (d : ℝ) ^ η := by
      push_cast; exact log_two_add_three_le_rpow (by omega) hη (by dsimp only [η]; linarith)
    rw [show (D_nat : ℝ) = 4 * (t d : ℝ) * ((Nat.log 2 (6 * d) + 3 : ℕ) : ℝ) by simp [D_nat]]
    calc
      _ ≤ 4 * (C₀ * (d : ℝ) ^ (2 * ε)) * ((12 / η + 3) * (d : ℝ) ^ η) := by gcongr
      _ = 4 * C₀ * (12 / η + 3) * ((d : ℝ) ^ (2 * ε) * (d : ℝ) ^ η) := by ring
      _ = 4 * C₀ * (12 / η + 3) * (d : ℝ) ^ (2 * ε + η) := by rw [← Real.rpow_add hd_pos]
  have hd_α_lt : (d : ℝ) ^ α < 4 * C₀ * (12 / η + 3) * ((k : ℝ) + 1) := by
    have hd_lt_mul : d < D_nat * (k + 1) := by
      have := Nat.mod_lt d hD_pos
      have hdiv : D_nat * k + d % D_nat = d := Nat.div_add_mod d D_nat
      nlinarith
    have hlt : (d : ℝ) ^ (2 * ε + η) * (d : ℝ) ^ α <
        (d : ℝ) ^ (2 * ε + η) * (4 * C₀ * (12 / η + 3) * ((k : ℝ) + 1)) := by
      rw [← Real.rpow_add hd_pos, show (2 * ε + η) + α = 1 by dsimp only [α]; ring, Real.rpow_one]
      have hd_nat : (d : ℝ) < (D_nat : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hd_lt_mul
      exact hd_nat.trans_le ((mul_le_mul_of_nonneg_right hD_le (by positivity)).trans_eq (by ring))
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have h200_le_k : (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) + 1 < (k : ℝ) := by
    have hM_mul : 4 * C₀ * (12 / η + 3) * (2 * ((200 : ℝ) ^ δ + 1) * (d : ℝ) ^ (2 * δ)) ≤
        (d : ℝ) ^ α := by
      rw [show (d : ℝ) ^ α = (d : ℝ) ^ (α - 2 * δ) * (d : ℝ) ^ (2 * δ) by
          rw [← Real.rpow_add hd_pos, show α - 2 * δ + 2 * δ = α by ring],
        show 4 * C₀ * (12 / η + 3) * (2 * ((200 : ℝ) ^ δ + 1) * (d : ℝ) ^ (2 * δ)) =
          M * (d : ℝ) ^ (2 * δ) by dsimp only [M]; ring]
      exact mul_le_mul_of_nonneg_right hMd (by positivity)
    have hmid := lt_of_mul_lt_mul_left (hM_mul.trans_lt hd_α_lt) (by positivity)
    have hd2δ : (1 : ℝ) ≤ (d : ℝ) ^ (2 * δ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ d)) (by linarith)
    have h200δ : (1 : ℝ) ≤ (200 : ℝ) ^ δ := Real.one_le_rpow (by norm_num) hδ0.le
    nlinarith
  have hk1 : 1 ≤ k := by
    have hnn : (0 : ℝ) ≤ (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) := by positivity
    exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by linarith)
  refine ⟨by omega, hk1, fun q hq_hi => ?_⟩
  have hn_rpow_le : ((d * q : ℕ) : ℝ) ^ δ ≤ (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) := by
    have hn_real : ((d * q : ℕ) : ℝ) ≤ 200 * (d : ℝ) ^ 2 := by
      exact_mod_cast (Nat.mul_le_mul_left d hq_hi).trans_eq (by ring)
    calc
      ((d * q : ℕ) : ℝ) ^ δ ≤ (200 * (d : ℝ) ^ 2) ^ δ :=
        Real.rpow_le_rpow (by positivity) hn_real hδ0.le
      _ = (200 : ℝ) ^ δ * ((d : ℝ) ^ 2) ^ δ := Real.mul_rpow (by norm_num) (by positivity)
      _ = (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) := by
        rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le]; norm_num
  have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
    (show ((d * q : ℕ) : ℝ) ^ δ ≤ (k : ℝ) by linarith)
  rw [Real.rpow_natCast] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- **Asymptotic subexponential border depth-four `ΣΠΣΠ^{[t]}` lower bound** over every field `F`:
for any `0 ≤ ε < 1 / 2`, `0 < δ < 1 / 2 - ε`, and bottom product fan-in schedule
`1 ≤ t(d) ≤ C₀ * d ^ (2 * ε)` (covering fixed constant `t` at `ε = 0`), for all sufficiently large
`d` and every prime `q ∈ [100 * d, 200 * d]`, every depth-four `SPFormula` over `F⸨X⸩` in
`n = d * q` variables of bottom fan-in `≤ t(d)` and `formalDegree ≤ d` border-approximating
`rsDesignPoly F q d k` satisfies `(2 : ℝ) ^ ((n : ℝ) ^ δ) ≤ (C.nodeCount : ℝ)`. -/
theorem eventually_two_pow_le_border_spFormula_depth4_nwDesignPoly {F : Type*} [Field F]
    {ε δ C₀ : ℝ} (hε0 : 0 ≤ ε) (hC₀ : 0 < C₀) (hδ0 : 0 < δ) (hδε : δ < 1 / 2 - ε)
    (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_ub : ∀ᶠ d in Filter.atTop, (t d : ℝ) ≤ C₀ * (d : ℝ) ^ (2 * ε)) :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
      1 ≤ k ∧
      ∀ (q : ℕ) [Fact q.Prime], 100 * d ≤ q → q ≤ 200 * d →
        ∀ (C : SPFormula F⸨X⸩ (d * q)),
          SPFormula.productDepth C ≤ 2 → SPFormula.HasBottomProdFanInLe (t d) C →
          SPFormula.formalDegree C ≤ d →
          Approximates (SPFormula.polynomial C) (rsDesignPoly F q d k) →
          (2 : ℝ) ^ (((d * q : ℕ) : ℝ) ^ δ) ≤ (C.nodeCount : ℝ) := by
  filter_upwards [eventually_rpow_le_two_pow_k hε0 hC₀ hδ0 hδε t ht1 ht_ub]
    with d ⟨hd1, hk1, hle⟩
  exact ⟨hk1, fun q _ hq_lo hq_hi C hdepth hbot hdeg happrox =>
    (hle q hq_hi).trans (by exact_mod_cast
      border_spFormula_nodeCount_ge_two_pow hd1 hq_lo (ht1 d) rfl hk1 hdepth hbot hdeg happrox)⟩

/-- **Asymptotic subexponential exact depth-four `ΣΠΣΠ^{[t]}` lower bound** over every field `F`. -/
theorem eventually_two_pow_le_spFormula_depth4_nwDesignPoly {F : Type*} [Field F]
    {ε δ C₀ : ℝ} (hε0 : 0 ≤ ε) (hC₀ : 0 < C₀) (hδ0 : 0 < δ) (hδε : δ < 1 / 2 - ε)
    (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_ub : ∀ᶠ d in Filter.atTop, (t d : ℝ) ≤ C₀ * (d : ℝ) ^ (2 * ε)) :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
      1 ≤ k ∧
      ∀ (q : ℕ) [Fact q.Prime], 100 * d ≤ q → q ≤ 200 * d →
        ∀ (C : SPFormula F (d * q)),
          SPFormula.productDepth C ≤ 2 → SPFormula.HasBottomProdFanInLe (t d) C →
          SPFormula.formalDegree C ≤ d →
          SPFormula.polynomial C = rsDesignPoly F q d k →
          (2 : ℝ) ^ (((d * q : ℕ) : ℝ) ^ δ) ≤ (C.nodeCount : ℝ) := by
  filter_upwards [eventually_rpow_le_two_pow_k hε0 hC₀ hδ0 hδε t ht1 ht_ub]
    with d ⟨hd1, hk1, hle⟩
  exact ⟨hk1, fun q _ hq_lo hq_hi C hdepth hbot hdeg hpoly =>
    (hle q hq_hi).trans (by exact_mod_cast
      spFormula_nodeCount_ge_two_pow hd1 hq_lo (ht1 d) rfl hk1 hdepth hbot hdeg hpoly)⟩

end Asymptotics

end Cslib.Circuits.Arithmetic
