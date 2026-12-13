/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArcsinSeries
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Foundations.BooleanAnalysis.LongCode
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.BooleanAnalysis.NoiseSensitivityInfluence
import CslibFrontier.Foundations.BooleanAnalysis.Unate
import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp global Peres bounds and finite-dimension optimality of majority

This module sharpens Peres's noise-sensitivity theorem for linear threshold functions
(`BitString.IsPTF 1`) [Peres2004] [ODonnell2014] and characterizes when the majority function
maximizes noise sensitivity on a fixed number of bits.

## Main results

* **Part A (Exact central-binomial Peres bound):**
  `Cslib.BitString.totalInfluence_majority_eq_card_mul_centralBinom`,
  `Cslib.BitString.IsUnate.totalInfluence_le_card_mul_centralBinom`
  [O'Donnell, Exercise 2.5(b) and Theorem 2.33][ODonnell2014],
  `Cslib.BitString.IsPTF.noiseSensitivity_inv_le_centralBinom`, and
  `Cslib.BitString.IsPTF.noiseSensitivity_le_centralBinom_floor` [Peres2004].
* **Part B (Sharp global constants on `[0, 1 / 2]`):**
  `Cslib.BitString.noiseSensitivity_div_antitone`,
  `Cslib.BitString.IsPTF.le_levelWeight_zero_add_mul_levelWeight_one`
  [LatalaOleszkiewicz1994] [ODonnell2014],
  `Cslib.BitString.IsPTF.noiseSensitivity_le_one_add_two_mul_div_four`,
  `Cslib.BitString.IsPTF.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul`
  (improving `√(3 / 2)` to `5 * √7 / 16`), and
  `Cslib.BitString.inv_sqrt_two_le_of_forall_isPTF_one_noiseSensitivity_le`.
* **Part C (Finite-dimension majority optimality and counterexamples):**
  `Cslib.BitString.noiseSensitivity_le_majority_one`,
  `Cslib.BitString.noiseSensitivity_le_majority_three`,
  `Cslib.BitString.noiseSensitivity_majority_even_lt_dictator`,
  `Cslib.BitString.weightedMajorityCounterexample`,
  `Cslib.BitString.isPTF_one_weightedMajorityCounterexample`,
  `Cslib.BitString.levelWeight_one_majority_sub_weightedMajorityCounterexample`,
  `Cslib.BitString.noiseSensitivity_weightedMajorityCounterexample_one_sub_majority`,
  `Cslib.BitString.exists_noiseSensitivity_majority_lt_weightedMajorityCounterexample`, and
  `Cslib.BitString.not_exists_universal_maximizer_isPTF_one`.

## References

* [R. Latała, K. Oleszkiewicz, *On the best constant in the Khinchin–Kahane
  inequality*][LatalaOleszkiewicz1994]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [Y. Peres, *Noise stability of weighted majority*][Peres2004]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section Helpers

private theorem monotone_of_forall_update_false_le_true {ι : Type*} [Finite ι] [DecidableEq ι]
    {h : (ι → Bool) → Bool} (hh : ∀ x i, h (update x i false) ≤ h (update x i true)) :
    Monotone h := by
  cases nonempty_fintype ι
  intro x y hxy
  have haux : ∀ S : Finset ι, ∀ u : ι → Bool, u ≤ y →
      (∀ i, u i ≠ y i → i ∈ S) → h u ≤ h y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u _ hS
      rw [show u = y from funext fun i => by_contra fun hne => notMem_empty i (hS i hne)]
    | insert i S hi ih =>
      intro u huy hS
      by_cases hui : u i = y i
      · exact ih u huy fun j hj => (mem_insert.1 (hS j hj)).resolve_left fun hji => hj (hji ▸ hui)
      · have ⟨huf, hyt⟩ : u i = false ∧ y i = true := by
          have h1 : u i ≤ y i := huy i
          cases hu : u i <;> cases hy : y i <;>
            first | exact ⟨rfl, rfl⟩ | exact absurd (hu.trans hy.symm) hui |
              (rw [hu, hy] at h1; exact absurd h1 (by decide))
        have hstep : h u ≤ h (update u i true) := by
          conv_lhs => rw [show u = update u i false from
            funext fun j => by by_cases hji : j = i <;> simp [hji, huf]]
          exact hh u i
        have hle' : update u i true ≤ y := fun j => by
          by_cases hji : j = i <;> simp [hji, hyt, huy j]
        refine hstep.trans (ih (update u i true) hle' fun j hj => ?_)
        have hji : j ≠ i := fun h => by subst h; simp [hyt] at hj
        exact (mem_insert.1 (hS j (by simpa [hji] using hj))).resolve_left hji
  exact haux univ x hxy fun i _ => mem_univ i

private theorem IsUnate.exists_monotone_comp_add {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} (hg : IsUnate g) : ∃ z : ι → Bool, Monotone fun x => g (x + z) := by
  classical
  let z : ι → Bool := fun i => decide (¬ ∀ x, g (update x i false) ≤ g (update x i true))
  refine ⟨z, monotone_of_forall_update_false_le_true fun x i => ?_⟩
  have hupd (b : Bool) : update x i b + z = update (x + z) i (b ^^ z i) := funext fun j => by
    by_cases hji : j = i
    · subst hji; simp [Pi.add_apply, Bool.add_eq_xor]
    · simp [hji]
  rw [hupd false, hupd true]
  by_cases hpos : ∀ y, g (update y i false) ≤ g (update y i true)
  · have hz : z i = false := decide_eq_false (not_not.2 hpos)
    rw [hz, Bool.false_xor, Bool.true_xor]; exact hpos _
  · have hz : z i = true := decide_eq_true hpos
    rw [hz, Bool.false_xor, Bool.true_xor]; exact (hg i).resolve_left hpos _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sq_fourierCoeff_comp_add (g : (ι → Bool) → Bool) (z : ι → Bool) (S : Finset ι) :
    fourierCoeff (fun x => signVal (g (x + z))) S ^ 2 =
      fourierCoeff (fun x => signVal (g x)) S ^ 2 := by
  rw [fourierCoeff_comp_add (fun x => signVal (g x)) z S, mul_pow, sq, chi_mul_self, one_mul]

private theorem totalInfluence_comp_add (g : (ι → Bool) → Bool) (z : ι → Bool) :
    totalInfluence (fun x => signVal (g (x + z))) = totalInfluence (fun x => signVal (g x)) := by
  simp only [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, sq_fourierCoeff_comp_add]

private theorem noiseSensitivity_comp_add (δ : ℝ) (g : (ι → Bool) → Bool) (z : ι → Bool) :
    noiseSensitivity δ (fun x => g (x + z)) = noiseSensitivity δ g := by
  simp only [noiseSensitivity_eq_sum, sq_fourierCoeff_comp_add]

private theorem totalInfluence_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → ℝ) :
    totalInfluence (fun y : ι → Bool => g fun j => y (e.symm j)) = totalInfluence g := by
  simp only [totalInfluence, influence_comp_arrowCongr]
  exact Equiv.sum_comp e fun j => influence j g

private theorem choose_two_mul_sub_one_div_pow (s : ℕ) :
    ((2 * s + 1).choose s : ℝ) / 2 ^ (2 * s + 1) =
      ((2 * (s + 1)).choose (s + 1) : ℝ) / 4 ^ (s + 1) := by
  have hch : (2 * (s + 1)).choose (s + 1) = 2 * (2 * s + 1).choose s := by
    have h1 := show (2 * (s + 1)).choose (s + 1) =
        (2 * s + 1).choose s + (2 * s + 1).choose (s + 1) from
      (show 2 * (s + 1) = (2 * s + 1) + 1 by omega) ▸ Nat.choose_succ_succ (2 * s + 1) s
    have h2 : (2 * s + 1).choose (s + 1) = (2 * s + 1).choose s := by
      rw [← Nat.choose_symm (by omega : s ≤ 2 * s + 1), show 2 * s + 1 - s = s + 1 by omega]
    omega
  have hpow : (4 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ (2 * s + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (s + 1) = (2 * s + 1) + 1 by omega,
      pow_succ]; ring
  rw [hch, hpow]; push_cast; field_simp

private theorem two_mul_add_two_mul_centralBinom_div_four_pow (k : ℕ) :
    (2 * (k : ℝ) + 2) * (((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1)) =
      (2 * (k : ℝ) + 1) * (((2 * k).choose k : ℝ) / 4 ^ k) := by
  have h := Real.centralBinom_div_four_pow_succ k
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  rw [h]; field_simp

private theorem centralBinom_div_four_pow_mul_sqrt_antitone :
    Antitone fun k : ℕ => (((2 * k).choose k : ℝ) / 4 ^ k) * √(2 * (k : ℝ) + 1) := by
  refine antitone_nat_of_succ_le fun k => ?_
  set c : ℕ → ℝ := fun j => ((2 * j).choose j : ℝ) / 4 ^ j
  have hrel : c (k + 1) = (2 * (k : ℝ) + 1) / (2 * k + 2) * c k := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (2 * (k : ℝ) + 2) ≠ 0), mul_comm]
    exact two_mul_add_two_mul_centralBinom_div_four_pow k
  have hsq : (c (k + 1) * √(2 * ((k + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
      (c k * √(2 * (k : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hrel,
      mul_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    push_cast
    have hpoly : (2 * (k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 3) ≤
        (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [mul_le_mul_of_nonneg_left hpoly (sq_nonneg (c k))]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

private theorem one_sub_pow_eq_mul_geom_sum (r : ℝ) (k : ℕ) :
    1 - r ^ k = (1 - r) * ∑ j ∈ range k, r ^ j := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ← ih, pow_succ]; ring

end Helpers

/-! ### Part A: Sharp unate influence and exact central-binomial Peres bound -/

/-- **Exact total influence of majority** [O'Donnell, Theorem 2.33 and Theorem 5.19][ODonnell2014]:
for every `m : ℕ`, `I[Maj_m] = m * C(2 ⌊m / 2⌋, ⌊m / 2⌋) / 4 ^ ⌊m / 2⌋`. -/
theorem totalInfluence_majority_eq_card_mul_centralBinom (m : ℕ) :
    totalInfluence (fun x : BitString m => signVal (majority m x)) =
      (m : ℝ) * ((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2) := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · cases r with
    | zero => simp [totalInfluence]
    | succ s =>
      rw [show 2 * (s + 1) / 2 = s + 1 by omega]
      have hderiv (i : Fin (2 * (s + 1))) (x : BitString (2 * (s + 1))) :
          derivative i (fun y => signVal (majority (2 * (s + 1)) y)) x =
            if #{l ∈ univ.erase i | x l = true} = s then 1 else 0 := by
        have ht : weight (update x i true) = weight (update x i false) + 1 := by
          rw [← weight_update_true (x := update x i false) (i := i) (by simp), update_idem]
        rw [derivative, card_filter_erase_eq_weight_update_false, majority, threshold_apply,
          threshold_apply, ht, show (2 * (s + 1) + 1) / 2 = s + 1 by omega]
        simp only [signVal, decide_eq_true_eq]
        split_ifs <;> first | omega | norm_num
      have hinf (i : Fin (2 * (s + 1))) :
          influence i (fun y : BitString (2 * (s + 1)) => signVal (majority (2 * (s + 1)) y)) =
            ((2 * (s + 1)).choose (s + 1) : ℝ) / 4 ^ (s + 1) := by
        rw [influence]
        have hsq (x : BitString (2 * (s + 1))) :
            derivative i (fun y => signVal (majority (2 * (s + 1)) y)) x ^ 2 =
              if #{l ∈ univ.erase i | x l = true} = s then 1 else 0 := by
          rw [hderiv i x]; split_ifs <;> norm_num
        simp only [hsq]
        rw [expect_ite_card_filter_eq, card_erase_of_mem (mem_univ i), card_univ,
          Fintype.card_fin, show 2 * (s + 1) - 1 = 2 * s + 1 by omega]
        exact choose_two_mul_sub_one_div_pow s
      simp only [totalInfluence, hinf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_assoc]
  · rw [show (2 * r + 1) / 2 = r by omega,
      totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone monotone_majority]
    simp only [fourierCoeff_signVal_majority_singleton, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_assoc]

/-- **Sharp total influence bound for unate Boolean functions**
[O'Donnell, Exercise 2.5(b) and Theorem 2.33][ODonnell2014]: every unate Boolean function on `ι`
has total influence at most `I[Maj_{|ι|}] = |ι| * C(2 ⌊|ι| / 2⌋, ⌊|ι| / 2⌋) / 4 ^ ⌊|ι| / 2⌋`. -/
theorem IsUnate.totalInfluence_le_card_mul_centralBinom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} (hg : IsUnate g) :
    totalInfluence (fun x => signVal (g x)) ≤
      (Fintype.card ι : ℝ) * ((2 * (Fintype.card ι / 2)).choose (Fintype.card ι / 2) : ℝ) /
        4 ^ (Fintype.card ι / 2) := by
  obtain ⟨z, hz⟩ := hg.exists_monotone_comp_add
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let h : BooleanFunction (Fintype.card ι) := fun y => g ((fun i => y (e i)) + z)
  have hh : Monotone h := fun _ _ hy => hz fun i => hy (e i)
  have hcomp : (fun x : ι → Bool => signVal (g (x + z))) =
      fun x => signVal (h fun j => x (e.symm j)) :=
    funext fun x => by simp only [h, Equiv.symm_apply_apply]
  calc totalInfluence (fun x => signVal (g x))
      = totalInfluence (fun x => signVal (g (x + z))) := (totalInfluence_comp_add g z).symm
    _ = totalInfluence (fun x => signVal (h fun j => x (e.symm j))) := by rw [hcomp]
    _ = totalInfluence (fun y => signVal (h y)) :=
        totalInfluence_comp_arrowCongr e fun y => signVal (h y)
    _ ≤ totalInfluence (fun y => signVal (majority (Fintype.card ι) y)) :=
        totalInfluence_le_majority_of_monotone hh
    _ = _ := totalInfluence_majority_eq_card_mul_centralBinom (Fintype.card ι)

/-- **Exact central-binomial Peres bound at `δ = 1 / m`** [Peres2004] [ODonnell2014]: every linear
threshold function `f` satisfies `NS_{1/m}[f] ≤ C(2 ⌊m / 2⌋, ⌊m / 2⌋) / 4 ^ ⌊m / 2⌋` for `m ≥ 1`. -/
theorem IsPTF.noiseSensitivity_inv_le_centralBinom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) {m : ℕ} (hm : 1 ≤ m) :
    noiseSensitivity (m : ℝ)⁻¹ f ≤ ((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2) := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [noiseSensitivity_inv_eq_expect_totalInfluence _ _ (by omega)]
  have hbound (z : ι → Bool) (π : ι → Fin m) :
      totalInfluence (fun w : Fin m → Bool => signVal (f (z + fun i => w (π i)))) ≤
        (m : ℝ) * ((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2) := by
    simpa only [Fintype.card_fin] using
      (hf.comp_add_comp z π).isUnate.totalInfluence_le_card_mul_centralBinom
  calc (m : ℝ)⁻¹ * 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
        totalInfluence (fun w : Fin m → Bool => signVal (f (z + fun i => w (π i))))
      ≤ (m : ℝ)⁻¹ * ((m : ℝ) * ((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2)) :=
        mul_le_mul_of_nonneg_left
          (expect_le univ_nonempty fun z _ => expect_le univ_nonempty fun π _ => hbound z π)
          (inv_nonneg.2 hmpos.le)
    _ = ((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2) := by
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul]

/-- **Exact central-binomial Peres bound with floor** [Peres2004] [ODonnell2014]: for every linear
threshold function `f` and `0 < δ ≤ 1 / 2`,
`NS_δ[f] ≤ C(2 ⌊⌊1 / δ⌋ / 2⌋, ⌊⌊1 / δ⌋ / 2⌋) / 4 ^ ⌊⌊1 / δ⌋ / 2⌋`. -/
theorem IsPTF.noiseSensitivity_le_centralBinom_floor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤
      ((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2) := by
  set m := ⌊δ⁻¹⌋₊
  have hm2 : 2 ≤ m := Nat.le_floor (by rw [Nat.cast_ofNat, le_inv_comm₀ two_pos hδ]; linarith)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hδm : δ ≤ (m : ℝ)⁻¹ := (le_inv_comm₀ hδ hmpos).2 (Nat.floor_le (inv_nonneg.2 hδ.le))
  have hm_half : (m : ℝ)⁻¹ ≤ 1 / 2 :=
    one_div (2 : ℝ) ▸ inv_anti₀ two_pos (by exact_mod_cast hm2)
  exact (noiseSensitivity_mono hδm hm_half f).trans
    (hf.noiseSensitivity_inv_le_centralBinom (by omega))

/-! ### Part B: Sharp global constants for all `δ ∈ [0, 1 / 2]` -/

/-- **Sublinearity of noise sensitivity on `(0, 1 / 2]`**: for every Boolean function `f`,
`δ ↦ NS_δ[f] / δ` is antitone on `(0, 1 / 2]`. -/
theorem noiseSensitivity_div_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (h₁₂ : δ₁ ≤ δ₂) (hδ₂ : δ₂ ≤ 1 / 2) :
    noiseSensitivity δ₂ f / δ₂ ≤ noiseSensitivity δ₁ f / δ₁ := by
  have hδ₂_pos : 0 < δ₂ := hδ₁.trans_le h₁₂
  rw [noiseSensitivity_eq_sum, noiseSensitivity_eq_sum, sum_div, sum_div]
  refine sum_le_sum fun S _ => ?_
  have hterm (δ : ℝ) (hδ : 0 < δ) :
      (1 - (1 - 2 * δ) ^ #S) / 2 * fourierCoeff (fun x => signVal (f x)) S ^ 2 / δ =
        (∑ j ∈ range #S, (1 - 2 * δ) ^ j) * fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
    have hfac := one_sub_pow_eq_mul_geom_sum (1 - 2 * δ) #S
    rw [show 1 - (1 - 2 * δ) = 2 * δ by ring] at hfac
    rw [hfac]; field_simp
  rw [hterm δ₂ hδ₂_pos, hterm δ₁ hδ₁]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum fun j _ => pow_le_pow_left₀ (by linarith) (by linarith) j) (sq_nonneg _)

/-- **Weighted Szarek–Fourier level-`≤ 1` bound for linear threshold functions**
[LatalaOleszkiewicz1994] [ODonnell2014]: every linear threshold function `f` (balanced or
unbalanced) satisfies `ρ / 2 ≤ W^0[f] + ρ * W^1[f]` for all `ρ ∈ [0, 1]`. -/
theorem IsPTF.le_levelWeight_zero_add_mul_levelWeight_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ / 2 ≤
      levelWeight 0 (fun x => signVal (f x)) + ρ * levelWeight 1 (fun x => signVal (f x)) := by
  rcases hρ0.eq_or_lt with rfl | hρ_pos
  · simp only [zero_div, zero_mul, add_zero]; exact levelWeight_nonneg 0 _
  obtain ⟨ℓ, hℓT, hpos⟩ := hf
  have hℓdeg : ℓ ∈ lowDegree ℝ ι 1 := mem_lowDegree_iff_fourierCoeff_eq_zero.2 fun S hS =>
    hℓT S fun h => (mem_filter.1 h).2.not_gt hS
  have hKK := expect_sq_le_two_mul_expect_abs_sq_of_mem_lowDegree_one hℓdeg
  have hℓsq_pos : 0 < 𝔼 x, ℓ x ^ 2 :=
    Fintype.expect_sq_pos fun h => (hpos 0).ne' (by rw [h, Pi.zero_apply, mul_zero])
  have hsplit : ({S : Finset ι | #S ≤ 1} : Finset (Finset ι)) =
      insert ∅ (univ.image fun i : ι => ({i} : Finset ι)) := by
    ext S; simp [Nat.le_one_iff_eq_zero_or_eq_one, card_eq_one, eq_comm]
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set b : ℝ := fourierCoeff ℓ ∅
  set a : ι → ℝ := fun i => fourierCoeff ℓ {i}
  have hinner : 𝔼 x, |ℓ x| = fourierCoeff F ∅ * b + ∑ i, fourierCoeff F {i} * a i := by
    rw [expect_congr rfl fun x _ => (signVal_mul_eq_abs (fun y => (hpos y).le) x).symm,
      expect_mul_eq_sum_of_fourierCoeff_eq_zero hℓT F, hsplit, sum_insert (by simp),
      sum_image fun _ _ _ _ h => singleton_injective h]
  have hnorm : 𝔼 x, ℓ x ^ 2 = b ^ 2 + ∑ i, a i ^ 2 := by
    have hsq : 𝔼 x, ℓ x ^ 2 = ∑ S ∈ ({S : Finset ι | #S ≤ 1} : Finset (Finset ι)),
        fourierCoeff ℓ S ^ 2 := by
      simpa only [sq] using expect_mul_eq_sum_of_fourierCoeff_eq_zero hℓT ℓ
    rw [hsq, hsplit, sum_insert (by simp), sum_image fun _ _ _ _ h => singleton_injective h]
  let u : Option ι → ℝ := fun o => o.elim (fourierCoeff F ∅) fun i => √ρ * fourierCoeff F {i}
  let v : Option ι → ℝ := fun o => o.elim b fun i => (√ρ)⁻¹ * a i
  have hsρ_pos : 0 < √ρ := Real.sqrt_pos.2 hρ_pos
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Option ι)) u v
  have huv : ∑ o : Option ι, u o * v o = 𝔼 x, |ℓ x| := by
    rw [Fintype.sum_option, hinner]; simp only [u, v, Option.elim_none, Option.elim_some]
    congr 1; refine sum_congr rfl fun i _ => ?_
    calc √ρ * fourierCoeff F {i} * ((√ρ)⁻¹ * a i)
        = (√ρ * (√ρ)⁻¹) * (fourierCoeff F {i} * a i) := by ring
      _ = fourierCoeff F {i} * a i := by rw [mul_inv_cancel₀ hsρ_pos.ne', one_mul]
  have hu2 : ∑ o : Option ι, u o ^ 2 = levelWeight 0 F + ρ * levelWeight 1 F := by
    rw [Fintype.sum_option, levelWeight_zero, ← fourierCoeff_empty, levelWeight_one, mul_sum]
    simp only [u, Option.elim_none, Option.elim_some, mul_pow, Real.sq_sqrt hρ_pos.le]
  have hv2 : ∑ o : Option ι, v o ^ 2 = b ^ 2 + ρ⁻¹ * ∑ i, a i ^ 2 := by
    rw [Fintype.sum_option, mul_sum]
    simp only [v, Option.elim_none, Option.elim_some, mul_pow, inv_pow, Real.sq_sqrt hρ_pos.le]
  rw [huv, hu2, hv2] at hcs
  set W := levelWeight 0 F + ρ * levelWeight 1 F
  set A := ∑ i, a i ^ 2
  have hW0 : 0 ≤ W := add_nonneg (levelWeight_nonneg 0 F) (mul_nonneg hρ0 (levelWeight_nonneg 1 F))
  have hmul : ρ * (b ^ 2 + A) ≤ 2 * W * (b ^ 2 + A) := by
    have h1 : b ^ 2 + A ≤ 2 * (W * (b ^ 2 + ρ⁻¹ * A)) := by rw [hnorm] at hKK; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hρ_pos.le
    rw [show ρ * (2 * (W * (b ^ 2 + ρ⁻¹ * A))) = 2 * W * (ρ * b ^ 2 + A) by
      field_simp [hρ_pos.ne']] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg b]) (by linarith))
  have h2W : ρ ≤ 2 * W := le_of_mul_le_mul_right hmul (hnorm ▸ hℓsq_pos)
  linarith

/-- **Unbalanced-safe Szarek noise-sensitivity bound for linear threshold functions**
[LatalaOleszkiewicz1994] [ODonnell2014]: every linear threshold function `f` satisfies
`NS_δ[f] ≤ (1 + 2 * δ) / 4` for all `δ ∈ [0, 1 / 2]`. -/
theorem IsPTF.noiseSensitivity_le_one_add_two_mul_div_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤ (1 + 2 * δ) / 4 := by
  set ρ : ℝ := 1 - 2 * δ
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hW_le : levelWeight 0 F + ρ * levelWeight 1 F ≤ noiseStability ρ F := by
    rw [noiseStability_eq_sum_levelWeight]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
    · rw [hcard, levelWeight_eq_zero_of_card_lt (by omega : Fintype.card ι < 1)]; simp
    · have hsub : ({0, 1} : Finset ℕ) ⊆ range (Fintype.card ι + 1) := fun k hk => by
        simp only [mem_insert, mem_singleton] at hk; simp only [mem_range]; omega
      calc levelWeight 0 F + ρ * levelWeight 1 F
          = ∑ k ∈ ({0, 1} : Finset ℕ), ρ ^ k * levelWeight k F := by
            rw [sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, one_mul, pow_one]
        _ ≤ ∑ k ∈ range (Fintype.card ι + 1), ρ ^ k * levelWeight k F :=
            sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
              mul_nonneg (pow_nonneg hρ0 k) (levelWeight_nonneg k F)
  have hlow := (hf.le_levelWeight_zero_add_mul_levelWeight_one hρ0 hρ1).trans hW_le
  rw [noiseSensitivity_eq_noiseStability]
  linarith

/-- **Sharp global Peres bound**: every linear threshold function `f` satisfies
`NS_δ[f] ≤ (5 * √7 / 16) * √δ` for all `δ ∈ [0, 1 / 2]`, sharpening the `√(3 / 2)` global constant
in `CslibFrontier.Foundations.BooleanAnalysis.Peres` [Peres2004] [LatalaOleszkiewicz1994]
[ODonnell2014]. -/
theorem IsPTF.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤ 5 * √7 / 16 * √δ := by
  rcases hδ0.eq_or_lt with rfl | hδ
  · simp
  rcases le_or_gt (1 / 6 : ℝ) δ with hδ6 | hδ6
  · refine (hf.noiseSensitivity_le_one_add_two_mul_div_four hδ.le hδ1).trans ?_
    have hsq : ((1 + 2 * δ) / 4) ^ 2 ≤ (5 * √7 / 16 * √δ) ^ 2 := by
      rw [div_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7),
        Real.sq_sqrt hδ.le]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 6 * δ - 1 by linarith)
        (show (0 : ℝ) ≤ 1 - 2 * δ by linarith)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  · set k : ℕ := ⌊(2 * δ)⁻¹⌋₊
    have h3lt : (3 : ℝ) < (2 * δ)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 3) (by positivity)]; linarith
    have hk3 : 3 ≤ k := Nat.le_floor (by exact_mod_cast h3lt.le)
    have hδ_le_2k : δ ≤ ((2 * k : ℕ) : ℝ)⁻¹ := by
      rw [le_inv_comm₀ hδ (by positivity)]; push_cast
      have := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 * δ)⁻¹))
        zero_le_two
      rw [show (2 : ℝ) * (2 * δ)⁻¹ = δ⁻¹ by field_simp] at this; linarith
    have h2k1_le_δ : ((2 * (k + 1) : ℕ) : ℝ)⁻¹ ≤ δ := by
      rw [inv_le_comm₀ (by positivity) hδ]
      have h2 := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (2 * δ)⁻¹) two_pos
      rw [show (2 : ℝ) * (2 * δ)⁻¹ = δ⁻¹ by field_simp] at h2; push_cast; linarith
    set c : ℕ → ℝ := fun j => ((2 * j).choose j : ℝ) / 4 ^ j
    have hc_k : noiseSensitivity δ f ≤ c k := by
      have hhalf : ((2 * k : ℕ) : ℝ)⁻¹ ≤ 1 / 2 :=
        one_div (2 : ℝ) ▸ inv_anti₀ two_pos (by exact_mod_cast (show 2 ≤ 2 * k by omega))
      simpa only [c, show 2 * k / 2 = k by omega] using
        (noiseSensitivity_mono hδ_le_2k hhalf f).trans
          (hf.noiseSensitivity_inv_le_centralBinom (m := 2 * k) (by omega))
    have hc_k1 : noiseSensitivity δ f ≤ δ * (2 * (k : ℝ) + 1) * c k := by
      have hanti := noiseSensitivity_div_antitone f (by positivity) h2k1_le_δ hδ1
      have hinv := hf.noiseSensitivity_inv_le_centralBinom (m := 2 * (k + 1)) (by omega)
      simp only [show 2 * (k + 1) / 2 = k + 1 by omega] at hinv
      have hdiv : noiseSensitivity δ f / δ ≤ (2 * (k : ℝ) + 1) * c k := by
        refine hanti.trans ?_
        rw [div_inv_eq_mul, mul_comm]
        calc ((2 * (k + 1) : ℕ) : ℝ) * noiseSensitivity ((2 * (k + 1) : ℕ) : ℝ)⁻¹ f
            ≤ ((2 * (k + 1) : ℕ) : ℝ) * c (k + 1) :=
              mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
          _ = (2 * (k : ℝ) + 1) * c k := by
              rw [show ((2 * (k + 1) : ℕ) : ℝ) = 2 * (k : ℝ) + 2 by push_cast; ring]
              exact two_mul_add_two_mul_centralBinom_div_four_pow k
      rw [div_le_iff₀ hδ] at hdiv; linarith
    have hdk : c k * √(2 * (k : ℝ) + 1) ≤ 5 * √7 / 16 := by
      have h : c k * √(2 * (k : ℝ) + 1) ≤ c 3 * √(2 * (3 : ℝ) + 1) := by
        simpa only [Nat.cast_ofNat] using centralBinom_div_four_pow_mul_sqrt_antitone hk3
      have h3 : c 3 * √(2 * (3 : ℝ) + 1) = 5 * √7 / 16 := by
        simp only [c, show (2 * 3).choose 3 = 20 by decide]; norm_num; ring
      exact h.trans_eq h3
    have hroot_bound : noiseSensitivity δ f ≤ c k * √(2 * (k : ℝ) + 1) * √δ := by
      rcases le_total ((2 * (k : ℝ) + 1) * δ) 1 with hle | hge
      · refine hc_k1.trans ?_
        have h1 : δ * (2 * (k : ℝ) + 1) ≤ √(2 * (k : ℝ) + 1) * √δ := by
          refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ.le]
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (k : ℝ) + 1 by positivity) hδ.le]
        have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ c k); linarith
      · refine hc_k.trans ?_
        have h1 : 1 ≤ √(2 * (k : ℝ) + 1) * √δ := by
          refine (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).1 ?_
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ.le]; linarith
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c k); linarith
    exact hroot_bound.trans (mul_le_mul_of_nonneg_right hdk (Real.sqrt_nonneg δ))

/-- **Global constant lower bound**: any universal constant `C` such that `NS_δ[f] ≤ C * √δ` for
all linear threshold functions `f` and all `δ ∈ [0, 1 / 2]` satisfies `(√2)⁻¹ ≤ C`, attained at
`δ = 1 / 2` by the 1-bit dictator [ODonnell2014]. -/
theorem inv_sqrt_two_le_of_forall_isPTF_one_noiseSensitivity_le {C : ℝ}
    (hC : ∀ (n : ℕ) (f : BooleanFunction n), IsPTF 1 f →
      ∀ δ, 0 ≤ δ → δ ≤ 1 / 2 → noiseSensitivity δ f ≤ C * √δ) :
    (√2)⁻¹ ≤ C := by
  let d : BooleanFunction 1 := fun x => false ^^ x 0
  have hd_ns : noiseSensitivity (1 / 2) d = 1 / 2 := by
    rw [noiseSensitivity_eq_noiseStability, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring,
      noiseStability_zero, ← fourierCoeff_empty, fourierCoeff_signVal_xor]; simp
  have hle := hC 1 d (isPTF_one_xor false 0) (1 / 2) (by norm_num) le_rfl
  rw [hd_ns, one_div, Real.sqrt_inv] at hle
  refine le_of_mul_le_mul_right ?_ (inv_pos.2 (Real.sqrt_pos.2 two_pos))
  have hsq : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  simpa only [hsq] using hle

/-! ### Part C: Finite-dimension majority optimality and infinite counterexample family -/

section FiniteDimensionHelpers

private def signInt (b : Bool) : ℤ := if b then -1 else 1
private theorem signInt_cast (b : Bool) : (signInt b : ℝ) = signVal b := by
  cases b <;> norm_num [signInt]

private def b3 (a b c : Bool) : BitString 3 := Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))

private theorem b3_zero (a b c : Bool) : b3 a b c 0 = a := rfl
private theorem b3_one (a b c : Bool) : b3 a b c 1 = b := rfl
private theorem b3_two (a b c : Bool) : b3 a b c 2 = c := rfl

private theorem sum_fin_three_bool (F : BitString 3 → ℝ) :
    ∑ x : BitString 3, F x =
      F (b3 false false false) + F (b3 false false true) +
      F (b3 false true false) + F (b3 false true true) +
      F (b3 true false false) + F (b3 true false true) +
      F (b3 true true false) + F (b3 true true true) := by
  rw [Fin.sum_univ_cons_bool, Fin.sum_univ_cons_bool, Fin.sum_univ_cons_bool,
    Fin.sum_univ_cons_bool, Fin.sum_univ_cons_bool, Fin.sum_univ_cons_bool,
    Fin.sum_univ_cons_bool]
  simp only [Fintype.sum_subsingleton _ Fin.elim0]
  simp only [b3]; ring

private theorem forty_eight_le_monotone_three_sq
    (b0 b1 b2 b3' b4 b5 b6 b7 : Bool)
    (h1 : b0 ≤ b1) (h2 : b0 ≤ b2) (h3 : b0 ≤ b4)
    (h4 : b1 ≤ b3') (h5 : b1 ≤ b5) (h6 : b2 ≤ b3')
    (h7 : b2 ≤ b6) (h8 : b4 ≤ b5) (h9 : b4 ≤ b6)
    (h10 : b3' ≤ b7) (h11 : b5 ≤ b7) (h12 : b6 ≤ b7) :
    (48 : ℤ) ≤
      (signInt b0 + signInt b1 + signInt b2 + signInt b3' +
        signInt b4 + signInt b5 + signInt b6 + signInt b7) ^ 2 +
      (signInt b0 + signInt b1 + signInt b2 + signInt b3' -
        signInt b4 - signInt b5 - signInt b6 - signInt b7) ^ 2 +
      (signInt b0 + signInt b1 - signInt b2 - signInt b3' +
        signInt b4 + signInt b5 - signInt b6 - signInt b7) ^ 2 +
      (signInt b0 - signInt b1 + signInt b2 - signInt b3' +
        signInt b4 - signInt b5 + signInt b6 - signInt b7) ^ 2 := by
  cases b0
  · cases b7
    · cases b3' <;> first | exact absurd h10 (by decide) |
      cases b5 <;> first | exact absurd h11 (by decide) |
      cases b6 <;> first | exact absurd h12 (by decide) |
      cases b1 <;> first | exact absurd h4 (by decide) |
      cases b2 <;> first | exact absurd h6 (by decide) |
      cases b4 <;> first | exact absurd h8 (by decide) | decide
    · revert h4 h5 h6 h7 h8 h9
      cases b1 <;> cases b2 <;> cases b4 <;> cases b3' <;> cases b5 <;> cases b6 <;> decide
  · cases b1 <;> first | exact absurd h1 (by decide) |
    cases b2 <;> first | exact absurd h2 (by decide) |
    cases b4 <;> first | exact absurd h3 (by decide) |
    cases b3' <;> first | exact absurd h4 (by decide) |
    cases b5 <;> first | exact absurd h5 (by decide) |
    cases b6 <;> first | exact absurd h7 (by decide) |
    cases b7 <;> first | exact absurd h10 (by decide) | decide

private theorem three_fourths_le_levelWeight_zero_add_one_of_monotone {h : BooleanFunction 3}
    (hh : Monotone h) :
    3 / 4 ≤ levelWeight 0 (fun x => signVal (h x)) + levelWeight 1 (fun x => signVal (h x)) := by
  have hle {a₁ b₁ c₁ a₂ b₂ c₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
      b3 a₁ b₁ c₁ ≤ b3 a₂ b₂ c₂ := fun i => by fin_cases i <;> assumption
  let c0 := h (b3 false false false); let c1 := h (b3 false false true)
  let c2 := h (b3 false true false);  let c3 := h (b3 false true true)
  let c4 := h (b3 true false false);  let c5 := h (b3 true false true)
  let c6 := h (b3 true true false);   let c7 := h (b3 true true true)
  have hint := forty_eight_le_monotone_three_sq c0 c1 c2 c3 c4 c5 c6 c7
    (hh (hle le_rfl le_rfl (Bool.false_le true))) (hh (hle le_rfl (Bool.false_le true) le_rfl))
    (hh (hle (Bool.false_le true) le_rfl le_rfl)) (hh (hle le_rfl (Bool.false_le true) le_rfl))
    (hh (hle (Bool.false_le true) le_rfl le_rfl)) (hh (hle le_rfl le_rfl (Bool.false_le true)))
    (hh (hle (Bool.false_le true) le_rfl le_rfl)) (hh (hle le_rfl le_rfl (Bool.false_le true)))
    (hh (hle le_rfl (Bool.false_le true) le_rfl)) (hh (hle (Bool.false_le true) le_rfl le_rfl))
    (hh (hle le_rfl (Bool.false_le true) le_rfl)) (hh (hle le_rfl le_rfl (Bool.false_le true)))
  have hreal := Int.cast_le (R := ℝ).2 hint
  simp only [Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_pow, signInt_cast] at hreal
  set H : BitString 3 → ℝ := fun x => signVal (h x)
  have h0 : fourierCoeff H ∅ = (signVal c0 + signVal c1 + signVal c2 + signVal c3 +
      signVal c4 + signVal c5 + signVal c6 + signVal c7) / 8 := by
    rw [fourierCoeff_eq_sum]; simp only [chi_empty, mul_one, Fintype.card_fin, sum_fin_three_bool]
    norm_num [H, c0, c1, c2, c3, c4, c5, c6, c7]
  have h1 : fourierCoeff H {0} = (signVal c0 + signVal c1 + signVal c2 + signVal c3 -
      signVal c4 - signVal c5 - signVal c6 - signVal c7) / 8 := by
    rw [fourierCoeff_eq_sum]; simp only [chi_singleton, Fintype.card_fin, sum_fin_three_bool,
      b3_zero, signVal_false, signVal_true, H, c0, c1, c2, c3, c4, c5, c6, c7]; ring
  have h2 : fourierCoeff H {1} = (signVal c0 + signVal c1 - signVal c2 - signVal c3 +
      signVal c4 + signVal c5 - signVal c6 - signVal c7) / 8 := by
    rw [fourierCoeff_eq_sum]; simp only [chi_singleton, Fintype.card_fin, sum_fin_three_bool,
      b3_one, signVal_false, signVal_true, H, c0, c1, c2, c3, c4, c5, c6, c7]; ring
  have h3 : fourierCoeff H {2} = (signVal c0 - signVal c1 + signVal c2 - signVal c3 +
      signVal c4 - signVal c5 + signVal c6 - signVal c7) / 8 := by
    rw [fourierCoeff_eq_sum]; simp only [chi_singleton, Fintype.card_fin, sum_fin_three_bool,
      b3_two, signVal_false, signVal_true, H, c0, c1, c2, c3, c4, c5, c6, c7]; ring
  rw [levelWeight_zero, ← fourierCoeff_empty, levelWeight_one, Fin.sum_univ_three]
  change 3 / 4 ≤ fourierCoeff H ∅ ^ 2 +
    (fourierCoeff H {0} ^ 2 + fourierCoeff H {1} ^ 2 + fourierCoeff H {2} ^ 2)
  rw [h0, h1, h2, h3]; linarith

private theorem expect_ite_card_filter_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} (hST : Disjoint S T) (a b : ℕ) :
    (𝔼 x : ι → Bool,
      if #{j ∈ S | x j = true} = a ∧ #{j ∈ T | x j = true} = b then (1 : ℝ) else 0) =
      ((#S).choose a : ℝ) / 2 ^ #S * (((#T).choose b : ℝ) / 2 ^ #T) := by
  let f : ({j : ι // j ∈ S} → Bool) → ℝ :=
    fun y => if #{j : {j : ι // j ∈ S} | y j = true} = a then 1 else 0
  let g : ({j : ι // j ∉ S} → Bool) → ℝ :=
    fun z => if #{j : {j : ι // j ∉ S} | j.val ∈ T ∧ z j = true} = b then 1 else 0
  have hS (x : ι → Bool) : #{j ∈ S | x j = true} = #{j : {j : ι // j ∈ S} | x j.val = true} :=
    Finset.card_bij (fun j hj => ⟨j, (mem_filter.1 hj).1⟩)
      (fun j hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j hj => ⟨j.val, mem_filter.2 ⟨j.property, (mem_filter.1 hj).2⟩, Subtype.ext rfl⟩)
  have hT (x : ι → Bool) :
      #{j ∈ T | x j = true} = #{j : {j : ι // j ∉ S} | j.val ∈ T ∧ x j.val = true} :=
    Finset.card_bij (fun j hj => ⟨j, Finset.disjoint_right.1 hST (mem_filter.1 hj).1⟩)
      (fun j hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).1, (mem_filter.1 hj).2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j hj => ⟨j.val, mem_filter.2 (mem_filter.1 hj).2, Subtype.ext rfl⟩)
  have hprod (x : ι → Bool) :
      (if #{j ∈ S | x j = true} = a ∧ #{j ∈ T | x j = true} = b then (1 : ℝ) else 0) =
        f (fun j => x j.val) * g (fun j => x j.val) := by
    simp only [f, g, hS x, hT x]; split_ifs <;> simp_all
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
  have hind : (𝔼 x : ι → Bool, f (fun j => x j.val) * g (fun j => x j.val)) =
      (𝔼 y, f y) * (𝔼 z, g z) := by
    rw [← Fintype.expect_equiv e.symm (fun p => f (fun j => e.symm p j.val) *
      g (fun j => e.symm p j.val)) _ (fun _ => rfl), Fintype.expect_prod_type]
    have hf (y : {j : ι // j ∈ S} → Bool) (z : {j : ι // j ∉ S} → Bool) :
        (fun j : {j : ι // j ∈ S} => e.symm (y, z) j.val) = y :=
      congrArg Prod.fst (e.apply_symm_apply (y, z))
    have hg (y : {j : ι // j ∈ S} → Bool) (z : {j : ι // j ∉ S} → Bool) :
        (fun j : {j : ι // j ∉ S} => e.symm (y, z) j.val) = z :=
      congrArg Prod.snd (e.apply_symm_apply (y, z))
    simp only [hf, hg, ← mul_expect, ← expect_mul]
  have hf_eq : (𝔼 y, f y) = ((#S).choose a : ℝ) / 2 ^ #S := by
    convert (Fintype.expect_restrict_coordinates (p := (· ∈ S)) f).symm.trans
      (by simpa only [f, ← hS] using expect_ite_card_filter_eq S a)
  have hg_eq : (𝔼 z, g z) = ((#T).choose b : ℝ) / 2 ^ #T := by
    convert (Fintype.expect_restrict_coordinates (p := (· ∉ S)) g).symm.trans
      (by simpa only [g, ← hT] using expect_ite_card_filter_eq T b)
  simp only [hprod, hind, hf_eq, hg_eq]

private def sumBoolFun : ∀ {n : ℕ}, (BitString n → ℤ) → ℤ
  | 0, F => F Fin.elim0
  | _ + 1, F =>
      sumBoolFun (fun y => F (Fin.cons false y)) + sumBoolFun (fun y => F (Fin.cons true y))

private theorem sum_eq_sumBoolFun : ∀ {n : ℕ} (F : BitString n → ℤ),
    ∑ x : BitString n, F x = sumBoolFun F
  | 0, F => by simp only [sumBoolFun, Fintype.sum_subsingleton _ Fin.elim0]
  | _ + 1, F => by rw [Fin.sum_univ_cons_bool, sumBoolFun, sum_eq_sumBoolFun, sum_eq_sumBoolFun]

end FiniteDimensionHelpers

/-- **Optimality of majority on 1 bit**: every unate Boolean function on 1 bit has noise
sensitivity at most that of `majority 1` for all `δ ∈ [0, 1 / 2]`. -/
theorem noiseSensitivity_le_majority_one {f : BooleanFunction 1} (hf : IsUnate f)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤ noiseSensitivity δ (majority 1) := by
  have _ := hf; have _ := hδ1
  set ρ : ℝ := 1 - 2 * δ
  have hstab (g : BooleanFunction 1) : noiseStability ρ (fun x => signVal (g x)) =
      levelWeight 0 (fun x => signVal (g x)) + ρ * levelWeight 1 (fun x => signVal (g x)) := by
    rw [noiseStability_eq_sum_levelWeight, Fintype.card_fin, sum_range_succ, sum_range_one,
      pow_zero, one_mul, pow_one]
  have hsum (g : BooleanFunction 1) :
      levelWeight 0 (fun x => signVal (g x)) + levelWeight 1 (fun x => signVal (g x)) = 1 := by
    have h := sum_levelWeight_signVal g; rwa [Fintype.card_fin, sum_range_succ, sum_range_one] at h
  have hmaj : noiseStability ρ (fun x => signVal (majority 1 x)) = ρ := by
    have h0 : levelWeight 0 (fun x => signVal (majority 1 x)) = 0 :=
      levelWeight_signVal_majority_of_even 0 (by decide)
    have h1 := hsum (majority 1); rw [h0, zero_add] at h1
    rw [hstab, h0, h1, zero_add, mul_one]
  have hf_ge : ρ ≤ noiseStability ρ (fun x => signVal (f x)) := by
    rw [hstab]; nlinarith [hsum f, levelWeight_nonneg 0 (fun x => signVal (f x))]
  rw [noiseSensitivity_eq_noiseStability, noiseSensitivity_eq_noiseStability]; linarith

/-- **Optimality of majority on 3 bits**: every unate Boolean function on 3 bits has noise
sensitivity at most that of `majority 3` for all `δ ∈ [0, 1 / 2]`. -/
theorem noiseSensitivity_le_majority_three {f : BooleanFunction 3} (hf : IsUnate f)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤ noiseSensitivity δ (majority 3) := by
  obtain ⟨z, hz⟩ := hf.exists_monotone_comp_add
  rw [← noiseSensitivity_comp_add δ f z]
  set h : BooleanFunction 3 := fun x => f (x + z)
  set ρ : ℝ := 1 - 2 * δ
  set W : ℕ → ℝ := fun j => levelWeight j (fun x => signVal (h x))
  have hρ0 : 0 ≤ ρ := by linarith
  have hM_stab : noiseStability ρ (fun x => signVal (majority 3 x)) =
      3 / 4 * ρ + 1 / 4 * ρ ^ 3 := by
    have hw1 : levelWeight 1 (fun x => signVal (majority 3 x)) = 3 / 4 := by
      have h := levelWeight_signVal_majority_of_odd 1 0; norm_num [Nat.choose] at h; exact h
    have hw3 : levelWeight 3 (fun x => signVal (majority 3 x)) = 1 / 4 := by
      have h := levelWeight_signVal_majority_of_odd 1 1; norm_num [Nat.choose] at h; exact h
    rw [noiseStability_eq_sum_levelWeight, Fintype.card_fin, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_one, levelWeight_signVal_majority_of_even 1 (by decide), hw1,
      levelWeight_signVal_majority_of_even 1 (by decide), hw3]; ring
  have hh_stab : noiseStability ρ (fun x => signVal (h x)) =
      W 0 + ρ * W 1 + ρ ^ 2 * W 2 + ρ ^ 3 * W 3 := by
    rw [noiseStability_eq_sum_levelWeight, Fintype.card_fin, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_one, pow_zero, one_mul, pow_one]
  have hh_sum : W 0 + W 1 + W 2 + W 3 = 1 := by
    have htot := sum_levelWeight_signVal h
    rwa [Fintype.card_fin, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one] at htot
  have h01 : 3 / 4 ≤ W 0 + W 1 := three_fourths_le_levelWeight_zero_add_one_of_monotone hz
  have hw0 : 0 ≤ W 0 := levelWeight_nonneg 0 _
  have hw2 : 0 ≤ W 2 := levelWeight_nonneg 2 _
  have hnonneg : 0 ≤ noiseStability ρ (fun x => signVal (h x)) -
      noiseStability ρ (fun x => signVal (majority 3 x)) := by
    rw [show noiseStability ρ (fun x => signVal (h x)) -
        noiseStability ρ (fun x => signVal (majority 3 x)) =
        (1 - ρ) * (W 0 + (W 0 + W 1 - 3 / 4) * ρ + (W 0 + W 1 + W 2 - 3 / 4) * ρ ^ 2) by
      rw [hh_stab, hM_stab]; linear_combination ρ ^ 3 * hh_sum]
    refine mul_nonneg (by linarith) ?_
    nlinarith [mul_nonneg (show 0 ≤ W 0 + W 1 - 3 / 4 by linarith) hρ0,
      mul_nonneg (show 0 ≤ W 0 + W 1 + W 2 - 3 / 4 by linarith) (sq_nonneg ρ)]
  rw [noiseSensitivity_eq_noiseStability, noiseSensitivity_eq_noiseStability]; linarith

/-- **Suboptimality of majority on even dimensions**: for every `m ≥ 1`, `majority (2 * m)` is
unbalanced (ties break toward `true`), so a dictator strictly beats it at `δ = 1 / 2`. -/
theorem noiseSensitivity_majority_even_lt_dictator {m : ℕ} (hm : 1 ≤ m) :
    noiseSensitivity (1 / 2) (majority (2 * m)) <
      noiseSensitivity (1 / 2) (fun x : BitString (2 * m) => x ⟨0, by omega⟩) := by
  have hmaj : noiseSensitivity (1 / 2) (majority (2 * m)) =
      1 / 2 - 1 / 2 * (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 := by
    rw [noiseSensitivity_eq_noiseStability, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring,
      noiseStability_zero, ← fourierCoeff_empty, fourierCoeff_signVal_majority_two_mul_empty,
      neg_sq]
  have hdict : noiseSensitivity (1 / 2) (fun x : BitString (2 * m) => x ⟨0, by omega⟩) = 1 / 2 := by
    have heq : (fun x : BitString (2 * m) => x ⟨0, by omega⟩) =
        fun x => false ^^ x ⟨0, by omega⟩ := funext fun _ => (Bool.false_xor _).symm
    rw [heq, noiseSensitivity_eq_noiseStability, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring,
      noiseStability_zero, ← fourierCoeff_empty, fourierCoeff_signVal_xor]; simp
  have hpos : (0 : ℝ) < (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 := by
    have := Nat.choose_pos (by omega : m ≤ 2 * m); positivity
  rw [hmaj, hdict]; linarith

/-- The odd weighted-majority counterexample on `2 * k + 3` bits:
`f_{2k+3}(x) = sgn(x₁ + x₂ + x₃ + 2 ∑_{i ≥ 4} xᵢ)` (with `false ↦ +1`, `true ↦ -1`, and `< 0`
mapped to `true`). For every `k ≥ 1`, this linear threshold function has strictly larger noise
sensitivity than `majority (2 * k + 3)` for all `δ` sufficiently close to `1 / 2`. -/
@[expose] def weightedMajorityCounterexample (k : ℕ) : BooleanFunction (2 * k + 3) :=
  fun x => decide (∑ i : Fin (2 * k + 3),
    (if i.val < 3 then (1 : ℤ) else 2) * (if x i then -1 else 1) < 0)

section CounterexampleAnalysis

private def wmcSum (k : ℕ) (x : BitString (2 * k + 3)) : ℤ :=
  ∑ i : Fin (2 * k + 3), (if i.val < 3 then (1 : ℤ) else 2) * (if x i then -1 else 1)

private def wmcHead (k : ℕ) : Finset (Fin (2 * k + 3)) := univ.filter fun j => j.val < 3
private def wmcTail (k : ℕ) : Finset (Fin (2 * k + 3)) := univ.filter fun j => ¬ j.val < 3

private theorem card_wmcHead (k : ℕ) : #(wmcHead k) = 3 := by
  have heq : wmcHead k = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext j
    simp only [wmcHead, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    omega
  rw [heq, card_insert_of_notMem (by simp [Fin.ext_iff]),
    card_insert_of_notMem (by simp [Fin.ext_iff]), card_singleton]

private theorem card_wmcTail (k : ℕ) : #(wmcTail k) = 2 * k := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k + 3))))
    fun j : Fin (2 * k + 3) => j.val < 3
  change #(wmcHead k) + #(wmcTail k) = #(univ : Finset (Fin (2 * k + 3))) at h
  rw [card_wmcHead, card_univ, Fintype.card_fin] at h; omega

private theorem disjoint_wmcHead_wmcTail (k : ℕ) : Disjoint (wmcHead k) (wmcTail k) :=
  disjoint_filter.2 fun _ _ h1 h2 => h2 h1

private theorem sum_signInt_eq_card_sub_two_mul {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    ∑ j ∈ S, (if x j then (-1 : ℤ) else 1) = (#S : ℤ) - 2 * (#{j ∈ S | x j = true} : ℤ) := by
  have hterm (j : ι) :
      (if x j then (-1 : ℤ) else 1) = 1 - 2 * (if x j = true then (1 : ℤ) else 0) := by
    cases x j <;> norm_num
  simp only [hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, sum_boole]

private theorem sum_wmc_head_subset {k : ℕ} {S : Finset (Fin (2 * k + 3))} (hS : S ⊆ wmcHead k)
    (x : BitString (2 * k + 3)) :
    ∑ j ∈ S, (if j.val < 3 then (1 : ℤ) else 2) * (if x j then -1 else 1) =
      (#S : ℤ) - 2 * (#{j ∈ S | x j = true} : ℤ) := by
  have heq : ∑ j ∈ S, (if j.val < 3 then (1 : ℤ) else 2) * (if x j then -1 else 1) =
      ∑ j ∈ S, (if x j then (-1 : ℤ) else 1) :=
    sum_congr rfl fun j hj => by simp [(mem_filter.1 (hS hj)).2]
  rw [heq, sum_signInt_eq_card_sub_two_mul]

private theorem sum_wmc_tail_subset {k : ℕ} {S : Finset (Fin (2 * k + 3))} (hS : S ⊆ wmcTail k)
    (x : BitString (2 * k + 3)) :
    ∑ j ∈ S, (if j.val < 3 then (1 : ℤ) else 2) * (if x j then -1 else 1) =
      2 * ((#S : ℤ) - 2 * (#{j ∈ S | x j = true} : ℤ)) := by
  have heq : ∑ j ∈ S, (if j.val < 3 then (1 : ℤ) else 2) * (if x j then -1 else 1) =
      2 * ∑ j ∈ S, (if x j then (-1 : ℤ) else 1) := by
    rw [mul_sum]; exact sum_congr rfl fun j hj => by simp [(mem_filter.1 (hS hj)).2]
  rw [heq, sum_signInt_eq_card_sub_two_mul]

private theorem wmcSum_ne_zero (k : ℕ) (x : BitString (2 * k + 3)) : wmcSum k x ≠ 0 := by
  have hsplit : wmcSum k x =
      (∑ i ∈ wmcHead k, (if i.val < 3 then (1 : ℤ) else 2) * (if x i then -1 else 1)) +
      (∑ i ∈ wmcTail k, (if i.val < 3 then (1 : ℤ) else 2) * (if x i then -1 else 1)) :=
    (sum_filter_add_sum_filter_not univ (fun i : Fin (2 * k + 3) => i.val < 3) _).symm
  rw [hsplit, sum_wmc_head_subset subset_rfl, sum_wmc_tail_subset subset_rfl, card_wmcHead]
  omega

private theorem isOdd_weightedMajorityCounterexample (k : ℕ) :
    IsOdd (weightedMajorityCounterexample k) := by
  intro x
  have hneg : wmcSum k (x + fun _ => true) = -wmcSum k x := by
    unfold wmcSum; rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hx : (x + fun _ : Fin (2 * k + 3) => true) i = !x i := Bool.xor_true (x i)
    rw [hx]; cases x i <;> simp
  have hne := wmcSum_ne_zero k x
  change decide (wmcSum k (x + fun _ => true) < 0) = !decide (wmcSum k x < 0)
  rw [hneg]
  by_cases h : wmcSum k x < 0
  · have hpos : ¬ -wmcSum k x < 0 := by omega
    simp only [h, hpos, decide_true, decide_false, Bool.not_true]
  · have hpos : -wmcSum k x < 0 := by omega
    simp only [h, hpos, decide_true, decide_false, Bool.not_false]

private theorem levelWeight_wmc_of_even (k : ℕ) {j : ℕ} (hj : Even j) :
    levelWeight j (fun x => signVal (weightedMajorityCounterexample k x)) = 0 :=
  sum_eq_zero fun S hS => by
    rw [(isOdd_weightedMajorityCounterexample k).fourierCoeff_of_even ((mem_filter.1 hS).2 ▸ hj),
      zero_pow two_ne_zero]

private theorem derivative_signVal_wmc (k : ℕ) (i : Fin (2 * k + 3))
    (x : BitString (2 * k + 3)) :
    derivative i (fun y => signVal (weightedMajorityCounterexample k y)) x =
      if -(if i.val < 3 then (1 : ℤ) else 2) <
          (∑ j ∈ univ.erase i, (if j.val < 3 then (1 : ℤ) else 2) * (if x j then -1 else 1)) ∧
        (∑ j ∈ univ.erase i, (if j.val < 3 then (1 : ℤ) else 2) * (if x j then -1 else 1)) <
          (if i.val < 3 then (1 : ℤ) else 2)
      then 1 else 0 := by
  set w : Fin (2 * k + 3) → ℤ := fun j => if j.val < 3 then 1 else 2
  set R : ℤ := ∑ j ∈ univ.erase i, w j * (if x j then -1 else 1)
  have hupd (b : Bool) : wmcSum k (update x i b) = R + w i * (if b then -1 else 1) := by
    unfold wmcSum; rw [← add_sum_erase _ _ (mem_univ i), update_self, add_comm]
    congr 1; exact sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  have hne_f := wmcSum_ne_zero k (update x i false)
  have hne_t := wmcSum_ne_zero k (update x i true)
  rw [hupd false] at hne_f; rw [hupd true] at hne_t
  have hwpos : 0 < w i := by simp only [w]; split_ifs <;> norm_num
  rw [derivative]
  change (signVal (decide (wmcSum k (update x i false) < 0)) -
      signVal (decide (wmcSum k (update x i true) < 0))) / 2 =
    if -w i < R ∧ R < w i then 1 else 0
  rw [hupd false, hupd true]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg] at hne_f hne_t ⊢
  by_cases h1 : R + w i < 0 <;> by_cases h2 : R + -w i < 0
  · have hno : ¬ (-w i < R ∧ R < w i) := by omega
    simp only [h1, h2, hno, decide_true, ↓reduceIte, sub_self, zero_div]
  · omega
  · have hyes : -w i < R ∧ R < w i := by omega
    simp only [h1, h2, hyes, decide_false, decide_true, signVal_false, signVal_true]; norm_num
  · have hno : ¬ (-w i < R ∧ R < w i) := by omega
    simp only [h1, h2, hno, decide_false, ↓reduceIte, sub_self, zero_div]

private theorem fourierCoeff_wmc_head (k : ℕ) {i : Fin (2 * k + 3)} (hi : i.val < 3) :
    fourierCoeff (fun x => signVal (weightedMajorityCounterexample k x)) {i} =
      (((2 * k).choose k : ℝ) / 4 ^ k) / 2 := by
  rw [fourierCoeff_singleton_eq_expect_derivative]
  have hiH : i ∈ wmcHead k := mem_filter.2 ⟨mem_univ i, hi⟩
  have hcardH : #((wmcHead k).erase i) = 2 := by rw [card_erase_of_mem hiH, card_wmcHead]
  have hdisj : Disjoint ((wmcHead k).erase i) (wmcTail k) :=
    (disjoint_wmcHead_wmcTail k).mono_left (erase_subset i _)
  have hunion : (univ : Finset (Fin (2 * k + 3))).erase i = (wmcHead k).erase i ∪ wmcTail k := by
    ext j
    simp only [mem_erase, mem_univ, and_true, true_and, mem_union, wmcHead, wmcTail, mem_filter]
    exact ⟨fun h => (em (j.val < 3)).imp_left (⟨h, ·⟩),
      Or.rec And.left fun hj hji => hj (hji ▸ hi)⟩
  have hpt (x : BitString (2 * k + 3)) :
      derivative i (fun y => signVal (weightedMajorityCounterexample k y)) x =
        if #{j ∈ (wmcHead k).erase i | x j = true} = 1 ∧ #{j ∈ wmcTail k | x j = true} = k
        then 1 else 0 := by
    rw [derivative_signVal_wmc]; simp only [hi, ↓reduceIte]
    rw [hunion, sum_union hdisj, sum_wmc_head_subset (erase_subset i _),
      sum_wmc_tail_subset subset_rfl, hcardH, card_wmcTail]
    have ha_le : #{j ∈ (wmcHead k).erase i | x j = true} ≤ 2 :=
      (card_filter_le _ _).trans_eq hcardH
    refine if_congr ?_ rfl rfl; omega
  simp only [hpt]
  rw [expect_ite_card_filter_and_eq hdisj 1 k, hcardH, card_wmcTail,
    show (2 : ℕ).choose 1 = 2 by decide, show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
  norm_num; ring

private theorem fourierCoeff_wmc_tail (k : ℕ) {i : Fin (2 * k + 3)} (hi : ¬ i.val < 3) :
    fourierCoeff (fun x => signVal (weightedMajorityCounterexample k x)) {i} =
      ((2 * k).choose k : ℝ) / 4 ^ k := by
  have hk1 : 1 ≤ k := by omega
  rw [fourierCoeff_singleton_eq_expect_derivative]
  have hiT : i ∈ wmcTail k := mem_filter.2 ⟨mem_univ i, hi⟩
  have hcardT : #((wmcTail k).erase i) = 2 * k - 1 := by rw [card_erase_of_mem hiT, card_wmcTail]
  have hdisj : Disjoint (wmcHead k) ((wmcTail k).erase i) :=
    (disjoint_wmcHead_wmcTail k).mono_right (erase_subset i _)
  have hunion : (univ : Finset (Fin (2 * k + 3))).erase i = wmcHead k ∪ (wmcTail k).erase i := by
    ext j
    simp only [mem_erase, mem_univ, and_true, true_and, mem_union, wmcHead, wmcTail, mem_filter]
    exact ⟨fun h => (em (j.val < 3)).imp_right (⟨h, ·⟩),
      Or.rec (fun hj hji => hi (hji ▸ hj)) And.left⟩
  let I (a b : ℕ) (x : BitString (2 * k + 3)) : ℝ :=
    if #{j ∈ wmcHead k | x j = true} = a ∧ #{j ∈ (wmcTail k).erase i | x j = true} = b
    then 1 else 0
  have hpt (x : BitString (2 * k + 3)) :
      derivative i (fun y => signVal (weightedMajorityCounterexample k y)) x =
        I 0 k x + I 1 k x + I 2 (k - 1) x + I 3 (k - 1) x := by
    rw [derivative_signVal_wmc]; simp only [hi, ↓reduceIte, I]
    rw [hunion, sum_union hdisj, sum_wmc_head_subset subset_rfl,
      sum_wmc_tail_subset (erase_subset i _), card_wmcHead, hcardT,
      show ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 by omega]
    have ha_le : #{j ∈ wmcHead k | x j = true} ≤ 3 :=
      (card_filter_le _ _).trans_eq (card_wmcHead k)
    split_ifs <;> first | omega | norm_num
  simp only [hpt, I, expect_add_distrib, expect_ite_card_filter_and_eq hdisj, card_wmcHead, hcardT]
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hsymm : (2 * s + 1).choose (s + 1) = (2 * s + 1).choose s := by
    rw [← Nat.choose_symm (by omega : s ≤ 2 * s + 1), show 2 * s + 1 - s = s + 1 by omega]
  rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega, show s + 1 - 1 = s by omega, hsymm,
    choose_two_mul_sub_one_div_pow s]
  norm_num [Nat.choose]; ring

private theorem levelWeight_one_wmc (k : ℕ) :
    levelWeight 1 (fun x => signVal (weightedMajorityCounterexample k x)) =
      (2 * (k : ℝ) + 3 / 4) * (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 := by
  set G : BitString (2 * k + 3) → ℝ := fun x => signVal (weightedMajorityCounterexample k x)
  rw [levelWeight_one, ← sum_filter_add_sum_filter_not univ fun i : Fin (2 * k + 3) => i.val < 3]
  change (∑ i ∈ wmcHead k, fourierCoeff G {i} ^ 2) + (∑ i ∈ wmcTail k, fourierCoeff G {i} ^ 2) = _
  have hs1 : ∑ i ∈ wmcHead k, fourierCoeff G {i} ^ 2 =
      3 * ((((2 * k).choose k : ℝ) / 4 ^ k) / 2) ^ 2 := by
    rw [sum_congr rfl fun i hi => by rw [fourierCoeff_wmc_head k (mem_filter.1 hi).2],
      sum_const, card_wmcHead, nsmul_eq_mul]; norm_num
  have hs2 : ∑ i ∈ wmcTail k, fourierCoeff G {i} ^ 2 =
      (2 * (k : ℝ)) * (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 := by
    rw [sum_congr rfl fun i hi => by rw [fourierCoeff_wmc_tail k (mem_filter.1 hi).2],
      sum_const, card_wmcTail, nsmul_eq_mul]; push_cast; ring
  rw [hs1, hs2]; ring

end CounterexampleAnalysis

/-- `weightedMajorityCounterexample k` is a linear threshold function (`IsPTF 1`). -/
theorem isPTF_one_weightedMajorityCounterexample (k : ℕ) :
    IsPTF 1 (weightedMajorityCounterexample k) := by
  refine isPTF_iff.2 ⟨fun x => (wmcSum k x : ℝ), fun S hS => ?_, fun x => ?_⟩
  · have hmem : (fun x : BitString (2 * k + 3) => (wmcSum k x : ℝ)) ∈
        lowDegree ℝ (Fin (2 * k + 3)) 1 := by
      have heq : (fun x : BitString (2 * k + 3) => (wmcSum k x : ℝ)) =
          ∑ i : Fin (2 * k + 3), ((if i.val < 3 then (1 : ℝ) else 2) : ℝ) • chi ℝ {i} := by
        funext x
        simp only [wmcSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chi_singleton,
          Int.cast_sum, Int.cast_mul]
        refine sum_congr rfl fun i _ => ?_
        congr 1
        · split_ifs <;> norm_num
        · exact signInt_cast (x i)
      rw [heq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (by simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) {i})
    exact fourierCoeff_eq_zero_of_mem_lowDegree hmem hS
  · have hne := wmcSum_ne_zero k x
    change 0 < signVal (decide (wmcSum k x < 0)) * (wmcSum k x : ℝ)
    by_cases hlt : wmcSum k x < 0
    · have : (wmcSum k x : ℝ) < 0 := by exact_mod_cast hlt
      simp only [hlt, decide_true, signVal_true]; linarith
    · have : (0 : ℝ) < wmcSum k x := by exact_mod_cast (show 0 < wmcSum k x by omega)
      simp only [hlt, decide_false, signVal_false]; linarith

/-- **Exact degree-one Fourier weight gap between majority and `weightedMajorityCounterexample k`**:
for every `k : ℕ`,
`W^1[Maj_{2k+3}] - W^1[f_{2k+3}] = (k² / (4 (k + 1)²)) * (C(2k, k) / 4^k)²`. -/
theorem levelWeight_one_majority_sub_weightedMajorityCounterexample (k : ℕ) :
    levelWeight 1 (fun x => signVal (majority (2 * k + 3) x)) -
        levelWeight 1 (fun x => signVal (weightedMajorityCounterexample k x)) =
      (k : ℝ) ^ 2 / (4 * ((k : ℝ) + 1) ^ 2) * (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 := by
  have hmaj : levelWeight 1 (fun x => signVal (majority (2 * k + 3) x)) =
      (2 * (k : ℝ) + 3) * (((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1)) ^ 2 := by
    have h := levelWeight_signVal_majority_of_odd (k + 1) 0
    simp only [mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right,
      div_one, one_mul] at h
    convert h using 2; push_cast; ring
  have hstep : (((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1)) =
      (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (((2 * k).choose k : ℝ) / 4 ^ k) := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (2 * (k : ℝ) + 2) ≠ 0), mul_comm]
    exact two_mul_add_two_mul_centralBinom_div_four_pow k
  rw [hmaj, hstep, levelWeight_one_wmc]
  have hden : (k : ℝ) + 1 ≠ 0 := by positivity
  have hden2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

/-- **Exact `n = 5` noise-sensitivity difference**:
`NS_δ[f₅] - NS_δ[Maj₅] = (1 / 128) (1 - 2 δ) (1 - (1 - 2 δ)²) (1 - 5 (1 - 2 δ)²)`, which is
strictly positive for `δ ∈ ((1 - 1 / √5) / 2, 1 / 2)`. -/
theorem noiseSensitivity_weightedMajorityCounterexample_one_sub_majority (δ : ℝ) :
    noiseSensitivity δ (weightedMajorityCounterexample 1) - noiseSensitivity δ (majority 5) =
      1 / 128 * (1 - 2 * δ) * (1 - (1 - 2 * δ) ^ 2) * (1 - 5 * (1 - 2 * δ) ^ 2) := by
  set ρ : ℝ := 1 - 2 * δ
  set G : BitString 5 → ℝ := fun x => signVal (weightedMajorityCounterexample 1 x)
  set M : BitString 5 → ℝ := fun x => signVal (majority 5 x)
  have hG1 : levelWeight 1 G = 11 / 16 := by
    have h := levelWeight_one_wmc 1; norm_num [Nat.choose] at h; exact h
  have hG5 : levelWeight 5 G = 1 / 16 := by
    have hfilt : (univ.filter fun S : Finset (Fin 5) => #S = 5) = {univ} := by
      ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact card_eq_iff_eq_univ (s := S)
    rw [levelWeight, hfilt, sum_singleton]
    let p5 : BitString 5 → ℤ := fun x =>
      signInt (x 0) * signInt (x 1) * signInt (x 2) * signInt (x 3) * signInt (x 4)
    have hcoeff : fourierCoeff G univ =
        ((∑ x : BitString 5, signInt (weightedMajorityCounterexample 1 x) * p5 x : ℤ) : ℝ) /
          32 := by
      rw [fourierCoeff_eq_sum]; simp only [Fintype.card_fin]
      rw [show (2 : ℝ) ^ 5 = 32 by norm_num]; congr 1; rw [Int.cast_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [chi_eq_prod_signVal, Fin.prod_univ_five]; simp only [G, p5, Int.cast_mul, signInt_cast]
    have hsumZ : (∑ x : BitString 5, signInt (weightedMajorityCounterexample 1 x) * p5 x) =
        ∑ x : BitString 5, signInt (decide (signInt (x 0) + signInt (x 1) + signInt (x 2) +
          2 * signInt (x 3) + 2 * signInt (x 4) < 0)) * p5 x :=
      sum_congr rfl fun x _ => by
        congr 2; unfold weightedMajorityCounterexample; congr 1
        rw [Fin.sum_univ_five]; simp only [signInt]; norm_num
    have heval : (sumBoolFun fun x : BitString 5 =>
        signInt (decide (signInt (x 0) + signInt (x 1) + signInt (x 2) +
          2 * signInt (x 3) + 2 * signInt (x 4) < 0)) * p5 x) ^ 2 = 64 := by decide
    rw [hcoeff, hsumZ, sum_eq_sumBoolFun, div_pow, ← Int.cast_pow, heval]; norm_num
  have hG3 : levelWeight 3 G = 1 / 4 := by
    have htot := sum_levelWeight_signVal (weightedMajorityCounterexample 1)
    rw [Fintype.card_fin, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_one] at htot
    change levelWeight 0 G + levelWeight 1 G + levelWeight 2 G + levelWeight 3 G +
      levelWeight 4 G + levelWeight 5 G = 1 at htot
    rw [levelWeight_wmc_of_even 1 (j := 0) (by decide), hG1,
      levelWeight_wmc_of_even 1 (j := 2) (by decide),
      levelWeight_wmc_of_even 1 (j := 4) (by decide), hG5] at htot; linarith
  have hM1 : levelWeight 1 M = 45 / 64 := by
    have h := levelWeight_signVal_majority_of_odd 2 0; norm_num [Nat.choose] at h; exact h
  have hM3 : levelWeight 3 M = 10 / 64 := by
    have h := levelWeight_signVal_majority_of_odd 2 1; norm_num [Nat.choose] at h; linarith
  have hM5 : levelWeight 5 M = 9 / 64 := by
    have h := levelWeight_signVal_majority_of_odd 2 2; norm_num [Nat.choose] at h; exact h
  rw [noiseSensitivity_eq_noiseStability, noiseSensitivity_eq_noiseStability]
  change 1 / 2 - 1 / 2 * noiseStability ρ G - (1 / 2 - 1 / 2 * noiseStability ρ M) =
    1 / 128 * ρ * (1 - ρ ^ 2) * (1 - 5 * ρ ^ 2)
  rw [noiseStability_eq_sum_levelWeight, noiseStability_eq_sum_levelWeight, Fintype.card_fin,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
    levelWeight_wmc_of_even 1 (j := 0) (by decide), hG1,
    levelWeight_wmc_of_even 1 (j := 2) (by decide), hG3,
    levelWeight_wmc_of_even 1 (j := 4) (by decide), hG5,
    levelWeight_signVal_majority_of_even 2 (by decide), hM1,
    levelWeight_signVal_majority_of_even 2 (by decide), hM3,
    levelWeight_signVal_majority_of_even 2 (by decide), hM5]
  ring

/-- **Failure of majority optimality for every odd `n = 2 k + 3 ≥ 5`**:
`weightedMajorityCounterexample k` strictly beats `majority (2 * k + 3)` on a nonempty open
interval `(δ₀, 1 / 2)`. -/
theorem exists_noiseSensitivity_majority_lt_weightedMajorityCounterexample {k : ℕ} (hk : 1 ≤ k) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ δ ∈ Set.Ioo δ₀ (1 / 2),
        noiseSensitivity δ (majority (2 * k + 3)) <
          noiseSensitivity δ (weightedMajorityCounterexample k) := by
  set M : BitString (2 * k + 3) → ℝ := fun x => signVal (majority (2 * k + 3) x)
  set G : BitString (2 * k + 3) → ℝ := fun x => signVal (weightedMajorityCounterexample k x)
  set Δ : ℝ := levelWeight 1 M - levelWeight 1 G
  have hΔ_pos : 0 < Δ := by
    rw [show Δ = levelWeight 1 M - levelWeight 1 G from rfl,
      levelWeight_one_majority_sub_weightedMajorityCounterexample k]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hch_pos : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
    positivity
  set r : ℝ := min (1 / 2) (Δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (by linarith)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_Δ : r ≤ Δ / 2 := min_le_right _ _
  refine ⟨(1 - r) / 2, ⟨by linarith, by linarith⟩, fun δ hδ => ?_⟩
  set ρ : ℝ := 1 - 2 * δ
  have hρ_pos : 0 < ρ := by linarith [hδ.2]
  have hρ_lt_r : ρ < r := by linarith [hδ.1]
  have hρ_lt_one : ρ < 1 := by linarith
  have hM_ge : ρ * levelWeight 1 M ≤ noiseStability ρ M := by
    rw [noiseStability_eq_sum_levelWeight, Fintype.card_fin]
    simpa only [pow_one] using single_le_sum (f := fun j => ρ ^ j * levelWeight j M)
      (fun j _ => mul_nonneg (pow_nonneg hρ_pos.le j) (levelWeight_nonneg j M))
      (mem_range.2 (by omega : 1 < 2 * k + 3 + 1))
  have hG_le : noiseStability ρ G ≤ ρ * levelWeight 1 G + ρ ^ 3 := by
    rw [noiseStability_eq_sum_levelWeight, Fintype.card_fin,
      ← sum_range_add_sum_Ico _ (by omega : 3 ≤ 2 * k + 3 + 1)]
    have hlow : ∑ j ∈ range 3, ρ ^ j * levelWeight j G = ρ * levelWeight 1 G := by
      rw [sum_range_succ, sum_range_succ, sum_range_one,
        levelWeight_wmc_of_even k (j := 0) (by decide),
        levelWeight_wmc_of_even k (j := 2) (by decide), pow_one]; ring
    have htail : ∑ j ∈ Ico 3 (2 * k + 3 + 1), ρ ^ j * levelWeight j G ≤ ρ ^ 3 :=
      calc ∑ j ∈ Ico 3 (2 * k + 3 + 1), ρ ^ j * levelWeight j G
          ≤ ∑ j ∈ Ico 3 (2 * k + 3 + 1), ρ ^ 3 * levelWeight j G :=
            sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hρ_pos.le hρ_lt_one.le (mem_Ico.1 hj).1)
              (levelWeight_nonneg j G)
        _ = ρ ^ 3 * ∑ j ∈ Ico 3 (2 * k + 3 + 1), levelWeight j G := (mul_sum ..).symm
        _ ≤ ρ ^ 3 * ∑ j ∈ range (2 * k + 3 + 1), levelWeight j G := mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg
              (fun j hj => mem_range.2 (mem_Ico.1 hj).2) fun j _ _ => levelWeight_nonneg j G)
            (pow_nonneg hρ_pos.le 3)
        _ = ρ ^ 3 := by
            have htot := sum_levelWeight_signVal (weightedMajorityCounterexample k)
            rw [Fintype.card_fin] at htot; rw [htot, mul_one]
    linarith
  have hstab_lt : noiseStability ρ G < noiseStability ρ M := by
    have : ρ ^ 2 < Δ := by nlinarith
    nlinarith [mul_pos hρ_pos (show 0 < Δ - ρ ^ 2 by linarith)]
  rw [noiseSensitivity_eq_noiseStability, noiseSensitivity_eq_noiseStability]; linarith

private theorem mul_one_sub_mul_totalInfluence_le_noiseSensitivity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    δ * (1 - 2 * (Fintype.card ι : ℝ) * δ) * totalInfluence (fun x => signVal (f x)) ≤
      noiseSensitivity δ f := by
  rw [noiseSensitivity_eq_sum, totalInfluence_eq_sum_card_mul_fourierCoeff_sq, mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hfac := one_sub_pow_eq_mul_geom_sum (1 - 2 * δ) #S
  rw [show 1 - (1 - 2 * δ) = 2 * δ by ring] at hfac
  rw [show (1 - (1 - 2 * δ) ^ #S) / 2 = δ * ∑ j ∈ range #S, (1 - 2 * δ) ^ j by rw [hfac]; ring]
  have hsum : (#S : ℝ) * (1 - 2 * (Fintype.card ι : ℝ) * δ) ≤
      ∑ j ∈ range #S, (1 - 2 * δ) ^ j := by
    calc (#S : ℝ) * (1 - 2 * (Fintype.card ι : ℝ) * δ)
        = ∑ _j ∈ range #S, (1 - 2 * (Fintype.card ι : ℝ) * δ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ range #S, (1 - 2 * δ) ^ j := sum_le_sum fun j hj => by
          have hj_le : (j : ℝ) ≤ Fintype.card ι := by
            exact_mod_cast (mem_range.1 hj).le.trans (card_le_univ S)
          have hbern := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1 - 2 * δ by linarith) j
          nlinarith
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hδ0)
    (sq_nonneg (fourierCoeff (fun x => signVal (f x)) S))
  linarith

/-- **Non-existence of a universal finite-dimension LTF maximizer of noise sensitivity**: for every
odd dimension `2 * k + 3 ≥ 5`, no linear threshold function on `2 * k + 3` bits maximizes `NS_δ`
simultaneously for all `δ ∈ (0, 1 / 2)` (small `δ` forces equivalence to `majority (2 * k + 3)`,
whereas `weightedMajorityCounterexample k` beats `majority (2 * k + 3)` near `δ = 1 / 2`). -/
theorem not_exists_universal_maximizer_isPTF_one {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ f : BooleanFunction (2 * k + 3), IsPTF 1 f ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ g : BooleanFunction (2 * k + 3), IsPTF 1 g →
        noiseSensitivity δ g ≤ noiseSensitivity δ f := by
  rintro ⟨f, hf, hmax⟩
  have hI_le :
      totalInfluence (fun x : BitString (2 * k + 3) => signVal (majority (2 * k + 3) x)) ≤
        totalInfluence (fun x : BitString (2 * k + 3) => signVal (f x)) := by
    by_contra hlt
    push Not at hlt
    set IM := totalInfluence (fun x : BitString (2 * k + 3) => signVal (majority (2 * k + 3) x))
    set IF := totalInfluence (fun x : BitString (2 * k + 3) => signVal (f x))
    have hIM_pos : 0 < IM := by
      change 0 < totalInfluence (fun x : BitString (2 * k + 3) => signVal (majority (2 * k + 3) x))
      rw [totalInfluence_majority_eq_card_mul_centralBinom]
      have := Nat.choose_pos (show (2 * k + 3) / 2 ≤ 2 * ((2 * k + 3) / 2) by omega); positivity
    set δ : ℝ := min (1 / 4) ((IM - IF) / (4 * ((2 * k + 3 : ℕ) : ℝ) * IM))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hδ_lt_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have h1 := mul_one_sub_mul_totalInfluence_le_noiseSensitivity (majority (2 * k + 3))
      hδ_pos.le hδ_lt_half.le
    rw [Fintype.card_fin] at h1
    have h2 := hmax δ ⟨hδ_pos, hδ_lt_half⟩ (majority (2 * k + 3))
      (isPTF_one_threshold (2 * k + 3) ((2 * k + 3 + 1) / 2))
    have h3 := noiseSensitivity_le_mul_totalInfluence (by linarith : δ ≤ 1) f
    have h5 : (1 - 2 * ((2 * k + 3 : ℕ) : ℝ) * δ) * IM ≤ IF :=
      le_of_mul_le_mul_left
        (show δ * ((1 - 2 * ((2 * k + 3 : ℕ) : ℝ) * δ) * IM) ≤ δ * IF by linarith) hδ_pos
    have hδ_le_frac : δ ≤ (IM - IF) / (4 * ((2 * k + 3 : ℕ) : ℝ) * IM) := min_le_right _ _
    have h6 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((2 * k + 3 : ℕ) : ℝ) * IM)).1 hδ_le_frac
    nlinarith
  obtain ⟨z, hz⟩ := hf.isUnate.exists_monotone_comp_add
  let h : BooleanFunction (2 * k + 3) := fun x => f (x + z)
  have hI_h_eq : totalInfluence (fun x => signVal (h x)) =
      totalInfluence (fun x => signVal (majority (2 * k + 3) x)) :=
    le_antisymm (totalInfluence_le_majority_of_monotone hz)
      (by rw [show (fun x => signVal (h x)) = fun x => signVal (f (x + z)) from rfl,
        totalInfluence_comp_add f z]; exact hI_le)
  have hsum_eq : ∑ i, fourierCoeff (fun x => signVal (h x)) {i} =
      ∑ i, fourierCoeff (fun x => signVal (majority (2 * k + 3) x)) {i} := by
    rw [← totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone hz,
      ← totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone monotone_majority, hI_h_eq]
  have hh_eq_maj : h = majority (2 * k + 3) :=
    (sum_fourierCoeff_singleton_eq_majority_iff ⟨k + 1, by omega⟩ h).1 hsum_eq
  obtain ⟨δ₀, hδ₀, hlt⟩ := exists_noiseSensitivity_majority_lt_weightedMajorityCounterexample hk
  set δ : ℝ := (δ₀ + 1 / 2) / 2 with hδ_def
  have hδ_mem : δ ∈ Set.Ioo δ₀ (1 / 2) := ⟨by linarith [hδ₀.2, hδ_def], by linarith [hδ₀.2, hδ_def]⟩
  have hδ_mem0 : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hδ₀.1, hδ₀.2, hδ_def], hδ_mem.2⟩
  have hstrict := hlt δ hδ_mem
  have hle_f := hmax δ hδ_mem0 (weightedMajorityCounterexample k)
    (isPTF_one_weightedMajorityCounterexample k)
  have hf_eq_maj : noiseSensitivity δ f = noiseSensitivity δ (majority (2 * k + 3)) := by
    rw [← noiseSensitivity_comp_add δ f z, show (fun x => f (x + z)) = h from rfl, hh_eq_maj]
  linarith

end Cslib.BitString
