/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.ThreeTermOrthogonal
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Krawtchouk polynomials and Delsarte's linear programming bound

This module develops binary Krawtchouk polynomials, their orthogonality, symmetry,
Christoffel–Darboux identity, nonnegative linearization, MacWilliams–Delsarte inequalities, and
Delsarte's linear programming upper bound for unrestricted binary codes [Delsarte1972]
[Delsarte1973] [MacWilliamsSloane1977] [McElieceRodemichRumseyWelch1977]:

1. **Binary Krawtchouk polynomials (`krawtchouk`):**
   Defined recursively by the three-term recurrence `K_0(x; n) = 1`, `K_1(x; n) = n - 2 x`, and
   `(k + 2) K_{k + 2}(x; n) = (n - 2 x) K_{k + 1}(x; n) - (n - k) K_k(x; n)`, with exact degree
   `k` (`natDegree_krawtchouk`), leading coefficient `(-2) ^ k / k!` (`leadingCoeff_krawtchouk`),
   value `C(n, k)` at `0` (`krawtchouk_eval_zero`), and reflection symmetry
   `K_k(n - x; n) = (-1) ^ k K_k(x; n)` (`krawtchouk_eval_sub`).
2. **Walsh character-sum identity, orthogonality, symmetry, and linearization:**
   For every finite type `ι` (`n = |ι|`), `x : ι → Bool`, and `k : ℕ`,
   `K_k(weight x; n) = ∑_{S ∈ powersetCard k univ} χ_S(x)`
   (`krawtchouk_eval_weight_eq_sum_powersetCard`). Character orthogonality on the Boolean cube
   immediately yields discrete orthogonality (`sum_choose_mul_krawtchouk_mul_krawtchouk`),
   orthogonality against all polynomials of degree `< k`
   (`sum_choose_mul_krawtchouk_mul_poly_eq_zero`), symmetry
   `C(n, m) K_k(m; n) = C(n, k) K_m(k; n)` (`choose_mul_krawtchouk_eq`), Krawtchouk-basis
   expansion (`poly_eval_eq_sum_krawtchoukCoeff`), and nonnegativity of Krawtchouk coefficients
   of products (`krawtchoukCoeff_mul_nonneg`).
3. **Christoffel–Darboux identity (`krawtchouk_christoffel_darboux`):**
   For every `t < n` and all `x, a : ℝ`,
   `((t + 1) / C(n, t)) (K_{t + 1}(x; n) K_t(a; n) - K_t(x; n) K_{t + 1}(a; n)) =`
   `2 (a - x) ∑_{k ≤ t} K_k(x; n) K_k(a; n) / C(n, k)`.
4. **MacWilliams–Delsarte inequalities and Delsarte's LP bound:**
   For every nonempty unrestricted binary code `C : Finset (ι → Bool)` with distance distribution
   `distanceDistribution C j = |{(c, c') ∈ C × C | d_H(c, c') = j}| / |C|`, every `k ≤ |ι|`
   satisfies `∑_{j ≤ |ι|} A_j(C) K_k(j; |ι|) ≥ 0`
   (`sum_distanceDistribution_mul_krawtchouk_nonneg`). Consequently, every polynomial `f` with
   nonnegative Krawtchouk coefficients (`f_0 > 0`) that is nonpositive on `{d, …, |ι|}` bounds
   every code of minimum distance at least `d` by `|C| ≤ f(0) / f_0` (`delsarte_lp_bound`,
   `delsarte_lp_bound_of_coeffs`).

## Main definitions

* `Cslib.Code.krawtchouk`: the `k`-th binary Krawtchouk polynomial `K_k(X; n) ∈ ℝ[X]`.
* `Cslib.Code.krawtchoukCoeff`: the `k`-th Krawtchouk expansion coefficient of a real polynomial.
* `Cslib.Code.krawtchoukFamily`: the `OrthogonalPolyFamily` bundle of binary Krawtchouk polynomials.
* `Cslib.Code.distanceDistribution`: the distance distribution `A_j(C)` of a finite binary code.

## Main results

* `Cslib.Code.krawtchouk_eval_recurrence`, `Cslib.Code.natDegree_krawtchouk`,
  `Cslib.Code.leadingCoeff_krawtchouk`, `Cslib.Code.krawtchouk_eval_zero`,
  `Cslib.Code.krawtchouk_eval_sub`: basic algebraic properties of `krawtchouk`.
* `Cslib.Code.krawtchouk_eval_weight_eq_sum_powersetCard`: Walsh character-sum formula.
* `Cslib.Code.sum_choose_mul_krawtchouk_mul_krawtchouk`,
  `Cslib.Code.sum_choose_mul_krawtchouk_mul_poly_eq_zero`: Krawtchouk orthogonality.
* `Cslib.Code.choose_mul_krawtchouk_eq`: reciprocity `C(n, m) K_k(m; n) = C(n, k) K_m(k; n)`.
* `Cslib.Code.poly_eval_eq_sum_krawtchoukCoeff`, `Cslib.Code.krawtchoukCoeff_mul_nonneg`:
  Krawtchouk expansion and nonnegative linearization of products.
* `Cslib.Code.krawtchouk_christoffel_darboux`: Christoffel–Darboux identity.
* `Cslib.Code.sum_distanceDistribution_mul_krawtchouk_nonneg`: MacWilliams–Delsarte inequality.
* `Cslib.Code.delsarte_lp_bound`, `Cslib.Code.delsarte_lp_bound_of_coeffs`: Delsarte's LP bound.

## References

* [P. Delsarte, *Bounds for Unrestricted Codes, by Linear Programming*][Delsarte1972]
* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
* [R. J. McEliece, E. R. Rodemich, H. Rumsey, Jr., L. R. Welch, *New Upper Bounds on the Rate of a
  Code via the Delsarte–MacWilliams Inequalities*][McElieceRodemichRumseyWelch1977]
-/

open scoped BigOperators

public section

namespace Cslib.Code

/-! ### Binary Krawtchouk polynomials and three-term recurrence -/

section KrawtchoukPoly

/-- The `k`-th binary Krawtchouk polynomial `K_k(X; n) ∈ ℝ[X]`, defined by `K_0 = 1`,
`K_1 = n - 2 X`, and `(k + 2) K_{k + 2} = (n - 2 X) K_{k + 1} - (n - k) K_k`
[MacWilliamsSloane1977] [McElieceRodemichRumseyWelch1977]. -/
@[expose] noncomputable def krawtchouk (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C (n : ℝ) - 2 * Polynomial.X
  | k + 2 =>
      Polynomial.C (((k : ℝ) + 2)⁻¹) *
        ((Polynomial.C (n : ℝ) - 2 * Polynomial.X) * krawtchouk n (k + 1) -
          Polynomial.C ((n : ℝ) - (k : ℝ)) * krawtchouk n k)

/-- `K_0(X; n) = 1`. -/
@[simp] theorem krawtchouk_zero (n : ℕ) : krawtchouk n 0 = 1 := rfl

/-- `K_1(X; n) = n - 2 X`. -/
@[simp] theorem krawtchouk_one (n : ℕ) :
    krawtchouk n 1 = Polynomial.C (n : ℝ) - 2 * Polynomial.X := rfl

/-- Three-term recurrence for binary Krawtchouk polynomials evaluated at any `x : ℝ`. -/
theorem krawtchouk_eval_recurrence (n k : ℕ) (x : ℝ) :
    ((k : ℝ) + 2) * (krawtchouk n (k + 2)).eval x =
      ((n : ℝ) - 2 * x) * (krawtchouk n (k + 1)).eval x -
        ((n : ℝ) - (k : ℝ)) * (krawtchouk n k).eval x := by
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [krawtchouk, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  rw [← mul_assoc, mul_inv_cancel₀ hk2, one_mul]

private theorem natDegree_and_leadingCoeff_linear (n : ℕ) :
    (Polynomial.C (n : ℝ) - 2 * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C (n : ℝ) - 2 * Polynomial.X).leadingCoeff = -2 := by
  have hlin : Polynomial.C (n : ℝ) - 2 * Polynomial.X =
      Polynomial.C (-2 : ℝ) * Polynomial.X + Polynomial.C (n : ℝ) := by
    rw [Polynomial.C_neg, Polynomial.C_ofNat]
    ring
  have hne : (-2 : ℝ) ≠ 0 := by norm_num
  have hdegX : (Polynomial.C (-2 : ℝ) * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X (-2 : ℝ) hne
  have hlt : (Polynomial.C (n : ℝ)).natDegree < (Polynomial.C (-2 : ℝ) * Polynomial.X).natDegree :=
    by rw [Polynomial.natDegree_C, hdegX]; exact Nat.zero_lt_one
  rw [hlin]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdegX]
  · rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]

/-- Exact degree and leading coefficient of `krawtchouk n k`: degree `k` and leading coefficient
`(-2) ^ k / k!`. -/
private theorem natDegree_and_leadingCoeff_krawtchouk (n : ℕ) :
    ∀ k : ℕ, (krawtchouk n k).natDegree = k ∧
      (krawtchouk n k).leadingCoeff = (-2 : ℝ) ^ k / (k.factorial : ℝ)
  | 0 => by simp
  | 1 => by
      obtain ⟨hd, hl⟩ := natDegree_and_leadingCoeff_linear n
      rw [krawtchouk_one, hd, hl]
      exact ⟨rfl, by norm_num⟩
  | k + 2 => by
      obtain ⟨hd0, _⟩ := natDegree_and_leadingCoeff_krawtchouk n k
      obtain ⟨hd1, hl1⟩ := natDegree_and_leadingCoeff_krawtchouk n (k + 1)
      obtain ⟨hdeg_lin, hlc_lin⟩ := natDegree_and_leadingCoeff_linear n
      have hne2 : (-2 : ℝ) ≠ 0 := by norm_num
      have h1_ne : krawtchouk n (k + 1) ≠ 0 := by
        intro h
        rw [h, Polynomial.leadingCoeff_zero] at hl1
        have hpos : ((-2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) ≠ 0 :=
          div_ne_zero (pow_ne_zero _ hne2) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        exact hpos hl1.symm
      have hlin_ne : Polynomial.C (n : ℝ) - 2 * Polynomial.X ≠ 0 := by
        intro h
        rw [h, Polynomial.leadingCoeff_zero] at hlc_lin
        norm_num at hlc_lin
      have hprod_deg :
          ((Polynomial.C (n : ℝ) - 2 * Polynomial.X) * krawtchouk n (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul hlin_ne h1_ne, hdeg_lin, hd1]
        omega
      have hprod_lc :
          ((Polynomial.C (n : ℝ) - 2 * Polynomial.X) * krawtchouk n (k + 1)).leadingCoeff =
            (-2 : ℝ) ^ (k + 2) / ((k + 1).factorial : ℝ) := by
        rw [Polynomial.leadingCoeff_mul, hlc_lin, hl1, pow_succ']
        ring
      have hsub_lt :
          (Polynomial.C ((n : ℝ) - (k : ℝ)) * krawtchouk n k).natDegree <
            ((Polynomial.C (n : ℝ) - 2 * Polynomial.X) * krawtchouk n (k + 1)).natDegree := by
        calc (Polynomial.C ((n : ℝ) - (k : ℝ)) * krawtchouk n k).natDegree
            ≤ (krawtchouk n k).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ = k := hd0
          _ < k + 2 := by omega
          _ = _ := hprod_deg.symm
      have hdiff_deg :
          ((Polynomial.C (n : ℝ) - 2 * Polynomial.X) * krawtchouk n (k + 1) -
            Polynomial.C ((n : ℝ) - (k : ℝ)) * krawtchouk n k).natDegree = k + 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hsub_lt, hprod_deg]
      have hdiff_lc :
          ((Polynomial.C (n : ℝ) - 2 * Polynomial.X) * krawtchouk n (k + 1) -
            Polynomial.C ((n : ℝ) - (k : ℝ)) * krawtchouk n k).leadingCoeff =
            (-2 : ℝ) ^ (k + 2) / ((k + 1).factorial : ℝ) := by
        rw [Polynomial.leadingCoeff_sub_of_degree_lt
          (Polynomial.degree_lt_degree hsub_lt), hprod_lc]
      have hinv_ne : (((k : ℝ) + 2)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (by positivity)
      rw [krawtchouk]
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_C_mul hinv_ne, hdiff_deg]
      · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hdiff_lc,
          Nat.factorial_succ (k + 1), Nat.cast_mul]
        push_cast
        have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
        have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hk2, hfac]
        ring

/-- `krawtchouk n k` has exact degree `k`. -/
theorem natDegree_krawtchouk (n k : ℕ) : (krawtchouk n k).natDegree = k :=
  (natDegree_and_leadingCoeff_krawtchouk n k).1

/-- `krawtchouk n k` has leading coefficient `(-2) ^ k / k!`. -/
theorem leadingCoeff_krawtchouk (n k : ℕ) :
    (krawtchouk n k).leadingCoeff = (-2 : ℝ) ^ k / (k.factorial : ℝ) :=
  (natDegree_and_leadingCoeff_krawtchouk n k).2

/-- Every Krawtchouk polynomial is nonzero. -/
theorem krawtchouk_ne_zero (n k : ℕ) : krawtchouk n k ≠ 0 := by
  intro h
  have hlc := leadingCoeff_krawtchouk n k
  rw [h, Polynomial.leadingCoeff_zero] at hlc
  have hne : ((-2 : ℝ) ^ k / (k.factorial : ℝ)) ≠ 0 :=
    div_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  exact hne hlc.symm

/-- Evaluation at `0`: `K_k(0; n) = C(n, k)` for all `n, k : ℕ`. -/
theorem krawtchouk_eval_zero (n : ℕ) :
    ∀ k : ℕ, (krawtchouk n k).eval 0 = (n.choose k : ℝ)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have ih0 := krawtchouk_eval_zero n k
      have ih1 := krawtchouk_eval_zero n (k + 1)
      have hrec := krawtchouk_eval_recurrence n k 0
      rw [ih0, ih1, mul_zero, sub_zero] at hrec
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hbin : ((k : ℝ) + 2) * (n.choose (k + 2) : ℝ) =
          (n : ℝ) * (n.choose (k + 1) : ℝ) - ((n : ℝ) - (k : ℝ)) * (n.choose k : ℝ) := by
        have h1 : (k + 2) * n.choose (k + 2) = (n - (k + 1)) * n.choose (k + 1) := by
          have := Nat.choose_succ_right_eq n (k + 1)
          linarith
        have h2 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
          have := Nat.choose_succ_right_eq n k
          linarith
        by_cases hkn : k + 1 ≤ n
        · have h1R : ((k + 2 : ℕ) : ℝ) * (n.choose (k + 2) : ℝ) =
              ((n - (k + 1) : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) := by exact_mod_cast h1
          have h2R : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
              ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast h2
          rw [Nat.cast_sub hkn] at h1R
          rw [Nat.cast_sub (by omega : k ≤ n)] at h2R
          cast_linarith [h1R, h2R]
        · have hgt1 : n < k + 1 := by omega
          have hgt2 : n < k + 2 := by omega
          rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
          by_cases hkn0 : k = n
          · subst hkn0; simp
          · rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]; simp
      exact mul_left_cancel₀ hk2 (hrec.trans hbin.symm)

/-- Reflection symmetry `K_k(n - x; n) = (-1) ^ k · K_k(x; n)`. -/
theorem krawtchouk_eval_sub (n : ℕ) :
    ∀ (k : ℕ) (x : ℝ), (krawtchouk n k).eval ((n : ℝ) - x) = (-1 : ℝ) ^ k * (krawtchouk n k).eval x
  | 0, _ => by simp
  | 1, x => by simp; ring
  | k + 2, x => by
      have ih0 := krawtchouk_eval_sub n k x
      have ih1 := krawtchouk_eval_sub n (k + 1) x
      have hrec1 := krawtchouk_eval_recurrence n k ((n : ℝ) - x)
      have hrec2 := krawtchouk_eval_recurrence n k x
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      rw [ih0, ih1] at hrec1
      apply mul_left_cancel₀ hk2
      rw [hrec1, show ((k : ℝ) + 2) * ((-1 : ℝ) ^ (k + 2) * (krawtchouk n (k + 2)).eval x) =
          (-1 : ℝ) ^ (k + 2) * (((k : ℝ) + 2) * (krawtchouk n (k + 2)).eval x) by ring, hrec2]
      simp only [pow_succ]
      ring

/-- Evaluation at `n`: `K_k(n; n) = (-1) ^ k · C(n, k)`. -/
theorem krawtchouk_eval_self (n k : ℕ) :
    (krawtchouk n k).eval (n : ℝ) = (-1 : ℝ) ^ k * (n.choose k : ℝ) := by
  have h := krawtchouk_eval_sub n k 0
  rw [sub_zero, krawtchouk_eval_zero] at h
  exact h

end KrawtchoukPoly

/-! ### Walsh character-sum identity, orthogonality, symmetry, and linearization -/

section CharacterSum

variable {ι : Type*} [Fintype ι]

private theorem sum_powersetCard_insert [DecidableEq ι] (k : ℕ) (f : Finset ι → ℝ) :
    ∑ S ∈ Finset.univ.powersetCard k, ∑ i ∈ Finset.univ \ S, f (insert i S) =
      ∑ T ∈ Finset.univ.powersetCard (k + 1), ∑ _i ∈ T, f T := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hp ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1], Finset.mem_insert_self i S⟩
  · rintro ⟨S₁, i₁⟩ hp₁ ⟨S₂, i₂⟩ hp₂ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hp₁ hp₂
    have hi : i₁ = i₂ := by simpa using congrArg Sigma.snd h
    subst hi
    have hins : insert i₁ S₁ = insert i₁ S₂ := by simpa using congrArg Sigma.fst h
    have hS : S₁ = S₂ := by
      have := congrArg (fun U => U.erase i₁) hins
      rwa [Finset.erase_insert hp₁.2, Finset.erase_insert hp₂.2] at this
    subst hS
    rfl
  · rintro ⟨T, i⟩ hT
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    refine ⟨⟨T.erase i, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_sdiff, Finset.mem_univ, Finset.notMem_erase, not_false_eq_true, and_true]
      rw [Finset.card_erase_of_mem hT.2, hT.1]
      omega
    · exact Sigma.ext (Finset.insert_erase hT.2) (by simp)
  · rintro ⟨S, i⟩ _; rfl

private theorem sum_powersetCard_erase [DecidableEq ι] (k : ℕ) (f : Finset ι → ℝ) :
    ∑ S ∈ Finset.univ.powersetCard (k + 1), ∑ i ∈ S, f (S.erase i) =
      ∑ T ∈ Finset.univ.powersetCard k, ∑ _i ∈ Finset.univ \ T, f T := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ, Finset.notMem_erase, not_false_eq_true, and_true] at hp ⊢
    rw [Finset.card_erase_of_mem hp.2, hp.1]
    omega
  · rintro ⟨S₁, i₁⟩ hp₁ ⟨S₂, i₂⟩ hp₂ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp₁ hp₂
    have hi : i₁ = i₂ := by simpa using congrArg Sigma.snd h
    subst hi
    have her : S₁.erase i₁ = S₂.erase i₁ := by simpa using congrArg Sigma.fst h
    have hS : S₁ = S₂ := by
      have := congrArg (insert i₁) her
      rwa [Finset.insert_erase hp₁.2, Finset.insert_erase hp₂.2] at this
    subst hS
    rfl
  · rintro ⟨T, i⟩ hT
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hT
    refine ⟨⟨insert i T, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true]
      rw [Finset.card_insert_of_notMem hT.2, hT.1]
    · exact Sigma.ext (Finset.erase_insert hT.2) (by simp)
  · rintro ⟨S, i⟩ _; rfl

private theorem sum_powersetCard_chi_recurrence (x : ι → Bool) (k : ℕ) :
    ((k : ℝ) + 2) * (∑ S ∈ Finset.univ.powersetCard (k + 2), BitString.chi ℝ S x) =
      ((Fintype.card ι : ℝ) - 2 * (BitString.weight x : ℝ)) *
          (∑ S ∈ Finset.univ.powersetCard (k + 1), BitString.chi ℝ S x) -
        ((Fintype.card ι : ℝ) - (k : ℝ)) *
          (∑ S ∈ Finset.univ.powersetCard k, BitString.chi ℝ S x) := by
  classical
  set n := Fintype.card ι
  have hmul : ((n : ℝ) - 2 * (BitString.weight x : ℝ)) *
        (∑ S ∈ Finset.univ.powersetCard (k + 1), BitString.chi ℝ S x) =
      ∑ S ∈ Finset.univ.powersetCard (k + 1),
        ∑ i : ι, BitString.chi ℝ (symmDiff {i} S) x := by
    rw [← BitString.sum_signVal_eq_card_sub_two_mul_weight, Finset.sum_mul]
    have hinner : ∀ i : ι, BitString.signVal (x i) *
        (∑ S ∈ Finset.univ.powersetCard (k + 1), BitString.chi ℝ S x) =
        ∑ S ∈ Finset.univ.powersetCard (k + 1), BitString.chi ℝ (symmDiff {i} S) x := fun i => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← BitString.chi_singleton, BitString.chi_mul_chi]
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_comm]
  have hsplit : ∀ S ∈ Finset.univ.powersetCard (k + 1),
      ∑ i : ι, BitString.chi ℝ (symmDiff {i} S) x =
        (∑ i ∈ Finset.univ \ S, BitString.chi ℝ (insert i S) x) +
          ∑ i ∈ S, BitString.chi ℝ (S.erase i) x := by
    intro S _
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
      congr 1
      ext a
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases ha : a = i
      · subst ha
        simp [hni]
      · simp [ha]
    · refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      ext a
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases ha : a = i
      · subst ha
        simp [hi]
      · simp [ha]
  have hup :
      ∑ S ∈ Finset.univ.powersetCard (k + 1),
        ∑ i ∈ Finset.univ \ S, BitString.chi ℝ (insert i S) x =
      ((k : ℝ) + 2) * ∑ T ∈ Finset.univ.powersetCard (k + 2), BitString.chi ℝ T x := by
    rw [sum_powersetCard_insert (k + 1) (fun T => BitString.chi ℝ T x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
    push_cast
    ring
  have hdown :
      ∑ S ∈ Finset.univ.powersetCard (k + 1),
        ∑ i ∈ S, BitString.chi ℝ (S.erase i) x =
      ((n : ℝ) - (k : ℝ)) * ∑ T ∈ Finset.univ.powersetCard k, BitString.chi ℝ T x := by
    rw [sum_powersetCard_erase k (fun T => BitString.chi ℝ T x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hcardT : T.card = k := (Finset.mem_powersetCard.mp hT).2
    have hkn : k ≤ n := hcardT ▸ Finset.card_le_univ T
    rw [Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardT,
      nsmul_eq_mul, Nat.cast_sub hkn]
  have hcomb :
      ((n : ℝ) - 2 * (BitString.weight x : ℝ)) *
          (∑ S ∈ Finset.univ.powersetCard (k + 1), BitString.chi ℝ S x) =
        ((k : ℝ) + 2) * (∑ T ∈ Finset.univ.powersetCard (k + 2), BitString.chi ℝ T x) +
          ((n : ℝ) - (k : ℝ)) * (∑ T ∈ Finset.univ.powersetCard k, BitString.chi ℝ T x) := by
    rw [hmul, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hup, hdown]
  linarith

/-- **Walsh character-sum formula for Krawtchouk polynomials**: for every finite type `ι`,
`x : ι → Bool`, and `k : ℕ`,
`K_k(weight x; |ι|) = ∑_{S ∈ powersetCard k univ} χ_S(x)`. -/
theorem krawtchouk_eval_weight_eq_sum_powersetCard (x : ι → Bool) :
    ∀ k : ℕ, (krawtchouk (Fintype.card ι) k).eval (BitString.weight x : ℝ) =
      ∑ S ∈ Finset.univ.powersetCard k, BitString.chi ℝ S x
  | 0 => by simp
  | 1 => by
      simp only [krawtchouk_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, Finset.powersetCard_one,
        Finset.sum_map, Function.Embedding.coeFn_mk, BitString.chi_singleton]
      exact (BitString.sum_signVal_eq_card_sub_two_mul_weight x).symm
  | k + 2 => by
      have ih0 := krawtchouk_eval_weight_eq_sum_powersetCard x k
      have ih1 := krawtchouk_eval_weight_eq_sum_powersetCard x (k + 1)
      have hrec1 := krawtchouk_eval_recurrence (Fintype.card ι) k (BitString.weight x : ℝ)
      have hrec2 := sum_powersetCard_chi_recurrence x k
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      rw [ih0, ih1] at hrec1
      exact mul_left_cancel₀ hk2 (hrec1.trans hrec2.symm)

private theorem sum_range_choose_mul_eq_sum_bitString (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * f m =
      ∑ x : BitString n, f (BitString.weight x) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := BitString.weight) (t := Finset.range (n + 1))
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (BitString.weight_le_length x)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hlayer : ∑ x ∈ BitString.weightLayer n m, f (BitString.weight x) =
      (n.choose m : ℝ) * f m := by
    calc ∑ x ∈ BitString.weightLayer n m, f (BitString.weight x)
        = ∑ _x ∈ BitString.weightLayer n m, f m :=
          Finset.sum_congr rfl fun x hx => by rw [BitString.mem_weightLayer.mp hx]
      _ = (n.choose m : ℝ) * f m := by
          rw [Finset.sum_const, BitString.card_weightLayer, nsmul_eq_mul]
  exact hlayer.symm

private theorem krawtchouk_eval_weight_fin {n : ℕ} (x : BitString n) (k : ℕ) :
    (krawtchouk n k).eval (BitString.weight x : ℝ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, BitString.chi ℝ S x := by
  simpa only [Fintype.card_fin] using
    krawtchouk_eval_weight_eq_sum_powersetCard (ι := Fin n) x k

private theorem krawtchouk_eval_weight_fin_mul {n : ℕ} (x : BitString n) (j ℓ : ℕ) :
    (krawtchouk n j).eval (BitString.weight x : ℝ) *
        (krawtchouk n ℓ).eval (BitString.weight x : ℝ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
          BitString.chi ℝ (symmDiff S T) x := by
  rw [krawtchouk_eval_weight_fin x j, krawtchouk_eval_weight_fin x ℓ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => BitString.chi_mul_chi S T x

/-- **Krawtchouk orthogonality** [MacWilliamsSloane1977] [McElieceRodemichRumseyWelch1977]:
for all `n, k, ℓ : ℕ`,
`∑_{m ≤ n} C(n, m) K_k(m; n) K_ℓ(m; n) = if k = ℓ then 2 ^ n C(n, k) else 0`. -/
theorem sum_choose_mul_krawtchouk_mul_krawtchouk (n k ℓ : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (krawtchouk n k).eval (m : ℝ) *
        (krawtchouk n ℓ).eval (m : ℝ) =
      if k = ℓ then (2 : ℝ) ^ n * (n.choose k : ℝ) else 0 := by
  calc ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (krawtchouk n k).eval (m : ℝ) *
          (krawtchouk n ℓ).eval (m : ℝ)
      = ∑ x : BitString n, (krawtchouk n k).eval (BitString.weight x : ℝ) *
          (krawtchouk n ℓ).eval (BitString.weight x : ℝ) := by
        simpa only [mul_assoc] using
          sum_range_choose_mul_eq_sum_bitString n
            fun m => (krawtchouk n k).eval (m : ℝ) * (krawtchouk n ℓ).eval (m : ℝ)
    _ = ∑ x : BitString n,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
              BitString.chi ℝ (symmDiff S T) x := by
        simp_rw [krawtchouk_eval_weight_fin_mul]
    _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ x : BitString n,
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
              BitString.chi ℝ (symmDiff S T) x := Finset.sum_comm
    _ = if k = ℓ then (2 : ℝ) ^ n * (n.choose k : ℝ) else 0 := by
        have hswap : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ x : BitString n, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
              BitString.chi ℝ (symmDiff S T) x =
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
              if S = T then (2 : ℝ) ^ n else 0 := fun S _ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [BitString.sum_chi, Fintype.card_fin]
          have hsd : (symmDiff S T = ∅) ↔ (S = T) := by
            rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
          simp only [hsd]
        rw [Finset.sum_congr rfl hswap]
        by_cases hkl : k = ℓ
        · subst hkl
          simp only [↓reduceIte]
          have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                if S = T then (2 : ℝ) ^ n else 0) = (2 : ℝ) ^ n := fun S hS => by
            simp only [Finset.sum_ite_eq, hS, ↓reduceIte]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        · simp only [hkl, ↓reduceIte]
          refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun T hT => ?_
          have hne : S ≠ T := fun h => hkl (by
            rw [← (Finset.mem_powersetCard.mp hS).2, ← (Finset.mem_powersetCard.mp hT).2, h])
          simp only [hne, ↓reduceIte]

/-- Every polynomial of degree at most `m` is a real linear combination of `K_0, …, K_m`. -/
theorem exists_krawtchouk_linear_comb (n : ℕ) :
    ∀ (m : ℕ) (P : Polynomial ℝ), P.natDegree ≤ m →
      ∃ c : ℕ → ℝ, P = ∑ j ∈ Finset.range (m + 1), Polynomial.C (c j) * krawtchouk n j
  | 0, P, hP => by
      refine ⟨fun _ => P.coeff 0, ?_⟩
      rw [Finset.sum_range_one, krawtchouk_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
  | m + 1, P, hP => by
      let α : ℝ := P.coeff (m + 1) / (krawtchouk n (m + 1)).leadingCoeff
      let Q : Polynomial ℝ := P - Polynomial.C α * krawtchouk n (m + 1)
      have hlc_ne : (krawtchouk n (m + 1)).leadingCoeff ≠ 0 := by
        rw [leadingCoeff_krawtchouk]
        exact div_ne_zero (pow_ne_zero _ (by norm_num))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hQ_deg : Q.natDegree ≤ m := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
        have hP0 : ∀ r > m + 1, P.coeff r = 0 := fun r hr =>
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hr)
        have hK0 : ∀ r > m + 1, (krawtchouk n (m + 1)).coeff r = 0 := fun r hr =>
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_krawtchouk]; exact hr)
        simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hgt
        · have hcoeff : (krawtchouk n (m + 1)).coeff (m + 1) =
              (krawtchouk n (m + 1)).leadingCoeff := by
            simpa only [natDegree_krawtchouk] using
              (Polynomial.coeff_natDegree (p := krawtchouk n (m + 1)))
          rw [hcoeff]
          dsimp only [α]
          rw [div_mul_cancel₀ _ hlc_ne, sub_self]
        · rw [hP0 r hgt, hK0 r hgt, mul_zero, sub_zero]
      obtain ⟨c, hQ⟩ := exists_krawtchouk_linear_comb n m Q hQ_deg
      refine ⟨fun j => if j = m + 1 then α else c j, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum : ∑ j ∈ Finset.range (m + 1),
          Polynomial.C (if j = m + 1 then α else c j) * krawtchouk n j = Q := by
        rw [hQ]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Nat.ne_of_lt (Finset.mem_range.mp hj), ↓reduceIte]
      rw [hsum]
      simp [Q]

/-- **Orthogonality against lower-degree polynomials**: for any `P : Polynomial ℝ`
with `P.natDegree < k`, `∑_{m ≤ n} C(n, m) K_k(m; n) P(m) = 0`. -/
theorem sum_choose_mul_krawtchouk_mul_poly_eq_zero {n k : ℕ}
    {P : Polynomial ℝ} (hP : P.natDegree < k) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (krawtchouk n k).eval (m : ℝ) *
        P.eval (m : ℝ) = 0 := by
  cases k with
  | zero => exact absurd hP (Nat.not_lt_zero _)
  | succ k' =>
      obtain ⟨c, rfl⟩ := exists_krawtchouk_linear_comb n k' P (Nat.lt_succ_iff.mp hP)
      have heval : ∀ m : ℕ,
          (∑ j ∈ Finset.range (k' + 1), Polynomial.C (c j) * krawtchouk n j).eval (m : ℝ) =
            ∑ j ∈ Finset.range (k' + 1), c j * (krawtchouk n j).eval (m : ℝ) := fun m => by
        change Polynomial.evalRingHom (m : ℝ)
            (∑ j ∈ Finset.range (k' + 1), Polynomial.C (c j) * krawtchouk n j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      simp_rw [heval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j < k' + 1 := Finset.mem_range.mp hj
      have hterm : ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * (krawtchouk n (k' + 1)).eval (m : ℝ) *
            (c j * (krawtchouk n j).eval (m : ℝ)) =
          c j * ∑ m ∈ Finset.range (n + 1),
            (n.choose m : ℝ) * (krawtchouk n (k' + 1)).eval (m : ℝ) *
              (krawtchouk n j).eval (m : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      have hne : k' + 1 ≠ j := by omega
      rw [hterm, sum_choose_mul_krawtchouk_mul_krawtchouk]
      simp only [hne, ↓reduceIte, mul_zero]

/-- **Krawtchouk reciprocity / symmetry**: for all `n, k, m : ℕ`,
`C(n, m) K_k(m; n) = C(n, k) K_m(k; n)`. -/
theorem choose_mul_krawtchouk_eq (n k m : ℕ) :
    (n.choose m : ℝ) * (krawtchouk n k).eval (m : ℝ) =
      (n.choose k : ℝ) * (krawtchouk n m).eval (k : ℝ) := by
  let chiSet (S T : Finset (Fin n)) : ℝ :=
    BitString.chi ℝ S (fun i => decide (i ∈ T))
  have hsym : ∀ S T : Finset (Fin n), chiSet S T = chiSet T S := fun S T => by
    simp only [chiSet, BitString.chi_eq_prod_univ]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
  have hwt : ∀ T : Finset (Fin n),
      BitString.weight (fun i : Fin n => decide (i ∈ T)) = T.card := fun T => by
    rw [BitString.weight]
    congr 1
    ext i
    simp
  have hcount (a b : ℕ) :
      (n.choose a : ℝ) * (krawtchouk n b).eval (a : ℝ) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b, chiSet S T := by
    have hinner : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b, chiSet S T) =
          (krawtchouk n b).eval (a : ℝ) := fun T hT => by
      have h := krawtchouk_eval_weight_eq_sum_powersetCard (ι := Fin n)
        (fun i => decide (i ∈ T)) b
      rw [Fintype.card_fin, hwt, (Finset.mem_powersetCard.mp hT).2] at h
      exact h.symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcount m k, hcount k m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => hsym S T

/-- Evaluation at `1`: for `n ≠ 0`, `K_k(1; n) = C(n, k) (n - 2 k) / n`. -/
theorem krawtchouk_eval_one {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (krawtchouk n k).eval 1 = (n.choose k : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (n : ℝ) := by
  have h := choose_mul_krawtchouk_eq n k 1
  simp only [Nat.choose_one_right, Nat.cast_one, krawtchouk_one, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at h
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact eq_div_of_mul_eq hnR (by linarith)

/-- The `k`-th Krawtchouk expansion coefficient of a real polynomial `f` on `{0, …, n}`. -/
@[expose] noncomputable def krawtchoukCoeff (n : ℕ) (f : Polynomial ℝ) (k : ℕ) : ℝ :=
  (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * f.eval (m : ℝ) *
      (krawtchouk n k).eval (m : ℝ)) /
    ((2 : ℝ) ^ n * (n.choose k : ℝ))

/-- `krawtchoukCoeff n f k` depends only on the values of `f` on `{0, …, n}`. -/
theorem krawtchoukCoeff_congr {n : ℕ} {f g : Polynomial ℝ}
    (h : ∀ m ≤ n, f.eval (m : ℝ) = g.eval (m : ℝ)) (k : ℕ) :
    krawtchoukCoeff n f k = krawtchoukCoeff n g k := by
  rw [krawtchoukCoeff, krawtchoukCoeff]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [h m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

/-- `krawtchoukCoeff n 0 k = 0`. -/
theorem krawtchoukCoeff_zero (n k : ℕ) : krawtchoukCoeff n 0 k = 0 := by
  simp [krawtchoukCoeff]

/-- `krawtchoukCoeff` is additive in `f`. -/
theorem krawtchoukCoeff_add (n : ℕ) (f g : Polynomial ℝ) (k : ℕ) :
    krawtchoukCoeff n (f + g) k = krawtchoukCoeff n f k + krawtchoukCoeff n g k := by
  simp only [krawtchoukCoeff, Polynomial.eval_add, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => by ring

/-- `krawtchoukCoeff` respects subtraction in `f`. -/
theorem krawtchoukCoeff_sub (n : ℕ) (f g : Polynomial ℝ) (k : ℕ) :
    krawtchoukCoeff n (f - g) k = krawtchoukCoeff n f k - krawtchoukCoeff n g k := by
  simp only [krawtchoukCoeff, Polynomial.eval_sub, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => by ring

/-- `krawtchoukCoeff` is homogeneous in `f`. -/
theorem krawtchoukCoeff_C_mul (n : ℕ) (c : ℝ) (f : Polynomial ℝ) (k : ℕ) :
    krawtchoukCoeff n (Polynomial.C c * f) k = c * krawtchoukCoeff n f k := by
  rw [krawtchoukCoeff, krawtchoukCoeff, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- `krawtchoukCoeff` distributes over finite sums of polynomials. -/
theorem krawtchoukCoeff_sum {α : Type*} (s : Finset α) (n : ℕ) (f : α → Polynomial ℝ) (k : ℕ) :
    krawtchoukCoeff n (∑ i ∈ s, f i) k = ∑ i ∈ s, krawtchoukCoeff n (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [krawtchoukCoeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, krawtchoukCoeff_add, Finset.sum_insert ha, ih]

/-- The Krawtchouk coefficients of `krawtchouk n j` (`j ≤ n`) are `δ_{j, k}`. -/
theorem krawtchoukCoeff_krawtchouk {n j : ℕ} (hj : j ≤ n) (k : ℕ) :
    krawtchoukCoeff n (krawtchouk n j) k = if j = k then 1 else 0 := by
  rw [krawtchoukCoeff, sum_choose_mul_krawtchouk_mul_krawtchouk]
  by_cases hjk : j = k
  · subst hjk
    have hden : (2 : ℝ) ^ n * (n.choose j : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne')
    simp only [↓reduceIte, div_self hden]
  · simp only [hjk, ↓reduceIte, zero_div]

/-- **Krawtchouk-basis expansion on `{0, …, n}`**: every real polynomial `f` agrees on all
integers `m ≤ n` with `∑_{k ≤ n} krawtchoukCoeff n f k · K_k(m; n)`. -/
theorem poly_eval_eq_sum_krawtchoukCoeff (n : ℕ) (f : Polynomial ℝ) {m : ℕ} (hm : m ≤ n) :
    f.eval (m : ℝ) =
      ∑ k ∈ Finset.range (n + 1), krawtchoukCoeff n f k * (krawtchouk n k).eval (m : ℝ) := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hcm : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  have hstep :
      ∑ k ∈ Finset.range (n + 1), krawtchoukCoeff n f k * (krawtchouk n k).eval (m : ℝ) =
      ∑ j ∈ Finset.range (n + 1),
        (f.eval (j : ℝ) / ((2 : ℝ) ^ n * (n.choose m : ℝ))) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (krawtchouk n j).eval (k : ℝ) * (krawtchouk n m).eval (k : ℝ) := by
    have hterm : ∀ k ∈ Finset.range (n + 1),
        krawtchoukCoeff n f k * (krawtchouk n k).eval (m : ℝ) =
          ∑ j ∈ Finset.range (n + 1),
            (f.eval (j : ℝ) / ((2 : ℝ) ^ n * (n.choose m : ℝ))) *
              ((n.choose k : ℝ) * (krawtchouk n j).eval (k : ℝ) *
                (krawtchouk n m).eval (k : ℝ)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hck : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      rw [krawtchoukCoeff, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsym_j := choose_mul_krawtchouk_eq n k j
      have hsym_m := choose_mul_krawtchouk_eq n k m
      field_simp [h2, hcm, hck]
      calc (n.choose j : ℝ) * f.eval (j : ℝ) * (krawtchouk n k).eval (j : ℝ) *
              (krawtchouk n k).eval (m : ℝ) * (n.choose m : ℝ)
          = f.eval (j : ℝ) * (((n.choose j : ℝ) * (krawtchouk n k).eval (j : ℝ)) *
              ((n.choose m : ℝ) * (krawtchouk n k).eval (m : ℝ))) := by ring
        _ = f.eval (j : ℝ) * (((n.choose k : ℝ) * (krawtchouk n j).eval (k : ℝ)) *
              ((n.choose k : ℝ) * (krawtchouk n m).eval (k : ℝ))) := by rw [hsym_j, hsym_m]
        _ = f.eval (j : ℝ) * (n.choose k : ℝ) ^ 2 * (krawtchouk n j).eval (k : ℝ) *
              (krawtchouk n m).eval (k : ℝ) := by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [hstep]
  have horth : ∀ j ∈ Finset.range (n + 1),
      (f.eval (j : ℝ) / ((2 : ℝ) ^ n * (n.choose m : ℝ))) *
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (krawtchouk n j).eval (k : ℝ) * (krawtchouk n m).eval (k : ℝ)) =
      if j = m then f.eval (m : ℝ) else 0 := by
    intro j _
    rw [sum_choose_mul_krawtchouk_mul_krawtchouk]
    by_cases hjm : j = m
    · subst hjm
      simp only [↓reduceIte, div_mul_cancel₀ _ (mul_ne_zero h2 hcm)]
    · simp only [hjm, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl horth]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_of_le hm, ↓reduceIte]

/-- Triple-Krawtchouk sum is nonnegative (Hamming association scheme intersection numbers):
`0 ≤ ∑_{m ≤ n} C(n, m) K_j(m; n) K_ℓ(m; n) K_r(m; n)`. -/
theorem sum_choose_mul_krawtchouk_triple_nonneg (n j ℓ r : ℕ) :
    0 ≤ ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
        (krawtchouk n j).eval (m : ℝ) * (krawtchouk n ℓ).eval (m : ℝ) *
        (krawtchouk n r).eval (m : ℝ) := by
  have hlhs : ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
        (krawtchouk n j).eval (m : ℝ) * (krawtchouk n ℓ).eval (m : ℝ) *
        (krawtchouk n r).eval (m : ℝ) =
      ∑ x : BitString n, (krawtchouk n j).eval (BitString.weight x : ℝ) *
        (krawtchouk n ℓ).eval (BitString.weight x : ℝ) *
        (krawtchouk n r).eval (BitString.weight x : ℝ) := by
    simpa only [mul_assoc] using
      sum_range_choose_mul_eq_sum_bitString n
        fun m => (krawtchouk n j).eval (m : ℝ) * (krawtchouk n ℓ).eval (m : ℝ) *
          (krawtchouk n r).eval (m : ℝ)
  rw [hlhs]
  have hchar : ∀ x : BitString n,
      (krawtchouk n j).eval (BitString.weight x : ℝ) *
          (krawtchouk n ℓ).eval (BitString.weight x : ℝ) *
          (krawtchouk n r).eval (BitString.weight x : ℝ) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
            ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              BitString.chi ℝ (symmDiff (symmDiff S T) U) x := fun x => by
    rw [krawtchouk_eval_weight_fin_mul x j ℓ, krawtchouk_eval_weight_fin x r, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => BitString.chi_mul_chi (symmDiff S T) U x
  simp_rw [hchar]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun T _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun U _ => ?_
  rw [BitString.sum_chi]
  split_ifs <;> positivity

/-- **Nonnegative linearization of products** [McElieceRodemichRumseyWelch1977]:
if `f` and `g` both have nonnegative Krawtchouk coefficients on `{0, …, n}`, then so does `f * g`.
-/
theorem krawtchoukCoeff_mul_nonneg {n : ℕ} {f g : Polynomial ℝ}
    (hf : ∀ j ∈ Finset.range (n + 1), 0 ≤ krawtchoukCoeff n f j)
    (hg : ∀ ℓ ∈ Finset.range (n + 1), 0 ≤ krawtchoukCoeff n g ℓ)
    (r : ℕ) :
    0 ≤ krawtchoukCoeff n (f * g) r := by
  rw [krawtchoukCoeff]
  refine div_nonneg ?_ (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  have hpt : ∀ m ∈ Finset.range (n + 1),
      (n.choose m : ℝ) * (f * g).eval (m : ℝ) * (krawtchouk n r).eval (m : ℝ) =
        ∑ j ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (n + 1),
          krawtchoukCoeff n f j * krawtchoukCoeff n g ℓ *
            ((n.choose m : ℝ) * (krawtchouk n j).eval (m : ℝ) *
              (krawtchouk n ℓ).eval (m : ℝ) * (krawtchouk n r).eval (m : ℝ)) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Polynomial.eval_mul, poly_eval_eq_sum_krawtchoukCoeff n f hmn,
      poly_eval_eq_sum_krawtchoukCoeff n g hmn, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_nonneg fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun ℓ hℓ => ?_
  rw [← Finset.mul_sum]
  exact mul_nonneg (mul_nonneg (hf j hj) (hg ℓ hℓ))
    (sum_choose_mul_krawtchouk_triple_nonneg n j ℓ r)

end CharacterSum

/-! ### Three-term orthogonal family and Christoffel–Darboux identity -/

section ChristoffelDarboux

private theorem poly_C_inv_two_mul_two : Polynomial.C ((2 : ℝ)⁻¹) * (2 : Polynomial ℝ) = 1 := by
  rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, inv_mul_cancel₀ (by norm_num), Polynomial.C_1]

private theorem krawtchouk_three_term_zero (n : ℕ) :
    Polynomial.X * krawtchouk n 0 =
      Polynomial.C (-((((0 : ℕ) : ℝ) + 1) / 2)) * krawtchouk n 1 +
        Polynomial.C ((n : ℝ) / 2) * krawtchouk n 0 := by
  rw [krawtchouk_zero, krawtchouk_one, Nat.cast_zero, zero_add, div_eq_inv_mul, div_eq_inv_mul,
    Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_1, mul_one]
  linear_combination -Polynomial.X * poly_C_inv_two_mul_two

private theorem krawtchouk_three_term (n k : ℕ) (hk1 : 1 ≤ k) :
    Polynomial.X * krawtchouk n k =
      Polynomial.C (-(((k : ℝ) + 1) / 2)) * krawtchouk n (k + 1) +
        Polynomial.C ((n : ℝ) / 2) * krawtchouk n k +
        Polynomial.C (-(((n : ℝ) - (k : ℝ) + 1) / 2)) * krawtchouk n (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hrec : Polynomial.C ((m : ℝ) + 2) * krawtchouk n (m + 2) =
      (Polynomial.C (n : ℝ) - 2 * Polynomial.X) * krawtchouk n (m + 1) -
        Polynomial.C ((n : ℝ) - (m : ℝ)) * krawtchouk n m := by
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [krawtchouk, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hm2, Polynomial.C_1, one_mul]
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have h1 : Polynomial.C (-((((m + 1 : ℕ) : ℝ) + 1) / 2)) =
      -Polynomial.C (2⁻¹ : ℝ) * Polynomial.C ((m : ℝ) + 2) := by
    push_cast
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, Polynomial.C_neg, div_eq_inv_mul,
      Polynomial.C_mul]
    ring
  have h2 : Polynomial.C ((n : ℝ) / 2) = Polynomial.C (2⁻¹ : ℝ) * Polynomial.C (n : ℝ) := by
    rw [div_eq_inv_mul, Polynomial.C_mul]
  have h3 : Polynomial.C (-(((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2)) =
      -Polynomial.C (2⁻¹ : ℝ) * Polynomial.C ((n : ℝ) - (m : ℝ)) := by
    push_cast
    rw [show (n : ℝ) - ((m : ℝ) + 1) + 1 = (n : ℝ) - (m : ℝ) by ring, Polynomial.C_neg,
      div_eq_inv_mul, Polynomial.C_mul]
    ring
  rw [h1, h2, h3, show m + 1 + 1 = m + 2 from rfl]
  linear_combination Polynomial.C (2⁻¹ : ℝ) * hrec -
    (Polynomial.X * krawtchouk n (m + 1)) * poly_C_inv_two_mul_two

private theorem krawtchouk_dualWeight_mul_c (n k : ℕ) (hk : k < n) :
    (n.choose (k + 1) : ℝ)⁻¹ * -(((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / 2) =
      (n.choose k : ℝ)⁻¹ * -(((k : ℝ) + 1) / 2) := by
  have hck_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk.le)
  have hck1_pos : (0 : ℝ) < (n.choose (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hratio : ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) =
      ((n : ℝ) - (k : ℝ)) * (n.choose k : ℝ) := by
    have hnat : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
      linarith [Nat.choose_succ_right_eq n k]
    rw [← Nat.cast_add_one, ← Nat.cast_sub hk.le]
    exact_mod_cast hnat
  push_cast
  field_simp [hck_pos.ne', hck1_pos.ne']
  linarith

/-- Binary Krawtchouk polynomials `krawtchouk n` bundled as a
`Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily n` with `a_k = -(k + 1) / 2`, `b_k = n / 2`,
`c_k = -(n - k + 1) / 2`, discrete weights `C(n, i)`, and dual weights `C(n, k)⁻¹`. -/
noncomputable def krawtchoukFamily (n : ℕ) :
    Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily n where
  poly := krawtchouk n
  a k := -(((k : ℝ) + 1) / 2)
  b _ := (n : ℝ) / 2
  c k := -(((n : ℝ) - (k : ℝ) + 1) / 2)
  weight i := (n.choose i : ℝ)
  dualWeight k := (n.choose k : ℝ)⁻¹
  poly_zero := krawtchouk_zero n
  natDegree_poly k _ := natDegree_krawtchouk n k
  eval_zero_pos k hk := (krawtchouk_eval_zero n k).symm ▸ Nat.cast_pos.mpr (Nat.choose_pos hk)
  weight_nonneg i _ := Nat.cast_nonneg _
  weight_zero_pos := by simp
  orth_poly hk hQ := sum_choose_mul_krawtchouk_mul_poly_eq_zero hQ
  dualWeight_zero := by simp
  dualWeight_pos k hk := inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hk))
  a_neg k _ := neg_lt_zero.mpr (by positivity)
  c_neg k _ hk := by cast_linarith
  three_term_zero _ := krawtchouk_three_term_zero n
  three_term k hk1 _ := krawtchouk_three_term n k hk1
  dualWeight_mul_c k hk := krawtchouk_dualWeight_mul_c n k hk

@[simp] theorem krawtchoukFamily_poly (n : ℕ) : (krawtchoukFamily n).poly = krawtchouk n := by rfl
@[simp] theorem krawtchoukFamily_a (n k : ℕ) :
    (krawtchoukFamily n).a k = -(((k : ℝ) + 1) / 2) := by rfl
@[simp] theorem krawtchoukFamily_b (n k : ℕ) : (krawtchoukFamily n).b k = (n : ℝ) / 2 := by rfl
@[simp] theorem krawtchoukFamily_c (n k : ℕ) :
    (krawtchoukFamily n).c k = -(((n : ℝ) - (k : ℝ) + 1) / 2) := by rfl
@[simp] theorem krawtchoukFamily_weight (n i : ℕ) :
    (krawtchoukFamily n).weight i = (n.choose i : ℝ) := by rfl
@[simp] theorem krawtchoukFamily_dualWeight (n k : ℕ) :
    (krawtchoukFamily n).dualWeight k = (n.choose k : ℝ)⁻¹ := by rfl

/-- **Christoffel–Darboux identity for binary Krawtchouk polynomials**
[McElieceRodemichRumseyWelch1977] [MacWilliamsSloane1977]: for every `t < n` and all `x, a : ℝ`,
`((t + 1) / C(n, t)) (K_{t + 1}(x; n) K_t(a; n) - K_t(x; n) K_{t + 1}(a; n)) =`
`2 (a - x) ∑_{k ≤ t} K_k(x; n) K_k(a; n) / C(n, k)`. -/
theorem krawtchouk_christoffel_darboux {n t : ℕ} (ht : t < n) (x a : ℝ) :
    (((t : ℝ) + 1) / (n.choose t : ℝ)) *
        ((krawtchouk n (t + 1)).eval x * (krawtchouk n t).eval a -
          (krawtchouk n t).eval x * (krawtchouk n (t + 1)).eval a) =
      2 * (a - x) * ∑ k ∈ Finset.range (t + 1),
        (krawtchouk n k).eval x * (krawtchouk n k).eval a / (n.choose k : ℝ) := by
  have hcd := (krawtchoukFamily n).christoffel_darboux ht x a
  simp only [krawtchoukFamily_poly, krawtchoukFamily_a, krawtchoukFamily_dualWeight, neg_neg] at hcd
  have hsum :
      ∑ k ∈ Finset.range (t + 1),
          (n.choose k : ℝ)⁻¹ * (krawtchouk n k).eval x * (krawtchouk n k).eval a =
        ∑ k ∈ Finset.range (t + 1),
          (krawtchouk n k).eval x * (krawtchouk n k).eval a / (n.choose k : ℝ) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum] at hcd
  linear_combination 2 * hcd

end ChristoffelDarboux

/-! ### Distance distribution, MacWilliams–Delsarte inequalities, and Delsarte's LP bound -/

section DelsarteLP

variable {ι : Type*} [Fintype ι]

/-- Distance distribution `A_j(C) = |{(c, c') ∈ C × C | d_H(c, c') = j}| / |C|` of a finite
binary code `C : Finset (ι → Bool)` [Delsarte1972] [MacWilliamsSloane1977]. -/
@[expose] noncomputable def distanceDistribution (C : Finset (ι → Bool)) (j : ℕ) : ℝ :=
  (((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = j).card : ℝ) / (C.card : ℝ)

/-- Every entry of `distanceDistribution` is nonnegative. -/
theorem distanceDistribution_nonneg (C : Finset (ι → Bool)) (j : ℕ) :
    0 ≤ distanceDistribution C j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For a nonempty code `C`, `A_0(C) = 1`. -/
theorem distanceDistribution_zero {C : Finset (ι → Bool)} (hC : C.Nonempty) :
    distanceDistribution C 0 = 1 := by
  classical
  have hdiag : (C ×ˢ C).filter (fun p => hammingDist p.1 p.2 = 0) = C.image fun c => (c, c) := by
    ext ⟨c, c'⟩
    simp only [Finset.mem_filter, Finset.mem_product, hammingDist_eq_zero, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hc, _⟩, rfl⟩
      exact ⟨c, hc, rfl, rfl⟩
    · rintro ⟨a, ha, rfl, rfl⟩
      exact ⟨⟨ha, ha⟩, rfl⟩
  rw [distanceDistribution, hdiag, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
  exact div_self (Nat.cast_ne_zero.mpr hC.card_pos.ne')

/-- For a nonempty code `C`, `∑_{j ≤ |ι|} A_j(C) = |C|`. -/
theorem sum_distanceDistribution {C : Finset (ι → Bool)} (hC : C.Nonempty) :
    ∑ j ∈ Finset.range (Fintype.card ι + 1), distanceDistribution C j = (C.card : ℝ) := by
  simp only [distanceDistribution, ← Finset.sum_div]
  have hsum : ∑ j ∈ Finset.range (Fintype.card ι + 1),
        (((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = j).card : ℝ) =
      ((C.card : ℝ) * (C.card : ℝ)) := by
    have hnat : ∑ j ∈ Finset.range (Fintype.card ι + 1),
          ((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = j).card = (C ×ˢ C).card := by
      have hpart := Finset.sum_card_fiberwise_eq_card_filter (C ×ˢ C)
        (Finset.range (Fintype.card ι + 1)) (fun p => hammingDist p.1 p.2)
      rw [hpart]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_iff_left_iff_imp]
      intro _
      exact hammingDist_le_card_fintype
    have hcast : (∑ j ∈ Finset.range (Fintype.card ι + 1),
        (((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = j).card : ℝ)) = ((C ×ˢ C).card : ℝ) := by
      exact_mod_cast hnat
    rw [hcast, Finset.card_product, Nat.cast_mul]
  rw [hsum, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hC.card_pos.ne')]

/-- If `minDist C ≥ d`, then `A_j(C) = 0` for every `1 ≤ j < d`. -/
theorem distanceDistribution_eq_zero_of_lt_minDist {C : Finset (ι → Bool)} {d j : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → Bool))) (hj0 : 1 ≤ j) (hjd : j < d) :
    distanceDistribution C j = 0 := by
  have hempty : (C ×ˢ C).filter (fun p => hammingDist p.1 p.2 = j) = ∅ := by
    ext ⟨c, c'⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hc, hc'⟩ hdist
    have hne : c ≠ c' := fun h => by
      subst h
      rw [hammingDist_self] at hdist
      omega
    have hge : d ≤ hammingDist c c' := by
      have := le_minDist_iff.mp hd c hc c' hc' hne
      exact_mod_cast this
    omega
  rw [distanceDistribution, hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **MacWilliams–Delsarte inequality** [Delsarte1972] [Delsarte1973] [MacWilliamsSloane1977]:
for every nonempty binary code `C : Finset (ι → Bool)` and every `k : ℕ`,
`0 ≤ ∑_{j ≤ |ι|} A_j(C) · K_k(j; |ι|)`. -/
theorem sum_distanceDistribution_mul_krawtchouk_nonneg {C : Finset (ι → Bool)} (hC : C.Nonempty)
    (k : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (Fintype.card ι + 1),
        distanceDistribution C j * (krawtchouk (Fintype.card ι) k).eval (j : ℝ) := by
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hrew : (C.card : ℝ) *
        (∑ j ∈ Finset.range (Fintype.card ι + 1),
          distanceDistribution C j * (krawtchouk (Fintype.card ι) k).eval (j : ℝ)) =
      ∑ S ∈ Finset.univ.powersetCard k, (∑ c ∈ C, BitString.chi ℝ S c) ^ 2 := by
    have hstep1 :
        (C.card : ℝ) *
          (∑ j ∈ Finset.range (Fintype.card ι + 1),
            distanceDistribution C j * (krawtchouk (Fintype.card ι) k).eval (j : ℝ)) =
        ∑ p ∈ C ×ˢ C, (krawtchouk (Fintype.card ι) k).eval (hammingDist p.1 p.2 : ℝ) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (Fintype.card ι + 1),
          (C.card : ℝ) * (distanceDistribution C j *
              (krawtchouk (Fintype.card ι) k).eval (j : ℝ)) =
            ∑ p ∈ (C ×ˢ C).filter (fun p => hammingDist p.1 p.2 = j),
              (krawtchouk (Fintype.card ι) k).eval (hammingDist p.1 p.2 : ℝ) := by
        intro j _
        rw [distanceDistribution, ← mul_assoc, mul_div_cancel₀ _ hC_pos.ne']
        calc (((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = j).card : ℝ) *
                (krawtchouk (Fintype.card ι) k).eval (j : ℝ)
            = ∑ _p ∈ (C ×ˢ C).filter (fun p => hammingDist p.1 p.2 = j),
                (krawtchouk (Fintype.card ι) k).eval (j : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ p ∈ (C ×ˢ C).filter (fun p => hammingDist p.1 p.2 = j),
                (krawtchouk (Fintype.card ι) k).eval (hammingDist p.1 p.2 : ℝ) :=
              Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_fiberwise_of_maps_to]
      intro p _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hammingDist_le_card_fintype)
    rw [hstep1, Finset.sum_product]
    have hchar : ∀ c c' : ι → Bool,
        (krawtchouk (Fintype.card ι) k).eval (hammingDist c c' : ℝ) =
          ∑ S ∈ Finset.univ.powersetCard k, BitString.chi ℝ S c * BitString.chi ℝ S c' := by
      intro c c'
      rw [BitString.hammingDist_eq_weight_add, krawtchouk_eval_weight_eq_sum_powersetCard]
      exact Finset.sum_congr rfl fun S _ => BitString.chi_add S c c'
    simp_rw [hchar]
    rw [Finset.sum_comm]
    have hinner : ∀ c : ι → Bool,
        ∑ c' ∈ C, ∑ S ∈ Finset.univ.powersetCard k,
            BitString.chi ℝ S c * BitString.chi ℝ S c' =
          ∑ S ∈ Finset.univ.powersetCard k,
            ∑ c' ∈ C, BitString.chi ℝ S c * BitString.chi ℝ S c' := fun _ => Finset.sum_comm
    have hswap :
        ∑ c ∈ C, ∑ c' ∈ C, ∑ S ∈ Finset.univ.powersetCard k,
            BitString.chi ℝ S c * BitString.chi ℝ S c' =
          ∑ S ∈ Finset.univ.powersetCard k, (∑ c ∈ C, BitString.chi ℝ S c) ^ 2 := by
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    rw [← Finset.sum_comm]
    exact hswap
  have hnonneg : 0 ≤ (C.card : ℝ) *
      (∑ j ∈ Finset.range (Fintype.card ι + 1),
        distanceDistribution C j * (krawtchouk (Fintype.card ι) k).eval (j : ℝ)) := by
    rw [hrew]
    exact Finset.sum_nonneg fun S _ => sq_nonneg _
  exact nonneg_of_mul_nonneg_right hnonneg hC_pos

/-- **Delsarte's Linear Programming Bound** (polynomial form) [Delsarte1972] [Delsarte1973]
[McElieceRodemichRumseyWelch1977]: if `C : Finset (ι → Bool)` is a binary code of
minimum distance at least `d` and `f : Polynomial ℝ` satisfies
* `0 < krawtchoukCoeff |ι| f 0`,
* `0 ≤ krawtchoukCoeff |ι| f k` for all `k ≤ |ι|`, and
* `f.eval j ≤ 0` for all `d ≤ j ≤ |ι|`,
then `|C| ≤ f(0) / krawtchoukCoeff |ι| f 0`. -/
theorem delsarte_lp_bound {C : Finset (ι → Bool)} {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → Bool)))
    {f : Polynomial ℝ}
    (hf0 : 0 < krawtchoukCoeff (Fintype.card ι) f 0)
    (hfk : ∀ k ∈ Finset.range (Fintype.card ι + 1), 0 ≤ krawtchoukCoeff (Fintype.card ι) f k)
    (hfneg : ∀ j ∈ Finset.Icc d (Fintype.card ι), f.eval (j : ℝ) ≤ 0) :
    (C.card : ℝ) ≤ f.eval 0 / krawtchoukCoeff (Fintype.card ι) f 0 := by
  set n := Fintype.card ι
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp only [Finset.card_empty, Nat.cast_zero]
    refine div_nonneg ?_ hf0.le
    have h0 := poly_eval_eq_sum_krawtchoukCoeff n f (Nat.zero_le n)
    rw [Nat.cast_zero] at h0
    rw [h0]
    exact Finset.sum_nonneg fun k hk => by
      rw [krawtchouk_eval_zero]
      exact mul_nonneg (hfk k hk) (Nat.cast_nonneg _)
  rw [le_div_iff₀ hf0]
  have hupper : ∑ j ∈ Finset.range (n + 1), distanceDistribution C j * f.eval (j : ℝ) ≤
      f.eval 0 := by
    have hsplit : ∑ j ∈ Finset.range (n + 1), distanceDistribution C j * f.eval (j : ℝ) =
        distanceDistribution C 0 * f.eval 0 +
          ∑ j ∈ (Finset.range (n + 1)).erase 0, distanceDistribution C j * f.eval (j : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos n)), Nat.cast_zero]
    rw [hsplit, distanceDistribution_zero hC, one_mul]
    have hrest : ∑ j ∈ (Finset.range (n + 1)).erase 0,
        distanceDistribution C j * f.eval (j : ℝ) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have hj0 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hj)
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
      by_cases hjd : j < d
      · rw [distanceDistribution_eq_zero_of_lt_minDist hd hj0 hjd, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (distanceDistribution_nonneg C j)
          (hfneg j (Finset.mem_Icc.mpr ⟨by omega, hjn⟩))
    linarith
  have hlower : (C.card : ℝ) * krawtchoukCoeff n f 0 ≤
      ∑ j ∈ Finset.range (n + 1), distanceDistribution C j * f.eval (j : ℝ) := by
    have hexpand : ∑ j ∈ Finset.range (n + 1), distanceDistribution C j * f.eval (j : ℝ) =
        ∑ k ∈ Finset.range (n + 1), krawtchoukCoeff n f k *
          ∑ j ∈ Finset.range (n + 1),
            distanceDistribution C j * (krawtchouk n k).eval (j : ℝ) := by
      have hpt : ∀ j ∈ Finset.range (n + 1),
          distanceDistribution C j * f.eval (j : ℝ) =
            ∑ k ∈ Finset.range (n + 1), krawtchoukCoeff n f k *
              (distanceDistribution C j * (krawtchouk n k).eval (j : ℝ)) := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [poly_eval_eq_sum_krawtchoukCoeff n f hjn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hexpand]
    have hsplit : ∑ k ∈ Finset.range (n + 1), krawtchoukCoeff n f k *
          (∑ j ∈ Finset.range (n + 1),
            distanceDistribution C j * (krawtchouk n k).eval (j : ℝ)) =
        krawtchoukCoeff n f 0 *
          (∑ j ∈ Finset.range (n + 1),
            distanceDistribution C j * (krawtchouk n 0).eval (j : ℝ)) +
        ∑ k ∈ (Finset.range (n + 1)).erase 0, krawtchoukCoeff n f k *
          (∑ j ∈ Finset.range (n + 1),
            distanceDistribution C j * (krawtchouk n k).eval (j : ℝ)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos n))).symm
    rw [hsplit]
    have h0term : krawtchoukCoeff n f 0 *
        (∑ j ∈ Finset.range (n + 1), distanceDistribution C j * (krawtchouk n 0).eval (j : ℝ)) =
        (C.card : ℝ) * krawtchoukCoeff n f 0 := by
      simp only [krawtchouk_zero, Polynomial.eval_one, mul_one]
      rw [sum_distanceDistribution hC, mul_comm]
    have hrest : 0 ≤ ∑ k ∈ (Finset.range (n + 1)).erase 0, krawtchoukCoeff n f k *
        (∑ j ∈ Finset.range (n + 1),
          distanceDistribution C j * (krawtchouk n k).eval (j : ℝ)) :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hfk k (Finset.mem_of_mem_erase hk))
        (sum_distanceDistribution_mul_krawtchouk_nonneg hC k)
    linarith
  exact hlower.trans hupper

/-- **Delsarte's Linear Programming Bound** (explicit Krawtchouk-coefficient form) [Delsarte1972]
[Delsarte1973]: given `α : ℕ → ℝ` with `α 0 > 0`, `α k ≥ 0` for `k ≤ |ι|`, and
`∑_{k ≤ |ι|} α k · K_k(j; |ι|) ≤ 0` for all `d ≤ j ≤ |ι|`, every code `C` of minimum
distance at least `d` satisfies `|C| ≤ (∑_{k ≤ |ι|} α k · C(|ι|, k)) / α 0`. -/
theorem delsarte_lp_bound_of_coeffs {C : Finset (ι → Bool)} {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → Bool)))
    (α : ℕ → ℝ) (hα0 : 0 < α 0)
    (hαk : ∀ k ∈ Finset.range (Fintype.card ι + 1), 0 ≤ α k)
    (hαneg : ∀ j ∈ Finset.Icc d (Fintype.card ι),
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        α k * (krawtchouk (Fintype.card ι) k).eval (j : ℝ) ≤ 0) :
    (C.card : ℝ) ≤
      (∑ k ∈ Finset.range (Fintype.card ι + 1), α k * ((Fintype.card ι).choose k : ℝ)) / α 0 := by
  set n := Fintype.card ι
  let f : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (α k) * krawtchouk n k
  have hf_eval : ∀ x : ℝ, f.eval x =
      ∑ k ∈ Finset.range (n + 1), α k * (krawtchouk n k).eval x := fun x => by
    change Polynomial.evalRingHom x
        (∑ k ∈ Finset.range (n + 1), Polynomial.C (α k) * krawtchouk n k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hf_coeff : ∀ r ∈ Finset.range (n + 1), krawtchoukCoeff n f r = α r := by
    intro r hr
    rw [krawtchoukCoeff_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        krawtchoukCoeff n (Polynomial.C (α k) * krawtchouk n k) r =
          if k = r then α r else 0 := fun k hk => by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [krawtchoukCoeff_C_mul, krawtchoukCoeff_krawtchouk hkn r]
      split_ifs with h
      · subst h; rw [mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_ite_eq', hr, ↓reduceIte]
  have hbound := delsarte_lp_bound hd (f := f)
    (by
      rw [hf_coeff 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
      exact hα0)
    (fun k hk => by
      rw [hf_coeff k hk]
      exact hαk k hk)
    (fun j hj => by rw [hf_eval]; exact hαneg j hj)
  rw [hf_coeff 0 (Finset.mem_range.mpr (Nat.succ_pos n)), hf_eval 0] at hbound
  simpa only [krawtchouk_eval_zero] using hbound

end DelsarteLP

end Cslib.Code
