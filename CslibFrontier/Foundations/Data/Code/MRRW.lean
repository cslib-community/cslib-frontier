/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Krawtchouk
public import CslibFrontier.Foundations.Data.Code.Linear
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Foundations.Data.Code.Plotkin.Asymptotic
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The McEliece–Rodemich–Rumsey–Welch linear programming bound

This module proves the **first McEliece–Rodemich–Rumsey–Welch (MRRW1) upper bound** on the size
and asymptotic rate of unrestricted binary codes [McElieceRodemichRumseyWelch1977], building on
the Krawtchouk polynomial library and Delsarte's linear programming bound in
`CslibFrontier.Foundations.Data.Code.Krawtchouk` [Delsarte1972] [Delsarte1973]
[MacWilliamsSloane1977]:

1. **Roots and interlacing of binary Krawtchouk polynomials:**
   For every `k ≤ n`, `krawtchouk n k` has `k` distinct simple real roots strictly inside `(0, n)`
   (`card_krawtchouk_roots`, `nodup_krawtchouk_roots`, `mem_Ioo_of_mem_krawtchouk_roots`).
   Defining the smallest root `krawtchoukSmallestRoot n k` (`1 ≤ k ≤ n`), Christoffel–Darboux
   orthogonality implies strict interlacing `r₁(n, t + 1) < r₁(n, t)`
   (`krawtchoukSmallestRoot_succ_lt`), negativity `K_{t + 1}(a; n) < 0` throughout
   `(r₁(n, t + 1), r₁(n, t))` (`krawtchouk_eval_neg_of_mem_Ioo_smallestRoot`), and the lower bound
   `1 ≤ r₁(n, k)` whenever `2 k ≤ n` (`one_le_krawtchoukSmallestRoot`).
2. **Jacobi tridiagonal Rayleigh-quotient bound on the smallest root:**
   Viewing the orthonormalized Krawtchouk evaluations at the `t` distinct roots of `K_t` as an
   orthogonal eigenbasis of the symmetric `t × t` Jacobi tridiagonal matrix gives the variational
   bound `2 ∑_{j < t - 1} √((j + 1)(n - j)) v_j v_{j + 1} ≤ (n - 2 r₁(n, t)) ∑_j v_j²`
   (`krawtchouk_rayleigh_bound`). Testing on a constant window of length `m` yields
   `r₁(n, t) ≤ n / 2 - (1 - 1 / m) √((t - m + 1)(n - t + m))` for `1 ≤ m ≤ t` and `2 t ≤ n`
   (`krawtchoukSmallestRoot_le_window`).
3. **Finite MRRW1 code-size and rate bounds:**
   Choosing `a ∈ (r₁(n, t + 1), r₁(n, t))` balancing
   `C(n, t + 1) K_t(a; n) = -C(n, t) K_{t + 1}(a; n)` and feeding
   `f(x) = 2 (a - x) (∑_{k ≤ t} K_k(a; n) K_k(x; n) / C(n, k))²` into `delsarte_lp_bound` yields
   `|C| ≤ 2 (t + 1) C(n, t + 1)` (`mrrw1_card_le`) whenever `1 ≤ t`, `2 (t + 1) ≤ n`, and
   `r₁(n, t) ≤ d`, and hence the finite rate bound
   `rate C ≤ binEntropy ((t + 1) / n) / log 2 + log₂ n / n` (`mrrw1_rate_le`).
4. **Asymptotic first MRRW bound (`mrrw1Rate`, `eventually_rate_le_mrrw1`):**
   For every family of binary codes `C s` of growing block length `n_s → ∞` and relative minimum
   distance at least `δ ∈ [0, 1 / 2]`,
   `rate (C s) ≤ binEntropy (1 / 2 - √(δ (1 - δ))) / log 2 + ε` holds eventually along the filter
   for every `ε > 0`.

## Main definitions

* `Cslib.Code.krawtchoukSmallestRoot`: the smallest real root `r₁(n, k)` of `krawtchouk n k`.
* `Cslib.Code.mrrw1Rate`: the first MRRW asymptotic rate bound
  `binEntropy (1 / 2 - √(δ (1 - δ))) / log 2`.

## Main results

* `Cslib.Code.card_krawtchouk_roots`, `Cslib.Code.nodup_krawtchouk_roots`,
  `Cslib.Code.mem_Ioo_of_mem_krawtchouk_roots`: `krawtchouk n k` (`k ≤ n`) has `k` distinct simple
  roots in `(0, n)`.
* `Cslib.Code.krawtchouk_eval_smallestRoot`, `Cslib.Code.krawtchoukSmallestRoot_mem_Ioo`,
  `Cslib.Code.krawtchoukSmallestRoot_le_of_isRoot`,
  `Cslib.Code.krawtchouk_eval_pos_of_lt_smallestRoot`: basic properties of the smallest root.
* `Cslib.Code.krawtchoukSmallestRoot_succ_lt`,
  `Cslib.Code.krawtchouk_eval_neg_of_mem_Ioo_smallestRoot`,
  `Cslib.Code.one_le_krawtchoukSmallestRoot`: strict interlacing, sign between smallest roots, and
  `1 ≤ r₁(n, k)` for `2 k ≤ n`.
* `Cslib.Code.krawtchouk_rayleigh_bound`, `Cslib.Code.krawtchoukSmallestRoot_le_window`:
  tridiagonal Rayleigh-quotient upper bound on `r₁(n, t)`.
* `Cslib.Code.mrrw1_card_le`, `Cslib.Code.mrrw1_rate_le`: finite MRRW1 code-size and rate bounds.
* `Cslib.Code.eventually_rate_le_mrrw1`: asymptotic first MRRW rate upper bound.

## References

* [P. Delsarte, *Bounds for Unrestricted Codes, by Linear Programming*][Delsarte1972]
* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
* [R. J. McEliece, E. R. Rodemich, H. Rumsey, Jr., L. R. Welch, *New Upper Bounds on the Rate of a
  Code via the Delsarte–MacWilliams Inequalities*][McElieceRodemichRumseyWelch1977]
-/

open scoped BigOperators
open Filter Topology

public section

namespace Cslib.Code

/-! ### Real roots and interlacing of binary Krawtchouk polynomials -/

section KrawtchoukRoots

/-- For every `k ≤ n`, `krawtchouk n k` has exactly `k` real roots (counted with multiplicity). -/
theorem card_krawtchouk_roots {n k : ℕ} (hk : k ≤ n) :
    (krawtchouk n k).roots.card = k := by
  simpa only [krawtchoukFamily_poly] using ((krawtchoukFamily n).roots_card_and_Ioo hk).1

/-- For every `k ≤ n`, all `k` real roots of `krawtchouk n k` are simple (distinct). -/
theorem nodup_krawtchouk_roots {n k : ℕ} (hk : k ≤ n) :
    (krawtchouk n k).roots.Nodup := by
  simpa only [krawtchoukFamily_poly] using (krawtchoukFamily n).nodup_roots hk

/-- Every root of `krawtchouk n k` (`k ≤ n`) lies strictly inside `(0, n)`. -/
theorem mem_Ioo_of_mem_krawtchouk_roots {n k : ℕ} (hk : k ≤ n) {r : ℝ}
    (hr : r ∈ (krawtchouk n k).roots) :
    r ∈ Set.Ioo (0 : ℝ) (n : ℝ) :=
  ((krawtchoukFamily n).roots_card_and_Ioo hk).2 r (by simpa only [krawtchoukFamily_poly] using hr)

/-- The smallest real root `r₁(n, k)` of `krawtchouk n k` (defaulting to `0` when the root set is
empty) [McElieceRodemichRumseyWelch1977]. -/
noncomputable def krawtchoukSmallestRoot (n k : ℕ) : ℝ :=
  Cslib.ThreeTermOrthogonal.smallestRoot (krawtchouk n) k

/-- `krawtchoukSmallestRoot n k` is a root of `krawtchouk n k` for `1 ≤ k ≤ n`. -/
theorem krawtchouk_eval_smallestRoot {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (krawtchouk n k).eval (krawtchoukSmallestRoot n k) = 0 := by
  simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using
    (krawtchoukFamily n).eval_smallestRoot_eq_zero hk1 hkn

/-- `krawtchoukSmallestRoot n k` lies strictly in `(0, n)` for `1 ≤ k ≤ n`. -/
theorem krawtchoukSmallestRoot_mem_Ioo {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    krawtchoukSmallestRoot n k ∈ Set.Ioo (0 : ℝ) (n : ℝ) := by
  simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using
    (krawtchoukFamily n).smallestRoot_mem_Ioo hk1 hkn

/-- Every real root of `krawtchouk n k` (`1 ≤ k ≤ n`) is at least `krawtchoukSmallestRoot n k`. -/
theorem krawtchoukSmallestRoot_le_of_isRoot {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    (hr : (krawtchouk n k).eval r = 0) :
    krawtchoukSmallestRoot n k ≤ r := by
  simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using
    (krawtchoukFamily n).smallestRoot_le_of_isRoot hk1 hkn
      (by simpa only [krawtchoukFamily_poly] using hr)

/-- `krawtchouk n k` is strictly positive on `(-∞, r₁(n, k))` for `1 ≤ k ≤ n`. -/
theorem krawtchouk_eval_pos_of_lt_smallestRoot {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {x : ℝ}
    (hx : x < krawtchoukSmallestRoot n k) :
    0 < (krawtchouk n k).eval x := by
  simpa only [krawtchoukFamily_poly] using
    (krawtchoukFamily n).eval_pos_of_lt_smallestRoot hk1 hkn
      (by simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using hx)

/-- **Strict interlacing of smallest Krawtchouk roots**: `r₁(n, t + 1) < r₁(n, t)` for
`1 ≤ t < n` [McElieceRodemichRumseyWelch1977]. -/
theorem krawtchoukSmallestRoot_succ_lt {n t : ℕ} (ht1 : 1 ≤ t) (htn : t < n) :
    krawtchoukSmallestRoot n (t + 1) < krawtchoukSmallestRoot n t := by
  simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using
    (krawtchoukFamily n).smallestRoot_succ_lt ht1 htn

/-- `krawtchouk n (t + 1)` is strictly negative on `(r₁(n, t + 1), r₁(n, t))` for `1 ≤ t < n`. -/
theorem krawtchouk_eval_neg_of_mem_Ioo_smallestRoot {n t : ℕ} (ht1 : 1 ≤ t) (htn : t < n) {a : ℝ}
    (ha1 : krawtchoukSmallestRoot n (t + 1) < a) (ha2 : a < krawtchoukSmallestRoot n t) :
    (krawtchouk n (t + 1)).eval a < 0 := by
  simpa only [krawtchoukFamily_poly] using
    (krawtchoukFamily n).eval_neg_of_mem_Ioo_smallestRoot ht1 htn
      ⟨by simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using ha1,
       by simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using ha2⟩

/-- **Lower bound on the smallest root**: `1 ≤ r₁(n, k)` whenever `1 ≤ k` and `2 k ≤ n`. -/
theorem one_le_krawtchoukSmallestRoot {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    1 ≤ krawtchoukSmallestRoot n k := by
  have hres := (krawtchoukFamily n).one_le_smallestRoot_of_eval_one_nonneg hk1 (by omega)
    fun j hj1 hjk => by
      simp only [krawtchoukFamily_poly]
      rw [krawtchouk_eval_one (by omega)]
      have hsub : 0 ≤ (n : ℝ) - 2 * (j : ℝ) := by cast_linarith
      positivity
  simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using hres

end KrawtchoukRoots

/-! ### Jacobi tridiagonal Rayleigh-quotient bound on the smallest root -/

section RayleighBound

/-- **Jacobi tridiagonal Rayleigh-quotient bound** [McElieceRodemichRumseyWelch1977]: for
`1 ≤ t ≤ n` and every vector `v : Fin t → ℝ`,
`2 ∑_{j : Fin (t - 1)} √((j + 1)(n - j)) v_j v_{j + 1} ≤ (n - 2 r₁(n, t)) ∑_j v_j²`. -/
theorem krawtchouk_rayleigh_bound {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) (v : Fin t → ℝ) :
    2 * ∑ j : Fin (t - 1),
        Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - (j.val : ℝ))) *
          v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩ ≤
      ((n : ℝ) - 2 * krawtchoukSmallestRoot n t) * ∑ j : Fin t, v j ^ 2 := by
  let u : ℕ → ℝ := fun j => if h : j < t then v ⟨j, h⟩ else 0
  have hray := (krawtchoukFamily n).rayleigh_bound ht1 htn u
  simp only [krawtchoukFamily_poly, krawtchoukFamily_b, krawtchoukFamily_a,
    krawtchoukFamily_c] at hray
  have hu_sq : ∑ j ∈ Finset.range t, (u j) ^ 2 = ∑ j : Fin t, v j ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (u j) ^ 2) t]
    exact Finset.sum_congr rfl fun j _ => by simp [u, j.isLt]
  have hb_sum : ∑ j ∈ Finset.range t, (n : ℝ) / 2 * (u j) ^ 2 =
      (n : ℝ) / 2 * ∑ j : Fin t, v j ^ 2 := by
    rw [← Finset.mul_sum, hu_sq]
  have hcross :
      2 * ∑ j ∈ Finset.range (t - 1),
          Real.sqrt (-(((j : ℝ) + 1) / 2) * (-(((n : ℝ) - ((j + 1 : ℕ) : ℝ) + 1) / 2))) *
            (u j * u (j + 1)) =
        ∑ j : Fin (t - 1),
          Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - (j.val : ℝ))) *
            v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩ := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range _ (t - 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : j.val < t := by omega
    have hj2 : j.val + 1 < t := by omega
    simp only [neg_mul_neg, u, hj1, hj2, ↓reduceDIte]
    push_cast
    have hrad : ((j.val : ℝ) + 1) / 2 * (((n : ℝ) - ((j.val : ℝ) + 1) + 1) / 2) =
        (((j.val : ℝ) + 1) * ((n : ℝ) - (j.val : ℝ))) / 4 := by ring
    rw [hrad, Real.sqrt_div
        (mul_nonneg (by positivity) (by cast_linarith [show j.val ≤ n by omega])),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [hu_sq, hb_sum, hcross] at hray
  change krawtchoukSmallestRoot n t * ∑ j : Fin t, v j ^ 2 ≤ _ at hray
  linarith

/-- **Windowed upper bound on the smallest Krawtchouk root** [McElieceRodemichRumseyWelch1977]:
for every `1 ≤ m ≤ t` with `2 t ≤ n`,
`r₁(n, t) ≤ n / 2 - (1 - 1 / m) · √((t - m + 1) · (n - t + m))`. -/
theorem krawtchoukSmallestRoot_le_window {n t m : ℕ} (hm1 : 1 ≤ m) (hmt : m ≤ t)
    (h2t : 2 * t ≤ n) :
    krawtchoukSmallestRoot n t ≤
      (n : ℝ) / 2 - (1 - 1 / (m : ℝ)) *
        Real.sqrt ((((t - m + 1 : ℕ) : ℝ)) * (((n - t + m : ℕ) : ℝ))) := by
  have ht1 : 1 ≤ t := hm1.trans hmt
  have htn : t ≤ n := by omega
  let v : Fin t → ℝ := fun j => if t - m ≤ j.val then 1 else 0
  have hray := krawtchouk_rayleigh_bound ht1 htn v
  have hv_sq : ∑ j : Fin t, v j ^ 2 = (m : ℝ) := by
    have hfilt : ∑ j : Fin t, v j ^ 2 =
        ((Finset.univ.filter fun j : Fin t => t - m ≤ j.val).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [v]
      split_ifs <;> norm_num
    rw [hfilt]
    congr 1
    exact (Finset.card_bij (fun (j : Fin t) _ => j.val - (t - m))
      (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
      (fun j₁ hj₁ j₂ hj₂ heq => Fin.ext (by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        omega))
      (fun s hs => by
        have hsm : s < m := Finset.mem_range.mp hs
        refine ⟨⟨t - m + s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
          simp only <;> omega)).trans
      (Finset.card_range m)
  set W : ℝ := Real.sqrt ((((t - m + 1 : ℕ) : ℝ)) * (((n - t + m : ℕ) : ℝ)))
  have hhalf_ge : ((m : ℝ) - 1) * W ≤
      ∑ j : Fin (t - 1),
        Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - (j.val : ℝ))) *
          v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩ := by
    set S : Finset (Fin (t - 1)) := Finset.univ.filter fun j => t - m ≤ j.val
    have hS_card : S.card = m - 1 := by
      refine (Finset.card_bij (fun (j : Fin (t - 1)) _ => j.val - (t - m))
        (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
        (fun j₁ hj₁ j₂ hj₂ heq => Fin.ext (by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          omega))
        (fun s hs => by
          have hsm : s < m - 1 := Finset.mem_range.mp hs
          refine ⟨⟨t - m + s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
            simp only <;> omega)).trans
        (Finset.card_range (m - 1))
    have hsum_le : ∑ j ∈ S, W ≤
        ∑ j : Fin (t - 1),
          Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - (j.val : ℝ))) *
            v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩ := by
      refine le_trans ?_
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => ?_)
      · refine Finset.sum_le_sum fun j hj => ?_
        have hj_lo : t - m ≤ j.val := (Finset.mem_filter.mp hj).2
        have hv1 : v ⟨j.val, by omega⟩ = 1 := by dsimp only [v]; exact ite_eq_left hj_lo
        have hv2 : v ⟨j.val + 1, by omega⟩ = 1 := by
          dsimp only [v]; exact ite_eq_left (by omega)
        rw [hv1, hv2, mul_one, mul_one]
        refine Real.sqrt_le_sqrt ?_
        have h1 : (((t - m + 1 : ℕ) : ℝ)) = (t : ℝ) - (m : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hmt, Nat.cast_one]
        have h2 : (((n - t + m : ℕ) : ℝ)) = (n : ℝ) - (t : ℝ) + (m : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub htn]
        rw [h1, h2]
        have hja : (t : ℝ) - (m : ℝ) ≤ (j.val : ℝ) := by
          have : ((t - m : ℕ) : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hj_lo
          rwa [Nat.cast_sub hmt] at this
        have hjb : (j.val : ℝ) + 1 ≤ (t : ℝ) - 1 := by
          have : ((j.val + 1 : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub ht1, Nat.cast_one] at this
          exact this
        cast_nlinarith
      · refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ?_) ?_
        · dsimp only [v]; split_ifs <;> norm_num
        · dsimp only [v]; split_ifs <;> norm_num
    rw [Finset.sum_const, hS_card, nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one] at hsum_le
    exact hsum_le
  rw [hv_sq] at hray
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hcomb : 2 * ((m : ℝ) - 1) * W ≤ ((n : ℝ) - 2 * krawtchoukSmallestRoot n t) * (m : ℝ) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb (mul_pos two_pos hm_pos).le
  have h1 : (2 * ((m : ℝ) - 1) * W) / (2 * (m : ℝ)) = (1 - 1 / (m : ℝ)) * W := by
    field_simp [hm_pos.ne']
  have h2 : (((n : ℝ) - 2 * krawtchoukSmallestRoot n t) * (m : ℝ)) / (2 * (m : ℝ)) =
      (n : ℝ) / 2 - krawtchoukSmallestRoot n t := by
    field_simp [hm_pos.ne']
  linarith

end RayleighBound

/-! ### Finite MRRW1 code-size and rate bounds -/

section FiniteMRRW1

/-- Existence of the MRRW1 balancing point `a ∈ (r₁(n, t + 1), r₁(n, t))` where
`C(n, t + 1) K_t(a; n) + C(n, t) K_{t + 1}(a; n) = 0`, together with `1 ≤ a` and the sign
conditions `K_k(a; n) > 0` (`k ≤ t`) and `K_{t + 1}(a; n) < 0`. -/
private theorem exists_mrrw1_balance_point {n t : ℕ} (ht1 : 1 ≤ t) (h2t : 2 * (t + 1) ≤ n) :
    ∃ a : ℝ,
      1 ≤ a ∧
      a < krawtchoukSmallestRoot n t ∧
      (n.choose (t + 1) : ℝ) * (krawtchouk n t).eval a +
        (n.choose t : ℝ) * (krawtchouk n (t + 1)).eval a = 0 ∧
      (∀ k ≤ t, 0 < (krawtchouk n k).eval a) ∧
      (krawtchouk n (t + 1)).eval a < 0 := by
  have htn : t < n := by omega
  have ht1n : t + 1 ≤ n := by omega
  set u₀ := krawtchoukSmallestRoot n (t + 1)
  set r₀ := krawtchoukSmallestRoot n t
  have hu_lt_r : u₀ < r₀ := krawtchoukSmallestRoot_succ_lt ht1 htn
  let hbal : ℝ → ℝ := fun a =>
    (n.choose (t + 1) : ℝ) * (krawtchouk n t).eval a +
      (n.choose t : ℝ) * (krawtchouk n (t + 1)).eval a
  have hbal_cont : Continuous hbal :=
    (continuous_const.mul (krawtchouk n t).continuous).add
      (continuous_const.mul (krawtchouk n (t + 1)).continuous)
  have hct_pos : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn.le)
  have hct1_pos : (0 : ℝ) < (n.choose (t + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht1n)
  have hbal_u : 0 < hbal u₀ := by
    dsimp only [hbal]
    rw [krawtchouk_eval_smallestRoot (Nat.succ_pos t) ht1n, mul_zero, add_zero]
    exact mul_pos hct1_pos (krawtchouk_eval_pos_of_lt_smallestRoot ht1 htn.le hu_lt_r)
  have hKt1_r_neg : (krawtchouk n (t + 1)).eval r₀ < 0 := by
    simpa only [r₀, krawtchoukFamily_poly, krawtchoukSmallestRoot] using
      (krawtchoukFamily n).succ_eval_smallestRoot_neg ht1 htn
  have hbal_r : hbal r₀ < 0 := by
    dsimp only [hbal]
    rw [krawtchouk_eval_smallestRoot ht1 htn.le, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hct_pos hKt1_r_neg
  obtain ⟨a, ha_mem, ha_zero⟩ := intermediate_value_Icc' hu_lt_r.le hbal_cont.continuousOn
    ⟨hbal_r.le, hbal_u.le⟩
  have ha_gt_u : u₀ < a := lt_of_le_of_ne ha_mem.1 fun h => by rw [← h] at ha_zero; linarith
  have ha_lt_r : a < r₀ := lt_of_le_of_ne ha_mem.2 fun h => by rw [h] at ha_zero; linarith
  have ha_ge_one : 1 ≤ a := (one_le_krawtchoukSmallestRoot (Nat.succ_pos t) h2t).trans ha_gt_u.le
  refine ⟨a, ha_ge_one, ha_lt_r, ha_zero, ?_,
    krawtchouk_eval_neg_of_mem_Ioo_smallestRoot ht1 htn ha_gt_u ha_lt_r⟩
  intro k hkt
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  · exact krawtchouk_eval_pos_of_lt_smallestRoot hk1 (hkt.trans htn.le)
      (ha_lt_r.trans_le (by
        simpa only [r₀, krawtchoukFamily_poly, krawtchoukSmallestRoot] using
          (krawtchoukFamily n).smallestRoot_anti hk1 hkt htn.le))

/-- The MRRW1 Christoffel–Darboux kernel polynomial
`Q_t(x; a) = ∑_{k ≤ t} (K_k(a) / C(n, k)) K_k(x)`. -/
private noncomputable def mrrw1KernelPoly (n t : ℕ) (a : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (t + 1),
    Polynomial.C ((krawtchouk n k).eval a / (n.choose k : ℝ)) * krawtchouk n k

private theorem eval_mrrw1KernelPoly (n t : ℕ) (a x : ℝ) :
    (mrrw1KernelPoly n t a).eval x = ∑ k ∈ Finset.range (t + 1),
      (krawtchouk n k).eval x * (krawtchouk n k).eval a / (n.choose k : ℝ) := by
  change Polynomial.evalRingHom x (mrrw1KernelPoly n t a) = _
  rw [mrrw1KernelPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ => by simp [mul_comm, div_mul_eq_mul_div]

private theorem eval_two_mul_sub_mul_mrrw1KernelPoly {n t : ℕ} (htn : t < n) (a x : ℝ) :
    (Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * mrrw1KernelPoly n t a).eval x =
      (((t : ℝ) + 1) / (n.choose t : ℝ)) *
        ((krawtchouk n t).eval a * (krawtchouk n (t + 1)).eval x -
          (krawtchouk n (t + 1)).eval a * (krawtchouk n t).eval x) := by
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    eval_mrrw1KernelPoly]
  linarith [krawtchouk_christoffel_darboux htn x a]

/-- Nonnegativity of all Krawtchouk coefficients of the MRRW1 test polynomial
`f(x) = 2 (a - x) Q_t(x; a)^2` when `K_k(a; n) > 0` (`k ≤ t`) and `K_{t + 1}(a; n) < 0`. -/
private theorem mrrw1_testPoly_krawtchoukCoeff_nonneg {n t : ℕ} (htn : t < n) {a : ℝ}
    (hK_pos : ∀ k ≤ t, 0 < (krawtchouk n k).eval a)
    (hKt1_neg : (krawtchouk n (t + 1)).eval a < 0) :
    ∀ r ∈ Finset.range (n + 1),
      0 ≤ krawtchoukCoeff n
        (Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * mrrw1KernelPoly n t a *
          mrrw1KernelPoly n t a) r := by
  have ht1n : t + 1 ≤ n := by omega
  let G : Polynomial ℝ := Polynomial.C (((t : ℝ) + 1) / (n.choose t : ℝ)) *
    (Polynomial.C ((krawtchouk n t).eval a) * krawtchouk n (t + 1) -
      Polynomial.C ((krawtchouk n (t + 1)).eval a) * krawtchouk n t)
  have hG_eq : ∀ x : ℝ,
      (Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * mrrw1KernelPoly n t a).eval x =
        G.eval x := fun x => by
    rw [eval_two_mul_sub_mul_mrrw1KernelPoly htn]
    simp [G]
  have hQ_coeff_nn : ∀ r ∈ Finset.range (n + 1),
      0 ≤ krawtchoukCoeff n (mrrw1KernelPoly n t a) r := by
    intro r _
    rw [mrrw1KernelPoly, krawtchoukCoeff_sum]
    refine Finset.sum_nonneg fun k hk => ?_
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [krawtchoukCoeff_C_mul, krawtchoukCoeff_krawtchouk (hkt.trans htn.le) r]
    split_ifs
    · exact mul_nonneg (div_nonneg (hK_pos k hkt).le (Nat.cast_nonneg _)) zero_le_one
    · simp
  have hG_coeff_nn : ∀ r ∈ Finset.range (n + 1),
      0 ≤ krawtchoukCoeff n
        (Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * mrrw1KernelPoly n t a) r := by
    intro r _
    rw [krawtchoukCoeff_congr (fun m _ => hG_eq (m : ℝ)) r]
    simp only [G, krawtchoukCoeff_C_mul, krawtchoukCoeff_sub, krawtchoukCoeff_krawtchouk ht1n,
      krawtchoukCoeff_krawtchouk htn.le]
    refine mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _)) ?_
    have hKt_pos := hK_pos t le_rfl
    split_ifs <;> linarith
  exact fun r _ => krawtchoukCoeff_mul_nonneg hG_coeff_nn hQ_coeff_nn r

/-- Zero-th Krawtchouk coefficient of the MRRW1 test polynomial `2 (a - x) Q_t(x; a)^2`. -/
private theorem mrrw1_testPoly_krawtchoukCoeff_zero {n t : ℕ} (htn : t < n) (a : ℝ) :
    krawtchoukCoeff n
      (Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * mrrw1KernelPoly n t a *
        mrrw1KernelPoly n t a) 0 =
      (((t : ℝ) + 1) / (n.choose t : ℝ)) * (-(krawtchouk n (t + 1)).eval a) *
        (krawtchouk n t).eval a := by
  have hct_pos : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn.le)
  rw [krawtchoukCoeff]
  simp only [krawtchouk_zero, Polynomial.eval_one, mul_one, Nat.choose_zero_right, Nat.cast_one]
  have hpt : ∀ m ∈ Finset.range (n + 1),
      (n.choose m : ℝ) *
        (Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * mrrw1KernelPoly n t a *
          mrrw1KernelPoly n t a).eval (m : ℝ) =
        (((t : ℝ) + 1) / (n.choose t : ℝ)) *
          ∑ k ∈ Finset.range (t + 1),
            ((krawtchouk n k).eval a / (n.choose k : ℝ)) *
              ((krawtchouk n t).eval a *
                  ((n.choose m : ℝ) * (krawtchouk n (t + 1)).eval (m : ℝ) *
                    (krawtchouk n k).eval (m : ℝ)) -
                (krawtchouk n (t + 1)).eval a *
                  ((n.choose m : ℝ) * (krawtchouk n t).eval (m : ℝ) *
                    (krawtchouk n k).eval (m : ℝ))) := by
    intro m _
    rw [Polynomial.eval_mul, eval_two_mul_sub_mul_mrrw1KernelPoly htn, eval_mrrw1KernelPoly,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (t + 1),
      ∑ m ∈ Finset.range (n + 1),
          ((krawtchouk n k).eval a / (n.choose k : ℝ)) *
            ((krawtchouk n t).eval a *
                ((n.choose m : ℝ) * (krawtchouk n (t + 1)).eval (m : ℝ) *
                  (krawtchouk n k).eval (m : ℝ)) -
              (krawtchouk n (t + 1)).eval a *
                ((n.choose m : ℝ) * (krawtchouk n t).eval (m : ℝ) *
                  (krawtchouk n k).eval (m : ℝ))) =
        if k = t then -(2 : ℝ) ^ n * (krawtchouk n (t + 1)).eval a * (krawtchouk n t).eval a
        else 0 := by
    intro k hk
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_choose_mul_krawtchouk_mul_krawtchouk, sum_choose_mul_krawtchouk_mul_krawtchouk]
    have hne1 : t + 1 ≠ k := by omega
    simp only [hne1, ↓reduceIte, mul_zero, zero_sub]
    by_cases hkeq : k = t
    · subst hkeq
      simp only [↓reduceIte]
      field_simp [hct_pos.ne']
    · have hne2 : t ≠ k := Ne.symm hkeq
      simp only [hne2, hkeq, ↓reduceIte, mul_zero, neg_zero]
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2n, hct_pos.ne']

/-- **Finite first MRRW code-size bound** [McElieceRodemichRumseyWelch1977]: for every finite
binary code `C : Finset (ι → Bool)` (`n = |ι|`) of minimum distance at least `d`, and every `t`
with `1 ≤ t`, `2 (t + 1) ≤ n`, and `r₁(n, t) ≤ d`,
`|C| ≤ 2 (t + 1) · C(n, t + 1)`. -/
theorem mrrw1_card_le {ι : Type*} [Fintype ι] {C : Finset (ι → Bool)} {d t : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → Bool)))
    (ht1 : 1 ≤ t) (h2t : 2 * (t + 1) ≤ Fintype.card ι)
    (hr : krawtchoukSmallestRoot (Fintype.card ι) t ≤ (d : ℝ)) :
    (C.card : ℝ) ≤ 2 * ((t : ℝ) + 1) * ((Fintype.card ι).choose (t + 1) : ℝ) := by
  set n := Fintype.card ι
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  have htn : t < n := by omega
  have hct_pos : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn.le)
  obtain ⟨a, ha_ge_one, ha_lt_r, ha_zero, hK_pos, hKt1_neg⟩ :=
    exists_mrrw1_balance_point ht1 h2t
  have ha_pos : 0 < a := lt_of_lt_of_le one_pos ha_ge_one
  have ha_le_d : a ≤ (d : ℝ) := ha_lt_r.le.trans hr
  let Q : Polynomial ℝ := mrrw1KernelPoly n t a
  let f : Polynomial ℝ := Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * Q * Q
  have hf_coeff_nn := mrrw1_testPoly_krawtchoukCoeff_nonneg htn hK_pos hKt1_neg
  have hf0_eq := mrrw1_testPoly_krawtchoukCoeff_zero htn a
  have hf0_pos : 0 < krawtchoukCoeff n f 0 := by
    rw [hf0_eq]
    exact mul_pos (mul_pos (div_pos (by positivity) hct_pos) (by linarith)) (hK_pos t le_rfl)
  have hf_neg : ∀ j ∈ Finset.Icc d n, f.eval (j : ℝ) ≤ 0 := by
    intro j hj
    have hdj : (d : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1
    simp only [f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    have hsq : 0 ≤ Q.eval (j : ℝ) * Q.eval (j : ℝ) := mul_self_nonneg _
    nlinarith
  have hlp := delsarte_lp_bound hC hd hf0_pos hf_coeff_nn hf_neg
  have hf_zero : f.eval 0 = (2 * ((t : ℝ) + 1) * (n.choose (t + 1) : ℝ) / a) *
      krawtchoukCoeff n f 0 := by
    have h2aQ0 : 2 * a * Q.eval 0 =
        2 * (((t : ℝ) + 1) / (n.choose t : ℝ)) *
          ((n.choose (t + 1) : ℝ) * (krawtchouk n t).eval a) := by
      have h0 := eval_two_mul_sub_mul_mrrw1KernelPoly htn a 0
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        sub_zero, krawtchouk_eval_zero] at h0
      have hbal_eq : (n.choose (t + 1) : ℝ) * (krawtchouk n t).eval a -
          (n.choose t : ℝ) * (krawtchouk n (t + 1)).eval a =
          2 * ((n.choose (t + 1) : ℝ) * (krawtchouk n t).eval a) := by linarith
      dsimp only [Q]
      linarith [show (((t : ℝ) + 1) / (n.choose t : ℝ)) *
          ((krawtchouk n t).eval a * (n.choose (t + 1) : ℝ) -
            (krawtchouk n (t + 1)).eval a * (n.choose t : ℝ)) =
          2 * (((t : ℝ) + 1) / (n.choose t : ℝ)) *
            ((n.choose (t + 1) : ℝ) * (krawtchouk n t).eval a) by
        linear_combination (((t : ℝ) + 1) / (n.choose t : ℝ)) * hbal_eq]
    have hf0_val : f.eval 0 = (2 * a * Q.eval 0) ^ 2 / (2 * a) := by
      simp only [f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        sub_zero]
      field_simp [ha_pos.ne']
    rw [hf0_val, h2aQ0, hf0_eq]
    field_simp [ha_pos.ne', hct_pos.ne']
    linear_combination (n.choose (t + 1) : ℝ) * (krawtchouk n t).eval a * ha_zero
  rw [hf_zero, mul_div_cancel_right₀ _ hf0_pos.ne'] at hlp
  exact hlp.trans (div_le_self (by positivity) ha_ge_one)

/-- **Finite first MRRW rate bound** [McElieceRodemichRumseyWelch1977]: if `C : Finset (ι → Bool)`
(`n = |ι|`) has minimum distance at least `d` and `1 ≤ t`, `2 (t + 1) ≤ n`, `r₁(n, t) ≤ d`, then
`rate C ≤ binEntropy ((t + 1) / n) / log 2 + log₂ n / n`. -/
theorem mrrw1_rate_le {ι : Type*} [Fintype ι] {C : Finset (ι → Bool)} {d t : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → Bool)))
    (ht1 : 1 ≤ t) (h2t : 2 * (t + 1) ≤ Fintype.card ι)
    (hr : krawtchoukSmallestRoot (Fintype.card ι) t ≤ (d : ℝ)) :
    rate (C : Set (ι → Bool)) ≤
      Real.binEntropy (((t : ℝ) + 1) / (Fintype.card ι : ℝ)) / Real.log 2 +
        Real.logb 2 (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ) := by
  set n := Fintype.card ι
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases C.eq_empty_or_nonempty with rfl | hC
  · rw [show rate ((∅ : Finset (ι → Bool)) : Set (ι → Bool)) = 0 by simp [rate]]
    have hbin_nn : 0 ≤ Real.binEntropy (((t : ℝ) + 1) / (n : ℝ)) :=
      Real.binEntropy_nonneg (by positivity) (by
        rw [div_le_one hn_pos]
        exact_mod_cast (by omega : t + 1 ≤ n))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two hn1
    positivity
  have hcard_le := mrrw1_card_le hd ht1 h2t hr
  have h2t_le : 2 * ((t : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h2t
  have hchoose_le : (n.choose (t + 1) : ℝ) ≤
      Real.exp ((n : ℝ) * Real.binEntropy (((t : ℝ) + 1) / (n : ℝ))) := by
    have hsum := Cslib.sum_choose_le_exp_mul_binEntropy (n := n) (r := t + 1)
      (α := ((t : ℝ) + 1) / (n : ℝ)) (by positivity)
      (by rw [div_le_iff₀ hn_pos]; linarith)
      (by rw [div_mul_cancel₀ _ hn_pos.ne']; push_cast; rfl)
    have hsingle : (n.choose (t + 1) : ℝ) ≤
        ∑ j ∈ Finset.range (t + 1 + 1), (n.choose j : ℝ) :=
      Finset.single_le_sum (f := fun j => (n.choose j : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self (t + 1)))
    exact hsingle.trans hsum
  have hcomb : (C.card : ℝ) ≤
      (n : ℝ) * Real.exp ((n : ℝ) * Real.binEntropy (((t : ℝ) + 1) / (n : ℝ))) := by
    calc (C.card : ℝ) ≤ 2 * ((t : ℝ) + 1) * (n.choose (t + 1) : ℝ) := hcard_le
      _ ≤ (n : ℝ) * (n.choose (t + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right h2t_le (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) * Real.exp ((n : ℝ) * Real.binEntropy (((t : ℝ) + 1) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hchoose_le hn_pos.le
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hlog := Real.logb_le_logb_of_le one_lt_two hC_pos hcomb
  rw [Real.logb_mul hn_pos.ne' (Real.exp_pos _).ne'] at hlog
  have hlog_exp : Real.logb 2 (Real.exp ((n : ℝ) * Real.binEntropy (((t : ℝ) + 1) / (n : ℝ)))) =
      (n : ℝ) * Real.binEntropy (((t : ℝ) + 1) / (n : ℝ)) / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [hlog_exp] at hlog
  simp only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_bool, Nat.cast_ofNat]
  rw [div_le_iff₀ hn_pos]
  calc Real.logb 2 (C.card : ℝ)
      ≤ Real.logb 2 (n : ℝ) + (n : ℝ) * Real.binEntropy (((t : ℝ) + 1) / (n : ℝ)) / Real.log 2 :=
        hlog
    _ = (Real.binEntropy (((t : ℝ) + 1) / (n : ℝ)) / Real.log 2 +
          Real.logb 2 (n : ℝ) / (n : ℝ)) * (n : ℝ) := by
        field_simp [hn_pos.ne', hlog2.ne']
        ring

end FiniteMRRW1

/-! ### Asymptotic first MRRW bound -/

section AsymptoticMRRW1

/-- The **first McEliece–Rodemich–Rumsey–Welch asymptotic rate bound**
`R₁(δ) = binEntropy (1 / 2 - √(δ (1 - δ))) / log 2` [McElieceRodemichRumseyWelch1977]. -/
@[expose] noncomputable def mrrw1Rate (δ : ℝ) : ℝ :=
  Real.binEntropy (1 / 2 - Real.sqrt (δ * (1 - δ))) / Real.log 2

/-- Asymptotic smallest-root window bound: for `0 < δ < 1 / 2` and any `τ'` strictly between
`1 / 2 - √(δ (1 - δ))` and `1 / 2`, setting `t = ⌊τ' n⌋₊` satisfies `1 ≤ t`, `2 (t + 1) ≤ n`,
and `r₁(n, t) ≤ ⌈δ n⌉₊` for all sufficiently large `n`. -/
private theorem krawtchoukSmallestRoot_le_ceil_of_large {δ τ' : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2)
    (hτ_lt_τ' : 1 / 2 - Real.sqrt (δ * (1 - δ)) < τ') (hτ'_lt : τ' < 1 / 2) :
    ∃ N₀ : ℝ, ∀ n : ℕ, N₀ ≤ (n : ℝ) →
      let t := ⌊τ' * (n : ℝ)⌋₊
      1 ≤ t ∧ 2 * (t + 1) ≤ n ∧ krawtchoukSmallestRoot n t ≤ (⌈δ * (n : ℝ)⌉₊ : ℝ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hδ1δ_pos : 0 < δ * (1 - δ) := mul_pos hδ_pos h1δ
  set τ : ℝ := 1 / 2 - Real.sqrt (δ * (1 - δ))
  have hsqrt_lt : Real.sqrt (δ * (1 - δ)) < 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt hδ1δ_pos.le (by nlinarith)
  have hτ'_pos : 0 < τ' := by dsimp only [τ] at hτ_lt_τ'; linarith
  have h1τ'_pos : 0 < 1 - τ' := by linarith
  have hτ_inv : τ * (1 - τ) = (1 / 2 - δ) ^ 2 := by
    have hsq : Real.sqrt (δ * (1 - δ)) ^ 2 = δ * (1 - δ) := Real.sq_sqrt hδ1δ_pos.le
    dsimp only [τ]; nlinarith
  have hsqrt_τ'_gt : 1 / 2 - δ < Real.sqrt (τ' * (1 - τ')) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 / 2 - δ)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [← hτ_inv]; nlinarith)
  set gap : ℝ := Real.sqrt (τ' * (1 - τ')) - (1 / 2 - δ)
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  set m : ℕ := ⌈3 / gap⌉₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_inv : 1 / (m : ℝ) < gap / 3 := by
    have h1 : 3 / gap < (m : ℝ) := by
      have := Nat.le_ceil (3 / gap); push_cast [m]; linarith
    rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [(div_lt_iff₀ hgap_pos).mp h1]
  have hsqrt_τ'_le : Real.sqrt (τ' * (1 - τ')) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  set S₀ : ℝ := Real.sqrt (τ' * (1 - τ')) - gap / 2
  have hS0_nn : 0 ≤ S₀ := by dsimp only [S₀, gap]; linarith
  have htarget_lt : S₀ ^ 2 < τ' * (1 - τ') :=
    (sq_lt_sq' (by dsimp only [S₀] at hS0_nn ⊢; linarith)
      (by dsimp only [S₀]; linarith)).trans_eq
      (Real.sq_sqrt (mul_nonneg hτ'_pos.le h1τ'_pos.le))
  set η_rad : ℝ := min (τ' / 2) ((τ' * (1 - τ') - S₀ ^ 2) / 2)
  have hη_rad_pos : 0 < η_rad := lt_min (half_pos hτ'_pos) (by linarith)
  refine ⟨max (max 2 (((m : ℝ) + 2) / η_rad)) (max (2 / (1 / 2 - τ')) (((m : ℝ) + 1) / τ')),
    fun n hn => ?_⟩
  have hbig0 : (2 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hbig1 : ((m : ℝ) + 2) / η_rad ≤ (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hbig2 : 2 / (1 / 2 - τ') ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hbig4 : ((m : ℝ) + 1) / τ' ≤ (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set t : ℕ := ⌊τ' * (n : ℝ)⌋₊
  have ht_le : (t : ℝ) ≤ τ' * (n : ℝ) := Nat.floor_le (by positivity)
  have ht_gt : τ' * (n : ℝ) - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
  have hmt : m ≤ t := by
    have := (div_le_iff₀ hτ'_pos).mp hbig4
    exact_mod_cast (by linarith : (m : ℝ) ≤ (t : ℝ))
  have ht1 : 1 ≤ t := hm1.trans hmt
  have h2t1 : 2 * (t + 1) ≤ n := by
    have := (div_le_iff₀ (by linarith : 0 < 1 / 2 - τ')).mp hbig2
    exact_mod_cast (by linarith : 2 * ((t : ℝ) + 1) ≤ (n : ℝ))
  refine ⟨ht1, h2t1, ?_⟩
  have hwin := krawtchoukSmallestRoot_le_window (n := n) hm1 hmt (by omega)
  have hsub_lo : τ' - η_rad ≤ ((t - m + 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, Nat.cast_add, Nat.cast_sub hmt, Nat.cast_one]
    linarith [(div_le_iff₀ hη_rad_pos).mp hbig1]
  have hsub_hi : 1 - τ' ≤ ((n - t + m : ℕ) : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, Nat.cast_add, Nat.cast_sub (by omega : t ≤ n)]
    linarith
  have hprod_ge : S₀ ^ 2 ≤
      (((t - m + 1 : ℕ) : ℝ) / (n : ℝ)) * (((n - t + m : ℕ) : ℝ) / (n : ℝ)) := by
    have hη_le2 : 2 * η_rad ≤ τ' * (1 - τ') - S₀ ^ 2 := by
      linarith [min_le_right (τ' / 2) ((τ' * (1 - τ') - S₀ ^ 2) / 2)]
    have h1 : η_rad * (1 - τ') ≤ η_rad := mul_le_of_le_one_right hη_rad_pos.le (by linarith)
    exact (by linarith : S₀ ^ 2 ≤ (τ' - η_rad) * (1 - τ')).trans
      (mul_le_mul hsub_lo hsub_hi h1τ'_pos.le (by positivity))
  have hsqrt_ge : S₀ * (n : ℝ) ≤
      Real.sqrt ((((t - m + 1 : ℕ) : ℝ)) * (((n - t + m : ℕ) : ℝ))) := by
    have hsq1 := (Real.sqrt_sq hS0_nn).symm.trans_le (Real.sqrt_le_sqrt hprod_ge)
    have hmul_n := mul_le_mul_of_nonneg_right hsq1 hn_pos.le
    have hrw : Real.sqrt ((((t - m + 1 : ℕ) : ℝ) / (n : ℝ)) * (((n - t + m : ℕ) : ℝ) / (n : ℝ))) *
          (n : ℝ) = Real.sqrt ((((t - m + 1 : ℕ) : ℝ)) * (((n - t + m : ℕ) : ℝ))) := by
      conv_lhs => arg 2; rw [← Real.sqrt_sq hn_pos.le]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hn_pos.ne']
    linarith
  have h1m_nn : 0 ≤ 1 - 1 / (m : ℝ) :=
    sub_nonneg.mpr ((div_le_one hm_pos).mpr (by exact_mod_cast hm1))
  have hmul_win := mul_le_mul_of_nonneg_left hsqrt_ge h1m_nn
  have hprod_le : (1 / (m : ℝ)) * S₀ ≤ gap / 3 :=
    (mul_le_mul_of_nonneg_left (by dsimp only [S₀]; linarith : S₀ ≤ 1) (by positivity)).trans
      (by linarith)
  have hcoeff : 1 / 2 - (1 - 1 / (m : ℝ)) * S₀ ≤ δ := by
    have hS0_eq : S₀ = (1 / 2 - δ) + gap / 2 := by dsimp only [S₀, gap]; ring
    have hexp : (1 - 1 / (m : ℝ)) * S₀ = S₀ - (1 / (m : ℝ)) * S₀ := by ring
    linarith
  have hstep1 : krawtchoukSmallestRoot n t ≤ (1 / 2 - (1 - 1 / (m : ℝ)) * S₀) * (n : ℝ) := by
    have hrw : (n : ℝ) / 2 - (1 - 1 / (m : ℝ)) * (S₀ * (n : ℝ)) =
        (1 / 2 - (1 - 1 / (m : ℝ)) * S₀) * (n : ℝ) := by ring
    linarith
  exact hstep1.trans ((mul_le_mul_of_nonneg_right hcoeff hn_pos.le).trans (Nat.le_ceil _))

/-- **The asymptotic first MRRW bound** [McElieceRodemichRumseyWelch1977]: for every family of
binary codes `C s : Finset (ιs s → Bool)` whose block lengths `|ιs s|` tend to infinity along a
filter `l` and whose relative minimum distances are at least `δ ∈ [0, 1 / 2]`,
`rate (C s) ≤ mrrw1Rate δ + ε` holds eventually along `l` for every `ε > 0`. -/
theorem eventually_rate_le_mrrw1 {σ : Type*} {ιs : σ → Type*} [∀ s, Fintype (ιs s)]
    {l : Filter σ} {C : ∀ s, Finset (ιs s → Bool)} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * (Fintype.card (ιs s) : ℝ) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → Bool)) ≤ mrrw1Rate δ + ε := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnR : Tendsto (fun s => (Fintype.card (ιs s) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · filter_upwards [hn.eventually_ge_atTop 1] with s hs1
    have hn_pos : (0 : ℝ) < (Fintype.card (ιs s) : ℝ) := Nat.cast_pos.mpr hs1
    have hm0 : mrrw1Rate 0 = 1 := by
      simp [mrrw1Rate, one_div, Real.binEntropy_two_inv, div_self hlog2.ne']
    rw [hm0]
    have htriv : rate (C s : Set (ιs s → Bool)) ≤ 1 := by
      simp only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_bool, Nat.cast_ofNat]
      rcases Nat.eq_zero_or_pos (C s).card with h0 | h0
      · simp [h0]
      rw [div_le_one hn_pos, Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast h0),
        Real.rpow_natCast]
      exact_mod_cast (Finset.card_le_univ (C s)).trans_eq (by simp)
    exact le_add_of_le_of_nonneg htriv hε.le
  rcases hδ.eq_or_lt with rfl | hδ_lt
  · have hmhalf : mrrw1Rate (1 / 2) = 0 := by
      have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
        rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [mrrw1Rate, hsq, sub_self, Real.binEntropy_zero, zero_div]
    rw [hmhalf, zero_add]
    have hplot := eventually_logb_card_le_of_le_hammingDist (α := Bool) (l := l) (C := C)
      (δ := 1 / 2) (by norm_num) (by norm_num) hC hn hε
    filter_upwards [hplot, hn.eventually_ge_atTop 1] with s hs hs1
    have hn_pos : (0 : ℝ) < (Fintype.card (ιs s) : ℝ) := Nat.cast_pos.mpr hs1
    simp only [Fintype.card_bool, Nat.cast_ofNat] at hs
    simp only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_bool, Nat.cast_ofNat]
    rw [div_le_iff₀ hn_pos]
    linarith
  set τ : ℝ := 1 / 2 - Real.sqrt (δ * (1 - δ))
  have hsqrt_pos : 0 < Real.sqrt (δ * (1 - δ)) :=
    Real.sqrt_pos.mpr (mul_pos hδ_pos (by linarith))
  have hτ_lt : τ < 1 / 2 := by dsimp only [τ]; linarith
  obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
    Metric.tendsto_nhds_nhds.mp (Real.binEntropy_continuous.tendsto τ)
      (ε / 2 * Real.log 2) (by positivity)
  set τ' : ℝ := min (τ + η₀ / 2) ((τ + 1 / 2) / 2)
  have hτ_lt_τ' : τ < τ' := lt_min (by linarith) (by linarith)
  have hτ'_lt : τ' < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hτ'_near : τ' - τ ≤ η₀ / 2 := by linarith [min_le_left (τ + η₀ / 2) ((τ + 1 / 2) / 2)]
  obtain ⟨N₀, hN₀⟩ := krawtchoukSmallestRoot_le_ceil_of_large hδ_pos hδ_lt hτ_lt_τ' hτ'_lt
  have h_nlog : ∀ᶠ s in l, Real.log (Fintype.card (ιs s) : ℝ) ≤
      ε / 2 * Real.log 2 * (Fintype.card (ιs s) : ℝ) := by
    have := Real.isLittleO_log_id_atTop.bound (c := ε / 2 * Real.log 2) (by positivity)
    filter_upwards [hnR.eventually this, hnR.eventually_ge_atTop 1] with s hs hs1
    simpa only [Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg hs1),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (Fintype.card (ιs s) : ℝ))] using hs
  filter_upwards [hn.eventually_ge_atTop 2, hnR.eventually_ge_atTop (max N₀ (2 / (η₀ / 2))),
    h_nlog] with s hs2 hsbig hslog
  set n : ℕ := Fintype.card (ιs s)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨ht1, h2t1, hr_le_d⟩ := hN₀ n ((le_max_left _ _).trans hsbig)
  set t : ℕ := ⌊τ' * (n : ℝ)⌋₊
  have hτ'_pos : 0 < τ' := by
    have hsqrt_lt : Real.sqrt (δ * (1 - δ)) < 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (mul_nonneg hδ_pos.le (by linarith)) (by nlinarith)
    dsimp only [τ] at hτ_lt_τ'
    linarith
  have ht_le : (t : ℝ) ≤ τ' * (n : ℝ) := Nat.floor_le (mul_nonneg hτ'_pos.le hn_pos.le)
  have ht_gt : τ' * (n : ℝ) - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
  have hd_min : (⌈δ * (n : ℝ)⌉₊ : ℕ∞) ≤ minDist (C s : Set (ιs s → Bool)) :=
    le_minDist_iff.mpr fun x hx y hy hxy => mod_cast Nat.ceil_le.mpr (hC s x hx y hy hxy)
  have hfin := mrrw1_rate_le hd_min ht1 h2t1 hr_le_d
  have hdist_τ : dist (((t : ℝ) + 1) / (n : ℝ)) τ < η₀ := by
    rw [Real.dist_eq, abs_lt]
    have hinv_n : 2 / (n : ℝ) ≤ η₀ / 2 := (div_le_iff₀ hn_pos).mpr (by
      linarith [(div_le_iff₀ (half_pos hη₀_pos)).mp ((le_max_right _ _).trans hsbig)])
    have hlo : τ' ≤ ((t : ℝ) + 1) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
    have hhi : ((t : ℝ) + 1) / (n : ℝ) ≤ τ' + 1 / (n : ℝ) := by
      rw [div_le_iff₀ hn_pos, add_mul, one_div_mul_cancel hn_pos.ne']; linarith
    have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have h2n_eq : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
    constructor <;> linarith
  have hent_le : Real.binEntropy (((t : ℝ) + 1) / (n : ℝ)) / Real.log 2 ≤
      mrrw1Rate δ + ε / 2 := by
    have hclose := (abs_lt.mp (Real.dist_eq _ _ ▸ hη₀ hdist_τ))
    rw [mrrw1Rate, div_le_iff₀ hlog2]
    have hadd : (Real.binEntropy τ / Real.log 2 + ε / 2) * Real.log 2 =
        Real.binEntropy τ + ε / 2 * Real.log 2 := by field_simp [hlog2.ne']
    linarith
  have htail_le : Real.logb 2 (n : ℝ) / (n : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hn_pos, Real.logb, div_le_iff₀ hlog2]; linarith
  linarith

end AsymptoticMRRW1

end Cslib.Code
