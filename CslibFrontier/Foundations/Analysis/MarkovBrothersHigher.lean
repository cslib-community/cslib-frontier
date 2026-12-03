/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Higher-order Markov brothers' and Duffin–Schaeffer inequalities

A real polynomial `p` of degree at most `d` bounded by `M` on `[-1, 1]` satisfies
`|p^{(k)}(x)| ≤ T_d^{(k)}(1) * M` on `[-1, 1]` for every `k : ℕ`, where `T_d` is the `d`-th
Chebyshev polynomial of the first kind (V. A. Markov; [Shadrin2004], Section 1.1, (1.1); see
also [BorweinErdelyi1995], Section 5.2). For `1 ≤ k`, the stronger refinement of Duffin and
Schaeffer ([Shadrin2004], Section 5.3, Theorem 5.18; see also [DuffinSchaeffer1941]) requires
`|p| ≤ M` only at the `d + 1` Chebyshev extrema `cos (i * π / d)` (`0 ≤ i ≤ d`); this
formalizes the uniform real-interval bound on `[-1, 1]` (Theorem 5.18 of [Shadrin2004] also
records the intermediate pointwise majorant proved internally below, and Section 5.1, Theorem 5.3
notes the complex-strip extension of [DuffinSchaeffer1941]).

We follow Shadrin's real-algebraic proof ([Shadrin2004], Section 5.3, preprint pp. 49–53):

1. **Markov's root-interlacing lemma** ([Shadrin2004], Lemma 5.11): if two degree-`m` real
   polynomials with positive leading coefficients have simple real roots that weakly interlace
   with at least one strict inequality, then their derivatives have strictly interlacing simple
   roots, and the same holds for all `k`-th derivatives with `1 ≤ k < m`.
2. **Chebyshev intervals** ([Shadrin2004], Lemma 5.13 and Proposition 5.14): for the nodal
   polynomials `ω_i(X) = ∏_{j ≠ i} (X - τ_j)` of the Chebyshev extrema `τ_0 < ⋯ < τ_d`, each
   `ω_i` weakly interlaces between `ω_d` and `ω_0`. The roots `ξ_j < η_j` of `ω_d^{(k)}` and
   `ω_0^{(k)}` divide `[-1, 1]` into Chebyshev intervals `[η_{j-1}, ξ_j]` (where all `ω_i^{(k)}`
   share a common sign, giving `|p^{(k)}(x)| ≤ |T_d^{(k)}(x)|` from Lagrange interpolation) and
   Zolotarev intervals `(ξ_j, η_j)`.
3. **Zolotarev intervals and the Shadrin majorant** ([Shadrin2004], Theorem 5.15 and Lemma 5.17):
   the degree-`(d - k + 1)` polynomial `r(X) = k⁻¹ (X² - 1) T_d^{(k+1)}(X) + X T_d^{(k)}(X)`
   equals `-T_d^{(k)}` at every left Chebyshev-interval endpoint `η_{j-1}` and `+T_d^{(k)}` at
   every right endpoint `ξ_j`. Thus `r - λ p^{(k)}` (`|λ| < 1`) has all `d - k + 1` of its roots
   inside the open Chebyshev intervals and cannot vanish on `(ξ_j, η_j)`, yielding
   `|p^{(k)}(x)| ≤ |r(x)|`. Expanding `T_d^{(k-1)}` with nonnegative coefficients in the Chebyshev
   basis (`Polynomial.Chebyshev.T_iterate_derivative_mem_span_T`) and applying the Chebyshev
   differential equation bounds `|r(x)| ≤ T_d^{(k)}(1)` on `[-1, 1]`.

## Main results

* `Polynomial.abs_eval_iterate_derivative_le_of_forall_node`: **the Markov–Duffin–Schaeffer
  inequality** (`1 ≤ k`, assuming `|p(Chebyshev.node d i)| ≤ M` for `i ≤ d`).
* `Polynomial.abs_eval_iterate_derivative_le`: **V. A. Markov's inequality for higher
  derivatives** (all `k : ℕ`, assuming `|p| ≤ M` on `[-1, 1]`).

## References

* [P. Borwein, T. Erdélyi, *Polynomials and Polynomial Inequalities*][BorweinErdelyi1995],
  Section 5.2.
* [R. J. Duffin, A. C. Schaeffer, *A Refinement of an Inequality of the Brothers
  Markoff*][DuffinSchaeffer1941].
* [A. Shadrin, *Twelve Proofs of the Markov Inequality*][Shadrin2004], Section 1.1 `(1.1)`,
  Section 5.1 (Theorem 5.3), and Section 5.3 (preprint pp. 49–53: Lemma 5.11, Lemma 5.13,
  Proposition 5.14, Theorem 5.15, Lemma 5.17 `(5.14)`, Theorem 5.18).
-/

public section

namespace Polynomial

open Finset Real

/-! ### Simple real roots and Markov's interlacing lemma -/

/-- `g` has degree `m`, positive leading coefficient, and `m` strictly increasing roots `a`. -/
private structure HasSimpleRoots (g : ℝ[X]) (m : ℕ) (a : Fin m → ℝ) : Prop where
  natDegree_eq : g.natDegree = m
  leadingCoeff_pos : 0 < g.leadingCoeff
  strictMono : StrictMono a
  eval_eq_zero : ∀ i, g.eval (a i) = 0

private theorem HasSimpleRoots.ne_zero {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) : g ≠ 0 :=
  leadingCoeff_ne_zero.mp hg.leadingCoeff_pos.ne'

private theorem HasSimpleRoots.eq_C_leadingCoeff_mul_prod {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) :
    g = C g.leadingCoeff * ∏ i : Fin m, (X - C (a i)) := by
  classical
  have hcard : #(univ.image a) = m := by
    rw [card_image_of_injective _ hg.strictMono.injective, card_univ, Fintype.card_fin]
  have hroots : g.roots = (univ.image a).val :=
    roots_eq_of_natDegree_le_card_of_ne_zero (fun t ht ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.mp ht
      exact hg.eval_eq_zero i) (hg.natDegree_eq.le.trans_eq hcard.symm) hg.ne_zero
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (by rw [hroots, card_val, hcard, hg.natDegree_eq] : g.roots.card = g.natDegree)]
  rw [hroots, ← Finset.prod_eq_multiset_prod,
    Finset.prod_image fun _ _ _ _ h ↦ hg.strictMono.injective h]

private theorem HasSimpleRoots.roots_unique {g : ℝ[X]} {m : ℕ} {a b : Fin m → ℝ}
    (ha : HasSimpleRoots g m a) (hb : HasSimpleRoots g m b) : a = b := by
  classical
  let s : Finset ℝ := univ.image a
  have hs : s.card = m := by
    rw [card_image_of_injective _ ha.strictMono.injective, card_univ, Fintype.card_fin]
  have hb_mem : ∀ i, b i ∈ s := fun i ↦ by
    have h0 := hb.eval_eq_zero i
    rw [ha.eq_C_leadingCoeff_mul_prod, eval_mul, eval_C, eval_prod] at h0
    obtain ⟨j, -, hj⟩ :=
      Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left ha.leadingCoeff_pos.ne')
    exact mem_image.mpr ⟨j, mem_univ j, (sub_eq_zero.mp (by simpa using hj)).symm⟩
  exact (Finset.orderEmbOfFin_unique hs
      (fun i ↦ mem_image_of_mem a (mem_univ i)) ha.strictMono).trans
    (Finset.orderEmbOfFin_unique hs hb_mem hb.strictMono).symm

/-- Rewrites `(-1)^(r - m) * ∏ i, (t - x i)` by flipping the sign of the last `r - m` factors. -/
private theorem neg_one_pow_mul_prod_sub {r : ℕ} (x : Fin r → ℝ) (t : ℝ) (m : ℕ) :
    (-1 : ℝ) ^ (r - m) * ∏ i : Fin r, (t - x i) =
      (∏ i ∈ univ.filter (fun i : Fin r ↦ i.val < m), (t - x i)) *
        (∏ i ∈ univ.filter (fun i : Fin r ↦ m ≤ i.val), (x i - t)) := by
  classical
  let s1 : Finset (Fin r) := univ.filter fun i ↦ i.val < m
  let s2 : Finset (Fin r) := univ.filter fun i ↦ m ≤ i.val
  have hdisj : Disjoint s1 s2 := disjoint_left.mpr fun i h1 h2 ↦ by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hunion : s1 ∪ s2 = univ := by
    ext i
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have hcard2 : #s2 = r - m := by
    have hbij : #s2 = #(Finset.Ico m r) := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, ?_, rfl⟩)
      · exact Finset.mem_Ico.mpr ⟨(mem_filter.mp hi).2, i.isLt⟩
      · simp [s2, (Finset.mem_Ico.mp hk).1]
    rw [hbij, Nat.card_Ico]
  have h2 : (-1 : ℝ) ^ (r - m) * ∏ i ∈ s2, (t - x i) = ∏ i ∈ s2, (x i - t) := by
    rw [← hcard2, ← Finset.prod_neg]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  calc (-1 : ℝ) ^ (r - m) * ∏ i : Fin r, (t - x i)
      = (-1 : ℝ) ^ (r - m) * ∏ i ∈ s1 ∪ s2, (t - x i) := by rw [hunion]
    _ = (∏ i ∈ s1, (t - x i)) * ((-1 : ℝ) ^ (r - m) * ∏ i ∈ s2, (t - x i)) := by
        rw [Finset.prod_union hdisj]; ring
    _ = (∏ i ∈ s1, (t - x i)) * (∏ i ∈ s2, (x i - t)) := by rw [h2]

private theorem HasSimpleRoots.eval_sign_nonneg {g : ℝ[X]} {r : ℕ} {a : Fin r → ℝ}
    (hg : HasSimpleRoots g r a) {t : ℝ} {m : ℕ}
    (hlo : ∀ i : Fin r, i.val < m → a i ≤ t) (hhi : ∀ i : Fin r, m ≤ i.val → t ≤ a i) :
    0 ≤ (-1 : ℝ) ^ (r - m) * g.eval t := by
  rw [hg.eq_C_leadingCoeff_mul_prod, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [mul_left_comm, neg_one_pow_mul_prod_sub a t m]
  exact mul_nonneg hg.leadingCoeff_pos.le (mul_nonneg
    (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hlo i (mem_filter.mp hi).2))
    (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hhi i (mem_filter.mp hi).2)))

private theorem HasSimpleRoots.eval_sign_pos {g : ℝ[X]} {r : ℕ} {a : Fin r → ℝ}
    (hg : HasSimpleRoots g r a) {t : ℝ} {m : ℕ}
    (hlo : ∀ i : Fin r, i.val < m → a i < t) (hhi : ∀ i : Fin r, m ≤ i.val → t < a i) :
    0 < (-1 : ℝ) ^ (r - m) * g.eval t := by
  rw [hg.eq_C_leadingCoeff_mul_prod, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [mul_left_comm, neg_one_pow_mul_prod_sub a t m]
  exact mul_pos hg.leadingCoeff_pos (mul_pos
    (Finset.prod_pos fun i hi ↦ sub_pos.mpr (hlo i (mem_filter.mp hi).2))
    (Finset.prod_pos fun i hi ↦ sub_pos.mpr (hhi i (mem_filter.mp hi).2)))

/-- Sign of `∏ j ∈ univ.erase i, (a i - a j)` for a strictly increasing sequence `a`. -/
private theorem prod_erase_sub_sign_pos {r : ℕ} {a : Fin (r + 1) → ℝ} (ha : StrictMono a)
    (i : Fin (r + 1)) :
    0 < (-1 : ℝ) ^ (r - i.val) * ∏ j ∈ (univ : Finset (Fin (r + 1))).erase i, (a i - a j) := by
  have herase : (univ : Finset (Fin (r + 1))).erase i = univ.image i.succAbove := by ext j; simp
  rw [herase, Finset.prod_image fun _ _ _ _ h ↦ i.succAbove_right_injective h]
  have hcomp : (∏ j : Fin r, (a i - a (i.succAbove j))) =
      ∏ j : Fin r, (a i - (a ∘ i.succAbove) j) := rfl
  rw [hcomp, neg_one_pow_mul_prod_sub (a ∘ i.succAbove) (a i) i.val]
  refine mul_pos (Finset.prod_pos fun j hj ↦ ?_) (Finset.prod_pos fun j hj ↦ ?_)
  · have hji : j.castSucc < i := Fin.lt_def.mpr (mem_filter.mp hj).2
    rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt i j hji]
    exact sub_pos.mpr (ha hji)
  · have hij : i ≤ j.castSucc := Fin.le_def.mpr (mem_filter.mp hj).2
    rw [Function.comp_apply, Fin.succAbove_of_le_castSucc i j hij]
    exact sub_pos.mpr (ha (hij.trans_lt Fin.castSucc_lt_succ))

/-- Sign of `g'(a i)` at the `i`-th simple root `a i` of `g`. -/
private theorem HasSimpleRoots.deriv_at_root_sign_pos {g : ℝ[X]} {r : ℕ} {a : Fin r → ℝ}
    (hg : HasSimpleRoots g r a) (i : Fin r) :
    0 < (-1 : ℝ) ^ (r - 1 - i.val) * (derivative g).eval (a i) := by
  cases r with
  | zero => exact i.elim0
  | succ r' =>
    have hnodal : g = C g.leadingCoeff * Lagrange.nodal univ a := by
      simpa [Lagrange.nodal] using hg.eq_C_leadingCoeff_mul_prod
    have hderiv : (derivative g).eval (a i) =
        g.leadingCoeff * ∏ j ∈ (univ : Finset (Fin (r' + 1))).erase i, (a i - a j) := by
      conv_lhs => rw [hnodal]
      rw [derivative_C_mul, eval_mul, eval_C,
        Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
    rw [hderiv, mul_left_comm, show r' + 1 - 1 - i.val = r' - i.val by omega]
    exact mul_pos hg.leadingCoeff_pos (prod_erase_sub_sign_pos hg.strictMono i)

/-- Logarithmic derivative of a real-rooted polynomial away from its roots. -/
private theorem HasSimpleRoots.eval_derivative_div_eval {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) {t : ℝ} (ht : ∀ i, t ≠ a i) :
    (derivative g).eval t / g.eval t = ∑ i : Fin m, (t - a i)⁻¹ := by
  have hnodal : g = C g.leadingCoeff * Lagrange.nodal univ a := by
    simpa [Lagrange.nodal] using hg.eq_C_leadingCoeff_mul_prod
  rw [hnodal, derivative_C_mul, Lagrange.derivative_nodal, eval_mul, eval_C, eval_mul, eval_C,
    mul_div_mul_left _ _ hg.leadingCoeff_pos.ne', eval_finsetSum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← div_eq_mul_inv, Lagrange.eval_nodal, Lagrange.eval_nodal,
    ← Finset.mul_prod_erase univ (fun j ↦ t - a j) (mem_univ i)]
  have hne : t - a i ≠ 0 := sub_ne_zero.mpr (ht i)
  have hprod_ne : (∏ j ∈ univ.erase i, (t - a j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (ht j)
  field_simp [hne, hprod_ne]

/-- If `(-1)^(n+1) * p(x) > 0` and `(-1)^n * p(y) > 0` with `x < y`, then `p` vanishes in
`(x, y)`. -/
private theorem exists_root_Ioo_of_alternating_sign {p : ℝ[X]} {x y : ℝ} (hxy : x < y) {n : ℕ}
    (hx : 0 < (-1 : ℝ) ^ (n + 1) * p.eval x) (hy : 0 < (-1 : ℝ) ^ n * p.eval y) :
    ∃ c ∈ Set.Ioo x y, p.eval c = 0 := by
  let q : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ n * p.eval t
  have hqx : q x < 0 := by
    have : (-1 : ℝ) ^ (n + 1) * p.eval x = -q x := by simp only [q, pow_succ]; ring
    linarith
  obtain ⟨c, hc_mem, hqc⟩ :=
    intermediate_value_Ioo hxy.le (continuous_const.mul p.continuous).continuousOn ⟨hqx, hy⟩
  exact ⟨c, hc_mem, (mul_eq_zero.mp hqc).resolve_left (pow_ne_zero n (by norm_num))⟩

/-- Rolle's theorem for `HasSimpleRoots`: `g'` has `m - 1` strictly increasing roots separating the
roots of `g`. -/
private theorem HasSimpleRoots.exists_derivative {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ} (hm : 1 ≤ m)
    (hg : HasSimpleRoots g m a) :
    ∃ a' : Fin (m - 1) → ℝ, HasSimpleRoots (derivative g) (m - 1) a' ∧
      ∀ j : Fin (m - 1), a ⟨j.val, by omega⟩ < a' j ∧ a' j < a ⟨j.val + 1, by omega⟩ := by
  have hex : ∀ j : Fin (m - 1),
      ∃ c ∈ Set.Ioo (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩), (derivative g).eval c = 0 :=
    fun j ↦ exists_hasDerivAt_eq_zero (hg.strictMono (Fin.lt_def.mpr (by simp)))
      g.continuous.continuousOn ((hg.eval_eq_zero _).trans (hg.eval_eq_zero _).symm)
      fun t _ ↦ g.hasDerivAt t
  choose a' ha'_mem ha'_root using hex
  have ha'_strict : StrictMono a' := fun i j hij ↦
    calc a' i < a ⟨i.val + 1, by omega⟩ := (ha'_mem i).2
      _ ≤ a ⟨j.val, by omega⟩ := hg.strictMono.monotone (Fin.le_def.mpr (by
          have := Fin.lt_def.mp hij; simp; omega))
      _ < a' j := (ha'_mem j).1
  refine ⟨a', ⟨by rw [natDegree_derivative, hg.natDegree_eq], ?_, ha'_strict, ha'_root⟩, ha'_mem⟩
  rw [leadingCoeff_derivative, hg.natDegree_eq]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  exact mul_pos hg.leadingCoeff_pos hmR

/-- Iterating Rolle's theorem: `g^{(k)}` has `m - k` simple roots. -/
private theorem HasSimpleRoots.exists_iterate_derivative {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) {k : ℕ} (hk : k ≤ m) :
    ∃ a' : Fin (m - k) → ℝ, HasSimpleRoots (derivative^[k] g) (m - k) a' := by
  induction k with
  | zero => exact ⟨a, by simpa using hg⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih (by omega)
    obtain ⟨c, hc, -⟩ := hb.exists_derivative (by omega)
    have hsub : m - r - 1 = m - (r + 1) := by omega
    exact ⟨c ∘ Fin.cast hsub.symm,
      ⟨by rw [Function.iterate_succ_apply', hc.natDegree_eq, hsub],
       by rw [Function.iterate_succ_apply']; exact hc.leadingCoeff_pos,
       hc.strictMono.comp fun _ _ h ↦ h,
       fun j ↦ by rw [Function.iterate_succ_apply']; exact hc.eval_eq_zero _⟩⟩

/-- If all roots of `g` lie in `[-1, 1]`, then for `1 ≤ k ≤ m`, all roots of `g^{(k)}` lie
strictly inside `(-1, 1)`. -/
private theorem HasSimpleRoots.iterate_derivative_mem_Ioo {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) (ha_mem : ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m) {a' : Fin (m - k) → ℝ} (ha' : HasSimpleRoots (derivative^[k] g) (m - k) a') :
    ∀ j, a' j ∈ Set.Ioo (-1 : ℝ) 1 := by
  induction k with
  | zero => omega
  | succ r ih =>
    obtain ⟨b, hb⟩ := hg.exists_iterate_derivative (by omega : r ≤ m)
    obtain ⟨c, hc, hc_between⟩ := hb.exists_derivative (by omega)
    have hsub : m - r - 1 = m - (r + 1) := by omega
    have hcast : HasSimpleRoots (derivative^[r + 1] g) (m - (r + 1)) (c ∘ Fin.cast hsub.symm) :=
      ⟨by rw [Function.iterate_succ_apply', hc.natDegree_eq, hsub],
       by rw [Function.iterate_succ_apply']; exact hc.leadingCoeff_pos,
       hc.strictMono.comp fun _ _ h ↦ h,
       fun j ↦ by rw [Function.iterate_succ_apply']; exact hc.eval_eq_zero _⟩
    rw [ha'.roots_unique hcast]
    intro j
    have hmem := hc_between (j.cast hsub.symm)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [hb.roots_unique (by simpa using hg)] at hmem
      exact ⟨(ha_mem _).1.trans_lt hmem.1, hmem.2.trans_le (ha_mem _).2⟩
    · have hb_Ioo := ih hr (by omega) hb
      exact ⟨(hb_Ioo _).1.trans hmem.1, hmem.2.trans (hb_Ioo _).2⟩

/-- Weak interlacing with at least one strict inequality between two sorted `m`-tuples. -/
private def WeaklyInterlaces {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  (∀ j, a j ≤ b j) ∧ (∀ j : Fin (m - 1), b ⟨j.val, by omega⟩ ≤ a ⟨j.val + 1, by omega⟩) ∧
    ∃ j, a j < b j

/-- Strict interlacing between two sorted `m`-tuples:
`a₀ < b₀ < a₁ < b₁ < ⋯ < a_{m-1} < b_{m-1}`. -/
private def StrictlyInterlaces {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  (∀ j, a j < b j) ∧ ∀ j : Fin (m - 1), b ⟨j.val, by omega⟩ < a ⟨j.val + 1, by omega⟩

/-- **Markov's root-interlacing lemma** ([Shadrin2004], Lemma 5.11): if `u` and `v` have degree
`m ≥ 2`, positive leading coefficients, and weakly interlacing simple roots (not all equal), then
the roots of `u'` and `v'` strictly interlace. -/
private theorem HasSimpleRoots.interlaces_derivative {u v : ℝ[X]} {m : ℕ} (hm : 2 ≤ m)
    {a b : Fin m → ℝ} (hu : HasSimpleRoots u m a) (hv : HasSimpleRoots v m b)
    (hw : WeaklyInterlaces a b) {a' b' : Fin (m - 1) → ℝ}
    (hu' : HasSimpleRoots (derivative u) (m - 1) a')
    (hv' : HasSimpleRoots (derivative v) (m - 1) b') :
    StrictlyInterlaces a' b' := by
  obtain ⟨ale_b, ble_a, ⟨j₀, hj₀⟩⟩ := hw
  obtain ⟨a₁, ha₁, ha₁_between⟩ := hu.exists_derivative (by omega)
  have ha'_eq : a' = a₁ := hu'.roots_unique ha₁
  subst ha'_eq
  -- At each root `α = a' r` of `u'`, `(-1)^(m - 1 - r) * v'(α) > 0`.
  have hv'_sign : ∀ r : Fin (m - 1),
      0 < (-1 : ℝ) ^ (m - 1 - r.val) * (derivative v).eval (a' r) := by
    intro r
    set α : ℝ := a' r
    have hα_lo : a ⟨r.val, by omega⟩ < α := (ha₁_between r).1
    have hα_hi : α < a ⟨r.val + 1, by omega⟩ := (ha₁_between r).2
    have ha_ne : ∀ i : Fin m, α ≠ a i := fun i ↦ by
      rcases le_or_gt i.val r.val with hle | hgt
      · exact ((hu.strictMono.monotone (Fin.le_def.mpr hle)).trans_lt hα_lo).ne'
      · exact (hα_hi.trans_le (hu.strictMono.monotone (Fin.le_def.mpr (by simp; omega)))).ne
    have hsum_a : ∑ i : Fin m, (α - a i)⁻¹ = 0 := by
      rw [← hu.eval_derivative_div_eval ha_ne, ha₁.eval_eq_zero r, zero_div]
    have hb_lt_of_lt : ∀ i : Fin m, i.val < r.val → b i < α := fun i hi ↦
      (ble_a ⟨i.val, by omega⟩).trans_lt
        ((hu.strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))).trans_lt hα_lo)
    have hα_lt_b_of_gt : ∀ i : Fin m, r.val < i.val → α < b i := fun i hi ↦
      hα_hi.trans_le ((hu.strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))).trans (ale_b i))
    have hb_ne_of : α ≠ b ⟨r.val, by omega⟩ → ∀ i : Fin m, α ≠ b i := fun hne i ↦ by
      rcases lt_trichotomy i.val r.val with hi | hi | hi
      · exact (hb_lt_of_lt i hi).ne'
      · exact (show b i = b ⟨r.val, by omega⟩ from congrArg b (Fin.ext hi)) ▸ hne
      · exact (hα_lt_b_of_gt i hi).ne
    have hinv_le : ∀ {x y : ℝ}, x ≤ y → (y < α ∨ α < x) → (α - x)⁻¹ ≤ (α - y)⁻¹ := by
      rintro x y hxy (hy | hx)
      · exact inv_anti₀ (sub_pos.mpr hy) (sub_le_sub_left hxy α)
      · rw [show (α - x)⁻¹ = -(x - α)⁻¹ by rw [← neg_sub, inv_neg],
          show (α - y)⁻¹ = -(y - α)⁻¹ by rw [← neg_sub, inv_neg], neg_le_neg_iff]
        exact inv_anti₀ (sub_pos.mpr hx) (by linarith)
    have hinv_lt : ∀ {x y : ℝ}, x < y → (y < α ∨ α < x) → (α - x)⁻¹ < (α - y)⁻¹ := by
      rintro x y hxy (hy | hx)
      · exact inv_strictAnti₀ (sub_pos.mpr hy) (sub_lt_sub_left hxy α)
      · rw [show (α - x)⁻¹ = -(x - α)⁻¹ by rw [← neg_sub, inv_neg],
          show (α - y)⁻¹ = -(y - α)⁻¹ by rw [← neg_sub, inv_neg], neg_lt_neg_iff]
        exact inv_strictAnti₀ (sub_pos.mpr hx) (by linarith)
    rcases lt_trichotomy (b ⟨r.val, by omega⟩) α with hbr_lt | hbr_eq | hα_lt_br
    · -- Case 1: `b r < α`; every term `(α - a i)⁻¹ ≤ (α - b i)⁻¹` with strict inequality at `j₀`
      have hside : ∀ i : Fin m, b i < α ∨ α < a i := fun i ↦ by
        rcases le_or_gt i.val r.val with hle | hgt
        · left
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hb_lt_of_lt i hlt
          · exact (show b i = b ⟨r.val, by omega⟩ from congrArg b (Fin.ext heq)) ▸ hbr_lt
        · right
          exact hα_hi.trans_le (hu.strictMono.monotone (Fin.le_def.mpr (by dsimp; omega)))
      have hdiv_pos : 0 < (derivative v).eval α / v.eval α := by
        rw [hv.eval_derivative_div_eval (hb_ne_of hbr_lt.ne'), ← hsum_a]
        exact Finset.sum_lt_sum (fun i _ ↦ hinv_le (ale_b i) (hside i))
          ⟨j₀, mem_univ j₀, hinv_lt hj₀ (hside j₀)⟩
      have hv_sign : 0 < (-1 : ℝ) ^ (m - (r.val + 1)) * v.eval α :=
        hv.eval_sign_pos
          (fun i hi ↦ by
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
            · exact hb_lt_of_lt i hlt
            · exact (show b i = b ⟨r.val, by omega⟩ from congrArg b (Fin.ext heq)) ▸ hbr_lt)
          (fun i hi ↦ hα_lt_b_of_gt i (by omega))
      have hv_ne : v.eval α ≠ 0 := by intro h0; simp [h0] at hv_sign
      have hprod := mul_pos hdiv_pos hv_sign
      have hsub : m - (r.val + 1) = m - 1 - r.val := by omega
      rw [hsub, show (derivative v).eval α / v.eval α * ((-1 : ℝ) ^ (m - 1 - r.val) * v.eval α) =
        (-1 : ℝ) ^ (m - 1 - r.val) * (derivative v).eval α by field_simp [hv_ne]] at hprod
      exact hprod
    · -- Case 2: `α = b r`
      simpa [← hbr_eq] using hv.deriv_at_root_sign_pos ⟨r.val, by omega⟩
    · -- Case 3: `α < b r`; compare `(α - b j)⁻¹ ≤ (α - a (j + 1))⁻¹` with strict tail terms
      have hshift_le : ∀ j : Fin (m - 1),
          (α - b ⟨j.val, by omega⟩)⁻¹ ≤ (α - a ⟨j.val + 1, by omega⟩)⁻¹ := fun j ↦ by
        refine hinv_le (ble_a j) ?_
        rcases lt_or_ge j.val r.val with hlt | hge
        · left
          exact (hu.strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))).trans_lt hα_lo
        · right
          rcases lt_or_eq_of_le hge with hgt | heq
          · exact hα_lt_b_of_gt _ hgt
          · exact (show b ⟨j.val, by omega⟩ = b ⟨r.val, by omega⟩ from
              congrArg b (Fin.ext heq.symm)) ▸ hα_lt_br
      have hdiv_neg : (derivative v).eval α / v.eval α < 0 := by
        rw [hv.eval_derivative_div_eval (hb_ne_of hα_lt_br.ne)]
        have hcast : ∀ f : Fin m → ℝ,
            ∑ i : Fin m, f i = f ⟨m - 1, by omega⟩ + ∑ j : Fin (m - 1), f ⟨j.val, by omega⟩ := by
          intro f
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [Fin.sum_univ_castSucc, add_comm]
          rfl
        have hcast0 : ∀ f : Fin m → ℝ,
            ∑ i : Fin m, f i = f ⟨0, by omega⟩ + ∑ j : Fin (m - 1), f ⟨j.val + 1, by omega⟩ := by
          intro f
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [Fin.sum_univ_succ]
          rfl
        have hlast_neg : (α - b ⟨m - 1, by omega⟩)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr <| by
          rcases lt_or_eq_of_le (show r.val ≤ m - 1 by omega) with hlt | heq
          · exact hα_lt_b_of_gt _ hlt
          · omega)
        have hfirst_pos : 0 < (α - a ⟨0, by omega⟩)⁻¹ := inv_pos.mpr (sub_pos.mpr <|
          (hu.strictMono.monotone (Fin.le_def.mpr (Nat.zero_le _))).trans_lt hα_lo)
        have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ univ) ↦ hshift_le j
        rw [hcast, ← hsum_a, hcast0]
        linarith
      have hv_sign : 0 < (-1 : ℝ) ^ (m - r.val) * v.eval α :=
        hv.eval_sign_pos
          (fun i hi ↦ hb_lt_of_lt i hi)
          (fun i hi ↦ by
            rcases lt_or_eq_of_le hi with hgt | heq
            · exact hα_lt_b_of_gt i hgt
            · exact (show b i = b ⟨r.val, by omega⟩ from congrArg b (Fin.ext heq.symm)) ▸ hα_lt_br)
      have hv_ne : v.eval α ≠ 0 := by intro h0; simp [h0] at hv_sign
      have hpow : (-1 : ℝ) ^ (m - r.val) = -((-1 : ℝ) ^ (m - 1 - r.val)) := by
        rw [show m - r.val = (m - 1 - r.val) + 1 by omega, pow_succ]; ring
      have hprod := mul_neg_of_neg_of_pos hdiv_neg hv_sign
      rw [hpow, show (derivative v).eval α / v.eval α *
          (-((-1 : ℝ) ^ (m - 1 - r.val)) * v.eval α) =
          -((-1 : ℝ) ^ (m - 1 - r.val) * (derivative v).eval α) by field_simp [hv_ne]] at hprod
      linarith
  -- Locate all `m - 1` roots of `v'`: one in `(a' r, a' (r+1))` for `r < m - 2` and one in
  -- `(a' (m - 2), b (m - 1))`.
  have hex_c : ∀ r : Fin (m - 1),
      ∃ c, (a' r < c ∧ if h : r.val + 1 < m - 1 then c < a' ⟨r.val + 1, h⟩ else
        c < b ⟨m - 1, by omega⟩) ∧ (derivative v).eval c = 0 := by
    intro r
    split_ifs with hlt
    · have h1 : m - 1 - r.val = (m - 1 - (r.val + 1)) + 1 := by omega
      obtain ⟨c, hc_mem, hc_root⟩ := exists_root_Ioo_of_alternating_sign
        (ha₁.strictMono (Fin.lt_def.mpr (by simp)))
        (h1 ▸ hv'_sign r) (hv'_sign ⟨r.val + 1, hlt⟩)
      exact ⟨c, hc_mem, hc_root⟩
    · have hleft : (derivative v).eval (a' r) < 0 := by
        have h := hv'_sign r
        rw [show m - 1 - r.val = 1 by omega] at h
        linarith
      have hright : 0 < (derivative v).eval (b ⟨m - 1, by omega⟩) := by
        have h := hv.deriv_at_root_sign_pos ⟨m - 1, by omega⟩
        simpa [Nat.sub_self] using h
      have hlt_end : a' r < b ⟨m - 1, by omega⟩ :=
        (ha₁_between r).2.trans_le ((hu.strictMono.monotone (Fin.le_def.mpr (by simp))).trans
          (ale_b ⟨m - 1, by omega⟩))
      obtain ⟨c, hc_mem, hc_root⟩ := intermediate_value_Ioo hlt_end.le
        (derivative v).continuous.continuousOn ⟨hleft, hright⟩
      exact ⟨c, hc_mem, hc_root⟩
  choose c hc_bnd hc_root using hex_c
  have hc_hi : ∀ r : Fin (m - 2), c ⟨r.val, by omega⟩ < a' ⟨r.val + 1, by omega⟩ := fun r ↦ by
    have h := (hc_bnd ⟨r.val, by omega⟩).2
    simpa [show r.val + 1 < m - 1 by omega] using h
  have hc_mono : StrictMono c := fun i j hij ↦ by
    have hi : i.val + 1 < m - 1 := by have := Fin.lt_def.mp hij; omega
    calc c i < a' ⟨i.val + 1, hi⟩ := hc_hi ⟨i.val, by omega⟩
      _ ≤ a' j :=
        ha₁.strictMono.monotone (Fin.le_def.mpr (by have := Fin.lt_def.mp hij; simp; omega))
      _ < c j := (hc_bnd j).1
  have hbc : b' = c := hv'.roots_unique ⟨hv'.natDegree_eq, hv'.leadingCoeff_pos, hc_mono, hc_root⟩
  rw [hbc]
  exact ⟨fun r ↦ (hc_bnd r).1, hc_hi⟩

/-- Iterating Markov's interlacing lemma `k ≥ 1` times preserves strict interlacing. -/
private theorem HasSimpleRoots.interlaces_iterate_derivative {u v : ℝ[X]} {m : ℕ}
    {a b : Fin m → ℝ} (hu : HasSimpleRoots u m a) (hv : HasSimpleRoots v m b)
    (hw : WeaklyInterlaces a b) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    {a' b' : Fin (m - k) → ℝ}
    (hu' : HasSimpleRoots (derivative^[k] u) (m - k) a')
    (hv' : HasSimpleRoots (derivative^[k] v) (m - k) b') :
    StrictlyInterlaces a' b' := by
  induction k with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact hu.interlaces_derivative (by omega) hv hw (by simpa using hu') (by simpa using hv')
    · obtain ⟨ar', har'⟩ := hu.exists_iterate_derivative (by omega : r ≤ m)
      obtain ⟨br', hbr'⟩ := hv.exists_iterate_derivative (by omega : r ≤ m)
      have hstr := ih hr (by omega) har' hbr'
      have hw' : WeaklyInterlaces ar' br' :=
        ⟨fun j ↦ (hstr.1 j).le, fun j ↦ (hstr.2 j).le, ⟨⟨0, by omega⟩, hstr.1 ⟨0, by omega⟩⟩⟩
      have hsub : m - r - 1 = m - (r + 1) := by omega
      have hu'' : HasSimpleRoots (derivative (derivative^[r] u)) (m - r - 1)
          (a' ∘ Fin.cast hsub) :=
        ⟨by rw [← Function.iterate_succ_apply' derivative r u, hu'.natDegree_eq, hsub],
         by rw [← Function.iterate_succ_apply' derivative r u]; exact hu'.leadingCoeff_pos,
         hu'.strictMono.comp fun _ _ h ↦ h,
         fun j ↦ by rw [← Function.iterate_succ_apply' derivative r u]; exact hu'.eval_eq_zero _⟩
      have hv'' : HasSimpleRoots (derivative (derivative^[r] v)) (m - r - 1)
          (b' ∘ Fin.cast hsub) :=
        ⟨by rw [← Function.iterate_succ_apply' derivative r v, hv'.natDegree_eq, hsub],
         by rw [← Function.iterate_succ_apply' derivative r v]; exact hv'.leadingCoeff_pos,
         hv'.strictMono.comp fun _ _ h ↦ h,
         fun j ↦ by rw [← Function.iterate_succ_apply' derivative r v]; exact hv'.eval_eq_zero _⟩
      have hstep := har'.interlaces_derivative (by omega) hbr' hw' hu'' hv''
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · simpa using hstep.1 (j.cast hsub.symm)
      · simpa using hstep.2 ⟨j.val, by omega⟩

/-! ### Leibniz rule and Shadrin's Chebyshev majorant bound -/

/-- Leibniz rule for `(X + C a) * f`:
`((X + a) f)^{(k + 1)} = (X + a) f^{(k + 1)} + (k + 1) f^{(k)}`. -/
private theorem iterate_derivative_X_add_C_mul (a : ℝ) (f : ℝ[X]) (k : ℕ) :
    derivative^[k + 1] ((X + C a) * f) =
      (X + C a) * derivative^[k + 1] f + C ((k + 1 : ℕ) : ℝ) * derivative^[k] f := by
  rw [add_mul, iterate_map_add derivative (k + 1), mul_comm X f, iterate_derivative_mul_X,
    iterate_derivative_C_mul, Nat.add_sub_cancel, nsmul_eq_mul, ← C_eq_natCast]
  ring

/-- **Shadrin's majorant bound** ([Shadrin2004], Lemma 5.17, (5.14)): for `1 ≤ k` and
`x ∈ [-1, 1]`, `|k⁻¹ (x² - 1) T_d^{(k+1)}(x) + x T_d^{(k)}(x)| ≤ T_d^{(k)}(1)`. -/
private theorem abs_eval_shadrin_majorant_le (d : ℕ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(k : ℝ)⁻¹ * (x ^ 2 - 1) * (derivative^[k + 1] (Chebyshev.T ℝ d)).eval x +
        x * (derivative^[k] (Chebyshev.T ℝ d)).eval x| ≤
      (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hspan := Chebyshev.T_iterate_derivative_mem_span_T (R := ℝ) d k'
  obtain ⟨f, hfsupp, hfderiv⟩ := Submodule.mem_span_set.mp hspan
  have hsum0 : ∑ q ∈ f.support, f q • q = derivative^[k'] (Chebyshev.T ℝ d) := by
    rw [← hfderiv]; rfl
  have hsum1 : ∑ q ∈ f.support, f q • derivative q =
      derivative^[k' + 1] (Chebyshev.T ℝ d) := by
    rw [Function.iterate_succ_apply', ← hsum0, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ (map_nsmul derivative (f q) q).symm
  have hsum2 : ∑ q ∈ f.support, f q • derivative (derivative q) =
      derivative^[k' + 2] (Chebyshev.T ℝ d) := by
    rw [Function.iterate_succ_apply', ← hsum1, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ (map_nsmul derivative (f q) (derivative q)).symm
  have hlin : ((k' + 1 : ℕ) : ℝ)⁻¹ * (x ^ 2 - 1) *
        (derivative^[k' + 2] (Chebyshev.T ℝ d)).eval x +
        x * (derivative^[k' + 1] (Chebyshev.T ℝ d)).eval x =
      ∑ q ∈ f.support, (f q : ℝ) * (((k' + 1 : ℕ) : ℝ)⁻¹ * (x ^ 2 - 1) *
        (derivative (derivative q)).eval x + x * (derivative q).eval x) := by
    rw [← hsum2, ← hsum1, eval_finsetSum, eval_finsetSum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [nsmul_eq_mul, eval_mul, eval_natCast]
    ring
  have hrhs : (derivative^[k' + 1] (Chebyshev.T ℝ d)).eval 1 =
      ∑ q ∈ f.support, (f q : ℝ) * (derivative q).eval 1 := by
    rw [← hsum1, eval_finsetSum]
    exact Finset.sum_congr rfl fun q _ ↦ by simp
  rw [hlin, hrhs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
  obtain ⟨m, -, rfl⟩ := hfsupp hq
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  -- Apply the Chebyshev ODE `(x² - 1) T_m''(x) + x T_m'(x) = m² T_m(x)`.
  have hode := Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (m : ℤ) 0 x
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.cast_zero, mul_zero,
    zero_add, one_mul, Int.cast_natCast, zero_pow two_ne_zero, sub_zero] at hode
  have hident : ((k' + 1 : ℕ) : ℝ)⁻¹ * (x ^ 2 - 1) *
        (derivative (derivative (Chebyshev.T ℝ m))).eval x +
      x * (derivative (Chebyshev.T ℝ m)).eval x =
      ((k' + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ) ^ 2 * (Chebyshev.T ℝ m).eval x +
        (1 - ((k' + 1 : ℕ) : ℝ)⁻¹) * x * (derivative (Chebyshev.T ℝ m)).eval x := by
    linear_combination -(((k' + 1 : ℕ) : ℝ)⁻¹ * hode)
  have hk_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
  have hk_inv_le : ((k' + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have h1sub : 0 ≤ 1 - ((k' + 1 : ℕ) : ℝ)⁻¹ := sub_nonneg.mpr hk_inv_le
  have hT_le : |(Chebyshev.T ℝ m).eval x| ≤ 1 :=
    Chebyshev.abs_eval_T_real_le_one m (abs_le.mpr hx)
  have hT'1 : (derivative (Chebyshev.T ℝ m)).eval 1 = (m : ℝ) ^ 2 := by
    simpa using Chebyshev.derivative_T_eval_one (R := ℝ) (m : ℤ)
  have hT'_le : |(derivative (Chebyshev.T ℝ m)).eval x| ≤ (m : ℝ) ^ 2 := by
    have h1 := Chebyshev.abs_iterate_derivative_T_real_le m 1 (abs_le.mpr hx)
    simpa [hT'1] using h1
  rw [hident, hT'1]
  calc |((k' + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ) ^ 2 * (Chebyshev.T ℝ m).eval x +
          (1 - ((k' + 1 : ℕ) : ℝ)⁻¹) * x * (derivative (Chebyshev.T ℝ m)).eval x|
      ≤ |((k' + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ) ^ 2 * (Chebyshev.T ℝ m).eval x| +
          |(1 - ((k' + 1 : ℕ) : ℝ)⁻¹) * x * (derivative (Chebyshev.T ℝ m)).eval x| :=
        abs_add_le _ _
    _ = ((k' + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ) ^ 2 * |(Chebyshev.T ℝ m).eval x| +
          (1 - ((k' + 1 : ℕ) : ℝ)⁻¹) * |x| * |(derivative (Chebyshev.T ℝ m)).eval x| := by
        simp only [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le),
          abs_of_nonneg (sq_nonneg (m : ℝ)), abs_of_nonneg h1sub]
    _ ≤ ((k' + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ) ^ 2 * 1 +
          (1 - ((k' + 1 : ℕ) : ℝ)⁻¹) * 1 * (m : ℝ) ^ 2 := by
        have hx_le : |x| ≤ 1 := abs_le.mpr hx
        gcongr
    _ = (m : ℝ) ^ 2 := by ring

/-! ### Main proof on Chebyshev and Zolotarev intervals -/

/-- Degree and leading-coefficient positivity of iterated derivatives of `T_d`. -/
private theorem natDegree_and_leadingCoeff_iterate_derivative_T (d : ℕ) {k : ℕ} (hk : k ≤ d) :
    (derivative^[k] (Chebyshev.T ℝ d)).natDegree = d - k ∧
      0 < (derivative^[k] (Chebyshev.T ℝ d)).leadingCoeff := by
  induction k with
  | zero =>
    refine ⟨by rw [Function.iterate_zero_apply, Chebyshev.natDegree_T, Int.natAbs_natCast,
        Nat.sub_zero], by rw [Function.iterate_zero_apply, Chebyshev.leadingCoeff_T]; positivity⟩
  | succ k ih =>
    obtain ⟨hdeg, hlc⟩ := ih (by omega)
    refine ⟨by rw [Function.iterate_succ_apply', natDegree_derivative, hdeg]; omega, ?_⟩
    rw [Function.iterate_succ_apply', leadingCoeff_derivative, hdeg]
    have hpos : (0 : ℝ) < (d - k : ℕ) := by exact_mod_cast (by omega : 0 < d - k)
    exact mul_pos hlc hpos

/-- Partition of `[-1, 1]` into the `m + 1` closed intervals `[L j, R j]` and the `m` open gaps
`(R j, L (j + 1))`. -/
private theorem mem_Icc_partition_intervals {m : ℕ} {L R : Fin (m + 1) → ℝ}
    (hL0 : L 0 = -1) (hRm : R (Fin.last m) = 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (∃ j : Fin (m + 1), x ∈ Set.Icc (L j) (R j)) ∨
      ∃ j : Fin m, x ∈ Set.Ioo (R j.castSucc) (L j.succ) := by
  classical
  have hmem : (univ.filter fun j : Fin (m + 1) ↦ L j ≤ x).Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_univ 0, hL0.symm ▸ hx.1⟩⟩
  set j := (univ.filter fun j : Fin (m + 1) ↦ L j ≤ x).max' hmem
  have hj_le : L j ≤ x := (mem_filter.mp (Finset.max'_mem _ hmem)).2
  by_cases hxR : x ≤ R j
  · exact Or.inl ⟨j, hj_le, hxR⟩
  · push Not at hxR
    have hj_lt : j.val < m := by
      by_contra hge
      have hlast : j = Fin.last m := Fin.ext (by simp; omega)
      rw [hlast, hRm] at hxR
      linarith [hx.2]
    let j' : Fin m := ⟨j.val, hj_lt⟩
    have hj'_cast : j'.castSucc = j := Fin.ext rfl
    have hxL : x < L j'.succ := by
      by_contra hge
      push Not at hge
      have hmax := Finset.le_max' (univ.filter fun i : Fin (m + 1) ↦ L i ≤ x) j'.succ
        (mem_filter.mpr ⟨mem_univ _, hge⟩)
      have : j'.succ.val ≤ j.val := hmax
      simp [j'] at this
    exact Or.inr ⟨j', hj'_cast.symm ▸ hxR, hxL⟩

/-- The `d + 1` Chebyshev extrema in strictly increasing order `τ₀ = -1 < τ₁ < ⋯ < τ_d = 1`. -/
private noncomputable def chebNodeAsc (d : ℕ) (i : Fin (d + 1)) : ℝ :=
  Chebyshev.node d (d - i.val)

private theorem strictMono_chebNodeAsc (d : ℕ) : StrictMono (chebNodeAsc d) := fun i j hij ↦
  Chebyshev.node_lt (Nat.sub_le d i.val) (by have := j.isLt; have := Fin.lt_def.mp hij; omega)

private theorem eval_T_chebNodeAsc (d : ℕ) (i : Fin (d + 1)) :
    (Chebyshev.T ℝ d).eval (chebNodeAsc d i) = (-1 : ℝ) ^ (d - i.val) :=
  Chebyshev.eval_T_real_node (Finset.mem_Iic.mpr (Nat.sub_le d i.val))

/-- Positivity of `T_d(τ_i) * nodalWeight univ τ i = |nodalWeight univ τ i|`. -/
private theorem chebNodeAsc_weight_pos (d : ℕ) (i : Fin (d + 1)) :
    0 < (Chebyshev.T ℝ d).eval (chebNodeAsc d i) * Lagrange.nodalWeight univ (chebNodeAsc d) i := by
  rw [eval_T_chebNodeAsc, Lagrange.nodalWeight, Finset.prod_inv_distrib]
  have hinv := inv_pos.mpr (prod_erase_sub_sign_pos (strictMono_chebNodeAsc d) i)
  rwa [mul_inv, ← inv_pow, inv_neg_one] at hinv

private theorem abs_nodalWeight_chebNodeAsc (d : ℕ) (i : Fin (d + 1)) :
    |Lagrange.nodalWeight univ (chebNodeAsc d) i| =
      (Chebyshev.T ℝ d).eval (chebNodeAsc d i) * Lagrange.nodalWeight univ (chebNodeAsc d) i := by
  calc |Lagrange.nodalWeight univ (chebNodeAsc d) i|
      = |(Chebyshev.T ℝ d).eval (chebNodeAsc d i) *
          Lagrange.nodalWeight univ (chebNodeAsc d) i| := by
          rw [abs_mul, eval_T_chebNodeAsc, abs_neg_one_pow, one_mul]
    _ = _ := abs_of_pos (chebNodeAsc_weight_pos d i)

/-- Differentiated Lagrange interpolation at the `d + 1` ascending Chebyshev extrema. -/
private theorem eval_iterate_derivative_eq_sum_chebNodeAsc {d : ℕ} (k : ℕ) {f : ℝ[X]}
    (hf : f.natDegree ≤ d) (t : ℝ) :
    (derivative^[k] f).eval t =
      ∑ i : Fin (d + 1), f.eval (chebNodeAsc d i) * Lagrange.nodalWeight univ (chebNodeAsc d) i *
        (derivative^[k] (Lagrange.nodal (univ.erase i) (chebNodeAsc d))).eval t := by
  have hdeg : f.degree < #(univ : Finset (Fin (d + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf)
  have hinterp : f = ∑ i : Fin (d + 1),
      C (f.eval (chebNodeAsc d i) * Lagrange.nodalWeight univ (chebNodeAsc d) i) *
        Lagrange.nodal (univ.erase i) (chebNodeAsc d) := by
    conv_lhs => rw [Lagrange.eq_interpolate (strictMono_chebNodeAsc d).injective.injOn hdeg]
    rw [Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ i),
      ← Lagrange.nodal_erase_eq_nodal_div (mem_univ i), map_mul]
    ring
  conv_lhs => rw [hinterp, ← pow_apply_eq_iterate, map_sum]
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_apply_eq_iterate, iterate_derivative_C_mul, eval_mul, eval_C]

/-- Top-derivative case `k = d` of the Markov–Duffin–Schaeffer inequality (`M = 1`): every
`d`-th derivative of a monic degree-`d` nodal basis polynomial is the constant `d! ≥ 0`. -/
private theorem abs_eval_iterate_derivative_self_of_forall_node_one {d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hM : ∀ i ≤ d, |p.eval (Chebyshev.node d i)| ≤ 1) (x : ℝ) :
    |(derivative^[d] p).eval x| ≤ (derivative^[d] (Chebyshev.T ℝ d)).eval 1 := by
  have hnodal_deriv : ∀ (i : Fin (d + 1)) (y : ℝ),
      (derivative^[d] (Lagrange.nodal (univ.erase i) (chebNodeAsc d))).eval y =
        (d.factorial : ℝ) := by
    intro i y
    have hmonic : (Lagrange.nodal (univ.erase i) (chebNodeAsc d)).Monic :=
      monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    have hdeg : (Lagrange.nodal (univ.erase i) (chebNodeAsc d)).natDegree = d := by
      rw [Lagrange.natDegree_nodal, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      omega
    have h0 : (derivative^[d] (Lagrange.nodal (univ.erase i) (chebNodeAsc d))).natDegree ≤ 0 :=
      (natDegree_iterate_derivative _ d).trans (by omega)
    have hcoeff : (Lagrange.nodal (univ.erase i) (chebNodeAsc d)).coeff d = 1 := by
      have : (Lagrange.nodal (univ.erase i) (chebNodeAsc d)).coeff
          (Lagrange.nodal (univ.erase i) (chebNodeAsc d)).natDegree = 1 := hmonic.leadingCoeff
      rwa [hdeg] at this
    rw [eq_C_of_natDegree_le_zero h0, eval_C, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, hcoeff, mul_one]
  rw [eval_iterate_derivative_eq_sum_chebNodeAsc d hp x,
    eval_iterate_derivative_eq_sum_chebNodeAsc d
      (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]) 1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hp_i : |p.eval (chebNodeAsc d i)| ≤ 1 := hM (d - i.val) (Nat.sub_le d i.val)
  rw [hnodal_deriv i x, hnodal_deriv i 1, abs_mul, abs_mul,
    abs_of_nonneg (a := (d.factorial : ℝ)) (Nat.cast_nonneg _), abs_nodalWeight_chebNodeAsc]
  calc |p.eval (chebNodeAsc d i)| *
        ((Chebyshev.T ℝ d).eval (chebNodeAsc d i) * Lagrange.nodalWeight univ (chebNodeAsc d) i) *
        (d.factorial : ℝ)
      ≤ 1 * ((Chebyshev.T ℝ d).eval (chebNodeAsc d i) *
          Lagrange.nodalWeight univ (chebNodeAsc d) i) * (d.factorial : ℝ) := by
        have := (chebNodeAsc_weight_pos d i).le
        gcongr
    _ = _ := by rw [one_mul]

/-- Root-counting step for Zolotarev intervals ([Shadrin2004], Theorem 5.15): if `r` has degree
`m + 1`, `q` has degree `≤ m`, `(-1)^(m - j) * (-r(L j)) > 0`, `(-1)^(m - j) * r(R j) > 0`, and
`|q| ≤ |r|` at all `L j` and `R j`, then `|q(x)| ≤ |r(x)|` in every gap `(R j₀, L (j₀ + 1))`. -/
private theorem abs_eval_le_of_zolotarev_sign {m : ℕ} {r q : ℝ[X]} (hr_deg : r.natDegree = m + 1)
    (hq_deg : q.natDegree ≤ m) {L R : Fin (m + 1) → ℝ}
    (hLR : ∀ j : Fin (m + 1), L j < R j) (hRL : ∀ j : Fin m, R j.castSucc < L j.succ)
    (hrL_pos : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.val) * (-r.eval (L j)))
    (hrR_pos : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.val) * r.eval (R j))
    (hqL : ∀ j : Fin (m + 1), |q.eval (L j)| ≤ (-1 : ℝ) ^ (m - j.val) * (-r.eval (L j)))
    (hqR : ∀ j : Fin (m + 1), |q.eval (R j)| ≤ (-1 : ℝ) ^ (m - j.val) * r.eval (R j))
    {j₀ : Fin m} {x : ℝ} (hx : x ∈ Set.Ioo (R j₀.castSucc) (L j₀.succ)) :
    |q.eval x| ≤ |r.eval x| := by
  classical
  by_contra hgt
  push Not at hgt
  have hq_ne : q.eval x ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hgt; linarith [abs_nonneg (r.eval x)]
  set lam : ℝ := r.eval x / q.eval x
  have hlam_lt : |lam| < 1 := by rw [abs_div, div_lt_one (abs_pos.mpr hq_ne)]; exact hgt
  let Q : ℝ[X] := r - C lam * q
  have hQ_deg : Q.natDegree = m + 1 := by
    have hlt : (C lam * q).natDegree < r.natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (by omega)
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hr_deg]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega
  have hQx : Q.eval x = 0 := by
    simp only [Q, eval_sub, eval_mul, eval_C, lam]
    rw [div_mul_cancel₀ _ hq_ne, sub_self]
  have hex_c : ∀ j : Fin (m + 1), ∃ t ∈ Set.Ioo (L j) (R j), Q.eval t = 0 := by
    intro j
    have hstrict_mul : ∀ {A B : ℝ}, 0 < A → |B| ≤ A →
        |(-1 : ℝ) ^ (m - j.val) * (lam * B)| < A := fun {A B} hA hB ↦ by
      rw [abs_mul, abs_neg_one_pow, one_mul, abs_mul]
      calc |lam| * |B| ≤ |lam| * A := mul_le_mul_of_nonneg_left hB (abs_nonneg lam)
        _ < 1 * A := mul_lt_mul_of_pos_right hlam_lt hA
        _ = A := one_mul _
    have hQL : 0 < (-1 : ℝ) ^ (m - j.val + 1) * Q.eval (L j) := by
      have hbound := hstrict_mul (hrL_pos j) (hqL j)
      have heq : (-1 : ℝ) ^ (m - j.val + 1) * Q.eval (L j) =
          (-1 : ℝ) ^ (m - j.val) * (-r.eval (L j)) +
            (-1 : ℝ) ^ (m - j.val) * (lam * q.eval (L j)) := by
        simp only [Q, eval_sub, eval_mul, eval_C, pow_succ]; ring
      rw [heq]; linarith [(abs_lt.mp hbound).1]
    have hQR : 0 < (-1 : ℝ) ^ (m - j.val) * Q.eval (R j) := by
      have hbound := hstrict_mul (hrR_pos j) (hqR j)
      have heq : (-1 : ℝ) ^ (m - j.val) * Q.eval (R j) =
          (-1 : ℝ) ^ (m - j.val) * r.eval (R j) -
            (-1 : ℝ) ^ (m - j.val) * (lam * q.eval (R j)) := by
        simp only [Q, eval_sub, eval_mul, eval_C]; ring
      rw [heq]; linarith [(abs_lt.mp hbound).2]
    exact exists_root_Ioo_of_alternating_sign (hLR j) hQL hQR
  choose c hc_mem hc_root using hex_c
  have hR_mono : StrictMono R := Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hRL i).trans (hLR i.succ)
  have hL_mono : StrictMono L :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hLR i.castSucc).trans (hRL i)
  have hc_mono : StrictMono c := fun a b hab ↦ by
    have ha_lt : a.val < m := by have := Fin.lt_def.mp hab; omega
    let a' : Fin m := ⟨a.val, ha_lt⟩
    have hRab : R a < L b := (hRL a').trans_le (hL_mono.monotone (Fin.le_def.mpr (by
      have := Fin.lt_def.mp hab; simp [a']; omega)))
    exact (hc_mem a).2.trans (hRab.trans (hc_mem b).1)
  have hx_not_mem : x ∉ (univ.image c : Finset ℝ) := by
    intro hmem
    obtain ⟨j, -, hjx⟩ := mem_image.mp hmem
    rcases le_or_gt j.val j₀.val with hle | hgt
    · have : c j < R j₀.castSucc :=
        (hc_mem j).2.trans_le (hR_mono.monotone (Fin.le_def.mpr hle))
      linarith [hx.1, hjx]
    · have : L j₀.succ < c j :=
        (hL_mono.monotone (Fin.le_def.mpr (by simp; omega))).trans_lt (hc_mem j).1
      linarith [hx.2, hjx]
  have hcard : #(insert x (univ.image c)) = m + 2 := by
    rw [card_insert_of_notMem hx_not_mem, card_image_of_injective _ hc_mono.injective,
      card_univ, Fintype.card_fin]
  have hsub : (insert x (univ.image c)).val ⊆ Q.roots := by
    intro t ht
    rcases mem_insert.mp (by exact ht : t ∈ insert x (univ.image c)) with rfl | ht'
    · exact (mem_roots hQ_ne).mpr hQx
    · obtain ⟨j, -, rfl⟩ := mem_image.mp ht'
      exact (mem_roots hQ_ne).mpr (hc_root j)
  have hle_deg := (Multiset.card_le_card
    ((Multiset.le_iff_subset (insert x (univ.image c)).nodup).mpr hsub)).trans
    (Polynomial.card_roots' Q)
  rw [Finset.card_val, hcard, hQ_deg] at hle_deg
  omega

/-- The Shadrin majorant polynomial `k⁻¹ (X² - 1) T_d^{(k+1)} + X T_d^{(k)}` has degree
`d - k + 1` for `1 ≤ k < d`. -/
private theorem natDegree_shadrin_poly {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    (C ((k : ℝ)⁻¹) * (X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ d) +
      X * derivative^[k] (Chebyshev.T ℝ d)).natDegree = d - k + 1 := by
  set m : ℕ := d - k
  have hm : 1 ≤ m := by omega
  obtain ⟨hTk_deg, hTk_lc⟩ := natDegree_and_leadingCoeff_iterate_derivative_T d (by omega : k ≤ d)
  obtain ⟨hTk1_deg, -⟩ :=
    natDegree_and_leadingCoeff_iterate_derivative_T d (by omega : k + 1 ≤ d)
  have hx2_deg : (X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (by rw [natDegree_X_pow (R := ℝ), natDegree_one]; simp)
  have hle : (C ((k : ℝ)⁻¹) * (X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ d) +
      X * derivative^[k] (Chebyshev.T ℝ d)).natDegree ≤ m + 1 := by
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_le.trans (add_le_add
        ((natDegree_C_mul_le _ _).trans hx2_deg) (le_of_eq hTk1_deg))).trans (by omega)
    · exact (natDegree_mul_le.trans (by rw [natDegree_X, hTk_deg])).trans (by omega)
  have hcoeff_pos : 0 < (C ((k : ℝ)⁻¹) * (X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ d) +
      X * derivative^[k] (Chebyshev.T ℝ d)).coeff (m + 1) := by
    have h1 : (C ((k : ℝ)⁻¹) * (X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ d)).coeff (m + 1) =
        (k : ℝ)⁻¹ * (derivative^[k + 1] (Chebyshev.T ℝ d)).coeff (m - 1) := by
      rw [mul_assoc, coeff_C_mul, sub_mul, one_mul, coeff_sub,
        show m + 1 = (m - 1) + 2 by omega, coeff_X_pow_mul',
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ m - 1 + 2) h,
        show m - 1 + 2 - 2 = m - 1 by omega,
        coeff_eq_zero_of_natDegree_lt (by omega :
          (derivative^[k + 1] (Chebyshev.T ℝ d)).natDegree < m - 1 + 2), sub_zero]
    have h2 : (X * derivative^[k] (Chebyshev.T ℝ d)).coeff (m + 1) =
        (derivative^[k] (Chebyshev.T ℝ d)).coeff m := coeff_X_mul _ _
    have hlc1 : (derivative^[k + 1] (Chebyshev.T ℝ d)).coeff (m - 1) =
        (derivative^[k] (Chebyshev.T ℝ d)).leadingCoeff * (m : ℝ) := by
      have : (derivative^[k + 1] (Chebyshev.T ℝ d)).leadingCoeff =
          (derivative^[k] (Chebyshev.T ℝ d)).leadingCoeff * (m : ℝ) := by
        rw [Function.iterate_succ_apply', leadingCoeff_derivative, hTk_deg]
      rwa [leadingCoeff, hTk1_deg, show d - (k + 1) = m - 1 by omega] at this
    have hlc0 : (derivative^[k] (Chebyshev.T ℝ d)).coeff m =
        (derivative^[k] (Chebyshev.T ℝ d)).leadingCoeff := by
      rw [leadingCoeff, hTk_deg]
    rw [coeff_add, h1, h2, hlc1, hlc0]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    positivity
  exact le_antisymm hle (le_natDegree_of_ne_zero hcoeff_pos.ne')

/-- Relates the Shadrin majorant polynomial `k⁻¹ (X² - 1) T_d^{(k+1)} + X T_d^{(k)}` to the
`k`-th derivatives of the endpoint nodal polynomials `ω_0` and `ω_d` ([Shadrin2004], Theorem 5.15,
step 1). -/
private theorem shadrin_poly_eq_nodal_deriv {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    let c : ℝ := (derivative (Chebyshev.T ℝ d)).leadingCoeff
    let r : ℝ[X] := C ((k : ℝ)⁻¹) * (X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ d) +
      X * derivative^[k] (Chebyshev.T ℝ d)
    r = C ((k : ℝ)⁻¹ * c) * (X + 1) *
          derivative^[k] (Lagrange.nodal (univ.erase 0) (chebNodeAsc d)) -
        derivative^[k] (Chebyshev.T ℝ d) ∧
      r = C ((k : ℝ)⁻¹ * c) * (X - 1) *
          derivative^[k] (Lagrange.nodal (univ.erase (Fin.last d)) (chebNodeAsc d)) +
        derivative^[k] (Chebyshev.T ℝ d) := by
  classical
  have hd_ne : d ≠ 0 := by omega
  let τ : Fin (d + 1) → ℝ := chebNodeAsc d
  have hτ_mono : StrictMono τ := strictMono_chebNodeAsc d
  have hτ0 : τ 0 = -1 := by simp [τ, chebNodeAsc, Chebyshev.node_eq_neg_one hd_ne]
  have hτd : τ (Fin.last d) = 1 := by simp [τ, chebNodeAsc, Chebyshev.node_eq_one]
  have hT'_roots : HasSimpleRoots (derivative (Chebyshev.T ℝ d)) (d - 1)
      (fun j : Fin (d - 1) ↦ τ ⟨j.val + 1, by omega⟩) := by
    obtain ⟨_, hlc⟩ := natDegree_and_leadingCoeff_iterate_derivative_T d (k := 1) (by omega)
    refine ⟨by simp, by simpa using hlc,
      fun i j hij ↦ hτ_mono (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; simp; omega)),
      fun j ↦ ?_⟩
    have h0 := (Chebyshev.isLocalExtr_T_real (n := d) (k := d - (j.val + 1)) (by omega)
      (by omega)).deriv_eq_zero
    rwa [Polynomial.deriv] at h0
  set c : ℝ := (derivative (Chebyshev.T ℝ d)).leadingCoeff
  have hprod_mid : ∏ j : Fin (d - 1), (X - C (τ ⟨j.val + 1, by omega⟩)) =
      Lagrange.nodal (((univ : Finset (Fin (d + 1))).erase 0).erase (Fin.last d)) τ := by
    let mid : Fin (d - 1) → Fin (d + 1) := fun j ↦ ⟨j.val + 1, by omega⟩
    have hmid_inj : Function.Injective mid := fun a b h ↦
      Fin.ext (by simpa [mid, Fin.ext_iff] using h)
    have hmid_eq : ((univ : Finset (Fin (d + 1))).erase 0).erase (Fin.last d) = univ.image mid := by
      ext i
      simp only [mem_erase, mem_univ, and_true, mem_image, true_and, ne_eq, Fin.ext_iff]
      change (i.val ≠ d ∧ i.val ≠ 0) ↔ ∃ j : Fin (d - 1), j.val + 1 = i.val
      exact ⟨fun ⟨h1, h0⟩ ↦ ⟨⟨i.val - 1, by omega⟩, by simp; omega⟩, fun ⟨j, hj⟩ ↦ by omega⟩
    rw [Lagrange.nodal, hmid_eq, Finset.prod_image fun _ _ _ _ h ↦ hmid_inj h]
  have hT'_eq : derivative (Chebyshev.T ℝ d) =
      C c * Lagrange.nodal (((univ : Finset (Fin (d + 1))).erase 0).erase (Fin.last d)) τ := by
    rw [← hprod_mid]; exact hT'_roots.eq_C_leadingCoeff_mul_prod
  have hω0_eq : C c * Lagrange.nodal (univ.erase 0) τ =
      (X + C (-1 : ℝ)) * derivative (Chebyshev.T ℝ d) := by
    have hmem : Fin.last d ∈ (univ : Finset (Fin (d + 1))).erase 0 :=
      mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp; omega), mem_univ _⟩
    have hmul : Lagrange.nodal (univ.erase 0) τ = (X - C (τ (Fin.last d))) *
        Lagrange.nodal (((univ : Finset (Fin (d + 1))).erase 0).erase (Fin.last d)) τ := by
      simpa [Lagrange.nodal] using
        (Finset.mul_prod_erase ((univ : Finset (Fin (d + 1))).erase 0)
          (fun j ↦ X - C (τ j)) hmem).symm
    rw [hmul, hτd, map_neg, map_one, hT'_eq]; ring
  have hωd_eq : C c * Lagrange.nodal (univ.erase (Fin.last d)) τ =
      (X + C (1 : ℝ)) * derivative (Chebyshev.T ℝ d) := by
    have hmem : (0 : Fin (d + 1)) ∈ (univ : Finset (Fin (d + 1))).erase (Fin.last d) :=
      mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp; omega), mem_univ _⟩
    have hswap : ((univ : Finset (Fin (d + 1))).erase (Fin.last d)).erase 0 =
        ((univ : Finset (Fin (d + 1))).erase 0).erase (Fin.last d) := by
      ext i; simp only [mem_erase]; tauto
    have hmul : Lagrange.nodal (univ.erase (Fin.last d)) τ = (X - C (τ 0)) *
        Lagrange.nodal (((univ : Finset (Fin (d + 1))).erase 0).erase (Fin.last d)) τ := by
      rw [← hswap]
      simpa [Lagrange.nodal] using
        (Finset.mul_prod_erase ((univ : Finset (Fin (d + 1))).erase (Fin.last d))
          (fun j ↦ X - C (τ j)) hmem).symm
    rw [hmul, hτ0, map_neg, map_one, sub_neg_eq_add, hT'_eq]; ring
  -- Unified Leibniz step for `a = ±1`: if `C c * g = (X + C a) * T_d'`, then
  -- `r = C (k⁻¹ * c) * (X - C a) * g^{(k)} + C a * T_d^{(k)}`.
  have hrel : ∀ (g : ℝ[X]) (a : ℝ), a ^ 2 = 1 →
      C c * g = (X + C a) * derivative (Chebyshev.T ℝ d) →
      C ((k : ℝ)⁻¹) * (X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ d) +
        X * derivative^[k] (Chebyshev.T ℝ d) =
      C ((k : ℝ)⁻¹ * c) * (X - C a) * derivative^[k] g +
        C a * derivative^[k] (Chebyshev.T ℝ d) := by
    intro g a ha hg
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk_ne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hder := congrArg (derivative^[k' + 1]) hg
    rw [iterate_derivative_C_mul, iterate_derivative_X_add_C_mul,
      ← Function.iterate_succ_apply derivative (k' + 1) (Chebyshev.T ℝ d),
      ← Function.iterate_succ_apply derivative k' (Chebyshev.T ℝ d)] at hder
    have hstep : C (((k' + 1 : ℕ) : ℝ)⁻¹ * c) * (X - C a) * derivative^[k' + 1] g =
        C (((k' + 1 : ℕ) : ℝ)⁻¹) * (X - C a) * (C c * derivative^[k' + 1] g) := by
      rw [map_mul]; ring
    have hkk : C (((k' + 1 : ℕ) : ℝ)⁻¹) * C (((k' + 1 : ℕ) : ℝ)) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hk_ne, map_one]
    have ha2 : (C a : ℝ[X]) ^ 2 = 1 := by rw [← map_pow, ha, map_one]
    rw [hstep, hder]
    linear_combination
      -(X - C a) * derivative^[k' + 1] (Chebyshev.T ℝ d) * hkk +
      C (((k' + 1 : ℕ) : ℝ)⁻¹) * derivative^[k' + 2] (Chebyshev.T ℝ d) * ha2
  refine ⟨?_, ?_⟩
  · simpa [map_neg, map_one, sub_neg_eq_add, sub_eq_add_neg] using
      hrel _ (-1) (by norm_num) hω0_eq
  · simpa [map_one] using hrel _ 1 (by norm_num) hωd_eq

/-- The `M = 1` case of the Markov–Duffin–Schaeffer inequality for `1 ≤ k < d`
([Shadrin2004], Proposition 5.14, Theorem 5.15 and Theorem 5.18). -/
private theorem abs_eval_iterate_derivative_le_of_forall_node_one {d k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k < d) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hM : ∀ i ≤ d, |p.eval (Chebyshev.node d i)| ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[k] p).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
  classical
  set m : ℕ := d - k
  have hm : 1 ≤ m := by omega
  let τ : Fin (d + 1) → ℝ := chebNodeAsc d
  have hτ_mono : StrictMono τ := strictMono_chebNodeAsc d
  let ω : Fin (d + 1) → ℝ[X] := fun i ↦ Lagrange.nodal (univ.erase i) τ
  have hω_roots : ∀ i : Fin (d + 1), HasSimpleRoots (ω i) d (τ ∘ i.succAbove) := by
    intro i
    have hmonic : (ω i).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    refine ⟨?_, by rw [hmonic.leadingCoeff]; exact one_pos, hτ_mono.comp i.strictMono_succAbove,
      fun j ↦ Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨Fin.succAbove_ne i j, mem_univ _⟩)⟩
    rw [Lagrange.natDegree_nodal, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  -- Obtain the `m` simple roots `ζ i` of `ω_i^{(k)}` in `(-1, 1)`
  have hζ_ex : ∀ i : Fin (d + 1), ∃ ζ : Fin m → ℝ,
      HasSimpleRoots (derivative^[k] (ω i)) m ζ ∧ ∀ j, ζ j ∈ Set.Ioo (-1 : ℝ) 1 := fun i ↦ by
    obtain ⟨ζ, hζ⟩ := (hω_roots i).exists_iterate_derivative (by omega : k ≤ d)
    exact ⟨ζ, hζ, (hω_roots i).iterate_derivative_mem_Ioo
      (fun _ ↦ Chebyshev.node_mem_Icc) hk1 (by omega) hζ⟩
  choose ζ hζ hζ_Ioo using hζ_ex
  let ξ : Fin m → ℝ := ζ (Fin.last d)
  let η : Fin m → ℝ := ζ 0
  -- Weak interlacing `ω_d ⪯ ω_i ⪯ ω_0` via `j.castSucc ≤ i.succAbove j ≤ j.succ`
  have hsuccAbove_bounds : ∀ (i : Fin (d + 1)) (j : Fin d),
      j.castSucc ≤ i.succAbove j ∧ i.succAbove j ≤ j.succ := fun i j ↦ by
    by_cases hlt : j.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt i j hlt]; exact ⟨le_rfl, Fin.castSucc_le_succ j⟩
    · rw [Fin.succAbove_of_le_castSucc i j (not_lt.mp hlt)]; exact ⟨Fin.castSucc_le_succ j, le_rfl⟩
  have hξ_lt_η : StrictlyInterlaces ξ η := by
    have hw : WeaklyInterlaces (τ ∘ (Fin.last d).succAbove) (τ ∘ (0 : Fin (d + 1)).succAbove) := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ⟨⟨0, by omega⟩, ?_⟩⟩
      · simp only [Function.comp_apply, Fin.succAbove_last, Fin.succAbove_zero]
        exact (hτ_mono Fin.castSucc_lt_succ).le
      · simp only [Function.comp_apply, Fin.succAbove_last, Fin.succAbove_zero]
        exact le_of_eq (congrArg τ (Fin.ext rfl))
      · simp only [Function.comp_apply, Fin.succAbove_last, Fin.succAbove_zero]
        exact hτ_mono Fin.castSucc_lt_succ
    exact (hω_roots (Fin.last d)).interlaces_iterate_derivative (hω_roots 0) hw hk1 hkd
      (hζ (Fin.last d)) (hζ 0)
  have hζ_between : ∀ (i : Fin (d + 1)) (j : Fin m), ξ j ≤ ζ i j ∧ ζ i j ≤ η j := by
    intro i j
    constructor
    · rcases eq_or_ne i (Fin.last d) with rfl | hne
      · exact le_rfl
      · have hi_lt : i.val < d := by have := Fin.val_ne_of_ne hne; simp at this; omega
        have hw : WeaklyInterlaces (τ ∘ (Fin.last d).succAbove) (τ ∘ i.succAbove) := by
          refine ⟨fun l ↦ ?_, fun l ↦ ?_, ⟨⟨i.val, hi_lt⟩, ?_⟩⟩
          · simp only [Function.comp_apply, Fin.succAbove_last]
            exact hτ_mono.monotone (hsuccAbove_bounds i l).1
          · simp only [Function.comp_apply, Fin.succAbove_last]
            exact hτ_mono.monotone ((hsuccAbove_bounds i _).2.trans (Fin.le_def.mpr (by simp)))
          · simp only [Function.comp_apply, Fin.succAbove_last]
            have hle : i ≤ (⟨i.val, hi_lt⟩ : Fin d).castSucc := Fin.le_def.mpr le_rfl
            rw [Fin.succAbove_of_le_castSucc i _ hle]
            exact hτ_mono Fin.castSucc_lt_succ
        exact (((hω_roots (Fin.last d)).interlaces_iterate_derivative (hω_roots i) hw hk1 hkd
          (hζ (Fin.last d)) (hζ i)).1 j).le
    · rcases eq_or_ne i 0 with rfl | hne
      · exact le_rfl
      · have hw : WeaklyInterlaces (τ ∘ i.succAbove) (τ ∘ (0 : Fin (d + 1)).succAbove) := by
          refine ⟨fun l ↦ ?_, fun l ↦ ?_, ⟨⟨0, by omega⟩, ?_⟩⟩
          · simp only [Function.comp_apply, Fin.succAbove_zero]
            exact hτ_mono.monotone (hsuccAbove_bounds i l).2
          · simp only [Function.comp_apply, Fin.succAbove_zero]
            exact hτ_mono.monotone ((Fin.le_def.mpr (by simp)).trans (hsuccAbove_bounds i _).1)
          · simp only [Function.comp_apply, Fin.succAbove_zero]
            have hlt : (⟨0, by omega⟩ : Fin d).castSucc < i :=
              Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))
            rw [Fin.succAbove_of_castSucc_lt i _ hlt]
            exact hτ_mono Fin.castSucc_lt_succ
        exact (((hω_roots i).interlaces_iterate_derivative (hω_roots 0) hw hk1 hkd
          (hζ i) (hζ 0)).1 j).le
  -- Define Chebyshev intervals `[L j, R j]` for `j : Fin (m + 1)`
  let L : Fin (m + 1) → ℝ := fun j ↦
    if h : j = 0 then -1 else η ⟨j.val - 1, by have := Fin.val_ne_of_ne h; simp at this; omega⟩
  let R : Fin (m + 1) → ℝ := fun j ↦
    if h : j = Fin.last m then 1 else ξ ⟨j.val, by have := Fin.val_ne_of_ne h; simp at this; omega⟩
  have hL0 : L 0 = -1 := by simp [L]
  have hRm : R (Fin.last m) = 1 := by simp [R]
  have hLR : ∀ j : Fin (m + 1), L j < R j := fun j ↦ by
    by_cases h0 : j = 0
    · subst h0
      have hm0 : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [L, R, ↓reduceDIte, hm0]
      exact (hζ_Ioo (Fin.last d) _).1
    · by_cases hm1 : j = Fin.last m
      · subst hm1
        simp only [L, R, h0, ↓reduceDIte]
        exact (hζ_Ioo 0 _).2
      · simp only [L, R, h0, hm1, ↓reduceDIte]
        have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (by simpa using Fin.val_ne_of_ne h0)
        have hj_lt : j.val < m := by have := Fin.val_ne_of_ne hm1; simp at this; omega
        have hstep := hξ_lt_η.2 ⟨j.val - 1, by omega⟩
        have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = ⟨j.val, hj_lt⟩ := Fin.ext (by simp; omega)
        simpa [hfin] using hstep
  have hRL : ∀ j : Fin m, R j.castSucc < L j.succ := fun j ↦ by
    have hj1 : j.castSucc ≠ Fin.last m := Fin.ne_of_lt (by simp [Fin.lt_def])
    have hj2 : j.succ ≠ 0 := Fin.succ_ne_zero j
    simp only [L, R, hj1, hj2, ↓reduceDIte]
    exact hξ_lt_η.1 j
  -- Proposition 5.14: on `[L j, R j]`, `|p^{(k)}(t)| ≤ (-1)^(m - j) * T_d^{(k)}(t)`
  have hω_sign : ∀ (j : Fin (m + 1)) {t : ℝ}, t ∈ Set.Icc (L j) (R j) → ∀ i : Fin (d + 1),
      0 ≤ (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (ω i)).eval t := by
    intro j t ht i
    refine (hζ i).eval_sign_nonneg (fun l hl ↦ ?_) (fun l hl ↦ ?_)
    · have hj0 : j ≠ 0 :=
        Fin.ne_of_gt (show (0 : Fin (m + 1)) < j from Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))
      have hLj : L j = η ⟨j.val - 1, by omega⟩ := by simp [L, hj0]
      exact ((hζ_between i l).2.trans
        ((hζ 0).strictMono.monotone (Fin.le_def.mpr (by simp; omega)))).trans (hLj ▸ ht.1)
    · have hjm : j ≠ Fin.last m := Fin.ne_of_lt (Fin.lt_def.mpr (by simp; omega))
      have hRj : R j = ξ ⟨j.val, by omega⟩ := by simp [R, hjm]
      exact (ht.2.trans (hRj ▸ (hζ (Fin.last d)).strictMono.monotone
        (Fin.le_def.mpr (by omega)))).trans (hζ_between i l).1
  have hcheb_le : ∀ (j : Fin (m + 1)) {t : ℝ}, t ∈ Set.Icc (L j) (R j) →
      |(derivative^[k] p).eval t| ≤ (-1 : ℝ) ^ (m - j.val) *
        (derivative^[k] (Chebyshev.T ℝ d)).eval t := by
    intro j t ht
    rw [eval_iterate_derivative_eq_sum_chebNodeAsc k hp t,
      eval_iterate_derivative_eq_sum_chebNodeAsc k
        (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]) t, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hp_i : |p.eval (chebNodeAsc d i)| ≤ 1 := hM (d - i.val) (Nat.sub_le d i.val)
    have hω_abs : |(derivative^[k] (ω i)).eval t| =
        (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (ω i)).eval t := by
      calc |(derivative^[k] (ω i)).eval t|
          = |(-1 : ℝ) ^ (m - j.val) * (derivative^[k] (ω i)).eval t| := by
              rw [abs_mul, abs_neg_one_pow, one_mul]
        _ = (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (ω i)).eval t :=
            abs_of_nonneg (hω_sign j ht i)
    calc |p.eval (chebNodeAsc d i) * Lagrange.nodalWeight univ (chebNodeAsc d) i *
            (derivative^[k] (ω i)).eval t|
        = |p.eval (chebNodeAsc d i)| * |Lagrange.nodalWeight univ (chebNodeAsc d) i| *
            |(derivative^[k] (ω i)).eval t| := by simp only [abs_mul]
      _ ≤ 1 * |Lagrange.nodalWeight univ (chebNodeAsc d) i| *
            |(derivative^[k] (ω i)).eval t| := by gcongr
      _ = (-1 : ℝ) ^ (m - j.val) * ((Chebyshev.T ℝ d).eval (chebNodeAsc d i) *
            Lagrange.nodalWeight univ (chebNodeAsc d) i * (derivative^[k] (ω i)).eval t) := by
          rw [one_mul, abs_nodalWeight_chebNodeAsc, hω_abs]; ring
  -- Split on whether `x` lies in a Chebyshev interval or a Zolotarev interval
  rcases mem_Icc_partition_intervals hL0 hRm hx with ⟨j, hjx⟩ | ⟨j₀, hj₀x⟩
  · have h1 := hcheb_le j hjx
    have h2 : (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (Chebyshev.T ℝ d)).eval x ≤
        |(derivative^[k] (Chebyshev.T ℝ d)).eval x| := by
      calc (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (Chebyshev.T ℝ d)).eval x
          ≤ |(-1 : ℝ) ^ (m - j.val) * (derivative^[k] (Chebyshev.T ℝ d)).eval x| := le_abs_self _
        _ = |(derivative^[k] (Chebyshev.T ℝ d)).eval x| := by rw [abs_mul, abs_neg_one_pow, one_mul]
    exact (h1.trans h2).trans (Chebyshev.abs_iterate_derivative_T_real_le d k (abs_le.mpr hx))
  · -- Strict sign of `T_d^{(k)}` at `L j` and `R j`
    have hT_pos_of : ∀ (j : Fin (m + 1)) {t : ℝ} (i₀ : Fin (d + 1)),
        t ∈ Set.Icc (L j) (R j) →
        0 < (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (ω i₀)).eval t →
        0 < (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (Chebyshev.T ℝ d)).eval t := by
      intro j t i₀ ht hstrict
      rw [eval_iterate_derivative_eq_sum_chebNodeAsc k
        (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]) t, Finset.mul_sum]
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, mem_univ _, ?_⟩
      · rw [mul_comm ((-1 : ℝ) ^ (m - j.val)), mul_assoc, mul_comm ((derivative^[k] (ω i)).eval _)]
        exact mul_nonneg (chebNodeAsc_weight_pos d i).le (hω_sign j ht i)
      · rw [mul_comm ((-1 : ℝ) ^ (m - j.val)), mul_assoc, mul_comm ((derivative^[k] (ω i₀)).eval _)]
        exact mul_pos (chebNodeAsc_weight_pos d i₀) hstrict
    have hTL_pos : ∀ j : Fin (m + 1),
        0 < (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (Chebyshev.T ℝ d)).eval (L j) := fun j ↦ by
      refine hT_pos_of j (Fin.last d) ⟨le_rfl, (hLR j).le⟩
        ((hζ (Fin.last d)).eval_sign_pos (fun l hl ↦ ?_) (fun l hl ↦ ?_))
      · have hj0 : j ≠ 0 := Fin.ne_of_gt
          (show (0 : Fin (m + 1)) < j from Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))
        simp only [L, hj0, ↓reduceDIte]
        exact (hξ_lt_η.1 l).trans_le ((hζ 0).strictMono.monotone (Fin.le_def.mpr (by simp; omega)))
      · by_cases hj0 : j = 0
        · simp only [L, hj0, ↓reduceDIte]; exact (hζ_Ioo (Fin.last d) l).1
        · simp only [L, hj0, ↓reduceDIte]
          have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (by simpa using Fin.val_ne_of_ne hj0)
          exact (hξ_lt_η.2 ⟨j.val - 1, by omega⟩).trans_le
            ((hζ (Fin.last d)).strictMono.monotone (Fin.le_def.mpr (by simp; omega)))
    have hTR_pos : ∀ j : Fin (m + 1),
        0 < (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (Chebyshev.T ℝ d)).eval (R j) := fun j ↦ by
      refine hT_pos_of j 0 ⟨(hLR j).le, le_rfl⟩
        ((hζ 0).eval_sign_pos (fun l hl ↦ ?_) (fun l hl ↦ ?_))
      · by_cases hjm : j = Fin.last m
        · simp only [R, hjm, ↓reduceDIte]; exact (hζ_Ioo 0 l).2
        · simp only [R, hjm, ↓reduceDIte]
          have hj_lt : j.val < m := by have := Fin.val_ne_of_ne hjm; simp at this; omega
          have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = ⟨j.val, hj_lt⟩ :=
            Fin.ext (by simp; omega)
          have hle_l : l ≤ ⟨j.val - 1, by omega⟩ := Fin.le_def.mpr (by simp; omega)
          exact ((hζ 0).strictMono.monotone hle_l).trans_lt
            (by simpa [hfin] using hξ_lt_η.2 ⟨j.val - 1, by omega⟩)
      · have hjm : j ≠ Fin.last m := Fin.ne_of_lt (Fin.lt_def.mpr (by simp; omega))
        simp only [R, hjm, ↓reduceDIte]
        exact ((hζ (Fin.last d)).strictMono.monotone (Fin.le_def.mpr (by omega))).trans_lt
          (hξ_lt_η.1 l)
    -- Shadrin's polynomial `r = k⁻¹ (X² - 1) T_d^{(k+1)} + X T_d^{(k)}`
    let r : ℝ[X] := C ((k : ℝ)⁻¹) * (X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ d) +
      X * derivative^[k] (Chebyshev.T ℝ d)
    obtain ⟨hr_from_ω0, hr_from_ωd⟩ := shadrin_poly_eq_nodal_deriv (d := d) hk1 hkd
    have hr_at_L : ∀ j : Fin (m + 1),
        r.eval (L j) = -(derivative^[k] (Chebyshev.T ℝ d)).eval (L j) := by
      intro j
      dsimp only [r]
      rw [hr_from_ω0, eval_sub, eval_mul, eval_mul, eval_C, eval_add, eval_X, eval_one]
      by_cases hj0 : j = 0
      · simp [L, hj0]
      · have h0 : (derivative^[k] (ω 0)).eval (L j) = 0 := by
          simp only [L, hj0, ↓reduceDIte]; exact (hζ 0).eval_eq_zero _
        dsimp only [ω, τ] at h0
        simp [h0]
    have hr_at_R : ∀ j : Fin (m + 1),
        r.eval (R j) = (derivative^[k] (Chebyshev.T ℝ d)).eval (R j) := by
      intro j
      dsimp only [r]
      rw [hr_from_ωd, eval_add, eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_one]
      by_cases hjm : j = Fin.last m
      · simp [R, hjm]
      · have h0 : (derivative^[k] (ω (Fin.last d))).eval (R j) = 0 := by
          simp only [R, hjm, ↓reduceDIte]; exact (hζ (Fin.last d)).eval_eq_zero _
        dsimp only [ω, τ] at h0
        simp [h0]
    have hr_deg : r.natDegree = m + 1 := natDegree_shadrin_poly hk1 hkd
    have hp_le_r : |(derivative^[k] p).eval x| ≤ |r.eval x| :=
      abs_eval_le_of_zolotarev_sign hr_deg
        ((natDegree_iterate_derivative p k).trans (by omega)) hLR hRL
        (fun j ↦ by simpa [hr_at_L j] using hTL_pos j)
        (fun j ↦ by simpa [hr_at_R j] using hTR_pos j)
        (fun j ↦ by simpa [hr_at_L j] using hcheb_le j ⟨le_rfl, (hLR j).le⟩)
        (fun j ↦ by simpa [hr_at_R j] using hcheb_le j ⟨(hLR j).le, le_rfl⟩) hj₀x
    exact hp_le_r.trans (by simpa [r] using abs_eval_shadrin_majorant_le d hk1 hx)

/-! ### Main theorems -/

/-- **The Markov–Duffin–Schaeffer inequality** ([Shadrin2004], Section 5.3, Theorem 5.18; see also
[DuffinSchaeffer1941]): if a real polynomial `p` of degree at most `d` satisfies
`|p(cos (i * π / d))| ≤ M` at the `d + 1` Chebyshev extrema `i = 0, …, d`, then for every `1 ≤ k`
and every `x ∈ [-1, 1]`, `|p^{(k)}(x)| ≤ T_d^{(k)}(1) * M`.

This formalizes the uniform real-interval bound on `[-1, 1]` (Theorem 5.18 of [Shadrin2004] also
records the intermediate pointwise majorant proved internally above, and Section 5.1, Theorem 5.3
notes the complex-strip extension of [DuffinSchaeffer1941]). The hypothesis `1 ≤ k` is necessary:
for `k = 0`, bounding `p` at the Chebyshev extrema alone does not bound `|p|` across `[-1, 1]`. -/
theorem abs_eval_iterate_derivative_le_of_forall_node {d k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) {M : ℝ} (hM : ∀ i ≤ d, |p.eval (Chebyshev.node d i)| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[k] p).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 * M := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le d))
  by_cases hdk : d < k
  · have hp0 : derivative^[k] p = 0 := iterate_derivative_eq_zero (hp.trans_lt hdk)
    have hT0 : derivative^[k] (Chebyshev.T ℝ d) = 0 :=
      iterate_derivative_eq_zero (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; exact hdk)
    simp [hp0, hT0]
  push Not at hdk
  rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
  · have hp0 : p = 0 := by
      by_contra hne
      have hcard : #(Finset.range (d + 1)) = d + 1 := Finset.card_range (d + 1)
      have hsub : ((Finset.range (d + 1)).image (Chebyshev.node d)).val ⊆ p.roots := by
        intro t ht
        obtain ⟨i, hi, rfl⟩ := mem_image.mp (by exact ht : t ∈ (Finset.range (d + 1)).image _)
        exact (mem_roots hne).mpr (abs_nonpos_iff.mp (hM i (Nat.lt_succ_iff.mp (mem_range.mp hi))))
      have hle := (Multiset.card_le_card
        ((Multiset.le_iff_subset ((Finset.range (d + 1)).image _).nodup).mpr hsub)).trans
        (Polynomial.card_roots' p)
      rw [Finset.card_val, card_image_of_injOn (Chebyshev.strictAntiOn_node d).injOn, hcard] at hle
      omega
    simp [hp0]
  have hscale : |(derivative^[k] (C M⁻¹ * p)).eval x| ≤
      (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
    have hdeg' : (C M⁻¹ * p).natDegree ≤ d := (natDegree_C_mul_le _ _).trans hp
    have hM' : ∀ i ≤ d, |(C M⁻¹ * p).eval (Chebyshev.node d i)| ≤ 1 := fun i hi ↦ by
      rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hM_pos), inv_mul_le_iff₀ hM_pos,
        mul_one]
      exact hM i hi
    rcases lt_or_eq_of_le hdk with hlt | hkeq
    · exact abs_eval_iterate_derivative_le_of_forall_node_one hk hlt hdeg' hM' hx
    · subst hkeq
      exact abs_eval_iterate_derivative_self_of_forall_node_one hdeg' hM' x
  rw [iterate_derivative_C_mul, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hM_pos),
    inv_mul_le_iff₀ hM_pos, mul_comm] at hscale
  exact hscale

/-- **V. A. Markov's inequality for higher derivatives** ([Shadrin2004], Section 1.1, (1.1); see
also [BorweinErdelyi1995], Section 5.2): a real polynomial `p` of degree at most `d` with
`|p| ≤ M` on `[-1, 1]` satisfies `|p^{(k)}(x)| ≤ T_d^{(k)}(1) * M` on `[-1, 1]` for every
`k : ℕ`. -/
theorem abs_eval_iterate_derivative_le {d k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {M : ℝ}
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[k] p).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 * M := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [Chebyshev.T_eval_one] using hM x hx
  · exact abs_eval_iterate_derivative_le_of_forall_node hk hp
      (fun i _ ↦ hM _ Chebyshev.node_mem_Icc) hx

end Polynomial
