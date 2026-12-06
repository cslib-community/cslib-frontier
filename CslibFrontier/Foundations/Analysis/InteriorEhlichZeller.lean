/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Interior Ehlich–Zeller bound at linear grid density

The classical Ehlich–Zeller inequality (`Polynomial.sub_mul_abs_eval_le_of_forall_nat`) bounds a
real polynomial `p` of degree at most `d` on the entire interval `[0, N]` from its values at the
integers `0, …, N`, provided the grid has quadratic density `N > d²` [EhlichZeller1964],
[CoppersmithRivlin1992]. Near the endpoints this quadratic threshold is sharp, as Lagrange basis
polynomials can grow exponentially when `N = Θ(d)`.

In the **interior** `[N / 4, 3 N / 4]`, however, **linear** grid density `N ≥ 320 d` already
suffices to bound `|p(x)| ≤ 2 B` (`Polynomial.abs_eval_le_two_mul_of_forall_nat_interior`).
The proof combines three elementary ingredients:

1. **Quasi-equispaced Lagrange coarse bound** (`Polynomial.abs_eval_le_coarse_of_forall_nat`):
   interpolating `p` at the `d + 1` integer nodes `kⱼ = ⌊j N / d⌋` yields the global bound
   `|p(x)| ≤ (d + 1) (5 / 2)^d B` on `[0, N]` whenever `10 d ≤ N`.
2. **Quadratic damping**: after rescaling `[0, N]` to `[-1, 1]`, multiplying by
   `W(t) = (1 - (4 / 9)(t - t₀)²)^(26 d)` preserves the value at `t₀ ∈ [-1 / 2, 1 / 2]`, stays
   in `[0, 1]` on `[-1, 1]`, and suppresses `|P(t) W(t)| ≤ B` on `|t| ≥ 7 / 8`.
3. **Bernstein's inequality** (`Polynomial.sqrt_mul_abs_eval_derivative_le`): if the maximum of
   `|P W|` on `[-1, 1]` is attained at `|t*| < 7 / 8`, then the segment to the nearest grid point
   lies in `[-15 / 16, 15 / 16]`, where `√(1 - t²) > 1 / 3`, so Bernstein's inequality and the
   mean value theorem force `M ≤ B + (159 d / N) M ≤ B + M / 2`.

## Main results

* `Polynomial.abs_eval_le_coarse_of_forall_nat`: coarse global bound `(d + 1) (5 / 2)^d B` on
  `[0, N]` for `10 d ≤ N`.
* `Polynomial.abs_eval_le_two_mul_of_forall_nat_interior`: interior bound `|p(x)| ≤ 2 B` on
  `[N / 4, 3 N / 4]` for `320 d ≤ N`.

## References

* [H. Ehlich, K. Zeller, *Schwankung von Polynomen zwischen Gitterpunkten*][EhlichZeller1964].
* [D. Coppersmith, T. J. Rivlin, *The growth of polynomials bounded at equally spaced
  points*][CoppersmithRivlin1992].
-/

public section

namespace Polynomial

open Finset

/-! ### Elementary product bounds for quasi-equispaced Lagrange interpolation -/

private theorem prod_Ico_sub_eq_factorial (m d : ℕ) :
    ∏ i ∈ Ico (m + 1) (d + 1), (i - m) = (d - m).factorial := by
  have hbij : ∏ i ∈ Ico (m + 1) (d + 1), (i - m) = ∏ k ∈ range (d - m), (k + 1) := by
    refine Finset.prod_bij (fun i _ => i - (m + 1))
      (fun i hi => mem_range.2 (by have := mem_Ico.1 hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h => by
        have := mem_Ico.1 hi₁
        have := mem_Ico.1 hi₂
        omega)
      (fun k hk => ⟨k + m + 1, mem_Ico.2 (by have := mem_range.1 hk; omega), by omega⟩)
      (fun i hi => by have := mem_Ico.1 hi; omega)
  rw [hbij, Finset.prod_range_add_one_eq_factorial]

private theorem prod_range_sub_eq_prod_add (m c : ℕ) :
    ∏ i ∈ range m, (m + c - i) = ∏ k ∈ range m, (k + c + 1) := by
  refine Finset.prod_bij (fun i _ => m - 1 - i)
    (fun i hi => mem_range.2 (by have := mem_range.1 hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h => by
      have := mem_range.1 hi₁
      have := mem_range.1 hi₂
      omega)
    (fun k hk => ⟨m - 1 - k, mem_range.2 (by have := mem_range.1 hk; omega), by
      have := mem_range.1 hk
      omega⟩)
    (fun i hi => by have := mem_range.1 hi; omega)

private theorem prod_abs_sub_cast_eq_factorial (d j : ℕ) (hj : j ≤ d) :
    ((j.factorial * (d - j).factorial : ℕ) : ℝ) =
      ∏ i ∈ (range (d + 1)).erase j, |(j : ℝ) - (i : ℝ)| := by
  have hsplit : (range (d + 1)).erase j = range j ∪ Ico (j + 1) (d + 1) := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range j) (Ico (j + 1) (d + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [mem_range, mem_Ico] at hi₁ hi₂
    omega
  rw [hsplit, prod_union hdisj]
  have hL : ∏ i ∈ range j, |(j : ℝ) - (i : ℝ)| = (j.factorial : ℝ) := by
    have h1 : ∏ i ∈ range j, |(j : ℝ) - (i : ℝ)| = ∏ i ∈ range j, ((j - i : ℕ) : ℝ) := by
      refine prod_congr rfl fun i hi => ?_
      have hij : i < j := mem_range.1 hi
      rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hij.le)), Nat.cast_sub hij.le]
    rw [h1, ← Nat.cast_prod]
    congr 1
    simpa using (prod_range_sub_eq_prod_add j 0).trans (by
      simp [Finset.prod_range_add_one_eq_factorial])
  have hR : ∏ i ∈ Ico (j + 1) (d + 1), |(j : ℝ) - (i : ℝ)| = ((d - j).factorial : ℝ) := by
    have h1 : ∏ i ∈ Ico (j + 1) (d + 1), |(j : ℝ) - (i : ℝ)| =
        ∏ i ∈ Ico (j + 1) (d + 1), ((i - j : ℕ) : ℝ) := by
      refine prod_congr rfl fun i hi => ?_
      have hij : j < i := (mem_Ico.1 hi).1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hij.le)),
        Nat.cast_sub hij.le]
    rw [h1, ← Nat.cast_prod, prod_Ico_sub_eq_factorial]
  rw [hL, hR, Nat.cast_mul]

private def piecewiseDist (m i : ℕ) : ℝ :=
  if i < m then ((m + 1 - i : ℕ) : ℝ) else if m < i then ((i - m : ℕ) : ℝ) else 1

private theorem one_le_piecewiseDist (m i : ℕ) : 1 ≤ piecewiseDist m i := by
  unfold piecewiseDist
  split_ifs with hlt hgt
  · exact_mod_cast (by omega : 1 ≤ m + 1 - i)
  · exact_mod_cast (by omega : 1 ≤ i - m)
  · exact le_rfl

private theorem abs_sub_add_inv_le_piecewiseDist {u a : ℝ} {m : ℕ}
    (hm_le : (m : ℝ) ≤ u) (hu_lt : u < (m : ℝ) + 1) (ha : 0 < a) (i : ℕ) :
    |u - (i : ℝ)| + a⁻¹ ≤ (1 + a⁻¹) * piecewiseDist m i := by
  unfold piecewiseDist
  split_ifs with hlt hgt
  · have hge : (1 : ℝ) ≤ ((m + 1 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1 - i)
    have habs : |u - (i : ℝ)| ≤ ((m + 1 - i : ℕ) : ℝ) := by
      rw [abs_of_nonneg (by cast_linarith), Nat.cast_sub (by omega : i ≤ m + 1)]
      cast_linarith
    nlinarith [inv_pos.2 ha]
  · have hge : (1 : ℝ) ≤ ((i - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - m)
    have habs : |u - (i : ℝ)| ≤ ((i - m : ℕ) : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by cast_linarith), Nat.cast_sub hgt.le]
      cast_linarith
    nlinarith [inv_pos.2 ha]
  · have him : i = m := by omega
    rw [him]
    have habs : |u - (m : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith

private theorem prod_piecewiseDist_range_eq {d m : ℕ} (hm : m ≤ d) :
    ∏ i ∈ range (d + 1), piecewiseDist m i = (((m + 1).factorial * (d - m).factorial : ℕ) : ℝ) := by
  have hsplit : range (d + 1) = range m ∪ ({m} ∪ Ico (m + 1) (d + 1)) := by
    ext i
    simp only [mem_range, mem_union, mem_singleton, mem_Ico]
    omega
  have hd1 : Disjoint (range m) ({m} ∪ Ico (m + 1) (d + 1)) :=
    Finset.disjoint_left.2 fun i hi₁ hi₂ => by
      simp only [mem_range, mem_union, mem_singleton, mem_Ico] at hi₁ hi₂
      omega
  have hd2 : Disjoint ({m} : Finset ℕ) (Ico (m + 1) (d + 1)) :=
    Finset.disjoint_left.2 fun i hi₁ hi₂ => by
      simp only [mem_singleton, mem_Ico] at hi₁ hi₂
      omega
  rw [hsplit, prod_union hd1, prod_union hd2, prod_singleton]
  have hmid : piecewiseDist m m = 1 := by simp [piecewiseDist]
  rw [hmid, one_mul]
  have hL : ∏ i ∈ range m, piecewiseDist m i = ((m + 1).factorial : ℝ) := by
    have heq : ∏ i ∈ range m, piecewiseDist m i = ∏ i ∈ range m, ((m + 1 - i : ℕ) : ℝ) :=
      prod_congr rfl fun i hi => by simp [piecewiseDist, mem_range.1 hi]
    rw [heq, ← Nat.cast_prod]
    congr 1
    rw [prod_range_sub_eq_prod_add m 1]
    clear heq hsplit hd1 hd2 hmid hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
      ring
  have hR : ∏ i ∈ Ico (m + 1) (d + 1), piecewiseDist m i = ((d - m).factorial : ℝ) := by
    have heq : ∏ i ∈ Ico (m + 1) (d + 1), piecewiseDist m i =
        ∏ i ∈ Ico (m + 1) (d + 1), ((i - m : ℕ) : ℝ) := by
      refine prod_congr rfl fun i hi => ?_
      have hmi : m < i := (mem_Ico.1 hi).1
      have hnot : ¬ i < m := by omega
      simp [piecewiseDist, hnot, hmi]
    rw [heq, ← Nat.cast_prod, prod_Ico_sub_eq_factorial]
  rw [hL, hR, Nat.cast_mul]

private theorem prod_abs_sub_add_inv_le_factorial {d j : ℕ} (hj : j ≤ d) {u a : ℝ}
    (hu₀ : 0 ≤ u) (hud : u ≤ d) (ha : 0 < a) :
    ∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹) ≤
      (1 + a⁻¹) ^ d * ((d + 1).factorial : ℝ) := by
  set m := ⌊u⌋₊
  have hm_le_d : m ≤ d := Nat.floor_le_of_le hud
  have hprod_le : ∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹) ≤
      (1 + a⁻¹) ^ d * ∏ i ∈ (range (d + 1)).erase j, piecewiseDist m i := by
    have hcard : ((range (d + 1)).erase j).card = d := by
      rw [card_erase_of_mem (mem_range.2 (by omega)), card_range, Nat.add_sub_cancel]
    calc ∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹)
        ≤ ∏ i ∈ (range (d + 1)).erase j, ((1 + a⁻¹) * piecewiseDist m i) := by
          gcongr with i
          exact abs_sub_add_inv_le_piecewiseDist (Nat.floor_le hu₀) (Nat.lt_floor_add_one u) ha i
      _ = (1 + a⁻¹) ^ d * ∏ i ∈ (range (d + 1)).erase j, piecewiseDist m i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hsub : ∏ i ∈ (range (d + 1)).erase j, piecewiseDist m i ≤
      ∏ i ∈ range (d + 1), piecewiseDist m i := by
    have hmul := Finset.mul_prod_erase (range (d + 1)) (piecewiseDist m)
      (a := j) (mem_range.2 (by omega))
    have hj1 := one_le_piecewiseDist m j
    have hnn : 0 ≤ ∏ i ∈ (range (d + 1)).erase j, piecewiseDist m i :=
      Finset.prod_nonneg fun i _ => by linarith [one_le_piecewiseDist m i]
    nlinarith
  have hchoose : (((m + 1).factorial * (d - m).factorial : ℕ) : ℝ) ≤ ((d + 1).factorial : ℝ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ d + 1 by omega)
    have hpos : 1 ≤ (d + 1).choose (m + 1) := Nat.choose_pos (by omega)
    have heq : d + 1 - (m + 1) = d - m := by omega
    rw [heq] at h1
    exact_mod_cast (by nlinarith : (m + 1).factorial * (d - m).factorial ≤ (d + 1).factorial)
  calc ∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹)
      ≤ (1 + a⁻¹) ^ d * ∏ i ∈ (range (d + 1)).erase j, piecewiseDist m i := hprod_le
    _ ≤ (1 + a⁻¹) ^ d * (((m + 1).factorial * (d - m).factorial : ℕ) : ℝ) := by
        gcongr
        rwa [← prod_piecewiseDist_range_eq hm_le_d]
    _ ≤ (1 + a⁻¹) ^ d * ((d + 1).factorial : ℝ) := by gcongr

/-! ### Coarse global bound via quasi-equispaced Lagrange interpolation -/

private theorem quasiEquispaced_node_bounds {d N : ℕ} (hd : 0 < d) (i : ℕ) :
    (i : ℝ) * ((N : ℝ) / (d : ℝ)) - 1 < ((i * N / d : ℕ) : ℝ) ∧
      ((i * N / d : ℕ) : ℝ) ≤ (i : ℝ) * ((N : ℝ) / (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := by positivity
  have hq : ((i * N / d : ℕ) : ℝ) ≤ (i * N : ℝ) / d := by
    rw [le_div_iff₀ hdR]
    exact_mod_cast Nat.div_mul_le_self (i * N) d
  have hlt : (i * N : ℝ) / d < ((i * N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]
    have hnat := Nat.lt_mul_div_succ (i * N) hd
    cast_linarith
  have heq : (i : ℝ) * ((N : ℝ) / (d : ℝ)) = (i * N : ℝ) / d := by ring
  constructor <;> linarith

private theorem one_le_abs_natCast_sub {i j : ℕ} (hne : i ≠ j) :
    (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_nonneg (by cast_linarith)]
    cast_linarith
  · rw [abs_sub_comm, abs_of_nonneg (by cast_linarith)]
    cast_linarith

private theorem quasiEquispaced_step_bounds {d N : ℕ} (hd : 0 < d) (hN : 10 * d ≤ N) :
    let a : ℝ := (N : ℝ) / (d : ℝ)
    (10 : ℝ) ≤ a ∧ 0 < a ∧ 0 < 1 - a⁻¹ := by
  intro a
  have ha10 : (10 : ℝ) ≤ a := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < d)]
    cast_linarith
  have ha0 : 0 < a := by linarith
  have h1sub : 0 < 1 - a⁻¹ := by
    have : a⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by positivity) ha10
    linarith
  exact ⟨ha10, ha0, h1sub⟩

private theorem quasiEquispaced_injOn {d N : ℕ} (hd : 0 < d) (hN : 10 * d ≤ N) :
    Set.InjOn (fun i : ℕ => ((i * N / d : ℕ) : ℝ)) (range (d + 1)) := by
  set a : ℝ := (N : ℝ) / (d : ℝ)
  obtain ⟨ha10, ha0, _⟩ := quasiEquispaced_step_bounds hd hN
  intro i _ j _ hij
  by_contra hne
  have hdiff : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rw [abs_sub_comm]
    exact one_le_abs_natCast_sub hne
  have h1 := quasiEquispaced_node_bounds (N := N) hd i
  have h2 := quasiEquispaced_node_bounds (N := N) hd j
  have hbound : |(i : ℝ) * a - (j : ℝ) * a| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hmul : |(i : ℝ) * a - (j : ℝ) * a| = |(i : ℝ) - (j : ℝ)| * a := by
    rw [← sub_mul, abs_mul, abs_of_pos ha0]
  nlinarith

private theorem quasiEquispaced_factor_le {d N i j : ℕ} {x : ℝ} (hd : 0 < d) (hN : 10 * d ≤ N)
    (hij : i ≠ j) :
    let a : ℝ := (N : ℝ) / (d : ℝ)
    let nodes : ℕ → ℝ := fun k => ((k * N / d : ℕ) : ℝ)
    |(x - nodes i) / (nodes j - nodes i)| ≤
      (|x / a - (i : ℝ)| + a⁻¹) / ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|) := by
  intro a nodes
  obtain ⟨_, ha0, h1sub⟩ := quasiEquispaced_step_bounds hd hN
  have hge1 : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := one_le_abs_natCast_sub hij
  have hni := quasiEquispaced_node_bounds (N := N) hd i
  have hnj := quasiEquispaced_node_bounds (N := N) hd j
  have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
  have hnum : |x - nodes i| ≤ a * (|x / a - (i : ℝ)| + a⁻¹) := by
    have hsub : |x - nodes i| ≤ |x - (i : ℝ) * a| + 1 := by
      rw [abs_le]
      have := le_abs_self (x - (i : ℝ) * a)
      have := neg_le_abs (x - (i : ℝ) * a)
      dsimp only [nodes]
      constructor <;> linarith
    have hscale : |x - (i : ℝ) * a| = a * |x / a - (i : ℝ)| := by
      have h : x - (i : ℝ) * a = a * (x / a - (i : ℝ)) := by
        rw [mul_sub, mul_div_cancel₀ x ha0.ne', mul_comm a]
      rw [h, abs_mul, abs_of_pos ha0]
    nlinarith
  have hden : a * ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|) ≤ |nodes j - nodes i| := by
    have hsep : a * |(j : ℝ) - (i : ℝ)| - 1 ≤ |nodes j - nodes i| := by
      have h1 : |(j : ℝ) * a - (i : ℝ) * a| = a * |(j : ℝ) - (i : ℝ)| := by
        rw [← sub_mul, abs_mul, abs_of_pos ha0, mul_comm]
      rw [← h1]
      rcases le_or_gt ((j : ℝ) * a) ((i : ℝ) * a) with hle | hgt
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
        have : nodes i - nodes j ≤ |nodes j - nodes i| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        dsimp only [nodes] at this ⊢
        linarith
      · rw [abs_of_nonneg (sub_nonneg.2 hgt.le)]
        have : nodes j - nodes i ≤ |nodes j - nodes i| := le_abs_self _
        dsimp only [nodes] at this ⊢
        linarith
    nlinarith
  have hden_pos : 0 < a * ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|) := by positivity
  rw [abs_div]
  calc |x - nodes i| / |nodes j - nodes i|
      ≤ (a * (|x / a - (i : ℝ)| + a⁻¹)) / (a * ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = (|x / a - (i : ℝ)| + a⁻¹) / ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|) :=
        mul_div_mul_left _ _ ha0.ne'

private theorem quasiEquispaced_basis_bound {d N j : ℕ} {x : ℝ} (hd : 0 < d) (hN : 10 * d ≤ N)
    (hx : x ∈ Set.Icc (0 : ℝ) N) (hj : j ∈ range (d + 1)) :
    let a : ℝ := (N : ℝ) / (d : ℝ)
    let nodes : ℕ → ℝ := fun k => ((k * N / d : ℕ) : ℝ)
    |(Lagrange.basis (range (d + 1)) nodes j).eval x| ≤
      ((1 + a⁻¹) / (1 - a⁻¹)) ^ d * (d + 1 : ℝ) * ((d.choose j : ℕ) : ℝ) := by
  intro a nodes
  have hjd : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
  obtain ⟨_, ha0, h1sub⟩ := quasiEquispaced_step_bounds hd hN
  have hu₀ : 0 ≤ x / a := div_nonneg hx.1 ha0.le
  have hud : x / a ≤ d := by
    rw [div_le_iff₀ ha0]
    have hda : (d : ℝ) * a = (N : ℝ) := mul_div_cancel₀ _ (by positivity)
    linarith [hx.2]
  rw [Lagrange.eval_basis, abs_prod]
  have hquot : ∏ i ∈ (range (d + 1)).erase j, |(x - nodes i) / (nodes j - nodes i)| ≤
      ∏ i ∈ (range (d + 1)).erase j,
        ((|x / a - (i : ℝ)| + a⁻¹) / ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|)) := by
    gcongr with i hi
    exact quasiEquispaced_factor_le hd hN (mem_erase.1 hi).1
  have hcard : ((range (d + 1)).erase j).card = d := by
    rw [card_erase_of_mem (mem_range.2 (by omega)), card_range, Nat.add_sub_cancel]
  have hprod_div : ∏ i ∈ (range (d + 1)).erase j,
        ((|x / a - (i : ℝ)| + a⁻¹) / ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|)) =
      (∏ i ∈ (range (d + 1)).erase j, (|x / a - (i : ℝ)| + a⁻¹)) /
        ((1 - a⁻¹) ^ d * ((j.factorial * (d - j).factorial : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, hcard,
      prod_abs_sub_cast_eq_factorial d j hjd]
  have hfac_pos : (0 : ℝ) < ((j.factorial * (d - j).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (d - j))
  have hchoose_eq : ((d + 1).factorial : ℝ) / ((j.factorial * (d - j).factorial : ℕ) : ℝ) =
      (d + 1 : ℝ) * ((d.choose j : ℕ) : ℝ) := by
    rw [div_eq_iff hfac_pos.ne']
    have hnat : d.choose j * (j.factorial * (d - j).factorial) = d.factorial := by
      linarith [Nat.choose_mul_factorial_mul_factorial hjd]
    rw [Nat.factorial_succ, ← hnat]
    push_cast
    ring
  calc ∏ i ∈ (range (d + 1)).erase j, |(x - nodes i) / (nodes j - nodes i)|
      ≤ (∏ i ∈ (range (d + 1)).erase j, (|x / a - (i : ℝ)| + a⁻¹)) /
          ((1 - a⁻¹) ^ d * ((j.factorial * (d - j).factorial : ℕ) : ℝ)) := by
        rwa [← hprod_div]
    _ ≤ ((1 + a⁻¹) ^ d * ((d + 1).factorial : ℝ)) /
          ((1 - a⁻¹) ^ d * ((j.factorial * (d - j).factorial : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (prod_abs_sub_add_inv_le_factorial hjd hu₀ hud ha0)
          (by positivity)
    _ = ((1 + a⁻¹) / (1 - a⁻¹)) ^ d *
          (((d + 1).factorial : ℝ) / ((j.factorial * (d - j).factorial : ℕ) : ℝ)) := by
        rw [div_pow, mul_div_mul_comm]
    _ = ((1 + a⁻¹) / (1 - a⁻¹)) ^ d * (d + 1 : ℝ) * ((d.choose j : ℕ) : ℝ) := by
        rw [hchoose_eq, mul_assoc]

/-- **Coarse global bound on `[0, N]`**: a real polynomial `p` of degree at most `d` bounded by
`B` at the integers `0, …, N` with `10 d ≤ N` satisfies `|p(x)| ≤ (d + 1) (5 / 2)^d B` on the
entire interval `[0, N]`. -/
theorem abs_eval_le_coarse_of_forall_nat {d N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hN : 10 * d ≤ N) {B : ℝ} (hB : ∀ k : ℕ, k ≤ N → |p.eval (k : ℝ)| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) N) :
    |p.eval x| ≤ (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hconst : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hp)
    have h0 := hB 0 (Nat.zero_le N)
    rw [hconst] at h0 ⊢
    simpa using h0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  set a : ℝ := (N : ℝ) / (d : ℝ)
  obtain ⟨ha10, _, h1sub⟩ := quasiEquispaced_step_bounds hd hN
  set nodes : ℕ → ℝ := fun i => ((i * N / d : ℕ) : ℝ)
  have hnode_le : ∀ i ≤ d, i * N / d ≤ N := fun i hi =>
    (Nat.div_le_iff_le_mul_add_pred hd).2 (by nlinarith [Nat.mul_le_mul_right N hi])
  have hdeg : p.degree < #(range (d + 1)) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le hp))
  rw [Lagrange.eval_eq_sum_eval_basis_mul_eval (quasiEquispaced_injOn hd hN) hdeg x]
  have htri : |∑ j ∈ range (d + 1), (Lagrange.basis (range (d + 1)) nodes j).eval x *
      p.eval (nodes j)| ≤
      ∑ j ∈ range (d + 1), |(Lagrange.basis (range (d + 1)) nodes j).eval x| * B := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _ (hnode_le j (Nat.lt_succ_iff.1 (mem_range.1 hj))))
      (abs_nonneg _)
  have hsum_choose : ∑ j ∈ range (d + 1), ((d.choose j : ℕ) : ℝ) = (2 : ℝ) ^ d := by
    exact_mod_cast Nat.sum_range_choose d
  have hratio : 2 * ((1 + a⁻¹) / (1 - a⁻¹)) ≤ (5 / 2 : ℝ) := by
    have ha_inv : a⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by positivity) ha10
    have hdiv : (1 + a⁻¹) / (1 - a⁻¹) ≤ (5 / 4 : ℝ) := by
      rw [div_le_iff₀ h1sub]
      linarith
    linarith
  calc |∑ j ∈ range (d + 1), (Lagrange.basis (range (d + 1)) nodes j).eval x *
          p.eval (nodes j)|
      ≤ ∑ j ∈ range (d + 1), |(Lagrange.basis (range (d + 1)) nodes j).eval x| * B := htri
    _ ≤ ∑ j ∈ range (d + 1),
          (((1 + a⁻¹) / (1 - a⁻¹)) ^ d * (d + 1 : ℝ) * ((d.choose j : ℕ) : ℝ)) * B :=
        sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (quasiEquispaced_basis_bound hd hN hx hj) hB0
    _ = (d + 1 : ℝ) * (((1 + a⁻¹) / (1 - a⁻¹)) ^ d *
          (∑ j ∈ range (d + 1), ((d.choose j : ℕ) : ℝ))) * B := by
        rw [← sum_mul, ← mul_sum]
        ring_nf
    _ = (d + 1 : ℝ) * (2 * ((1 + a⁻¹) / (1 - a⁻¹))) ^ d * B := by
        rw [hsum_choose, mul_pow, mul_comm (2 ^ d)]
    _ ≤ (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * B := by
        gcongr

/-! ### Damping inequality and Interior Ehlich–Zeller bound -/

private theorem damping_factor_le_one {d : ℕ} (hd : 0 < d) :
    (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d) ≤ 1 := by
  have hstep : (5 / 2 : ℝ) * (15 / 16 : ℝ) ^ 26 ≤ 1 / 2 := by norm_num
  have hpow : (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d) ≤ (1 / 2 : ℝ) ^ d := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hstep d
  have hd1 : (d + 1 : ℝ) ≤ (2 : ℝ) ^ d := by
    clear hstep hpow
    induction d with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have := ih hk
        push_cast at this ⊢
        rw [pow_succ]
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  calc (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d)
      = (d + 1 : ℝ) * ((5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d)) := by ring
    _ ≤ (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d :=
        mul_le_mul hd1 hpow (by positivity) (by positivity)
    _ = 1 := by
        rw [← mul_pow]
        norm_num

private theorem dampingPoly_bounds (d : ℕ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    let W : ℝ[X] := (1 - C (4 / 9 : ℝ) * (X - C t₀) ^ 2) ^ (26 * d)
    W.natDegree ≤ 52 * d ∧ W.eval t₀ = 1 ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ W.eval t ∧ W.eval t ≤ 1) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, 7 / 8 ≤ |t| → W.eval t ≤ (15 / 16 : ℝ) ^ (26 * d)) := by
  intro W
  have hbase_deg : (1 - C (4 / 9 : ℝ) * (X - C t₀) ^ 2 : ℝ[X]).natDegree ≤ 2 := by
    have h1 : (X - C t₀ : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have h2 : ((X - C t₀ : ℝ[X]) ^ 2).natDegree ≤ 2 := natDegree_pow_le.trans (by omega)
    have h3 : (C (4 / 9 : ℝ) * (X - C t₀) ^ 2).natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans h2
    exact (natDegree_sub_le _ _).trans (by simp [h3])
  have hW_eval (t : ℝ) : W.eval t = (1 - (4 / 9 : ℝ) * (t - t₀) ^ 2) ^ (26 * d) := by simp [W]
  have hbase0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ 1 - (4 / 9 : ℝ) * (t - t₀) ^ 2 := fun t ht => by
    have hdiff : |t - t₀| ≤ 3 / 2 := abs_le.2 ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
    have hsq : (t - t₀) ^ 2 ≤ 9 / 4 := by nlinarith [abs_le.1 hdiff]
    nlinarith
  refine ⟨natDegree_pow_le.trans (by nlinarith [hbase_deg]), by simp [hW_eval],
    fun t ht => by
      rw [hW_eval]
      exact ⟨pow_nonneg (hbase0 t ht) _,
        pow_le_one₀ (hbase0 t ht) (by nlinarith [sq_nonneg (t - t₀)])⟩,
    fun t ht htail => ?_⟩
  have hdiff : 3 / 8 ≤ |t - t₀| := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at htail
      exact (by linarith [ht₀.2] : 3 / 8 ≤ t - t₀).trans (le_abs_self _)
    · rw [abs_of_neg h0] at htail
      rw [abs_sub_comm]
      exact (by linarith [ht₀.1] : 3 / 8 ≤ t₀ - t).trans (le_abs_self _)
  have hsq : 9 / 64 ≤ (t - t₀) ^ 2 := by
    rcases le_abs.1 hdiff with h | h <;> nlinarith
  rw [hW_eval]
  exact pow_le_pow_left₀ (hbase0 t ht) (by nlinarith) _

private theorem damped_deriv_bound_on_segment {d N : ℕ} {Q : ℝ[X]} (hd : 0 < d) (hN : 320 * d ≤ N)
    (hQ_deg : Q.natDegree ≤ 53 * d) {tk tstar : ℝ}
    (htk_Icc : tk ∈ Set.Icc (-1 : ℝ) 1) (htstar : tstar ∈ Set.Icc (-1 : ℝ) 1)
    (htail : |tstar| < 7 / 8) (hdist : |tstar - tk| ≤ 1 / (N : ℝ))
    (hmax : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ |Q.eval tstar|) :
    ∀ t ∈ Set.Icc (min tk tstar) (max tk tstar),
      ‖(derivative Q).eval t‖ ≤ 159 * (d : ℝ) * |Q.eval tstar| := fun t ht => by
  rw [Real.norm_eq_abs]
  have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_min htk_Icc.1 htstar.1).trans ht.1, ht.2.trans (max_le htk_Icc.2 htstar.2)⟩
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast (by omega : 16 ≤ N)
  have htk_abs : |tk| ≤ 15 / 16 := by
    have : |tk - tstar| ≤ 1 / 16 := by
      rw [abs_sub_comm]
      exact hdist.trans (one_div_le_one_div_of_le (by norm_num) hN16)
    linarith [abs_sub_abs_le_abs_sub tk tstar]
  have ht_abs : |t| ≤ 15 / 16 := by
    rw [abs_le]
    have h1 := abs_le.1 htk_abs
    have h2 := abs_le.1 htail.le
    exact ⟨(le_min h1.1 (by linarith [h2.1])).trans ht.1,
      ht.2.trans (max_le h1.2 (by linarith [h2.2]))⟩
  have hsqrt : (1 / 3 : ℝ) ≤ √(1 - t ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    refine Real.sqrt_le_sqrt ?_
    have hsq : t ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by nlinarith [abs_le.1 ht_abs]
    linarith
  have hbern := sqrt_mul_abs_eval_derivative_le hQ_deg hmax ht_Icc
  cast_nlinarith [abs_nonneg ((derivative Q).eval t)]

private theorem damped_interior_max_le_two_mul {d N : ℕ} {Q : ℝ[X]} (hd : 0 < d) (hN : 320 * d ≤ N)
    (hQ_deg : Q.natDegree ≤ 53 * d) {B tstar : ℝ} (htstar : tstar ∈ Set.Icc (-1 : ℝ) 1)
    (htail : |tstar| < 7 / 8)
    (hgrid : ∀ k : ℕ, k ≤ N → |Q.eval ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ))| ≤ B)
    (hmax : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ |Q.eval tstar|) :
    |Q.eval tstar| ≤ 2 * B := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set M : ℝ := |Q.eval tstar|
  set xstar : ℝ := (N : ℝ) / 2 * (tstar + 1)
  have hxstar : xstar ∈ Set.Icc (0 : ℝ) N := by
    dsimp only [xstar]
    exact ⟨by nlinarith [htstar.1], by nlinarith [htstar.2]⟩
  set k : ℕ := ⌊xstar + 1 / 2⌋₊
  have hk_le : (k : ℝ) ≤ xstar + 1 / 2 := Nat.floor_le (by linarith [hxstar.1])
  have hk_gt : xstar + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkN : k ≤ N :=
    Nat.lt_succ_iff.1 (by exact_mod_cast (by linarith [hxstar.2] : (k : ℝ) < N + 1))
  set tk : ℝ := (2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)
  have htk_Icc : tk ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hNpos).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
     (div_le_iff₀ hNpos).2 (by cast_linarith)⟩
  have hdist : |tstar - tk| ≤ 1 / (N : ℝ) := by
    have hdiff_eq : tstar - tk = 2 * (xstar - (k : ℝ)) / (N : ℝ) := by
      simp only [xstar, tk]
      field_simp
      ring
    rw [hdiff_eq, abs_div, abs_of_pos hNpos, div_le_div_iff_of_pos_right hNpos, abs_mul, abs_two]
    have : |xstar - (k : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hderiv := damped_deriv_bound_on_segment hd hN hQ_deg htk_Icc htstar htail hdist hmax
  have hmvt :=
    (convex_Icc (min tk tstar) (max tk tstar)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => Q.eval z) (fun z _ => (Q.hasDerivAt z).hasDerivWithinAt) hderiv
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [Real.norm_eq_abs] at hmvt
  have htri : M ≤ |Q.eval tk| + |Q.eval tstar - Q.eval tk| := by
    simpa [M] using abs_add_le (Q.eval tk) (Q.eval tstar - Q.eval tk)
  have hmul : 159 * (d : ℝ) * M * |tstar - tk| ≤ (159 * (d : ℝ) / (N : ℝ)) * M :=
    (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring)
  have hcoef : 159 * (d : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos]
    cast_linarith
  have hM0 : 0 ≤ M := abs_nonneg _
  nlinarith [hgrid k hkN]

private theorem damped_tail_eval_le {d N : ℕ} {p W : ℝ[X]} (hd : 0 < d) (hp : p.natDegree ≤ d)
    (hN : 320 * d ≤ N) {B tstar : ℝ} (hB : ∀ k : ℕ, k ≤ N → |p.eval (k : ℝ)| ≤ B)
    (htstar : tstar ∈ Set.Icc (-1 : ℝ) 1)
    (hW_le : |W.eval tstar| ≤ (15 / 16 : ℝ) ^ (26 * d)) :
    let L : ℝ[X] := C ((N : ℝ) / 2) * X + C ((N : ℝ) / 2)
    |(p.comp L * W).eval tstar| ≤ B := by
  intro L
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : L.eval tstar = (N : ℝ) / 2 * (tstar + 1) := by
    simp only [L, eval_add, eval_mul, eval_C, eval_X]
    ring
  have hP_tstar : |(p.comp L).eval tstar| ≤ (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * B := by
    rw [eval_comp, hL]
    exact abs_eval_le_coarse_of_forall_nat hp (by omega) hB
      ⟨by nlinarith [htstar.1], by nlinarith [htstar.2]⟩
  rw [eval_mul, abs_mul]
  calc |(p.comp L).eval tstar| * |W.eval tstar|
      ≤ ((d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * B) * (15 / 16 : ℝ) ^ (26 * d) :=
        mul_le_mul hP_tstar hW_le (abs_nonneg _) (by positivity)
    _ = ((d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d)) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right (damping_factor_le_one hd) hB0
    _ = B := one_mul B

/-- **Interior Ehlich–Zeller bound (linear grid density)**: a real polynomial `p` of degree at most
`d` bounded by `B` at the integers `0, …, N` with `320 d ≤ N` satisfies `|p(x)| ≤ 2 B` on the
interior interval `[N / 4, 3 N / 4]`. -/
theorem abs_eval_le_two_mul_of_forall_nat_interior {d N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hN : 320 * d ≤ N) {B : ℝ} (hB : ∀ k : ℕ, k ≤ N → |p.eval (k : ℝ)| ≤ B)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc ((N : ℝ) / 4) (3 * (N : ℝ) / 4)) :
    |p.eval x₀| ≤ 2 * B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hconst : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hp)
    have h0 := hB 0 (Nat.zero_le N)
    rw [hconst] at h0 ⊢
    simp only [eval_C] at h0 ⊢
    linarith [abs_nonneg (p.coeff 0)]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set L : ℝ[X] := C ((N : ℝ) / 2) * X + C ((N : ℝ) / 2)
  have hL_inv (y : ℝ) : L.eval ((2 * y - (N : ℝ)) / (N : ℝ)) = y := by
    simp only [L, eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  set P : ℝ[X] := p.comp L
  have hP_deg : P.natDegree ≤ d :=
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ natDegree_linear_le)).trans (by omega)
  set t₀ : ℝ := (2 * x₀ - (N : ℝ)) / (N : ℝ)
  have ht₀ : t₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨(le_div_iff₀ hNpos).2 (by linarith [hx₀.1]), (div_le_iff₀ hNpos).2 (by linarith [hx₀.2])⟩
  set W : ℝ[X] := (1 - C (4 / 9 : ℝ) * (X - C t₀) ^ 2) ^ (26 * d)
  obtain ⟨hW_deg, hW_t₀, hW_Icc, hW_tail⟩ := dampingPoly_bounds d ht₀
  change W.natDegree ≤ 52 * d at hW_deg
  set Q : ℝ[X] := P * W
  have hQ_deg : Q.natDegree ≤ 53 * d := natDegree_mul_le.trans (by omega)
  obtain ⟨tstar, htstar, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    (continuous_abs.comp Q.continuous).continuousOn
  have hM_bound : |Q.eval tstar| ≤ 2 * B := by
    by_cases htail : 7 / 8 ≤ |tstar|
    · have hW_le : |W.eval tstar| ≤ (15 / 16 : ℝ) ^ (26 * d) := by
        rw [abs_of_nonneg (hW_Icc tstar htstar).1]
        exact hW_tail tstar htstar htail
      linarith [damped_tail_eval_le hd hp hN hB htstar hW_le]
    · refine damped_interior_max_le_two_mul hd hN hQ_deg htstar (not_le.1 htail) ?_ hmax
      intro k hkN
      set tk : ℝ := (2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)
      have htk_Icc : tk ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨(le_div_iff₀ hNpos).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
         (div_le_iff₀ hNpos).2 (by cast_linarith)⟩
      rw [eval_mul, abs_mul, eval_comp, hL_inv (k : ℝ), abs_of_nonneg (hW_Icc tk htk_Icc).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hW_Icc tk htk_Icc).2).trans (hB k hkN)
  have hQt₀ : |p.eval x₀| = |Q.eval t₀| := by
    rw [eval_mul, hW_t₀, mul_one, eval_comp, hL_inv x₀]
  rw [hQt₀]
  exact (hmax ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩).trans hM_bound

end Polynomial
