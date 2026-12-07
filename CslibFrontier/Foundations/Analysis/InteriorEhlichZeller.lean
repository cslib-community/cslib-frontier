/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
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
      (fun i hi => mem_range.2 (by
        have := mem_Ico.1 hi
        omega))
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h₁ := mem_Ico.1 hi₁
        have h₂ := mem_Ico.1 hi₂
        omega)
      (fun k hk => ⟨k + m + 1, mem_Ico.2 (by
        have := mem_range.1 hk
        omega), by omega⟩)
      (fun i hi => by
        have := mem_Ico.1 hi
        omega)
  rw [hbij, Finset.prod_range_add_one_eq_factorial]

private theorem prod_range_sub_eq_prod_add (m c : ℕ) :
    ∏ i ∈ range m, (m + c - i) = ∏ k ∈ range m, (k + c + 1) := by
  refine Finset.prod_bij (fun i _ => m - 1 - i)
    (fun i hi => mem_range.2 (by
      have := mem_range.1 hi
      omega))
    (fun i₁ hi₁ i₂ hi₂ h => by
      have h₁ := mem_range.1 hi₁
      have h₂ := mem_range.1 hi₂
      omega)
    (fun k hk => ⟨m - 1 - k, mem_range.2 (by
      have := mem_range.1 hk
      omega), by
      have := mem_range.1 hk
      omega⟩)
    (fun i hi => by
      have := mem_range.1 hi
      omega)

private theorem one_le_abs_nat_sub {i j : ℕ} (h : i ≠ j) :
    (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
  have hne : (j : ℤ) - (i : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.symm)
  exact_mod_cast Int.one_le_abs hne

private theorem prod_abs_sub_cast_ge_factorial (d : ℕ) (j : ℕ) (hj : j ≤ d) :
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

/-- Piecewise distance majorant around `m = ⌊u⌋₊`: `m + 1 - i` below `m`, `i - m` above `m`,
and `1` at `m`. -/
private def stepFactor (m i : ℕ) : ℝ :=
  if i < m then ((m + 1 - i : ℕ) : ℝ)
  else if m < i then ((i - m : ℕ) : ℝ) else 1

private theorem one_le_stepFactor (m i : ℕ) : (1 : ℝ) ≤ stepFactor m i := by
  unfold stepFactor
  split_ifs with hlt hgt
  · exact_mod_cast (by omega : 1 ≤ m + 1 - i)
  · exact_mod_cast (by omega : 1 ≤ i - m)
  · exact le_rfl

private theorem abs_sub_add_inv_le_stepFactor {u a : ℝ} (hu₀ : 0 ≤ u) (ha : 0 < a) (i : ℕ) :
    |u - (i : ℝ)| + a⁻¹ ≤ (1 + a⁻¹) * stepFactor ⌊u⌋₊ i := by
  set m := ⌊u⌋₊
  have hm_le_u : (m : ℝ) ≤ u := Nat.floor_le hu₀
  have hu_lt_m1 : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  unfold stepFactor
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
    subst him
    have habs : |u - (m : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith

private theorem prod_stepFactor_eq_factorial {d m : ℕ} (hm : m ≤ d) :
    ∏ i ∈ range (d + 1), stepFactor m i = (((m + 1).factorial * (d - m).factorial : ℕ) : ℝ) := by
  have hsplit : range (d + 1) = range m ∪ ({m} ∪ Ico (m + 1) (d + 1)) := by
    ext i
    simp only [mem_range, mem_union, mem_singleton, mem_Ico]
    omega
  have hd1 : Disjoint (range m) ({m} ∪ Ico (m + 1) (d + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [mem_range, mem_union, mem_singleton, mem_Ico] at hi₁ hi₂
    omega
  have hd2 : Disjoint ({m} : Finset ℕ) (Ico (m + 1) (d + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [mem_singleton, mem_Ico] at hi₁ hi₂
    omega
  rw [hsplit, prod_union hd1, prod_union hd2, prod_singleton]
  have hmid : stepFactor m m = 1 := by simp [stepFactor]
  rw [hmid, one_mul]
  have hL : ∏ i ∈ range m, stepFactor m i = ((m + 1).factorial : ℝ) := by
    have heq : ∏ i ∈ range m, stepFactor m i = ∏ i ∈ range m, ((m + 1 - i : ℕ) : ℝ) :=
      prod_congr rfl fun i hi => by simp [stepFactor, mem_range.1 hi]
    rw [heq, ← Nat.cast_prod]
    congr 1
    rw [prod_range_sub_eq_prod_add m 1]
    clear heq hsplit hd1 hd2 hmid hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
      ring
  have hR : ∏ i ∈ Ico (m + 1) (d + 1), stepFactor m i = ((d - m).factorial : ℝ) := by
    have heq : ∏ i ∈ Ico (m + 1) (d + 1), stepFactor m i =
        ∏ i ∈ Ico (m + 1) (d + 1), ((i - m : ℕ) : ℝ) := by
      refine prod_congr rfl fun i hi => ?_
      have hmi : m < i := (mem_Ico.1 hi).1
      have hnot : ¬ i < m := by omega
      simp [stepFactor, hnot, hmi]
    rw [heq, ← Nat.cast_prod, prod_Ico_sub_eq_factorial]
  rw [hL, hR, Nat.cast_mul]

private theorem prod_abs_sub_add_inv_le_factorial {d j : ℕ} (hj : j ≤ d) {u a : ℝ}
    (hu₀ : 0 ≤ u) (hud : u ≤ d) (ha : 0 < a) :
    ∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹) ≤
      (1 + a⁻¹) ^ d * ((d + 1).factorial : ℝ) := by
  set m := ⌊u⌋₊
  have hm_le_d : m ≤ d := Nat.floor_le_of_le hud
  have hprod_le : ∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹) ≤
      (1 + a⁻¹) ^ d * ∏ i ∈ (range (d + 1)).erase j, stepFactor m i := by
    have hcard : ((range (d + 1)).erase j).card = d := by
      rw [card_erase_of_mem (mem_range.2 (by omega)), card_range, Nat.add_sub_cancel]
    calc ∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹)
        ≤ ∏ i ∈ (range (d + 1)).erase j, ((1 + a⁻¹) * stepFactor m i) := by
          gcongr with i hi
          exact abs_sub_add_inv_le_stepFactor hu₀ ha i
      _ = (1 + a⁻¹) ^ d * ∏ i ∈ (range (d + 1)).erase j, stepFactor m i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hsub : ∏ i ∈ (range (d + 1)).erase j, stepFactor m i ≤
      ∏ i ∈ range (d + 1), stepFactor m i := by
    have hmul := Finset.mul_prod_erase (range (d + 1)) (stepFactor m) (a := j)
      (mem_range.2 (by omega))
    have hnn : 0 ≤ ∏ i ∈ (range (d + 1)).erase j, stepFactor m i :=
      Finset.prod_nonneg fun i _ => by linarith [one_le_stepFactor m i]
    nlinarith [one_le_stepFactor m j]
  have hchoose : (m + 1).factorial * (d - m).factorial ≤ (d + 1).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ d + 1 by omega)
    have hpos : 1 ≤ (d + 1).choose (m + 1) := Nat.choose_pos (by omega)
    have heq : d + 1 - (m + 1) = d - m := by omega
    rw [heq] at h1
    nlinarith
  have hchooseR : (((m + 1).factorial * (d - m).factorial : ℕ) : ℝ) ≤ ((d + 1).factorial : ℝ) := by
    exact_mod_cast hchoose
  calc ∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹)
      ≤ (1 + a⁻¹) ^ d * ∏ i ∈ (range (d + 1)).erase j, stepFactor m i := hprod_le
    _ ≤ (1 + a⁻¹) ^ d * (((m + 1).factorial * (d - m).factorial : ℕ) : ℝ) := by
        rw [← prod_stepFactor_eq_factorial hm_le_d]
        gcongr
    _ ≤ (1 + a⁻¹) ^ d * ((d + 1).factorial : ℝ) := by gcongr

/-! ### Coarse global bound via quasi-equispaced Lagrange interpolation -/

private theorem quasiEquispaced_step_bounds {d N : ℕ} (hd : 0 < d) (hN : 10 * d ≤ N) :
    (10 : ℝ) ≤ (N : ℝ) / d ∧ 0 < (N : ℝ) / d ∧ 0 < 1 - ((N : ℝ) / d)⁻¹ := by
  have ha10 : (10 : ℝ) ≤ (N : ℝ) / d := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < d)]
    cast_linarith
  have ha_inv : ((N : ℝ) / d)⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by positivity) ha10
  exact ⟨ha10, by linarith, by linarith⟩

private theorem quasiEquispaced_node_bounds {d N : ℕ} (hd : 0 < d) (i : ℕ) :
    (i : ℝ) * ((N : ℝ) / d) - 1 < ((i * N / d : ℕ) : ℝ) ∧
      ((i * N / d : ℕ) : ℝ) ≤ (i : ℝ) * ((N : ℝ) / d) := by
  have hdR : (0 : ℝ) < d := by positivity
  have hq : ((i * N / d : ℕ) : ℝ) ≤ (i * N : ℝ) / d := by
    rw [le_div_iff₀ hdR]
    exact_mod_cast Nat.div_mul_le_self (i * N) d
  have hlt : (i * N : ℝ) / d < ((i * N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]
    have := Nat.lt_mul_div_succ (i * N) hd
    cast_linarith
  have heq : (i : ℝ) * ((N : ℝ) / d) = (i * N : ℝ) / d := by simp [mul_div_assoc]
  constructor <;> linarith

private theorem quasiEquispaced_nodes_injOn {d N : ℕ} (hd : 0 < d) (hN : 10 * d ≤ N) :
    Set.InjOn (fun i : ℕ => ((i * N / d : ℕ) : ℝ)) (range (d + 1)) := by
  set a : ℝ := (N : ℝ) / (d : ℝ)
  obtain ⟨ha10, ha0, -⟩ := quasiEquispaced_step_bounds hd hN
  intro i _ j _ hij
  by_contra hne
  have hdiff : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := one_le_abs_nat_sub hne
  have h1 := quasiEquispaced_node_bounds (N := N) hd i
  have h2 := quasiEquispaced_node_bounds (N := N) hd j
  have hbound : |(j : ℝ) * a - (i : ℝ) * a| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hmul : |(j : ℝ) * a - (i : ℝ) * a| = |(j : ℝ) - (i : ℝ)| * a := by
    rw [← sub_mul, abs_mul, abs_of_pos ha0]
  nlinarith

private theorem quasiEquispaced_factor_le {d N i j : ℕ} (hd : 0 < d) (hN : 10 * d ≤ N)
    (hij : i ≠ j) (x : ℝ) :
    let a : ℝ := (N : ℝ) / (d : ℝ)
    let nodes : ℕ → ℝ := fun k => ((k * N / d : ℕ) : ℝ)
    |(x - nodes i) / (nodes j - nodes i)| ≤
      (|x / a - (i : ℝ)| + a⁻¹) / ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|) := by
  intro a nodes
  obtain ⟨-, ha0, h1sub⟩ := quasiEquispaced_step_bounds hd hN
  have hge1 : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := one_le_abs_nat_sub hij
  have hni := quasiEquispaced_node_bounds (N := N) hd i
  have hnj := quasiEquispaced_node_bounds (N := N) hd j
  have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
  have hnum : |x - nodes i| ≤ a * (|x / a - (i : ℝ)| + a⁻¹) := by
    have hxu : x = (x / a) * a := (div_mul_cancel₀ x ha0.ne').symm
    have hsub : |x - nodes i| ≤ |x - (i : ℝ) * a| + 1 := by
      rw [abs_le]
      have := le_abs_self (x - (i : ℝ) * a)
      have := neg_le_abs (x - (i : ℝ) * a)
      constructor <;> linarith
    have hscale : |x - (i : ℝ) * a| = a * |x / a - (i : ℝ)| := by
      conv_lhs => rw [hxu]
      rw [← sub_mul, abs_mul, abs_of_pos ha0, mul_comm]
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
        linarith
      · rw [abs_of_nonneg (sub_nonneg.2 hgt.le)]
        have : nodes j - nodes i ≤ |nodes j - nodes i| := le_abs_self _
        linarith
    nlinarith
  have hden_pos : 0 < a * ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|) := by positivity
  rw [abs_div]
  calc |x - nodes i| / |nodes j - nodes i|
      ≤ (a * (|x / a - (i : ℝ)| + a⁻¹)) / (a * ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = (|x / a - (i : ℝ)| + a⁻¹) / ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|) :=
        mul_div_mul_left _ _ ha0.ne'

private theorem quasiEquispaced_lagrange_basis_le {d N j : ℕ} (hd : 0 < d) (hN : 10 * d ≤ N)
    (hjd : j ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) N) :
    let a : ℝ := (N : ℝ) / (d : ℝ)
    |(Lagrange.basis (range (d + 1)) (fun i => ((i * N / d : ℕ) : ℝ)) j).eval x| ≤
      ((1 + a⁻¹) / (1 - a⁻¹)) ^ d * (d + 1 : ℝ) * ((d.choose j : ℕ) : ℝ) := by
  intro a
  set nodes : ℕ → ℝ := fun k => ((k * N / d : ℕ) : ℝ)
  obtain ⟨-, ha0, h1sub⟩ := quasiEquispaced_step_bounds hd hN
  set u : ℝ := x / a
  have hu₀ : 0 ≤ u := div_nonneg hx.1 ha0.le
  have hud : u ≤ d := by
    rw [div_le_iff₀ ha0]
    have hda : (d : ℝ) * a = (N : ℝ) := mul_div_cancel₀ _ (by positivity)
    linarith [hx.2]
  rw [Lagrange.eval_basis, abs_prod]
  have hquot : ∏ i ∈ (range (d + 1)).erase j, |(x - nodes i) / (nodes j - nodes i)| ≤
      ∏ i ∈ (range (d + 1)).erase j,
        ((|u - (i : ℝ)| + a⁻¹) / ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|)) := by
    gcongr with i hi
    exact quasiEquispaced_factor_le hd hN (mem_erase.1 hi).1 x
  have hcard : ((range (d + 1)).erase j).card = d := by
    rw [card_erase_of_mem (mem_range.2 (by omega)), card_range, Nat.add_sub_cancel]
  have hprod_div : ∏ i ∈ (range (d + 1)).erase j,
        ((|u - (i : ℝ)| + a⁻¹) / ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|)) =
      (∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹)) /
        ((1 - a⁻¹) ^ d * ((j.factorial * (d - j).factorial : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, hcard,
      prod_abs_sub_cast_ge_factorial d j hjd]
  have hfac_pos : (0 : ℝ) < ((j.factorial * (d - j).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (d - j))
  have hchoose_eq : ((d + 1).factorial : ℝ) / ((j.factorial * (d - j).factorial : ℕ) : ℝ) =
      (d + 1 : ℝ) * ((d.choose j : ℕ) : ℝ) := by
    rw [div_eq_iff hfac_pos.ne', Nat.factorial_succ]
    have := Nat.choose_mul_factorial_mul_factorial hjd
    cast_nlinarith
  calc ∏ i ∈ (range (d + 1)).erase j, |(x - nodes i) / (nodes j - nodes i)|
      ≤ (∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹)) /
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
  obtain ⟨ha10, -, h1sub⟩ := quasiEquispaced_step_bounds hd hN
  set nodes : ℕ → ℝ := fun i => ((i * N / d : ℕ) : ℝ)
  have hnode_le : ∀ i ≤ d, i * N / d ≤ N := fun i hi => by
    have hmul : i * N ≤ d * N := Nat.mul_le_mul_right N hi
    exact (Nat.div_le_iff_le_mul_add_pred hd).2 (by nlinarith)
  have hdeg : p.degree < #(range (d + 1)) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le hp))
  rw [Lagrange.eval_eq_sum_eval_basis_mul_eval (quasiEquispaced_nodes_injOn hd hN) hdeg x]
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
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
          (quasiEquispaced_lagrange_basis_le hd hN (Nat.lt_succ_iff.1 (mem_range.1 hj)) hx) hB0
    _ = (d + 1 : ℝ) * (((1 + a⁻¹) / (1 - a⁻¹)) ^ d *
          (∑ j ∈ range (d + 1), ((d.choose j : ℕ) : ℝ))) * B := by
        rw [← sum_mul, ← mul_sum]
        ring_nf
    _ = (d + 1 : ℝ) * (2 * ((1 + a⁻¹) / (1 - a⁻¹))) ^ d * B := by
        rw [hsum_choose, mul_pow, mul_comm (2 ^ d)]
    _ ≤ (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * B := by gcongr

/-! ### Damping inequality and Interior Ehlich–Zeller bound -/

private theorem damping_factor_le_one (d : ℕ) :
    (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d) ≤ 1 := by
  have hstep : (5 / 2 : ℝ) * (15 / 16 : ℝ) ^ 26 ≤ 1 / 2 := by norm_num
  have hpow : (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d) ≤ (1 / 2 : ℝ) ^ d := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hstep d
  have hd1 : (d + 1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
  calc (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d)
      = (d + 1 : ℝ) * ((5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d)) := by ring
    _ ≤ (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d :=
        mul_le_mul hd1 hpow (by positivity) (by positivity)
    _ = 1 := by
        rw [← mul_pow]
        norm_num

private theorem dampingPoly_eval_mem_Icc {d : ℕ} {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    let W : ℝ[X] := (1 - C (4 / 9 : ℝ) * (X - C t₀) ^ 2) ^ (26 * d)
    0 ≤ W.eval t ∧ W.eval t ≤ 1 := by
  intro W
  have hW_eval : W.eval t = (1 - (4 / 9 : ℝ) * (t - t₀) ^ 2) ^ (26 * d) := by simp [W]
  rw [hW_eval]
  have hdiff : |t - t₀| ≤ 3 / 2 :=
    abs_le.2 ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
  have hsq : (t - t₀) ^ 2 ≤ 9 / 4 := by nlinarith [abs_le.1 hdiff]
  have hbase0 : 0 ≤ 1 - (4 / 9 : ℝ) * (t - t₀) ^ 2 := by nlinarith
  have hbase1 : 1 - (4 / 9 : ℝ) * (t - t₀) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (t - t₀)]
  exact ⟨pow_nonneg hbase0 _, pow_le_one₀ hbase0 hbase1⟩

private theorem dampingPoly_tail_le {d N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hN : 10 * d ≤ N) {B t₀ t : ℝ} (hB : ∀ k : ℕ, k ≤ N → |p.eval (k : ℝ)| ≤ B)
    (ht₀ : t₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (htail : 7 / 8 ≤ |t|) :
    let L : ℝ[X] := C ((N : ℝ) / 2) * X + C ((N : ℝ) / 2)
    let W : ℝ[X] := (1 - C (4 / 9 : ℝ) * (X - C t₀) ^ 2) ^ (26 * d)
    |(p.comp L * W).eval t| ≤ B := by
  intro L W
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hL : L.eval t = (N : ℝ) / 2 * (t + 1) := by
    simp only [L, eval_add, eval_mul, eval_C, eval_X]
    ring
  have hP_coarse : |(p.comp L).eval t| ≤ (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * B := by
    rw [eval_comp, hL]
    exact abs_eval_le_coarse_of_forall_nat hp hN hB
      ⟨by nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) N],
       by nlinarith [ht.2, Nat.cast_nonneg (α := ℝ) N]⟩
  have hdiff : 3 / 8 ≤ |t - t₀| := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at htail
      exact (show (3 / 8 : ℝ) ≤ t - t₀ by linarith [ht₀.2]).trans (le_abs_self _)
    · rw [abs_of_neg h0] at htail
      rw [abs_sub_comm]
      exact (show (3 / 8 : ℝ) ≤ t₀ - t by linarith [ht₀.1]).trans (le_abs_self _)
  have hsq : 9 / 64 ≤ (t - t₀) ^ 2 := by
    rcases le_abs.1 hdiff with h | h <;> nlinarith
  have hbase_le : 1 - (4 / 9 : ℝ) * (t - t₀) ^ 2 ≤ 15 / 16 := by nlinarith
  have hdiff' : |t - t₀| ≤ 3 / 2 :=
    abs_le.2 ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
  have hbase0 : 0 ≤ 1 - (4 / 9 : ℝ) * (t - t₀) ^ 2 := by nlinarith [abs_le.1 hdiff']
  have hW_le : |W.eval t| ≤ (15 / 16 : ℝ) ^ (26 * d) := by
    rw [abs_of_nonneg (dampingPoly_eval_mem_Icc ht₀ ht).1]
    simpa [W] using pow_le_pow_left₀ hbase0 hbase_le (26 * d)
  rw [eval_mul, abs_mul]
  calc |(p.comp L).eval t| * |W.eval t|
      ≤ ((d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * B) * (15 / 16 : ℝ) ^ (26 * d) :=
        mul_le_mul hP_coarse hW_le (abs_nonneg _) (by positivity)
    _ = ((d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d)) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right (damping_factor_le_one d) hB0
    _ = B := one_mul B

private theorem interior_bernstein_deriv_le {d : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree ≤ 53 * d)
    {M t : ℝ} (hM_le : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |Q.eval s| ≤ M)
    (ht_abs : |t| ≤ 15 / 16) :
    ‖(derivative Q).eval t‖ ≤ 159 * (d : ℝ) * M := by
  rw [Real.norm_eq_abs]
  have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := abs_le.1 ht_abs
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsqrt : (1 / 3 : ℝ) ≤ √(1 - t ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    refine Real.sqrt_le_sqrt ?_
    have hsq : t ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by nlinarith [abs_le.1 ht_abs]
    linarith
  have hbern := sqrt_mul_abs_eval_derivative_le hQ_deg hM_le ht_Icc
  cast_nlinarith [abs_nonneg ((derivative Q).eval t)]

private theorem interior_max_le_two_mul_of_bernstein {d N : ℕ} {Q : ℝ[X]}
    (hQ_deg : Q.natDegree ≤ 53 * d) (hN : 320 * d ≤ N) (hd : 0 < d) {B M tstar : ℝ}
    (hQ_grid : ∀ k ≤ N, |Q.eval ((2 * (k : ℝ) - N) / N)| ≤ B)
    (hM_le : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ M)
    (htstar : tstar ∈ Set.Icc (-1 : ℝ) 1) (htstar_eq : |Q.eval tstar| = M)
    (htail : |tstar| < 7 / 8) :
    M ≤ 2 * B := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hM0 : 0 ≤ M := htstar_eq ▸ abs_nonneg _
  set xstar : ℝ := (N : ℝ) / 2 * (tstar + 1)
  have hxstar : xstar ∈ Set.Icc (0 : ℝ) N := by
    refine ⟨?_, ?_⟩
    · dsimp only [xstar]
      nlinarith [htstar.1]
    · dsimp only [xstar]
      nlinarith [htstar.2]
  set k : ℕ := ⌊xstar + 1 / 2⌋₊
  have hk_le : (k : ℝ) ≤ xstar + 1 / 2 := Nat.floor_le (by linarith [hxstar.1])
  have hk_gt : xstar + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkN : k ≤ N :=
    Nat.lt_succ_iff.1 (by exact_mod_cast (by linarith [hxstar.2] : (k : ℝ) < N + 1))
  set tk : ℝ := (2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)
  have hdist : |tstar - tk| ≤ 1 / (N : ℝ) := by
    have hdiff_eq : tstar - tk = 2 * (xstar - (k : ℝ)) / (N : ℝ) := by
      simp only [xstar, tk]
      field_simp
      ring
    rw [hdiff_eq, abs_div, abs_of_pos hNpos, div_le_div_iff_of_pos_right hNpos, abs_mul, abs_two]
    have : |xstar - (k : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have htk_abs : |tk| ≤ 15 / 16 := by
    have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast (by omega : 16 ≤ N)
    have hstep : |tk - tstar| ≤ 1 / 16 := by
      rw [abs_sub_comm]
      exact hdist.trans (one_div_le_one_div_of_le (by norm_num) hN16)
    linarith [abs_sub_abs_le_abs_sub tk tstar]
  have hderiv : ∀ t ∈ Set.Icc (min tk tstar) (max tk tstar),
      ‖(derivative Q).eval t‖ ≤ 159 * (d : ℝ) * M := fun t ht => by
    refine interior_bernstein_deriv_le hQ_deg hM_le ?_
    rw [abs_le]
    have h1 := abs_le.1 htk_abs
    have h2 := abs_le.1 htail.le
    exact ⟨(le_min h1.1 (by linarith [h2.1])).trans ht.1,
      ht.2.trans (max_le h1.2 (by linarith [h2.2]))⟩
  have hmvt :=
    (convex_Icc (min tk tstar) (max tk tstar)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => Q.eval z) (fun z _ => (Q.hasDerivAt z).hasDerivWithinAt) hderiv
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [Real.norm_eq_abs] at hmvt
  have htri : M ≤ |Q.eval tk| + |Q.eval tstar - Q.eval tk| := by
    have := abs_add_le (Q.eval tk) (Q.eval tstar - Q.eval tk)
    simpa [htstar_eq] using this
  have hmul : 159 * (d : ℝ) * M * |tstar - tk| ≤ (159 * (d : ℝ) / (N : ℝ)) * M := by
    calc 159 * (d : ℝ) * M * |tstar - tk|
        ≤ 159 * (d : ℝ) * M * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (159 * (d : ℝ) / (N : ℝ)) * M := by ring
  have hcoef : 159 * (d : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos]
    cast_linarith
  nlinarith [hQ_grid k hkN]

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
  set t₀ : ℝ := (2 * x₀ - (N : ℝ)) / (N : ℝ)
  have ht₀ : t₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨(le_div_iff₀ hNpos).2 (by linarith [hx₀.1]),
     (div_le_iff₀ hNpos).2 (by linarith [hx₀.2])⟩
  have hLt₀ : L.eval t₀ = x₀ := by
    simp only [L, t₀, eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  set W : ℝ[X] := (1 - C (4 / 9 : ℝ) * (X - C t₀) ^ 2) ^ (26 * d)
  set Q : ℝ[X] := p.comp L * W
  have hP_deg : (p.comp L).natDegree ≤ d :=
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ natDegree_linear_le)).trans (by omega)
  have hW_deg : W.natDegree ≤ 52 * d := by
    have h1 : (X - C t₀ : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have h2 : (C (4 / 9 : ℝ) * (X - C t₀) ^ 2).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
    have h3 : (1 - C (4 / 9 : ℝ) * (X - C t₀) ^ 2).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (by simp [h2])
    exact natDegree_pow_le.trans (by nlinarith)
  have hQ_deg : Q.natDegree ≤ 53 * d := natDegree_mul_le.trans (by omega)
  obtain ⟨tstar, htstar, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    (continuous_abs.comp Q.continuous).continuousOn
  have hQ_grid : ∀ k ≤ N, |Q.eval ((2 * (k : ℝ) - N) / N)| ≤ B := fun k hkN => by
    set tk : ℝ := (2 * (k : ℝ) - N) / N
    have htk : tk ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hNpos).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
       (div_le_iff₀ hNpos).2 (by linarith [(by exact_mod_cast hkN : (k : ℝ) ≤ N)])⟩
    have hLtk : L.eval tk = k := by
      simp only [L, tk, eval_add, eval_mul, eval_C, eval_X]
      field_simp
      ring
    have hW := dampingPoly_eval_mem_Icc (d := d) ht₀ htk
    rw [eval_mul, abs_mul, eval_comp, hLtk, abs_of_nonneg hW.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hW.2).trans (hB k hkN)
  have hM_bound : |Q.eval tstar| ≤ 2 * B := by
    by_cases htail : 7 / 8 ≤ |tstar|
    · exact (dampingPoly_tail_le hp (by omega) hB ht₀ htstar htail).trans (by linarith)
    · exact interior_max_le_two_mul_of_bernstein hQ_deg hN hd hQ_grid hmax htstar rfl
        (not_le.1 htail)
  have hQt₀ : |p.eval x₀| = |Q.eval t₀| := by
    simp [Q, W, hLt₀]
  rw [hQt₀]
  exact (hmax ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩).trans hM_bound

end Polynomial
