/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `p`-adic forward-difference barrier for uniform univariate additive lift tests

Over `ℤ`, deterministic set-multilinear PIT uses the squared-norm test `∑_α c_α ^ 2 = 0` because
a sum of integer squares vanishes iff every entry vanishes. Trying to replicate this over `𝔽_p` by
lifting coefficients to `ℤ` and testing `∑_{α ∈ [t]^d} f(c_α) ≡ 0 (mod p^M)` with a single
univariate polynomial `f ∈ ℤ[z]` of degree `k` runs into a quantitative `p`-adic degree barrier:

1. **Univariate polynomial degree lower bound (`natDegree_ge_of_padic_vanish`):** for any prime
   `p`, modulus exponent `M ≥ 1`, `v < M`, and `f ∈ ℤ[z]` satisfying `p ^ M ∣ f(p * w)` for all
   `w : ℤ` and `¬ (p ^ (v + 1) ∣ f(1))`, we have `1 ≤ f.natDegree` and
   `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`. The proof interpolates `g(w) = f(p * w)` in the
   binomial polynomial basis `binom(w, j)` (iterated forward differences preserve divisibility by
   `p ^ M`), evaluates at `w = 1 / p ∈ ℚ`, and clears denominators using Legendre's formula
   `(p - 1) * v_p(j!) = j - s_p(j) ≤ j - 1`.
2. **Shifted uniform additive test barrier (`additive_lift_test_degree_barrier`):** if `f ∈ ℤ[z]`
   decides `∀ α, p ∣ c α` via `p ^ M ∣ ∑_{α : Fin d → Fin t} f(c α)` (`t ≥ 1`), shifting
   to `f₀(z) = f(z) - f(0)` handles nonzero `f(0)` (for instance `f(z) = (z - 1) ^ 2` satisfies
   `8 ∣ ∑_{α ∈ [2]^3} f(2 w_α)` while `8 ∤ f(2 w)` and `f(1) = 0`), forces `t ^ d < p ^ (M - v)`
   for `v = v_p(f₀(1)) < M`, yields `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`, and gives the real
   strict lower bound `((p - 1 : ℝ) / p) * d * Real.logb p t + 1 / p < f.natDegree`.

Scope: this barrier restricts *uniform univariate* additive tests modulo a prime power `p ^ M`
with singleton accepting residue `0`. It does not restrict composite moduli, coordinate-dependent
polynomials `f_α`, non-singleton accepting sets, or linear-algebraic subspace elimination.
Equality in `(p - 1) * (M - v) + 1 ≤ p * k` is witnessed by `z * (z - 2)` (`p = 2, M = 3, k = 2`)
and `z * (z - 3) * (z - 6)` (`p = 3, M = 4, k = 3`).

## Main results

* `Cslib.Circuits.Arithmetic.SetMultilinearPIT.natDegree_ge_of_padic_vanish`:
  `1 ≤ f.natDegree` and `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`.
* `Cslib.Circuits.Arithmetic.SetMultilinearPIT.additive_lift_test_degree_barrier`:
  for any uniform univariate additive test modulo `p ^ M` on `Fin d → Fin t` (`t ≥ 1`),
  there exists `v < M` with `t ^ d < p ^ (M - v)`, `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`,
  and `((p - 1 : ℝ) / p) * d * Real.logb p t + 1 / p < f.natDegree`.
-/

public section

namespace Cslib.Circuits.Arithmetic.SetMultilinearPIT

open Finset Polynomial

/-! ### Forward differences and Newton binomial interpolation over `ℚ` -/

/-- `j`-th iterated forward difference of an integer sequence `g : ℤ → ℤ`. -/
private def fwdDiff (g : ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, n => g n
  | j + 1, n => fwdDiff g j (n + 1) - fwdDiff g j n

private theorem dvd_fwdDiff {m : ℤ} {g : ℤ → ℤ} (hg : ∀ n : ℤ, m ∣ g n) (j : ℕ) :
    ∀ n : ℤ, m ∣ fwdDiff g j n := by
  induction j with
  | zero => exact hg
  | succ j ih => intro n; exact dvd_sub (ih (n + 1)) (ih n)

private theorem newton_eval_nat (g : ℤ → ℤ) (n : ℕ) :
    g n = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * fwdDiff g j 0 := by
  have hgen : ∀ (n : ℕ) (a : ℤ),
      g (a + n) = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * fwdDiff g j a := by
    intro n
    induction n with
    | zero => intro a; simp [fwdDiff]
    | succ n ih =>
      intro a; have h1 := ih (a + 1)
      have h2 := ih a
      have hsum : ∑ j ∈ range (n + 1), (n.choose j : ℤ) * fwdDiff g (j + 1) a =
            g (a + 1 + n) - g (a + n) := by
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [fwdDiff, mul_sub]
      have hrec : g (a + ((n + 1 : ℕ) : ℤ)) = g (a + n) + (g (a + 1 + n) - g (a + n)) := by
        have harg : a + ((n + 1 : ℕ) : ℤ) = a + 1 + (n : ℤ) := by push_cast; ring
        rw [harg]; ring
      rw [hrec, ← hsum, h2]
      rw [Finset.sum_range_succ' (fun j => ((n + 1).choose j : ℤ) * fwdDiff g j a)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
      have hpascal : ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℤ) * fwdDiff g (k + 1) a =
            (∑ k ∈ range (n + 1), (n.choose k : ℤ) * fwdDiff g (k + 1) a) +
            ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℤ) * fwdDiff g (k + 1) a := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
      rw [hpascal]
      have hshift : (∑ j ∈ range (n + 1), (n.choose j : ℤ) * fwdDiff g j a) =
            (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℤ) * fwdDiff g (k + 1) a) +
              fwdDiff g 0 a := by
        rw [Finset.sum_range_succ' (fun j => (n.choose j : ℤ) * fwdDiff g j a),
          Finset.sum_range_succ (fun k => (n.choose (k + 1) : ℤ) * fwdDiff g (k + 1) a)]
        simp
      linarith
  simpa only [zero_add] using hgen n 0

/-- The rational binomial polynomial `binom(X, j) = (∏_{i < j} (X - i)) / j!`. -/
private noncomputable def choosePoly (j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((j.factorial : ℚ)⁻¹) * ∏ i ∈ range j, (Polynomial.X - Polynomial.C (i : ℚ))

private theorem choosePoly_natDegree_le (j : ℕ) : (choosePoly j).natDegree ≤ j := by
  unfold choosePoly
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have : ∀ i ∈ range j, (Polynomial.X - Polynomial.C (i : ℚ)).natDegree ≤ 1 := fun i _ =>
    le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  exact (Finset.sum_le_sum this).trans (by simp)

private theorem choosePoly_eval_nat (j n : ℕ) :
    (choosePoly j).eval (n : ℚ) = (n.choose j : ℚ) := by
  unfold choosePoly; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : (∏ i ∈ range j, (Polynomial.X - Polynomial.C (i : ℚ)).eval (n : ℚ)) =
      (n.descFactorial j : ℚ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases h : j ≤ n
      · rw [Nat.cast_mul, Nat.cast_sub h]; ring
      · have hlt : n < j := by omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [Nat.cast_mul]; field_simp

private theorem choosePoly_eval_inv (j p : ℕ) (hp : p ≠ 0) :
    (choosePoly j).eval ((p : ℚ)⁻¹) = ((∏ i ∈ range j, (1 - (p : ℤ) * (i : ℤ)) : ℤ) : ℚ) /
        ((p ^ j * j.factorial : ℕ) : ℚ) := by
  unfold choosePoly; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hprod : (∏ i ∈ range j, (Polynomial.X - Polynomial.C (i : ℚ)).eval ((p : ℚ)⁻¹)) =
        ((∏ i ∈ range j, (1 - (p : ℤ) * (i : ℤ)) : ℤ) : ℚ) / ((p : ℚ) ^ j) := by
    clear hfac
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Int.cast_mul,
        Int.cast_sub, Int.cast_one, Int.cast_natCast]
      field_simp
  rw [hprod]; push_cast
  field_simp

private theorem poly_eq_newton (g : Polynomial ℚ) {k : ℕ} (hk : g.natDegree ≤ k)
    (gInt : ℤ → ℤ) (hagree : ∀ n : ℕ, g.eval (n : ℚ) = (gInt n : ℚ)) :
    g = ∑ j ∈ range (k + 1), Polynomial.C (fwdDiff gInt j 0 : ℚ) * choosePoly j := by
  set q := ∑ j ∈ range (k + 1), Polynomial.C (fwdDiff gInt j 0 : ℚ) * choosePoly j
  have hqdeg : q.natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j hj => ?_)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) ((choosePoly_natDegree_le j).trans hjk)
  by_contra hne
  have hdiff_ne : g - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (g - q).natDegree ≤ k := le_trans (Polynomial.natDegree_sub_le g q) (max_le hk hqdeg)
  have hroots : ∀ n ∈ range (k + 1), (g - q).IsRoot (n : ℚ) := by
    intro n hn; have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [Polynomial.IsRoot, Polynomial.eval_sub, hagree n, newton_eval_nat gInt n,
      sub_eq_zero, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      choosePoly_eval_nat, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have hsub : range (n + 1) ⊆ range (k + 1) := range_mono (Nat.succ_le_succ hnk)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    · intro j _ hjn
      have hgt : n < j := by simp only [mem_range] at hjn; omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
  have hsub_roots : (range (k + 1)).image (Nat.cast : ℕ → ℚ) ⊆ (g - q).roots.toFinset := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne]; exact hroots n hn
  have hcard1 : ((range (k + 1)).image (Nat.cast : ℕ → ℚ)).card = k + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : (g - q).roots.toFinset.card ≤ k :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hdeg)
  have := Finset.card_le_card hsub_roots; omega

/-! ### Main `p`-adic barrier theorems -/

/-- **Univariate `p`-adic Mahler degree lower bound.** Let `p` be prime, `M ≥ 1`, `v < M`, and
`f ∈ ℤ[z]`. If `p ^ M ∣ f(p * w)` for every integer `w` and `¬ (p ^ (v + 1) ∣ f(1))`, then
`1 ≤ f.natDegree` and `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`. -/
theorem natDegree_ge_of_padic_vanish {p M v : ℕ} (hp : p.Prime) (hvM : v < M)
    {f : Polynomial ℤ}
    (hvan : ∀ w : ℤ, (p : ℤ) ^ M ∣ f.eval ((p : ℤ) * w))
    (hne : ¬ ((p : ℤ) ^ (v + 1) ∣ f.eval 1)) :
    1 ≤ f.natDegree ∧ (p - 1) * (M - v) + 1 ≤ p * f.natDegree := by
  have : Fact p.Prime := ⟨hp⟩; have hp2 : 2 ≤ p := hp.two_le
  set k := f.natDegree
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have h0 : f.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hvan hne; have h := hvan 0
    simp only [Polynomial.eval_C] at h hne
    exact hne (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h)
  refine ⟨hk1, ?_⟩
  let gInt : ℤ → ℤ := fun w => f.eval ((p : ℤ) * w)
  have hdvd_diff : ∀ j, (p : ℤ) ^ M ∣ fwdDiff gInt j 0 := fun j => dvd_fwdDiff hvan j 0
  let coeffC : ℕ → ℤ := fun j => (fwdDiff gInt j 0) / ((p : ℤ) ^ M)
  have hcoeffC : ∀ j, fwdDiff gInt j 0 = (p : ℤ) ^ M * coeffC j := fun j =>
    (Int.mul_ediv_cancel' (hdvd_diff j)).symm
  let gQ : Polynomial ℚ := (f.map (Int.castRingHom ℚ)).comp (Polynomial.C (p : ℚ) * Polynomial.X)
  have hgdeg : gQ.natDegree ≤ k := by
    refine le_trans Polynomial.natDegree_comp_le ?_
    have h1 : (f.map (Int.castRingHom ℚ)).natDegree ≤ k := Polynomial.natDegree_map_le
    have h2 : (Polynomial.C (p : ℚ) * Polynomial.X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    simpa only [mul_one] using Nat.mul_le_mul h1 h2
  have hagree : ∀ n : ℕ, gQ.eval (n : ℚ) = (gInt n : ℚ) := by
    intro n
    simp only [gQ, gInt, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have hcast : (p : ℚ) * (n : ℚ) = (Int.castRingHom ℚ) ((p : ℤ) * (n : ℤ)) := by simp
    rw [hcast, Polynomial.eval_map_apply]; rfl
  have hnewton := poly_eq_newton gQ hgdeg gInt hagree
  have heval1 : ((f.eval 1 : ℤ) : ℚ) =
      ∑ j ∈ range (k + 1), (fwdDiff gInt j 0 : ℚ) * (choosePoly j).eval ((p : ℚ)⁻¹) := by
    have hlhs : gQ.eval ((p : ℚ)⁻¹) = ((f.eval 1 : ℤ) : ℚ) := by
      have hpq0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      simp only [gQ, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_inv_cancel₀ hpq0]
      rw [show (1 : ℚ) = (Int.castRingHom ℚ) (1 : ℤ) from (map_one _).symm,
        Polynomial.eval_map_apply]
      rfl
    rw [← hlhs, hnewton, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Polynomial.coe_evalRingHom]
  set E := (p * k - 1) / (p - 1)
  have hE_ge : ∀ j ∈ range (k + 1), j + multiplicity p j.factorial ≤ E := by
    intro j hj; have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · have hleg : (p - 1) * multiplicity p j.factorial < j :=
        sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega)
      have hmul : (p - 1) * (j + multiplicity p j.factorial) ≤ p * k - 1 := by
        have hpk : p * j ≤ p * k := Nat.mul_le_mul_left p hjk
        have hstep : (p - 1) * j + j = p * j := by
          cases p with
          | zero => omega
          | succ p' => simp [Nat.add_mul]
        have hdist : (p - 1) * (j + multiplicity p j.factorial) =
            (p - 1) * j + (p - 1) * multiplicity p j.factorial := mul_add _ _ _
        omega
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
      exact hmul
  let oddPart : ℕ → ℕ := fun j => j.factorial / p ^ multiplicity p j.factorial
  have hfac_split : ∀ j, j.factorial = p ^ multiplicity p j.factorial * oddPart j := fun j =>
    (Nat.mul_div_cancel' (pow_multiplicity_dvd p j.factorial)).symm
  have hodd_cop : ∀ j, p.Coprime (oddPart j) := fun j => by
    have hne0 : j.factorial ≠ 0 := Nat.factorial_ne_zero j
    have hndvd : ¬ (p ∣ oddPart j) := by
      intro hd
      have h1 : p ^ (multiplicity p j.factorial + 1) ∣ j.factorial := by
        calc p ^ (multiplicity p j.factorial + 1)
            = p ^ multiplicity p j.factorial * p := pow_succ _ _
          _ ∣ p ^ multiplicity p j.factorial * oddPart j := Nat.mul_dvd_mul_left _ hd
          _ = j.factorial := (hfac_split j).symm
      have hle : multiplicity p j.factorial + 1 ≤ multiplicity p j.factorial :=
        (multiplicity_dvd_iff_le hne0).mp h1
      omega
    exact hp.coprime_iff_not_dvd.mpr hndvd
  let U : ℕ := ∏ j ∈ range (k + 1), oddPart j
  have hU_cop : p.Coprime U := Nat.Coprime.prod_right fun j _ => hodd_cop j
  let termInt : ℕ → ℤ := fun j => coeffC j * ((U / oddPart j : ℕ) : ℤ) *
      ((p ^ (E - (j + multiplicity p j.factorial)) : ℕ) : ℤ) *
      ∏ i ∈ range j, (1 - (p : ℤ) * (i : ℤ))
  have hclear : ((U * p ^ E : ℕ) : ℤ) * f.eval 1 =
      (p : ℤ) ^ M * ∑ j ∈ range (k + 1), termInt j := by
    apply Int.cast_injective (α := ℚ)
    push_cast; rw [heval1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [choosePoly_eval_inv j p hp.ne_zero, hcoeffC j]
    have hodd_dvd : oddPart j ∣ U := Finset.dvd_prod_of_mem oddPart hj
    have hodd_ne : (oddPart j : ℚ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      intro h0; have := hfac_split j
      rw [h0, mul_zero] at this; exact Nat.factorial_ne_zero j this
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hEsplitQ : (p : ℚ) ^ E = (p : ℚ) ^ j * (p : ℚ) ^ multiplicity p j.factorial *
        (p : ℚ) ^ (E - (j + multiplicity p j.factorial)) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_cancel' (hE_ge j hj)]
    have hUsplitQ : (U : ℚ) = (oddPart j : ℚ) * ((U / oddPart j : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hodd_dvd).symm
    have hfacQ : (j.factorial : ℚ) =
        (p : ℚ) ^ multiplicity p j.factorial * (oddPart j : ℚ) := by
      exact_mod_cast hfac_split j
    dsimp only [termInt]; push_cast
    rw [hEsplitQ, hUsplitQ, hfacQ]; field_simp
    have hdiv : ((U : ℤ) / (oddPart j : ℤ) : ℤ) = ((U / oddPart j : ℕ) : ℤ) :=
      (Int.natCast_ediv U (oddPart j)).symm
    rw [hdiv, Int.cast_natCast]; ring
  have hdvd_prod : (p : ℤ) ^ M ∣ ((U : ℤ) * ((p : ℤ) ^ E * f.eval 1)) := by
    refine ⟨∑ j ∈ range (k + 1), termInt j, ?_⟩
    have : ((U * p ^ E : ℕ) : ℤ) * f.eval 1 = (U : ℤ) * ((p : ℤ) ^ E * f.eval 1) := by
      push_cast; ring
    rw [← this, hclear]
  have hdvd_pe : (p : ℤ) ^ M ∣ (p : ℤ) ^ E * f.eval 1 := by
    have hcop_pow : IsCoprime ((p : ℤ) ^ M) (U : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hU_cop.pow_left M)
    exact hcop_pow.dvd_of_dvd_mul_left hdvd_prod
  have hMvE : M - v ≤ E := by
    by_contra hlt
    have hge : E + v + 1 ≤ M := by omega
    have hsub : (p : ℤ) ^ (E + (v + 1)) ∣ (p : ℤ) ^ E * f.eval 1 :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hdvd_pe
    rw [pow_add] at hsub
    have hpe_ne : (p : ℤ) ^ E ≠ 0 := pow_ne_zero E (Int.natCast_ne_zero.mpr hp.ne_zero)
    exact hne (Int.dvd_of_mul_dvd_mul_left hpe_ne hsub)
  have hmul_le : (p - 1) * (M - v) ≤ p * k - 1 := by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hMvE
  have hpk_pos : 1 ≤ p * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by omega))
  omega

/-- **Shifted `p`-adic degree barrier for uniform univariate additive lift tests.** If a single
polynomial `f ∈ ℤ[z]` tests `∀ α, p ∣ c α` on `Fin d → Fin t` (`t ≥ 1`) via
`p ^ M ∣ ∑ α, f.eval (c α)`, then shifting to `f₀(z) = f(z) - f(0)` yields `v < M` with
`t ^ d < p ^ (M - v)`, `1 ≤ f.natDegree`, `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`, and the real
strict inequality `((p - 1 : ℝ) / p) * d * Real.logb p t + 1 / p < f.natDegree`. -/
theorem additive_lift_test_degree_barrier {p M d t : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) {f : Polynomial ℤ}
    (htest : ∀ c : (Fin d → Fin t) → ℤ,
      ((p : ℤ) ^ M ∣ ∑ α : Fin d → Fin t, f.eval (c α)) ↔ ∀ α, (p : ℤ) ∣ c α) :
    ∃ v : ℕ, v < M ∧ t ^ d < p ^ (M - v) ∧ 1 ≤ f.natDegree ∧
      (p - 1) * (M - v) + 1 ≤ p * f.natDegree ∧
      ((p - 1 : ℝ) / (p : ℝ)) * (d : ℝ) * Real.logb (p : ℝ) (t : ℝ) + 1 / (p : ℝ) <
        (f.natDegree : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let f₀ : Polynomial ℤ := f - Polynomial.C (f.eval 0)
  have hf₀_eval : ∀ z : ℤ, f₀.eval z = f.eval z - f.eval 0 := fun z => by simp [f₀]
  have hcard_univ : Fintype.card (Fin d → Fin t) = t ^ d := by simp
  have hzero_sum : (p : ℤ) ^ M ∣ ((t ^ d : ℕ) : ℤ) * f.eval 0 := by
    have h := (htest (fun _ => 0)).mpr (fun _ => dvd_zero _)
    simpa only [Finset.sum_const, Finset.card_univ, hcard_univ, nsmul_eq_mul] using h
  have hsum_single : ∀ (α₀ : Fin d → Fin t) (x : ℤ),
      ∑ α : Fin d → Fin t, f.eval (if α = α₀ then x else 0) =
        f₀.eval x + ((t ^ d : ℕ) : ℤ) * f.eval 0 := by
    intro α₀ x
    have hdiff : ∀ α : Fin d → Fin t, f.eval (if α = α₀ then x else 0) =
          (if α = α₀ then f₀.eval x else 0) + f.eval 0 := by
      intro α; split_ifs <;> simp [hf₀_eval]
    simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, hcard_univ, nsmul_eq_mul]
  let α₀ : Fin d → Fin t := fun _ => ⟨0, by omega⟩
  have hvan : ∀ w : ℤ, (p : ℤ) ^ M ∣ f₀.eval ((p : ℤ) * w) := by
    intro w
    have h := (htest (fun α => if α = α₀ then (p : ℤ) * w else 0)).mpr fun α => by
      split_ifs
      · exact dvd_mul_right _ _
      · exact dvd_zero _
    rw [hsum_single] at h; exact (dvd_add_left hzero_sum).mp h
  have hf₀_one_ndvd : ¬ ((p : ℤ) ^ M ∣ f₀.eval 1) := by
    intro h
    have hall := (htest (fun α => if α = α₀ then 1 else 0)).mp (by
      rw [hsum_single]; exact dvd_add h hzero_sum)
    have h1 := hall α₀; simp only [↓reduceIte] at h1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hf₀_one_ne : f₀.eval 1 ≠ 0 := fun h0 => hf₀_one_ndvd (h0 ▸ dvd_zero _)
  let v : ℕ := multiplicity p (f₀.eval 1).natAbs
  have hv_dvd : (p : ℤ) ^ v ∣ f₀.eval 1 := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using pow_multiplicity_dvd p (f₀.eval 1).natAbs
  have hv_ndvd : ¬ ((p : ℤ) ^ (v + 1) ∣ f₀.eval 1) := by
    intro hd'; rw [← Int.natAbs_dvd_natAbs] at hd'
    have hle := (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hf₀_one_ne)).mp
      (by simpa only [Int.natAbs_pow, Int.natAbs_natCast] using hd')
    omega
  have hvM : v < M := by
    by_contra hge
    exact hf₀_one_ndvd (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hv_dvd)
  have htd_lt : t ^ d < p ^ (M - v) := by
    by_contra hle
    have hcard_le : p ^ (M - v) ≤ (Finset.univ : Finset (Fin d → Fin t)).card := by
      rw [Finset.card_univ, hcard_univ]; omega
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hcard_le
    have hSpos : 0 < S.card := by rw [hScard]; exact Nat.pow_pos hp.pos
    obtain ⟨β, hβ⟩ := Finset.card_pos.mp hSpos
    have hsumS : ∑ α : Fin d → Fin t, f.eval (if α ∈ S then 1 else 0) =
        (p : ℤ) ^ (M - v) * f₀.eval 1 + ((t ^ d : ℕ) : ℤ) * f.eval 0 := by
      have hdiff : ∀ α : Fin d → Fin t,
          f.eval (if α ∈ S then 1 else 0) = (if α ∈ S then f₀.eval 1 else 0) + f.eval 0 := by
        intro α; split_ifs <;> simp [hf₀_eval]
      simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, hScard, Finset.card_univ, hcard_univ, nsmul_eq_mul, Nat.cast_pow]
    have hdvd1 : (p : ℤ) ^ M ∣ (p : ℤ) ^ (M - v) * f₀.eval 1 := by
      have hpow : (p : ℤ) ^ M = (p : ℤ) ^ (M - v) * (p : ℤ) ^ v := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hvM)]
      rw [hpow]; exact mul_dvd_mul_left _ hv_dvd
    have hall := (htest (fun α => if α ∈ S then 1 else 0)).mp (by
      rw [hsumS]; exact dvd_add hdvd1 hzero_sum)
    have h1 := hall β; simp only [hβ, ↓reduceIte] at h1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have ⟨hk0_pos, hk0_bound⟩ := natDegree_ge_of_padic_vanish hp hvM hvan hv_ndvd
  have hdeg_eq : f₀.natDegree = f.natDegree := Polynomial.natDegree_sub_C
  rw [hdeg_eq] at hk0_pos hk0_bound
  have hlog : (d : ℝ) * Real.logb (p : ℝ) (t : ℝ) < ((M - v : ℕ) : ℝ) := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have htd_pos : (0 : ℝ) < ((t ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos ht
    have hltR : ((t ^ d : ℕ) : ℝ) < ((p ^ (M - v) : ℕ) : ℝ) := by exact_mod_cast htd_lt
    have h1 := Real.logb_lt_logb hp1 htd_pos hltR
    rw [Nat.cast_pow, Real.logb_pow, Nat.cast_pow, Real.logb_pow,
      Real.logb_self_eq_one hp1, mul_one] at h1
    exact h1
  have hreal : ((p - 1 : ℝ) / (p : ℝ)) * (d : ℝ) * Real.logb (p : ℝ) (t : ℝ) + 1 / (p : ℝ) <
        (f.natDegree : ℝ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_sub : (0 : ℝ) < (p - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have hbR : ((p - 1 : ℝ) * ((M - v : ℕ) : ℝ) + 1) ≤ (p : ℝ) * (f.natDegree : ℝ) := by
      have hcast : (((p - 1) * (M - v) + 1 : ℕ) : ℝ) ≤ ((p * f.natDegree : ℕ) : ℝ) := by
        exact_mod_cast hk0_bound
      have hp1 : 1 ≤ p := hp.one_le
      rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one, Nat.cast_mul] at hcast
    have hmul : (p - 1 : ℝ) * ((d : ℝ) * Real.logb (p : ℝ) (t : ℝ)) <
        (p - 1 : ℝ) * ((M - v : ℕ) : ℝ) := mul_lt_mul_of_pos_left hlog hp_sub
    have hdiv : ((p - 1 : ℝ) * ((d : ℝ) * Real.logb (p : ℝ) (t : ℝ)) + 1) / (p : ℝ) <
        (f.natDegree : ℝ) := by
      rw [div_lt_iff₀ hp_pos]; linarith
    have heq : ((p - 1 : ℝ) / (p : ℝ)) * (d : ℝ) * Real.logb (p : ℝ) (t : ℝ) + 1 / (p : ℝ) =
        ((p - 1 : ℝ) * ((d : ℝ) * Real.logb (p : ℝ) (t : ℝ)) + 1) / (p : ℝ) := by
      ring
    linarith
  exact ⟨v, hvM, htd_lt, hk0_pos, hk0_bound, hreal⟩

end Cslib.Circuits.Arithmetic.SetMultilinearPIT
