/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.DecisionTree.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Logics.Propositional.DNF.ModelCount
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average sensitivity of `AC⁰` circuits and bounded-width DNFs (Boppana 1997)

This module proves **Boppana's (1997) tight `n`-independent `O_d((log G) ^ (d - 1))` total
influence (average sensitivity) upper bound** for bounded-depth unbounded fan-in Boolean circuits,
together with bounded-width DNF/CNF average sensitivity, exact total influences for `parity` and
`majority`, and the resulting `2 ^ Ω(n ^ (1 / (2 * (d - 1))))` fixed-depth `AC⁰` circuit size
lower bounds from `Ω(√n)` total influence [Boppana1997, Sections 2–3], [Hastad1986],
[O'Donnell, Chapter 4, Sections 4.4–4.6][ODonnell2014].

1. **Bounded-width DNF and CNF average sensitivity**
   (`BitString.totalInfluence_signVal_eq_two_mul_expect_true`,
   `BitString.totalInfluence_signVal_le_two_mul_of_forall_true`,
   `BitString.totalInfluence_dnf_le_two_mul`, `BitString.totalInfluence_cnf_le_two_mul`):
   hypercube boundary-edge symmetry shows that every Boolean function whose sensitivity on
   `f⁻¹(true)` is at most `w` has `I[f] ≤ 2 * w`. In particular every `w`-DNF and every `w`-CNF
   satisfies `I[f] ≤ 2 * w` [Boppana1997, Section 2].
2. **Exact random-restriction influence scaling and Boppana's tight `O_d((log G) ^ (d - 1))` bound**
   (`BitString.mul_expect_totalInfluence_withFree`,
   `Unbounded.totalInfluence_le_two_of_depthWith_le_one`,
   `Unbounded.totalInfluence_le_of_computes_of_depthWith_le`,
   `Unbounded.totalInfluence_le_of_computes_of_depth_le`):
   stopping Håstad's free-negation switching lemma
   (`CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp`)
   one stage early at `d - 2` stages leaves every gate of AND/OR depth `≤ d - 1` `s`-shallow except
   with probability at most `G / 2 ^ s`, where `G = C.program.cost andOrCost` counts only AND/OR
   gates (ignoring free `.not` gates), making the output a narrow `(s - 1)`-DNF (up to negation)
   of total influence at most `2 * s`. Constant-propagating any bad restriction inside `Program`
   keeps both AND/OR depth `≤ d` and AND/OR gate count `≤ G`, yielding a finite fixed-point
   bootstrap `M ≤ 4 * A * s + (1 / 2) * M` independent of `n`:
   `I[f] ≤ 8 * 34 ^ (d - 1) * (⌈log₂ (G + 4)⌉ + (d - 2) * ⌈log₂ (32 * d)⌉ + 7) ^ (d - 1)`
   for every `d` and every circuit `C` of AND/OR depth at most `d` (with `I[f] ≤ 2` for `d ≤ 1`;
   the explicit `d`-only additive term `(d - 2) * ⌈log₂ (32 * d)⌉` arises from the single-width
   bootstrap choice `s = 2 * W` and is `O_d(1)` for fixed `d`). The gate-depth corollary
   `Unbounded.totalInfluence_le_of_computes_of_depth_le` specializes to `C.depth ≤ d` and `C.size`
   using `C.program.cost andOrCost ≤ C.size`.
3. **Exact average sensitivity of `parity` and `majority`, `2 ^ Ω(n ^ (1 / (2 * (d - 1))))`
   size lower bounds, and `∉ AC⁰` criteria**
   (`BitString.totalInfluence_parity`, `BitString.expect_sensitivityAt_parity`,
   `BitString.totalInfluence_majority_odd`, `BitString.totalInfluence_majority_even`,
   `BitString.sqrt_div_two_le_totalInfluence_majority`,
   `Unbounded.two_rpow_le_size_of_totalInfluence`,
   `Unbounded.two_rpow_le_size_of_sqrt_le_totalInfluence`,
   `exists_polylog_totalInfluence_of_mem_AC0`, `notMem_AC0_of_totalInfluence`,
   `notMem_AC0_of_sqrt_le_totalInfluence`):
   `I[parity n] = n` and `I[majority n] ≥ √n / 2`, so any language whose `n`-bit slices have
   total influence `Ω(√n)` requires depth-`d` unbounded circuits of size
   `2 ^ Ω_d(n ^ (1 / (2 * (d - 1))))` and lies outside `AC0` (for the sharper
   `2 ^ Ω(n ^ (1 / (d - 1)))` fixed-depth lower bound specifically for `majority`, see
   `Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_computes_majority` in
   `CslibFrontier.Computability.Circuit.Boolean.TopDown`).

## Main results

* `Cslib.BitString.totalInfluence_signVal_eq_two_mul_expect_true`,
  `Cslib.BitString.totalInfluence_signVal_le_two_mul_of_forall_true`,
  `Cslib.BitString.totalInfluence_dnf_le_two_mul`,
  `Cslib.BitString.totalInfluence_cnf_le_two_mul`: boundary-edge symmetry and `I[w-DNF] ≤ 2 * w`.
* `Cslib.BitString.mul_expect_totalInfluence_withFree`: random-restriction scaling identity
  `n * 𝔼_{ρ ∈ withFree ℓ} I[f|_ρ] = ℓ * I[f]`.
* `Cslib.BitString.totalInfluence_parity`, `Cslib.BitString.expect_sensitivityAt_parity`,
  `Cslib.BitString.totalInfluence_majority_odd`, `Cslib.BitString.totalInfluence_majority_even`,
  `Cslib.BitString.sqrt_div_two_le_totalInfluence_majority`: exact influences for `parity` and
  `majority`.
* `Cslib.Circuits.Boolean.Unbounded.totalInfluence_le_two_of_depthWith_le_one`,
  `Cslib.Circuits.Boolean.Unbounded.totalInfluence_le_of_computes_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.totalInfluence_le_of_computes_of_depth_le`:
  Boppana's (1997) tight `n`-independent `O_d((log G) ^ (d - 1))` average sensitivity bounds.
* `Cslib.Circuits.Boolean.Unbounded.two_rpow_le_size_of_totalInfluence`,
  `Cslib.Circuits.Boolean.Unbounded.two_rpow_le_size_of_sqrt_le_totalInfluence`:
  fixed-depth `2 ^ Ω(n ^ (1 / (2 * (d - 1))))` circuit lower bounds from average sensitivity.
* `Cslib.Circuits.Boolean.exists_polylog_totalInfluence_of_mem_AC0`,
  `Cslib.Circuits.Boolean.notMem_AC0_of_totalInfluence`,
  `Cslib.Circuits.Boolean.notMem_AC0_of_sqrt_le_totalInfluence`: polylogarithmic `AC⁰` influence
  upper bound and `∉ AC⁰` criteria.

## References

* [R. B. Boppana, *The average sensitivity of bounded-depth circuits*, Sections 2–3][Boppana1997]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [R. O'Donnell, *Analysis of Boolean Functions*, Chapter 4, Sections 4.4–4.6][ODonnell2014]
-/

public section

open Finset Function
open scoped BigOperators

/-! ### Part 1: Boundary symmetry, `w`-DNF / `w`-CNF, and `parity` / `majority` influences -/

namespace Cslib.BitString

section GeneralCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Negating a Boolean function leaves its total influence unchanged. -/
private theorem totalInfluence_signVal_not (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (!f x)) = totalInfluence (fun x => signVal (f x)) := by
  rw [totalInfluence_signVal, totalInfluence_signVal]
  refine expect_congr rfl fun x _ => ?_
  congr 2
  ext i
  simp only [mem_filter, mem_univ, true_and, ne_eq, Bool.not_inj_iff]

/-- **Boundary-edge symmetry**: the total influence of a Boolean function equals twice the
expected sensitivity restricted to `1`-inputs (`f x = true`), because flipping a sensitive bit
bijects `(true, false)` boundary edges with `(false, true)` boundary edges. -/
theorem totalInfluence_signVal_eq_two_mul_expect_true (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (f x)) =
      2 * 𝔼 x, if f x = true then (#{i | f (update x i (!x i)) ≠ f x} : ℝ) else 0 := by
  have hbij :
      (∑ x : ι → Bool, if f x = false then #{i | f (update x i (!x i)) ≠ f x} else 0) =
      ∑ x : ι → Bool, if f x = true then #{i | f (update x i (!x i)) ≠ f x} else 0 := by
    have hcard (b : Bool) :
        (∑ x : ι → Bool, if f x = b then #{i | f (update x i (!x i)) ≠ f x} else 0) =
          #{p : (ι → Bool) × ι | f p.1 = b ∧ f (update p.1 p.2 (!p.1 p.2)) ≠ f p.1} := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with hfx
      · rw [Finset.card_filter]
        refine sum_congr rfl fun i _ => by simp only [hfx, true_and]
      · refine (sum_eq_zero fun i _ => ?_).symm
        simp only [hfx, false_and, ↓reduceIte]
    rw [hcard false, hcard true]
    refine Finset.card_bij (fun p _ => (update p.1 p.2 (!p.1 p.2), p.2)) ?_ ?_ ?_
    · intro ⟨x, i⟩ hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      have hflip : update (update x i (!x i)) i (!(update x i (!x i)) i) = x := by
        rw [update_self, Bool.not_not, update_idem, update_eq_self]
      rw [hflip]
      refine ⟨?_, hp.2.symm⟩
      cases h1 : f (update x i (!x i))
      · exact absurd (h1.trans hp.1.symm) hp.2
      · rfl
    · rintro ⟨x, i⟩ _ ⟨y, j⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hxy, rfl⟩
      refine Prod.ext ?_ rfl
      have hx : update (update x i (!x i)) i (!(!x i)) = x := by
        rw [Bool.not_not, update_idem, update_eq_self]
      have hy : update (update y i (!y i)) i (!(!y i)) = y := by
        rw [Bool.not_not, update_idem, update_eq_self]
      have hi : (!x i) = (!y i) := by
        have := congrFun hxy i
        simpa only [update_self] using this
      rw [← hx, hxy, hi, hy]
    · intro ⟨y, i⟩ hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨(update y i (!y i), i), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        have hflip : update (update y i (!y i)) i (!(update y i (!y i)) i) = y := by
          rw [update_self, Bool.not_not, update_idem, update_eq_self]
        rw [hflip]
        refine ⟨?_, hy.2.symm⟩
        cases h1 : f (update y i (!y i))
        · rfl
        · exact absurd (h1.trans hy.1.symm) hy.2
      · simp only [update_self, Bool.not_not, update_idem, update_eq_self]
  rw [totalInfluence_signVal, expect_eq_sum_div_card, expect_eq_sum_div_card, mul_div_assoc']
  congr 1
  have hsplit : ∀ x : ι → Bool,
      (#{i | f (update x i (!x i)) ≠ f x} : ℝ) =
        (if f x = true then (#{i | f (update x i (!x i)) ≠ f x} : ℝ) else 0) +
        (if f x = false then (#{i | f (update x i (!x i)) ≠ f x} : ℝ) else 0) := fun x => by
    cases f x <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add, add_zero]
  rw [sum_congr rfl fun x _ => hsplit x, sum_add_distrib]
  have hbijR :
      (∑ x : ι → Bool, if f x = false then (#{i | f (update x i (!x i)) ≠ f x} : ℝ) else 0) =
      ∑ x : ι → Bool, if f x = true then (#{i | f (update x i (!x i)) ≠ f x} : ℝ) else 0 := by
    have hcast := congrArg (Nat.cast (R := ℝ)) hbij
    push_cast at hcast
    refine (sum_congr rfl fun x _ => by split_ifs <;> simp).trans (hcast.trans ?_)
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hbijR, two_mul]

/-- If every `1`-input of `f` has at most `w` sensitive coordinates, then `I[f] ≤ 2 * w`. -/
theorem totalInfluence_signVal_le_two_mul_of_forall_true (f : (ι → Bool) → Bool) {w : ℕ}
    (hw : ∀ x, f x = true → #{i | f (update x i (!x i)) ≠ f x} ≤ w) :
    totalInfluence (fun x => signVal (f x)) ≤ 2 * (w : ℝ) := by
  rw [totalInfluence_signVal_eq_two_mul_expect_true]
  have hexp :
      (𝔼 x : ι → Bool, if f x = true then (#{i | f (update x i (!x i)) ≠ f x} : ℝ) else 0) ≤ w :=
    expect_le univ_nonempty fun x _ => by
      split_ifs with hx
      · exact_mod_cast hw x hx
      · exact Nat.cast_nonneg w
  linarith

/-- **Boppana (1997) `w`-DNF total influence bound**: every formula in disjunctive normal form
whose terms each mention at most `w` distinct variables has total influence at most `2 * w`
[Boppana1997]. -/
theorem totalInfluence_dnf_le_two_mul (φ : Logic.PL.DNF ι) {w : ℕ}
    (hw : ∀ t ∈ φ, t.width ≤ w) :
    totalInfluence (fun x : ι → Bool => signVal (φ.eval x)) ≤ 2 * (w : ℝ) := by
  refine totalInfluence_signVal_le_two_mul_of_forall_true (fun x => φ.eval x) fun x hx => ?_
  obtain ⟨t, htφ, htx⟩ := (Logic.PL.DNF.eval_eq_true_iff x φ).1 hx
  have hsub : ({i : ι | φ.eval (update x i (!x i)) ≠ φ.eval x} : Finset ι) ⊆
      (t.map Prod.fst).toFinset := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    by_contra hnot
    have hall : ∀ l ∈ t, l.1 ≠ i := fun l hl heq =>
      hnot (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, heq⟩))
    have ht' : t.eval (update x i (!x i)) = true := by
      rw [Logic.PL.Term.eval_update_of_forall_ne hall, htx]
    have hφ' : φ.eval (update x i (!x i)) = true :=
      (Logic.PL.DNF.eval_eq_true_iff _ _).2 ⟨t, htφ, ht'⟩
    exact hi (hφ'.trans hx.symm)
  exact (card_le_card hsub).trans (hw t htφ)

/-- **Dual `w`-CNF total influence bound**: every formula in conjunctive normal form whose clauses
each mention at most `w` distinct variables has total influence at most `2 * w` [Boppana1997]. -/
theorem totalInfluence_cnf_le_two_mul (φ : Logic.PL.CNF ι) {w : ℕ}
    (hw : ∀ c ∈ φ, Logic.PL.Term.width c ≤ w) :
    totalInfluence (fun x : ι → Bool => signVal (φ.eval x)) ≤ 2 * (w : ℝ) := by
  have hneg : (fun x : ι → Bool => signVal (φ.eval x)) =
      fun x => signVal (!(φ.negate.eval x)) :=
    funext fun x => by rw [Logic.PL.CNF.eval_negate, Bool.not_not]
  rw [hneg, totalInfluence_signVal_not]
  refine totalInfluence_dnf_le_two_mul φ.negate fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
  simpa only [Logic.PL.Term.width, Logic.PL.Clause.map_fst_negate] using hw c hc

end GeneralCube

/-! ### Exact average sensitivity of `parity` and `majority` -/

/-- **Total influence of `parity`**: every coordinate is always pivotal, so `I[parity n] = n`. -/
theorem totalInfluence_parity (n : ℕ) :
    totalInfluence (fun x => signVal (parity n x)) = n := by
  rw [totalInfluence_signVal]
  have hpt (x : BitString n) : #{i | parity n (update x i (!x i)) ≠ parity n x} = n := by
    have hall : ∀ i : Fin n, parity n (update x i (!x i)) ≠ parity n x := fun i => by
      rw [parity_update_not]
      cases parity n x <;> decide
    rw [filter_true_of_mem fun i _ => hall i, card_univ, Fintype.card_fin]
  simp only [hpt, Fintype.expect_const]

/-- **Average sensitivity of `parity`**: `𝔼 x, sensitivityAt (parity n) x = n`. -/
theorem expect_sensitivityAt_parity (n : ℕ) :
    𝔼 x : BitString n, (sensitivityAt (parity n) x : ℝ) = n := by
  rw [← totalInfluence_eq_expect_sensitivityAt, totalInfluence_parity]

/-- **Exact total influence of odd `majority`**:
`I[majority (2 m + 1)] = (2 m + 1) * C(2 m, m) / 4 ^ m`. -/
theorem totalInfluence_majority_odd (m : ℕ) :
    totalInfluence (fun x => signVal (majority (2 * m + 1) x)) =
      (2 * m + 1 : ℝ) * ((2 * m).choose m / 4 ^ m) := by
  rw [totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone monotone_majority]
  simp only [fourierCoeff_signVal_majority_singleton, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rfl

/-- **Exact total influence of even `majority`**:
`I[majority (2 m)] = (2 m) * C(2 m, m) / 4 ^ m` (where ties evaluate to `true`). -/
theorem totalInfluence_majority_even (m : ℕ) :
    totalInfluence (fun x => signVal (majority (2 * m) x)) =
      (2 * m : ℝ) * ((2 * m).choose m / 4 ^ m) := by
  cases m with
  | zero =>
    rw [mul_zero]
    simp only [Nat.cast_zero, mul_zero, zero_mul, totalInfluence, Finset.univ_eq_empty, sum_empty]
  | succ m =>
    have hderiv (i : Fin (2 * (m + 1))) (x : BitString (2 * (m + 1))) :
        derivative i (fun y => signVal (majority (2 * (m + 1)) y)) x =
          if #{l ∈ univ.erase i | x l = true} = m then 1 else 0 := by
      have ht : weight (update x i true) = weight (update x i false) + 1 := by
        rw [← weight_update_true (x := update x i false) (i := i) (by simp), update_idem]
      have hhalf : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
      rw [derivative, card_filter_erase_eq_weight_update_false, majority, threshold_apply,
        threshold_apply, ht, hhalf]
      simp only [signVal, decide_eq_true_eq]
      split_ifs <;> first | omega | norm_num
    have hinf (i : Fin (2 * (m + 1))) :
        influence i (fun x => signVal (majority (2 * (m + 1)) x)) =
          ((2 * (m + 1)).choose (m + 1) : ℝ) / 4 ^ (m + 1) := by
      rw [influence]
      have hsq (x : BitString (2 * (m + 1))) :
          derivative i (fun y => signVal (majority (2 * (m + 1)) y)) x ^ 2 =
            if #{l ∈ univ.erase i | x l = true} = m then 1 else 0 := by
        rw [hderiv]
        split_ifs <;> norm_num
      simp_rw [hsq]
      rw [expect_ite_card_filter_eq, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hch : 2 * (2 * m + 1).choose m = (2 * (m + 1)).choose (m + 1) := by
        have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hstep, Nat.choose_succ_succ', Nat.choose_symm_half]
        omega
      have hchR : 2 * ((2 * m + 1).choose m : ℝ) = ((2 * (m + 1)).choose (m + 1) : ℝ) := by
        exact_mod_cast hch
      rw [h2m, ← hchR]
      have hpow : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by
          omega, pow_succ']
      rw [hpow, mul_div_mul_left _ _ two_ne_zero]
    rw [totalInfluence]
    simp only [hinf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl

/-- Elementary Wallis-type central binomial lower bound: `16 ^ m ≤ (4 m + 1) * C(2 m, m) ^ 2`. -/
private theorem sixteen_pow_le_mul_choose_sq (m : ℕ) :
    16 ^ m ≤ (4 * m + 1) * (2 * m).choose m ^ 2 := by
  induction m with
  | zero => simp only [pow_zero, mul_zero, zero_add, Nat.choose_zero_right, one_pow, mul_one,
      le_rfl]
  | succ m ih =>
    have hrec : (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
      simpa only [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ m
    refine Nat.le_of_mul_le_mul_left (c := (m + 1) ^ 2) ?_ (by positivity)
    calc (m + 1) ^ 2 * 16 ^ (m + 1)
        = 16 * (m + 1) ^ 2 * 16 ^ m := by rw [pow_succ]; ring
      _ ≤ 16 * (m + 1) ^ 2 * ((4 * m + 1) * (2 * m).choose m ^ 2) := Nat.mul_le_mul_left _ ih
      _ = 4 * (4 * (4 * m + 1) * (m + 1) ^ 2) * (2 * m).choose m ^ 2 := by ring
      _ ≤ 4 * ((4 * (m + 1) + 1) * (2 * m + 1) ^ 2) * (2 * m).choose m ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (by nlinarith))
      _ = (4 * (m + 1) + 1) * (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := by ring
      _ = (4 * (m + 1) + 1) * ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by rw [hrec]
      _ = (m + 1) ^ 2 * ((4 * (m + 1) + 1) * (2 * (m + 1)).choose (m + 1) ^ 2) := by ring

/-- **Lower bound on the total influence of `majority`**: `√n / 2 ≤ I[majority n]` for every `n`.
-/
theorem sqrt_div_two_le_totalInfluence_majority (n : ℕ) :
    Real.sqrt n / 2 ≤ totalInfluence (fun x => signVal (majority n x)) := by
  have hnonneg : 0 ≤ totalInfluence (fun x => signVal (majority n x)) := totalInfluence_nonneg _
  rw [div_le_iff₀ zero_lt_two]
  refine (Real.sqrt_le_left (by linarith)).2 ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · cases m with
    | zero => simp only [mul_zero, Nat.cast_zero, sq_nonneg]
    | succ m =>
      rw [totalInfluence_majority_even]
      have hwallis : (16 : ℝ) ^ (m + 1) ≤ (4 * (m + 1) + 1 : ℝ) *
          ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 := by
        exact_mod_cast sixteen_pow_le_mul_choose_sq (m + 1)
      have h16 : ((4 : ℝ) ^ (m + 1)) ^ 2 = (16 : ℝ) ^ (m + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hpow_pos : (0 : ℝ) < (16 : ℝ) ^ (m + 1) := by positivity
      have hsq :
          ((2 * ((m + 1 : ℕ) : ℝ)) * (((2 * (m + 1)).choose (m + 1) : ℝ) / 4 ^ (m + 1)) * 2) ^ 2 =
            16 * ((m + 1 : ℝ) ^ 2) * (((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 / 16 ^ (m + 1)) := by
        rw [mul_pow, mul_pow, div_pow, h16]
        push_cast
        ring
      rw [hsq]
      have hfrac : (1 : ℝ) / (4 * (m + 1) + 1) ≤
          ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 / 16 ^ (m + 1) := by
        rw [div_le_div_iff₀ (by positivity) hpow_pos, one_mul, mul_comm]
        exact hwallis
      have hmul := mul_le_mul_of_nonneg_left hfrac
        (show (0 : ℝ) ≤ 16 * ((m + 1 : ℝ) ^ 2) by positivity)
      refine le_trans ?_ hmul
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      cast_nlinarith
  · rw [totalInfluence_majority_odd]
    have hwallis : (16 : ℝ) ^ m ≤ (4 * m + 1 : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by
      exact_mod_cast sixteen_pow_le_mul_choose_sq m
    have h16 : ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hpow_pos : (0 : ℝ) < (16 : ℝ) ^ m := by positivity
    have hsq :
        ((2 * m + 1 : ℝ) * (((2 * m).choose m : ℝ) / 4 ^ m) * 2) ^ 2 =
          4 * ((2 * m + 1 : ℝ) ^ 2) * (((2 * m).choose m : ℝ) ^ 2 / 16 ^ m) := by
      rw [mul_pow, mul_pow, div_pow, h16]
      ring
    rw [hsq]
    have hfrac : (1 : ℝ) / (4 * m + 1) ≤ ((2 * m).choose m : ℝ) ^ 2 / 16 ^ m := by
      rw [div_le_div_iff₀ (by positivity) hpow_pos, one_mul, mul_comm]
      exact hwallis
    have hmul := mul_le_mul_of_nonneg_left hfrac
      (show (0 : ℝ) ≤ 4 * ((2 * m + 1 : ℝ) ^ 2) by positivity)
    refine le_trans ?_ hmul
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    cast_nlinarith

/-! ### Random-restriction total-influence scaling identity -/

private theorem sum_outside_eq_two_pow_mul_sum_withFree {n : ℕ}
    (g : PartialAssignment (Fin n) → ℝ) (ℓ : ℕ) :
    ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
      ∑ z : BitString n, g (PartialAssignment.outside J z) =
      (2 : ℝ) ^ ℓ * ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ, g ρ := by
  have hmem (J : Finset (Fin n)) (hJ : J ∈ (univ : Finset (Fin n)).powersetCard ℓ)
      (z : BitString n) :
      PartialAssignment.outside J z ∈ PartialAssignment.withFree (Fin n) ℓ :=
    PartialAssignment.mem_withFree.2 <| by
      rw [PartialAssignment.free_outside]
      exact (mem_powersetCard.1 hJ).2
  have hrewrite (J : Finset (Fin n)) (hJ : J ∈ (univ : Finset (Fin n)).powersetCard ℓ)
      (z : BitString n) :
      g (PartialAssignment.outside J z) =
        ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
          if PartialAssignment.outside J z = ρ then g ρ else 0 := by
    rw [sum_ite_eq _ (PartialAssignment.outside J z) g, ite_eq_left (hmem J hJ z)]
  calc ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
          ∑ z : BitString n, g (PartialAssignment.outside J z)
      = ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
          ∑ z : BitString n, ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
            if PartialAssignment.outside J z = ρ then g ρ else 0 :=
        sum_congr rfl fun J hJ => sum_congr rfl fun z _ => hrewrite J hJ z
    _ = ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
          ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
            ∑ z : BitString n, if PartialAssignment.outside J z = ρ then g ρ else 0 := by
        trans (∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
            ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
              ∑ z : BitString n, if PartialAssignment.outside J z = ρ then g ρ else 0)
        · exact sum_congr rfl fun _ _ => sum_comm
        · exact sum_comm
    _ = ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ, (2 : ℝ) ^ ℓ * g ρ := by
        refine sum_congr rfl fun ρ hρ => ?_
        have hfree : #ρ.free = ℓ := PartialAssignment.mem_withFree.1 hρ
        have hJmem : ρ.free ∈ (univ : Finset (Fin n)).powersetCard ℓ :=
          mem_powersetCard.2 ⟨subset_univ _, hfree⟩
        rw [sum_eq_single_of_mem ρ.free hJmem]
        · rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
          congr 1
          have hcard := PartialAssignment.card_filter_outside_eq ρ
          rw [hfree] at hcard
          exact_mod_cast hcard
        · intro J _ hJne
          refine sum_eq_zero fun z _ => ?_
          rw [ite_eq_right]
          intro heq
          exact hJne (by
            simpa only [PartialAssignment.free_outside] using congrArg PartialAssignment.free heq)
    _ = (2 : ℝ) ^ ℓ * ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ, g ρ := by rw [mul_sum]

private theorem mul_card_filter_mem_powersetCard {n ℓ : ℕ} (i : Fin n) :
    n * #{J ∈ (univ : Finset (Fin n)).powersetCard ℓ | i ∈ J} = ℓ * n.choose ℓ := by
  have hdouble :
      ∑ j : Fin n, #{J ∈ (univ : Finset (Fin n)).powersetCard ℓ | j ∈ J} =
        ℓ * n.choose ℓ := by
    calc ∑ j : Fin n, #{J ∈ (univ : Finset (Fin n)).powersetCard ℓ | j ∈ J}
        = ∑ j : Fin n, ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
            if j ∈ J then 1 else 0 :=
          sum_congr rfl fun _ _ => card_filter _ _
      _ = ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ, ∑ j : Fin n, if j ∈ J then 1 else 0 :=
          sum_comm
      _ = ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ, ℓ := by
          refine sum_congr rfl fun J hJ => ?_
          rw [← card_filter, filter_mem_eq_inter, univ_inter]
          exact (mem_powersetCard.1 hJ).2
      _ = ℓ * n.choose ℓ := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hsym (j : Fin n) :
      #{J ∈ (univ : Finset (Fin n)).powersetCard ℓ | j ∈ J} =
        #{J ∈ (univ : Finset (Fin n)).powersetCard ℓ | i ∈ J} := by
    let σ := Equiv.swap j i
    refine card_bij (fun J _ => J.map σ.toEmbedding) ?_ ?_ ?_
    · intro J hJ
      obtain ⟨hJcard, hjJ⟩ := mem_filter.1 hJ
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_map]
        exact (mem_powersetCard.1 hJcard).2
      · exact mem_map.2 ⟨j, hjJ, by simp [σ]⟩
    · intro J₁ _ J₂ _ heq
      ext x
      have hx : σ x ∈ J₁.map σ.toEmbedding ↔ σ x ∈ J₂.map σ.toEmbedding := by rw [heq]
      simpa [mem_map] using hx
    · intro J hJ
      obtain ⟨hJcard, hiJ⟩ := mem_filter.1 hJ
      refine ⟨J.map σ.toEmbedding, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [card_map]
        exact (mem_powersetCard.1 hJcard).2
      · exact mem_map.2 ⟨i, hiJ, by simp [σ]⟩
      · ext x
        simp [σ]
  rw [← hdouble, sum_congr rfl fun j _ => hsym j, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- **Random-restriction total-influence scaling identity**: for any `f : BitString n → ℝ` and
`ℓ ≤ n`, the expected total influence of `f` after a uniformly random restriction leaving `ℓ`
coordinates free equals `(ℓ / n) * I[f]` (stated division-free as `n * 𝔼[I[f|_ρ]] = ℓ * I[f]`). -/
theorem mul_expect_totalInfluence_withFree {n ℓ : ℕ} (hℓ : ℓ ≤ n) (f : BitString n → ℝ) :
    (n : ℝ) * 𝔼 ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
        totalInfluence (fun x => f (ρ.fill x)) =
      (ℓ : ℝ) * totalInfluence f := by
  have hexp_piece (J : Finset (Fin n)) :
      𝔼 z : BitString n, totalInfluence (fun x => f (J.piecewise x z)) =
        ∑ U : Finset (Fin n), (#(U ∩ J) : ℝ) * fourierCoeff f U ^ 2 := by
    simp_rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
    rw [expect_sum_comm]
    simp_rw [← mul_expect, expect_fourierCoeff_piecewise_sq]
    calc ∑ S : Finset (Fin n), (#S : ℝ) * ∑ U with U ∩ J = S, fourierCoeff f U ^ 2
        = ∑ S : Finset (Fin n), ∑ U : Finset (Fin n),
            if U ∩ J = S then (#S : ℝ) * fourierCoeff f U ^ 2 else 0 := by
          refine sum_congr rfl fun S _ => ?_
          rw [sum_filter, mul_sum]
          exact sum_congr rfl fun U _ => by split_ifs <;> simp
      _ = ∑ U : Finset (Fin n), ∑ S : Finset (Fin n),
            if U ∩ J = S then (#S : ℝ) * fourierCoeff f U ^ 2 else 0 := sum_comm
      _ = ∑ U : Finset (Fin n), (#(U ∩ J) : ℝ) * fourierCoeff f U ^ 2 := by
          refine sum_congr rfl fun U _ => ?_
          rw [sum_ite_eq univ (U ∩ J) fun S => (#S : ℝ) * fourierCoeff f U ^ 2,
            ite_eq_left (mem_univ _)]
  have hsum_J :
      (n : ℝ) * ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
          𝔼 z : BitString n, totalInfluence (fun x => f (J.piecewise x z)) =
        (ℓ : ℝ) * (n.choose ℓ : ℝ) * totalInfluence f := by
    simp_rw [hexp_piece]
    rw [sum_comm, mul_sum, totalInfluence_eq_sum_card_mul_fourierCoeff_sq, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    have hcardU :
        n * ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ, #(U ∩ J) =
          ℓ * n.choose ℓ * #U := by
      have h1 : ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ, #(U ∩ J) =
          ∑ i ∈ U, #{J ∈ (univ : Finset (Fin n)).powersetCard ℓ | i ∈ J} := by
        calc ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ, #(U ∩ J)
            = ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ, ∑ i ∈ U, if i ∈ J then 1 else 0 := by
              refine sum_congr rfl fun J _ => ?_
              rw [← card_filter, inter_comm]
              congr 1
              ext i
              simp [and_comm]
          _ = ∑ i ∈ U, ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ, if i ∈ J then 1 else 0 :=
              sum_comm
          _ = ∑ i ∈ U, #{J ∈ (univ : Finset (Fin n)).powersetCard ℓ | i ∈ J} :=
              sum_congr rfl fun _ _ => (card_filter _ _).symm
      rw [h1, mul_sum]
      simp_rw [mul_card_filter_mem_powersetCard]
      rw [sum_const, smul_eq_mul, mul_comm]
    have hcardUR :
        (n : ℝ) * ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ, (#(U ∩ J) : ℝ) =
          (ℓ : ℝ) * (n.choose ℓ : ℝ) * (#U : ℝ) := by
      exact_mod_cast hcardU
    calc (n : ℝ) * ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
            (#(U ∩ J) : ℝ) * fourierCoeff f U ^ 2
        = ((n : ℝ) * ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ, (#(U ∩ J) : ℝ)) *
            fourierCoeff f U ^ 2 := by rw [← sum_mul, mul_assoc]
      _ = ((ℓ : ℝ) * (n.choose ℓ : ℝ) * (#U : ℝ)) * fourierCoeff f U ^ 2 := by rw [hcardUR]
      _ = (ℓ : ℝ) * (n.choose ℓ : ℝ) * ((#U : ℝ) * fourierCoeff f U ^ 2) := by ring
  have houtside := sum_outside_eq_two_pow_mul_sum_withFree
    (fun ρ => totalInfluence (fun x => f (ρ.fill x))) ℓ
  have hfill (J : Finset (Fin n)) (z : BitString n) :
      totalInfluence (fun x => f ((PartialAssignment.outside J z).fill x)) =
        totalInfluence (fun x => f (J.piecewise x z)) := by
    congr 1; funext x; rw [PartialAssignment.fill_outside]
  simp_rw [hfill] at houtside
  have hsum_z :
      ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
        𝔼 z : BitString n, totalInfluence (fun x => f (J.piecewise x z)) =
      (2 : ℝ) ^ ℓ / (2 : ℝ) ^ n *
        ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ, totalInfluence (fun x => f (ρ.fill x)) := by
    have hdiv (J : Finset (Fin n)) :
        𝔼 z : BitString n, totalInfluence (fun x => f (J.piecewise x z)) =
          (∑ z : BitString n, totalInfluence (fun x => f (J.piecewise x z))) / (2 : ℝ) ^ n := by
      rw [expect_eq_sum_div_card]
      simp
    simp_rw [hdiv, ← sum_div, houtside, div_mul_eq_mul_div]
  rw [hsum_z] at hsum_J
  have hWcard : (#(PartialAssignment.withFree (Fin n) ℓ) : ℝ) =
      (n.choose ℓ : ℝ) * (2 : ℝ) ^ (n - ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    push_cast
    rfl
  have hch_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓ
  have hpow_eq : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (n - ℓ) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hℓ]
  rw [expect_eq_sum_div_card, hWcard]
  have hstep :
      (n.choose ℓ : ℝ) * ((n : ℝ) *
        ((∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ, totalInfluence (fun x => f (ρ.fill x))) /
          ((n.choose ℓ : ℝ) * (2 : ℝ) ^ (n - ℓ)))) =
      (n.choose ℓ : ℝ) * ((ℓ : ℝ) * totalInfluence f) := by
    have hlhs :
        (n.choose ℓ : ℝ) * ((n : ℝ) *
          ((∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ, totalInfluence (fun x => f (ρ.fill x))) /
            ((n.choose ℓ : ℝ) * (2 : ℝ) ^ (n - ℓ)))) =
        (n : ℝ) * ((2 : ℝ) ^ ℓ / (2 : ℝ) ^ n *
          ∑ ρ ∈ PartialAssignment.withFree (Fin n) ℓ, totalInfluence (fun x => f (ρ.fill x))) := by
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h2nl : (2 : ℝ) ^ (n - ℓ) ≠ 0 := by positivity
      have hch : (n.choose ℓ : ℝ) ≠ 0 := hch_pos.ne'
      rw [← hpow_eq]
      field_simp
    rw [hlhs, hsum_J]
    ring
  exact mul_left_cancel₀ hch_pos.ne' hstep

end Cslib.BitString

/-! ### Part 2: Boppana (1997) tight `O_d((log s) ^ (d - 1))` `AC⁰` average sensitivity bound -/

namespace Cslib.Circuits.Boolean

open BitString Cslib.DecisionTree

namespace Unbounded

/-! #### Depth-preserving and AND/OR-cost-preserving constant propagation under a restriction -/

/-- Constant-propagated restriction of a program `p` under `ρ`: each gate that evaluates to a
constant under `ρ` is recorded as `some b` and replaced by a zero-cost dummy `.not (.input i₀)`,
preserving the gate count `g`, never increasing `andOrCost` or `wireDepthsWith andOrCost`. -/
private def restrictProgram {n g : ℕ} (i₀ : Fin n) (ρ : PartialAssignment (Fin n)) :
    Program signature n g → Program signature n g × (Wire n g → Option Bool)
  | .empty => (.empty, Wire.elim ρ Fin.elim0)
  | .gate p line =>
    let res := restrictProgram i₀ ρ p
    let p' := res.1
    let val := res.2
    let dummy : Line signature n _ := ⟨.not, fun _ => .input i₀⟩
    match line with
    | ⟨.not, wires⟩ =>
      match val (wires 0) with
      | some b => (p'.gate dummy, Wire.elim ρ (Fin.snoc (fun k => val (.gate k)) (some (!b))))
      | none => (p'.gate ⟨.not, wires⟩, Wire.elim ρ (Fin.snoc (fun k => val (.gate k)) none))
    | ⟨.and m, wires⟩ =>
      if ∃ a : Fin m, val (wires a) = some false then
        (p'.gate dummy, Wire.elim ρ (Fin.snoc (fun k => val (.gate k)) (some false)))
      else
        let live := (List.finRange m).filterMap fun a =>
          match val (wires a) with
          | none => some (wires a)
          | some _ => none
        match live with
        | [] => (p'.gate dummy, Wire.elim ρ (Fin.snoc (fun k => val (.gate k)) (some true)))
        | _ =>
          (p'.gate ⟨.and live.length, fun j => live.get j⟩,
            Wire.elim ρ (Fin.snoc (fun k => val (.gate k)) none))
    | ⟨.or m, wires⟩ =>
      if ∃ a : Fin m, val (wires a) = some true then
        (p'.gate dummy, Wire.elim ρ (Fin.snoc (fun k => val (.gate k)) (some true)))
      else
        let live := (List.finRange m).filterMap fun a =>
          match val (wires a) with
          | none => some (wires a)
          | some _ => none
        match live with
        | [] => (p'.gate dummy, Wire.elim ρ (Fin.snoc (fun k => val (.gate k)) (some false)))
        | _ =>
          (p'.gate ⟨.or live.length, fun j => live.get j⟩,
            Wire.elim ρ (Fin.snoc (fun k => val (.gate k)) none))

private theorem restrictProgram_step_lift {n g : ℕ} {ρ : PartialAssignment (Fin n)}
    {p p' : Program signature n g} {val : Wire n g → Option Bool}
    (h_cost : p'.cost andOrCost ≤ p.cost andOrCost)
    (h_some : ∀ (w : Wire n g) (b : Bool), val w = some b →
      ∀ x : BitString n, p.trace interpretation (ρ.fill x) w = b)
    (h_none : ∀ w : Wire n g, val w = none →
      (∀ x : BitString n, p'.trace interpretation x w = p.trace interpretation (ρ.fill x) w) ∧
      p'.wireDepthsWith andOrCost w ≤ p.wireDepthsWith andOrCost w)
    {line : Line signature n g} (l' : Line signature n g) (opt : Option Bool)
    (hl'_cost : andOrCost l'.op ≤ andOrCost line.op)
    (hl'_some : ∀ b, opt = some b → ∀ x,
      interpretation line.op (fun a => p.trace interpretation (ρ.fill x) (line.wires a)) = b)
    (hl'_none : opt = none →
      (∀ x, interpretation l'.op (fun a => p'.trace interpretation x (l'.wires a)) =
        interpretation line.op (fun a => p.trace interpretation (ρ.fill x) (line.wires a))) ∧
      l'.depthWith andOrCost (p'.wireDepthsWith andOrCost) ≤
        line.depthWith andOrCost (p.wireDepthsWith andOrCost)) :
    let val' := Wire.elim ρ (Fin.snoc (fun k => val (.gate k)) opt)
    (∀ i : Fin n, val' (.input i) = ρ i) ∧
    (p'.gate l').cost andOrCost ≤ (p.gate line).cost andOrCost ∧
    (∀ (w : Wire n (g + 1)) (b : Bool), val' w = some b →
      ∀ x : BitString n, (p.gate line).trace interpretation (ρ.fill x) w = b) ∧
    (∀ w : Wire n (g + 1), val' w = none →
      (∀ x : BitString n, (p'.gate l').trace interpretation x w =
        (p.gate line).trace interpretation (ρ.fill x) w) ∧
      (p'.gate l').wireDepthsWith andOrCost w ≤
        (p.gate line).wireDepthsWith andOrCost w) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [Program.cost_gate]
    omega
  · intro w b hb x
    cases w with
    | input i =>
      simp only [Wire.elim_input] at hb
      exact PartialAssignment.fill_of_eq_some hb x
    | gate k =>
      induction k using Fin.lastCases with
      | last =>
        simp only [Wire.elim_gate, Fin.snoc_last] at hb
        rw [Program.trace_gate_last]
        exact hl'_some b hb x
      | cast k =>
        simp only [Wire.elim_gate, Fin.snoc_castSucc] at hb
        change (p.gate line).eval interpretation (ρ.fill x) k.castSucc = b
        rw [Program.eval_gate_castSucc]
        exact h_some (.gate k) b hb x
  · intro w hw
    cases w with
    | input i =>
      simp only [Wire.elim_input] at hw
      exact ⟨fun x => (PartialAssignment.fill_of_eq_none hw x).symm, le_rfl⟩
    | gate k =>
      induction k using Fin.lastCases with
      | last =>
        simp only [Wire.elim_gate, Fin.snoc_last] at hw
        obtain ⟨hev, hdep⟩ := hl'_none hw
        refine ⟨fun x => ?_, ?_⟩
        · rw [Program.trace_gate_last, Program.trace_gate_last]
          exact hev x
        · simp only [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
          exact hdep
      | cast k =>
        simp only [Wire.elim_gate, Fin.snoc_castSucc] at hw
        obtain ⟨hev, hdep⟩ := h_none (.gate k) hw
        refine ⟨fun x => ?_, ?_⟩
        · change (p'.gate l').eval interpretation x k.castSucc =
            (p.gate line).eval interpretation (ρ.fill x) k.castSucc
          rw [Program.eval_gate_castSucc, Program.eval_gate_castSucc]
          exact hev x
        · simpa only [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_castSucc]
            using hdep

private theorem mem_filterMap_live {n g m : ℕ} {val : Wire n g → Option Bool}
    {wires : Fin m → Wire n g} {w : Wire n g}
    (hw : w ∈ (List.finRange m).filterMap fun a =>
      match val (wires a) with | none => some (wires a) | some _ => none) :
    ∃ a : Fin m, wires a = w ∧ val (wires a) = none := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.1 hw
  cases hva : val (wires a) with
  | none => rw [hva] at ha; exact ⟨a, Option.some.inj ha, hva⟩
  | some _ => rw [hva] at ha; cases ha

private theorem depthWith_live_le {n g m : ℕ} {p p' : Program signature n g}
    {val : Wire n g → Option Bool} {wires : Fin m → Wire n g} {live : List (Wire n g)}
    {l' l : Line signature n g} (hop : andOrCost l'.op = andOrCost l.op)
    (h_none : ∀ w : Wire n g, val w = none →
      p'.wireDepthsWith andOrCost w ≤ p.wireDepthsWith andOrCost w)
    (hlive : live = (List.finRange m).filterMap fun a =>
      match val (wires a) with | none => some (wires a) | some _ => none)
    (hw' : ∀ j, l'.wires j ∈ live) (hw₀ : ∀ a : Fin m, ∃ b, l.wires b = wires a) :
    l'.depthWith andOrCost (p'.wireDepthsWith andOrCost) ≤
      l.depthWith andOrCost (p.wireDepthsWith andOrCost) := by
  rw [Line.depthWith_eq_sup, Line.depthWith_eq_sup, hop]
  refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) _
  obtain ⟨a, haw, hva⟩ := mem_filterMap_live (hlive ▸ hw' j)
  obtain ⟨b, hb⟩ := hw₀ a
  rw [← haw]
  exact (h_none (wires a) hva).trans <| by
    rw [← hb]
    exact Finset.le_sup (f := fun b => p.wireDepthsWith andOrCost (l.wires b)) (mem_univ b)

private theorem restrictProgram_spec {n g : ℕ} (i₀ : Fin n) (ρ : PartialAssignment (Fin n))
    (p : Program signature n g) :
    let p' := (restrictProgram i₀ ρ p).1
    let val := (restrictProgram i₀ ρ p).2
    (∀ i : Fin n, val (.input i) = ρ i) ∧
    p'.cost andOrCost ≤ p.cost andOrCost ∧
    (∀ (w : Wire n g) (b : Bool), val w = some b →
      ∀ x : BitString n, p.trace interpretation (ρ.fill x) w = b) ∧
    (∀ w : Wire n g, val w = none →
      (∀ x : BitString n, p'.trace interpretation x w = p.trace interpretation (ρ.fill x) w) ∧
      p'.wireDepthsWith andOrCost w ≤ p.wireDepthsWith andOrCost w) := by
  induction p with
  | empty =>
    refine ⟨fun _ => rfl, le_rfl, ?_, ?_⟩
    · intro w b hb x
      cases w with
      | input i =>
        simp only [restrictProgram, Wire.elim_input] at hb
        exact PartialAssignment.fill_of_eq_some hb x
      | gate k => exact k.elim0
    · intro w hw
      cases w with
      | input i =>
        simp only [restrictProgram, Wire.elim_input] at hw
        exact ⟨fun x => (PartialAssignment.fill_of_eq_none hw x).symm, le_rfl⟩
      | gate k => exact k.elim0
  | @gate g p line ih =>
    obtain ⟨-, h_cost, h_some, h_none⟩ := ih
    set p' := (restrictProgram i₀ ρ p).1
    set val := (restrictProgram i₀ ρ p).2
    have hstep := @restrictProgram_step_lift n g ρ p p' val h_cost h_some h_none line
    rcases line with ⟨op, wires⟩
    cases op with
    | not =>
      dsimp only [restrictProgram]
      cases hval0 : (restrictProgram i₀ ρ p).2 (wires 0) with
      | some b =>
        refine hstep ⟨.not, fun _ => .input i₀⟩ (some (!b)) le_rfl (fun b' hb' x => ?_)
          (fun h => by cases h)
        cases hb'
        simp only [interpretation_not, h_some (wires 0) b hval0 x]
      | none =>
        refine hstep ⟨.not, wires⟩ none le_rfl (fun _ h => by cases h) (fun _ => ?_)
        obtain ⟨hev, hdep⟩ := h_none (wires 0) hval0
        refine ⟨fun x => by simp only [interpretation_not, hev x], ?_⟩
        rw [Line.depthWith_eq_sup, Line.depthWith_eq_sup]
        refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) _
        have ha : a = 0 := Subsingleton.elim a 0
        subst ha
        exact hdep.trans (Finset.le_sup (f := fun a => p.wireDepthsWith andOrCost (wires a))
          (mem_univ 0))
    | and m =>
      dsimp only [restrictProgram]
      split_ifs with hfalse
      · refine hstep ⟨.not, fun _ => .input i₀⟩ (some false) (by simp [andOrCost])
          (fun b' hb' x => ?_) (fun h => by cases h)
        cases hb'
        obtain ⟨a₀, ha₀⟩ := hfalse
        rw [interpretation_and, decide_eq_false_iff_not]
        intro hall
        have := hall a₀
        rw [h_some (wires a₀) false ha₀ x] at this
        cases this
      · push Not at hfalse
        set live := (List.finRange m).filterMap fun a =>
          match val (wires a) with | none => some (wires a) | some _ => none
        have hall_true_iff (x : BitString n) :
            (∀ a : Fin m, p.trace interpretation (ρ.fill x) (wires a) = true) ↔
              ∀ w ∈ live, p'.trace interpretation x w = true := by
          refine ⟨fun hall w hw => ?_, fun hall a => ?_⟩
          · obtain ⟨a, haw, hva⟩ := mem_filterMap_live hw
            rw [← haw, (h_none (wires a) hva).1 x]
            exact hall a
          · cases hva : val (wires a) with
            | some b =>
              cases b with
              | false => exact absurd hva (hfalse a)
              | true => exact h_some (wires a) true hva x
            | none =>
              rw [← (h_none (wires a) hva).1 x]
              exact hall _ (List.mem_filterMap.2 ⟨a, List.mem_finRange a, by rw [hva]⟩)
        cases hlive : live with
        | nil =>
          refine hstep ⟨.not, fun _ => .input i₀⟩ (some true) (by simp [andOrCost])
            (fun b' hb' x => ?_) (fun h => by cases h)
          cases hb'
          simp [interpretation_and, hall_true_iff x, hlive]
        | cons w₀ ws =>
          refine hstep ⟨.and (w₀ :: ws).length, fun j => (w₀ :: ws).get j⟩ none
            (by simp [andOrCost]) (fun _ h => by cases h) (fun _ => ⟨fun x => ?_, ?_⟩)
          · dsimp only
            rw [interpretation_and, interpretation_and, Bool.eq_iff_iff, decide_eq_true_eq,
              decide_eq_true_eq, hall_true_iff x, hlive]
            exact ⟨fun h w hw => let ⟨j, hj⟩ := List.get_of_mem hw; hj ▸ h j,
              fun h j => h _ (List.get_mem _ j)⟩
          · exact depthWith_live_le rfl (fun w hw => (h_none w hw).2) hlive.symm
              (fun j => List.get_mem _ j) (fun a => ⟨a, rfl⟩)
    | or m =>
      dsimp only [restrictProgram]
      split_ifs with htrue
      · refine hstep ⟨.not, fun _ => .input i₀⟩ (some true) (by simp [andOrCost])
          (fun b' hb' x => ?_) (fun h => by cases h)
        cases hb'
        obtain ⟨a₀, ha₀⟩ := htrue
        rw [interpretation_or, decide_eq_true_eq]
        exact ⟨a₀, h_some (wires a₀) true ha₀ x⟩
      · push Not at htrue
        set live := (List.finRange m).filterMap fun a =>
          match val (wires a) with | none => some (wires a) | some _ => none
        have hex_true_iff (x : BitString n) :
            (∃ a : Fin m, p.trace interpretation (ρ.fill x) (wires a) = true) ↔
              ∃ w ∈ live, p'.trace interpretation x w = true := by
          refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨w, hw, hwx⟩ => ?_⟩
          · cases hva : val (wires a) with
            | some b =>
              cases b with
              | true => exact absurd hva (htrue a)
              | false => rw [h_some (wires a) false hva x] at ha; cases ha
            | none =>
              exact ⟨wires a, List.mem_filterMap.2 ⟨a, List.mem_finRange a, by rw [hva]⟩,
                by rw [(h_none (wires a) hva).1 x]; exact ha⟩
          · obtain ⟨a, haw, hva⟩ := mem_filterMap_live hw
            rw [← haw, (h_none (wires a) hva).1 x] at hwx
            exact ⟨a, hwx⟩
        cases hlive : live with
        | nil =>
          refine hstep ⟨.not, fun _ => .input i₀⟩ (some false) (by simp [andOrCost])
            (fun b' hb' x => ?_) (fun h => by cases h)
          cases hb'
          simp [interpretation_or, hex_true_iff x, hlive]
        | cons w₀ ws =>
          refine hstep ⟨.or (w₀ :: ws).length, fun j => (w₀ :: ws).get j⟩ none
            (by simp [andOrCost]) (fun _ h => by cases h) (fun _ => ⟨fun x => ?_, ?_⟩)
          · dsimp only
            rw [interpretation_or, interpretation_or, Bool.eq_iff_iff, decide_eq_true_eq,
              decide_eq_true_eq, hex_true_iff x, hlive]
            exact ⟨fun ⟨j, hj⟩ => ⟨_, List.get_mem _ j, hj⟩,
              fun ⟨w, hw, hwx⟩ => let ⟨j, hj⟩ := List.get_of_mem hw; ⟨j, hj.symm ▸ hwx⟩⟩
          · exact depthWith_live_le rfl (fun w hw => (h_none w hw).2) hlive.symm
              (fun j => List.get_mem _ j) (fun a => ⟨a, rfl⟩)

/-- Restricting a circuit by `ρ` either makes it constant (total influence `0`) or produces a
circuit computing `f ∘ ρ.fill` with no larger AND/OR depth and no more AND/OR gates. -/
private theorem exists_const_or_circuit_comp_fill {n d G : ℕ} (hn : 0 < n)
    {f : BooleanFunction n} {C : Circuit signature n 1}
    (hC : C.Computes interpretation (single f))
    (hd : C.depthWith andOrCost ≤ d) (hG : C.program.cost andOrCost ≤ G)
    (ρ : PartialAssignment (Fin n)) :
    (∃ b : Bool, ∀ x, f (ρ.fill x) = b) ∨
      ∃ C' : Circuit signature n 1,
        C'.Computes interpretation (single fun x => f (ρ.fill x)) ∧
        C'.depthWith andOrCost ≤ d ∧ C'.program.cost andOrCost ≤ G := by
  have ⟨_, hcost, hsome, hnone⟩ := restrictProgram_spec ⟨0, hn⟩ ρ C.program
  set res := restrictProgram ⟨0, hn⟩ ρ C.program
  have hval (x : BitString n) : C.program.trace interpretation (ρ.fill x) (C.outputs 0) =
      f (ρ.fill x) := congrFun (hC (ρ.fill x)) 0
  cases hopt : res.2 (C.outputs 0) with
  | some b =>
    exact Or.inl ⟨b, fun x => (hval x).symm.trans (hsome (C.outputs 0) b hopt x)⟩
  | none =>
    obtain ⟨hev, hdep⟩ := hnone (C.outputs 0) hopt
    refine Or.inr ⟨⟨res.1, C.outputs⟩, fun x => funext fun j => ?_, ?_, hcost.trans hG⟩
    · rw [Subsingleton.elim j 0]
      exact (hev x).trans (hval x)
    · rw [Circuit.depthWith_le_iff]
      intro j
      rw [Subsingleton.elim j 0]
      exact hdep.trans ((C.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans hd)

/-! #### Shallow-layer total influence bound (`≤ 2 * s`) and `d ≤ 1` base case -/

/-- If every gate of AND/OR depth at most `j` is `s`-shallow under `ρ` (`s ≥ 2`), then every wire
of AND/OR depth at most `j + 1` computes, under `ρ`, a function of total influence at most `2 * s`.
-/
private theorem totalInfluence_fill_le_two_mul_of_shallow {n g s j : ℕ}
    {p : Program signature n g} {ρ : PartialAssignment (Fin n)} (hs : 2 ≤ s)
    (h : ∀ k, p.depthsWith andOrCost k ≤ j →
      Shallow s ρ fun x => p.eval interpretation x k)
    (w : Wire n g) (hw : p.wireDepthsWith andOrCost w ≤ j + 1) :
    totalInfluence (fun x => signVal (p.trace interpretation (ρ.fill x) w)) ≤ 2 * (s : ℝ) := by
  refine p.wire_induction
    (P := fun w => p.wireDepthsWith andOrCost w ≤ j + 1 →
      totalInfluence (fun x => signVal (p.trace interpretation (ρ.fill x) w)) ≤ 2 * (s : ℝ))
    (fun i _ => ?_) (fun k ih hk => ?_) w hw
  · obtain ⟨t, ht, htd⟩ := (shallow_proj hs ρ i).exists_tree
    have hfun : (fun x => signVal (p.trace interpretation (ρ.fill x) (.input i))) =
        fun x => signVal (t.eval x) := funext fun x => by simp [ht x]
    rw [hfun]
    have hle := DecisionTree.totalInfluence_le_depth id t
    dsimp only [id] at hle
    cast_linarith [hle, htd]
  · by_cases hop : (p.lines k).op = .not
    · have hneg : (fun x => signVal (p.trace interpretation (ρ.fill x) (.gate k))) =
          fun x => signVal (!(p.trace interpretation (ρ.fill x)
            ((p.lines k).wires ⟨0, by simp [hop]⟩))) :=
        funext fun x => congrArg signVal <|
          (p.trace_gate interpretation (ρ.fill x) k).trans
            (interpretation_of_op_eq_not hop (p.trace interpretation (ρ.fill x)))
      rw [hneg, totalInfluence_signVal_not]
      exact ih _ ((Nat.le_add_right _ _).trans
        ((p.wireDepthsWith_lines_add_le andOrCost k _).trans hk))
    · have hargs : ∀ a : Fin (p.lines k).op.arity,
          Shallow s ρ fun x => p.trace interpretation x ((p.lines k).wires a) := fun a => by
        have hlt := p.wireDepthsWith_lines_add_le andOrCost k a
        rw [andOrCost_eq_one_of_ne_not hop] at hlt
        rw [Program.wireDepthsWith_gateWire] at hk
        exact shallow_trace_of_forall_ne_not hs (fun k' _ hk' => h k' hk') _ (by omega)
      obtain ⟨D, b, hD, heval⟩ := exists_dnf_of_shallow hop hargs
      have hfun : (fun x => signVal (p.trace interpretation (ρ.fill x) (.gate k))) =
          fun x => signVal (D.eval x != b) := funext fun x => congrArg signVal <| by
        rw [p.trace_gate, heval x]
        cases b <;> simp
      have hdnf : totalInfluence (fun x => signVal (D.eval x)) ≤ 2 * (s : ℝ) :=
        totalInfluence_dnf_le_two_mul D fun t ht =>
          (List.toFinset_card_le _).trans <| by
            rw [List.length_map]
            exact (hD t ht).1.le
      rw [hfun]
      cases b with
      | false => simpa only [Bool.bne_false] using hdnf
      | true => simpa only [Bool.bne_true, totalInfluence_signVal_not] using hdnf

/-- **Depth-1 `AC⁰` average sensitivity bound**: every Boolean function computed by a circuit of
AND/OR depth at most `1` (negations free) has total influence at most `2` [Boppana1997]. -/
theorem totalInfluence_le_two_of_depthWith_le_one {n : ℕ} {f : BooleanFunction n}
    {C : Circuit signature n 1}
    (hC : C.Computes interpretation (single f)) (hd : C.depthWith andOrCost ≤ 1) :
    totalInfluence (fun x => signVal (f x)) ≤ 2 := by
  have h0 : ∀ k, C.program.depthsWith andOrCost k ≤ 0 →
      Shallow 2 PartialAssignment.empty fun x => C.program.eval interpretation x k :=
    fun k hk => shallow_two_trace_of_wireDepthsWith_eq_zero _ (.gate k) (Nat.le_zero.1 hk)
  have htrace : ∀ w : Wire n C.size, C.program.wireDepthsWith andOrCost w ≤ 1 →
      totalInfluence (fun x => signVal (C.program.trace interpretation x w)) ≤ 2 := by
    intro w hw
    refine C.program.wire_induction
      (P := fun w => C.program.wireDepthsWith andOrCost w ≤ 1 →
        totalInfluence (fun x => signVal (C.program.trace interpretation x w)) ≤ 2)
      (fun i _ => ?_) (fun k ih hk => ?_) w hw
    · have hle := DecisionTree.totalInfluence_le_depth id
        (DecisionTree.node i (.leaf false) (.leaf true))
      have heq : (fun x : BitString n => signVal (C.program.trace interpretation x (.input i))) =
          fun x => signVal ((DecisionTree.node i (.leaf false) (.leaf true)).eval x) :=
        funext fun x => by cases hxi : x i <;> simp [hxi]
      rw [heq]
      exact hle.trans (by simp)
    · by_cases hop : (C.program.lines k).op = .not
      · have hneg : (fun x => signVal (C.program.trace interpretation x (.gate k))) =
            fun x => signVal (!(C.program.trace interpretation x
              ((C.program.lines k).wires ⟨0, by simp [hop]⟩))) :=
          funext fun x => congrArg signVal <|
            (C.program.trace_gate interpretation x k).trans
              (interpretation_of_op_eq_not hop (C.program.trace interpretation x))
        rw [hneg, totalInfluence_signVal_not]
        exact ih _ ((Nat.le_add_right _ _).trans
          ((C.program.wireDepthsWith_lines_add_le andOrCost k _).trans hk))
      · have hargs : ∀ a : Fin (C.program.lines k).op.arity,
            Shallow 2 PartialAssignment.empty fun x =>
              C.program.trace interpretation x ((C.program.lines k).wires a) := fun a => by
          have hlt := C.program.wireDepthsWith_lines_add_le andOrCost k a
          rw [andOrCost_eq_one_of_ne_not hop] at hlt
          rw [Program.wireDepthsWith_gateWire] at hk
          exact shallow_two_trace_of_wireDepthsWith_eq_zero _ _ (by omega)
        obtain ⟨D, b, hD, heval⟩ := exists_dnf_of_shallow hop hargs
        have hfun : (fun x => signVal (C.program.trace interpretation x (.gate k))) =
            fun x => signVal (D.eval x != b) := funext fun x => congrArg signVal <| by
          rw [C.program.trace_gate]
          have hv := heval x
          simp only [PartialAssignment.fill_empty] at hv
          rw [hv]
          cases b <;> simp
        have hdnf : totalInfluence (fun x => signVal (D.eval x)) ≤ 2 := by
          simpa using totalInfluence_dnf_le_two_mul D (w := 1) fun t ht =>
            (List.toFinset_card_le _).trans <| by
              rw [List.length_map]
              have := (hD t ht).1
              omega
        rw [hfun]
        cases b with
        | false => simpa only [Bool.bne_false] using hdnf
        | true => simpa only [Bool.bne_true, totalInfluence_signVal_not] using hdnf
  have hf : f = fun x => C.program.trace interpretation x (C.outputs 0) :=
    funext fun x => (congrFun (hC x) 0).symm
  rw [hf]
  exact htrace (C.outputs 0) ((C.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans hd)

/-! #### Elementary exponent lemma for Boppana's bootstrap -/

private theorem nat_le_mul_two_pow_div (t m : ℕ) (hm : 0 < m) : t ≤ m * 2 ^ (t / m) := by
  have hlt : t < (t / m + 1) * m := by
    have h1 := Nat.div_add_mod t m
    have h2 := Nat.mod_lt t hm
    nlinarith
  have hpow : t / m + 1 ≤ 2 ^ (t / m) := Nat.lt_two_pow_self
  exact (Nat.le_of_lt hlt).trans ((Nat.mul_le_mul_right m hpow).trans_eq (mul_comm _ _))

private theorem boppana_bootstrap_pow_bound {d G : ℕ} (hd2 : 2 ≤ d) :
    let W := Nat.clog 2 (G + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7
    let s := 2 * W
    68 * G * (16 * s + 1) ^ (d - 2) ≤ 2 ^ s := by
  intro W s
  have hG : 68 * G ≤ 2 ^ (Nat.clog 2 (G + 4) + 7) := by
    have hc : G + 4 ≤ 2 ^ Nat.clog 2 (G + 4) := Nat.le_pow_clog one_lt_two _
    rw [pow_add]
    calc 68 * G ≤ 128 * (G + 4) := by omega
      _ ≤ 128 * 2 ^ Nat.clog 2 (G + 4) := Nat.mul_le_mul_left 128 hc
      _ = 2 ^ Nat.clog 2 (G + 4) * 2 ^ 7 := by ring
  have hbase : 16 * s + 1 ≤ (32 * d) * 2 ^ ((16 * s + 1) / (32 * d)) :=
    nat_le_mul_two_pow_div (16 * s + 1) (32 * d) (by omega)
  have hdiv : (d - 2) * ((16 * s + 1) / (32 * d)) ≤ W := by
    have hmul : 32 * ((d - 2) * ((16 * s + 1) / (32 * d))) ≤ 32 * W + 1 := by
      calc 32 * ((d - 2) * ((16 * s + 1) / (32 * d)))
          ≤ 32 * (d * ((16 * s + 1) / (32 * d))) :=
            Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right _ (Nat.sub_le d 2))
        _ = (32 * d) * ((16 * s + 1) / (32 * d)) := by ring
        _ ≤ 16 * s + 1 := Nat.mul_div_le (16 * s + 1) (32 * d)
        _ = 32 * W + 1 := by dsimp only [s]; ring
    omega
  have hpow2 : (16 * s + 1) ^ (d - 2) ≤ 2 ^ ((d - 2) * Nat.clog 2 (32 * d) + W) := by
    calc (16 * s + 1) ^ (d - 2)
        ≤ ((32 * d) * 2 ^ ((16 * s + 1) / (32 * d))) ^ (d - 2) :=
          Nat.pow_le_pow_left hbase (d - 2)
      _ = (32 * d) ^ (d - 2) * 2 ^ ((d - 2) * ((16 * s + 1) / (32 * d))) := by
          rw [mul_pow, ← pow_mul, mul_comm _ (d - 2)]
      _ ≤ (2 ^ Nat.clog 2 (32 * d)) ^ (d - 2) * 2 ^ W :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _)
            (Nat.pow_le_pow_right (by decide) hdiv)
      _ = 2 ^ ((d - 2) * Nat.clog 2 (32 * d) + W) := by
          rw [← pow_mul, ← pow_add, mul_comm _ (d - 2)]
  calc 68 * G * (16 * s + 1) ^ (d - 2)
      ≤ 2 ^ (Nat.clog 2 (G + 4) + 7) * 2 ^ ((d - 2) * Nat.clog 2 (32 * d) + W) :=
        Nat.mul_le_mul hG hpow2
    _ = 2 ^ s := by
        rw [← pow_add]
        congr 1
        dsimp only [s, W]
        ring

private theorem totalInfluence_signVal_le_n {n : ℕ} (f : BooleanFunction n) :
    totalInfluence (fun x => signVal (f x)) ≤ n := by
  rw [totalInfluence_signVal]
  refine expect_le univ_nonempty fun x _ => ?_
  have hcard : #{i : Fin n | f (update x i (!x i)) ≠ f x} ≤ n :=
    (card_filter_le _ _).trans (by simp)
  exact_mod_cast hcard

/-- **Boppana's (1997) tight `n`-independent `AC⁰` average sensitivity bound (AND/OR depth and
AND/OR gate count, negations free)** [Boppana1997, Section 3]: every `n`-bit Boolean function
computed by a circuit `C` over the unbounded fan-in `{¬, ∧, ∨}` basis of AND/OR depth at most `d`
and AND/OR gate count `G = C.program.cost andOrCost` has total influence at most
`8 * 34 ^ (d - 1) * (⌈log₂ (G + 4)⌉ + (d - 2) * ⌈log₂ (32 * d)⌉ + 7) ^ (d - 1)`,
matching Boppana's optimal `O_d((log G) ^ (d - 1))` exponent with `n`-independent constants even
when `.not` gates are unrestricted (the `d`-only term `(d - 2) * ⌈log₂ (32 * d)⌉` is from the
single-width bootstrap). -/
theorem totalInfluence_le_of_computes_of_depthWith_le {n d : ℕ} {f : BooleanFunction n}
    {C : Circuit signature n 1}
    (hC : C.Computes interpretation (single f)) (hd : C.depthWith andOrCost ≤ d) :
    totalInfluence (fun x => signVal (f x)) ≤
      8 * (34 : ℝ) ^ (d - 1) *
        ((Nat.clog 2 (C.program.cost andOrCost + 4) +
          (d - 2) * Nat.clog 2 (32 * d) + 7 : ℕ) : ℝ) ^ (d - 1) := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · have hd' : C.depthWith andOrCost ≤ 1 := by omega
    have h2 := totalInfluence_le_two_of_depthWith_le_one hC hd'
    have hsub : d - 1 = 0 := by omega
    rw [hsub, pow_zero, pow_zero, mul_one, mul_one]
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have h0 : totalInfluence (fun x : BitString 0 => signVal (f x)) = 0 := by
        simp [totalInfluence]
      rw [h0]
      positivity
    · set G : ℕ := C.program.cost andOrCost
      set W : ℕ := Nat.clog 2 (G + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7
      set s : ℕ := 2 * W
      set A : ℕ := 17 * (16 * s + 1) ^ (d - 2)
      have hW_ge : 7 ≤ W := Nat.le_add_left 7 _
      have hs2 : 2 ≤ s := by omega
      have hA_pos : 0 < A := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
      have h8As : (8 * A * s : ℝ) ≤ 8 * (34 : ℝ) ^ (d - 1) * (W : ℝ) ^ (d - 1) := by
        have h16 : 16 * s + 1 ≤ 34 * W := by dsimp only [s]; omega
        have hnat : 8 * A * s ≤ 8 * 34 ^ (d - 1) * W ^ (d - 1) := by
          calc 8 * A * s = 8 * (17 * (16 * s + 1) ^ (d - 2)) * (2 * W) := rfl
            _ = 8 * (34 * W) * (16 * s + 1) ^ (d - 2) := by ring
            _ ≤ 8 * (34 * W) * (34 * W) ^ (d - 2) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h16 (d - 2))
            _ = 8 * (34 * W) ^ (d - 1) := by
                rw [mul_assoc, ← pow_succ', show d - 2 + 1 = d - 1 by omega]
            _ = 8 * 34 ^ (d - 1) * W ^ (d - 1) := by rw [mul_pow, mul_assoc]
        exact_mod_cast hnat
      -- Small `n`: `I[f] ≤ n < s * A ≤ 8 * A * s`
      by_cases hn_small : n / 17 < s * (16 * s + 1) ^ (d - 2)
      · have hn_lt : n < 17 * (s * (16 * s + 1) ^ (d - 2)) := by
          have := Nat.div_add_mod n 17
          have := Nat.mod_lt n (by decide : 0 < 17)
          nlinarith
        have hle_nat : n ≤ 8 * A * s := by
          have : 17 * (s * (16 * s + 1) ^ (d - 2)) = A * s := by dsimp only [A]; ring
          nlinarith
        exact (totalInfluence_signVal_le_n f).trans ((by exact_mod_cast hle_nat : (n : ℝ) ≤ _).trans
          h8As)
      · -- Large `n`: Boppana's finite fixed-point bootstrap on `M(n, d, G)`
        push Not at hn_small
        classical
        let S_fn : Finset (BooleanFunction n) :=
          univ.filter fun g => ∃ C' : Circuit signature n 1,
            C'.Computes interpretation (single g) ∧
            C'.depthWith andOrCost ≤ d ∧ C'.program.cost andOrCost ≤ G
        have hf_mem : f ∈ S_fn := mem_filter.2 ⟨mem_univ f, C, hC, hd, le_rfl⟩
        obtain ⟨gstar, hgstar_mem, hgstar_max⟩ :=
          exists_max_image S_fn (fun g => totalInfluence fun x => signVal (g x)) ⟨f, hf_mem⟩
        set M : ℝ := totalInfluence fun x => signVal (gstar x)
        have hM_nonneg : 0 ≤ M := totalInfluence_nonneg _
        obtain ⟨C', hC'_comp, hC'_dep, hC'_cost⟩ := (mem_filter.1 hgstar_mem).2
        set ℓ : ℕ := n / 17 / (16 * s + 1) ^ (d - 2)
        have hℓ_eq : ℓ = n / A := by
          dsimp only [ℓ, A]
          rw [Nat.div_div_eq_div_mul]
        have hsℓ : s ≤ ℓ := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).2 hn_small
        have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by omega) hsℓ
        have hℓn : ℓ ≤ n := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
        have hn_le_2Aℓ : n ≤ 2 * A * ℓ := by
          have h1 : n < A * (ℓ + 1) := by
            rw [hℓ_eq]
            exact Nat.lt_mul_div_succ n hA_pos
          have h2 : ℓ + 1 ≤ 2 * ℓ := by omega
          calc n ≤ A * (ℓ + 1) := h1.le
            _ ≤ A * (2 * ℓ) := Nat.mul_le_mul_left A h2
            _ = 2 * A * ℓ := by ring
        -- Apply Håstad's free-negation switching lemma one stage early (`i = d - 2`)
        let bad : Finset (PartialAssignment (Fin n)) :=
          (PartialAssignment.withFree (Fin n) ℓ).filter fun ρ =>
            ∃ k, C'.program.depthsWith andOrCost k ≤ d - 2 + 1 ∧
              ¬ Shallow s ρ fun x => C'.program.eval interpretation x k
        have hbad : 2 ^ s * bad.card ≤ G * #(PartialAssignment.withFree (Fin n) ℓ) := by
          have hsw := two_pow_mul_card_filter_exists_not_shallow_le_depthWith
            (p := C'.program) hs2 hn_small (d - 2) le_rfl
          have hGcard : #{k | (C'.program.lines k).op ≠ .not ∧
              C'.program.depthsWith andOrCost k ≤ d - 2 + 1} ≤ G := by
            have hsub : #{k | (C'.program.lines k).op ≠ .not ∧
                C'.program.depthsWith andOrCost k ≤ d - 2 + 1} ≤
                #{k | (C'.program.lines k).op ≠ .not} :=
              card_le_card fun k hk => mem_filter.2 ⟨mem_univ k, (mem_filter.1 hk).2.1⟩
            rw [← cost_andOrCost_eq_card] at hsub
            exact hsub.trans hC'_cost
          exact hsw.trans (Nat.mul_le_mul_right _ hGcard)
        -- Pointwise influence bound for every `ρ ∈ withFree (Fin n) ℓ`
        have hpt (ρ : PartialAssignment (Fin n))
            (hρ : ρ ∈ PartialAssignment.withFree (Fin n) ℓ) :
            totalInfluence (fun x => signVal (gstar (ρ.fill x))) ≤
              2 * (s : ℝ) + if ρ ∈ bad then M else 0 := by
          by_cases hρb : ρ ∈ bad
          · rw [ite_eq_left hρb]
            have hleM : totalInfluence (fun x => signVal (gstar (ρ.fill x))) ≤ M := by
              rcases exists_const_or_circuit_comp_fill hn0 hC'_comp hC'_dep hC'_cost ρ with
                ⟨b, hb⟩ | ⟨C'', hC''_comp, hC''_dep, hC''_cost⟩
              · have hzero : totalInfluence (fun x => signVal (gstar (ρ.fill x))) = 0 := by
                  rw [totalInfluence_signVal]
                  have h0 (x : BitString n) :
                      #{i : Fin n | gstar (ρ.fill (update x i (!x i))) ≠ gstar (ρ.fill x)} = 0 := by
                    simp [hb]
                  simp [h0]
                linarith
              · exact hgstar_max _ (mem_filter.2 ⟨mem_univ _, C'', hC''_comp, hC''_dep, hC''_cost⟩)
            linarith [show (0 : ℝ) ≤ 2 * (s : ℝ) by positivity]
          · rw [ite_eq_right hρb, add_zero]
            have hgood : ∀ k, C'.program.depthsWith andOrCost k ≤ d - 2 + 1 →
                Shallow s ρ fun x => C'.program.eval interpretation x k := by
              intro k hk
              by_contra hdeep
              exact hρb (mem_filter.2 ⟨hρ, k, hk, hdeep⟩)
            have hg_eq : (fun x => signVal (gstar (ρ.fill x))) =
                fun x => signVal (C'.program.trace interpretation (ρ.fill x) (C'.outputs 0)) :=
              funext fun x => congrArg signVal (congrFun (hC'_comp (ρ.fill x)) 0).symm
            rw [hg_eq]
            have hout_dep : C'.program.wireDepthsWith andOrCost (C'.outputs 0) ≤
                (d - 2 + 1) + 1 := by
              have := (C'.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans hC'_dep
              omega
            exact totalInfluence_fill_le_two_mul_of_shallow hs2 hgood (C'.outputs 0) hout_dep
        -- Average over `withFree (Fin n) ℓ` and close the bootstrap
        have hW_ne : (PartialAssignment.withFree (Fin n) ℓ).Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro hempty
          have hcard := PartialAssignment.card_withFree (ι := Fin n) ℓ
          rw [hempty, card_empty, Fintype.card_fin] at hcard
          have hpos : 0 < n.choose ℓ * 2 ^ (n - ℓ) :=
            Nat.mul_pos (Nat.choose_pos hℓn) (Nat.pow_pos (by decide))
          omega
        have hexp_le :
            𝔼 ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
                totalInfluence (fun x => signVal (gstar (ρ.fill x))) ≤
              2 * (s : ℝ) + ((bad.card : ℝ) / #(PartialAssignment.withFree (Fin n) ℓ)) * M := by
          calc 𝔼 ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
                  totalInfluence (fun x => signVal (gstar (ρ.fill x)))
              ≤ 𝔼 ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
                  (2 * (s : ℝ) + if ρ ∈ bad then M else 0) :=
                expect_le_expect hpt
            _ = 2 * (s : ℝ) + 𝔼 ρ ∈ PartialAssignment.withFree (Fin n) ℓ,
                  (if ρ ∈ bad then M else 0) := by
                rw [expect_add_distrib, expect_const hW_ne]
            _ = 2 * (s : ℝ) + ((bad.card : ℝ) / #(PartialAssignment.withFree (Fin n) ℓ)) * M := by
                rw [expect_eq_sum_div_card, sum_ite, sum_const_zero, add_zero, sum_const,
                  nsmul_eq_mul, mul_div_right_comm]
                have hfilt : (PartialAssignment.withFree (Fin n) ℓ).filter (· ∈ bad) = bad :=
                  filter_mem_eq_inter.trans (inter_eq_right.2 (filter_subset _ _))
                rw [hfilt]
        have hscale := mul_expect_totalInfluence_withFree hℓn (fun x => signVal (gstar x))
        have hW_pos : (0 : ℝ) < #(PartialAssignment.withFree (Fin n) ℓ) := by
          exact_mod_cast hW_ne.card_pos
        have hbad_div : (bad.card : ℝ) / #(PartialAssignment.withFree (Fin n) ℓ) ≤
            (G : ℝ) / (2 : ℝ) ^ s := by
          rw [div_le_div_iff₀ hW_pos (by positivity)]
          cast_linarith [hbad]
        have hboot_nat : 4 * A * G ≤ 2 ^ s := by
          have := boppana_bootstrap_pow_bound (G := G) hd2
          have h4AG : 4 * A * G = 68 * G * (16 * s + 1) ^ (d - 2) := by dsimp only [A]; ring
          rw [h4AG]
          exact this
        have hhalf : (2 * (A : ℝ)) * ((G : ℝ) / (2 : ℝ) ^ s) ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
          cast_linarith [hboot_nat]
        have hℓ_posR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
        have hn_div : (n : ℝ) / (ℓ : ℝ) ≤ 2 * (A : ℝ) := by
          rw [div_le_iff₀ hℓ_posR]
          exact_mod_cast hn_le_2Aℓ
        have hM_le : M ≤ (n : ℝ) / (ℓ : ℝ) *
            (2 * (s : ℝ) + ((bad.card : ℝ) / #(PartialAssignment.withFree (Fin n) ℓ)) * M) := by
          have h1 : (ℓ : ℝ) * M ≤ (n : ℝ) *
              (2 * (s : ℝ) + ((bad.card : ℝ) / #(PartialAssignment.withFree (Fin n) ℓ)) * M) := by
            rw [← hscale]
            exact mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n)
          rw [div_mul_eq_mul_div, le_div_iff₀ hℓ_posR]
          linarith
        have hM_boot : M ≤ 4 * (A : ℝ) * (s : ℝ) + (1 / 2) * M := by
          calc M ≤ (n : ℝ) / (ℓ : ℝ) *
                  (2 * (s : ℝ) + ((bad.card : ℝ) / #(PartialAssignment.withFree (Fin n) ℓ)) * M) :=
                hM_le
            _ ≤ (2 * (A : ℝ)) *
                  (2 * (s : ℝ) + ((G : ℝ) / (2 : ℝ) ^ s) * M) := by
                have hinner : 2 * (s : ℝ) +
                    ((bad.card : ℝ) / #(PartialAssignment.withFree (Fin n) ℓ)) * M ≤
                    2 * (s : ℝ) + ((G : ℝ) / (2 : ℝ) ^ s) * M := by
                  gcongr
                have hnn : 0 ≤ 2 * (s : ℝ) +
                    ((bad.card : ℝ) / #(PartialAssignment.withFree (Fin n) ℓ)) * M := by
                  positivity
                exact mul_le_mul hn_div hinner hnn (by positivity)
            _ = 4 * (A : ℝ) * (s : ℝ) + ((2 * (A : ℝ)) * ((G : ℝ) / (2 : ℝ) ^ s)) * M := by ring
            _ ≤ 4 * (A : ℝ) * (s : ℝ) + (1 / 2) * M := by gcongr
        have hM_final : M ≤ 8 * (A : ℝ) * (s : ℝ) := by linarith
        exact (hgstar_max f hf_mem).trans (hM_final.trans h8As)

private theorem cost_andOrCost_le_size {n m : ℕ} (C : Circuit signature n m) :
    C.program.cost andOrCost ≤ C.size := by
  classical
  rw [cost_andOrCost_eq_card]
  exact (card_filter_le _ _).trans (by simp)

/-- **Boppana's (1997) tight `n`-independent `AC⁰` average sensitivity bound (gate depth and
total gate count, counting negations)** [Boppana1997, Section 3]. -/
theorem totalInfluence_le_of_computes_of_depth_le {n d : ℕ} {f : BooleanFunction n}
    {C : Circuit signature n 1}
    (hC : C.Computes interpretation (single f)) (hd : C.depth ≤ d) :
    totalInfluence (fun x => signVal (f x)) ≤
      8 * (34 : ℝ) ^ (d - 1) *
        ((Nat.clog 2 (C.size + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7 : ℕ) : ℝ) ^ (d - 1) := by
  have h := totalInfluence_le_of_computes_of_depthWith_le hC
    ((C.depthWith_le_depth andOrCost_le_one).trans hd)
  have hclog : Nat.clog 2 (C.program.cost andOrCost + 4) ≤ Nat.clog 2 (C.size + 4) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (cost_andOrCost_le_size C) 4)
  refine h.trans ?_
  have hbase :
      ((Nat.clog 2 (C.program.cost andOrCost + 4) +
          (d - 2) * Nat.clog 2 (32 * d) + 7 : ℕ) : ℝ) ≤
        ((Nat.clog 2 (C.size + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7 : ℕ) : ℝ) := by
    exact_mod_cast (by omega :
      Nat.clog 2 (C.program.cost andOrCost + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7 ≤
        Nat.clog 2 (C.size + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7)
  gcongr

/-! #### Explicit `2 ^ Ω(n ^ (1 / (2 * (d - 1))))` fixed-depth `AC⁰` circuit lower bounds -/

/-- **Explicit Boppana size lower bound from total influence** [Boppana1997, Section 3]: for every
`d ≥ 2`, any circuit `C` of AND/OR depth at most `d` computing `f` satisfies
`2 ^ ((I[f] / 8) ^ (1 / (d - 1)) / 34) ≤ 2 ^ ((d - 2) * ⌈log₂ (32 * d)⌉ + 8) * (C.size + 4)`. -/
theorem two_rpow_le_size_of_totalInfluence {n d : ℕ} (hd2 : 2 ≤ d) {f : BooleanFunction n}
    {C : Circuit signature n 1}
    (hC : C.Computes interpretation (single f)) (hd : C.depthWith andOrCost ≤ d) :
    (2 : ℝ) ^ ((totalInfluence (fun x => signVal (f x)) / 8) ^ (((d - 1 : ℕ) : ℝ)⁻¹) / 34) ≤
      (2 : ℝ) ^ ((d - 2) * Nat.clog 2 (32 * d) + 8) * ((C.size + 4 : ℕ) : ℝ) := by
  set W : ℕ := Nat.clog 2 (C.size + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7
  have hI_nn : 0 ≤ totalInfluence (fun x => signVal (f x)) := totalInfluence_nonneg _
  have hbd : totalInfluence (fun x => signVal (f x)) ≤ 8 * ((34 * W : ℕ) : ℝ) ^ (d - 1) := by
    have h0 := totalInfluence_le_of_computes_of_depthWith_le hC hd
    have hclog : Nat.clog 2 (C.program.cost andOrCost + 4) ≤ Nat.clog 2 (C.size + 4) :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right (cost_andOrCost_le_size C) 4)
    have hbase :
        ((Nat.clog 2 (C.program.cost andOrCost + 4) +
            (d - 2) * Nat.clog 2 (32 * d) + 7 : ℕ) : ℝ) ≤ (W : ℝ) := by
      exact_mod_cast (by omega :
        Nat.clog 2 (C.program.cost andOrCost + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7 ≤ W)
    have h : totalInfluence (fun x => signVal (f x)) ≤ 8 * (34 : ℝ) ^ (d - 1) * (W : ℝ) ^ (d - 1) :=
      h0.trans (by gcongr)
    have hmul : 8 * ((34 * W : ℕ) : ℝ) ^ (d - 1) = 8 * (34 : ℝ) ^ (d - 1) * (W : ℝ) ^ (d - 1) := by
      push_cast; rw [mul_pow, mul_assoc]
    rw [hmul]
    exact h
  have hdiv8 : totalInfluence (fun x => signVal (f x)) / 8 ≤ ((34 * W : ℕ) : ℝ) ^ (d - 1) := by
    linarith
  have hroot : (totalInfluence (fun x => signVal (f x)) / 8) ^ (((d - 1 : ℕ) : ℝ)⁻¹) ≤
      (34 * W : ℕ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hdiv8
      (by positivity : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega : d - 1 ≠ 0)] at hpow
  have hexp : (totalInfluence (fun x => signVal (f x)) / 8) ^ (((d - 1 : ℕ) : ℝ)⁻¹) / 34 ≤
      (W : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 34)]
    simpa [Nat.cast_mul, mul_comm] using hroot
  have hclog_le : 2 ^ Nat.clog 2 (C.size + 4) ≤ 2 * (C.size + 4) := by
    have hpos : 1 ≤ Nat.clog 2 (C.size + 4) := Nat.clog_pos one_lt_two (by omega)
    have hlt : 2 ^ (Nat.clog 2 (C.size + 4) - 1) < C.size + 4 :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).1 (by omega)
    rw [show Nat.clog 2 (C.size + 4) = (Nat.clog 2 (C.size + 4) - 1) + 1 by omega, pow_succ']
    omega
  calc (2 : ℝ) ^ ((totalInfluence (fun x => signVal (f x)) / 8) ^ (((d - 1 : ℕ) : ℝ)⁻¹) / 34)
      ≤ (2 : ℝ) ^ (W : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ℝ) ^ W := Real.rpow_natCast 2 W
    _ = (2 : ℝ) ^ ((d - 2) * Nat.clog 2 (32 * d) + 7) * (2 : ℝ) ^ Nat.clog 2 (C.size + 4) := by
        rw [← pow_add]; congr 1; dsimp only [W]; omega
    _ ≤ (2 : ℝ) ^ ((d - 2) * Nat.clog 2 (32 * d) + 7) * (2 * ((C.size + 4 : ℕ) : ℝ)) := by
        gcongr
        exact_mod_cast hclog_le
    _ = (2 : ℝ) ^ ((d - 2) * Nat.clog 2 (32 * d) + 8) * ((C.size + 4 : ℕ) : ℝ) := by
        rw [show (d - 2) * Nat.clog 2 (32 * d) + 8 = ((d - 2) * Nat.clog 2 (32 * d) + 7) + 1 by
          omega, pow_succ]
        ring

/-- **`2 ^ Ω(n ^ (1 / (2 * (d - 1))))` fixed-depth `AC⁰` lower bound from `Ω(√n)` influence**
[Boppana1997]: for every `d ≥ 2` and `c > 0`, there exist `ε > 0` and `N` such that every `n`-bit
function (`n ≥ N`) with `c * √n ≤ I[f]` requires depth-`d` unbounded circuits of size
`C.size + 4 ≥ 2 ^ (ε * n ^ (1 / (2 * (d - 1))))`. -/
theorem two_rpow_le_size_of_sqrt_le_totalInfluence {d : ℕ} (hd2 : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ {f : BooleanFunction n} {C : Circuit signature n 1},
        c * Real.sqrt n ≤ totalInfluence (fun x => signVal (f x)) →
        C.Computes interpretation (single f) → C.depthWith andOrCost ≤ d →
        (2 : ℝ) ^ (ε * (n : ℝ) ^ (((2 * (d - 1) : ℕ) : ℝ)⁻¹)) ≤ ((C.size + 4 : ℕ) : ℝ) := by
  let α : ℝ := (c / 8) ^ (((d - 1 : ℕ) : ℝ)⁻¹) / 34
  have hα : 0 < α := by dsimp only [α]; positivity
  let c_d : ℕ := (d - 2) * Nat.clog 2 (32 * d) + 8
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (c_d : ℝ) / α) ^ (2 * (d - 1)))
  refine ⟨α / 2, by positivity, max N 1, fun n hn f C hinf hC hd => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hN_le : (2 * (c_d : ℝ) / α) ^ (2 * (d - 1)) < (n : ℝ) :=
    hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hn)
  have h2d_pos : 0 < 2 * (d - 1) := by omega
  have hroot_gt : 2 * (c_d : ℝ) / α ≤ (n : ℝ) ^ (((2 * (d - 1) : ℕ) : ℝ)⁻¹) := by
    have hpow := Real.rpow_le_rpow (by positivity) hN_le.le
      (by positivity : (0 : ℝ) ≤ ((2 * (d - 1) : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (by omega : 2 * (d - 1) ≠ 0)] at hpow
  have hcd_le : (c_d : ℝ) ≤ (α / 2) * (n : ℝ) ^ (((2 * (d - 1) : ℕ) : ℝ)⁻¹) := by
    have := mul_le_mul_of_nonneg_left hroot_gt hα.le
    rw [mul_div_cancel₀ _ hα.ne'] at this
    linarith
  have hpow_split : (c * Real.sqrt n / 8) ^ (((d - 1 : ℕ) : ℝ)⁻¹) / 34 =
      α * (n : ℝ) ^ (((2 * (d - 1) : ℕ) : ℝ)⁻¹) := by
    have hsqrt : Real.sqrt n = (n : ℝ) ^ ((2 : ℝ)⁻¹) := by rw [Real.sqrt_eq_rpow, one_div]
    rw [hsqrt, mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg n), mul_div_right_comm]
    congr 2
    rw [← mul_inv, Nat.cast_mul, Nat.cast_ofNat]
  have hlow : (2 : ℝ) ^ ((c_d : ℝ) + (α / 2) * (n : ℝ) ^ (((2 * (d - 1) : ℕ) : ℝ)⁻¹)) ≤
      (2 : ℝ) ^ ((totalInfluence (fun x => signVal (f x)) / 8) ^ (((d - 1 : ℕ) : ℝ)⁻¹) / 34) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hmon : α * (n : ℝ) ^ (((2 * (d - 1) : ℕ) : ℝ)⁻¹) ≤
        (totalInfluence (fun x => signVal (f x)) / 8) ^ (((d - 1 : ℕ) : ℝ)⁻¹) / 34 := by
      rw [← hpow_split]
      gcongr
    linarith
  have hmain := hlow.trans (two_rpow_le_size_of_totalInfluence hd2 hC hd)
  rw [Real.rpow_add two_pos, Real.rpow_natCast] at hmain
  exact le_of_mul_le_mul_left hmain (by positivity : (0 : ℝ) < (2 : ℝ) ^ c_d)

end Unbounded

/-! ### Part 3: Polylogarithmic `AC⁰` average sensitivity and influence lower-bound criteria -/

/-- **Polylogarithmic average sensitivity of `AC⁰`**: every language in `AC0` has total influence
at most `K * (⌈log₂ (n + 2)⌉ + 1) ^ d` on `n`-bit inputs for constants `K, d` independent of `n`
(with exponent `d₀ - 1` from Boppana's bound for depth `d₀`) [Boppana1997]. -/
theorem exists_polylog_totalInfluence_of_mem_AC0 {L : Language Bool} (hL : L ∈ AC0) :
    ∃ K d : ℕ, ∀ n : ℕ,
      totalInfluence (fun x : BitString n => signVal (L.slice n x)) ≤
        (K : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ d := by
  obtain ⟨d, size, hsize, hC⟩ := ConstDepth.mem_iff.1 hL
  obtain ⟨m, hm⟩ := hsize
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hm
  set M : ℕ := (range N₀).sup (fun k => size k) + 5
  have hsize_le (n : ℕ) : size n + 4 ≤ M * (n + 2) ^ m := by
    by_cases hn : N₀ ≤ n
    · have h1 : size n ≤ n ^ m := hN₀ n hn
      have h2 : n ^ m ≤ (n + 2) ^ m := Nat.pow_le_pow_left (by omega) m
      have h3 : 1 ≤ (n + 2) ^ m := Nat.one_le_pow _ _ (by omega)
      have hM : 5 ≤ M := Nat.le_add_left 5 _
      have h4 : size n + 4 ≤ 5 * (n + 2) ^ m := by nlinarith
      exact h4.trans (Nat.mul_le_mul_right _ hM)
    · have hlt : n < N₀ := not_le.1 hn
      have hle : size n ≤ (range N₀).sup (fun k => size k) :=
        Finset.le_sup (f := fun k => size k) (mem_range.2 hlt)
      have h3 : 1 ≤ (n + 2) ^ m := Nat.one_le_pow _ _ (by omega)
      have : size n + 4 ≤ M := by dsimp only [M]; omega
      exact this.trans (Nat.le_mul_of_pos_right M h3)
  set A : ℕ := m + Nat.clog 2 M + (d - 2) * Nat.clog 2 (32 * d) + 7
  refine ⟨8 * 34 ^ (d - 1) * A ^ (d - 1), d - 1, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  have hlog_le : Nat.clog 2 (C.size + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7 ≤
      A * (Nat.clog 2 (n + 2) + 1) := by
    have hpow_M : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog one_lt_two M
    have hpow_n : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog one_lt_two (n + 2)
    have hprod : C.size + 4 ≤ 2 ^ (Nat.clog 2 M + m * Nat.clog 2 (n + 2)) := by
      calc C.size + 4 ≤ size n + 4 := Nat.add_le_add_right hCs 4
        _ ≤ M * (n + 2) ^ m := hsize_le n
        _ ≤ 2 ^ Nat.clog 2 M * (2 ^ Nat.clog 2 (n + 2)) ^ m :=
            Nat.mul_le_mul hpow_M (Nat.pow_le_pow_left hpow_n m)
        _ = 2 ^ (Nat.clog 2 M + m * Nat.clog 2 (n + 2)) := by
            rw [← pow_mul, ← pow_add, mul_comm (Nat.clog 2 (n + 2)) m]
    have hclog_bd : Nat.clog 2 (C.size + 4) ≤ Nat.clog 2 M + m * Nat.clog 2 (n + 2) :=
      Nat.clog_le_of_le_pow hprod
    have hge1 : 1 ≤ Nat.clog 2 (n + 2) + 1 := Nat.succ_pos _
    calc Nat.clog 2 (C.size + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7
        ≤ Nat.clog 2 M + m * Nat.clog 2 (n + 2) + (d - 2) * Nat.clog 2 (32 * d) + 7 := by omega
      _ ≤ m * (Nat.clog 2 (n + 2) + 1) +
            (Nat.clog 2 M + (d - 2) * Nat.clog 2 (32 * d) + 7) * (Nat.clog 2 (n + 2) + 1) := by
          have h1 : m * Nat.clog 2 (n + 2) ≤ m * (Nat.clog 2 (n + 2) + 1) :=
            Nat.mul_le_mul_left m (Nat.le_succ _)
          have h2 : Nat.clog 2 M + (d - 2) * Nat.clog 2 (32 * d) + 7 ≤
              (Nat.clog 2 M + (d - 2) * Nat.clog 2 (32 * d) + 7) * (Nat.clog 2 (n + 2) + 1) :=
            Nat.le_mul_of_pos_right _ hge1
          omega
      _ = A * (Nat.clog 2 (n + 2) + 1) := by dsimp only [A]; ring
  have hbound := Unbounded.totalInfluence_le_of_computes_of_depth_le hCc hCd
  refine hbound.trans ?_
  have hlogR : ((Nat.clog 2 (C.size + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7 : ℕ) : ℝ) ≤
      (A : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hlog_le
  calc 8 * (34 : ℝ) ^ (d - 1) *
          ((Nat.clog 2 (C.size + 4) + (d - 2) * Nat.clog 2 (32 * d) + 7 : ℕ) : ℝ) ^ (d - 1)
      ≤ 8 * (34 : ℝ) ^ (d - 1) * ((A : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) ^ (d - 1) := by
        gcongr
    _ = ((8 * 34 ^ (d - 1) * A ^ (d - 1) : ℕ) : ℝ) *
          ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ (d - 1) := by
        push_cast; rw [mul_pow]; ring

/-- **Influence lower-bound criterion for `AC⁰`**: any language whose `n`-bit slices exceed every
polylogarithmic total-influence bound `K * (⌈log₂ (n + 2)⌉ + 1) ^ d` lies outside `AC0`. -/
theorem notMem_AC0_of_totalInfluence {L : Language Bool}
    (h : ∀ K d : ℕ, ∃ n : ℕ,
      (K : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ d <
        totalInfluence (fun x : BitString n => signVal (L.slice n x))) :
    L ∉ AC0 := by
  intro hL
  obtain ⟨K, d, hbd⟩ := exists_polylog_totalInfluence_of_mem_AC0 hL
  obtain ⟨n, hn⟩ := h K d
  exact not_lt_of_ge (hbd n) hn

/-- **Square-root influence criterion for `AC⁰`**: any language whose `n`-bit slices eventually
satisfy `c * √n ≤ I[L.slice n]` for a positive constant `c > 0` lies outside `AC0`. -/
theorem notMem_AC0_of_sqrt_le_totalInfluence {L : Language Bool} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ (n : ℕ) in Filter.atTop,
      c * Real.sqrt n ≤ totalInfluence (fun x : BitString n => signVal (L.slice n x))) :
    L ∉ AC0 := by
  refine notMem_AC0_of_totalInfluence fun K d => ?_
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 h
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / c)
  have hpoly : PolynomiallyBounded (fun r : ℕ => (B + 1) * K * (2 * r + 2) ^ d + 1) := by
    fun_prop
  obtain ⟨r, hr_lt, hr_ge⟩ :=
    (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop (N₀ + 2))).exists
  refine ⟨2 ^ (2 * r), ?_⟩
  have h2r_ge : N₀ ≤ 2 ^ (2 * r) := by
    have : r < 2 ^ r := Nat.lt_two_pow_self
    have : 2 ^ r ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hlog : Nat.clog 2 (2 ^ (2 * r) + 2) + 1 ≤ 2 * r + 2 := by
    have hle : 2 ^ (2 * r) + 2 ≤ 2 ^ (2 * r + 1) := by
      have : 2 ≤ 2 ^ (2 * r) :=
        (show 2 ^ 1 ≤ 2 ^ (2 * r) from Nat.pow_le_pow_right two_pos (by omega))
      rw [pow_succ]
      omega
    have := Nat.clog_le_of_le_pow hle
    omega
  have hsqrt : Real.sqrt ((2 ^ (2 * r) : ℕ) : ℝ) = (2 : ℝ) ^ r := by
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm 2 r, pow_mul, Real.sqrt_sq (by positivity)]
  have hltR : ((B + 1 : ℕ) : ℝ) * (K : ℝ) * ((2 * r + 2 : ℕ) : ℝ) ^ d < (2 : ℝ) ^ r := by
    have : ((B + 1) * K * (2 * r + 2) ^ d : ℕ) < 2 ^ r := by omega
    exact_mod_cast this
  have hK_lt : (K : ℝ) * ((Nat.clog 2 (2 ^ (2 * r) + 2) + 1 : ℕ) : ℝ) ^ d <
      c * Real.sqrt ((2 ^ (2 * r) : ℕ) : ℝ) := by
    rw [hsqrt]
    have hlogR : ((Nat.clog 2 (2 ^ (2 * r) + 2) + 1 : ℕ) : ℝ) ≤ (2 * r + 2 : ℕ) := by
      exact_mod_cast hlog
    have h1 : (K : ℝ) * ((Nat.clog 2 (2 ^ (2 * r) + 2) + 1 : ℕ) : ℝ) ^ d ≤
        (K : ℝ) * ((2 * r + 2 : ℕ) : ℝ) ^ d := by gcongr
    have hcB : 1 < c * ((B + 1 : ℕ) : ℝ) := by
      have h1c : 1 / c < (B + 1 : ℕ) := by push_cast; linarith
      have := mul_lt_mul_of_pos_left h1c hc
      rwa [mul_one_div_cancel hc.ne'] at this
    have hnonneg : 0 ≤ (K : ℝ) * ((2 * r + 2 : ℕ) : ℝ) ^ d := by positivity
    have hmul : (K : ℝ) * ((2 * r + 2 : ℕ) : ℝ) ^ d ≤
        c * (((B + 1 : ℕ) : ℝ) * ((K : ℝ) * ((2 * r + 2 : ℕ) : ℝ) ^ d)) := by
      calc (K : ℝ) * ((2 * r + 2 : ℕ) : ℝ) ^ d
          = 1 * ((K : ℝ) * ((2 * r + 2 : ℕ) : ℝ) ^ d) := (one_mul _).symm
        _ ≤ (c * ((B + 1 : ℕ) : ℝ)) * ((K : ℝ) * ((2 * r + 2 : ℕ) : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right hcB.le hnonneg
        _ = c * (((B + 1 : ℕ) : ℝ) * ((K : ℝ) * ((2 * r + 2 : ℕ) : ℝ) ^ d)) := by ring
    have hstrict : c * (((B + 1 : ℕ) : ℝ) * ((K : ℝ) * ((2 * r + 2 : ℕ) : ℝ) ^ d)) <
        c * (2 : ℝ) ^ r := by
      refine mul_lt_mul_of_pos_left ?_ hc
      linarith
    exact h1.trans_lt (hmul.trans_lt hstrict)
  exact hK_lt.trans_le (hN₀ (2 ^ (2 * r)) h2r_ge)

end Cslib.Circuits.Boolean
