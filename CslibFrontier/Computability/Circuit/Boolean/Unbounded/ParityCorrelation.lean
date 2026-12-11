/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential parity correlation bounds for `AC⁰` and bounded-width DNFs

This module lifts Håstad's switching lemma (`Hastad.Sharp`) from worst-case lower bounds to
average-case exponential parity correlation bounds for bounded-depth unbounded fan-in Boolean
circuits (`AC⁰`), formulas, and bounded-width DNFs and CNFs [Hastad1986],
[Jukna][Jukna2012], [Arora and Barak][AroraBarak09].

1. **Subcube parity orthogonality and random-restriction correlation ceiling**
   (`Unbounded.decisionTree_subcube_parity_sum_eq_zero`,
   `Unbounded.shallow_subcube_parity_sum_eq_zero`,
   `Unbounded.abs_expect_signVal_mul_parity_le_of_withFree`): any decision tree of depth strictly
   below `#ρ.free` — hence any function `f` that is `s`-shallow under `ρ` with `s ≤ #ρ.free` — has
   exact zero correlation with `parity n` on the subcube `ρ`. Averaging the Fourier-restriction
   identity over all restrictions leaving `ℓ` bits free (`s ≤ ℓ ≤ n`) bounds
   `|𝔼 x, signVal (f x) * signVal (parity n x)|` by the fraction of `ρ ∈ withFree (Fin n) ℓ` that
   leave `f` `s`-deep.
2. **Bounded-width DNF and CNF parity correlation**
   (`Unbounded.abs_expect_signVal_dnf_mul_parity_le`,
   `Unbounded.abs_expect_signVal_cnf_mul_parity_le`): one application of the switching lemma shows
   that every `w`-DNF and every `w`-CNF (`1 ≤ w`) has parity correlation at most
   `1 / 2 ^ (n / (16 * w + 1))` (`2 ^ (-Ω(n / w))`).
3. **Håstad exponential parity correlation bounds for `AC⁰` circuits and formulas**
   (`Unbounded.abs_expect_signVal_mul_parity_le_card_andOr_of_depthWith_le`,
   `Unbounded.abs_expect_signVal_mul_parity_le_of_depthWith_le`,
   `Unbounded.abs_dens_agree_parity_sub_half_le_of_depthWith_le`,
   `Unbounded.abs_expect_signVal_mul_parity_le_add_of_depthWith_le`,
   `Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le`,
   `Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_formula`,
   `Unbounded.eventually_abs_expect_signVal_mul_parity_le_of_polySize`):
   - Switching all `d ≥ 1` AND/OR layers under `17 * s * (16 * s + 1) ^ (d - 1) ≤ n` gives
     `|𝔼[signVal (C x) * signVal (parity n x)]| ≤ #{k | op ≠ .not} / 2 ^ s ≤ C.size / 2 ^ s`,
     yielding `≤ 2 * C.size / 2 ^ (n ^ (1 / d) / 17)` for `n ≥ 34 ^ d`, and
     `≤ 2 ^ (-n ^ (1 / d) / 34)` eventually for every polynomial-size depth-`d` `AC⁰` family
     (agreement probability within `1 / 2 ± 2 ^ (-n ^ (1 / d) / 34) / 2`).
   - Switching `d - 1` layers (`e = d - 2` stages after the literal stage, under
     `17 * s * (16 * s + 1) ^ (d - 2) ≤ n`) plus a single top-gate switching stage yields the
     two-parameter bound
     `|corr| ≤ #{k | op ≠ .not} / 2 ^ s + 1 / 2 ^ ℓ'` where
     `ℓ' = n / 17 / (16 * s + 1) ^ (d - 2) / (16 * (s - 1) + 1)`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.decisionTree_subcube_parity_sum_eq_zero`,
  `Cslib.Circuits.Boolean.Unbounded.shallow_subcube_parity_sum_eq_zero`: shallow functions have
  zero parity correlation on every subcube with at least `s` free coordinates.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_of_withFree`: random
  restriction ceiling on parity correlation.
* `Cslib.Circuits.Boolean.Unbounded.abs_dens_agree_parity_sub_half_eq`: agreement bias with
  `parity n` equals half the absolute sign correlation.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_dnf_mul_parity_le`,
  `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_cnf_mul_parity_le`: `2 ^ (-Ω(n / w))`
  parity correlation bound for `w`-DNFs and `w`-CNFs.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_card_andOr_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.abs_dens_agree_parity_sub_half_le_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le`:
  Håstad exponential parity correlation bounds by AND/OR depth.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_add_of_depthWith_le`:
  two-parameter `d - 2` plus top-gate parity correlation bound.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_formula`:
  counterpart for `Formula`.
* `Cslib.Circuits.Boolean.Unbounded.eventually_abs_expect_signVal_mul_parity_le_of_polySize`:
  asymptotic `2 ^ (-n ^ (1 / d) / 34)` parity inapproximability for polynomial-size depth-`d`
  `AC⁰` circuits.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Finset Function
open scoped BigOperators

/-! ### Part 1: Subcube orthogonality and random-restriction correlation ceiling -/

/-- **Subcube parity orthogonality for decision trees**: a decision tree of depth strictly less
than `#ρ.free` has zero correlation with `parity n` over the inputs agreeing with `ρ`. -/
theorem decisionTree_subcube_parity_sum_eq_zero {n : ℕ} (T : DecisionTree (Fin n) Bool)
    {ρ : PartialAssignment (Fin n)} (hT : T.depth < #ρ.free) :
    ∑ x : BitString n,
        (if ρ.Agrees x then signVal (T.eval x) * signVal (parity n x) else 0) = 0 := by
  induction T generalizing ρ with
  | leaf b =>
    obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt hT)
    have hnone : ρ i = none := PartialAssignment.mem_free.1 hi
    let flip : BitString n ≃ BitString n :=
      { toFun := fun x => update x i (!x i)
        invFun := fun x => update x i (!x i)
        left_inv := fun x => by
          dsimp only
          rw [update_self, Bool.not_not, update_idem, update_eq_self]
        right_inv := fun x => by
          dsimp only
          rw [update_self, Bool.not_not, update_idem, update_eq_self] }
    have hneg :
        (∑ x : BitString n,
          if ρ.Agrees x then signVal b * signVal (parity n x) else 0) =
        -(∑ x : BitString n,
          if ρ.Agrees x then signVal b * signVal (parity n x) else 0) := by
      rw [← sum_neg_distrib]
      refine Fintype.sum_equiv flip _ _ fun x => ?_
      have hag : ρ.Agrees (flip x) ↔ ρ.Agrees x := by
        constructor
        · intro h j c hj
          have hji : j ≠ i := by rintro rfl; rw [hnone] at hj; cases hj
          simpa only [flip, Equiv.coe_fn_mk, update_of_ne hji] using h j c hj
        · intro h j c hj
          have hji : j ≠ i := by rintro rfl; rw [hnone] at hj; cases hj
          simpa only [flip, Equiv.coe_fn_mk, update_of_ne hji] using h j c hj
      have hpar : signVal (parity n (flip x)) = -signVal (parity n x) := by
        simp only [flip, Equiv.coe_fn_mk, parity_update_not, signVal_not]
      by_cases hx : ρ.Agrees x
      · simp only [hx, hag.2 hx, ↓reduceIte, hpar, mul_neg, neg_neg]
      · simp only [hx, mt hag.1 hx, ↓reduceIte, neg_zero]
    simp only [DecisionTree.eval]
    linarith
  | node i t₀ t₁ ih₀ ih₁ =>
    have hdepth : max t₀.depth t₁.depth + 1 < #ρ.free := hT
    cases hρi : ρ i with
    | none =>
      have hfree_b (b : Bool) : #(PartialAssignment.free (update ρ i (some b))) = #ρ.free - 1 := by
        rw [PartialAssignment.free_update, card_erase_of_mem (PartialAssignment.mem_free.2 hρi)]
      have h0 : ∑ x : BitString n,
          (if PartialAssignment.Agrees (update ρ i (some false)) x then
            signVal (t₀.eval x) * signVal (parity n x) else (0 : ℝ)) = 0 :=
        ih₀ (by rw [hfree_b false]; omega)
      have h1 : ∑ x : BitString n,
          (if PartialAssignment.Agrees (update ρ i (some true)) x then
            signVal (t₁.eval x) * signVal (parity n x) else (0 : ℝ)) = 0 :=
        ih₁ (by rw [hfree_b true]; omega)
      have hsplit (x : BitString n) :
          (if ρ.Agrees x then signVal ((DecisionTree.node i t₀ t₁).eval x) * signVal (parity n x)
            else 0) =
          (if PartialAssignment.Agrees (update ρ i (some false)) x then
              signVal (t₀.eval x) * signVal (parity n x) else 0) +
          (if PartialAssignment.Agrees (update ρ i (some true)) x then
              signVal (t₁.eval x) * signVal (parity n x) else 0) := by
        simp only [PartialAssignment.agrees_update_iff_of_eq_none hρi]
        by_cases hx : ρ.Agrees x
        · cases hxi : x i
          · simp only [hx, hxi, DecisionTree.eval, Bool.cond_false, Bool.false_eq_true, and_self,
              and_false, ↓reduceIte, add_zero]
          · simp only [hx, hxi, DecisionTree.eval, Bool.cond_true, Bool.true_eq_false, and_self,
              and_false, ↓reduceIte, zero_add]
        · simp only [hx, false_and, ↓reduceIte, add_zero]
      rw [sum_congr rfl fun x _ => hsplit x, sum_add_distrib, h0, h1, add_zero]
    | some b =>
      have hcongr (x : BitString n) :
          (if ρ.Agrees x then
            signVal ((DecisionTree.node i t₀ t₁).eval x) * signVal (parity n x) else 0) =
          (if ρ.Agrees x then
            signVal ((cond b t₁ t₀).eval x) * signVal (parity n x) else 0) := by
        by_cases hx : ρ.Agrees x
        · simp only [hx, ↓reduceIte, DecisionTree.eval, hx i b hρi]
          cases b <;> rfl
        · simp only [hx, ↓reduceIte]
      rw [sum_congr rfl fun x _ => hcongr x]
      cases b
      · exact ih₀ (by omega)
      · exact ih₁ (by omega)

/-- **Subcube parity orthogonality for shallow functions**: if `f` is `s`-shallow under `ρ` and
`s ≤ #ρ.free`, then `f` has zero correlation with `parity n` on the subcube `ρ`. -/
theorem shallow_subcube_parity_sum_eq_zero {n s : ℕ} {f : BooleanFunction n}
    {ρ : PartialAssignment (Fin n)} (hf : Shallow s ρ f) (hfree : s ≤ #ρ.free) :
    ∑ x : BitString n,
        (if ρ.Agrees x then signVal (f x) * signVal (parity n x) else 0) = 0 := by
  obtain ⟨T, hT, hTd⟩ := hf.exists_tree
  have hcongr (x : BitString n) :
      (if ρ.Agrees x then signVal (f x) * signVal (parity n x) else 0) =
      (if ρ.Agrees x then signVal (T.eval x) * signVal (parity n x) else 0) := by
    split_ifs with hx
    · rw [hT x, PartialAssignment.agrees_iff_fill_eq.1 hx]
    · rfl
  rw [sum_congr rfl fun x _ => hcongr x]
  exact decisionTree_subcube_parity_sum_eq_zero T (hTd.trans_le hfree)

/-- Agreement probability bias with `parity n` equals half the absolute sign correlation. -/
theorem abs_dens_agree_parity_sub_half_eq {n : ℕ} (f : BooleanFunction n) :
    |((#{x : BitString n | f x = parity n x} : ℝ) / 2 ^ n) - 1 / 2| =
      |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| / 2 := by
  have hham : #{x : BitString n | f x = parity n x} + hammingDist f (parity n) = 2 ^ n := by
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      (fun x => f x = parity n x)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
    exact hsplit
  have hhamR : (#{x : BitString n | f x = parity n x} : ℝ) + (hammingDist f (parity n) : ℝ) =
      (2 : ℝ) ^ n := by exact_mod_cast hham
  have hexp := expect_signVal_mul_signVal f (parity n)
  rw [Fintype.card_fin] at hexp
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hrel : ((#{x : BitString n | f x = parity n x} : ℝ) / (2 : ℝ) ^ n) - 1 / 2 =
      (𝔼 x : BitString n, signVal (f x) * signVal (parity n x)) / 2 := by
    rw [hexp]
    have hsub : (#{x : BitString n | f x = parity n x} : ℝ) =
        (2 : ℝ) ^ n - (hammingDist f (parity n) : ℝ) := by linarith
    rw [hsub, sub_div, div_self h2ne]
    ring
  rw [hrel, abs_div, abs_two]

/-- For a fixed set `J` of free coordinates with `s ≤ #J`, the parity correlation of `f` is at
most the fraction of outside assignments `z` leaving `f` `s`-deep. -/
private theorem abs_expect_signVal_mul_parity_le_card_outside {n s : ℕ} (f : BooleanFunction n)
    (J : Finset (Fin n)) (hsJ : s ≤ #J) :
    |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| ≤
      (#{z : BitString n | ¬ Shallow s (PartialAssignment.outside J z) f} : ℝ) / 2 ^ n := by
  have hcorr : (𝔼 x : BitString n, signVal (f x) * signVal (parity n x)) =
      fourierCoeff (fun x => signVal (f x)) univ := by
    rw [fourierCoeff]
    exact expect_congr rfl fun x _ => by rw [chi_eq_signVal_parityOn, parity]
  rw [hcorr]
  have havg : fourierCoeff (fun x => signVal (f x)) univ =
      𝔼 z : BitString n,
        fourierCoeff (fun x => signVal (f (J.piecewise x z))) J * chi ℝ (univ \ J) z := by
    have hpw (z : BitString n) :
        fourierCoeff (fun x => signVal (f (J.piecewise x z))) J =
          ∑ U with U ∩ J = J, fourierCoeff (fun x => signVal (f x)) U * chi ℝ (U \ J) z :=
      fourierCoeff_piecewise (fun x => signVal (f x)) J z J
    simp_rw [hpw, sum_mul, expect_sum_comm, mul_assoc, ← mul_expect, expect_chi_mul_chi]
    rw [sum_eq_single_of_mem univ (mem_filter.2 ⟨mem_univ univ, univ_inter J⟩)]
    · simp only [↓reduceIte, mul_one]
    · intro U hU hne
      have hUJ : U ∩ J = J := (mem_filter.1 hU).2
      have hne' : U \ J ≠ univ \ J := by
        intro heq
        apply hne
        rw [← sdiff_union_inter U J, ← sdiff_union_inter univ J, heq, hUJ, univ_inter]
      simp only [hne', ↓reduceIte, mul_zero]
  rw [havg]
  have hpt (z : BitString n) :
      |fourierCoeff (fun x => signVal (f (J.piecewise x z))) J * chi ℝ (univ \ J) z| ≤
        if Shallow s (PartialAssignment.outside J z) f then 0 else 1 := by
    rw [abs_mul, abs_chi, mul_one]
    split_ifs with hsh
    · obtain ⟨t, ht, htd⟩ := hsh.exists_tree
      have hfun : (fun x => signVal (f (J.piecewise x z))) = fun x => signVal (t.eval x) :=
        funext fun x => by rw [ht, PartialAssignment.fill_outside]
      rw [hfun, DecisionTree.fourierCoeff_eq_zero_of_depth_lt signVal t (htd.trans_le hsJ),
        abs_zero]
    · exact abs_fourierCoeff_signVal_le_one (fun x => f (J.piecewise x z)) J
  have habs_exp :
      |𝔼 z : BitString n,
          fourierCoeff (fun x => signVal (f (J.piecewise x z))) J * chi ℝ (univ \ J) z| ≤
        𝔼 z : BitString n,
          |fourierCoeff (fun x => signVal (f (J.piecewise x z))) J * chi ℝ (univ \ J) z| := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, abs_div,
      Nat.abs_cast (#(univ : Finset (BitString n)))]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  calc |𝔼 z : BitString n,
          fourierCoeff (fun x => signVal (f (J.piecewise x z))) J * chi ℝ (univ \ J) z|
      ≤ 𝔼 z : BitString n,
          |fourierCoeff (fun x => signVal (f (J.piecewise x z))) J * chi ℝ (univ \ J) z| :=
        habs_exp
    _ ≤ 𝔼 z : BitString n,
          (if Shallow s (PartialAssignment.outside J z) f then (0 : ℝ) else 1) :=
        expect_le_expect fun z _ => hpt z
    _ = (#{z : BitString n | ¬ Shallow s (PartialAssignment.outside J z) f} : ℝ) / 2 ^ n := by
        rw [expect_eq_sum_div_card, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul,
          mul_one, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
          Nat.cast_ofNat]

/-- **Random-restriction ceiling on parity correlation**: for `s ≤ ℓ ≤ n`, the correlation of `f`
with `parity n` is at most the fraction of restrictions `ρ ∈ PartialAssignment.withFree (Fin n) ℓ`
that leave `f` `s`-deep. -/
theorem abs_expect_signVal_mul_parity_le_of_withFree {n s ℓ : ℕ} (f : BooleanFunction n)
    (hsℓ : s ≤ ℓ) (hℓn : ℓ ≤ n) :
    |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| ≤
      (#{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow s ρ f} : ℝ) /
        #(PartialAssignment.withFree (Fin n) ℓ) := by
  set P := (univ : Finset (Fin n)).powersetCard ℓ
  have hPcard : #P = n.choose ℓ := by simp only [P, card_powersetCard, card_univ, Fintype.card_fin]
  have hPpos : (0 : ℝ) < (#P : ℝ) := by
    rw [hPcard]
    exact_mod_cast Nat.choose_pos hℓn
  have hsum :
      (#P : ℝ) * |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| ≤
        ∑ J ∈ P, (#{z : BitString n | ¬ Shallow s (PartialAssignment.outside J z) f} : ℝ) /
          2 ^ n := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun J hJ =>
      abs_expect_signVal_mul_parity_le_card_outside f J ((mem_powersetCard.1 hJ).2 ▸ hsℓ)
  have hcount :
      ∑ J ∈ P, (#{z : BitString n | ¬ Shallow s (PartialAssignment.outside J z) f} : ℝ) =
        (2 : ℝ) ^ ℓ * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow s ρ f} := by
    exact_mod_cast PartialAssignment.sum_card_filter_outside (fun ρ => ¬ Shallow s ρ f) ℓ
  have hW : (#(PartialAssignment.withFree (Fin n) ℓ) : ℝ) =
      (n.choose ℓ : ℝ) * (2 : ℝ) ^ (n - ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    push_cast
    rfl
  have h2n : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (n - ℓ) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hℓn]
  have hWpos : (0 : ℝ) < #(PartialAssignment.withFree (Fin n) ℓ) := by
    rw [hW]
    have hch : (0 : ℝ) < n.choose ℓ := by exact_mod_cast Nat.choose_pos hℓn
    positivity
  rw [← sum_div, hcount] at hsum
  rw [le_div_iff₀ hWpos]
  have hmul :
      |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| *
          #(PartialAssignment.withFree (Fin n) ℓ) * (2 : ℝ) ^ ℓ =
        (#P : ℝ) * |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| * (2 : ℝ) ^ n := by
    rw [hW, hPcard, ← h2n]
    ring
  have hle :
      (#P : ℝ) * |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| * (2 : ℝ) ^ n ≤
        (2 : ℝ) ^ ℓ * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow s ρ f} :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).1 hsum
  have h2ℓ : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  nlinarith

/-! ### Part 2: Bounded-width DNF and CNF parity correlation -/

/-- **Bounded-width DNF parity correlation**: every `w`-DNF (with no repeated variables in any
term) has parity correlation at most `1 / 2 ^ (n / (16 * w + 1))`. -/
theorem abs_expect_signVal_dnf_mul_parity_le {n w : ℕ} (D : DNF (Fin n))
    (hw : ∀ t ∈ D, t.length ≤ w ∧ (t.map Prod.fst).Nodup) :
    |𝔼 x : BitString n, signVal (D.eval x) * signVal (parity n x)| ≤
      1 / (2 : ℝ) ^ (n / (16 * w + 1)) := by
  set ℓ := n / (16 * w + 1)
  have hℓn : ℓ ≤ n := Nat.div_le_self _ _
  have hmul_le : (16 * w + 1) * ℓ ≤ n := Nat.mul_div_le n (16 * w + 1)
  have hsw :
      2 ^ ℓ * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow ℓ ρ fun x => D.eval x} ≤
        #(PartialAssignment.withFree (Fin n) ℓ) := by
    have hcard := DNF.card_switching_le (F := D) (fun t ht => (hw t ht).1)
      (fun t ht => (hw t ht).2) PartialAssignment.empty ℓ ℓ
    have heq_filter :
        {ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow ℓ ρ fun x => D.eval x} =
        ((PartialAssignment.empty : PartialAssignment (Fin n)).extensions ℓ).filter
          (fun ρ => ℓ ≤ DecisionTree.complexity fun x => D.eval (ρ.fill x)) := by
      ext ρ
      simp only [mem_filter, PartialAssignment.withFree, Shallow, not_lt]
    rw [heq_filter]
    exact PartialAssignment.two_pow_mul_le_card_extensions hcard le_rfl (by simpa using hmul_le)
  have hWpos : (0 : ℝ) < #(PartialAssignment.withFree (Fin n) ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓn) (by positivity)
  have hswR :
      (2 : ℝ) ^ ℓ * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow ℓ ρ fun x => D.eval x} ≤
        #(PartialAssignment.withFree (Fin n) ℓ) := by exact_mod_cast hsw
  refine (abs_expect_signVal_mul_parity_le_of_withFree (fun x => D.eval x) le_rfl hℓn).trans ?_
  rw [div_le_div_iff₀ hWpos (by positivity), one_mul, mul_comm]
  exact hswR

/-- **Dual bounded-width CNF parity correlation**: every `w`-CNF (with no repeated variables in
any clause) has parity correlation at most `1 / 2 ^ (n / (16 * w + 1))`. -/
theorem abs_expect_signVal_cnf_mul_parity_le {n w : ℕ} (C : CNF (Fin n))
    (hw : ∀ c ∈ C, c.length ≤ w ∧ (c.map Prod.fst).Nodup) :
    |𝔼 x : BitString n, signVal (C.eval x) * signVal (parity n x)| ≤
      1 / (2 : ℝ) ^ (n / (16 * w + 1)) := by
  have hneg :
      (𝔼 x : BitString n, signVal (C.eval x) * signVal (parity n x)) =
      -(𝔼 x : BitString n, signVal (C.negate.eval x) * signVal (parity n x)) := by
    rw [← expect_neg_distrib]
    refine expect_congr rfl fun x _ => ?_
    rw [CNF.eval_negate, signVal_not, neg_mul, neg_neg]
  rw [hneg, abs_neg]
  refine abs_expect_signVal_dnf_mul_parity_le C.negate fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
  simpa only [Clause.length_negate, Clause.map_fst_negate] using hw c hc

/-! ### Part 3: Håstad exponential parity correlation bounds for `AC⁰` circuits and formulas -/

/-- Helper packaging the `e`-stage restriction bound against the total AND/OR gate count. -/
private theorem two_pow_mul_card_filter_exists_not_shallow_le_card_andOr {n g s e : ℕ}
    {p : Program signature n g} (hs : 2 ≤ s) (hn : 17 * s * (16 * s + 1) ^ e ≤ n) :
    let ℓ := n / 17 / (16 * s + 1) ^ e
    s ≤ ℓ ∧ ℓ ≤ n ∧
      2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
          ∃ k, p.depthsWith andOrCost k ≤ e + 1 ∧
            ¬ Shallow s ρ fun x => p.eval interpretation x k} ≤
        #{k | (p.lines k).op ≠ .not} * #(PartialAssignment.withFree (Fin n) ℓ) := by
  have hm : s * (16 * s + 1) ^ e ≤ n / 17 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
  refine ⟨Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hm,
    (Nat.div_le_self _ _).trans (Nat.div_le_self _ _), ?_⟩
  refine (two_pow_mul_card_filter_exists_not_shallow_le_depthWith (p := p) hs hm e le_rfl).trans ?_
  exact Nat.mul_le_mul_right _
    (card_le_card fun k hk => mem_filter.2 ⟨mem_univ k, (mem_filter.1 hk).2.1⟩)

/-- Output-wire version of the `e`-stage parity correlation bound. -/
private theorem abs_expect_signVal_mul_parity_le_card_andOr_of_wireDepth_le {n s e : ℕ}
    {C : Circuit signature n 1} (hs : 2 ≤ s)
    (hw : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ e + 1)
    (hn : 17 * s * (16 * s + 1) ^ e ≤ n) :
    |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
      (#{k | (C.program.lines k).op ≠ .not} : ℝ) / (2 : ℝ) ^ s := by
  set ℓ := n / 17 / (16 * s + 1) ^ e
  obtain ⟨hsℓ, hℓn, hsw⟩ :=
    two_pow_mul_card_filter_exists_not_shallow_le_card_andOr (p := C.program) hs hn
  have hsub :
      {ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
          ¬ Shallow s ρ fun x => C.eval interpretation x 0} ⊆
      {ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
          ∃ k, C.program.depthsWith andOrCost k ≤ e + 1 ∧
            ¬ Shallow s ρ fun x => C.program.eval interpretation x k} := by
    intro ρ hρ
    obtain ⟨hρW, hdeep⟩ := mem_filter.1 hρ
    refine mem_filter.2 ⟨hρW, ?_⟩
    by_contra! hall
    exact hdeep (shallow_trace_of_forall_ne_not hs (fun k _ hk => hall k hk) (C.outputs 0) hw)
  have hbad :
      2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
          ¬ Shallow s ρ fun x => C.eval interpretation x 0} ≤
        #{k | (C.program.lines k).op ≠ .not} * #(PartialAssignment.withFree (Fin n) ℓ) :=
    (Nat.mul_le_mul_left _ (card_le_card hsub)).trans hsw
  have hWpos : (0 : ℝ) < #(PartialAssignment.withFree (Fin n) ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓn) (by positivity)
  have hbadR :
      (2 : ℝ) ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
          ¬ Shallow s ρ fun x => C.eval interpretation x 0} ≤
        #{k | (C.program.lines k).op ≠ .not} * #(PartialAssignment.withFree (Fin n) ℓ) := by
    exact_mod_cast hbad
  refine (abs_expect_signVal_mul_parity_le_of_withFree
    (fun x => C.eval interpretation x 0) hsℓ hℓn).trans ?_
  rw [div_le_div_iff₀ hWpos (by positivity)]
  linarith

/-- **Håstad parity correlation bound by AND/OR depth (counting AND/OR gates)**: for `d ≥ 1`,
`s ≥ 2`, and `17 * s * (16 * s + 1) ^ (d - 1) ≤ n`, every circuit of AND/OR depth at most `d` has
parity correlation at most `#{k | op ≠ .not} / 2 ^ s`. -/
theorem abs_expect_signVal_mul_parity_le_card_andOr_of_depthWith_le {n s d : ℕ}
    {C : Circuit signature n 1} (hs : 2 ≤ s) (hd1 : 1 ≤ d)
    (hCd : C.depthWith andOrCost ≤ d) (hn : 17 * s * (16 * s + 1) ^ (d - 1) ≤ n) :
    |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
      (#{k | (C.program.lines k).op ≠ .not} : ℝ) / (2 : ℝ) ^ s :=
  abs_expect_signVal_mul_parity_le_card_andOr_of_wireDepth_le hs
    ((C.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans (by omega)) hn

/-- **Håstad parity correlation bound by AND/OR depth (counting all gates)**:
`|𝔼[signVal (C x) * signVal (parity n x)]| ≤ C.size / 2 ^ s`. -/
theorem abs_expect_signVal_mul_parity_le_of_depthWith_le {n s d : ℕ}
    {C : Circuit signature n 1} (hs : 2 ≤ s) (hd1 : 1 ≤ d)
    (hCd : C.depthWith andOrCost ≤ d) (hn : 17 * s * (16 * s + 1) ^ (d - 1) ≤ n) :
    |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
      (C.size : ℝ) / (2 : ℝ) ^ s := by
  refine (abs_expect_signVal_mul_parity_le_card_andOr_of_depthWith_le hs hd1 hCd hn).trans ?_
  have hle : #{k | (C.program.lines k).op ≠ .not} ≤ C.size :=
    (card_filter_le _ _).trans (by simp only [card_univ, Fintype.card_fin, le_rfl])
  gcongr

/-- **Håstad parity agreement bias bound by AND/OR depth**:
`|Pr[C x = parity n x] - 1 / 2| ≤ C.size / 2 ^ (s + 1)`. -/
theorem abs_dens_agree_parity_sub_half_le_of_depthWith_le {n s d : ℕ}
    {C : Circuit signature n 1} (hs : 2 ≤ s) (hd1 : 1 ≤ d)
    (hCd : C.depthWith andOrCost ≤ d) (hn : 17 * s * (16 * s + 1) ^ (d - 1) ≤ n) :
    |((#{x : BitString n | C.eval interpretation x 0 = parity n x} : ℝ) / 2 ^ n) - 1 / 2| ≤
      (C.size : ℝ) / (2 : ℝ) ^ (s + 1) := by
  rw [abs_dens_agree_parity_sub_half_eq]
  have h := abs_expect_signVal_mul_parity_le_of_depthWith_le hs hd1 hCd hn
  calc |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| / 2
      ≤ ((C.size : ℝ) / (2 : ℝ) ^ s) / 2 := div_le_div_of_nonneg_right h zero_le_two
    _ = (C.size : ℝ) / (2 : ℝ) ^ (s + 1) := by rw [div_div, pow_succ]

/-- One top-gate switching step: if every gate of AND/OR depth at most `j` is `s`-shallow under
`ρ` (`2 ≤ s`) and `w` has AND/OR depth at most `j + 1`, then at most a `2 ^ (-ℓ')` fraction of
`ρ' ∈ ρ.extensions ℓ'` leave `w` `ℓ'`-deep, provided `(16 * (s - 1) + 1) * ℓ' ≤ #ρ.free` and
`1 ≤ ℓ'`. -/
private theorem two_pow_mul_card_filter_not_shallow_top_wire {n g s j ℓ' : ℕ}
    {p : Program signature n g} {ρ : PartialAssignment (Fin n)} (hs : 2 ≤ s)
    (hℓ' : (16 * (s - 1) + 1) * ℓ' ≤ #ρ.free)
    (hgood : ∀ k, p.depthsWith andOrCost k ≤ j → Shallow s ρ fun x => p.eval interpretation x k)
    (w : Wire n g) (hw : p.wireDepthsWith andOrCost w ≤ j + 1)
    (hsℓ' : s ≤ ℓ' ∨ p.wireDepthsWith andOrCost w = j + 1) :
    2 ^ ℓ' * #{ρ' ∈ ρ.extensions ℓ' |
        ¬ Shallow ℓ' ρ' fun x => p.trace interpretation x w} ≤ #(ρ.extensions ℓ') := by
  refine p.wire_induction (P := fun w => p.wireDepthsWith andOrCost w ≤ j + 1 →
    (s ≤ ℓ' ∨ p.wireDepthsWith andOrCost w = j + 1) →
    2 ^ ℓ' * #{ρ' ∈ ρ.extensions ℓ' |
      ¬ Shallow ℓ' ρ' fun x => p.trace interpretation x w} ≤ #(ρ.extensions ℓ'))
    ?_ ?_ w hw hsℓ'
  · intro i _ hcase
    have hsle : s ≤ ℓ' := by
      rcases hcase with h | h
      · exact h
      · change 0 = j + 1 at h
        omega
    have hzero :
        {ρ' ∈ ρ.extensions ℓ' |
          ¬ Shallow ℓ' ρ' fun x => p.trace interpretation x (.input i)} = ∅ :=
      filter_eq_empty_iff.2 fun ρ' _ => not_not.2 (by
        simpa only [Program.trace_input] using shallow_proj (by omega) ρ' i)
    rw [hzero, card_empty, mul_zero]
    exact Nat.zero_le _
  · intro k ih hk hcase
    by_cases hop : (p.lines k).op = .not
    · have hcost : andOrCost (p.lines k).op = 0 := by rw [hop]; rfl
      have hchild_eq : p.wireDepthsWith andOrCost ((p.lines k).wires ⟨0, by simp [hop]⟩) =
          p.wireDepthsWith andOrCost (.gate k) := by
        have hle := p.wireDepthsWith_lines_add_le andOrCost k ⟨0, by simp [hop]⟩
        rw [hcost, add_zero] at hle
        have hge : p.depthsWith andOrCost k ≤
            p.wireDepthsWith andOrCost ((p.lines k).wires ⟨0, by simp [hop]⟩) := by
          have hdef : p.depthsWith andOrCost k =
              (Finset.univ.sup fun a => p.wireDepthsWith andOrCost ((p.lines k).wires a)) +
                andOrCost (p.lines k).op := by
            have h1 : p.depthsWith andOrCost k =
                (p.lines k).depthWith andOrCost (p.wireDepthsWith andOrCost) :=
              (p.lines_eval (depthInterpretation andOrCost) (fun _ => 0) k).symm
            rw [h1, Line.depthWith_eq_sup]
          rw [hdef, hcost, add_zero]
          refine Finset.sup_le fun a _ => ?_
          have ha : a = ⟨0, by simp [hop]⟩ := Fin.ext (by
            have h1 := a.isLt
            simp [hop] at h1
            omega)
          rw [ha]
        exact le_antisymm hle hge
      have hsub :
          {ρ' ∈ ρ.extensions ℓ' | ¬ Shallow ℓ' ρ' fun x => p.trace interpretation x (.gate k)} ⊆
          {ρ' ∈ ρ.extensions ℓ' |
            ¬ Shallow ℓ' ρ' fun x =>
              p.trace interpretation x ((p.lines k).wires ⟨0, by simp [hop]⟩)} := by
        intro ρ' hρ'
        obtain ⟨h1, h2⟩ := mem_filter.1 hρ'
        refine mem_filter.2 ⟨h1, fun hsh => h2 ?_⟩
        convert hsh.not using 1
        ext x
        exact (p.trace_gate interpretation x k).trans
          (interpretation_of_op_eq_not hop (p.trace interpretation x))
      exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans
        (ih ⟨0, by simp [hop]⟩ (hchild_eq ▸ hk) (hchild_eq ▸ hcase))
    · have hargs : ∀ a,
          Shallow ((s - 1) + 1) ρ fun x => p.trace interpretation x ((p.lines k).wires a) :=
        fun a => (Nat.sub_add_cancel (by omega) : s - 1 + 1 = s).symm ▸
          shallow_trace_of_forall_ne_not hs (fun k' _ hk' => hgood k' hk') _ (by
            have hlt := p.wireDepthsWith_lines_add_le andOrCost k a
            rw [andOrCost_eq_one_of_ne_not hop] at hlt
            change p.depthsWith andOrCost k ≤ j + 1 at hk
            omega)
      have hgate : (fun x => p.trace interpretation x (.gate k)) = fun x =>
          interpretation (p.lines k).op fun a =>
            p.trace interpretation x ((p.lines k).wires a) :=
        funext fun x => (p.trace_gate interpretation x k).trans rfl
      rw [hgate]
      exact two_pow_mul_card_filter_not_shallow_le_of_ne_not hop hargs le_rfl hℓ'

/-- Two-stage random-restriction union bound: if a bad event `B` holds on at most a `G / 2 ^ s`
fraction of `withFree (Fin n) ℓ` and every `ρ ∉ B` has at most a `2 ^ (-ℓ')` fraction of bad
extensions in `ρ.extensions ℓ'`, then `B'` holds on at most a `G / 2 ^ s + 1 / 2 ^ ℓ'` fraction
of `withFree (Fin n) ℓ'`. -/
private theorem card_filter_withFree_div_le_of_extensions {n ℓ ℓ' s G : ℕ}
    (hℓ'ℓ : ℓ' ≤ ℓ) (hℓn : ℓ ≤ n) (B B' : PartialAssignment (Fin n) → Prop)
    [DecidablePred B] [DecidablePred B']
    (hB : 2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | B ρ} ≤
      G * #(PartialAssignment.withFree (Fin n) ℓ))
    (hgood : ∀ ρ ∈ PartialAssignment.withFree (Fin n) ℓ, ¬ B ρ →
      2 ^ ℓ' * #{ρ' ∈ ρ.extensions ℓ' | B' ρ'} ≤ #(ρ.extensions ℓ')) :
    (#{ρ' ∈ PartialAssignment.withFree (Fin n) ℓ' | B' ρ'} : ℝ) /
        #(PartialAssignment.withFree (Fin n) ℓ') ≤
      (G : ℝ) / (2 : ℝ) ^ s + 1 / (2 : ℝ) ^ ℓ' := by
  set W := PartialAssignment.withFree (Fin n) ℓ
  set W' := PartialAssignment.withFree (Fin n) ℓ'
  set E : ℕ := ℓ.choose ℓ' * 2 ^ (ℓ - ℓ')
  set F : ℕ := (n - ℓ').choose (ℓ - ℓ')
  have hE_eq (ρ : PartialAssignment (Fin n)) (hρ : ρ ∈ W) : #(ρ.extensions ℓ') = E := by
    rw [PartialAssignment.card_extensions, PartialAssignment.mem_withFree.1 hρ]
  have htot : #W * E = #W' * F := by
    have h := PartialAssignment.sum_card_filter_extensions (ι := Fin n) (fun _ => True) hℓ'ℓ
    simp only [filter_true, Fintype.card_fin] at h
    rwa [sum_congr rfl hE_eq, sum_const, smul_eq_mul] at h
  have hsum_ext : ∑ ρ ∈ W, #{ρ' ∈ ρ.extensions ℓ' | B' ρ'} = #{ρ' ∈ W' | B' ρ'} * F := by
    simpa only [W, W', F, Fintype.card_fin] using
      PartialAssignment.sum_card_filter_extensions (ι := Fin n) B' hℓ'ℓ
  have hFpos : (0 : ℝ) < (F : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : ℓ - ℓ' ≤ n - ℓ')
  have hW'pos : (0 : ℝ) < (#W' : ℝ) := by
    rw [show #W' = n.choose ℓ' * 2 ^ (n - ℓ') by
      simpa only [W', Fintype.card_fin] using PartialAssignment.card_withFree (ι := Fin n) ℓ']
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (hℓ'ℓ.trans hℓn)) (by positivity)
  have hsplit :
      (#{ρ' ∈ W' | B' ρ'} : ℝ) * F ≤ (#{ρ ∈ W | B ρ} : ℝ) * E + (#W : ℝ) * (E / (2 : ℝ) ^ ℓ') := by
    have hR : (#{ρ' ∈ W' | B' ρ'} : ℝ) * F = ∑ ρ ∈ W, (#{ρ' ∈ ρ.extensions ℓ' | B' ρ'} : ℝ) := by
      exact_mod_cast hsum_ext.symm
    rw [hR, ← sum_filter_add_sum_filter_not W B]
    refine add_le_add ?_ ?_
    · calc ∑ ρ ∈ W.filter B, (#{ρ' ∈ ρ.extensions ℓ' | B' ρ'} : ℝ)
          ≤ ∑ _ρ ∈ W.filter B, (E : ℝ) := sum_le_sum fun ρ hρ => by
              rw [← hE_eq ρ (mem_filter.1 hρ).1]; exact_mod_cast card_filter_le _ _
        _ = (#{ρ ∈ W | B ρ} : ℝ) * E := by rw [sum_const, nsmul_eq_mul]
    · calc ∑ ρ ∈ W.filter (fun ρ => ¬ B ρ), (#{ρ' ∈ ρ.extensions ℓ' | B' ρ'} : ℝ)
          ≤ ∑ _ρ ∈ W.filter (fun ρ => ¬ B ρ), ((E : ℝ) / (2 : ℝ) ^ ℓ') :=
            sum_le_sum fun ρ hρ => by
              rw [le_div_iff₀ (by positivity), mul_comm, ← hE_eq ρ (mem_filter.1 hρ).1]
              exact_mod_cast hgood ρ (mem_filter.1 hρ).1 (mem_filter.1 hρ).2
        _ = (#(W.filter fun ρ => ¬ B ρ) : ℝ) * (E / (2 : ℝ) ^ ℓ') := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (#W : ℝ) * (E / (2 : ℝ) ^ ℓ') :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
  have hBR : (#{ρ ∈ W | B ρ} : ℝ) ≤ (G : ℝ) / (2 : ℝ) ^ s * (#W : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]; exact_mod_cast hB
  have htotR : (#W : ℝ) * E = (#W' : ℝ) * F := by exact_mod_cast htot
  rw [div_le_iff₀ hW'pos]
  refine le_of_mul_le_mul_right ?_ hFpos
  calc (#{ρ' ∈ W' | B' ρ'} : ℝ) * F
      ≤ (#{ρ ∈ W | B ρ} : ℝ) * E + (#W : ℝ) * (E / (2 : ℝ) ^ ℓ') := hsplit
    _ ≤ (G : ℝ) / (2 : ℝ) ^ s * (#W : ℝ) * E + (#W : ℝ) * (E / (2 : ℝ) ^ ℓ') := by gcongr
    _ = ((G : ℝ) / (2 : ℝ) ^ s + 1 / (2 : ℝ) ^ ℓ') * ((#W : ℝ) * E) := by ring
    _ = ((G : ℝ) / (2 : ℝ) ^ s + 1 / (2 : ℝ) ^ ℓ') * (#W' : ℝ) * F := by rw [htotR]; ring

/-- **Two-parameter sharp Håstad parity correlation bound (`d - 2` stages plus one top-gate
stage)**: for `d ≥ 2`, `s ≥ 2`, `C.depthWith andOrCost ≤ d`, and
`17 * s * (16 * s + 1) ^ (d - 2) ≤ n`,
`|𝔼[signVal (C x) * signVal (parity n x)]| ≤ #{k | op ≠ .not} / 2 ^ s + 1 / 2 ^ ℓ'` where
`ℓ' = n / 17 / (16 * s + 1) ^ (d - 2) / (16 * (s - 1) + 1)`. -/
theorem abs_expect_signVal_mul_parity_le_add_of_depthWith_le {n s d : ℕ}
    {C : Circuit signature n 1} (hs : 2 ≤ s) (hd2 : 2 ≤ d)
    (hCd : C.depthWith andOrCost ≤ d) (hn : 17 * s * (16 * s + 1) ^ (d - 2) ≤ n) :
    |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
      (#{k | (C.program.lines k).op ≠ .not} : ℝ) / (2 : ℝ) ^ s +
        1 / (2 : ℝ) ^ (n / 17 / (16 * s + 1) ^ (d - 2) / (16 * (s - 1) + 1)) := by
  set e := d - 2
  set ℓ := n / 17 / (16 * s + 1) ^ e
  set ℓ' := ℓ / (16 * (s - 1) + 1)
  obtain ⟨_, hℓn, hB⟩ :=
    two_pow_mul_card_filter_exists_not_shallow_le_card_andOr (p := C.program) hs hn
  have hℓ'ℓ : ℓ' ≤ ℓ := Nat.div_le_self _ _
  have hw_le : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ e + 2 :=
    (C.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans (by omega)
  by_cases hlow : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ e + 1
  · exact (abs_expect_signVal_mul_parity_le_card_andOr_of_wireDepth_le hs hlow hn).trans
      (le_add_of_nonneg_right (by positivity))
  · have hweq : C.program.wireDepthsWith andOrCost (C.outputs 0) = e + 2 := by omega
    refine (abs_expect_signVal_mul_parity_le_of_withFree
      (fun x => C.eval interpretation x 0) le_rfl (hℓ'ℓ.trans hℓn)).trans ?_
    refine card_filter_withFree_div_le_of_extensions hℓ'ℓ hℓn _ _ hB fun ρ hρ hnb => ?_
    exact two_pow_mul_card_filter_not_shallow_top_wire (j := e + 1) hs
      (by rw [PartialAssignment.mem_withFree.1 hρ]; exact Nat.mul_div_le ℓ _)
      (fun k hk => by_contra fun hd => hnb ⟨k, hk, hd⟩) (C.outputs 0) hw_le (Or.inr hweq)

/-- **Håstad exponential parity correlation bound (real exponent `1 / d`)**: for `d ≥ 1` and
`n ≥ 34 ^ d`, every circuit of AND/OR depth at most `d` has
`|𝔼[signVal (C x) * signVal (parity n x)]| ≤ 2 * C.size / 2 ^ (n ^ (1 / d) / 17)`. -/
theorem abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le {n d : ℕ}
    {C : Circuit signature n 1} (hd1 : 1 ≤ d) (hCd : C.depthWith andOrCost ≤ d)
    (hn : 34 ^ d ≤ n) :
    |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
      2 * (C.size : ℝ) / (2 : ℝ) ^ ((n : ℝ) ^ (((d : ℕ) : ℝ)⁻¹) / 17) := by
  set r := (n : ℝ) ^ (((d : ℕ) : ℝ)⁻¹)
  have hd0 : d ≠ 0 := by omega
  have hr : r ^ d = n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hd0
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hr34 : (34 : ℝ) ≤ r := le_of_pow_le_pow_left₀ hd0 hr0 (by rw [hr]; exact_mod_cast hn)
  set s := ⌊r / 17⌋₊
  have hs : 2 ≤ s := Nat.le_floor (by linarith)
  have hsr : (17 * s : ℝ) ≤ r := by linarith [Nat.floor_le (div_nonneg hr0 (Nat.ofNat_nonneg 17))]
  have hsn : (17 * s) ^ d ≤ n := by
    exact_mod_cast (pow_le_pow_left₀ (a := ((17 * s : ℕ) : ℝ)) (Nat.cast_nonneg _)
      (by exact_mod_cast hsr) d).trans_eq hr
  have hmul : 17 * s * (16 * s + 1) ^ (d - 1) ≤ n := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    exact (Nat.mul_le_mul_left (17 * s) (Nat.pow_le_pow_left (by omega) e)).trans
      (pow_succ' (17 * s) e ▸ hsn)
  have hcorr := abs_expect_signVal_mul_parity_le_of_depthWith_le hs hd1 hCd hmul
  have hpow : (2 : ℝ) ^ (r / 17) ≤ 2 * (2 : ℝ) ^ s := by
    calc (2 : ℝ) ^ (r / 17) ≤ (2 : ℝ) ^ ((s + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by push_cast; exact (Nat.lt_floor_add_one _).le)
      _ = 2 * (2 : ℝ) ^ s := by rw [Real.rpow_natCast, pow_succ']
  refine hcorr.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (C.size : ℝ) * (2 : ℝ) ^ (r / 17) ≤ (C.size : ℝ) * (2 * (2 : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = 2 * (C.size : ℝ) * (2 : ℝ) ^ s := by ring

/-- **Håstad exponential parity correlation bound for formulas**: every unbounded fan-in formula
of AND/OR depth at most `d ≥ 1` on `n ≥ 34 ^ d` bits has
`|𝔼[signVal (F.eval x) * signVal (parity n x)]| ≤ 2 * F.size / 2 ^ (n ^ (1 / d) / 17)`. -/
theorem abs_expect_signVal_mul_parity_le_rpow_of_formula {n d : ℕ}
    {F : Formula signature n} (hd1 : 1 ≤ d) (hFd : F.depthWith andOrCost ≤ d)
    (hn : 34 ^ d ≤ n) :
    |𝔼 x : BitString n, signVal (F.eval interpretation x) * signVal (parity n x)| ≤
      2 * (F.size : ℝ) / (2 : ℝ) ^ ((n : ℝ) ^ (((d : ℕ) : ℝ)⁻¹) / 17) := by
  have heq : (fun x => signVal (F.eval interpretation x) * signVal (parity n x)) =
      fun x => signVal (F.toCircuit.eval interpretation x 0) * signVal (parity n x) :=
    funext fun x => by rw [F.eval_toCircuit]
  rw [heq, ← F.size_toCircuit]
  exact abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le hd1
    ((F.depthWith_toCircuit_le andOrCost).trans hFd) hn

/-- **Asymptotic exponential parity inapproximability for `AC⁰`**: for every depth `d ≥ 1` and
every polynomially bounded circuit-size function `size`, eventually every `n`-input circuit of
AND/OR depth at most `d` and size at most `size n` has parity correlation at most
`2 ^ (-n ^ (1 / d) / 34)`. -/
theorem eventually_abs_expect_signVal_mul_parity_le_of_polySize {d : ℕ} (hd1 : 1 ≤ d)
    {size : ℕ → ℕ} (hsize : PolynomiallyBounded size) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ d → C.size ≤ size n →
      |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
        (2 : ℝ) ^ (-((n : ℝ) ^ (((d : ℕ) : ℝ)⁻¹) / 34)) := by
  obtain ⟨m_size, hm_size⟩ := hsize
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hm_size
  have hpoly : PolynomiallyBounded (fun m : ℕ => 2 * ((34 * (m + 1)) ^ d) ^ m_size) := by fun_prop
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hpoly.eventually_lt_two_pow
  refine Filter.eventually_atTop.2
    ⟨max (34 ^ d) (max N₁ ((34 * (M₀ + 1)) ^ d)), fun n hn C hCd hCs => ?_⟩
  have hn34 : 34 ^ d ≤ n := le_trans (le_max_left _ _) hn
  have hN₁n : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hMn : (34 * (M₀ + 1)) ^ d ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hd0 : d ≠ 0 := by omega
  set r := (n : ℝ) ^ (((d : ℕ) : ℝ)⁻¹)
  have hr : r ^ d = n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hd0
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set m := ⌊r / 34⌋₊
  have hm_ge : M₀ + 1 ≤ m := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 34)]
    have hpow : (((34 * (M₀ + 1) : ℕ) : ℝ)) ^ d ≤ r ^ d := by
      rw [hr]; exact_mod_cast hMn
    have := le_of_pow_le_pow_left₀ hd0 hr0 hpow
    cast_linarith
  have hn_le_m : n ≤ (34 * (m + 1)) ^ d := by
    have hrm : r ≤ 34 * ((m + 1 : ℕ) : ℝ) := by
      have := (Nat.lt_floor_add_one (r / 34)).le
      cast_linarith
    have hpow : r ^ d ≤ (34 * ((m + 1 : ℕ) : ℝ)) ^ d := pow_le_pow_left₀ hr0 hrm d
    rw [hr] at hpow
    exact_mod_cast hpow
  have hsz_le : 2 * (C.size : ℝ) ≤ (2 : ℝ) ^ (r / 34) := by
    have h1 : C.size ≤ n ^ m_size := hCs.trans (hN₁ n hN₁n)
    have h2 : n ^ m_size ≤ ((34 * (m + 1)) ^ d) ^ m_size := Nat.pow_le_pow_left hn_le_m m_size
    have h3 : 2 * C.size ≤ 2 ^ m :=
      (Nat.mul_le_mul_left 2 (h1.trans h2)).trans (hM₀ m (by omega)).le
    have h3R : 2 * (C.size : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h3
    have hm_le_r : (m : ℝ) ≤ r / 34 := Nat.floor_le (div_nonneg hr0 (by norm_num))
    calc 2 * (C.size : ℝ) ≤ (2 : ℝ) ^ m := h3R
      _ = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
      _ ≤ (2 : ℝ) ^ (r / 34) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le_r
  have hcorr := abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le hd1 hCd hn34
  refine hcorr.trans ?_
  rw [Real.rpow_neg zero_le_two, inv_eq_one_div ((2 : ℝ) ^ (r / 34)),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc 2 * (C.size : ℝ) * (2 : ℝ) ^ (r / 34)
      ≤ (2 : ℝ) ^ (r / 34) * (2 : ℝ) ^ (r / 34) :=
        mul_le_mul_of_nonneg_right hsz_le (by positivity)
    _ = (2 : ℝ) ^ (r / 34 + r / 34) := (Real.rpow_add two_pos _ _).symm
    _ = (2 : ℝ) ^ (r / 17) := by congr 1; ring

end Cslib.Circuits.Boolean.Unbounded
