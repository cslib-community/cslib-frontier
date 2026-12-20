/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.FourierLevelL1
public import CslibFrontier.Foundations.BooleanAnalysis.RealMultilinear
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Restriction
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity

/-!
# Level-2 Fourier `ℓ₁` bounds and shifted Hessian bounds for `AC⁰`

This module proves explicit upper bounds on the level-`k` Fourier `ℓ₁` weight of decision trees,
the level-2 Fourier `ℓ₁` weight of unbounded fan-in constant-depth Boolean circuits (`AC⁰`), and
the shifted multilinear-extension Hessian `ℓ₁` norm on the box `[-1/2, 1/2]^M`, following the
random-restriction framework of [Hastad1986], [LinialMansourNisan1993], and [Tal2017].

## Main definitions

* `Cslib.BitString.shiftedCoeff`: the Taylor/shifted multilinear coefficients around a base point
  `z : ι → ℝ`.
* `Cslib.Circuits.Boolean.Unbounded.ac0L1TwoBound`: explicit level-2 Fourier `ℓ₁` upper bound
  formula for unbounded fan-in circuits (with exponent `2 * d`, inheriting `Hastad.lean`'s depth-`d`
  switching bound rather than [Tal2017]'s tighter `2 * (d - 1)`).

## Main results

* `Cslib.DecisionTree.fourierLevelL1_le_choose`: for any `g : β → ℝ` with `∀ b, |g b| ≤ 1` and any
  decision tree `t`, `L_{1,k}(g ∘ t.eval) ≤ Nat.choose t.depth k`.
* `Cslib.DecisionTree.fourierLevelL1_signVal_le_choose`: specialization to `signVal ∘ t.eval`.
* `Cslib.Circuits.Boolean.Unbounded.fourierLevelL1_two_le_of_computes`: explicit level-2 Fourier
  `ℓ₁` upper bound for unbounded fan-in circuits of bounded depth and size.
* `Cslib.Circuits.Boolean.Unbounded.ac0L1TwoBound_le_simplified`: simplified polynomial upper
  bound `8 * (16 * s + 1) ^ (2 * d) * (s ^ 2 + (S / 2 ^ s) * M ^ 2)` on `ac0L1TwoBound`.
* `Cslib.Circuits.Boolean.Unbounded.fourierLevelL1_two_restrict_le`: restriction-closed version
  using `Unbounded.restrictCircuit`.
* `Cslib.BitString.multilinearExt_add`: exact shift identity
  `multilinearExt f (z + w) = ∑ S, shiftedCoeff f z S * ∏ i ∈ S, w i`.
* `Cslib.BitString.abs_shiftedCoeff_le_two_pow`: pointwise bound `|shiftedCoeff f z S| ≤ 2 ^ #S`
  inside `[-1/2, 1/2]^ι`.
* `Cslib.Circuits.Boolean.Unbounded.sum_abs_shiftedCoeff_two_le_of_computes`: explicit level-2
  shifted Hessian `ℓ₁` bound on `[-1/2, 1/2]^M` for `AC⁰` circuits.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.DecisionTree

open Finset BitString
open scoped BigOperators

section LevelL1

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- **Decision-tree level-`k` Fourier `ℓ₁` bound**: for any bounded leaf valuation `|g b| ≤ 1` and
any decision tree `t`, the level-`k` Fourier `ℓ₁` weight of `g ∘ t.eval` is at most
`Nat.choose t.depth k`. -/
theorem fourierLevelL1_le_choose (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1)
    (t : DecisionTree ι β) (k : ℕ) :
    fourierLevelL1 (fun x => g (t.eval x)) k ≤ Nat.choose t.depth k := by
  induction hd : t.depth using Nat.strong_induction_on generalizing t k with
  | ind d ih =>
    cases k with
    | zero => simpa using fourierLevelL1_le_choose_card (fun x => hg (t.eval x)) 0
    | succ k' =>
      cases t with
      | leaf v => simp [fourierLevelL1_const (g v) (Nat.succ_pos k')]
      | node i t₀ t₁ =>
        simp only [depth_node] at hd
        set m := max t₀.depth t₁.depth
        let ρ b : PartialAssignment ι := Function.update PartialAssignment.empty i (some b)
        set t₀' := t₀.restrict (ρ false)
        set t₁' := t₁.restrict (ρ true)
        have hign (b : Bool) (u : DecisionTree ι β) {S : Finset ι} (hS : i ∈ S) :
            fourierCoeff (fun x => g ((u.restrict (ρ b)).eval x)) S = 0 :=
          fourierCoeff_eq_zero_of_update_eq (fun _ _ => congrArg g (by simp [eval_restrict, ρ])) hS
        have hbound (F : Finset ι → ℝ) (r : ℕ)
            (hF : ∀ S, i ∉ S → F S ≤ (|fourierCoeff (fun x => g (t₀'.eval x)) S| +
              |fourierCoeff (fun x => g (t₁'.eval x)) S|) / 2) :
            ∑ S : Finset ι with i ∉ S, (if #S = r then F S else 0) ≤ Nat.choose m r := by
          have hsub (u : DecisionTree ι β) (hu : u.depth ≤ m) :=
            (ih u.depth (by omega) u r rfl).trans (Nat.cast_le.2 (Nat.choose_le_choose r hu))
          have hle : ∑ S : Finset ι with i ∉ S, (if #S = r then F S else 0) ≤
              ∑ S : Finset ι with #S = r, (|fourierCoeff (fun x => g (t₀'.eval x)) S| +
                |fourierCoeff (fun x => g (t₁'.eval x)) S|) / 2 :=
            (sum_le_sum fun S hS => by
              split_ifs
              · exact hF S (mem_filter.1 hS).2
              · rfl).trans
              ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
                by positivity).trans_eq (sum_filter _ _).symm)
          rw [← sum_div, sum_add_distrib, ← fourierLevelL1, ← fourierLevelL1] at hle
          linarith [hsub t₀' ((depth_restrict_le _ _).trans (le_max_left _ _)),
            hsub t₁' ((depth_restrict_le _ _).trans (le_max_right _ _))]
        rw [show (fun x => g ((node i t₀ t₁).eval x)) = fun x => g ((node i t₀' t₁').eval x) from
          funext fun x => congrArg g <| by
            cases hx : x i <;>
              simp only [eval_node, hx, Bool.cond_false, Bool.cond_true, t₀', t₁', ρ,
                eval_restrict, PartialAssignment.fill_update_empty] <;>
              rw [← hx, Function.update_eq_self],
          fourierLevelL1, sum_filter, ← sum_filter_add_sum_filter_not univ (i ∈ ·),
          sum_filter_mem_eq_sum_filter_notMem i, ← hd, Nat.choose_succ_succ, Nat.cast_add]
        refine add_le_add ?_ ?_
        · refine (sum_congr rfl fun S hS => by
            simp only [card_insert_of_notMem (mem_filter.1 hS).2,
              Nat.add_right_cancel_iff]).trans_le
            (hbound (fun S => |fourierCoeff (fun x => g ((node i t₀' t₁').eval x)) (insert i S)|)
              k' fun S hi => ?_)
          have hsym : symmDiff {i} (insert i S) = S := by
            ext j
            by_cases hj : j = i <;> simp [mem_symmDiff, hj, hi]
          rw [fourierCoeff_eval_node, hign false t₀ (mem_insert_self i S),
            hign true t₁ (mem_insert_self i S), add_zero, zero_div, zero_add, hsym, abs_div,
            abs_two]
          exact div_le_div_of_nonneg_right (abs_sub _ _) zero_le_two
        · refine hbound _ (k' + 1) fun S hi => ?_
          have hiSym : i ∈ symmDiff {i} S := mem_symmDiff.2 (Or.inl ⟨mem_singleton_self i, hi⟩)
          rw [fourierCoeff_eval_node, hign false t₀ hiSym, hign true t₁ hiSym, sub_self, zero_div,
            add_zero, abs_div, abs_two]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two

/-- Specialization of `fourierLevelL1_le_choose` to `signVal ∘ t.eval` for Boolean decision
trees. -/
theorem fourierLevelL1_signVal_le_choose (t : DecisionTree ι Bool) (k : ℕ) :
    fourierLevelL1 (fun x => signVal (t.eval x)) k ≤ Nat.choose t.depth k :=
  fourierLevelL1_le_choose signVal (fun b => (abs_signVal b).le) t k

end LevelL1

end Cslib.DecisionTree

namespace Cslib.BitString

open Finset
open scoped BigOperators

section RestrictionAveraging

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summing any real-valued functional over `(J, z)` with `#J = ℓ` counts each partial assignment
in `withFree ι ℓ` exactly `2 ^ ℓ` times. -/
private theorem sum_powersetCard_sum_outside (Φ : PartialAssignment ι → ℝ) (ℓ : ℕ) :
    ∑ J ∈ (univ : Finset ι).powersetCard ℓ, ∑ z : ι → Bool, Φ (PartialAssignment.outside J z) =
      (2 : ℝ) ^ ℓ * ∑ ρ ∈ PartialAssignment.withFree ι ℓ, Φ ρ := by
  calc ∑ J ∈ (univ : Finset ι).powersetCard ℓ, ∑ z : ι → Bool, Φ (PartialAssignment.outside J z)
      = ∑ J ∈ (univ : Finset ι).powersetCard ℓ,
          ∑ ρ ∈ PartialAssignment.withFree ι ℓ,
            ∑ z : ι → Bool with PartialAssignment.outside J z = ρ, Φ ρ :=
        sum_congr rfl fun J hJ => by
          rw [← sum_fiberwise_of_maps_to (t := PartialAssignment.withFree ι ℓ)
            (g := PartialAssignment.outside J) (fun z _ => PartialAssignment.mem_withFree.2
            (by rw [PartialAssignment.free_outside]; exact (mem_powersetCard.1 hJ).2))]
          exact sum_congr rfl fun ρ _ => sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2]
    _ = ∑ ρ ∈ PartialAssignment.withFree ι ℓ,
          ((∑ J ∈ (univ : Finset ι).powersetCard ℓ,
            #{z : ι → Bool | PartialAssignment.outside J z = ρ} : ℕ) : ℝ) * Φ ρ := by
        rw [sum_comm]
        exact sum_congr rfl fun ρ _ => by simp [sum_mul]
    _ = (2 : ℝ) ^ ℓ * ∑ ρ ∈ PartialAssignment.withFree ι ℓ, Φ ρ := by
        rw [mul_sum]
        refine sum_congr rfl fun ρ hρ => ?_
        rw [PartialAssignment.sum_card_filter_outside (· = ρ) ℓ, filter_eq', ite_eq_left hρ]
        simp

/-- **Random-restriction averaging inequality for level-`k` Fourier `ℓ₁` weight**:
for `k ≤ ℓ ≤ M`, `fourierLevelL1 f k` is at most `(M.choose k / ℓ.choose k)` times the average of
`fourierLevelL1 (f ∘ ρ.fill) k` over `ρ ∈ withFree (Fin M) ℓ`. -/
private theorem fourierLevelL1_le_expect_withFree {M ℓ k : ℕ} (hkℓ : k ≤ ℓ) (hℓM : ℓ ≤ M)
    (f : BitString M → ℝ) :
    fourierLevelL1 f k ≤
      ((M.choose k : ℝ) / (ℓ.choose k : ℝ)) *
        𝔼 ρ ∈ PartialAssignment.withFree (Fin M) ℓ, fourierLevelL1 (fun x => f (ρ.fill x)) k := by
  set E := 𝔼 ρ ∈ PartialAssignment.withFree (Fin M) ℓ, fourierLevelL1 (fun x => f (ρ.fill x)) k
  have hstep1 : ((M - k).choose (ℓ - k) : ℝ) * fourierLevelL1 f k ≤
      ∑ J ∈ (univ : Finset (Fin M)).powersetCard ℓ,
        𝔼 z : BitString M,
          fourierLevelL1 (fun x => f ((PartialAssignment.outside J z).fill x)) k := by
    rw [fourierLevelL1, mul_sum]
    calc ∑ S : Finset (Fin M) with #S = k, ((M - k).choose (ℓ - k) : ℝ) * |fourierCoeff f S|
        ≤ ∑ S : Finset (Fin M) with #S = k, ∑ J ∈ (univ : Finset (Fin M)).powersetCard ℓ,
            𝔼 z : BitString M, |fourierCoeff (fun x => f (J.piecewise x z)) S| :=
          sum_le_sum fun S hS => by
            have hc : #(((univ : Finset (Fin M)).powersetCard ℓ).filter (S ⊆ ·)) =
                (M - k).choose (ℓ - k) := by
              simpa only [card_univ, Fintype.card_fin, (mem_filter.1 hS).2] using
                card_filter_powersetCard_subset S univ ℓ (subset_univ S)
                  ((mem_filter.1 hS).2 ▸ hkℓ)
            rw [← hc, ← nsmul_eq_mul, ← sum_const]
            refine (sum_le_sum fun J hJ => ?_).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
                expect_nonneg fun _ _ => abs_nonneg _)
            rw [show |fourierCoeff f S| = |𝔼 z, fourierCoeff (fun x => f (J.piecewise x z)) S| by
              rw [show (𝔼 z, fourierCoeff (fun x => f (J.piecewise x z)) S) =
                  fourierCoeff (fun x => 𝔼 z, f (J.piecewise x z)) S by
                simp only [fourierCoeff, expect_mul]
                exact expect_comm _ _ _,
                fourierCoeff_expect_piecewise, ite_eq_left (mem_filter.1 hJ).2]]
            exact abs_expect_le _ _
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun J _ => by
            rw [← expect_sum_comm]
            exact expect_congr rfl fun z _ => by
              simp only [fourierLevelL1, PartialAssignment.fill_outside]
  have hstep2 :
      ∑ J ∈ (univ : Finset (Fin M)).powersetCard ℓ, 𝔼 z : BitString M,
          fourierLevelL1 (fun x => f ((PartialAssignment.outside J z).fill x)) k =
      (M.choose ℓ : ℝ) * E := by
    simp only [E, expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, PartialAssignment.card_withFree, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← sum_div,
      sum_powersetCard_sum_outside (fun ρ => fourierLevelL1 (fun x => f (ρ.fill x)) k) ℓ,
      show (2 : ℝ) ^ M = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (M - ℓ) by rw [← pow_add, Nat.add_sub_of_le hℓM]]
    have : (0 : ℝ) < M.choose ℓ := Nat.cast_pos.2 (Nat.choose_pos hℓM)
    field_simp
  have hch : (M.choose ℓ : ℝ) * (ℓ.choose k : ℝ) =
      (M.choose k : ℝ) * ((M - k).choose (ℓ - k) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := M) (k := ℓ) (s := k) hkℓ
  have hps : (0 : ℝ) < ((M - k).choose (ℓ - k) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (Nat.sub_le_sub_right hℓM k))
  have hpl : (0 : ℝ) < (ℓ.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkℓ)
  rw [hstep2] at hstep1
  rw [div_mul_eq_mul_div, le_div_iff₀ hpl]
  refine le_of_mul_le_mul_left ?_ hps
  calc ((M - k).choose (ℓ - k) : ℝ) * (fourierLevelL1 f k * (ℓ.choose k : ℝ))
      ≤ (ℓ.choose k : ℝ) * ((M.choose ℓ : ℝ) * E) := by
        linarith [mul_le_mul_of_nonneg_left hstep1 hpl.le]
    _ = ((M - k).choose (ℓ - k) : ℝ) * ((M.choose k : ℝ) * E) := by
        rw [← mul_assoc, mul_comm (ℓ.choose k : ℝ), hch]
        ring

end RestrictionAveraging

/-! ### Shifted multilinear coefficients -/

section ShiftedCoeff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The shifted multilinear (Taylor) coefficients of `f` centered at `z : ι → ℝ`. -/
@[expose] noncomputable def shiftedCoeff (f : (ι → Bool) → ℝ) (z : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T : Finset ι with S ⊆ T, fourierCoeff f T * ∏ i ∈ T \ S, z i

/-- The shifted coefficient at `∅` is `multilinearExt f z`. -/
theorem shiftedCoeff_empty (f : (ι → Bool) → ℝ) (z : ι → ℝ) :
    shiftedCoeff f z ∅ = multilinearExt f z := by
  simp only [shiftedCoeff, multilinearExt, empty_subset, filter_true, sdiff_empty]

/-- **Exact shift identity for the multilinear extension**:
`multilinearExt f (z + w) = ∑ S, shiftedCoeff f z S * ∏ i ∈ S, w i`. -/
theorem multilinearExt_add (f : (ι → Bool) → ℝ) (z w : ι → ℝ) :
    multilinearExt f (z + w) = ∑ S : Finset ι, shiftedCoeff f z S * ∏ i ∈ S, w i := by
  calc multilinearExt f (z + w)
      = ∑ T : Finset ι, ∑ S : Finset ι,
          if S ⊆ T then fourierCoeff f T * ((∏ i ∈ S, w i) * ∏ i ∈ T \ S, z i) else 0 :=
        sum_congr rfl fun T _ => by
          rw [← sum_filter, show univ.filter (· ⊆ T) = T.powerset by ext; simp, ← mul_sum,
            ← prod_add]
          exact congrArg _ (prod_congr rfl fun i _ => add_comm (z i) (w i))
    _ = ∑ S : Finset ι, shiftedCoeff f z S * ∏ i ∈ S, w i := by
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_filter, shiftedCoeff, sum_mul]
        exact sum_congr rfl fun T _ => by ring

/-- Single-coordinate random-restriction probability weight for a base point `u ∈ [-1/2, 1/2]`:
keeps the coordinate free with weight `1/2`, fixes it to `false` with `(1 + 2 u) / 4`, and fixes
it to `true` with `(1 - 2 u) / 4`. -/
private noncomputable def restrWeight (u : ℝ) : Option Bool → ℝ
  | none => 1 / 2
  | some b => (1 + 2 * signVal b * u) / 4

private theorem restrWeight_nonneg {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ∀ o : Option Bool, 0 ≤ restrWeight u o
  | none => by norm_num [restrWeight]
  | some b => by
    have ⟨h1, h2⟩ := abs_le.1 hu
    cases b <;> simp only [restrWeight, signVal_false, signVal_true] <;> linarith

private theorem sum_restrWeight (u : ℝ) : ∑ o : Option Bool, restrWeight u o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [restrWeight, signVal_false, signVal_true]
  ring

/-- Product random-restriction weight on `PartialAssignment ι` matching `z : ι → ℝ`. -/
private noncomputable def restrProdWeight (z : ι → ℝ) (ρ : PartialAssignment ι) : ℝ :=
  ∏ i : ι, restrWeight (z i) (ρ i)

omit [DecidableEq ι] in
private theorem restrProdWeight_nonneg {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2)
    (ρ : PartialAssignment ι) : 0 ≤ restrProdWeight z ρ :=
  prod_nonneg fun i _ => restrWeight_nonneg (hz i) (ρ i)

private theorem sum_restrProdWeight (z : ι → ℝ) :
    ∑ ρ : PartialAssignment ι, restrProdWeight z ρ = 1 := by
  simp only [restrProdWeight]
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => sum_restrWeight (z i)

/-- **Exact random-restriction representation of shifted coefficients**:
averaging `fourierCoeff (fun x => f (ρ.fill x)) S` under `restrProdWeight z` equals
`(1 / 2) ^ #S * shiftedCoeff f z S`. -/
private theorem sum_restrProdWeight_mul_fourierCoeff (f : (ι → Bool) → ℝ) (z : ι → ℝ)
    (S : Finset ι) :
    ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * fourierCoeff (fun x => f (ρ.fill x)) S =
      (1 / 2 : ℝ) ^ #S * shiftedCoeff f z S := by
  have hpoint (x : ι → Bool) :
      ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * f (ρ.fill x) =
        ∑ T : Finset ι, ((1 / 2 : ℝ) ^ #T * shiftedCoeff f z T) * chi ℝ T x := by
    have hprod (T : Finset ι) (u : ι → ℝ) : ∏ i ∈ T, u i = ∏ i : ι, if i ∈ T then u i else 1 := by
      rw [prod_ite_mem, univ_inter]
    have havg : ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * f (ρ.fill x) =
        multilinearExt f (z + fun i => (1 / 2 : ℝ) * signVal (x i)) := by
      have hexp (ρ : PartialAssignment ι) : restrProdWeight z ρ * f (ρ.fill x) =
          ∑ T : Finset ι, fourierCoeff f T * ∏ i : ι, restrWeight (z i) (ρ i) *
            if i ∈ T then (ρ i).elim (signVal (x i)) signVal else 1 := by
        rw [show f (ρ.fill x) = multilinearExt (f ∘ ρ.fill) (fun i => signVal (x i)) from
            (multilinearExt_signVal (f ∘ ρ.fill) x).symm,
          multilinearExt_comp_fill, multilinearExt, mul_sum]
        refine sum_congr rfl fun T _ => ?_
        rw [restrProdWeight, mul_left_comm, hprod T, ← prod_mul_distrib]
      simp_rw [hexp]
      rw [sum_comm, multilinearExt]
      refine sum_congr rfl fun T _ => ?_
      rw [← mul_sum, (Fintype.prod_sum fun i o => restrWeight (z i) o *
        if i ∈ T then o.elim (signVal (x i)) signVal else 1).symm, hprod T]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      split_ifs
      · simp only [Fintype.sum_option, Fintype.sum_bool, Option.elim_none, Option.elim_some,
          restrWeight, signVal_false, signVal_true, Pi.add_apply]
        ring
      · simp only [mul_one, sum_restrWeight]
    rw [havg, multilinearExt_add]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_mul_distrib, prod_const, ← chi_eq_prod_signVal]
    ring
  have hL : fourierCoeff
      (fun x => ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * f (ρ.fill x)) S =
      ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * fourierCoeff (fun x => f (ρ.fill x)) S := by
    simp only [fourierCoeff, sum_mul, expect_sum_comm, mul_assoc, ← mul_expect]
  have hR : fourierCoeff (fun x => ∑ T : Finset ι, ((1 / 2 : ℝ) ^ #T * shiftedCoeff f z T) *
        chi ℝ T x) S = (1 / 2 : ℝ) ^ #S * shiftedCoeff f z S := by
    simp only [fourierCoeff, sum_mul, expect_sum_comm, mul_assoc, ← mul_expect, expect_chi_mul_chi,
      mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [← hL, show (fun x => ∑ ρ, restrProdWeight z ρ * f (ρ.fill x)) = _ from funext hpoint, hR]

/-- **Pointwise bound on shifted coefficients inside `[-1/2, 1/2]^ι`**:
when `∀ x, |f x| ≤ 1` and `∀ i, |z i| ≤ 1 / 2`, every shifted coefficient satisfies
`|shiftedCoeff f z S| ≤ 2 ^ #S`. -/
theorem abs_shiftedCoeff_le_two_pow {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2) (S : Finset ι) :
    |shiftedCoeff f z S| ≤ (2 : ℝ) ^ #S := by
  have h1 : (1 / 2 : ℝ) ^ #S * |shiftedCoeff f z S| ≤ 1 := by
    rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ #S), ← abs_mul,
      ← sum_restrProdWeight_mul_fourierCoeff]
    calc _ ≤ ∑ ρ : PartialAssignment ι,
            |restrProdWeight z ρ * fourierCoeff (fun x => f (ρ.fill x)) S| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ : PartialAssignment ι, restrProdWeight z ρ := sum_le_sum fun ρ _ => by
          rw [abs_mul, abs_of_nonneg (restrProdWeight_nonneg hz ρ)]
          exact mul_le_of_le_one_right (restrProdWeight_nonneg hz ρ)
            (abs_fourierCoeff_le_one_of_abs_le_one (fun x => hf (ρ.fill x)) S)
      _ = 1 := sum_restrProdWeight z
  rw [one_div, inv_pow, inv_mul_eq_div, div_le_one (by positivity)] at h1
  exact h1

/-- **Random-restriction bound on level-`k` shifted coefficients**:
if `|z i| ≤ 1 / 2` for all `i`, and every restriction `f ∘ ρ.fill` has level-`k` Fourier `ℓ₁`
weight at most `B`, then `∑ S with #S = k, |shiftedCoeff f z S| ≤ 2 ^ k * B`. -/
private theorem sum_abs_shiftedCoeff_le_of_forall_restrict (f : (ι → Bool) → ℝ)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2) (k : ℕ) {B : ℝ}
    (hB : ∀ ρ : PartialAssignment ι, fourierLevelL1 (fun x => f (ρ.fill x)) k ≤ B) :
    ∑ S : Finset ι with #S = k, |shiftedCoeff f z S| ≤ (2 : ℝ) ^ k * B := by
  have hstep : (1 / 2 : ℝ) ^ k * ∑ S : Finset ι with #S = k, |shiftedCoeff f z S| ≤ B := by
    rw [mul_sum]
    calc ∑ S : Finset ι with #S = k, (1 / 2 : ℝ) ^ k * |shiftedCoeff f z S|
        = ∑ S : Finset ι with #S = k,
            |∑ ρ : PartialAssignment ι,
              restrProdWeight z ρ * fourierCoeff (fun x => f (ρ.fill x)) S| :=
          sum_congr rfl fun S hS => by
            rw [sum_restrProdWeight_mul_fourierCoeff, (mem_filter.1 hS).2, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
      _ ≤ ∑ S : Finset ι with #S = k, ∑ ρ : PartialAssignment ι,
            restrProdWeight z ρ * |fourierCoeff (fun x => f (ρ.fill x)) S| :=
          sum_le_sum fun S _ => (abs_sum_le_sum_abs _ _).trans_eq <|
            sum_congr rfl fun ρ _ => by rw [abs_mul, abs_of_nonneg (restrProdWeight_nonneg hz ρ)]
      _ = ∑ ρ : PartialAssignment ι,
            restrProdWeight z ρ * fourierLevelL1 (fun x => f (ρ.fill x)) k := by
          rw [sum_comm]
          exact sum_congr rfl fun ρ _ => by rw [fourierLevelL1, mul_sum]
      _ ≤ ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * B :=
          sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hB ρ) (restrProdWeight_nonneg hz ρ)
      _ = B := by rw [← sum_mul, sum_restrProdWeight, one_mul]
  rw [one_div, inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hstep
  linarith

end ShiftedCoeff

end Cslib.BitString

/-! ### Unbounded fan-in `AC⁰` level-2 Fourier `ℓ₁` bounds -/

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.DecisionTree Finset
open scoped BigOperators

/-- Explicit level-2 Fourier `ℓ₁` upper bound formula for an `M`-input depth-`d` size-`S` circuit
at switching parameter `s` (carrying exponent `2 * d` from `Hastad.lean`'s depth-`d` switching
bound, vs [Tal2017]'s tighter `2 * (d - 1)`). -/
@[expose] noncomputable def ac0L1TwoBound (M d S s : ℕ) : ℝ :=
  ((M.choose 2 : ℝ) / ((M / (16 * s + 1) ^ d).choose 2 : ℝ)) *
    ((s.choose 2 : ℝ) + ((S : ℝ) / (2 : ℝ) ^ s) * (M.choose 2 : ℝ))

/-- **Level-2 Fourier `ℓ₁` bound for `AC⁰` circuits**: if an unbounded fan-in circuit `C` of depth
at most `d` and size at most `S` computes `f : BooleanFunction M`, then for every `s ≥ 2` with
`2 ≤ M / (16 * s + 1) ^ d`,
`fourierLevelL1 (fun x => signVal (f x)) 2 ≤ ac0L1TwoBound M d S s`. -/
theorem fourierLevelL1_two_le_of_computes {M d S s : ℕ} {f : BooleanFunction M}
    {C : Circuit signature M 1} (hC : C.Computes interpretation (single f))
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ M / (16 * s + 1) ^ d) :
    fourierLevelL1 (fun x => signVal (f x)) 2 ≤ ac0L1TwoBound M d S s := by
  set ℓ := M / (16 * s + 1) ^ d
  have hℓM : ℓ ≤ M := Nat.div_le_self M _
  have hℓpos : (0 : ℝ) < (ℓ.choose 2 : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hℓ2)
  have htriv (g : BooleanFunction M) : fourierLevelL1 (fun x => signVal (g x)) 2 ≤ M.choose 2 := by
    simpa only [Fintype.card_fin] using
      fourierLevelL1_le_choose_card (fun x => (abs_signVal (g x)).le) 2
  by_cases hsℓ : s ≤ ℓ
  · have hM : s * (16 * s + 1) ^ d ≤ M :=
      (Nat.mul_le_mul_right _ hsℓ).trans (Nat.div_mul_le_self M _)
    have hsw := two_pow_mul_card_filter_exists_not_shallow_le (p := C.program) hs hM d le_rfl
    set W := PartialAssignment.withFree (Fin M) ℓ
    set Bad := W.filter fun ρ =>
      ∃ k, C.program.depths k ≤ d ∧ ¬ Shallow s ρ fun x => C.program.eval interpretation x k
    have hWpos : (0 : ℝ) < #W := by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓM) (by positivity)
    have hBad_frac : (#Bad : ℝ) / #W ≤ (S : ℝ) / (2 : ℝ) ^ s := by
      have hnat : 2 ^ s * #Bad ≤ S * #W :=
        hsw.trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simpa using hS)))
      rw [div_le_div_iff₀ hWpos (by positivity)]
      cast_linarith [hnat]
    have hgood (ρ : PartialAssignment (Fin M)) (hρW : ρ ∈ W) (hnb : ρ ∉ Bad) :
        fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 ≤ s.choose 2 := by
      have hout : Shallow s ρ f := by
        rw [show f = fun x => C.program.trace interpretation x (C.outputs 0) from
          funext fun x => (congrFun (hC x) 0).symm]
        exact shallow_output hs fun k hk => by_contra fun hd' =>
          hnb (mem_filter.2 ⟨hρW, k, hk.trans hd, hd'⟩)
      obtain ⟨t, ht, htd⟩ := hout.exists_tree
      simpa only [← ht] using (DecisionTree.fourierLevelL1_signVal_le_choose t 2).trans
        (by exact_mod_cast Nat.choose_le_choose 2 htd.le)
    refine (fourierLevelL1_le_expect_withFree hℓ2 hℓM _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [expect_eq_sum_div_card, div_le_iff₀ hWpos]
    calc ∑ ρ ∈ W, fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2
        ≤ ∑ ρ ∈ W, ((s.choose 2 : ℝ) + if ρ ∈ Bad then (M.choose 2 : ℝ) else 0) :=
          sum_le_sum fun ρ hρ => by
            split_ifs with hB
            · linarith [htriv fun x => f (ρ.fill x), Nat.cast_nonneg (α := ℝ) (s.choose 2)]
            · simpa using hgood ρ hρ hB
      _ = ((s.choose 2 : ℝ) + ((#Bad : ℝ) / #W) * (M.choose 2 : ℝ)) * #W := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_mem,
            show W ∩ Bad = Bad from inter_eq_right.2 (filter_subset _ W), sum_const, nsmul_eq_mul]
          field_simp
      _ ≤ ((s.choose 2 : ℝ) + ((S : ℝ) / (2 : ℝ) ^ s) * (M.choose 2 : ℝ)) * #W := by gcongr
  · have hratio : (1 : ℝ) ≤ (s.choose 2 : ℝ) / (ℓ.choose 2 : ℝ) :=
      (one_le_div hℓpos).2 (by exact_mod_cast Nat.choose_le_choose 2 (by omega))
    calc fourierLevelL1 (fun x => signVal (f x)) 2
        ≤ (M.choose 2 : ℝ) := htriv f
      _ ≤ ((M.choose 2 : ℝ) / (ℓ.choose 2 : ℝ)) * (s.choose 2 : ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          nlinarith [Nat.cast_nonneg (α := ℝ) (M.choose 2)]
      _ ≤ ac0L1TwoBound M d S s := by
          rw [ac0L1TwoBound]
          gcongr
          exact le_add_of_nonneg_right (by positivity)

/-- Simplified polynomial upper bound on `ac0L1TwoBound M d S s`:
`ac0L1TwoBound M d S s ≤ 8 * (16 * s + 1) ^ (2 * d) * (s ^ 2 + (S / 2 ^ s) * M ^ 2)`. -/
theorem ac0L1TwoBound_le_simplified {M d S s : ℕ} (hℓ2 : 2 ≤ M / (16 * s + 1) ^ d) :
    ac0L1TwoBound M d S s ≤
      8 * ((16 * s + 1 : ℝ) ^ (2 * d)) *
        ((s : ℝ) ^ 2 + ((S : ℝ) / (2 : ℝ) ^ s) * (M : ℝ) ^ 2) := by
  set K := (16 * s + 1) ^ d
  set ℓ := M / K
  have hMle2 : (M : ℝ) ≤ 2 * (ℓ : ℝ) * (K : ℝ) := by
    have hMlt : M < (ℓ + 1) * K :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.pow_pos (by omega))
    exact_mod_cast (Nat.le_of_lt hMlt).trans (Nat.mul_le_mul_right K (by omega : ℓ + 1 ≤ 2 * ℓ))
  have hch_le (x : ℕ) : (x.choose 2 : ℝ) ≤ (x : ℝ) ^ 2 / 2 := by
    rw [Nat.choose_two_right, le_div_iff₀ zero_lt_two, sq]
    have : 2 * (x * (x - 1) / 2) ≤ x * x :=
      (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left x (Nat.sub_le x 1))
    cast_linarith [this]
  have hchℓ : (ℓ : ℝ) ^ 2 / 4 ≤ (ℓ.choose 2 : ℝ) := by
    rw [Nat.choose_two_right, div_le_iff₀ (by norm_num : (0 : ℝ) < 4), sq]
    have h1 : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd
    have h2 : ℓ * ℓ ≤ 2 * (ℓ * (ℓ - 1)) := by
      calc ℓ * ℓ ≤ ℓ * (2 * (ℓ - 1)) := Nat.mul_le_mul_left ℓ (by omega)
        _ = 2 * (ℓ * (ℓ - 1)) := by ring
    cast_linarith [h1, h2]
  have hratio : (M.choose 2 : ℝ) / (ℓ.choose 2 : ℝ) ≤ 8 * ((16 * s + 1 : ℝ) ^ (2 * d)) := by
    rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.choose_pos hℓ2))]
    have hKsq : (K : ℝ) ^ 2 = (16 * s + 1 : ℝ) ^ (2 * d) := by
      simp only [K, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        ← pow_mul, mul_comm d 2]
    nlinarith [hch_le M, hchℓ, hKsq, sq_nonneg (K : ℝ), hMle2]
  rw [ac0L1TwoBound]
  gcongr
  · linarith [hch_le s, sq_nonneg (s : ℝ)]
  · linarith [hch_le M, sq_nonneg (M : ℝ)]

/-- **Restriction-closed level-2 Fourier `ℓ₁` bound for `AC⁰` circuits**:
restricting `C` by any partial assignment `ρ` via `Unbounded.restrictCircuit ρ` increases depth by
at most `1` and size by `2`, yielding the level-2 Fourier `ℓ₁` bound at `(d + 1, S + 2)`. -/
theorem fourierLevelL1_two_restrict_le {M d S s : ℕ} {f : BooleanFunction M}
    {C : Circuit signature M 1} (hC : C.Computes interpretation (single f))
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ M / (16 * s + 1) ^ (d + 1)) (ρ : PartialAssignment (Fin M)) :
    fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 ≤ ac0L1TwoBound M (d + 1) (S + 2) s := by
  let C' : Circuit signature M 1 := C.comp (restrictCircuit ρ)
  have hρd := depth_restrictCircuit_le ρ
  refine fourierLevelL1_two_le_of_computes (C := C') (fun x => funext fun j => by
      simp only [C', Circuit.eval_comp, eval_restrictCircuit, single]
      exact congrFun (hC (ρ.fill x)) j)
    (by circuit_bound [C'])
    (by circuit_bound [C', size_restrictCircuit])
    hs hℓ2

/-- **Shifted Hessian `ℓ₁` bound on `[-1/2, 1/2]^M` for `AC⁰` circuits**:
for any `z : Fin M → ℝ` with `∀ i, |z i| ≤ 1 / 2`, the sum of absolute level-2 shifted
coefficients of `signVal ∘ f` is at most `4 * ac0L1TwoBound M (d + 1) (S + 2) s`. -/
theorem sum_abs_shiftedCoeff_two_le_of_computes {M d S s : ℕ} {f : BooleanFunction M}
    {C : Circuit signature M 1} (hC : C.Computes interpretation (single f))
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ M / (16 * s + 1) ^ (d + 1))
    {z : Fin M → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2) :
    ∑ T : Finset (Fin M) with #T = 2, |shiftedCoeff (fun x => signVal (f x)) z T| ≤
      4 * ac0L1TwoBound M (d + 1) (S + 2) s := by
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    sum_abs_shiftedCoeff_le_of_forall_restrict (fun x => signVal (f x)) hz 2
      (fourierLevelL1_two_restrict_le hC hd hS hs hℓ2)

end Cslib.Circuits.Boolean.Unbounded
