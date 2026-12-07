/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Restriction
public import CslibFrontier.Computability.DecisionTree.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level-2 Fourier `ℓ₁` bounds and shifted Hessian bounds for `AC⁰`

This module proves explicit upper bounds on the level-`k` Fourier `ℓ₁` weight of decision trees,
the level-2 Fourier `ℓ₁` weight of unbounded fan-in constant-depth Boolean circuits (`AC⁰`), and
the shifted multilinear-extension Hessian `ℓ₁` norm on the box `[-1/2, 1/2]^M`, following the
random-restriction framework of [Hastad1986], [LinialMansourNisan1993], and [Tal2017].

## Main definitions

* `Cslib.BitString.fourierLevelL1`: the level-`k` Fourier `ℓ₁` weight `∑_{|S| = k} |f̂(S)|`.
* `Cslib.BitString.multilinearExt`: the multilinear extension `∑ S, f̂(S) ∏_{i ∈ S} z_i` of a real
  function on the Boolean cube.
* `Cslib.BitString.shiftedCoeff`: the Taylor/shifted multilinear coefficients around a base point
  `z : ι → ℝ`.
* `Cslib.BitString.bitProb`: the independent Bernoulli coordinate weight `(1 + signVal b * u) / 2`.
* `Cslib.BitString.restrWeight`, `Cslib.BitString.restrProdWeight`: the product random-restriction
  distribution matching `z ∈ [-1/2, 1/2]^ι`.

## Main results

* `Cslib.DecisionTree.fourierLevelL1_le_choose`: for any `g : β → ℝ` with `∀ b, |g b| ≤ 1` and any
  decision tree `t`, `L_{1,k}(g ∘ t.eval) ≤ Nat.choose t.depth k`.
* `Cslib.DecisionTree.fourierLevelL1_signVal_le_choose`: specialization to `signVal ∘ t.eval`.
* `Cslib.BitString.fourierLevelL1_le_expect_withFree`: random-restriction averaging inequality
  for `L_{1,k}(f)` over `PartialAssignment.withFree (Fin M) ℓ`.
* `Cslib.Circuits.Boolean.Unbounded.fourierLevelL1_two_le_of_computes`: explicit level-2 Fourier
  `ℓ₁` upper bound for unbounded fan-in circuits of bounded depth and size.
* `Cslib.Circuits.Boolean.Unbounded.fourierLevelL1_two_restrict_le`: restriction-closed version
  using `Unbounded.restrictCircuit`.
* `Cslib.BitString.multilinearExt_add`: exact shift identity
  `multilinearExt f (z + w) = ∑ S, shiftedCoeff f z S * ∏ i ∈ S, w i`.
* `Cslib.BitString.sum_abs_shiftedCoeff_le_of_forall_restrict`: random-restriction bound on the
  level-`k` shifted coefficients for `|z i| ≤ 1/2`.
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

namespace Cslib.BitString

open Finset
open scoped BigOperators

section FourierLevelL1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The level-`k` Fourier `ℓ₁` weight `L_{1,k}(f) = ∑_{|S| = k} |f̂(S)|` of a real function on the
Boolean cube [Tal2017]. -/
@[expose] noncomputable def fourierLevelL1 (f : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset ι with #S = k, |fourierCoeff f S|

/-- A constant function has zero level-`k` Fourier `ℓ₁` weight for every `k > 0`. -/
theorem fourierLevelL1_const (c : ℝ) {k : ℕ} (hk : 0 < k) :
    fourierLevelL1 (ι := ι) (fun _ => c) k = 0 := by
  refine sum_eq_zero fun S hS => ?_
  simp only [mem_filter, mem_univ, true_and] at hS
  have hne : S ≠ ∅ := by
    rintro rfl
    simp only [card_empty] at hS
    omega
  simp only [fourierCoeff_const, hne, ↓reduceIte, abs_zero]

end FourierLevelL1

end Cslib.BitString

namespace Cslib.DecisionTree

open Finset BitString
open scoped BigOperators

section PruneVar

variable {ι β : Type*} [DecidableEq ι]

/-- Prune all queries to coordinate `i` inside `t` by substituting the fixed value `b`. -/
private def pruneVar (i : ι) (b : Bool) : DecisionTree ι β → DecisionTree ι β
  | leaf v => leaf v
  | node j l r =>
    if j = i then (if b then pruneVar i b r else pruneVar i b l)
    else node j (pruneVar i b l) (pruneVar i b r)

private theorem depth_pruneVar_le (i : ι) (b : Bool) (t : DecisionTree ι β) :
    (pruneVar i b t).depth ≤ t.depth := by
  induction t with
  | leaf v => exact le_rfl
  | node j l r ihl ihr =>
    simp only [pruneVar, depth_node]
    split_ifs with hji hb
    · exact ihr.trans ((le_max_right _ _).trans (Nat.le_succ _))
    · exact ihl.trans ((le_max_left _ _).trans (Nat.le_succ _))
    · simp only [depth_node]
      exact Nat.add_le_add_right (max_le_max ihl ihr) 1

private theorem eval_pruneVar_of_eq (i : ι) (b : Bool) (t : DecisionTree ι β)
    (x : ι → Bool) (hx : x i = b) : (pruneVar i b t).eval x = t.eval x := by
  induction t with
  | leaf v => rfl
  | node j l r ihl ihr =>
    by_cases hji : j = i
    · subst hji
      cases b with
      | false =>
        simp only [pruneVar, ↓reduceIte, Bool.false_eq_true, eval_node, hx, Bool.cond_false]
        exact ihl
      | true =>
        simp only [pruneVar, ↓reduceIte, eval_node, hx, Bool.cond_true]
        exact ihr
    · simp only [pruneVar, hji, ↓reduceIte, eval_node, ihl, ihr]

private theorem eval_pruneVar_update (i : ι) (b : Bool) (t : DecisionTree ι β)
    (x : ι → Bool) (c : Bool) :
    (pruneVar i b t).eval (Function.update x i c) = (pruneVar i b t).eval x := by
  induction t with
  | leaf v => rfl
  | node j l r ihl ihr =>
    simp only [pruneVar]
    split_ifs with hji hb
    · exact ihr
    · exact ihl
    · simp only [eval_node, Function.update_of_ne hji, ihl, ihr]

private theorem eval_node_eq_pruneVar (i : ι) (t₀ t₁ : DecisionTree ι β) (x : ι → Bool) :
    (node i t₀ t₁).eval x = (node i (pruneVar i false t₀) (pruneVar i true t₁)).eval x := by
  cases hx : x i with
  | false =>
    simp only [eval_node, hx, Bool.cond_false]
    exact (eval_pruneVar_of_eq i false t₀ x hx).symm
  | true =>
    simp only [eval_node, hx, Bool.cond_true]
    exact (eval_pruneVar_of_eq i true t₁ x hx).symm

end PruneVar

section LevelL1

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- If `f` ignores coordinate `i`, then its Fourier coefficient on any set containing `i` is `0`. -/
private theorem fourierCoeff_eq_zero_of_update_eq {f : (ι → Bool) → ℝ} {i : ι}
    (hf : ∀ x c, f (Function.update x i c) = f x) {S : Finset ι} (hi : i ∈ S) :
    fourierCoeff f S = 0 := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun x => Function.update x i (!x i)
      invFun := fun x => Function.update x i (!x i)
      left_inv := fun x => by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Bool.not_not]
        · simp only [Function.update_of_ne hj]
      right_inv := fun x => by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Bool.not_not]
        · simp only [Function.update_of_ne hj] }
  have hneg : fourierCoeff f S = -fourierCoeff f S := by
    simp only [fourierCoeff, expect_eq_sum_div_card, ← neg_div, ← sum_neg_distrib]
    congr 1
    refine Fintype.sum_equiv e _ _ fun x => ?_
    change f x * chi ℝ S x =
      -(f (Function.update x i (!x i)) * chi ℝ S (Function.update x i (!x i)))
    rw [hf x (!x i), chi_update_of_mem hi x (!x i), ← signVal_eq_neg_one_pow, signVal_not]
    have hchi : chi ℝ S x = signVal (x i) * chi ℝ (S.erase i) x := by
      rw [chi_eq_prod_signVal, ← mul_prod_erase S _ hi, ← chi_eq_prod_signVal]
    rw [hchi]
    ring
  linarith

private theorem fourierLevelL1_le_choose_aux (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1) :
    ∀ (d : ℕ) (t : DecisionTree ι β), t.depth ≤ d → ∀ k : ℕ,
      fourierLevelL1 (fun x => g (t.eval x)) k ≤ Nat.choose d k
  | 0, leaf v, _, k => by
    simp only [eval_leaf]
    cases k with
    | zero =>
      have h0 : (univ.filter fun S : Finset ι => #S = 0) = {∅} := by
        ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero]
      rw [fourierLevelL1, h0, sum_singleton, fourierCoeff_const]
      simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one]; exact hg v
    | succ k' =>
      rw [fourierLevelL1_const (g v) (Nat.succ_pos k')]; exact Nat.cast_nonneg _
  | 0, node _ _ _, hdepth, _ => by simp only [depth_node] at hdepth; omega
  | d + 1, leaf v, _, k =>
    (fourierLevelL1_le_choose_aux g hg 0 (leaf v) le_rfl k).trans
      (by exact_mod_cast Nat.choose_le_choose k (Nat.zero_le (d + 1)))
  | d + 1, node i t₀ t₁, hdepth, k => by
    simp only [depth_node] at hdepth
    set t₀' := pruneVar i false t₀; set t₁' := pruneVar i true t₁
    have hd₀ : t₀'.depth ≤ d := (depth_pruneVar_le i false t₀).trans (by omega)
    have hd₁ : t₁'.depth ≤ d := (depth_pruneVar_le i true t₁).trans (by omega)
    rw [show (fun x => g ((node i t₀ t₁).eval x)) = fun x => g ((node i t₀' t₁').eval x) from
      funext fun x => congrArg g (eval_node_eq_pruneVar i t₀ t₁ x)]
    set f₀ := fun x => g (t₀'.eval x); set f₁ := fun x => g (t₁'.eval x)
    have hign₀ : ∀ S, i ∈ S → fourierCoeff f₀ S = 0 := fun S hS =>
      fourierCoeff_eq_zero_of_update_eq
        (fun x c => congrArg g (eval_pruneVar_update i false t₀ x c)) hS
    have hign₁ : ∀ S, i ∈ S → fourierCoeff f₁ S = 0 := fun S hS =>
      fourierCoeff_eq_zero_of_update_eq
        (fun x c => congrArg g (eval_pruneVar_update i true t₁ x c)) hS
    rw [fourierLevelL1, ← sum_filter_add_sum_filter_not (univ.filter fun S : Finset ι => #S = k)
      (fun S => i ∈ S)]
    have hpart_not :
        ∑ S ∈ (univ.filter fun S : Finset ι => #S = k).filter (fun S => i ∉ S),
          |fourierCoeff (fun x => g ((node i t₀' t₁').eval x)) S| ≤
          (fourierLevelL1 f₀ k + fourierLevelL1 f₁ k) / 2 := by
      calc ∑ S ∈ (univ.filter fun S : Finset ι => #S = k).filter (fun S => i ∉ S),
              |fourierCoeff (fun x => g ((node i t₀' t₁').eval x)) S|
          ≤ ∑ S ∈ (univ.filter fun S : Finset ι => #S = k).filter (fun S => i ∉ S),
              (|fourierCoeff f₀ S| + |fourierCoeff f₁ S|) / 2 := sum_le_sum fun S hS => by
            have hiSym : i ∈ symmDiff {i} S :=
              mem_symmDiff.2 (Or.inl ⟨mem_singleton_self i, (mem_filter.1 hS).2⟩)
            rw [fourierCoeff_eval_node g i t₀' t₁' S, hign₀ _ hiSym, hign₁ _ hiSym, sub_self,
              zero_div, add_zero, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        _ ≤ ∑ S ∈ univ.filter (fun S : Finset ι => #S = k),
              (|fourierCoeff f₀ S| + |fourierCoeff f₁ S|) / 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (fourierLevelL1 f₀ k + fourierLevelL1 f₁ k) / 2 := by
            rw [← sum_div, sum_add_distrib, fourierLevelL1, fourierLevelL1]
    cases k with
    | zero =>
      have hemp : ((univ.filter fun S : Finset ι => #S = 0).filter (fun S => i ∈ S)) = ∅ := by
        ext S
        simp only [mem_filter, mem_univ, true_and, card_eq_zero, notMem_empty, iff_false, not_and]
        rintro rfl; exact notMem_empty i
      rw [hemp, sum_empty, zero_add]
      have ih₀ := fourierLevelL1_le_choose_aux g hg d t₀' hd₀ 0
      have ih₁ := fourierLevelL1_le_choose_aux g hg d t₁' hd₁ 0
      simp only [Nat.choose_zero_right, Nat.cast_one] at ih₀ ih₁ ⊢; linarith
    | succ k' =>
      have hpart_mem :
          ∑ S ∈ (univ.filter fun S : Finset ι => #S = k' + 1).filter (fun S => i ∈ S),
            |fourierCoeff (fun x => g ((node i t₀' t₁').eval x)) S| ≤
            (fourierLevelL1 f₀ k' + fourierLevelL1 f₁ k') / 2 := by
        calc ∑ S ∈ (univ.filter fun S : Finset ι => #S = k' + 1).filter (fun S => i ∈ S),
                |fourierCoeff (fun x => g ((node i t₀' t₁').eval x)) S|
            ≤ ∑ S ∈ (univ.filter fun S : Finset ι => #S = k' + 1).filter (fun S => i ∈ S),
                (|fourierCoeff f₀ (S.erase i)| + |fourierCoeff f₁ (S.erase i)|) / 2 :=
              sum_le_sum fun S hS => by
                have hiS : i ∈ S := (mem_filter.1 hS).2
                have hsym : symmDiff {i} S = S.erase i := by
                  ext j; simp only [mem_symmDiff, mem_singleton, mem_erase]
                  by_cases hj : j = i
                  · subst hj
                    simp only [hiS, not_true_eq_false, and_false, or_self, ne_eq, false_and]
                  · simp only [hj, false_and, false_or, not_false_eq_true, ne_eq, and_true,
                      true_and]
                rw [fourierCoeff_eval_node g i t₀' t₁' S, hign₀ _ hiS, hign₁ _ hiS, add_zero,
                  zero_div, zero_add, hsym, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
          _ = ∑ T ∈ (univ.filter fun T : Finset ι => #T = k').filter (fun T => i ∉ T),
                (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2 :=
              sum_nbij' (fun S => S.erase i) (fun T => insert i T)
                (fun S hS => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, by
                  rw [card_erase_of_mem (mem_filter.1 hS).2, (mem_filter.1 (mem_filter.1 hS).1).2]
                  rfl⟩, notMem_erase i S⟩)
                (fun T hT => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, by
                  rw [card_insert_of_notMem (mem_filter.1 hT).2,
                    (mem_filter.1 (mem_filter.1 hT).1).2]⟩, mem_insert_self i T⟩)
                (fun S hS => insert_erase (mem_filter.1 hS).2)
                (fun T hT => erase_insert (mem_filter.1 hT).2) (fun _ _ => rfl)
          _ ≤ ∑ T ∈ univ.filter (fun T : Finset ι => #T = k'),
                (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2 :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
          _ = (fourierLevelL1 f₀ k' + fourierLevelL1 f₁ k') / 2 := by
              rw [← sum_div, sum_add_distrib, fourierLevelL1, fourierLevelL1]
      rw [Nat.choose_succ_succ, Nat.cast_add]
      linarith [fourierLevelL1_le_choose_aux g hg d t₀' hd₀ (k' + 1),
        fourierLevelL1_le_choose_aux g hg d t₁' hd₁ (k' + 1),
        fourierLevelL1_le_choose_aux g hg d t₀' hd₀ k',
        fourierLevelL1_le_choose_aux g hg d t₁' hd₁ k']

/-- **Decision-tree level-`k` Fourier `ℓ₁` bound**: for any bounded leaf valuation `|g b| ≤ 1` and
any decision tree `t`, the level-`k` Fourier `ℓ₁` weight of `g ∘ t.eval` is at most
`Nat.choose t.depth k`. -/
theorem fourierLevelL1_le_choose (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1)
    (t : DecisionTree ι β) (k : ℕ) :
    fourierLevelL1 (fun x => g (t.eval x)) k ≤ Nat.choose t.depth k :=
  fourierLevelL1_le_choose_aux g hg t.depth t le_rfl k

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

/-- Averaging the Fourier coefficient of `x ↦ f (J.piecewise x z)` over uniform `z` recovers
`fourierCoeff f S` whenever `S ⊆ J`. -/
theorem expect_fourierCoeff_piecewise (f : (ι → Bool) → ℝ) (J S : Finset ι) :
    𝔼 z, fourierCoeff (fun x => f (J.piecewise x z)) S =
      if S ⊆ J then fourierCoeff f S else 0 := by
  have h : fourierCoeff (fun x => 𝔼 z, f (J.piecewise x z)) S =
      𝔼 z, fourierCoeff (fun x => f (J.piecewise x z)) S := by
    simp only [fourierCoeff, expect_mul]
    exact expect_comm _ _ _
  rw [← h, fourierCoeff_expect_piecewise]

/-- Summing any real-valued functional over `(J, z)` with `#J = ℓ` counts each partial assignment
in `withFree ι ℓ` exactly `2 ^ ℓ` times. -/
theorem sum_powersetCard_sum_outside (Φ : PartialAssignment ι → ℝ) (ℓ : ℕ) :
    ∑ J ∈ (univ : Finset ι).powersetCard ℓ, ∑ z : ι → Bool, Φ (PartialAssignment.outside J z) =
      (2 : ℝ) ^ ℓ * ∑ ρ ∈ PartialAssignment.withFree ι ℓ, Φ ρ := by
  rw [(sum_sigma ((univ : Finset ι).powersetCard ℓ) (fun _ => (univ : Finset (ι → Bool)))
    (fun p => Φ (PartialAssignment.outside p.1 p.2))).symm]
  have hmaps : ∀ p ∈ ((univ : Finset ι).powersetCard ℓ).sigma (fun _ => (univ : Finset (ι → Bool))),
      PartialAssignment.outside p.1 p.2 ∈ PartialAssignment.withFree ι ℓ := fun p hp =>
    PartialAssignment.mem_withFree.2
      ((congrArg Finset.card (PartialAssignment.free_outside p.1 p.2)).trans
        (mem_powersetCard.1 (mem_sigma.1 hp).1).2)
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_congr rfl fun ρ hρ => ?_
  have hfree : #ρ.free = ℓ := PartialAssignment.mem_withFree.1 hρ
  rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, nsmul_eq_mul]
  congr 1
  have hcard : #((((univ : Finset ι).powersetCard ℓ).sigma
      (fun _ => (univ : Finset (ι → Bool)))).filter
      (fun p => PartialAssignment.outside p.1 p.2 = ρ)) = 2 ^ ℓ := by
    rw [← hfree, ← PartialAssignment.card_filter_outside_eq ρ]
    refine card_nbij' (fun p => p.2) (fun z => ⟨ρ.free, z⟩)
      (fun p hp => mem_filter.2 ⟨mem_univ _,
        ((mem_filter.1 hp).2 ▸ PartialAssignment.free_outside p.1 p.2) ▸ (mem_filter.1 hp).2⟩)
      (fun z hz => mem_filter.2 ⟨mem_sigma.2
        ⟨mem_powersetCard.2 ⟨subset_univ _, rfl⟩, mem_univ _⟩, (mem_filter.1 hz).2⟩)
      (fun p hp => Sigma.ext ((mem_filter.1 hp).2 ▸ PartialAssignment.free_outside p.1 p.2) HEq.rfl)
      (fun _ _ => rfl)
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- Trivial upper bound on `fourierLevelL1`: when `|f x| ≤ 1` pointwise,
`fourierLevelL1 f k ≤ (Fintype.card ι).choose k`. -/
theorem fourierLevelL1_le_choose_card {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) (k : ℕ) :
    fourierLevelL1 f k ≤ (Fintype.card ι).choose k := by
  calc fourierLevelL1 f k
      ≤ ∑ _S : Finset ι with #_S = k, (1 : ℝ) :=
        sum_le_sum fun S _ => abs_fourierCoeff_le_one_of_abs_le_one hf S
    _ = ((univ : Finset ι).powersetCard k).card := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    _ = (Fintype.card ι).choose k := by
        rw [card_powersetCard, card_univ]

/-- **Random-restriction averaging inequality for level-`k` Fourier `ℓ₁` weight**:
for `k ≤ ℓ ≤ M`, `fourierLevelL1 f k` is at most `(M.choose k / ℓ.choose k)` times the average of
`fourierLevelL1 (f ∘ ρ.fill) k` over `ρ ∈ withFree (Fin M) ℓ`. -/
theorem fourierLevelL1_le_expect_withFree {M ℓ k : ℕ} (hkℓ : k ≤ ℓ) (hℓM : ℓ ≤ M)
    (f : BitString M → ℝ) :
    fourierLevelL1 f k ≤
      ((M.choose k : ℝ) / (ℓ.choose k : ℝ)) *
        𝔼 ρ ∈ PartialAssignment.withFree (Fin M) ℓ, fourierLevelL1 (fun x => f (ρ.fill x)) k := by
  have hstep1 : ((M - k).choose (ℓ - k) : ℝ) * fourierLevelL1 f k ≤
      ∑ J ∈ (univ : Finset (Fin M)).powersetCard ℓ,
        𝔼 z : BitString M,
          fourierLevelL1 (fun x => f ((PartialAssignment.outside J z).fill x)) k := by
    rw [fourierLevelL1, mul_sum]
    calc ∑ S : Finset (Fin M) with #S = k, ((M - k).choose (ℓ - k) : ℝ) * |fourierCoeff f S|
        = ∑ S : Finset (Fin M) with #S = k,
            ∑ _J ∈ ((univ : Finset (Fin M)).powersetCard ℓ).filter (fun J => S ⊆ J),
              |fourierCoeff f S| := sum_congr rfl fun S hS => by
          have hc : #(((univ : Finset (Fin M)).powersetCard ℓ).filter (fun J => S ⊆ J)) =
              (M - k).choose (ℓ - k) := by
            have h := card_filter_powersetCard_subset S (univ : Finset (Fin M)) ℓ (subset_univ S)
              ((mem_filter.1 hS).2 ▸ hkℓ)
            simpa only [card_univ, Fintype.card_fin, (mem_filter.1 hS).2] using h
          rw [sum_const, nsmul_eq_mul, hc]
      _ ≤ ∑ S : Finset (Fin M) with #S = k,
            ∑ J ∈ ((univ : Finset (Fin M)).powersetCard ℓ).filter (fun J => S ⊆ J),
              𝔼 z : BitString M, |fourierCoeff (fun x => f (J.piecewise x z)) S| :=
          sum_le_sum fun S _ => sum_le_sum fun J hJ => by
            have heq := expect_fourierCoeff_piecewise f J S
            simp only [(mem_filter.1 hJ).2, ↓reduceIte] at heq
            rw [← heq]; exact abs_expect_le _ _
      _ ≤ ∑ S : Finset (Fin M) with #S = k, ∑ J ∈ (univ : Finset (Fin M)).powersetCard ℓ,
            𝔼 z : BitString M, |fourierCoeff (fun x => f (J.piecewise x z)) S| :=
          sum_le_sum fun S _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => expect_nonneg fun _ _ => abs_nonneg _)
      _ = ∑ J ∈ (univ : Finset (Fin M)).powersetCard ℓ, 𝔼 z : BitString M,
            fourierLevelL1 (fun x => f ((PartialAssignment.outside J z).fill x)) k := by
          rw [sum_comm]; refine sum_congr rfl fun J _ => ?_
          rw [← expect_sum_comm]; refine expect_congr rfl fun z _ => ?_
          simp only [fourierLevelL1, PartialAssignment.fill_outside]
  have hstep2 :
      ∑ J ∈ (univ : Finset (Fin M)).powersetCard ℓ,
        𝔼 z : BitString M,
          fourierLevelL1 (fun x => f ((PartialAssignment.outside J z).fill x)) k =
      (M.choose ℓ : ℝ) *
        𝔼 ρ ∈ PartialAssignment.withFree (Fin M) ℓ, fourierLevelL1 (fun x => f (ρ.fill x)) k := by
    simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, PartialAssignment.card_withFree, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← sum_div,
      sum_powersetCard_sum_outside (fun ρ => fourierLevelL1 (fun x => f (ρ.fill x)) k) ℓ]
    have hMℓ : (0 : ℝ) < (M.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓM
    rw [show (2 : ℝ) ^ M = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (M - ℓ) by
      rw [← pow_add, Nat.add_sub_of_le hℓM]]
    field_simp
  have hch : (M.choose ℓ : ℝ) * (ℓ.choose k : ℝ) =
      (M.choose k : ℝ) * ((M - k).choose (ℓ - k) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := M) (k := ℓ) (s := k) hkℓ
  have hps : (0 : ℝ) < ((M - k).choose (ℓ - k) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hℓM k)
  have hpl : (0 : ℝ) < (ℓ.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkℓ
  rw [hstep2] at hstep1
  have hdiv : (ℓ.choose k : ℝ) * fourierLevelL1 f k ≤ (M.choose k : ℝ) *
      𝔼 ρ ∈ PartialAssignment.withFree (Fin M) ℓ, fourierLevelL1 (fun x => f (ρ.fill x)) k := by
    refine le_of_mul_le_mul_left ?_ hps
    calc ((M - k).choose (ℓ - k) : ℝ) * ((ℓ.choose k : ℝ) * fourierLevelL1 f k)
        = (ℓ.choose k : ℝ) * (((M - k).choose (ℓ - k) : ℝ) * fourierLevelL1 f k) := by ring
      _ ≤ (ℓ.choose k : ℝ) * ((M.choose ℓ : ℝ) *
            𝔼 ρ ∈ PartialAssignment.withFree (Fin M) ℓ,
              fourierLevelL1 (fun x => f (ρ.fill x)) k) := mul_le_mul_of_nonneg_left hstep1 hpl.le
      _ = ((M - k).choose (ℓ - k) : ℝ) * ((M.choose k : ℝ) *
            𝔼 ρ ∈ PartialAssignment.withFree (Fin M) ℓ,
              fourierLevelL1 (fun x => f (ρ.fill x)) k) := by
            rw [← mul_assoc, mul_comm (ℓ.choose k : ℝ), hch]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hpl]; linarith

end RestrictionAveraging

/-! ### Multilinear extension and shifted coefficients -/

section MultilinearExt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multilinear extension of `f : (ι → Bool) → ℝ` in the `±1` Fourier basis, evaluated at real
inputs `z : ι → ℝ`.

Unlike the `0/1`-coordinate polynomial `Cslib.BitString.multilinearExtension`, this form works
directly in `±1` Fourier coordinates `∑ S, fourierCoeff f S * ∏ i ∈ S, z i`, polymorphically over
any `[Fintype ι] [DecidableEq ι]`. -/
@[expose] noncomputable def multilinearExt (f : (ι → Bool) → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ S : Finset ι, fourierCoeff f S * ∏ i ∈ S, z i

/-- The shifted multilinear (Taylor) coefficients of `f` centered at `z : ι → ℝ`. -/
@[expose] noncomputable def shiftedCoeff (f : (ι → Bool) → ℝ) (z : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T : Finset ι with S ⊆ T, fourierCoeff f T * ∏ i ∈ T \ S, z i

/-- At `±1` sign inputs, the multilinear extension agrees with `f`. -/
theorem multilinearExt_signVal (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    multilinearExt f (fun i => signVal (x i)) = f x := by
  simp only [multilinearExt, ← chi_eq_prod_signVal, sum_fourierCoeff_mul_chi]

/-- At `0`, the multilinear extension is the uniform expectation `𝔼 x, f x`. -/
theorem multilinearExt_zero (f : (ι → Bool) → ℝ) :
    multilinearExt f 0 = 𝔼 x, f x := by
  rw [multilinearExt, sum_eq_single ∅]
  · simp only [prod_empty, mul_one, fourierCoeff_empty]
  · intro S _ hSne
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hSne
    rw [prod_eq_zero hi (rfl : (0 : ι → ℝ) i = 0), mul_zero]
  · intro h
    exact absurd (mem_univ ∅) h

/-- The shifted coefficient at `∅` is `multilinearExt f z`. -/
theorem shiftedCoeff_empty (f : (ι → Bool) → ℝ) (z : ι → ℝ) :
    shiftedCoeff f z ∅ = multilinearExt f z := by
  simp only [shiftedCoeff, multilinearExt, empty_subset, filter_true, sdiff_empty]

/-- **Exact shift identity for the multilinear extension**:
`multilinearExt f (z + w) = ∑ S, shiftedCoeff f z S * ∏ i ∈ S, w i`. -/
theorem multilinearExt_add (f : (ι → Bool) → ℝ) (z w : ι → ℝ) :
    multilinearExt f (z + w) = ∑ S : Finset ι, shiftedCoeff f z S * ∏ i ∈ S, w i := by
  calc multilinearExt f (z + w)
      = ∑ T : Finset ι, fourierCoeff f T * ∏ i ∈ T, (w i + z i) := by
        refine sum_congr rfl fun T _ => ?_
        congr 1
        refine prod_congr rfl fun i _ => add_comm (z i) (w i)
    _ = ∑ T : Finset ι, ∑ S ∈ T.powerset,
          fourierCoeff f T * ((∏ i ∈ S, w i) * (∏ i ∈ T \ S, z i)) := by
        refine sum_congr rfl fun T _ => ?_
        rw [prod_add, mul_sum]
    _ = ∑ T : Finset ι, ∑ S : Finset ι,
          if S ⊆ T then fourierCoeff f T * ((∏ i ∈ S, w i) * (∏ i ∈ T \ S, z i)) else 0 := by
        refine sum_congr rfl fun T _ => ?_
        rw [← sum_filter]
        refine sum_congr (by ext S; simp only [mem_powerset, mem_filter, mem_univ, true_and])
          (fun _ _ => rfl)
    _ = ∑ S : Finset ι, ∑ T : Finset ι,
          if S ⊆ T then fourierCoeff f T * ((∏ i ∈ S, w i) * (∏ i ∈ T \ S, z i)) else 0 :=
        sum_comm
    _ = ∑ S : Finset ι, shiftedCoeff f z S * ∏ i ∈ S, w i := by
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_filter, shiftedCoeff, sum_mul]
        refine sum_congr rfl fun T _ => by ring

/-- Single-bit Bernoulli weight matching mean `u ∈ [-1, 1]` under `signVal`:
`bitProb u false = (1 + u) / 2` and `bitProb u true = (1 - u) / 2`. -/
@[expose] noncomputable def bitProb (u : ℝ) (b : Bool) : ℝ :=
  (1 + signVal b * u) / 2

theorem bitProb_nonneg {u : ℝ} (hu : |u| ≤ 1) (b : Bool) : 0 ≤ bitProb u b := by
  have h1 : -1 ≤ u := neg_le_of_abs_le hu
  have h2 : u ≤ 1 := le_of_abs_le hu
  cases b <;> simp only [bitProb, signVal_false, signVal_true] <;> linarith

theorem sum_bitProb (u : ℝ) : ∑ b : Bool, bitProb u b = 1 := by
  rw [Fintype.sum_bool]
  simp only [bitProb, signVal_false, signVal_true]
  ring

theorem sum_bitProb_mul_signVal (u : ℝ) : ∑ b : Bool, bitProb u b * signVal b = u := by
  rw [Fintype.sum_bool]
  simp only [bitProb, signVal_false, signVal_true]
  ring

theorem sum_prod_bitProb (z : ι → ℝ) :
    ∑ x : ι → Bool, ∏ i : ι, bitProb (z i) (x i) = 1 := by
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => sum_bitProb (z i)

/-- **Independent Bernoulli rounding expectation**: averaging `f x` under the product distribution
`∏ i, bitProb (z i) (x i)` equals `multilinearExt f z`. -/
theorem sum_prod_bitProb_mul (f : (ι → Bool) → ℝ) (z : ι → ℝ) :
    ∑ x : ι → Bool, (∏ i : ι, bitProb (z i) (x i)) * f x = multilinearExt f z := by
  have hstep : ∀ x : ι → Bool, (∏ i : ι, bitProb (z i) (x i)) * f x =
      ∑ S : Finset ι, fourierCoeff f S *
        ∏ i : ι, (bitProb (z i) (x i) * if i ∈ S then signVal (x i) else 1) := by
    intro x
    conv_lhs => rw [← sum_fourierCoeff_mul_chi f x]
    rw [mul_sum]
    refine sum_congr rfl fun S _ => ?_
    have hchi : chi ℝ S x = ∏ i : ι, if i ∈ S then signVal (x i) else 1 := by
      rw [chi_eq_prod_signVal, prod_ite_mem, univ_inter]
    rw [hchi, mul_left_comm, ← prod_mul_distrib]
  simp_rw [hstep]
  rw [sum_comm]
  rw [multilinearExt]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum]
  have hps : (∑ x : ι → Bool,
        ∏ i : ι, (bitProb (z i) (x i) * if i ∈ S then signVal (x i) else 1)) =
      ∏ i : ι, ∑ b : Bool, (bitProb (z i) b * if i ∈ S then signVal b else 1) :=
    (Fintype.prod_sum (fun i b => bitProb (z i) b * if i ∈ S then signVal b else 1)).symm
  rw [hps]
  congr 1
  have hzprod : (∏ i ∈ S, z i) = ∏ i : ι, if i ∈ S then z i else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [hzprod]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, sum_bitProb_mul_signVal]
  · simp only [hi, ↓reduceIte, mul_one, sum_bitProb]

/-- If `|f x| ≤ 1` for all `x` and `|z i| ≤ 1` for all `i`, then `|multilinearExt f z| ≤ 1`. -/
theorem abs_multilinearExt_le_one {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) : |multilinearExt f z| ≤ 1 := by
  rw [← sum_prod_bitProb_mul]
  calc |∑ x : ι → Bool, (∏ i : ι, bitProb (z i) (x i)) * f x|
      ≤ ∑ x : ι → Bool, |(∏ i : ι, bitProb (z i) (x i)) * f x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : ι → Bool, ∏ i : ι, bitProb (z i) (x i) := by
        refine sum_le_sum fun x _ => ?_
        have hp : 0 ≤ ∏ i : ι, bitProb (z i) (x i) :=
          prod_nonneg fun i _ => bitProb_nonneg (hz i) (x i)
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_of_le_one_right hp (hf x)
    _ = 1 := sum_prod_bitProb z

/-- Single-coordinate random-restriction probability weight for a base point `u ∈ [-1/2, 1/2]`:
keeps the coordinate free with weight `1/2`, fixes it to `false` with `(1 + 2 u) / 4`, and fixes
it to `true` with `(1 - 2 u) / 4`. -/
@[expose] noncomputable def restrWeight (u : ℝ) : Option Bool → ℝ
  | none => 1 / 2
  | some b => (1 + 2 * signVal b * u) / 4

theorem restrWeight_nonneg {u : ℝ} (hu : |u| ≤ 1 / 2) : ∀ o : Option Bool, 0 ≤ restrWeight u o
  | none => by norm_num [restrWeight]
  | some b => by
    have h1 : -(1 / 2 : ℝ) ≤ u := neg_le_of_abs_le hu
    have h2 : u ≤ 1 / 2 := le_of_abs_le hu
    cases b <;> simp only [restrWeight, signVal_false, signVal_true] <;> linarith

theorem sum_restrWeight (u : ℝ) : ∑ o : Option Bool, restrWeight u o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [restrWeight, signVal_false, signVal_true]
  ring

theorem sum_restrWeight_some_signVal (u : ℝ) :
    ∑ b : Bool, restrWeight u (some b) * signVal b = u := by
  rw [Fintype.sum_bool]
  simp only [restrWeight, signVal_false, signVal_true]
  ring

/-- Product random-restriction weight on `PartialAssignment ι` matching `z : ι → ℝ`. -/
@[expose] noncomputable def restrProdWeight (z : ι → ℝ) (ρ : PartialAssignment ι) : ℝ :=
  ∏ i : ι, restrWeight (z i) (ρ i)

omit [DecidableEq ι] in
theorem restrProdWeight_nonneg {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2)
    (ρ : PartialAssignment ι) : 0 ≤ restrProdWeight z ρ :=
  prod_nonneg fun i _ => restrWeight_nonneg (hz i) (ρ i)

theorem sum_restrProdWeight (z : ι → ℝ) :
    ∑ ρ : PartialAssignment ι, restrProdWeight z ρ = 1 := by
  simp only [restrProdWeight]
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => sum_restrWeight (z i)

/-- Coordinatewise factor form of `fourierCoeff (fun x => f (ρ.fill x)) S`. -/
private theorem fourierCoeff_fill_eq_sum_prod (f : (ι → Bool) → ℝ)
    (ρ : PartialAssignment ι) (S : Finset ι) :
    fourierCoeff (fun x => f (ρ.fill x)) S =
      ∑ T : Finset ι with S ⊆ T, fourierCoeff f T *
        ∏ i : ι,
          if i ∈ S then (if ρ i = none then (1 : ℝ) else 0)
          else if i ∈ T then (match ρ i with | none => 0 | some b => signVal b)
          else 1 := by
  have hfill : (fun x => f (ρ.fill x)) =
      fun x => f (ρ.free.piecewise x (fun i => (ρ i).getD false)) := funext fun x =>
    congrArg f <| funext fun i => by
      by_cases hi : i ∈ ρ.free
      · rw [PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.1 hi),
          piecewise_eq_of_mem _ _ _ hi]
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 fun h => hi (PartialAssignment.mem_free.2 h)
        rw [PartialAssignment.fill_of_eq_some hb, piecewise_eq_of_notMem _ _ _ hi, hb,
          Option.getD_some]
  rw [hfill, fourierCoeff_piecewise, sum_filter, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases hST : S ⊆ T
  · simp only [hST, ↓reduceIte]
    by_cases hinter : T ∩ ρ.free = S
    · simp only [hinter, ↓reduceIte]; congr 1
      have hchi : chi ℝ (T \ ρ.free) (fun i => (ρ i).getD false) =
          ∏ i : ι, if i ∈ T \ ρ.free then signVal ((ρ i).getD false) else 1 := by
        rw [chi_eq_prod_signVal, prod_ite_mem, univ_inter]
      rw [hchi]
      refine prod_congr rfl fun i _ => ?_
      by_cases hiS : i ∈ S
      · have hiFree : i ∈ ρ.free := (hinter ▸ hiS |> mem_inter.1).2
        simp only [hiS, PartialAssignment.mem_free.1 hiFree, ↓reduceIte,
          show i ∉ T \ ρ.free from fun h => (mem_sdiff.1 h).2 hiFree]
      · by_cases hiT : i ∈ T
        · have hiNF : i ∉ ρ.free := fun hf => hiS (hinter ▸ mem_inter.2 ⟨hiT, hf⟩)
          obtain ⟨b, hb⟩ :=
            Option.ne_none_iff_exists'.1 fun h => hiNF (PartialAssignment.mem_free.2 h)
          simp only [hiS, hiT, ↓reduceIte, mem_sdiff.2 ⟨hiT, hiNF⟩, hb, Option.getD_some]
        · simp only [hiS, hiT, ↓reduceIte, show i ∉ T \ ρ.free from fun h => hiT (mem_sdiff.1 h).1]
    · simp only [hinter, ↓reduceIte]
      have hex : ∃ i : ι, (i ∈ S ∧ ρ i ≠ none) ∨ (i ∈ T ∧ i ∉ S ∧ ρ i = none) := by
        by_contra hall; push Not at hall; apply hinter; ext i
        simp only [mem_inter, PartialAssignment.mem_free]
        exact ⟨fun ⟨hiT, hρi⟩ => by_contra fun hiS => (hall i).2 hiT hiS hρi,
          fun hiS => ⟨hST hiS, (hall i).1 hiS⟩⟩
      obtain ⟨i, ⟨hiS, hne⟩ | ⟨hiT, hiS, heq⟩⟩ := hex
      · rw [prod_eq_zero (mem_univ i) (by simp only [hiS, hne, ↓reduceIte]), mul_zero]
      · rw [prod_eq_zero (mem_univ i) (by simp only [hiS, hiT, heq, ↓reduceIte]), mul_zero]
  · simp only [hST, show T ∩ ρ.free ≠ S from fun h => hST (h ▸ inter_subset_left), ↓reduceIte]

/-- **Exact random-restriction representation of shifted coefficients**:
averaging `fourierCoeff (fun x => f (ρ.fill x)) S` under `restrProdWeight z` equals
`(1 / 2) ^ #S * shiftedCoeff f z S`. -/
theorem sum_restrProdWeight_mul_fourierCoeff (f : (ι → Bool) → ℝ) (z : ι → ℝ) (S : Finset ι) :
    ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * fourierCoeff (fun x => f (ρ.fill x)) S =
      (1 / 2 : ℝ) ^ #S * shiftedCoeff f z S := by
  have hexp : ∀ ρ : PartialAssignment ι,
      restrProdWeight z ρ * fourierCoeff (fun x => f (ρ.fill x)) S =
      ∑ T : Finset ι with S ⊆ T, fourierCoeff f T * ∏ i : ι, (restrWeight (z i) (ρ i) *
        if i ∈ S then (if ρ i = none then (1 : ℝ) else 0)
        else if i ∈ T then (match ρ i with | none => 0 | some b => signVal b) else 1) := fun ρ => by
    rw [fourierCoeff_fill_eq_sum_prod, mul_sum]
    refine sum_congr rfl fun T _ => by rw [restrProdWeight, mul_left_comm, ← prod_mul_distrib]
  simp_rw [hexp]; rw [sum_comm, shiftedCoeff, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_sum, (Fintype.prod_sum fun i o => restrWeight (z i) o *
    (if i ∈ S then (if o = none then (1 : ℝ) else 0)
     else if i ∈ T then (match o with | none => 0 | some b => signVal b) else 1)).symm]
  have hfac : ∀ i : ι, (∑ o : Option Bool, restrWeight (z i) o *
        (if i ∈ S then (if o = none then (1 : ℝ) else 0)
         else if i ∈ T then (match o with | none => 0 | some b => signVal b) else 1)) =
      if i ∈ S then (1 / 2 : ℝ) else if i ∈ T \ S then z i else 1 := fun i => by
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte, Fintype.sum_option, Fintype.sum_bool, Option.some_ne_none,
        mul_one, mul_zero, add_zero, restrWeight]
    · by_cases hiT : i ∈ T
      · simp only [hiS, hiT, mem_sdiff.2 ⟨hiT, hiS⟩, ↓reduceIte, Fintype.sum_option, mul_zero,
          zero_add, sum_restrWeight_some_signVal]
      · simp only [hiS, hiT, show i ∉ T \ S from fun h => hiT (mem_sdiff.1 h).1, ↓reduceIte,
          mul_one, sum_restrWeight]
  simp_rw [hfac]
  rw [prod_ite, prod_const, filter_univ_mem, prod_ite, prod_const_one, mul_one,
    show (univ.filter fun i => ¬ i ∈ S).filter (fun i => i ∈ T \ S) = T \ S by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.2, h⟩⟩]
  ring

/-- **Pointwise bound on shifted coefficients inside `[-1/2, 1/2]^ι`**:
when `∀ x, |f x| ≤ 1` and `∀ i, |z i| ≤ 1 / 2`, every shifted coefficient satisfies
`|shiftedCoeff f z S| ≤ 2 ^ #S`. -/
theorem abs_shiftedCoeff_le_two_pow {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2) (S : Finset ι) :
    |shiftedCoeff f z S| ≤ (2 : ℝ) ^ #S := by
  have h1 : |(1 / 2 : ℝ) ^ #S * shiftedCoeff f z S| ≤ 1 := by
    rw [← sum_restrProdWeight_mul_fourierCoeff]
    calc _ ≤ ∑ ρ : PartialAssignment ι,
            |restrProdWeight z ρ * fourierCoeff (fun x => f (ρ.fill x)) S| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ : PartialAssignment ι, restrProdWeight z ρ := sum_le_sum fun ρ _ => by
          have hw := restrProdWeight_nonneg hz ρ
          rw [abs_mul, abs_of_nonneg hw]
          exact mul_le_of_le_one_right hw
            (abs_fourierCoeff_le_one_of_abs_le_one (fun x => hf (ρ.fill x)) S)
      _ = 1 := sum_restrProdWeight z
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ #S), one_div, inv_pow] at h1
  calc |shiftedCoeff f z S| = (2 : ℝ) ^ #S * (((2 : ℝ) ^ #S)⁻¹ * |shiftedCoeff f z S|) := by
        field_simp
    _ ≤ (2 : ℝ) ^ #S := by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ #S by positivity]

/-- **Random-restriction bound on level-`k` shifted coefficients**:
if `|z i| ≤ 1 / 2` for all `i`, and every restriction `f ∘ ρ.fill` has level-`k` Fourier `ℓ₁`
weight at most `B`, then `∑ S with #S = k, |shiftedCoeff f z S| ≤ 2 ^ k * B`. -/
theorem sum_abs_shiftedCoeff_le_of_forall_restrict (f : (ι → Bool) → ℝ)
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
          rw [sum_comm]; exact sum_congr rfl fun ρ _ => by rw [fourierLevelL1, mul_sum]
      _ ≤ ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * B :=
          sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hB ρ) (restrProdWeight_nonneg hz ρ)
      _ = B := by rw [← sum_mul, sum_restrProdWeight, one_mul]
  calc ∑ S : Finset ι with #S = k, |shiftedCoeff f z S|
      = (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * ∑ S : Finset ι with #S = k, |shiftedCoeff f z S|) := by
        rw [one_div, inv_pow]; field_simp
    _ ≤ (2 : ℝ) ^ k * B := mul_le_mul_of_nonneg_left hstep (by positivity)

end MultilinearExt

end Cslib.BitString

/-! ### Unbounded fan-in `AC⁰` level-2 Fourier `ℓ₁` bounds -/

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.DecisionTree Finset
open scoped BigOperators

/-- Explicit level-2 Fourier `ℓ₁` upper bound formula for an `M`-input depth-`d` size-`S` circuit
at switching parameter `s`. -/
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
  have hℓpos : (0 : ℝ) < (ℓ.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hℓ2
  by_cases hsℓ : s ≤ ℓ
  · have hM : s * (16 * s + 1) ^ d ≤ M :=
      (Nat.mul_le_mul_right _ hsℓ).trans (Nat.div_mul_le_self M _)
    have hsw := two_pow_mul_card_filter_exists_not_shallow_le (p := C.program) hs hM d le_rfl
    set W := PartialAssignment.withFree (Fin M) ℓ
    set Bad := W.filter fun ρ =>
      ∃ k, C.program.depths k ≤ d ∧ ¬ Shallow s ρ fun x => C.program.eval interpretation x k
    have hWpos : 0 < #W := by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      exact Nat.mul_pos (Nat.choose_pos hℓM) (by positivity)
    have hBad_frac : (#Bad : ℝ) / (#W : ℝ) ≤ (S : ℝ) / (2 : ℝ) ^ s := by
      have hG : #{k | C.program.depths k ≤ d} ≤ S :=
        (card_filter_le _ _).trans (by simpa only [card_univ, Fintype.card_fin] using hS)
      have hreal : (2 : ℝ) ^ s * (#Bad : ℝ) ≤ (S : ℝ) * (#W : ℝ) := by
        exact_mod_cast hsw.trans (Nat.mul_le_mul_right _ hG)
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (#W : ℝ)) (by positivity : (0 : ℝ) < 2 ^ s)]
      linarith
    have hgood : ∀ ρ ∈ W, ρ ∉ Bad →
        fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 ≤ (s.choose 2 : ℝ) := fun ρ hρW hnb => by
      have hout : Shallow s ρ fun x => C.program.trace interpretation x (C.outputs 0) :=
        shallow_output hs fun k hk => by_contra fun hd' =>
          hnb (mem_filter.2 ⟨hρW, k, hk.trans hd, hd'⟩)
      rw [show (fun x => C.program.trace interpretation x (C.outputs 0)) = f from
        funext fun x => congrFun (hC x) 0] at hout
      obtain ⟨t, ht, htd⟩ := hout.exists_tree
      rw [show (fun x => signVal (f (ρ.fill x))) = fun x => signVal (t.eval x) from
        funext fun x => congrArg signVal (ht x).symm]
      exact (DecisionTree.fourierLevelL1_signVal_le_choose t 2).trans
        (by exact_mod_cast Nat.choose_le_choose 2 htd.le)
    have htriv : ∀ ρ : PartialAssignment (Fin M),
        fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 ≤ (M.choose 2 : ℝ) := fun ρ => by
      simpa only [Fintype.card_fin] using
        fourierLevelL1_le_choose_card (fun x => (abs_signVal (f (ρ.fill x))).le) 2
    have hexp_le : 𝔼 ρ ∈ W, fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 ≤
        (s.choose 2 : ℝ) + ((S : ℝ) / (2 : ℝ) ^ s) * (M.choose 2 : ℝ) := by
      have hWreal : (0 : ℝ) < (#W : ℝ) := by exact_mod_cast hWpos
      rw [expect_eq_sum_div_card, div_le_iff₀ hWreal]
      have hsub : W.filter (· ∈ Bad) = Bad := by
        ext ρ; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
      calc ∑ ρ ∈ W, fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2
          ≤ ∑ ρ ∈ W, ((s.choose 2 : ℝ) + if ρ ∈ Bad then (M.choose 2 : ℝ) else 0) :=
            sum_le_sum fun ρ hρ => by
              by_cases hB : ρ ∈ Bad
              · simp only [hB, ↓reduceIte]
                linarith [htriv ρ, Nat.cast_nonneg (α := ℝ) (s.choose 2)]
              · simp only [hB, ↓reduceIte, add_zero]; exact hgood ρ hρ hB
        _ = ((s.choose 2 : ℝ) + ((#Bad : ℝ) / (#W : ℝ)) * (M.choose 2 : ℝ)) * (#W : ℝ) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite, sum_const_zero, add_zero,
              sum_const, nsmul_eq_mul, hsub]; field_simp
        _ ≤ ((s.choose 2 : ℝ) + ((S : ℝ) / (2 : ℝ) ^ s) * (M.choose 2 : ℝ)) * (#W : ℝ) := by gcongr
    exact (fourierLevelL1_le_expect_withFree hℓ2 hℓM (fun x => signVal (f x))).trans
      (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  · have htriv : fourierLevelL1 (fun x => signVal (f x)) 2 ≤ (M.choose 2 : ℝ) := by
      simpa only [Fintype.card_fin] using
        fourierLevelL1_le_choose_card (fun x => (abs_signVal (f x)).le) 2
    have hratio : (1 : ℝ) ≤ (s.choose 2 : ℝ) / (ℓ.choose 2 : ℝ) :=
      (one_le_div hℓpos).2 (by exact_mod_cast Nat.choose_le_choose 2 (by omega))
    calc fourierLevelL1 (fun x => signVal (f x)) 2
        ≤ (M.choose 2 : ℝ) * ((s.choose 2 : ℝ) / (ℓ.choose 2 : ℝ)) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (M.choose 2)]
      _ = ((M.choose 2 : ℝ) / (ℓ.choose 2 : ℝ)) * (s.choose 2 : ℝ) := by ring
      _ ≤ ac0L1TwoBound M d S s := by
          rw [ac0L1TwoBound]; gcongr
          linarith [show (0 : ℝ) ≤ ((S : ℝ) / (2 : ℝ) ^ s) * (M.choose 2 : ℝ) by positivity]

/-- Simplified polynomial upper bound on `ac0L1TwoBound M d S s`:
`ac0L1TwoBound M d S s ≤ 8 * (16 * s + 1) ^ (2 * d) * (s ^ 2 + (S / 2 ^ s) * M ^ 2)`. -/
theorem ac0L1TwoBound_le_simplified {M d S s : ℕ} (hℓ2 : 2 ≤ M / (16 * s + 1) ^ d) :
    ac0L1TwoBound M d S s ≤
      8 * ((16 * s + 1 : ℝ) ^ (2 * d)) *
        ((s : ℝ) ^ 2 + ((S : ℝ) / (2 : ℝ) ^ s) * (M : ℝ) ^ 2) := by
  set K := (16 * s + 1) ^ d; set ℓ := M / K
  have hℓpos : (0 : ℝ) < (ℓ.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hℓ2
  have hMle2 : (M : ℝ) ≤ 2 * (ℓ : ℝ) * (K : ℝ) := by
    have hMlt : M < (ℓ + 1) * K :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.pow_pos (by omega))
    exact_mod_cast (Nat.le_of_lt hMlt).trans (Nat.mul_le_mul_right K (by omega : ℓ + 1 ≤ 2 * ℓ))
  have hchM : (M.choose 2 : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by
    rw [Nat.choose_two_right]
    have hnat : 2 * (M * (M - 1) / 2) ≤ M * M :=
      (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left M (Nat.sub_le M 1))
    linarith [show (2 : ℝ) * ((M * (M - 1) / 2 : ℕ) : ℝ) ≤ (M : ℝ) * (M : ℝ) by
      exact_mod_cast hnat, sq (M : ℝ)]
  have hchℓ : (ℓ : ℝ) ^ 2 / 4 ≤ (ℓ.choose 2 : ℝ) := by
    rw [Nat.choose_two_right]
    have hmul : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd
    have hnat : ℓ * ℓ ≤ 4 * (ℓ * (ℓ - 1) / 2) := by
      have h1 : ℓ * ℓ ≤ ℓ * (2 * (ℓ - 1)) := Nat.mul_le_mul_left ℓ (by omega)
      have h2 : ℓ * (2 * (ℓ - 1)) = 2 * (ℓ * (ℓ - 1)) := by ring
      omega
    linarith [show (ℓ : ℝ) * (ℓ : ℝ) ≤ 4 * ((ℓ * (ℓ - 1) / 2 : ℕ) : ℝ) by exact_mod_cast hnat,
      sq (ℓ : ℝ)]
  have hratio : (M.choose 2 : ℝ) / (ℓ.choose 2 : ℝ) ≤ 8 * ((16 * s + 1 : ℝ) ^ (2 * d)) := by
    rw [div_le_iff₀ hℓpos]
    have hKsq : (K : ℝ) ^ 2 = (16 * s + 1 : ℝ) ^ (2 * d) := by
      simp only [K, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        ← pow_mul, mul_comm d 2]
    nlinarith [hchM, hchℓ, hKsq, sq_nonneg (K : ℝ), hMle2]
  have hchS : (s.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 := by
    rw [Nat.choose_two_right]
    have hnat : s * (s - 1) / 2 ≤ s * s :=
      (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left s (Nat.sub_le s 1))
    linarith [show ((s * (s - 1) / 2 : ℕ) : ℝ) ≤ (s : ℝ) * (s : ℝ) by exact_mod_cast hnat,
      sq (s : ℝ)]
  have hchM' : (M.choose 2 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith [hchM, sq_nonneg (M : ℝ)]
  rw [ac0L1TwoBound]; gcongr

/-- **Restriction-closed level-2 Fourier `ℓ₁` bound for `AC⁰` circuits**:
restricting `C` by any partial assignment `ρ` via `Unbounded.restrictCircuit ρ` increases depth by
at most `1` and size by `2`, yielding the level-2 Fourier `ℓ₁` bound at `(d + 1, S + 2)`. -/
theorem fourierLevelL1_two_restrict_le {M d S s : ℕ} {f : BooleanFunction M}
    {C : Circuit signature M 1} (hC : C.Computes interpretation (single f))
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ M / (16 * s + 1) ^ (d + 1)) (ρ : PartialAssignment (Fin M)) :
    fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 ≤ ac0L1TwoBound M (d + 1) (S + 2) s := by
  let C' : Circuit signature M 1 := C.comp (restrictCircuit ρ)
  refine fourierLevelL1_two_le_of_computes (C := C') (fun x => funext fun j => by
      simp only [C', Circuit.eval_comp, eval_restrictCircuit, single]
      exact congrFun (hC (ρ.fill x)) j)
    ((Circuit.depth_comp_le C _).trans (Nat.add_le_add hd (depth_restrictCircuit_le ρ)))
    (by have h : C'.size = (restrictCircuit ρ).size + C.size := by simp only [C', circuit_simps]
        rw [h, size_restrictCircuit]; omega)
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
