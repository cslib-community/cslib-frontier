/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.SpreadFourierTail.SharpFamilies
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Nonnegative-Penalty Linearization Floor and Sub-`n` Bivariate Sandwich Separation

Proves the universal nonnegative-penalty linearization floor and separates Fourier-tail
linearization from genuine sub-`n` `IsGapSandwiched` polynomial degree:

1. **Universal Nonnegative-Penalty Linearization Floor (`nonneg_penalty_linearization_floor`):**
   For any real functions `f, g : (ι → Bool) → ℝ` and any sandwich `L = L₀ - R`, `U = U₀ + R`
   with `R ≥ 0`, `L₀ ≤ f ≤ U₀`, and `L ≤ g ≤ U`, the expected gap satisfies
   `𝔼 x, |g x - f x| ≤ 𝔼 x, ((U₀ x + R x) - (L₀ x - R x))`.
2. **`M = 16` Disjoint-Petal Matching Floor (`disjointMatching_sixteen_linearization_floor`):**
   Every nonnegative-penalty linearization around `1[fourierLow ≥ 1]` for `disjointPetalFamily 16 2`
   (`n = 32`, `r = 4`) incurs expected gap at least `203307177 / 1073741824`.
3. **Signed Parity `K_{r,r}` Zero-Linear-Part Family (`signedParityBipartiteFamily`):**
   An `r`-support-spread `2`-uniform signed family on `Fin r ⊕ Fin r` (`4 * r^2` clauses of weight
   `± 1 / (4 * r^2)`) whose `q = 1/2` normalized evaluation is
   `(1 / r^2) * (∑ a, (-1)^{x(inl a)}) * (∑ b, (-1)^{x(inr b)})`
   (`signedParityBipartite_normalizedEval`), while both `fourierLow ... 2` and
   `levelWeight 1 (fourierTail ... 1)` vanish identically (`signedParityBipartite_fourierLow_zero`,
   `signedParityBipartite_levelOneWeight_zero`).
4. **Sub-`n` Bivariate Degree-4 Separation on Signed Parity `K_{3,3}` (`n = 6`):**
   Every nonnegative-penalty linearization around `1[θ ≤ fourierLow ... 2]` (for any threshold `θ`)
   incurs expected gap at least `1 / 2` (`signedParityK33_linearization_floor_half`), yet
   `1[0 ≤ normalizedEval (signedParityBipartiteFamily 3 _) (1 / 2)]` admits an explicit genuinely
   sub-`n` bivariate degree-4 sandwich `IsGapSandwiched 4 (1 / 4)` derived from the exact
   3-bit majority Fourier expansion (`signedParityK33_isGapSandwiched_deg4`), strictly beating
   `1 / 2`.

## Main definitions

* `Cslib.BitString.signedParityBipartiteFamily`: `r`-spread signed parity family on `Fin r ⊕ Fin r`
  with identically vanishing linear part.

## Main results

* `Cslib.BitString.nonneg_penalty_linearization_floor`: universal `𝔼 |g - f| ≤ 𝔼 (U - L)` floor
  for all nonnegative-penalty linearizations.
* `Cslib.BitString.disjointMatching_sixteen_linearization_floor`: exact `203307177 / 1073741824`
  linearization floor on 16 disjoint `2`-AND petals (`n = 32`).
* `Cslib.BitString.signedParityBipartite_normalizedEval`,
  `Cslib.BitString.signedParityBipartite_fourierLow_zero`,
  `Cslib.BitString.signedParityBipartite_levelOneWeight_zero`: exact evaluation and vanishing
  linear part (`W_1 = 0`) for signed parity `K_{r,r}`.
* `Cslib.BitString.signedParityK33_linearization_floor_half`,
  `Cslib.BitString.signedParityK33_isGapSandwiched_deg4`: `1 / 2` linearization floor vs.
  sub-`n` bivariate degree-4 `IsGapSandwiched 4 (1 / 4)` on signed parity `K_{3,3}`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

noncomputable section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-! ### 1. Universal nonnegative-penalty linearization floor -/

/-- **Universal Nonnegative-Penalty Linearization Floor:** for any functions `f, g` and any
sandwich `L = L₀ - R`, `U = U₀ + R` with `R ≥ 0`, `L₀ ≤ f ≤ U₀`, and `L ≤ g ≤ U`, the expected
sandwich gap is at least `𝔼 x, |g x - f x|`. -/
theorem nonneg_penalty_linearization_floor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g L₀ U₀ R : (ι → Bool) → ℝ)
    (hR : ∀ x, 0 ≤ R x)
    (h0 : ∀ x, L₀ x ≤ f x ∧ f x ≤ U₀ x)
    (h1 : ∀ x, L₀ x - R x ≤ g x ∧ g x ≤ U₀ x + R x) :
    𝔼 x, |g x - f x| ≤ 𝔼 x, ((U₀ x + R x) - (L₀ x - R x)) := by
  refine expect_le_expect fun x _ => ?_
  rcases h0 x with ⟨hL0, hU0⟩
  rcases h1 x with ⟨hL1, hU1⟩
  have hRx := hR x
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Exact `203307177 / 1073741824` nonnegative-penalty linearization floor for the `M = 16`
disjoint `2`-AND matching (`n = 32`, `r = 4`). -/
theorem disjointMatching_sixteen_linearization_floor (L₀ U₀ R : (Fin 16 × Fin 2 → Bool) → ℝ)
    (hR : ∀ x, 0 ≤ R x)
    (h0 : ∀ x,
      let F := disjointPetalFamily 16 2 (r := 4) (by norm_num) (by norm_num)
      L₀ x ≤ (if (1 : ℝ) ≤ fourierLow F (1 / 2) 2 x then 1 else 0) ∧
      (if (1 : ℝ) ≤ fourierLow F (1 / 2) 2 x then 1 else 0) ≤ U₀ x)
    (h1 : ∀ x,
      let F := disjointPetalFamily 16 2 (r := 4) (by norm_num) (by norm_num)
      L₀ x - R x ≤ (if (1 : ℝ) ≤ normalizedEval F (1 / 2) x then 1 else 0) ∧
      (if (1 : ℝ) ≤ normalizedEval F (1 / 2) x then 1 else 0) ≤ U₀ x + R x) :
    (203307177 / 1073741824 : ℝ) ≤ 𝔼 x, ((U₀ x + R x) - (L₀ x - R x)) := by
  let F := disjointPetalFamily 16 2 (r := 4) (by norm_num) (by norm_num)
  have hdis := disjointMatching_disagree_expect (M := 16) (r := 4) (by norm_num) (by norm_num)
  have hfl := disjointMatching_exact_floors.2.2.2
  have hbound := nonneg_penalty_linearization_floor
    (fun x => if (1 : ℝ) ≤ fourierLow F (1 / 2) 2 x then 1 else 0)
    (fun x => if (1 : ℝ) ≤ normalizedEval F (1 / 2) x then 1 else 0)
    L₀ U₀ R hR h0 h1
  rw [hdis, hfl] at hbound
  exact hbound

/-! ### 2. Signed parity `K_{r,r}` family with zero linear part (`W_1 = 0`) -/

/-- One of the 4 signed conjunctions representing the signed parity edge `(inl a, inr b)`. -/
private def signedParityClause (r : ℕ) (s : Fin 4) (a b : Fin r) :
    SignedConjunction (Fin r ⊕ Fin r) :=
  match s.val with
  | 0 => { pos := {Sum.inl a, Sum.inr b}, neg := ∅, disjoint := disjoint_empty_right _,
           coeff := 1 / (4 * (r : ℝ) * r) }
  | 1 => { pos := ∅, neg := {Sum.inl a, Sum.inr b}, disjoint := disjoint_empty_left _,
           coeff := 1 / (4 * (r : ℝ) * r) }
  | 2 => { pos := {Sum.inl a}, neg := {Sum.inr b},
           disjoint := disjoint_singleton.2 Sum.inl_ne_inr,
           coeff := -(1 / (4 * (r : ℝ) * r)) }
  | _ => { pos := {Sum.inr b}, neg := {Sum.inl a},
           disjoint := disjoint_singleton.2 Sum.inr_ne_inl,
           coeff := -(1 / (4 * (r : ℝ) * r)) }

private theorem signedParityClause_supp (r : ℕ) (s : Fin 4) (a b : Fin r) :
    (signedParityClause r s a b).supp = {Sum.inl a, Sum.inr b} := by
  fin_cases s <;>
    simp only [signedParityClause, SignedConjunction.supp, union_empty, empty_union]
  · ext v; simp only [mem_union, mem_singleton, mem_insert]
  · ext v; simp only [mem_union, mem_singleton, mem_insert, or_comm]

private theorem abs_signedParityClause_coeff (r : ℕ) (s : Fin 4) (a b : Fin r) :
    |(signedParityClause r s a b).coeff| = 1 / (4 * (r : ℝ) * r) := by
  fin_cases s <;>
    simp only [signedParityClause, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 1 / (4 * r * r) by
      positivity)]

/-- Spread proof for `signedParityBipartiteFamily`. -/
private theorem signedParityBipartiteFamily_spread {r : ℕ} (hr : 1 ≤ r)
    (T : Finset (Fin r ⊕ Fin r)) :
    ∑ i ∈ univ.filter (fun i : Fin (4 * (r * r)) =>
        T ⊆ (signedParityClause r (finProdFinEquiv.symm i).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2).supp),
      |(signedParityClause r (finProdFinEquiv.symm i).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2).coeff| ≤ (r : ℝ)⁻¹ ^ #T := by
  have hcard : #(univ.filter (fun i : Fin (4 * (r * r)) =>
      T ⊆ ({Sum.inl (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1,
        Sum.inr (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2} : Finset _))) =
      4 * #(univ.filter fun p : Fin r × Fin r =>
        T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) := by
    let e := (finProdFinEquiv (m := 4) (n := r * r)).symm
    have h1 : #(univ.filter (fun i : Fin (4 * (r * r)) =>
        T ⊆ ({Sum.inl (finProdFinEquiv.symm (e i).2).1,
          Sum.inr (finProdFinEquiv.symm (e i).2).2} : Finset _))) =
        #((univ : Finset (Fin 4)) ×ˢ univ.filter (fun j : Fin (r * r) =>
          T ⊆ ({Sum.inl (finProdFinEquiv.symm j).1,
            Sum.inr (finProdFinEquiv.symm j).2} : Finset _))) := by
      refine card_nbij e ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro i hi
        simp only [mem_coe, mem_filter, mem_univ, true_and, mem_product] at hi ⊢
        exact hi
      · intro q hq
        refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
        simp only [mem_coe, mem_product, mem_univ, true_and, mem_filter,
          e.apply_symm_apply] at hq ⊢
        exact hq
    rw [← card_finMul_filter_eq_prod r T]
    change #((univ.filter fun i : Fin (4 * (r * r)) =>
      T ⊆ ({Sum.inl (finProdFinEquiv.symm (e i).2).1,
        Sum.inr (finProdFinEquiv.symm (e i).2).2} : Finset _))) = _
    rw [h1, card_product, card_univ, Fintype.card_fin]
  simp_rw [signedParityClause_supp, abs_signedParityClause_coeff]
  rw [sum_const, nsmul_eq_mul, hcard]
  have hcast : ((4 * #(univ.filter fun p : Fin r × Fin r =>
      T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) : ℕ) : ℝ) * (1 / (4 * (r : ℝ) * r)) =
      (#(univ.filter fun p : Fin r × Fin r =>
        T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) : ℝ) * (1 / ((r : ℝ) * r)) := by
    push_cast; ring
  rw [hcast]
  exact bipartiteFilter_div_sq_le hr T

/-- Signed parity `K_{r,r}` as an `r`-support-spread `2`-uniform `SpreadFamily` on `Fin r ⊕ Fin r`
with `4 * r^2` clauses of weight `± 1 / (4 * r^2)`. -/
def signedParityBipartiteFamily (r : ℕ) (hr : 1 ≤ r) :
    SpreadFamily (Fin r ⊕ Fin r) (4 * (r * r)) 2 r where
  clauses := fun idx =>
    let q := finProdFinEquiv.symm idx
    let p := finProdFinEquiv.symm q.2
    signedParityClause r q.1 p.1 p.2
  width_le := fun idx => by
    dsimp only; rw [signedParityClause_supp]; exact card_le_two
  r_pos := by exact_mod_cast (show 0 < r by omega)
  spread := signedParityBipartiteFamily_spread hr

/-- Reindexing a sum over `Fin (4 * (r * r))` as `∑ p : Fin r × Fin r, ∑ s : Fin 4`. -/
private theorem sum_signedParity_reindex {r : ℕ} (f : Fin 4 → Fin r → Fin r → ℝ) :
    ∑ i : Fin (4 * (r * r)),
      f (finProdFinEquiv.symm i).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2 =
    ∑ p : Fin r × Fin r, ∑ s : Fin 4, f s p.1 p.2 := by
  let e : Fin (4 * (r * r)) ≃ (Fin r × Fin r) × Fin 4 :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
      (Equiv.prodComm _ _))
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun i => rfl

private theorem signedParityClause_0 (r : ℕ) (a b : Fin r) :
    signedParityClause r 0 a b =
      { pos := {Sum.inl a, Sum.inr b}, neg := ∅, disjoint := disjoint_empty_right _,
        coeff := 1 / (4 * (r : ℝ) * r) } := rfl

private theorem signedParityClause_1 (r : ℕ) (a b : Fin r) :
    signedParityClause r 1 a b =
      { pos := ∅, neg := {Sum.inl a, Sum.inr b}, disjoint := disjoint_empty_left _,
        coeff := 1 / (4 * (r : ℝ) * r) } := rfl

private theorem signedParityClause_2 (r : ℕ) (a b : Fin r) :
    signedParityClause r 2 a b =
      { pos := {Sum.inl a}, neg := {Sum.inr b},
        disjoint := disjoint_singleton.2 Sum.inl_ne_inr,
        coeff := -(1 / (4 * (r : ℝ) * r)) } := rfl

private theorem signedParityClause_3 (r : ℕ) (a b : Fin r) :
    signedParityClause r 3 a b =
      { pos := {Sum.inr b}, neg := {Sum.inl a},
        disjoint := disjoint_singleton.2 Sum.inr_ne_inl,
        coeff := -(1 / (4 * (r : ℝ) * r)) } := rfl

/-- Exact `q = 1/2` normalized evaluation of signed parity `K_{r,r}`:
`(1 / r^2) * (∑ a, (-1)^{x(inl a)}) * (∑ b, (-1)^{x(inr b)})`. -/
theorem signedParityBipartite_normalizedEval {r : ℕ} (hr : 1 ≤ r) (x : Fin r ⊕ Fin r → Bool) :
    normalizedEval (signedParityBipartiteFamily r hr) (1 / 2) x =
      (1 / ((r : ℝ) * r)) *
        (∑ a : Fin r, (-1 : ℝ) ^ (x (Sum.inl a)).toNat) *
        (∑ b : Fin r, (-1 : ℝ) ^ (x (Sum.inr b)).toNat) := by
  unfold normalizedEval
  dsimp only [signedParityBipartiteFamily]
  rw [sum_signedParity_reindex (fun s a b =>
    (signedParityClause r s a b).coeff * (signedParityClause r s a b).normalizedEval (1 / 2) x)]
  have hedge : ∀ a b : Fin r,
      ∑ s : Fin 4, (signedParityClause r s a b).coeff *
          (signedParityClause r s a b).normalizedEval (1 / 2) x =
        (1 / ((r : ℝ) * r)) * ((-1 : ℝ) ^ (x (Sum.inl a)).toNat *
          (-1 : ℝ) ^ (x (Sum.inr b)).toNat) := fun a b => by
    rw [Fin.sum_univ_four, signedParityClause_0, signedParityClause_1, signedParityClause_2,
      signedParityClause_3]
    simp only [SignedConjunction.normalizedEval, prod_empty, prod_singleton,
      prod_pair Sum.inl_ne_inr]
    cases x (Sum.inl a) <;> cases x (Sum.inr b) <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true] <;> ring
  simp_rw [hedge]
  rw [← mul_sum, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul, mul_assoc]

/-- The degree-`< 2` Fourier part of signed parity `K_{r,r}` at `q = 1/2` vanishes identically. -/
theorem signedParityBipartite_fourierLow_zero {r : ℕ} (hr : 1 ≤ r) (x : Fin r ⊕ Fin r → Bool) :
    fourierLow (signedParityBipartiteFamily r hr) (1 / 2) 2 x = 0 := by
  unfold fourierLow
  dsimp only [signedParityBipartiteFamily]
  rw [sum_signedParity_reindex (fun s a b =>
    (signedParityClause r s a b).coeff *
      ∑ S ∈ (signedParityClause r s a b).supp.powerset.filter (#· < 2),
        (-((1 / 2 : ℝ) / (1 - 1 / 2))) ^ #(S ∩ (signedParityClause r s a b).neg) *
          ∏ v ∈ S, biasedXi (1 / 2) (x v))]
  refine sum_eq_zero fun p _ => ?_
  have hfil : ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin r ⊕ Fin r)).powerset.filter (#· < 2) =
      {∅, {Sum.inl p.1}, {Sum.inr p.2}} :=
    pair_powerset_filter_lt_two (Sum.inl p.1) (Sum.inr p.2)
  have hneg1 : -((1 / 2 : ℝ) / (1 - 1 / 2)) = -1 := by norm_num
  have hsum3 : ∀ (N : Finset (Fin r ⊕ Fin r)),
      ∑ S ∈ ({∅, {Sum.inl p.1}, {Sum.inr p.2}} : Finset (Finset (Fin r ⊕ Fin r))),
        (-1 : ℝ) ^ #(S ∩ N) * ∏ v ∈ S, biasedXi (1 / 2) (x v) =
      1 + (-1 : ℝ) ^ #({Sum.inl p.1} ∩ N) * biasedXi (1 / 2) (x (Sum.inl p.1)) +
        (-1 : ℝ) ^ #({Sum.inr p.2} ∩ N) * biasedXi (1 / 2) (x (Sum.inr p.2)) := fun N => by
    rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact
          ⟨(singleton_nonempty _).ne_empty.symm, (singleton_nonempty _).ne_empty.symm⟩),
      sum_pair (fun h => Sum.inl_ne_inr (singleton_injective h))]
    simp only [empty_inter, card_empty, pow_zero, prod_empty, mul_one, prod_singleton]
    ring
  simp_rw [signedParityClause_supp, hfil, hneg1, hsum3]
  rw [Fin.sum_univ_four, signedParityClause_0, signedParityClause_1, signedParityClause_2,
    signedParityClause_3]
  have h11 : ({Sum.inl p.1} : Finset (Fin r ⊕ Fin r)) ∩ {Sum.inl p.1, Sum.inr p.2} =
      {Sum.inl p.1} := singleton_inter_of_mem (mem_insert_self _ _)
  have h22 : ({Sum.inr p.2} : Finset (Fin r ⊕ Fin r)) ∩ {Sum.inl p.1, Sum.inr p.2} =
      {Sum.inr p.2} := singleton_inter_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have h12 : ({Sum.inl p.1} : Finset (Fin r ⊕ Fin r)) ∩ {Sum.inr p.2} = ∅ :=
    singleton_inter_of_notMem (by simp only [mem_singleton, Sum.inl_ne_inr, not_false_eq_true])
  have h21 : ({Sum.inr p.2} : Finset (Fin r ⊕ Fin r)) ∩ {Sum.inl p.1} = ∅ :=
    singleton_inter_of_notMem (by simp only [mem_singleton, Sum.inr_ne_inl, not_false_eq_true])
  simp only [inter_empty, inter_self, h11, h22, h12, h21, card_empty, card_singleton]
  ring

/-- The degree-1 Fourier weight `levelWeight 1 (fourierTail ... 1)` of signed parity `K_{r,r}` at
`q = 1/2` is identically `0`. -/
theorem signedParityBipartite_levelOneWeight_zero {r : ℕ} (hr : 1 ≤ r) :
    levelWeight 1 (fourierTail (signedParityBipartiteFamily r hr) (1 / 2) 1) = 0 := by
  rw [levelWeight_one]
  refine sum_eq_zero fun v _ => ?_
  have hfc : fourierCoeff (fourierTail (signedParityBipartiteFamily r hr) (1 / 2) 1) {v} = 0 := by
    rw [fourierCoeff_fourierTail_half, ite_eq_left (by simp only [card_singleton, le_rfl])]
    have hrew : ∑ i ∈ univ.filter (fun i =>
        ({v} : Finset _) ⊆ ((signedParityBipartiteFamily r hr).clauses i).supp),
        ((signedParityBipartiteFamily r hr).clauses i).coeff *
          (-1 : ℝ) ^ #({v} ∩ ((signedParityBipartiteFamily r hr).clauses i).neg) *
          (-1 : ℝ) ^ #({v} : Finset _) =
        ∑ i : Fin (4 * (r * r)),
          if ({v} : Finset _) ⊆ (signedParityClause r (finProdFinEquiv.symm i).1
            (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
            (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2).supp then
            (signedParityClause r (finProdFinEquiv.symm i).1
              (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
              (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2).coeff *
              (-1 : ℝ) ^ #({v} ∩ (signedParityClause r (finProdFinEquiv.symm i).1
                (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
                (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2).neg) *
              (-1 : ℝ) ^ #({v} : Finset _)
          else 0 := by
      rw [sum_filter]; rfl
    rw [hrew, sum_signedParity_reindex (fun s a b =>
      if ({v} : Finset _) ⊆ (signedParityClause r s a b).supp then
        (signedParityClause r s a b).coeff *
          (-1 : ℝ) ^ #({v} ∩ (signedParityClause r s a b).neg) * (-1 : ℝ) ^ #({v} : Finset _)
      else 0)]
    refine sum_eq_zero fun p _ => ?_
    simp_rw [signedParityClause_supp]
    by_cases hv : ({v} : Finset _) ⊆ {Sum.inl p.1, Sum.inr p.2}
    · simp_rw [ite_eq_left hv]
      have hv' := singleton_subset_iff.1 hv
      simp only [mem_insert, mem_singleton] at hv'
      rw [Fin.sum_univ_four, signedParityClause_0, signedParityClause_1, signedParityClause_2,
        signedParityClause_3]
      rcases hv' with rfl | rfl
      · have h11 : ({Sum.inl p.1} : Finset (Fin r ⊕ Fin r)) ∩ {Sum.inl p.1, Sum.inr p.2} =
            {Sum.inl p.1} := singleton_inter_of_mem (mem_insert_self _ _)
        have h12 : ({Sum.inl p.1} : Finset (Fin r ⊕ Fin r)) ∩ {Sum.inr p.2} = ∅ :=
          singleton_inter_of_notMem
            (by simp only [mem_singleton, Sum.inl_ne_inr, not_false_eq_true])
        simp only [inter_empty, inter_self, h11, h12, card_empty, card_singleton]; ring
      · have h22 : ({Sum.inr p.2} : Finset (Fin r ⊕ Fin r)) ∩ {Sum.inl p.1, Sum.inr p.2} =
            {Sum.inr p.2} := singleton_inter_of_mem (mem_insert_of_mem (mem_singleton_self _))
        have h21 : ({Sum.inr p.2} : Finset (Fin r ⊕ Fin r)) ∩ {Sum.inl p.1} = ∅ :=
          singleton_inter_of_notMem
            (by simp only [mem_singleton, Sum.inr_ne_inl, not_false_eq_true])
        simp only [inter_empty, inter_self, h22, h21, card_empty, card_singleton]; ring
    · simp_rw [ite_eq_right hv, sum_const_zero]
  rw [hfc, zero_pow two_ne_zero]

/-! ### 3. Signed parity `K_{3,3}` (`n = 6`): `1 / 2` floor vs. sub-`n` degree-4 `1 / 4` sandwich -/

private abbrev K33Idx := Fin 3 ⊕ Fin 3

private def k33Sa : (K33Idx → Bool) → ℝ :=
  chi ℝ {Sum.inl 0} + chi ℝ {Sum.inl 1} + chi ℝ {Sum.inl 2}

private def k33Sb : (K33Idx → Bool) → ℝ :=
  chi ℝ {Sum.inr 0} + chi ℝ {Sum.inr 1} + chi ℝ {Sum.inr 2}

private def k33S3a : (K33Idx → Bool) → ℝ := chi ℝ {Sum.inl 0, Sum.inl 1, Sum.inl 2}
private def k33S3b : (K33Idx → Bool) → ℝ := chi ℝ {Sum.inr 0, Sum.inr 1, Sum.inr 2}

private def k33P4 : (K33Idx → Bool) → ℝ :=
  (fun _ => 1 / 2) + (1 / 8 : ℝ) • ((k33Sa - k33S3a) * k33Sb) - (1 / 8 : ℝ) • (k33Sa * k33S3b)

private def k33L : (K33Idx → Bool) → ℝ := k33P4 - fun _ => 1 / 8
private def k33U : (K33Idx → Bool) → ℝ := k33P4 + fun _ => 1 / 8

private theorem sum_signVal_three (y : Fin 3 → Bool) :
    ∑ a : Fin 3, signVal (y a) = 3 - 2 * (weight y : ℝ) := by
  have hw : weight y + #{a : Fin 3 | y a = false} = 3 := by
    simpa only [weight, Bool.not_eq_true, card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin 3))) (fun a => y a = true)
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin 3))
    (fun a => y a = true) (fun a => signVal (y a))
  have ht : ∑ a ∈ univ with y a = true, signVal (y a) = -(weight y : ℝ) := by
    rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2, signVal_true],
      sum_const, nsmul_eq_mul, mul_neg_one, weight]
  have hf : ∑ a ∈ univ with y a ≠ true, signVal (y a) = (#{a : Fin 3 | y a = false} : ℝ) := by
    have heq : (univ.filter fun a : Fin 3 => y a ≠ true) = univ.filter (fun a => y a = false) := by
      ext a; simp only [mem_filter, Bool.not_eq_true]
    rw [heq, sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2, signVal_false],
      sum_const, nsmul_eq_mul, mul_one]
  have hnat : (weight y : ℝ) + (#{a : Fin 3 | y a = false} : ℝ) = 3 := by
    have hc := congrArg (Nat.cast (R := ℝ)) hw
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hc
  rw [← hsplit, ht, hf, eq_sub_of_add_eq' hnat]; ring

private theorem sum_signVal_three_ne_zero (y : Fin 3 → Bool) :
    ∑ a : Fin 3, signVal (y a) ≠ 0 := by
  rw [sum_signVal_three]
  intro h
  have hnat : 2 * weight y = 3 := by
    have : (2 : ℝ) * weight y = 3 := sub_eq_zero.1 h |>.symm
    exact_mod_cast this
  omega

private theorem signVal_majority_three_eq_ite (y : Fin 3 → Bool) :
    signVal (majority 3 y) = if 0 ≤ ∑ a : Fin 3, signVal (y a) then 1 else -1 := by
  have hsum := sum_signVal_three y
  have hmaj : majority 3 y = true ↔ 2 ≤ weight y := by
    rw [majority_eq_true_iff]
  by_cases hm : majority 3 y = true
  · have hw2 : 2 ≤ weight y := hmaj.1 hm
    have hwR : (3 : ℝ) < 2 * (weight y : ℝ) := by
      exact_mod_cast show 3 < 2 * weight y by omega
    rw [hm, signVal_true, ite_eq_right (not_le.2 (hsum ▸ sub_neg.2 hwR))]
  · have hw1 : weight y < 2 := Nat.lt_of_not_le (mt hmaj.2 hm)
    have hwR : 2 * (weight y : ℝ) ≤ 3 := by
      exact_mod_cast show 2 * weight y ≤ 3 by omega
    have hm' : majority 3 y = false := Bool.eq_false_iff.2 hm
    rw [hm', signVal_false, ite_eq_left (hsum ▸ sub_nonneg.2 hwR)]

private theorem signVal_majority_three_fourier (y : Fin 3 → Bool) :
    signVal (majority 3 y) =
      (1 / 2 : ℝ) * (chi ℝ {0} y + chi ℝ {1} y + chi ℝ {2} y) -
        (1 / 2 : ℝ) * chi ℝ {0, 1, 2} y := by
  rw [← sum_fourierCoeff_mul_chi (fun z => signVal (majority 3 z)) y]
  have hodd : (univ : Finset (Finset (Fin 3))).filter (fun S => Odd #S) =
      {{0}, {1}, {2}, {0, 1, 2}} := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hS
      have hle : #S ≤ 3 := S.card_le_univ.trans_eq (Fintype.card_fin 3)
      rcases (show #S = 1 ∨ #S = 3 by
        rcases hS with ⟨m, hm⟩; omega) with h1 | h3
      · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · right; right; right
        have hU : S = univ := (card_eq_iff_eq_univ (s := S)).1
          (h3.trans (Fintype.card_fin 3).symm)
        rw [hU]
        ext i; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · rw [card_singleton]; exact odd_one
      · rw [card_singleton]; exact odd_one
      · rw [card_singleton]; exact odd_one
      · rw [show ({0, 1, 2} : Finset (Fin 3)) = univ by ext i; fin_cases i <;> simp,
          card_univ, Fintype.card_fin]
        exact ⟨1, rfl⟩
  have hfilt : ∑ S : Finset (Fin 3),
      fourierCoeff (fun z => signVal (majority 3 z)) S * chi ℝ S y =
      ∑ S ∈ (univ : Finset (Finset (Fin 3))).filter (fun S => Odd #S),
        fourierCoeff (fun z => signVal (majority 3 z)) S * chi ℝ S y := by
    refine (sum_subset (filter_subset _ _) fun S _ hS => ?_).symm
    simp only [mem_filter, mem_univ, true_and, Nat.not_odd_iff_even] at hS
    rw [fourierCoeff_signVal_majority_of_even 1 hS, zero_mul]
  rw [hfilt, hodd]
  have hn0 : ({0} : Finset (Fin 3)) ∉ ({{1}, {2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
    simp only [mem_insert, mem_singleton, Finset.ext_iff, not_or]
    exact ⟨fun h => by have := h 1; simp at this,
      fun h => by have := h 2; simp at this,
      fun h => by have := h 1; simp at this⟩
  have hn1 : ({1} : Finset (Fin 3)) ∉ ({{2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
    simp only [mem_insert, mem_singleton, Finset.ext_iff, not_or]
    exact ⟨fun h => by have := h 2; simp at this,
      fun h => by have := h 0; simp at this⟩
  have hn2 :
      ({2} : Finset (Fin 3)) ∉ ({({0, 1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
    simp only [mem_singleton, Finset.ext_iff]
    exact fun h => by have := h 0; simp at this
  rw [sum_insert hn0, sum_insert hn1, sum_insert hn2, sum_singleton]
  have c1 : ∀ i : Fin 3,
      fourierCoeff (fun z => signVal (majority 3 z)) ({i} : Finset (Fin 3)) = 1 / 2 := fun i => by
    rw [fourierCoeff_signVal_majority_of_card_eq 1 0 (card_singleton i)]; norm_num
  have c3 : fourierCoeff (fun z => signVal (majority 3 z)) ({0, 1, 2} : Finset (Fin 3)) =
      -(1 / 2) := by
    rw [fourierCoeff_signVal_majority_of_card_eq 1 1 (by
      rw [show ({0, 1, 2} : Finset (Fin 3)) = univ by ext i; fin_cases i <;> simp,
        card_univ, Fintype.card_fin])]
    norm_num
  rw [c1 0, c1 1, c1 2, c3]; ring

private theorem k33_deg4 :
    k33L ∈ lowDegree ℝ K33Idx 4 ∧ k33U ∈ lowDegree ℝ K33Idx 4 := by
  have hchi1 : ∀ a : K33Idx, chi ℝ {a} ∈ lowDegree ℝ K33Idx 1 := fun a =>
    lowDegree_mono (by simp only [card_singleton, le_rfl]) (chi_mem_lowDegree {a})
  have hchi3 : ∀ a b c : K33Idx, chi ℝ {a, b, c} ∈ lowDegree ℝ K33Idx 3 :=
    fun a b c => lowDegree_mono (by
      calc #{a, b, c} ≤ #{b, c} + 1 := card_insert_le a {b, c}
        _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1) (chi_mem_lowDegree {a, b, c})
  have hsa : k33Sa ∈ lowDegree ℝ K33Idx 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (hchi1 _) (hchi1 _)) (hchi1 _)
  have hsb : k33Sb ∈ lowDegree ℝ K33Idx 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (hchi1 _) (hchi1 _)) (hchi1 _)
  have hsab : (1 / 8 : ℝ) • ((k33Sa - k33S3a) * k33Sb) ∈ lowDegree ℝ K33Idx 4 :=
    Submodule.smul_mem _ _ (lowDegree_mono (by omega) (mul_mem_lowDegree
      (Submodule.sub_mem _ (lowDegree_mono (by omega) hsa) (hchi3 _ _ _)) hsb))
  have hsb3 : (1 / 8 : ℝ) • (k33Sa * k33S3b) ∈ lowDegree ℝ K33Idx 4 :=
    Submodule.smul_mem _ _ (lowDegree_mono (by omega) (mul_mem_lowDegree hsa (hchi3 _ _ _)))
  have hp4 : k33P4 ∈ lowDegree ℝ K33Idx 4 := by
    rw [k33P4]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (const_mem_lowDegree 4 _) hsab) hsb3
  exact ⟨by rw [k33L]; exact Submodule.sub_mem _ hp4 (const_mem_lowDegree 4 _),
    by rw [k33U]; exact Submodule.add_mem _ hp4 (const_mem_lowDegree 4 _)⟩

private theorem k33_eval_eq (x : K33Idx → Bool) :
    normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x =
      (1 / 9 : ℝ) * (k33Sa x * k33Sb x) := by
  rw [signedParityBipartite_normalizedEval (by omega) x, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [k33Sa, k33Sb, Pi.add_apply, chi, prod_singleton]
  norm_num; ring

private theorem k33_sa_eq_sum_signVal (x : K33Idx → Bool) :
    k33Sa x = ∑ a : Fin 3, signVal (x (Sum.inl a)) ∧
    k33Sb x = ∑ b : Fin 3, signVal (x (Sum.inr b)) := by
  constructor
  · simp only [k33Sa, Pi.add_apply, chi, prod_singleton, Fin.sum_univ_three, signVal_eq_neg_one_pow]
  · simp only [k33Sb, Pi.add_apply, chi, prod_singleton, Fin.sum_univ_three, signVal_eq_neg_one_pow]

private theorem k33_bracket (x : K33Idx → Bool) :
    k33L x ≤ (if 0 ≤ k33Sa x * k33Sb x then 1 else 0) ∧
    (if 0 ≤ k33Sa x * k33Sb x then 1 else 0) ≤ k33U x := by
  let yA : Fin 3 → Bool := fun a => x (Sum.inl a)
  let yB : Fin 3 → Bool := fun b => x (Sum.inr b)
  let mA : ℝ := signVal (majority 3 yA)
  let mB : ℝ := signVal (majority 3 yB)
  have hSA : k33Sa x = ∑ a, signVal (yA a) := (k33_sa_eq_sum_signVal x).1
  have hSB : k33Sb x = ∑ b, signVal (yB b) := (k33_sa_eq_sum_signVal x).2
  have hneA : k33Sa x ≠ 0 := hSA ▸ sum_signVal_three_ne_zero yA
  have hneB : k33Sb x ≠ 0 := hSB ▸ sum_signVal_three_ne_zero yB
  have hmA_def : mA = if 0 ≤ k33Sa x then 1 else -1 := by
    dsimp only [mA]; rw [signVal_majority_three_eq_ite, ← hSA]
  have hmB_def : mB = if 0 ≤ k33Sb x then 1 else -1 := by
    dsimp only [mB]; rw [signVal_majority_three_eq_ite, ← hSB]
  have hind : (if 0 ≤ k33Sa x * k33Sb x then (1 : ℝ) else 0) = (1 + mA * mB) / 2 := by
    rw [hmA_def, hmB_def]
    by_cases hA : 0 ≤ k33Sa x <;> by_cases hB : 0 ≤ k33Sb x
    · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left (mul_nonneg hA hB)]; norm_num
    · have hB' : k33Sb x < 0 := lt_of_not_ge hB
      have hA' : 0 < k33Sa x := lt_of_le_of_ne hA hneA.symm
      rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right (not_le.2 (mul_neg_of_pos_of_neg hA' hB'))]
      norm_num
    · have hA' : k33Sa x < 0 := lt_of_not_ge hA
      have hB' : 0 < k33Sb x := lt_of_le_of_ne hB hneB.symm
      rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right (not_le.2 (mul_neg_of_neg_of_pos hA' hB'))]
      norm_num
    · have hA' : k33Sa x < 0 := lt_of_not_ge hA
      have hB' : k33Sb x < 0 := lt_of_not_ge hB
      rw [ite_eq_right hA, ite_eq_right hB, ite_eq_left (mul_pos_of_neg_of_neg hA' hB').le]
      norm_num
  have hS3a : chi ℝ ({0, 1, 2} : Finset (Fin 3)) yA = k33S3a x := by
    simp only [k33S3a, chi, prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      prod_pair (by decide : (1 : Fin 3) ≠ 2),
      prod_insert (by decide : (Sum.inl 0 : K33Idx) ∉ ({Sum.inl 1, Sum.inl 2} : Finset K33Idx)),
      prod_pair (by decide : (Sum.inl 1 : K33Idx) ≠ Sum.inl 2)]
    rfl
  have hS3b : chi ℝ ({0, 1, 2} : Finset (Fin 3)) yB = k33S3b x := by
    simp only [k33S3b, chi, prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      prod_pair (by decide : (1 : Fin 3) ≠ 2),
      prod_insert (by decide : (Sum.inr 0 : K33Idx) ∉ ({Sum.inr 1, Sum.inr 2} : Finset K33Idx)),
      prod_pair (by decide : (Sum.inr 1 : K33Idx) ≠ Sum.inr 2)]
    rfl
  have hmA_f : mA = (1 / 2 : ℝ) * k33Sa x - (1 / 2 : ℝ) * k33S3a x := by
    have hfA := signVal_majority_three_fourier yA
    rw [hS3a] at hfA
    simpa only [k33Sa, Pi.add_apply, chi, prod_singleton] using hfA
  have hmB_f : mB = (1 / 2 : ℝ) * k33Sb x - (1 / 2 : ℝ) * k33S3b x := by
    have hfB := signVal_majority_three_fourier yB
    rw [hS3b] at hfB
    simpa only [k33Sb, Pi.add_apply, chi, prod_singleton] using hfB
  have hsplit : (1 + mA * mB) / 2 = k33P4 x + (1 / 8 : ℝ) * (k33S3a x * k33S3b x) := by
    rw [hmA_f, hmB_f]
    simp only [k33P4, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have habs : |k33S3a x * k33S3b x| = 1 := by
    rw [abs_mul, k33S3a, k33S3b, abs_chi, abs_chi, one_mul]
  rcases abs_le.1 habs.le with ⟨hlo, hhi⟩
  rw [hind, hsplit]
  simp only [k33L, k33U, Pi.sub_apply, Pi.add_apply]
  exact ⟨by linarith, by linarith⟩

private theorem k33_gap : 𝔼 x, (k33U x - k33L x) ≤ 1 / 4 := by
  have hdiff : ∀ x, k33U x - k33L x = (1 / 4 : ℝ) := fun x => by
    simp only [k33U, k33L, Pi.add_apply, Pi.sub_apply]; ring
  simp_rw [hdiff, expect_const univ_nonempty]; exact le_rfl

/-- On signed parity `K_{3,3}`, `1[0 ≤ normalizedEval]` disagrees with both constant `0` and
constant `1` on exact probability `1 / 2`. -/
theorem signedParityK33_const_disagree_half (c : ℝ) (hc : c = 0 ∨ c = 1) :
    𝔼 x, |(if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
      then (1 : ℝ) else 0) - c| = 1 / 2 := by
  let flipR : (K33Idx → Bool) ≃ (K33Idx → Bool) :=
    ⟨fun x v => match v with | Sum.inl a => x (Sum.inl a) | Sum.inr b => !x (Sum.inr b),
     fun x v => match v with | Sum.inl a => x (Sum.inl a) | Sum.inr b => !x (Sum.inr b),
     fun x => funext fun v => by cases v <;> simp only [Bool.not_not],
     fun x => funext fun v => by cases v <;> simp only [Bool.not_not]⟩
  have hneg : ∀ x : K33Idx → Bool, k33Sa (flipR x) = k33Sa x ∧ k33Sb (flipR x) = -k33Sb x := by
    intro x
    have hnot : ∀ b : Bool, (-1 : ℝ) ^ (!b).toNat = -((-1 : ℝ) ^ b.toNat) := by
      intro b; cases b <;> norm_num
    refine ⟨rfl, ?_⟩
    simp only [k33Sb, Pi.add_apply, chi, prod_singleton, flipR, Equiv.coe_fn_mk, hnot]; ring
  have hpair : ∀ x : K33Idx → Bool,
      |(if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
          then (1 : ℝ) else 0) - c| +
      |(if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) (flipR x)
          then (1 : ℝ) else 0) - c| = 1 := fun x => by
    have hne : k33Sa x * k33Sb x ≠ 0 := by
      have h1 : k33Sa x ≠ 0 := (k33_sa_eq_sum_signVal x).1 ▸ sum_signVal_three_ne_zero _
      have h2 : k33Sb x ≠ 0 := (k33_sa_eq_sum_signVal x).2 ▸ sum_signVal_three_ne_zero _
      exact mul_ne_zero h1 h2
    rw [k33_eval_eq x, k33_eval_eq (flipR x), (hneg x).1, (hneg x).2]
    rcases hc with rfl | rfl <;> by_cases hpos : 0 ≤ k33Sa x * k33Sb x
    · have hgt : 0 < k33Sa x * k33Sb x := lt_of_le_of_ne hpos hne.symm
      rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; norm_num
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; norm_num
    · have hgt : 0 < k33Sa x * k33Sb x := lt_of_le_of_ne hpos hne.symm
      rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; norm_num
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; norm_num
  let g : (K33Idx → Bool) → ℝ := fun x =>
    |(if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
      then (1 : ℝ) else 0) - c|
  have hflip_exp : 𝔼 x, g (flipR x) = 𝔼 x, g x := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
    congr 1
    exact Fintype.sum_equiv flipR (fun x => g (flipR x)) g (fun _ => rfl)
  have htwo : 𝔼 x, g x + 𝔼 x, g (flipR x) = 1 := by
    rw [← expect_add_distrib, expect_congr rfl fun x _ => hpair x, expect_const univ_nonempty]
  linarith

/-- Universal `1 / 2` nonnegative-penalty linearization floor on signed parity `K_{3,3}` for EVERY
threshold `θ : ℝ` around its identically zero linear part `fourierLow ... 2`. -/
theorem signedParityK33_linearization_floor_half (θ : ℝ) (L₀ U₀ R : (Fin 3 ⊕ Fin 3 → Bool) → ℝ)
    (hR : ∀ x, 0 ≤ R x)
    (h0 : ∀ x,
      L₀ x ≤ (if θ ≤ fourierLow (signedParityBipartiteFamily 3 (by omega)) (1 / 2) 2 x
        then 1 else 0) ∧
      (if θ ≤ fourierLow (signedParityBipartiteFamily 3 (by omega)) (1 / 2) 2 x
        then 1 else 0) ≤ U₀ x)
    (h1 : ∀ x,
      L₀ x - R x ≤ (if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
        then 1 else 0) ∧
      (if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
        then 1 else 0) ≤ U₀ x + R x) :
    (1 / 2 : ℝ) ≤ 𝔼 x, ((U₀ x + R x) - (L₀ x - R x)) := by
  let f : (Fin 3 ⊕ Fin 3 → Bool) → ℝ := fun x =>
    if θ ≤ fourierLow (signedParityBipartiteFamily 3 (by omega)) (1 / 2) 2 x then 1 else 0
  let c : ℝ := if θ ≤ 0 then 1 else 0
  have hf_eq : ∀ x, f x = c := fun x => by
    dsimp only [f, c]; rw [signedParityBipartite_fourierLow_zero (by omega) x]
  have hfl := nonneg_penalty_linearization_floor f
    (fun x => if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
      then 1 else 0)
    L₀ U₀ R hR h0 h1
  have hdis := signedParityK33_const_disagree_half c
    (by dsimp only [c]; split_ifs <;> simp only [or_true, true_or])
  simpa only [hf_eq, hdis] using hfl

/-- **Certified Bivariate Sub-`n` Witness (Signed Parity `K_{3,3}`, `n = 6`):** genuinely sub-`n`
bivariate degree-4 sandwich `IsGapSandwiched 4 (1 / 4)` for `1[0 ≤ normalizedEval]`, derived via
the exact 3-bit majority Fourier expansion and strictly beating the `1 / 2` nonnegative-penalty
linearization floor. -/
theorem signedParityK33_isGapSandwiched_deg4 :
    IsGapSandwiched 4 (1 / 4) (fun x : Fin 3 ⊕ Fin 3 → Bool =>
      if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
      then 1 else 0) := by
  have hfun : (fun x : Fin 3 ⊕ Fin 3 → Bool =>
      if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
      then (1 : ℝ) else 0) = fun x => if 0 ≤ k33Sa x * k33Sb x then 1 else 0 := by
    funext x
    rw [k33_eval_eq x]
    have hiff : (0 : ℝ) ≤ (1 / 9 : ℝ) * (k33Sa x * k33Sb x) ↔ 0 ≤ k33Sa x * k33Sb x :=
      ⟨fun h => by linarith, fun h => by linarith⟩
    simp only [hiff]
  rw [hfun]
  exact ⟨k33L, k33_deg4.1, k33U, k33_deg4.2, k33_bracket, k33_gap⟩

end Cslib.BitString
