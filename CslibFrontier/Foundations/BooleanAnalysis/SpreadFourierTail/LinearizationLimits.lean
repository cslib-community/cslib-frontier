/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.SpreadFourierTail.SharpFamilies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Nonnegative-Penalty Linearization Floor and Sub-`n` Bivariate Sandwich Separation

Proves the universal `EP-3` nonnegative-penalty linearization floor and separates Fourier-tail
linearization from genuine sub-`n` `IsGapSandwiched` polynomial degree:

1. **Universal Nonnegative-Penalty Linearization Floor (`nonneg_penalty_linearization_floor`):**
   For any `{0, 1}`-valued functions `f, g : (ι → Bool) → ℝ` and any sandwich `L = L₀ - R`,
   `U = U₀ + R` with `R ≥ 0`, `L₀ ≤ f ≤ U₀`, and `L ≤ g ≤ U`, the expected gap satisfies
   `𝔼 x, |g x - f x| ≤ 𝔼 x, ((U₀ x + R x) - (L₀ x - R x))`.
2. **`M = 16` Disjoint-Petal Matching Floor (`disjointMatching_sixteen_linearization_floor`):**
   Every nonnegative-penalty linearization around `1[fourierLow ≥ 1]` for `disjointPetalFamily 16 2`
   (`n = 32`, `r = 4`) incurs expected gap at least `203307177 / 1073741824`.
3. **Signed Parity `K_{r,r}` Zero-Linear-Part Family (`signedParityBipartiteFamily`):**
   An `r`-support-spread `2`-uniform signed family on `Fin r ⊕ Fin r` (`4 * r^2` clauses of weight
   `± 1 / (4 * r^2)`) whose `q = 1/2` normalized evaluation is
   `(1 / r^2) * (∑ a, (-1)^{x(inl a)}) * (∑ b, (-1)^{x(inr b)})`
   (`signedParityBipartite_normalizedEval`), while both `fourierLow ... 2` and `levelOneWeight`
   vanish identically (`signedParityBipartite_fourierLow_zero`,
   `signedParityBipartite_levelOneWeight_zero`).
4. **`PR-3` Sub-`n` Bivariate Degree-4 Separation on Signed Parity `K_{3,3}` (`n = 6`):**
   Every nonnegative-penalty linearization around `1[θ ≤ fourierLow ... 2]` (for any threshold `θ`)
   incurs expected gap at least `1 / 2` (`signedParityK33_linearization_floor_half`), yet
   `1[0 ≤ normalizedEval (signedParityBipartiteFamily 3 _) (1 / 2)]` admits an explicit genuinely
   sub-`n` bivariate degree-4 sandwich `IsGapSandwiched 4 (1 / 4)` strictly beating `1 / 2`
   (`signedParityK33_isGapSandwiched_deg4`, `signedParityK33_linearization_vs_sandwich_separation`).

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
  `Cslib.BitString.signedParityK33_isGapSandwiched_deg4`,
  `Cslib.BitString.signedParityK33_linearization_vs_sandwich_separation`: `1 / 2` linearization
  floor vs. sub-`n` bivariate degree-4 `IsGapSandwiched 4 (1 / 4)` on signed parity `K_{3,3}`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

noncomputable section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-! ### 1. Universal nonnegative-penalty linearization floor -/

/-- **Universal Nonnegative-Penalty Linearization Floor (`EP-3`):** for any `{0, 1}`-valued `f, g`
and any sandwich `L = L₀ - R`, `U = U₀ + R` with `R ≥ 0`, `L₀ ≤ f ≤ U₀`, and `L ≤ g ≤ U`,
the expected sandwich gap is at least `𝔼 x, |g x - f x|`. -/
theorem nonneg_penalty_linearization_floor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g L₀ U₀ R : (ι → Bool) → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1)
    (hR : ∀ x, 0 ≤ R x)
    (h0 : ∀ x, L₀ x ≤ f x ∧ f x ≤ U₀ x)
    (h1 : ∀ x, L₀ x - R x ≤ g x ∧ g x ≤ U₀ x + R x) :
    𝔼 x, |g x - f x| ≤ 𝔼 x, ((U₀ x + R x) - (L₀ x - R x)) := by
  refine expect_le_expect fun x _ => ?_
  rcases h0 x with ⟨hL0, hU0⟩
  rcases h1 x with ⟨hL1, hU1⟩
  have hRx := hR x
  rcases hf x with hfx | hfx <;> rcases hg x with hgx | hgx <;>
    simp only [hfx, hgx, sub_self, sub_zero, zero_sub, abs_zero, abs_one, abs_neg] <;>
    linarith

/-- Exact `203307177 / 1073741824` nonnegative-penalty linearization floor for the `M = 16`
disjoint `2`-AND matching (`n = 32`, `r = 4`). -/
theorem disjointMatching_sixteen_linearization_floor (L₀ U₀ R : (Fin 16 × Fin 2 → Bool) → ℝ)
    (hR : ∀ x, 0 ≤ R x)
    (h0 : ∀ x,
      let F := disjointPetalFamily 16 2 (by omega) (r := 4) (by norm_num) (by norm_num)
      L₀ x ≤ (if (1 : ℝ) ≤ fourierLow F (1 / 2) 2 x then 1 else 0) ∧
      (if (1 : ℝ) ≤ fourierLow F (1 / 2) 2 x then 1 else 0) ≤ U₀ x)
    (h1 : ∀ x,
      let F := disjointPetalFamily 16 2 (by omega) (r := 4) (by norm_num) (by norm_num)
      L₀ x - R x ≤ (if (1 : ℝ) ≤ normalizedEval F (1 / 2) x then 1 else 0) ∧
      (if (1 : ℝ) ≤ normalizedEval F (1 / 2) x then 1 else 0) ≤ U₀ x + R x) :
    (203307177 / 1073741824 : ℝ) ≤ 𝔼 x, ((U₀ x + R x) - (L₀ x - R x)) := by
  let F := disjointPetalFamily 16 2 (by omega) (r := 4) (by norm_num) (by norm_num)
  have hdis := disjointMatching_disagree_expect (M := 16) (r := 4) (by omega) (by norm_num)
    (by norm_num)
  have hfl := disjointMatching_exact_floors.2.2.2
  have hbound := nonneg_penalty_linearization_floor
    (fun x => if (1 : ℝ) ≤ fourierLow F (1 / 2) 2 x then 1 else 0)
    (fun x => if (1 : ℝ) ≤ normalizedEval F (1 / 2) x then 1 else 0)
    L₀ U₀ R
    (fun x => by split_ifs <;> simp only [or_true, true_or])
    (fun x => by split_ifs <;> simp only [or_true, true_or])
    hR h0 h1
  rw [hdis, hfl] at hbound
  exact hbound

/-! ### 2. Signed parity `K_{r,r}` family with zero linear part (`W_1 = 0`) -/

/-- One of the 4 signed conjunctions representing the signed parity edge `(inl a, inr b)`. -/
@[expose] def signedParityClause (r : ℕ) (s : Fin 4) (a b : Fin r) :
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

/-- Signed parity `K_{r,r}` as an `r`-support-spread `2`-uniform `SpreadFamily` on `Fin r ⊕ Fin r`
with `4 * r^2` clauses of weight `± 1 / (4 * r^2)`. -/
@[expose] def signedParityBipartiteFamily (r : ℕ) (hr : 1 ≤ r) :
    SpreadFamily (Fin r ⊕ Fin r) (4 * (r * r)) 2 r where
  clauses := fun idx =>
    let q := finProdFinEquiv.symm idx
    let p := finProdFinEquiv.symm q.2
    signedParityClause r q.1 p.1 p.2
  width_le := fun idx => by
    dsimp only; rw [signedParityClause_supp]; exact card_le_two
  r_pos := by exact_mod_cast (show 0 < r by omega)
  spread := fun T => by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    let e : Fin (4 * (r * r)) ≃ Fin 4 × (Fin r × Fin r) :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
    have hsum : ∑ i ∈ univ.filter (fun i : Fin (4 * (r * r)) =>
        T ⊆ (signedParityClause r (finProdFinEquiv.symm i).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2).supp),
        |(signedParityClause r (finProdFinEquiv.symm i).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2).coeff| =
        4 * (#(univ.filter fun p : Fin r × Fin r =>
          T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) : ℝ) *
          (1 / (4 * (r : ℝ) * r)) := by
      simp_rw [signedParityClause_supp, abs_signedParityClause_coeff]
      rw [sum_const, nsmul_eq_mul]
      have hcard : #(univ.filter fun i : Fin (4 * (r * r)) =>
          T ⊆ ({Sum.inl (e i).2.1, Sum.inr (e i).2.2} : Finset _)) =
          4 * #(univ.filter fun p : Fin r × Fin r =>
            T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) := by
        have h1 : #(univ.filter fun i : Fin (4 * (r * r)) =>
            T ⊆ ({Sum.inl (e i).2.1, Sum.inr (e i).2.2} : Finset _)) =
            #((univ : Finset (Fin 4)) ×ˢ
              (univ.filter fun p : Fin r × Fin r =>
                T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _))) := by
          refine card_nbij e ?_ (fun _ _ _ _ h => e.injective h) ?_
          · intro i hi
            simp only [mem_coe, mem_filter, mem_univ, true_and, mem_product] at hi ⊢
            exact hi
          · intro q hq
            refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
            simp only [mem_coe, mem_product, mem_univ, true_and, mem_filter,
              e.apply_symm_apply] at hq ⊢
            exact hq
        rw [h1, card_product, card_univ, Fintype.card_fin]
      have hcast : (#(univ.filter fun i : Fin (4 * (r * r)) =>
          T ⊆ ({Sum.inl (e i).2.1, Sum.inr (e i).2.2} : Finset _)) : ℝ) =
          4 * (#(univ.filter fun p : Fin r × Fin r =>
            T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) : ℝ) := by
        exact_mod_cast hcard
      have he2 : ∀ i : Fin (4 * (r * r)),
          (e i).2 = finProdFinEquiv.symm (finProdFinEquiv.symm i).2 := fun _ => rfl
      simpa only [he2] using congrArg (· * (1 / (4 * (r : ℝ) * r))) hcast
    dsimp only; rw [hsum]
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (card_bipartite_filter_le r T)
      (by norm_num : (0 : ℝ) ≤ 4)) (show (0 : ℝ) ≤ 1 / (4 * r * r) by positivity)
    refine hle.trans ?_
    by_cases hT : #T ≤ 2
    · rw [ite_eq_left hT, mul_one, inv_pow]
      have hpow : (r : ℝ) ^ (2 - #T) * (r : ℝ) ^ #T = (r : ℝ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hT]
      field_simp [hr_pos.ne']; rw [hpow]
    · rw [ite_eq_right hT, mul_zero, mul_zero, zero_mul]; positivity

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

/-- The degree-1 Fourier weight `W_1` of signed parity `K_{r,r}` at `q = 1/2` is identically `0`. -/
theorem signedParityBipartite_levelOneWeight_zero {r : ℕ} (hr : 1 ≤ r) :
    levelOneWeight (signedParityBipartiteFamily r hr) = 0 := by
  unfold levelOneWeight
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

private def k33S2a : (K33Idx → Bool) → ℝ :=
  chi ℝ {Sum.inl 0, Sum.inl 1} + chi ℝ {Sum.inl 0, Sum.inl 2} + chi ℝ {Sum.inl 1, Sum.inl 2}

private def k33S2b : (K33Idx → Bool) → ℝ :=
  chi ℝ {Sum.inr 0, Sum.inr 1} + chi ℝ {Sum.inr 0, Sum.inr 2} + chi ℝ {Sum.inr 1, Sum.inr 2}

private def k33S3a : (K33Idx → Bool) → ℝ := chi ℝ {Sum.inl 0, Sum.inl 1, Sum.inl 2}
private def k33S3b : (K33Idx → Bool) → ℝ := chi ℝ {Sum.inr 0, Sum.inr 1, Sum.inr 2}

private def k33L : (K33Idx → Bool) → ℝ :=
  (fun _ => 3 / 8) + (1 / 24 : ℝ) • (k33S2a + k33S2b) + (1 / 9 : ℝ) • (k33Sa * k33Sb) -
    (1 / 72 : ℝ) • (k33S2a * k33S2b) - (1 / 12 : ℝ) • (k33S3a * k33Sb + k33Sa * k33S3b)

private def k33U : (K33Idx → Bool) → ℝ :=
  (fun _ => 5 / 8) - (1 / 24 : ℝ) • (k33S2a + k33S2b) + (1 / 9 : ℝ) • (k33Sa * k33Sb) +
    (1 / 72 : ℝ) • (k33S2a * k33S2b) - (1 / 12 : ℝ) • (k33S3a * k33Sb + k33Sa * k33S3b)

private theorem k33_poly_bracket (a1 a2 a3 b1 b2 b3 : ℝ)
    (ha : (a1 = 3 ∧ a2 = 3 ∧ a3 = 1) ∨ (a1 = 1 ∧ a2 = -1 ∧ a3 = -1) ∨
          (a1 = -1 ∧ a2 = -1 ∧ a3 = 1) ∨ (a1 = -3 ∧ a2 = 3 ∧ a3 = -1))
    (hb : (b1 = 3 ∧ b2 = 3 ∧ b3 = 1) ∨ (b1 = 1 ∧ b2 = -1 ∧ b3 = -1) ∨
          (b1 = -1 ∧ b2 = -1 ∧ b3 = 1) ∨ (b1 = -3 ∧ b2 = 3 ∧ b3 = -1)) :
    3 / 8 + 1 / 24 * (a2 + b2) + 1 / 9 * (a1 * b1) - 1 / 72 * (a2 * b2) -
      1 / 12 * (a3 * b1 + a1 * b3) ≤ (if 0 ≤ a1 * b1 then 1 else 0) ∧
    (if 0 ≤ a1 * b1 then 1 else 0) ≤
      5 / 8 - 1 / 24 * (a2 + b2) + 1 / 9 * (a1 * b1) + 1 / 72 * (a2 * b2) -
      1 / 12 * (a3 * b1 + a1 * b3) := by
  rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  norm_num

private theorem k33_triple_values (b0 b1 b2 : Bool) :
    let z0 : ℝ := (-1) ^ b0.toNat; let z1 : ℝ := (-1) ^ b1.toNat; let z2 : ℝ := (-1) ^ b2.toNat
    (z0 + z1 + z2 = 3 ∧ z0 * z1 + z0 * z2 + z1 * z2 = 3 ∧ z0 * z1 * z2 = 1) ∨
    (z0 + z1 + z2 = 1 ∧ z0 * z1 + z0 * z2 + z1 * z2 = -1 ∧ z0 * z1 * z2 = -1) ∨
    (z0 + z1 + z2 = -1 ∧ z0 * z1 + z0 * z2 + z1 * z2 = -1 ∧ z0 * z1 * z2 = 1) ∨
    (z0 + z1 + z2 = -3 ∧ z0 * z1 + z0 * z2 + z1 * z2 = 3 ∧ z0 * z1 * z2 = -1) := by
  cases b0 <;> cases b1 <;> cases b2 <;> norm_num

private theorem k33_chi_pair {a b : K33Idx} (hab : a ≠ b) (x : K33Idx → Bool) :
    chi ℝ ({a, b} : Finset K33Idx) x = (-1 : ℝ) ^ (x a).toNat * (-1 : ℝ) ^ (x b).toNat := by
  rw [chi, prod_pair hab]

private theorem k33_chi_triple {a b c : K33Idx} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : K33Idx → Bool) :
    chi ℝ ({a, b, c} : Finset K33Idx) x =
      (-1 : ℝ) ^ (x a).toNat * (-1 : ℝ) ^ (x b).toNat * (-1 : ℝ) ^ (x c).toNat := by
  have hmem : a ∉ ({b, c} : Finset K33Idx) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hac⟩
  rw [chi, prod_insert hmem, prod_pair hbc, mul_assoc]

private theorem k33_expect_chi_pair_zero (a b : K33Idx) :
    𝔼 x, chi ℝ ({a, b} : Finset K33Idx) x = 0 := by
  rw [expect_chi, ite_eq_right (insert_nonempty a {b}).ne_empty]

private theorem k33_expect_chi_inl_inr_zero (a b c d : Fin 3) :
    𝔼 x, chi ℝ ({Sum.inl a, Sum.inl b} : Finset K33Idx) x *
      chi ℝ ({Sum.inr c, Sum.inr d} : Finset K33Idx) x = 0 := by
  rw [expect_chi_mul_chi, ite_eq_right]
  intro h
  have hmem : Sum.inl a ∈ ({Sum.inr c, Sum.inr d} : Finset K33Idx) := h ▸ mem_insert_self _ _
  simp only [mem_insert, mem_singleton, reduceCtorEq, or_self] at hmem

private theorem k33_deg4 :
    k33L ∈ lowDegree ℝ K33Idx 4 ∧ k33U ∈ lowDegree ℝ K33Idx 4 := by
  have hchi1 : ∀ a : K33Idx, chi ℝ {a} ∈ lowDegree ℝ K33Idx 1 := fun a =>
    lowDegree_mono (by simp only [card_singleton, le_rfl]) (chi_mem_lowDegree {a})
  have hchi2 : ∀ a b : K33Idx, chi ℝ {a, b} ∈ lowDegree ℝ K33Idx 2 := fun a b =>
    lowDegree_mono card_le_two (chi_mem_lowDegree {a, b})
  have hchi3 : ∀ a b c : K33Idx, chi ℝ {a, b, c} ∈ lowDegree ℝ K33Idx 3 :=
    fun a b c => lowDegree_mono (by
      calc #{a, b, c} ≤ #{b, c} + 1 := card_insert_le a {b, c}
        _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1) (chi_mem_lowDegree {a, b, c})
  have hsa : k33Sa ∈ lowDegree ℝ K33Idx 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (hchi1 _) (hchi1 _)) (hchi1 _)
  have hsb : k33Sb ∈ lowDegree ℝ K33Idx 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (hchi1 _) (hchi1 _)) (hchi1 _)
  have hs2a : k33S2a ∈ lowDegree ℝ K33Idx 2 :=
    Submodule.add_mem _ (Submodule.add_mem _ (hchi2 _ _) (hchi2 _ _)) (hchi2 _ _)
  have hs2b : k33S2b ∈ lowDegree ℝ K33Idx 2 :=
    Submodule.add_mem _ (Submodule.add_mem _ (hchi2 _ _) (hchi2 _ _)) (hchi2 _ _)
  have h2_mem : (1 / 24 : ℝ) • (k33S2a + k33S2b) ∈ lowDegree ℝ K33Idx 4 :=
    Submodule.smul_mem _ _ (lowDegree_mono (by omega) (Submodule.add_mem _ hs2a hs2b))
  have h3_mem : (1 / 9 : ℝ) • (k33Sa * k33Sb) ∈ lowDegree ℝ K33Idx 4 :=
    Submodule.smul_mem _ _ (lowDegree_mono (by omega) (mul_mem_lowDegree hsa hsb))
  have h4_mem : (1 / 72 : ℝ) • (k33S2a * k33S2b) ∈ lowDegree ℝ K33Idx 4 :=
    Submodule.smul_mem _ _ (lowDegree_mono (by omega) (mul_mem_lowDegree hs2a hs2b))
  have h5_mem : (1 / 12 : ℝ) • (k33S3a * k33Sb + k33Sa * k33S3b) ∈ lowDegree ℝ K33Idx 4 :=
    Submodule.smul_mem _ _ (Submodule.add_mem _
      (lowDegree_mono (by omega) (mul_mem_lowDegree (hchi3 _ _ _) hsb))
      (lowDegree_mono (by omega) (mul_mem_lowDegree hsa (hchi3 _ _ _))))
  exact ⟨Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (const_mem_lowDegree 4 _) h2_mem) h3_mem) h4_mem) h5_mem,
    Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.sub_mem _ (const_mem_lowDegree 4 _) h2_mem) h3_mem) h4_mem) h5_mem⟩

private theorem k33_eval_eq (x : K33Idx → Bool) :
    normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x =
      (1 / 9 : ℝ) * (k33Sa x * k33Sb x) := by
  rw [signedParityBipartite_normalizedEval (by omega) x, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [k33Sa, k33Sb, Pi.add_apply, chi, prod_singleton]
  norm_num; ring

private theorem k33_bracket (x : K33Idx → Bool) :
    k33L x ≤ (if 0 ≤ k33Sa x * k33Sb x then 1 else 0) ∧
    (if 0 ≤ k33Sa x * k33Sb x then 1 else 0) ≤ k33U x := by
  have ha := k33_triple_values (x (Sum.inl 0)) (x (Sum.inl 1)) (x (Sum.inl 2))
  have hb := k33_triple_values (x (Sum.inr 0)) (x (Sum.inr 1)) (x (Sum.inr 2))
  have hEqA : k33Sa x = (-1) ^ (x (Sum.inl 0)).toNat + (-1) ^ (x (Sum.inl 1)).toNat +
      (-1) ^ (x (Sum.inl 2)).toNat ∧
      k33S2a x = (-1) ^ (x (Sum.inl 0)).toNat * (-1) ^ (x (Sum.inl 1)).toNat +
        (-1) ^ (x (Sum.inl 0)).toNat * (-1) ^ (x (Sum.inl 2)).toNat +
        (-1) ^ (x (Sum.inl 1)).toNat * (-1) ^ (x (Sum.inl 2)).toNat ∧
      k33S3a x = (-1) ^ (x (Sum.inl 0)).toNat * (-1) ^ (x (Sum.inl 1)).toNat *
        (-1) ^ (x (Sum.inl 2)).toNat :=
    ⟨by simp only [k33Sa, Pi.add_apply, chi, prod_singleton],
     by simp only [k33S2a, Pi.add_apply,
          k33_chi_pair (by decide : (Sum.inl 0 : K33Idx) ≠ Sum.inl 1),
          k33_chi_pair (by decide : (Sum.inl 0 : K33Idx) ≠ Sum.inl 2),
          k33_chi_pair (by decide : (Sum.inl 1 : K33Idx) ≠ Sum.inl 2)],
     k33_chi_triple (by decide) (by decide) (by decide) x⟩
  have hEqB : k33Sb x = (-1) ^ (x (Sum.inr 0)).toNat + (-1) ^ (x (Sum.inr 1)).toNat +
      (-1) ^ (x (Sum.inr 2)).toNat ∧
      k33S2b x = (-1) ^ (x (Sum.inr 0)).toNat * (-1) ^ (x (Sum.inr 1)).toNat +
        (-1) ^ (x (Sum.inr 0)).toNat * (-1) ^ (x (Sum.inr 2)).toNat +
        (-1) ^ (x (Sum.inr 1)).toNat * (-1) ^ (x (Sum.inr 2)).toNat ∧
      k33S3b x = (-1) ^ (x (Sum.inr 0)).toNat * (-1) ^ (x (Sum.inr 1)).toNat *
        (-1) ^ (x (Sum.inr 2)).toNat :=
    ⟨by simp only [k33Sb, Pi.add_apply, chi, prod_singleton],
     by simp only [k33S2b, Pi.add_apply,
          k33_chi_pair (by decide : (Sum.inr 0 : K33Idx) ≠ Sum.inr 1),
          k33_chi_pair (by decide : (Sum.inr 0 : K33Idx) ≠ Sum.inr 2),
          k33_chi_pair (by decide : (Sum.inr 1 : K33Idx) ≠ Sum.inr 2)],
     k33_chi_triple (by decide) (by decide) (by decide) x⟩
  dsimp only at ha hb
  rw [← hEqA.1, ← hEqA.2.1, ← hEqA.2.2] at ha
  rw [← hEqB.1, ← hEqB.2.1, ← hEqB.2.2] at hb
  simpa only [k33L, k33U, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    using k33_poly_bracket (k33Sa x) (k33S2a x) (k33S3a x) (k33Sb x) (k33S2b x) (k33S3b x) ha hb

private theorem k33_gap : 𝔼 x, (k33U x - k33L x) ≤ 1 / 4 := by
  have hdiff : ∀ x, k33U x - k33L x =
      1 / 4 - (1 / 12) * (k33S2a x + k33S2b x) + (1 / 36) * (k33S2a x * k33S2b x) := fun x => by
    simp only [k33U, k33L, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hdiff]
  rw [expect_add_distrib, expect_sub_distrib, expect_const univ_nonempty, ← mul_expect,
    ← mul_expect]
  have hs2a_zero : 𝔼 x, k33S2a x = 0 := by
    simp only [k33S2a, Pi.add_apply, expect_add_distrib, k33_expect_chi_pair_zero]; norm_num
  have hs2b_zero : 𝔼 x, k33S2b x = 0 := by
    simp only [k33S2b, Pi.add_apply, expect_add_distrib, k33_expect_chi_pair_zero]; norm_num
  have hprod_zero : 𝔼 x, k33S2a x * k33S2b x = 0 := by
    have hexp : ∀ x, k33S2a x * k33S2b x =
        chi ℝ ({Sum.inl 0, Sum.inl 1} : Finset K33Idx) x * chi ℝ {Sum.inr 0, Sum.inr 1} x +
        chi ℝ ({Sum.inl 0, Sum.inl 1} : Finset K33Idx) x * chi ℝ {Sum.inr 0, Sum.inr 2} x +
        chi ℝ ({Sum.inl 0, Sum.inl 1} : Finset K33Idx) x * chi ℝ {Sum.inr 1, Sum.inr 2} x +
        chi ℝ ({Sum.inl 0, Sum.inl 2} : Finset K33Idx) x * chi ℝ {Sum.inr 0, Sum.inr 1} x +
        chi ℝ ({Sum.inl 0, Sum.inl 2} : Finset K33Idx) x * chi ℝ {Sum.inr 0, Sum.inr 2} x +
        chi ℝ ({Sum.inl 0, Sum.inl 2} : Finset K33Idx) x * chi ℝ {Sum.inr 1, Sum.inr 2} x +
        chi ℝ ({Sum.inl 1, Sum.inl 2} : Finset K33Idx) x * chi ℝ {Sum.inr 0, Sum.inr 1} x +
        chi ℝ ({Sum.inl 1, Sum.inl 2} : Finset K33Idx) x * chi ℝ {Sum.inr 0, Sum.inr 2} x +
        chi ℝ ({Sum.inl 1, Sum.inl 2} : Finset K33Idx) x * chi ℝ {Sum.inr 1, Sum.inr 2} x := by
      intro x; simp only [k33S2a, k33S2b, Pi.add_apply]; ring
    simp_rw [hexp]
    simp only [expect_add_distrib, k33_expect_chi_inl_inr_zero]
    norm_num
  rw [expect_add_distrib, hs2a_zero, hs2b_zero, hprod_zero]; norm_num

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
      have ha := k33_triple_values (x (Sum.inl 0)) (x (Sum.inl 1)) (x (Sum.inl 2))
      have hb := k33_triple_values (x (Sum.inr 0)) (x (Sum.inr 1)) (x (Sum.inr 2))
      have h1 : k33Sa x ≠ 0 := by
        simp only [k33Sa, Pi.add_apply, chi, prod_singleton]
        rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have h2 : k33Sb x ≠ 0 := by
        simp only [k33Sb, Pi.add_apply, chi, prod_singleton]
        rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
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
    L₀ U₀ R
    (fun x => by dsimp only [f]; split_ifs <;> simp only [or_true, true_or])
    (fun x => by split_ifs <;> simp only [or_true, true_or])
    hR h0 h1
  have hdis := signedParityK33_const_disagree_half c
    (by dsimp only [c]; split_ifs <;> simp only [or_true, true_or])
  simpa only [hf_eq, hdis] using hfl

/-- **`PR-3` Certified Witness (Signed Parity `K_{3,3}`, `n = 6`):** genuinely sub-`n` bivariate
degree-4 sandwich `IsGapSandwiched 4 (1 / 4)` for `1[0 ≤ normalizedEval]`, strictly beating the
`1 / 2` nonnegative-penalty linearization floor. -/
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

/-- Combined `PR-3` linearization-vs-sandwich separation on signed parity `K_{3,3}` (`n = 6`):
`W_1 = 0`, `fourierLow ... 2 = 0`, universal `≥ 1 / 2` linearization floor, and sub-`n`
degree-4 `IsGapSandwiched 4 (1 / 4)` (`1 / 4 < 1 / 2`). -/
theorem signedParityK33_linearization_vs_sandwich_separation :
    levelOneWeight (signedParityBipartiteFamily 3 (by omega)) = 0 ∧
    (∀ x, fourierLow (signedParityBipartiteFamily 3 (by omega)) (1 / 2) 2 x = 0) ∧
    (∀ (θ : ℝ) (L₀ U₀ R : (Fin 3 ⊕ Fin 3 → Bool) → ℝ),
      (∀ x, 0 ≤ R x) →
      (∀ x, L₀ x ≤ (if θ ≤ fourierLow (signedParityBipartiteFamily 3 (by omega)) (1 / 2) 2 x
          then 1 else 0) ∧
        (if θ ≤ fourierLow (signedParityBipartiteFamily 3 (by omega)) (1 / 2) 2 x
          then 1 else 0) ≤ U₀ x) →
      (∀ x, L₀ x - R x ≤
          (if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
            then 1 else 0) ∧
        (if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
          then 1 else 0) ≤ U₀ x + R x) →
      (1 / 2 : ℝ) ≤ 𝔼 x, ((U₀ x + R x) - (L₀ x - R x))) ∧
    IsGapSandwiched 4 (1 / 4) (fun x : Fin 3 ⊕ Fin 3 → Bool =>
      if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
      then 1 else 0) :=
  ⟨signedParityBipartite_levelOneWeight_zero (by omega),
   signedParityBipartite_fourierLow_zero (by omega),
   signedParityK33_linearization_floor_half,
   signedParityK33_isGapSandwiched_deg4⟩

end Cslib.BitString
