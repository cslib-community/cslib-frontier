/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.ThreeSum.RealToInt.ApproxAdditive
import CslibFrontier.Algorithms.ThreeSum.RealToInt.FrankTardos
import CslibFrontier.Algorithms.ThreeSum.RealToInt.FreimanCompression
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Frank–Tardos Rounding, Approximate Additive Combinatorics, and Freiman Compression

Concrete positive, negative, and boundary witnesses covering:
* kernel-checked `commonDenom`, `scaledNum`, and `dirichletRat` witnesses (via LLL) plus `d = 0`;
* `frankTardos` hyperplane-sign preservation and `hasDistinctThreeSum_iff_hasSolution_frankTardos`
  on YES, NO, and zero real instances, plus repeated-index `frankTardosBounded` and
  `frankTardosThreshold_spec`;
* `IsSpaced` positive/negative witnesses, exact `approxEnergy 0` agreement with
  `Finset.addEnergy`, `approxThreeSumCount_sq_le_energy`, and `exists_popular_unpopular_decomp`;
* `SubsetSumCover.refine`, `poor_mans_freiman_exact` on `{0, 1, 2, 3}`, and `exists_popularIntHash`.
-/

namespace CslibFrontierTests.Algorithms.ThreeSumRealToInt

open Finset
open scoped Pointwise
open Cslib.Algorithms.ThreeSum Cslib.Algorithms.ThreeSum.RealToInt
open Cslib.Query.ThreeSum

/-! ### Section 1: Constructive LLL-backed Dirichlet Approximation -/

/-- Kernel-checked `commonDenom` and `scaledNum` computation on `(1/3, 2/5)`. -/
theorem commonDenom_and_scaledNum_witness :
    let α : Fin 2 → ℚ := ![1 / 3, 2 / 5]
    commonDenom α = 15 ∧ scaledNum α 0 = 5 ∧ scaledNum α 1 = 6 := by
  simp only [commonDenom, scaledNum, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Concrete positive witness for `dirichletRat_spec` on `(1/3, 2/5)` with `Q = 4`. -/
theorem dirichletRat_pos_witness :
    let α : Fin 2 → ℚ := ![1 / 3, 2 / 5]
    let res := dirichletRat α 4
    1 ≤ res.1 ∧ res.1 ≤ 2 ^ (2 ^ 2) * 4 ^ 2 ∧
      |((res.1 : ℚ) * α 0 - res.2 0)| < (1 : ℚ) / 4 ∧
      |((res.1 : ℚ) * α 1 - res.2 1)| < (1 : ℚ) / 4 := by
  intro α res
  obtain ⟨h1, h2, h3⟩ := dirichletRat_spec α (by decide : 1 ≤ 4)
  exact ⟨h1, h2, h3 0, h3 1⟩

/-- Concrete signed witness for `dirichletRat_spec` on `(-3/7, 5/11)` with `Q = 5`. -/
theorem dirichletRat_signed_witness :
    let α : Fin 2 → ℚ := ![-3 / 7, 5 / 11]
    let res := dirichletRat α 5
    1 ≤ res.1 ∧ res.1 ≤ 2 ^ (2 ^ 2) * 5 ^ 2 ∧
      |((res.1 : ℚ) * α 0 - res.2 0)| < (1 : ℚ) / 5 ∧
      |((res.1 : ℚ) * α 1 - res.2 1)| < (1 : ℚ) / 5 := by
  intro α res
  obtain ⟨h1, h2, h3⟩ := dirichletRat_spec α (by decide : 1 ≤ 5)
  exact ⟨h1, h2, h3 0, h3 1⟩

/-- Boundary check: `dirichletRat` on `d = 0` returns denominator `q = 1`. -/
theorem dirichletRat_zero_dim_witness :
    (dirichletRat (Fin.elim0 : Fin 0 → ℚ) 3).1 = 1 := by
  obtain ⟨h1, h2, -⟩ := dirichletRat_spec (Fin.elim0 : Fin 0 → ℚ) (by decide : 1 ≤ 3)
  simp only [Nat.zero_pow (by decide : 0 < 2), pow_zero, mul_one] at h2
  omega

/-! ### Section 2: Frank–Tardos Rounding and 3SUM Bridges -/

/-- Concrete YES instance of Real 3SUM transferred to canonical Integer 3SUM `HasSolution` via
`hasDistinctThreeSum_iff_hasSolution_frankTardos`. -/
theorem frankTardos_threeSum_yes :
    HasSolution (frankTardos (![(1 : ℝ), 2, -3, 10])) := by
  rw [← hasDistinctThreeSum_iff_hasSolution_frankTardos]
  refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
  norm_num

/-- Concrete NO instance of Real 3SUM transferred to `¬HasSolution` via
`hasDistinctThreeSum_iff_hasSolution_frankTardos`. -/
theorem frankTardos_threeSum_no :
    ¬HasSolution (frankTardos (![(1 : ℝ), 2, 4, 8])) := by
  rw [← hasDistinctThreeSum_iff_hasSolution_frankTardos]
  rintro ⟨i, j, k, -, -, -, hsum⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at hsum

/-- Boundary check: rounding the zero vector yields the zero integer vector. -/
theorem frankTardos_zero_vec :
    frankTardos (0 : Fin 3 → ℝ) = 0 := by
  funext i
  have h := frankTardos_zero_iff (0 : Fin 3 → ℝ) (fun j => if j = i then 1 else 0) (fun j => by
    split_ifs <;> norm_num)
  have hL : ∑ j : Fin 3, (0 : Fin 3 → ℝ) j * ((if j = i then (1 : ℤ) else 0 : ℤ) : ℝ) = 0 := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hR : ∑ j : Fin 3, frankTardos (0 : Fin 3 → ℝ) j * (if j = i then (1 : ℤ) else 0) =
      frankTardos (0 : Fin 3 → ℝ) i := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hL, hR] at h
  exact h.mp rfl

/-- Repeated-index Freiman-3 isomorphism witness (`2 + 2 + (-4) = 0` on `![2, -4]`). -/
theorem frankTardosBounded_repeated_yes :
    let α : Fin 2 → ℝ := ![2, -4]
    let v := frankTardosBounded 3 α
    v 0 + v 0 + v 1 = 0 := by
  intro α v
  exact (threeSum_eq_zero_iff_frankTardosBounded α 0 0 1).mp (by norm_num [α])

/-- Threshold-preservation witness: `frankTardosThreshold` distinguishes `|1 + 2 - 3| ≤ 0` from
`|1 + 2| ≤ 5/2` at `Δ = 1/2`. -/
theorem frankTardosThreshold_witness :
    let α : Fin 3 → ℝ := ![1, 2, -3]
    let res := frankTardosThreshold 3 10 α (1 / 2)
    |res.1 0 + res.1 1 + res.1 2| ≤ 0 * res.2 ∧
      ¬(|res.1 0 + res.1 1| ≤ 5 * res.2) := by
  intro α res
  obtain ⟨-, -, -, -, hthresh⟩ :=
    frankTardosThreshold_spec 3 10 (by decide) α (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsum : ∀ (x : Fin 3 → ℤ),
      ∑ i : Fin 3, α i * (x i : ℝ) =
        1 * (x 0 : ℝ) + 2 * (x 1 : ℝ) + (-3) * (x 2 : ℝ) := fun x => by
    simp only [Fin.sum_univ_three, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsumV : ∀ (x : Fin 3 → ℤ),
      ∑ i : Fin 3, res.1 i * x i =
        res.1 0 * x 0 + res.1 1 * x 1 + res.1 2 * x 2 := fun x => by
    simp only [Fin.sum_univ_three]
  constructor
  · have h := hthresh ![1, 1, 1] (fun i => by fin_cases i <;> decide) 0 (by decide) (by decide)
    rw [hsum, hsumV] at h
    have hreal : |(1 : ℝ) * (1 : ℤ) + 2 * (1 : ℤ) + (-3) * (1 : ℤ)| ≤ (0 : ℤ) * (1 / 2 : ℝ) := by
      norm_num
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] using
      h.mp hreal
  · have h := hthresh ![1, 1, 0] (fun i => by fin_cases i <;> decide) 5 (by decide) (by decide)
    rw [hsum, hsumV] at h
    intro hle
    have hreal : |(1 : ℝ) * (1 : ℤ) + 2 * (1 : ℤ) + (-3) * (0 : ℤ)| ≤ (5 : ℤ) * (1 / 2 : ℝ) :=
      h.mpr (by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
          add_zero] using hle)
    norm_num at hreal

/-! ### Section 3: Approximate Spacing, Additive Energy, and Popular Decomposition -/

/-- Positive `IsSpaced` witness: `{0, 2, 4}` is `1`-spaced. -/
theorem isSpaced_positive_witness : IsSpaced 1 ({0, 2, 4} : Finset ℝ) := by
  intro a ha
  have hsub : {b ∈ ({0, 2, 4} : Finset ℝ) | |a - b| ≤ 1} ⊆ {a} := by
    intro b hb
    obtain ⟨hbA, hdist⟩ := Finset.mem_filter.mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hbA ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hbA with rfl | rfl | rfl <;>
      first | rfl | (exfalso; norm_num at hdist)
  exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])

/-- Negative `IsSpaced` witness: `{0, 1}` is not `1`-spaced. -/
theorem isSpaced_negative_witness : ¬IsSpaced 1 ({0, 1} : Finset ℝ) := by
  intro h
  have h01 := h.eq_of_abs_sub_le (a := 0) (b := 1)
    (Finset.mem_insert_self 0 _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
    (by norm_num)
  norm_num at h01

/-- Concrete `approxEnergy 0` check agreeing with Mathlib's `Finset.addEnergy` on `{0, 1}`. -/
theorem approxEnergy_zero_witness :
    approxEnergy 0 ({0, 1} : Finset ℝ) ({0, 1} : Finset ℝ) = 6 := by
  rw [approxEnergy_zero_eq_addEnergy, Finset.addEnergy_eq_card_filter]
  have hne : (0 : ℝ) ≠ 1 := by norm_num
  classical
  let e : Fin 2 ≃ ({0, 1} : Finset ℝ) :=
    { toFun := fun i => if i = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
      invFun := fun x => if x.val = 0 then 0 else 1
      left_inv := fun i => by fin_cases i <;> simp
      right_inv := fun x => by
        rcases Finset.mem_insert.mp x.property with h | h
        · ext; simp [h]
        · have h1 := Finset.mem_singleton.mp h
          ext; simp [h1, hne.symm] }
  have hcard : #{q ∈ (({0, 1} : Finset ℝ) ×ˢ ({0, 1} : Finset ℝ)) ×ˢ
      (({0, 1} : Finset ℝ) ×ˢ ({0, 1} : Finset ℝ)) | q.1.1 + q.1.2 = q.2.1 + q.2.2} =
      #{w ∈ (Finset.univ : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) |
        (w.1.1.val : ℕ) + w.1.2.val = w.2.1.val + w.2.2.val} := by
    refine Finset.card_nbij'
      (fun q => if hq : q ∈ (({0, 1} : Finset ℝ) ×ˢ ({0, 1} : Finset ℝ)) ×ˢ
          (({0, 1} : Finset ℝ) ×ˢ ({0, 1} : Finset ℝ)) then
          let h1 := Finset.mem_product.mp (Finset.mem_product.mp hq).1
          let h2 := Finset.mem_product.mp (Finset.mem_product.mp hq).2
          ((e.symm ⟨q.1.1, h1.1⟩, e.symm ⟨q.1.2, h1.2⟩),
           (e.symm ⟨q.2.1, h2.1⟩, e.symm ⟨q.2.2, h2.2⟩))
        else ((0, 0), (0, 0)))
      (fun w => (((e w.1.1).val, (e w.1.2).val), ((e w.2.1).val, (e w.2.2).val))) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hm, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      simp only [hm, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := Finset.mem_product.mp (Finset.mem_product.mp hm).1
      have h2 := Finset.mem_product.mp (Finset.mem_product.mp hm).2
      have hval : ∀ (x : ℝ) (hx : x ∈ ({0, 1} : Finset ℝ)),
          ((e.symm ⟨x, hx⟩).val : ℝ) = x := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp [e]
        · obtain rfl : x = 1 := Finset.mem_singleton.mp hx'
          simp [e, hne.symm]
      have hR : ((e.symm ⟨q.1.1, h1.1⟩).val : ℝ) + ((e.symm ⟨q.1.2, h1.2⟩).val : ℝ) =
          ((e.symm ⟨q.2.1, h2.1⟩).val : ℝ) + ((e.symm ⟨q.2.2, h2.2⟩).val : ℝ) := by
        rw [hval _ h1.1, hval _ h1.2, hval _ h2.1, hval _ h2.2, heq]
      exact_mod_cast hR
    · intro w hw
      obtain ⟨-, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨(e w.1.1).property, (e w.1.2).property⟩,
         Finset.mem_product.mpr ⟨(e w.2.1).property, (e w.2.2).property⟩⟩, ?_⟩)
      dsimp only
      have hval : ∀ i : Fin 2, (e i).val = (i.val : ℝ) := fun i => by fin_cases i <;> simp [e]
      rw [hval, hval, hval, hval]
      exact_mod_cast heq
    · intro q hq
      have hm := (Finset.mem_filter.mp hq).1
      simp only [hm, ↓reduceDIte, Equiv.apply_symm_apply]
    · intro w _
      have hm : (((e w.1.1).val, (e w.1.2).val), ((e w.2.1).val, (e w.2.2).val)) ∈
          (({0, 1} : Finset ℝ) ×ˢ ({0, 1} : Finset ℝ)) ×ˢ
            (({0, 1} : Finset ℝ) ×ˢ ({0, 1} : Finset ℝ)) :=
        Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨(e w.1.1).property, (e w.1.2).property⟩,
           Finset.mem_product.mpr ⟨(e w.2.1).property, (e w.2.2).property⟩⟩
      simp only [hm, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  rw [hcard]
  decide

/-- Concrete instantiation of `exists_popular_unpopular_decomp` (Lemma 3.5) on `{0, 1, 2}`. -/
theorem popular_decomp_witness :
    ∃ P ⊆ ({0, 1, 2} : Finset ℝ),
      (∀ a ∈ P, 9 ≤ 4 * 2 * approxRepTriple 0 P a) ∧
      2 * approxEnergy 0 ({0, 1, 2} : Finset ℝ) (({0, 1, 2} : Finset ℝ) \ P) < 27 := by
  obtain ⟨P, hPA, hpop, -, hlt⟩ := exists_popular_unpopular_decomp 0 ({0, 1, 2} : Finset ℝ) 2
  have hcard : ({0, 1, 2} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hne : ({0, 1, 2} : Finset ℝ).Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  refine ⟨P, hPA, fun a ha => ?_, ?_⟩
  · have h := hpop a ha; rw [hcard] at h; simpa only [Nat.reducePow] using h
  · have h := hlt hne; rw [hcard] at h; simpa only [Nat.reducePow] using h

/-! ### Section 4: Subset-Sum Refinement, Poor Man's Freiman, and Popular Integer Hashing -/

/-- Exact rank calculation for `SubsetSumCover.refine` on a rank-1 cover with `C = 4`. -/
theorem refine_rank_witness :
    let A : Finset ℝ := {0, 1}
    let cov : SubsetSumCover 1 A :=
      { rank := 1
        basis := ![1]
        coeff := fun a _ => decide (a = 1)
        covers := fun a ha => by
          rcases Finset.mem_insert.mp ha with rfl | ha
          · simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; norm_num
          · rw [Finset.mem_singleton.mp ha]
            simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; norm_num }
    (cov.refine (by norm_num) (by decide : 1 ≤ 4)).rank = 7 := by
  intro A cov
  rw [cov.rank_refine (by norm_num) (by decide : 1 ≤ 4)]
  have hlog : Nat.log 2 4 = 2 := (Nat.log_eq_iff (by decide)).mpr (by decide)
  dsimp only [cov]
  rw [hlog]

/-- Concrete instantiation of `poor_mans_freiman_exact` (Theorem 1.6) on `{0, 1, 2, 3}` with
doubling constant `K = 2` (`|{0..3} + {0..3}| = 7 ≤ 2 * 4`). -/
theorem poor_mans_freiman_exact_ap4 :
    let A : Finset ℝ := {0, 1, 2, 3}
    ∃ cov : SubsetSumCover 0 A, ∀ a ∈ A, cov.eval a = a := by
  intro A
  have hcard : A.card = 4 := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hsub : A + A ⊆ ({0, 1, 2, 3, 4, 5, 6} : Finset ℝ) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> norm_num
  have h7 : ({0, 1, 2, 3, 4, 5, 6} : Finset ℝ).card ≤ 7 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_insert_le _ _).trans (by simp only [Finset.card_singleton, le_refl])
  have hdoub : (A + A).card ≤ 2 * A.card := by
    have := (Finset.card_le_card hsub).trans h7
    omega
  obtain ⟨cov, -⟩ := poor_mans_freiman_exact (K := 2) (by decide) hdoub
  refine ⟨cov, fun a ha => ?_⟩
  have h0 := cov.covers a ha
  change |a - cov.eval a| ≤ 0 at h0
  have heq : a - cov.eval a = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
  linarith

/-- Concrete instantiation of `exists_popularIntHash` (Lemma 3.9) on `{0}` (`Δ = 0, C = t = K = 1`),
confirming both completeness witness existence (`exists_zero_shift`) and soundness. -/
theorem popularIntHash_singleton_witness :
    let A : Finset ℝ := {0}
    ∃ h : PopularIntHash 0 1 A,
      (∃ σ : A → Fin 3,
        (h.base 0 + ((σ ⟨0, Finset.mem_singleton_self 0⟩).val : ℤ)) +
        (h.base 0 + ((σ ⟨0, Finset.mem_singleton_self 0⟩).val : ℤ)) +
        (h.base 0 + ((σ ⟨0, Finset.mem_singleton_self 0⟩).val : ℤ)) = 0) ∧
      ∀ σ : ℝ → Fin 3,
        (h.base 0 + ((σ 0).val : ℤ)) + (h.base 0 + ((σ 0).val : ℤ)) +
          (h.base 0 + ((σ 0).val : ℤ)) = 0 →
        |(0 : ℝ) + 0 + 0| ≤ 0 := by
  intro A
  have hpop : ∀ a ∈ A, A.card ^ 2 ≤ 1 * approxRepTriple (((1 : ℕ) : ℝ) * (0 : ℝ)) A a := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    have hmem : ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈
        {t ∈ A ×ˢ (A ×ˢ A) | |(t.1 + t.2.1 - t.2.2) - (0 : ℝ)| ≤ ((1 : ℕ) : ℝ) * (0 : ℝ)} := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_singleton_self 0⟩⟩, ?_⟩
      norm_num
    have hpos : 1 ≤ approxRepTriple (((1 : ℕ) : ℝ) * (0 : ℝ)) A 0 := Finset.card_pos.mpr ⟨_, hmem⟩
    have h1 : A.card = 1 := Finset.card_singleton 0
    rw [h1]; omega
  obtain ⟨h, -⟩ := exists_popularIntHash (Δ := 0) le_rfl (C := 1) (t := 1) (K := 1)
    le_rfl le_rfl le_rfl (isSpaced_zero A) hpop
  have h0A : (0 : ℝ) ∈ A := Finset.mem_singleton_self 0
  refine ⟨h, h.exists_zero_shift h0A h0A h0A (by norm_num), fun σ hz => ?_⟩
  simpa only [mul_zero] using h.soundness σ 0 h0A 0 h0A 0 h0A hz

/-- Empty-set boundary witness for `poor_mans_freiman_exact` and
`exists_subsetSumCover_of_popular`. -/
theorem empty_set_boundary_witness :
    (∃ cov : SubsetSumCover 0 (∅ : Finset ℝ), cov.rank = 0) ∧
    (∃ cov : SubsetSumCover 1 (∅ : Finset ℝ), cov.rank = 0) :=
  ⟨⟨⟨0, Fin.elim0, fun _ => Fin.elim0, fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩,
   ⟨⟨0, Fin.elim0, fun _ => Fin.elim0, fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩⟩

end CslibFrontierTests.Algorithms.ThreeSumRealToInt
