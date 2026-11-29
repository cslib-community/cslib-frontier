/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Avoiding Integer Sequences and Division-Free Straight-Line Programs

This module defines a doubly-exponential integer sequence avoiding the zero set of every nonzero
integer polynomial in `k` variables of total degree `≤ D` and coefficients of absolute value
`< 2^L`, constructs a division-free input-free arithmetic straight-line program computing the
sequence in `O(k log D + log L)` operations from constant `1`, and proves quantifier-free
generic-point sign evaluation.

## Main definitions

* `koiranSeq`: doubly-exponential zero-avoiding integer sequence.
* `SLPInstr`, `ArithmeticSLP`: division-free arithmetic straight-line programs from constant `1`.
* `powSLPGadget`, `natSLPGadget`, `koiranSeqSLP`: repeated-squaring SLP constructions.

## Main results

* `le_constr_ts`: every nonzero bounded-degree integer polynomial is nonzero on `koiranSeq`.
* `koiranSeqSLP_eval`, `koiranSeqSLP_length_bound`: exact evaluation and `O(k log D + log L)`
  length bound for `koiranSeqSLP`.
* `pro_con_gen_pt_qf`: quantifier-free generic-point evaluation via `koiranSeq`.
-/

public section

namespace Cslib.Complexity.Algebraic

open Set

/-- Koiran's doubly-exponential sequence, 0-indexed:
`koiranSeq L D 0 = 2^L` and
`koiranSeq L D (j + 1) = 1 + 2^L * (D + 1)^(j + 1) * (koiranSeq L D j)^D`. -/
@[expose] def koiranSeq (L D : ℕ) : ℕ → ℕ
  | 0 => 2 ^ L
  | j + 1 => 1 + 2 ^ L * (D + 1) ^ (j + 1) * (koiranSeq L D j) ^ D

/-- Every entry of `koiranSeq L D` is at least `1`. -/
theorem koiranSeq_pos (L D j : ℕ) : 1 ≤ koiranSeq L D j := by
  cases j with
  | zero => simp [koiranSeq, Nat.one_le_pow]
  | succ j => simp [koiranSeq]

/-- For `1 ≤ D`, `koiranSeq L D` is monotone nondecreasing. -/
theorem koiranSeq_mono {L D : ℕ} (hD : 1 ≤ D) : Monotone (koiranSeq L D) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  dsimp only [koiranSeq]
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  have h2 : 1 ≤ (D + 1) ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
  have h3 : koiranSeq L D j ≤ (koiranSeq L D j) ^ D :=
    Nat.le_self_pow (by omega) _
  calc koiranSeq L D j ≤ (koiranSeq L D j) ^ D := h3
    _ = 1 * 1 * (koiranSeq L D j) ^ D := by ring
    _ ≤ 2 ^ L * (D + 1) ^ (j + 1) * (koiranSeq L D j) ^ D := by gcongr
    _ ≤ 1 + 2 ^ L * (D + 1) ^ (j + 1) * (koiranSeq L D j) ^ D := Nat.le_add_left _ _

/-- Number of monomials in `k` variables of total degree `≤ D` is at most `(D + 1)^k`. -/
private theorem card_support_le_pow {k D : ℕ} (h : MvPolynomial (Fin k) ℤ)
    (hdeg : h.totalDegree ≤ D) :
    h.support.card ≤ (D + 1) ^ k := by
  classical
  have hsub : h.support ⊆
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (D + 1)).image
        (fun f : Fin k → ℕ ↦ Finsupp.equivFunOnFinite.symm f) := by
    intro d hd
    refine Finset.mem_image.2 ⟨fun i ↦ d i, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_
      have h1 : d i ≤ d.sum (fun _ e ↦ e) := by
        by_cases hdi : d i = 0
        · omega
        · exact Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.2 hdi)
      have h2 : d.sum (fun _ e ↦ e) ≤ h.totalDegree := MvPolynomial.le_totalDegree hd
      omega
    · ext i; simp
  calc h.support.card ≤ ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (D + 1)).image _).card :=
        Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (D + 1)).card := Finset.card_image_le
    _ = (D + 1) ^ k := by simp [Fintype.card_piFinset]

/-- Evaluation upper bound for a multivariate integer polynomial at `koiranSeq L D`. -/
private theorem abs_eval_koiranSeq_lt {k L D : ℕ} (hD : 1 ≤ D) (h : MvPolynomial (Fin k) ℤ)
    (hdeg : h.totalDegree ≤ D) (hcoeff : ∀ d, |h.coeff d| < (2 ^ L : ℤ)) :
    |MvPolynomial.eval (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ)) h| <
      (2 ^ L : ℤ) * ((D + 1 : ℤ) ^ k) *
        (if 0 < k then (koiranSeq L D (k - 1) : ℤ) else 1) ^ D := by
  classical
  set α : Fin k → ℤ := fun j ↦ (koiranSeq L D j.val : ℤ)
  set M : ℤ := if 0 < k then (koiranSeq L D (k - 1) : ℤ) else 1
  have hM1 : 1 ≤ M := by
    dsimp only [M]; split_ifs
    · exact_mod_cast koiranSeq_pos L D (k - 1)
    · exact le_rfl
  have h2L_sub : (0 : ℤ) ≤ (2 ^ L : ℤ) - 1 := by
    have : (1 : ℤ) ≤ 2 ^ L := by exact_mod_cast Nat.one_le_pow L 2 (by decide)
    linarith
  have hα_le : ∀ j : Fin k, 0 ≤ α j ∧ α j ≤ M := by
    intro j
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    dsimp only [α, M]
    simp only [hk, ↓reduceIte]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast koiranSeq_mono hD (by omega : j.val ≤ k - 1)⟩
  have hterm : ∀ d ∈ h.support,
      |h.coeff d * ∏ i : Fin k, α i ^ d i| ≤ ((2 ^ L : ℤ) - 1) * M ^ D := by
    intro d hd
    rw [abs_mul]
    have hc : |h.coeff d| ≤ (2 ^ L : ℤ) - 1 := Int.le_sub_one_of_lt (hcoeff d)
    have hprod_le_aux : ∀ s : Finset (Fin k),
        (0 ≤ ∏ i ∈ s, α i ^ d i) ∧ (∏ i ∈ s, α i ^ d i ≤ ∏ i ∈ s, M ^ d i) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact ⟨mul_nonneg (pow_nonneg (hα_le a).1 _) ih.1,
          mul_le_mul (pow_le_pow_left₀ (hα_le a).1 (hα_le a).2 _) ih.2 ih.1
            (pow_nonneg (by linarith) _)⟩
    have hprod_nonneg : 0 ≤ ∏ i : Fin k, α i ^ d i := (hprod_le_aux Finset.univ).1
    have hprod_le : ∏ i : Fin k, α i ^ d i ≤ M ^ D := by
      calc ∏ i : Fin k, α i ^ d i
          ≤ ∏ i : Fin k, M ^ d i := (hprod_le_aux Finset.univ).2
        _ = M ^ (∑ i : Fin k, d i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = M ^ (d.sum fun _ e ↦ e) := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        _ ≤ M ^ D := pow_le_pow_right₀ hM1 (le_trans (MvPolynomial.le_totalDegree hd) hdeg)
    rw [abs_of_nonneg hprod_nonneg]
    exact mul_le_mul hc hprod_le hprod_nonneg h2L_sub
  rw [MvPolynomial.eval_eq']
  calc |∑ d ∈ h.support, h.coeff d * ∏ i : Fin k, α i ^ d i|
      ≤ ∑ d ∈ h.support, |h.coeff d * ∏ i : Fin k, α i ^ d i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ h.support, ((2 ^ L : ℤ) - 1) * M ^ D := Finset.sum_le_sum hterm
    _ = (h.support.card : ℤ) * (((2 ^ L : ℤ) - 1) * M ^ D) := by simp
    _ ≤ ((D + 1 : ℤ) ^ k) * (((2 ^ L : ℤ) - 1) * M ^ D) := by
        have hcard : (h.support.card : ℤ) ≤ (D + 1 : ℤ) ^ k := by
          exact_mod_cast card_support_le_pow h hdeg
        have hpos : 0 ≤ ((2 ^ L : ℤ) - 1) * M ^ D :=
          mul_nonneg h2L_sub (pow_nonneg (by linarith : (0 : ℤ) ≤ M) _)
        exact mul_le_mul_of_nonneg_right hcard hpos
    _ < (2 ^ L : ℤ) * ((D + 1 : ℤ) ^ k) * M ^ D := by
        have hDpos : (0 : ℤ) < (D + 1 : ℤ) ^ k := by positivity
        have hMpos : (0 : ℤ) < M ^ D := pow_pos (by linarith : (0 : ℤ) < M) _
        nlinarith

/-- Cauchy root bound over `ℤ`: if `f ∈ ℤ[X]` is nonzero and `|f_i| ≤ B - 1` for all `i < deg f`,
then `f(B) ≠ 0`. -/
private theorem cauchy_poly_eval_ne_zero (f : Polynomial ℤ) (hf : f ≠ 0) (B : ℤ) (hB : 1 ≤ B)
    (hcoeff : ∀ i < f.natDegree, |f.coeff i| ≤ B - 1) : f.eval B ≠ 0 := by
  have hB0 : (0 : ℤ) ≤ B := by linarith
  have hgeom : ∀ d : ℕ, ∑ i ∈ Finset.range d, (B - 1) * B ^ i = B ^ d - 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have htail : |∑ i ∈ Finset.range f.natDegree, f.coeff i * B ^ i| ≤ B ^ f.natDegree - 1 := by
    calc |∑ i ∈ Finset.range f.natDegree, f.coeff i * B ^ i|
        ≤ ∑ i ∈ Finset.range f.natDegree, |f.coeff i * B ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range f.natDegree, (B - 1) * B ^ i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hB0 _)]
          exact mul_le_mul_of_nonneg_right (hcoeff i (Finset.mem_range.1 hi)) (pow_nonneg hB0 _)
      _ = B ^ f.natDegree - 1 := hgeom f.natDegree
  have hlead_ne : f.coeff f.natDegree ≠ 0 := by
    rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.2 hf
  have hlead_ge : 1 ≤ |f.coeff f.natDegree| := Int.one_le_abs hlead_ne
  have hlead : B ^ f.natDegree ≤ |f.coeff f.natDegree * B ^ f.natDegree| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hB0 _)]
    calc B ^ f.natDegree = 1 * B ^ f.natDegree := (one_mul _).symm
      _ ≤ |f.coeff f.natDegree| * B ^ f.natDegree :=
        mul_le_mul_of_nonneg_right hlead_ge (pow_nonneg hB0 _)
  intro hzero
  have heq : ∑ i ∈ Finset.range f.natDegree, f.coeff i * B ^ i =
      -(f.coeff f.natDegree * B ^ f.natDegree) := eq_neg_of_add_eq_zero_left hzero
  have habs : |∑ i ∈ Finset.range f.natDegree, f.coeff i * B ^ i| =
      |f.coeff f.natDegree * B ^ f.natDegree| := by rw [heq, abs_neg]
  linarith

private theorem coeff_coeff_optionEquivLeft {σ : Type*} (f : MvPolynomial (Option σ) ℤ)
    (r : ℕ) (d : σ →₀ ℕ) :
    ((MvPolynomial.optionEquivLeft ℤ σ f).coeff r).coeff d =
      f.coeff (d.mapDomain Option.some + Finsupp.single none r) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.optionEquivLeft_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with hr
    · subst hr
      rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hmap_some : ∀ (g : σ →₀ ℕ) (y : σ), (g.mapDomain Option.some) (some y) = g y := by
        intro g y
        induction g using Finsupp.induction with
        | zero => simp
        | single_add a b f _ _ ih =>
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply,
            Finsupp.single_apply, Finsupp.single_apply, ih]
          simp [Option.some.injEq]
      have hiff : m.some = d ↔ m = d.mapDomain Option.some + Finsupp.single none (m none) := by
        constructor
        · intro h
          ext x
          cases x with
          | none =>
            have h0 : (d.mapDomain Option.some) none = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]
              rintro ⟨y, hy⟩; exact Option.some_ne_none y hy
            simp [h0]
          | some y =>
            have hy := congrArg (fun g : σ →₀ ℕ ↦ g y) h
            simp only [Finsupp.some_apply] at hy
            simp [hmap_some, hy]
        · intro h
          ext y
          have hy := congrArg (fun g : Option σ →₀ ℕ ↦ g (some y)) h
          simpa [Finsupp.some_apply, hmap_some] using hy
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.1 h1) h2
      · exact absurd (hiff.2 h2) h1
      · rfl
    · rw [MvPolynomial.coeff_monomial]
      have hne : m ≠ d.mapDomain Option.some + Finsupp.single none r := by
        intro h
        have h0 : (d.mapDomain Option.some) none = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨y, hy⟩; exact Option.some_ne_none y hy
        have hnone := congrArg (fun g : Option σ →₀ ℕ ↦ g none) h
        simp only [Finsupp.add_apply, h0, zero_add, Finsupp.single_eq_same] at hnone
        exact hr hnone
      simp only [hne, ↓reduceIte]
      rfl
  | add p q hp hq => simp [map_add, hp, hq]

/-- Koiran's sequence
`(α_1,..., α_k)` avoids the zero set of every nonzero integer polynomial in `k` variables of
total degree at most `D` and coefficients of absolute value less than `2^L`. -/
theorem le_constr_ts {k L D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    {h : MvPolynomial (Fin k) ℤ} (h0 : h ≠ 0) (hdeg : h.totalDegree ≤ D)
    (hcoeff : ∀ d, |h.coeff d| < (2 ^ L : ℤ)) :
    MvPolynomial.eval (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ)) h ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    let eLast : Fin (k + 1) ≃ Option (Fin k) := finSuccEquivLast
    let q : Polynomial (MvPolynomial (Fin k) ℤ) :=
      (MvPolynomial.optionEquivLeft ℤ (Fin k)) (MvPolynomial.rename eLast h)
    have hq0 : q ≠ 0 := by
      intro hq
      apply h0
      have hr : MvPolynomial.rename eLast h = 0 :=
        (MvPolynomial.optionEquivLeft ℤ (Fin k)).map_eq_zero_iff.1 hq
      exact (MvPolynomial.renameEquiv ℤ eLast).map_eq_zero_iff.1 hr
    let evalPrev : MvPolynomial (Fin k) ℤ →+* ℤ :=
      MvPolynomial.eval (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ))
    have hq_coeff : ∀ (r : ℕ) (d : Fin k →₀ ℕ),
        (q.coeff r).coeff d =
          h.coeff (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) r) := by
      intro r d
      dsimp only [q]
      rw [coeff_coeff_optionEquivLeft]
      have hmap : d.mapDomain Option.some + Finsupp.single none r =
          (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) r).mapDomain eLast := by
        rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, Finsupp.mapDomain_single]
        have hcomp : (eLast ∘ Fin.castSucc : Fin k → Option (Fin k)) = Option.some := by
          funext j; simp [eLast]
        have hlast : eLast (Fin.last k) = none := by simp [eLast]
        rw [hcomp, hlast]
      rw [hmap, MvPolynomial.coeff_rename_mapDomain _ eLast.injective]
    have hq_deg : ∀ r, (q.coeff r).totalDegree ≤ D := by
      intro r
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd ↦ ?_
      have hd_ne : h.coeff (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) r) ≠ 0 := by
        rw [← hq_coeff r d]; exact MvPolynomial.mem_support_iff.1 hd
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hd_ne)
      have hsum : d.sum (fun _ e ↦ e) ≤
          (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) r).sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        exact Nat.le_add_right _ _
      exact le_trans hsum (le_trans hle hdeg)
    have hq_cbound : ∀ r d, |(q.coeff r).coeff d| < (2 ^ L : ℤ) := fun r d ↦ by
      rw [hq_coeff]; exact hcoeff _
    have hev : MvPolynomial.eval (fun j : Fin (k + 1) ↦ (koiranSeq L D j.val : ℤ)) h =
        Polynomial.eval (koiranSeq L D k : ℤ) (q.map evalPrev) := by
      have hfun : (fun j : Fin (k + 1) ↦ (koiranSeq L D j.val : ℤ)) =
          (fun x ↦ Option.elim x (koiranSeq L D k : ℤ)
            fun j : Fin k ↦ (koiranSeq L D j.val : ℤ)) ∘ eLast := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [eLast]
        · intro i; simp [eLast]
      rw [hfun, ← MvPolynomial.eval_rename]
      dsimp only [q]
      set g := MvPolynomial.rename eLast h
      induction g using MvPolynomial.induction_on with
      | C a => simp [evalPrev]
      | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
      | mul_X p₁ x hp₁ =>
        cases x with
        | none => simp [map_mul, hp₁, evalPrev]
        | some j => simp [map_mul, hp₁, evalPrev]
    rw [hev]
    have hlead_ne : evalPrev q.leadingCoeff ≠ 0 := by
      have hlc0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq0
      cases k with
      | zero =>
        have hconst : q.leadingCoeff = MvPolynomial.C (q.leadingCoeff.coeff 0) := by
          ext d
          have hd0 : d = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
          subst hd0
          rw [MvPolynomial.coeff_C]; simp
        rw [hconst, MvPolynomial.eval_C]
        intro hcz
        apply hlc0; rw [hconst, hcz, map_zero]
      | succ k' =>
        exact ih (by omega) hlc0 (hq_deg _) (hq_cbound _)
    have hmap_ne : q.map evalPrev ≠ 0 := by
      intro hz
      have hcoef := congrArg (fun f : Polynomial ℤ ↦ f.coeff q.natDegree) hz
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoef
      exact hlead_ne hcoef
    refine cauchy_poly_eval_ne_zero (q.map evalPrev) hmap_ne (koiranSeq L D k : ℤ)
      (by exact_mod_cast koiranSeq_pos L D k) fun i hi ↦ ?_
    rw [Polynomial.coeff_map]
    cases k with
    | zero =>
      have hconst : q.coeff i = MvPolynomial.C ((q.coeff i).coeff 0) := by
        ext d
        have hd0 : d = 0 := Finsupp.ext fun j ↦ Fin.elim0 j
        subst hd0
        rw [MvPolynomial.coeff_C]; simp
      rw [hconst, MvPolynomial.eval_C]
      have hc := hq_cbound i 0
      dsimp only [koiranSeq]
      exact Int.le_sub_one_of_lt hc
    | succ k' =>
      have hlt := abs_eval_koiranSeq_lt hD (q.coeff i) (hq_deg i) (hq_cbound i)
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel] at hlt
      have hseq : (koiranSeq L D (k' + 1) : ℤ) =
          1 + (2 ^ L : ℤ) * ((D + 1 : ℤ) ^ (k' + 1)) * (koiranSeq L D k' : ℤ) ^ D := by
        simp [koiranSeq]
      linarith

/-! ### Division-free arithmetic straight-line programs -/

/-- A single instruction of a division-free, input-free arithmetic straight-line program with `1`
as its only constant. -/
inductive SLPInstr : Type
  /-- Load the constant `1`. -/
  | one
  /-- Sum of two previously computed registers `i` and `j`. -/
  | add (i j : ℕ)
  /-- Difference of two previously computed registers `i` and `j`. -/
  | sub (i j : ℕ)
  /-- Product of two previously computed registers `i` and `j`. -/
  | mul (i j : ℕ)

/-- A division-free arithmetic straight-line program: a list of instructions whose `r`-th output
is stored at register `r`. -/
abbrev ArithmeticSLP := List SLPInstr

/-- Single-step execution extending a register trace by one `SLPInstr`. -/
@[expose] def SLPInstr.step {R : Type*} [Ring R] (acc : List R) (ins : SLPInstr) : List R :=
  let v : R := match ins with
    | .one => 1
    | .add i j => acc.getD i 0 + acc.getD j 0
    | .sub i j => acc.getD i 0 - acc.getD j 0
    | .mul i j => acc.getD i 0 * acc.getD j 0
  acc ++ [v]

/-- Left-to-right register trace of an `ArithmeticSLP` over a ring `R`. -/
@[expose] def ArithmeticSLP.trace {R : Type*} [Ring R] (Γ : ArithmeticSLP) : List R :=
  Γ.foldl SLPInstr.step []

private theorem length_step {R : Type*} [Ring R] (acc : List R) (ins : SLPInstr) :
    (SLPInstr.step acc ins).length = acc.length + 1 := by
  simp [SLPInstr.step]

private theorem getD_step_self {R : Type*} [Ring R] (acc : List R) (ins : SLPInstr) :
    (SLPInstr.step acc ins).getD acc.length 0 =
      match ins with
      | .one => 1
      | .add i j => acc.getD i 0 + acc.getD j 0
      | .sub i j => acc.getD i 0 - acc.getD j 0
      | .mul i j => acc.getD i 0 * acc.getD j 0 := by
  simp [SLPInstr.step, List.getD_eq_getElem?_getD]

private theorem getD_step_add {R : Type*} [Ring R] (acc : List R) (i j : ℕ) :
    (SLPInstr.step acc (.add i j)).getD acc.length 0 = acc.getD i 0 + acc.getD j 0 :=
  getD_step_self acc (.add i j)

private theorem getD_step_sub {R : Type*} [Ring R] (acc : List R) (i j : ℕ) :
    (SLPInstr.step acc (.sub i j)).getD acc.length 0 = acc.getD i 0 - acc.getD j 0 :=
  getD_step_self acc (.sub i j)

private theorem getD_step_mul {R : Type*} [Ring R] (acc : List R) (i j : ℕ) :
    (SLPInstr.step acc (.mul i j)).getD acc.length 0 = acc.getD i 0 * acc.getD j 0 :=
  getD_step_self acc (.mul i j)

private theorem getD_step_of_lt {R : Type*} [Ring R] (acc : List R) (ins : SLPInstr)
    {i : ℕ} (hi : i < acc.length) :
    (SLPInstr.step acc ins).getD i 0 = acc.getD i 0 := by
  simp [SLPInstr.step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem length_foldl_step {R : Type*} [Ring R] (Γ : ArithmeticSLP) (acc : List R) :
    (Γ.foldl SLPInstr.step acc).length = acc.length + Γ.length := by
  induction Γ generalizing acc with
  | nil => simp
  | cons hd tl ih => simp [List.foldl_cons, ih, length_step]; omega

/-- The length of an SLP trace equals the number of instructions. -/
theorem ArithmeticSLP.length_trace {R : Type*} [Ring R] (Γ : ArithmeticSLP) :
    (Γ.trace (R := R)).length = Γ.length := by
  simpa [trace] using length_foldl_step Γ ([] : List R)

private theorem getD_foldl_step_of_lt {R : Type*} [Ring R] (Γ : ArithmeticSLP) (acc : List R)
    {i : ℕ} (hi : i < acc.length) :
    (Γ.foldl SLPInstr.step acc).getD i 0 = acc.getD i 0 := by
  induction Γ generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.foldl_cons, ih (SLPInstr.step acc hd) (by rw [length_step]; omega),
      getD_step_of_lt acc hd hi]

/-- Repeated-squaring SLP gadget computing `x^e` from register `regX` (and `1` in register `reg1`)
starting at offset `base`, returning `(instructions, resultReg)`. -/
@[expose] def powSLPGadget (reg1 regX : ℕ) : ℕ → ℕ → ArithmeticSLP × ℕ
  | 0, _ => ([], reg1)
  | n + 1, base =>
    if (n + 1) % 2 = 0 then
      let half := powSLPGadget reg1 regX ((n + 1) / 2) base
      let out := base + half.1.length
      (half.1 ++ [.mul half.2 half.2], out)
    else
      let half := powSLPGadget reg1 regX ((n + 1) / 2) base
      let sq := base + half.1.length
      let out := sq + 1
      (half.1 ++ [.mul half.2 half.2, .mul sq regX], out)
termination_by n _ => n
decreasing_by all_goals omega

/-- Doubling-and-adding SLP gadget computing the natural number `n` from register `reg1` (holding
`1`) starting at offset `base`, returning `(instructions, resultReg)`. -/
@[expose] def natSLPGadget (reg1 : ℕ) : ℕ → ℕ → ArithmeticSLP × ℕ
  | 0, base => ([.sub reg1 reg1], base)
  | 1, _ => ([], reg1)
  | n + 2, base =>
    let half := natSLPGadget reg1 ((n + 2) / 2) base
    if (n + 2) % 2 = 0 then
      let out := base + half.1.length
      (half.1 ++ [.add half.2 half.2], out)
    else
      let dbl := base + half.1.length
      let out := dbl + 1
      (half.1 ++ [.add half.2 half.2, .add dbl reg1], out)
termination_by n _ => n
decreasing_by omega

/-- Length bound for the repeated-squaring SLP gadget. -/
theorem powSLPGadget_length_le (reg1 regX n base : ℕ) :
    (powSLPGadget reg1 regX n base).1.length ≤ 2 * (Nat.log 2 n + 1) := by
  induction n using Nat.strong_induction_on generalizing base with
  | _ n ih =>
    match n with
    | 0 => simp [powSLPGadget]
    | m + 1 =>
      rw [powSLPGadget]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
      have hih := ih ((m + 1) / 2) hlt base
      by_cases h1 : m + 1 = 1
      · simp [h1, powSLPGadget]
      · have hlog : Nat.log 2 ((m + 1) / 2) + 1 = Nat.log 2 (m + 1) := by
          rw [Nat.log_of_one_lt_of_le (by decide) (by omega : 2 ≤ m + 1)]
        split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

/-- Length bound for the doubling-and-adding natural-number SLP gadget. -/
theorem natSLPGadget_length_le (reg1 n base : ℕ) :
    (natSLPGadget reg1 n base).1.length ≤ 2 * (Nat.log 2 n + 1) := by
  induction n using Nat.strong_induction_on generalizing base with
  | _ n ih =>
    match n with
    | 0 => simp [natSLPGadget]
    | 1 => simp [natSLPGadget]
    | m + 2 =>
      rw [natSLPGadget]
      have hlt : (m + 2) / 2 < m + 2 := Nat.div_lt_self (by omega) (by decide)
      have hih := ih ((m + 2) / 2) hlt base
      have hlog : Nat.log 2 ((m + 2) / 2) + 1 = Nat.log 2 (m + 2) := by
        rw [Nat.log_of_one_lt_of_le (by decide) (by omega : 2 ≤ m + 2)]
      split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem powSLPGadget_eval {R : Type*} [CommRing R] (reg1 regX n : ℕ) (acc : List R)
    (h1lt : reg1 < acc.length) (hXlt : regX < acc.length)
    (h1 : acc.getD reg1 0 = 1) :
    let g := powSLPGadget reg1 regX n acc.length
    g.2 < (g.1.foldl SLPInstr.step acc).length ∧
    (g.1.foldl SLPInstr.step acc).getD g.2 0 = (acc.getD regX 0) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [powSLPGadget, List.foldl_nil, pow_zero]
      exact ⟨h1lt, h1⟩
    | m + 1 =>
      rw [powSLPGadget]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨hreg_lt, hreg_val⟩ := ih ((m + 1) / 2) hlt
      set half := powSLPGadget reg1 regX ((m + 1) / 2) acc.length
      set acc1 := half.1.foldl SLPInstr.step acc
      have hlen1 : acc1.length = acc.length + half.1.length := length_foldl_step half.1 acc
      have hX1 : acc1.getD regX 0 = acc.getD regX 0 := getD_foldl_step_of_lt half.1 acc hXlt
      split_ifs with hev
      · dsimp only
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨by rw [length_step, hlen1]; omega, ?_⟩
        rw [← hlen1, getD_step_mul, hreg_val, ← pow_add,
          show (m + 1) / 2 + (m + 1) / 2 = m + 1 by omega]
      · dsimp only
        rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
        set acc2 := SLPInstr.step acc1 (.mul half.2 half.2)
        have hlen2 : acc2.length = acc.length + half.1.length + 1 := by
          rw [length_step, hlen1]
        have hsq : acc2.getD (acc.length + half.1.length) 0 =
            (acc.getD regX 0) ^ (2 * ((m + 1) / 2)) := by
          rw [← hlen1]
          dsimp only [acc2]
          rw [getD_step_mul, hreg_val, ← pow_add, two_mul]
        have hX2 : acc2.getD regX 0 = acc.getD regX 0 :=
          (getD_step_of_lt acc1 (.mul half.2 half.2) (by omega)).trans hX1
        refine ⟨by rw [length_step, hlen2]; omega, ?_⟩
        rw [← hlen2, getD_step_mul, hsq, hX2, ← pow_succ,
          show 2 * ((m + 1) / 2) + 1 = m + 1 by omega]

private theorem natSLPGadget_eval {R : Type*} [Ring R] (reg1 n : ℕ) (acc : List R)
    (h1lt : reg1 < acc.length) (h1 : acc.getD reg1 0 = 1) :
    let g := natSLPGadget reg1 n acc.length
    g.2 < (g.1.foldl SLPInstr.step acc).length ∧
    (g.1.foldl SLPInstr.step acc).getD g.2 0 = (n : R) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [natSLPGadget, List.foldl_cons, List.foldl_nil, Nat.cast_zero]
      refine ⟨by rw [length_step]; omega, ?_⟩
      rw [getD_step_sub, sub_self]
    | 1 =>
      simp only [natSLPGadget, List.foldl_nil, Nat.cast_one]
      exact ⟨h1lt, h1⟩
    | m + 2 =>
      rw [natSLPGadget]
      have hlt : (m + 2) / 2 < m + 2 := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨hreg_lt, hreg_val⟩ := ih ((m + 2) / 2) hlt
      set half := natSLPGadget reg1 ((m + 2) / 2) acc.length
      set acc1 := half.1.foldl SLPInstr.step acc
      have hlen1 : acc1.length = acc.length + half.1.length := length_foldl_step half.1 acc
      have h1' : acc1.getD reg1 0 = 1 := (getD_foldl_step_of_lt half.1 acc h1lt).trans h1
      split_ifs with hev
      · dsimp only
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨by rw [length_step, hlen1]; omega, ?_⟩
        rw [← hlen1, getD_step_add, hreg_val, ← Nat.cast_add,
          show (m + 2) / 2 + (m + 2) / 2 = m + 2 by omega]
      · dsimp only
        rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
        set acc2 := SLPInstr.step acc1 (.add half.2 half.2)
        have hlen2 : acc2.length = acc.length + half.1.length + 1 := by
          rw [length_step, hlen1]
        have hdbl : acc2.getD (acc.length + half.1.length) 0 =
            ((2 * ((m + 2) / 2) : ℕ) : R) := by
          rw [← hlen1]
          dsimp only [acc2]
          rw [getD_step_add, hreg_val, ← Nat.cast_add, two_mul]
        have h1'' : acc2.getD reg1 0 = 1 :=
          (getD_step_of_lt acc1 (.add half.2 half.2) (by omega)).trans h1'
        refine ⟨by rw [length_step, hlen2]; omega, ?_⟩
        rw [← hlen2, getD_step_add, hdbl, h1'', ← Nat.cast_one, ← Nat.cast_add,
          show 2 * ((m + 2) / 2) + 1 = m + 2 by omega]

/-- Iterative helper building the division-free SLP for `koiranSeq L D 0.. j`, given registers
`reg1` (`1`), `regTwoL` (`2^L`), `regD1` (`D + 1`), current power `regDPow` (`(D + 1)^j`), and
current value `regCur` (`koiranSeq L D j`). Returns `(program, list of output registers)`. -/
@[expose] def koiranSeqSLPAux (D reg1 regTwoL regD1 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ArithmeticSLP × List ℕ
  | 0, _, _, regCur => ([], [regCur])
  | steps + 1, base, regDPow, regCur =>
    let rNewPow := base
    let gPow := powSLPGadget reg1 regCur D (base + 1)
    let rProd1 := base + 1 + gPow.1.length
    let rProd2 := rProd1 + 1
    let rNext := rProd2 + 1
    let stepProg : ArithmeticSLP :=
      [.mul regDPow regD1] ++ gPow.1 ++
        [.mul regTwoL rNewPow, .mul rProd1 gPow.2, .add reg1 rProd2]
    let rest := koiranSeqSLPAux D reg1 regTwoL regD1 steps (base + stepProg.length) rNewPow rNext
    (stepProg ++ rest.1, regCur :: rest.2)

/-- Division-free, input-free arithmetic straight-line program with `1` as its only constant
computing `koiranSeq L D 0,..., koiranSeq L D (k - 1)` in `O(k log D + log L)` operations. Returns
`(program, outputRegisters)`. -/
@[expose] def koiranSeqSLP (k L D : ℕ) : ArithmeticSLP × List ℕ :=
  match k with
  | 0 => ([], [])
  | m + 1 =>
    let p0 : ArithmeticSLP := [.one, .add 0 0]
    let g2L := powSLPGadget 0 1 L 2
    let b1 := 2 + g2L.1.length
    let gD1 := natSLPGadget 0 (D + 1) b1
    let b2 := b1 + gD1.1.length
    let aux := koiranSeqSLPAux D 0 g2L.2 gD1.2 m b2 0 g2L.2
    (p0 ++ g2L.1 ++ gD1.1 ++ aux.1, aux.2)

private theorem koiranSeqSLPAux_out_length (D reg1 regTwoL regD1 steps base regDPow regCur : ℕ) :
    (koiranSeqSLPAux D reg1 regTwoL regD1 steps base regDPow regCur).2.length = steps + 1 := by
  induction steps generalizing base regDPow regCur with
  | zero => rfl
  | succ s ih =>
    simp only [koiranSeqSLPAux, List.length_cons]
    rw [ih]

/-- The output register list of `koiranSeqSLP k L D` has length `k`. -/
theorem koiranSeqSLP_out_length (k L D : ℕ) :
    (koiranSeqSLP k L D).2.length = k := by
  cases k with
  | zero => rfl
  | succ m => exact koiranSeqSLPAux_out_length D 0 _ _ m _ 0 _

private theorem koiranSeqSLPAux_length_le (D reg1 regTwoL regD1 steps base regDPow regCur : ℕ) :
    (koiranSeqSLPAux D reg1 regTwoL regD1 steps base regDPow regCur).1.length ≤
      steps * (2 * (Nat.log 2 D + 1) + 4) := by
  induction steps generalizing base regDPow regCur with
  | zero => simp [koiranSeqSLPAux]
  | succ s ih =>
    simp only [koiranSeqSLPAux, List.length_append, List.length_cons, List.length_nil]
    set gPow := powSLPGadget reg1 regCur D (base + 1)
    have h1 := powSLPGadget_length_le reg1 regCur D (base + 1)
    have h2 := ih (base + (0 + 1 + gPow.1.length + (0 + 1 + 1 + 1))) base
      (base + 1 + gPow.1.length + 1 + 1)
    nlinarith

/-- **SLP length bound**: `koiranSeqSLP k L D` has length
`O(k log D + log L)`. -/
theorem koiranSeqSLP_length_bound (k L D : ℕ) :
    (koiranSeqSLP k L D).1.length ≤
      2 + 2 * (Nat.log 2 L + 1) + 2 * (Nat.log 2 (D + 1) + 1) +
        k * (2 * (Nat.log 2 D + 1) + 4) := by
  cases k with
  | zero => simp [koiranSeqSLP]
  | succ m =>
    simp only [koiranSeqSLP, List.length_append, List.length_cons, List.length_nil]
    set g2L := powSLPGadget 0 1 L 2
    set gD1 := natSLPGadget 0 (D + 1) (2 + g2L.1.length)
    have h1 := powSLPGadget_length_le 0 1 L 2
    have h2 := natSLPGadget_length_le 0 (D + 1) (2 + g2L.1.length)
    have h3 := koiranSeqSLPAux_length_le D 0 g2L.2 gD1.2 m
      (2 + g2L.1.length + gD1.1.length) 0 g2L.2
    nlinarith

private theorem koiranSeqSLPAux_eval {R : Type*} [CommRing R] (L D : ℕ)
    (reg1 regTwoL regD1 : ℕ) (steps j : ℕ) (acc : List R) (regDPow regCur : ℕ)
    (h1lt : reg1 < acc.length) (h2lt : regTwoL < acc.length) (hDlt : regD1 < acc.length)
    (hPlt : regDPow < acc.length) (hClt : regCur < acc.length)
    (h1 : acc.getD reg1 0 = 1) (h2 : acc.getD regTwoL 0 = (2 ^ L : R))
    (hD : acc.getD regD1 0 = ((D + 1 : ℕ) : R))
    (hP : acc.getD regDPow 0 = ((D + 1 : ℕ) : R) ^ j)
    (hC : acc.getD regCur 0 = (koiranSeq L D j : R)) :
    let res := koiranSeqSLPAux D reg1 regTwoL regD1 steps acc.length regDPow regCur
    ∀ (t : ℕ) (ht : t < steps + 1),
      (res.1.foldl SLPInstr.step acc).getD
        (res.2[t]'(by rw [koiranSeqSLPAux_out_length]; exact ht)) 0 =
        (koiranSeq L D (j + t) : R) := by
  induction steps generalizing j acc regDPow regCur with
  | zero =>
    dsimp only [koiranSeqSLPAux]
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simpa using hC
  | succ s ih =>
    dsimp only [koiranSeqSLPAux]
    set acc1 := SLPInstr.step acc (.mul regDPow regD1)
    have hlen1 : acc1.length = acc.length + 1 := length_step acc _
    have hnewP1 : acc1.getD acc.length 0 = ((D + 1 : ℕ) : R) ^ (j + 1) := by
      dsimp only [acc1]
      rw [getD_step_mul, hP, hD, pow_succ]
    have h1_1 : acc1.getD reg1 0 = 1 := (getD_step_of_lt acc _ h1lt).trans h1
    have h2_1 : acc1.getD regTwoL 0 = (2 ^ L : R) := (getD_step_of_lt acc _ h2lt).trans h2
    have hD_1 : acc1.getD regD1 0 = ((D + 1 : ℕ) : R) := (getD_step_of_lt acc _ hDlt).trans hD
    have hC_1 : acc1.getD regCur 0 = (koiranSeq L D j : R) :=
      (getD_step_of_lt acc _ hClt).trans hC
    set gPow := powSLPGadget reg1 regCur D acc1.length
    have hgPow_eq : powSLPGadget reg1 regCur D (acc.length + 1) = gPow := by rw [← hlen1]
    obtain ⟨hPow_lt, hPow_val⟩ := powSLPGadget_eval reg1 regCur D acc1
      (by omega) (by omega) h1_1
    set acc2 := gPow.1.foldl SLPInstr.step acc1
    have hlen2 : acc2.length = acc.length + 1 + gPow.1.length := by
      rw [length_foldl_step, hlen1]
    have h1_2 : acc2.getD reg1 0 = 1 :=
      (getD_foldl_step_of_lt gPow.1 acc1 (by omega)).trans h1_1
    have h2_2 : acc2.getD regTwoL 0 = (2 ^ L : R) :=
      (getD_foldl_step_of_lt gPow.1 acc1 (by omega)).trans h2_1
    have hD_2 : acc2.getD regD1 0 = ((D + 1 : ℕ) : R) :=
      (getD_foldl_step_of_lt gPow.1 acc1 (by omega)).trans hD_1
    have hnewP2 : acc2.getD acc.length 0 = ((D + 1 : ℕ) : R) ^ (j + 1) :=
      (getD_foldl_step_of_lt gPow.1 acc1 (by omega)).trans hnewP1
    have hPow_val' : acc2.getD gPow.2 0 = (koiranSeq L D j : R) ^ D := by
      rw [hC_1] at hPow_val; exact hPow_val
    set acc3 := SLPInstr.step acc2 (.mul regTwoL acc.length)
    set acc4 := SLPInstr.step acc3 (.mul (acc.length + 1 + gPow.1.length) gPow.2)
    set acc5 := SLPInstr.step acc4 (.add reg1 (acc.length + 1 + gPow.1.length + 1))
    have hlen3 : acc3.length = acc.length + 1 + gPow.1.length + 1 := by
      rw [length_step, hlen2]
    have hlen4 : acc4.length = acc.length + 1 + gPow.1.length + 2 := by
      rw [length_step, hlen3]
    have hlen5 : acc5.length = acc.length + 1 + gPow.1.length + 3 := by
      rw [length_step, hlen4]
    have hprod1 : acc3.getD (acc.length + 1 + gPow.1.length) 0 =
        (2 ^ L : R) * ((D + 1 : ℕ) : R) ^ (j + 1) := by
      rw [← hlen2]; dsimp only [acc3]; rw [getD_step_mul, h2_2, hnewP2]
    have hPow_3 : acc3.getD gPow.2 0 = (koiranSeq L D j : R) ^ D :=
      (getD_step_of_lt acc2 _ hPow_lt).trans hPow_val'
    have hprod2 : acc4.getD (acc.length + 1 + gPow.1.length + 1) 0 =
        (2 ^ L : R) * ((D + 1 : ℕ) : R) ^ (j + 1) * (koiranSeq L D j : R) ^ D := by
      rw [← hlen3]; dsimp only [acc4]; rw [getD_step_mul, hprod1, hPow_3]
    have h1_4 : acc4.getD reg1 0 = 1 :=
      (getD_step_of_lt acc3 _ (by omega)).trans ((getD_step_of_lt acc2 _ (by omega)).trans h1_2)
    have hnext5 : acc5.getD (acc.length + 1 + gPow.1.length + 2) 0 =
        (koiranSeq L D (j + 1) : R) := by
      rw [← hlen4]; dsimp only [acc5]; rw [getD_step_add, h1_4, hprod2]; simp [koiranSeq]
    set stepProg : ArithmeticSLP :=
      [SLPInstr.mul regDPow regD1] ++ gPow.1 ++
        [SLPInstr.mul regTwoL acc.length,
         SLPInstr.mul (acc.length + 1 + gPow.1.length) gPow.2,
         SLPInstr.add reg1 (acc.length + 1 + gPow.1.length + 1)]
    have htail_step : stepProg.foldl SLPInstr.step acc = acc5 := by
      simp only [stepProg, List.foldl_append, List.foldl_cons, List.foldl_nil,
        acc1, acc2, acc3, acc4, acc5]
    have hstep_len : acc.length + stepProg.length = acc5.length := by
      simp only [stepProg, List.length_append, List.length_cons, List.length_nil]
      omega
    have h1_5 : acc5.getD reg1 0 = 1 := by
      rw [← htail_step]; exact (getD_foldl_step_of_lt stepProg acc h1lt).trans h1
    have h2_5 : acc5.getD regTwoL 0 = (2 ^ L : R) := by
      rw [← htail_step]; exact (getD_foldl_step_of_lt stepProg acc h2lt).trans h2
    have hD_5 : acc5.getD regD1 0 = ((D + 1 : ℕ) : R) := by
      rw [← htail_step]; exact (getD_foldl_step_of_lt stepProg acc hDlt).trans hD
    have hnewP5 : acc5.getD acc.length 0 = ((D + 1 : ℕ) : R) ^ (j + 1) :=
      (getD_step_of_lt acc4 _ (by omega)).trans
        ((getD_step_of_lt acc3 _ (by omega)).trans
          ((getD_step_of_lt acc2 _ (by omega)).trans hnewP2))
    have hrest_eval := ih (j + 1) acc5 acc.length
      (acc.length + 1 + gPow.1.length + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      h1_5 h2_5 hD_5 hnewP5 hnext5
    intro t ht
    simp only [hgPow_eq]
    have haux_eq :
        koiranSeqSLPAux D reg1 regTwoL regD1 s
          (acc.length + stepProg.length) acc.length (acc.length + 1 + gPow.1.length + 1 + 1) =
        koiranSeqSLPAux D reg1 regTwoL regD1 s
          acc5.length acc.length (acc.length + 1 + gPow.1.length + 2) := by
      rw [hstep_len]
    change ((stepProg ++ (koiranSeqSLPAux D reg1 regTwoL regD1 s
        (acc.length + stepProg.length) acc.length (acc.length + 1 + gPow.1.length + 1 + 1)).1).foldl
        SLPInstr.step acc).getD
      ((regCur :: (koiranSeqSLPAux D reg1 regTwoL regD1 s
        (acc.length + stepProg.length) acc.length
          (acc.length + 1 + gPow.1.length + 1 + 1)).2)[t]'(by
            simp [koiranSeqSLPAux_out_length]; omega)) 0 = (koiranSeq L D (j + t) : R)
    simp only [haux_eq, List.foldl_append, htail_step]
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      have hC_5 : acc5.getD regCur 0 = (koiranSeq L D j : R) := by
        rw [← htail_step]; exact (getD_foldl_step_of_lt stepProg acc hClt).trans hC
      exact (getD_foldl_step_of_lt _ acc5 (by omega)).trans hC_5
    | succ t' =>
      simp only [List.getElem_cons_succ]
      simpa [Nat.add_assoc, Nat.add_comm 1 t'] using hrest_eval t' (by omega)

/-- **Correctness of `koiranSeqSLP`**: over any commutative ring `R`, the `j`-th output register of
`koiranSeqSLP k L D` evaluates to `(koiranSeq L D j: R)`. -/
theorem koiranSeqSLP_eval {R : Type*} [CommRing R] (k L D : ℕ) :
    let res := koiranSeqSLP k L D
    ∀ (j : ℕ) (hj : j < k),
      (res.1.trace (R := R)).getD
        (res.2[j]'(by rw [koiranSeqSLP_out_length]; exact hj)) 0 =
        (koiranSeq L D j : R) := by
  cases k with
  | zero => intro j hj; omega
  | succ m =>
    dsimp only [koiranSeqSLP, ArithmeticSLP.trace]
    set acc0 : List R := ([SLPInstr.one, SLPInstr.add 0 0] : ArithmeticSLP).foldl SLPInstr.step []
    have hacc0 : acc0 = [1, 2] := by
      simp [acc0, SLPInstr.step, one_add_one_eq_two]
    have hlen0 : acc0.length = 2 := by rw [hacc0]; rfl
    have h0_val : acc0.getD 0 0 = 1 := by rw [hacc0]; rfl
    have h1_val : acc0.getD 1 0 = 2 := by rw [hacc0]; rfl
    set g2L := powSLPGadget 0 1 L 2
    have hg2L_eq : powSLPGadget 0 1 L acc0.length = g2L := by rw [hlen0]
    obtain ⟨h2L_lt, h2L_val⟩ := powSLPGadget_eval 0 1 L acc0 (by omega) (by omega) h0_val
    rw [hg2L_eq] at h2L_lt h2L_val
    set acc1 := g2L.1.foldl SLPInstr.step acc0
    have hlen1 : acc1.length = 2 + g2L.1.length := by rw [length_foldl_step, hlen0]
    have h0_1 : acc1.getD 0 0 = 1 := (getD_foldl_step_of_lt g2L.1 acc0 (by omega)).trans h0_val
    set gD1 := natSLPGadget 0 (D + 1) (2 + g2L.1.length)
    have hgD1_eq : natSLPGadget 0 (D + 1) acc1.length = gD1 := by rw [hlen1]
    obtain ⟨hD1_lt, hD1_val⟩ := natSLPGadget_eval 0 (D + 1) acc1 (by omega) h0_1
    rw [hgD1_eq] at hD1_lt hD1_val
    set acc2 := gD1.1.foldl SLPInstr.step acc1
    have hlen2 : acc2.length = 2 + g2L.1.length + gD1.1.length := by
      rw [length_foldl_step, hlen1]
    have h0_2 : acc2.getD 0 0 = 1 := (getD_foldl_step_of_lt gD1.1 acc1 (by omega)).trans h0_1
    have h2L_2 : acc2.getD g2L.2 0 = (2 ^ L : R) := by
      have h := (getD_foldl_step_of_lt gD1.1 acc1 h2L_lt).trans h2L_val
      rw [h1_val] at h
      exact h
    have heval_aux := koiranSeqSLPAux_eval L D 0 g2L.2 gD1.2 m 0 acc2 0 g2L.2
      (by omega) (by omega) (by omega) (by omega) (by omega)
      h0_2 h2L_2 hD1_val (by simpa [pow_zero] using h0_2) (by simpa [koiranSeq] using h2L_2)
    intro j hj
    change (((([SLPInstr.one, SLPInstr.add 0 0] : ArithmeticSLP) ++ g2L.1 ++ gD1.1 ++
      (koiranSeqSLPAux D 0 g2L.2 gD1.2 m (2 + g2L.1.length + gD1.1.length) 0 g2L.2).1).foldl
      SLPInstr.step []).getD
      ((koiranSeqSLPAux D 0 g2L.2 gD1.2 m (2 + g2L.1.length + gD1.1.length) 0 g2L.2).2[j]'(by
        rw [koiranSeqSLPAux_out_length]; exact hj)) 0) = (koiranSeq L D j : R)
    have haux_eq :
        koiranSeqSLPAux D 0 g2L.2 gD1.2 m (2 + g2L.1.length + gD1.1.length) 0 g2L.2 =
        koiranSeqSLPAux D 0 g2L.2 gD1.2 m acc2.length 0 g2L.2 := by rw [hlen2]
    simp only [haux_eq, List.foldl_append]
    simpa [acc0, acc1, acc2] using heval_aux j hj

private theorem continuous_eval_mvPolynomial_slp {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Continuous (fun x : Fin k → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have heq : (fun x : Fin k → ℝ ↦ MvPolynomial.eval x (p + q)) =
        fun x ↦ MvPolynomial.eval x p + MvPolynomial.eval x q := by
      funext x; simp
    rw [heq]
    exact continuous_add.comp (hp.prodMk hq)
  | mul_X p i hp =>
    have heq : (fun x : Fin k → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x p * x i := by
      funext x; simp
    rw [heq]
    exact continuous_mul.comp (hp.prodMk (continuous_apply i))

/-- **Quantifier-free core of the result**: if a
set `S ⊆ ℝ^k` is dense (Zariski-generic) and determined by the signs of integer polynomials of
degree `≤ D` and coefficients `< 2^L`, then Koiran's point `koiranSeq L D` belongs to `S`. -/
theorem pro_con_gen_pt_qf {k L D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    {P : Finset (MvPolynomial (Fin k) ℤ)}
    (hdeg : ∀ h ∈ P, h.totalDegree ≤ D)
    (hcoeff : ∀ h ∈ P, ∀ d, |h.coeff d| < (2 ^ L : ℤ))
    {S : Set (Fin k → ℝ)}
    (hdet : ∀ x y : Fin k → ℝ,
      (∀ h ∈ P, SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) x h) =
                SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) y h)) →
      (x ∈ S ↔ y ∈ S))
    (hdense : Dense S) :
    (fun j : Fin k ↦ (koiranSeq L D j.val : ℝ)) ∈ S := by
  classical
  set α : Fin k → ℝ := fun j ↦ (koiranSeq L D j.val : ℝ)
  have hcast_all : ∀ p : MvPolynomial (Fin k) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom ℝ) α p =
        ((MvPolynomial.eval (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ)) p : ℤ) : ℝ) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
      rfl
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp, α]
  have hnz : ∀ h ∈ P, h ≠ 0 → MvPolynomial.eval₂ (Int.castRingHom ℝ) α h ≠ 0 := by
    intro h hP h0
    have hz : MvPolynomial.eval (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ)) h ≠ 0 :=
      le_constr_ts hk hD h0 (hdeg h hP) (hcoeff h hP)
    rw [hcast_all h]
    exact Int.cast_ne_zero.2 hz
  let U : Set (Fin k → ℝ) :=
    ⋂ h ∈ P.filter (· ≠ 0),
      {y : Fin k → ℝ |
        SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) =
        SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) α h)}
  have hU_open : IsOpen U := by
    refine isOpen_biInter_finset fun h hh ↦ ?_
    have h0 : h ≠ 0 := (Finset.mem_filter.1 hh).2
    have hcont : Continuous (fun y : Fin k → ℝ ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) := by
      have heq : (fun y : Fin k → ℝ ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) =
          (fun y ↦ MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom ℝ) h)) := by
        funext y; simp [MvPolynomial.eval_map]
      rw [heq]; exact continuous_eval_mvPolynomial_slp _
    rcases lt_or_gt_of_ne (hnz h (Finset.mem_filter.1 hh).1 h0) with hneg | hpos
    · have hset :
          {y : Fin k → ℝ |
            SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) =
            SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) α h)} =
          {y : Fin k → ℝ | MvPolynomial.eval₂ (Int.castRingHom ℝ) y h < 0} := by
        ext y
        simp only [Set.mem_ofPred_eq, sign_neg hneg]
        constructor
        · intro hs
          rcases lt_trichotomy (MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) 0 with hlt | heq | hgt
          · exact hlt
          · rw [heq, sign_zero] at hs; exact absurd hs (by decide)
          · rw [sign_pos hgt] at hs; exact absurd hs (by decide)
        · exact fun hlt ↦ sign_neg hlt
      rw [hset]; exact isOpen_lt hcont continuous_const
    · have hset :
          {y : Fin k → ℝ |
            SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) =
            SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) α h)} =
          {y : Fin k → ℝ | 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) y h} := by
        ext y
        simp only [Set.mem_ofPred_eq, sign_pos hpos]
        constructor
        · intro hs
          rcases lt_trichotomy (MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) 0 with hlt | heq | hgt
          · rw [sign_neg hlt] at hs; exact absurd hs (by decide)
          · rw [heq, sign_zero] at hs; exact absurd hs (by decide)
          · exact hgt
        · exact fun hgt ↦ sign_pos hgt
      rw [hset]; exact isOpen_lt continuous_const hcont
  have hU_ne : U.Nonempty := ⟨α, by simp [U]⟩
  obtain ⟨y, hyU, hyS⟩ := hdense.inter_open_nonempty U hU_open hU_ne
  refine (hdet y α ?_).1 hyS
  intro h hP
  by_cases h0 : h = 0
  · subst h0; simp
  · exact mem_iInter₂.1 hyU h (Finset.mem_filter.2 ⟨hP, h0⟩)

end Cslib.Complexity.Algebraic
