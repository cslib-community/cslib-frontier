/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Plookup.SubgroupIOP
import CslibFrontier.Probability.PMF.PolynomialAgreement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Plookup Bivariate Core and Multiplicative-Subgroup Polynomial IOP

External-module non-vacuity and sharpness witnesses for `CslibFrontier.Crypto.Protocols.Plookup`
and `CslibFrontier.Crypto.Protocols.Plookup.SubgroupIOP`:

1. Sharpness of the `|t| ≥ 2` guard on `ZMod 7`: a length-1 table `t = ![0]` has `0` consecutive
   pairs, so the naive length-1 Plookup identity holds for `f = ![5]` and `s = ![5, 5]` even though
   `5 ∉ Set.range t`.
2. Bivariate core over `ZMod 13` (and over the non-field integral domain `ℤ`): exercises
   `plookup_polyIdentity_iff`, `exists_plookup_polyIdentity_of_subset`,
   `plookup_pairMultiset_eq_of_polyIdentity`, and `toOuterMeasure_plookupEval_eq_le` (`8 / 13 < 1`).
3. Subgroup IOP completeness, quotient degree bound, and unconditional grand-product soundness over
   `ZMod 13` (`d = 1`, `ω = 3`): exercises `prod_eq_of_grandProd_step` (over `ℕ`),
   `plookupIOP_complete` instantiated at a concrete denominator-safe challenge `(0, γ)`,
   `natDegree_plookupQuotPoly_le`, and `plookupIOP_evalEq_of_subgroupCheck`.
4. Non-trivial aggregation and quotient-check soundness over `ZMod 13` (`d = 1`, `ω = 3`): exercises
   `toOuterMeasure_plookupAgg_dvd_le` (`3 / 13 < 1`) and `toOuterMeasure_plookupQuot_eval_eq_le`
   (`7 / 13 < 1`) on non-zero interpolated witness/table polynomials with `zPoly = C 2`,
   `qPoly = X`, and nonzero challenges `β = 1`, `γ = 2`.
5. Non-trivial composed soundness over `ZMod 37` (`d = 1`, `ω = 10`, degree bound `D = 2`):
   exercises `plookupIOP_sound_le` (`18 / 37 < 1`) on the interpolated bad witness `(2, 1)` against
   the table `(1, 3, 5)` with strategies `zStrat = C 2` and `qStrat = X`.
-/

set_option linter.privateModule false

open Polynomial Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.Plookup
open Cslib.Crypto.Protocols.PolynomialIOP (GrandProdChallenges)
open scoped BigOperators ENNReal

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem isPrimitiveRoot_three_zmod13 : IsPrimitiveRoot (3 : ZMod 13) 3 :=
  IsPrimitiveRoot.mk_of_lt (3 : ZMod 13) (by decide) (by decide) fun l hl1 hl2 => by
    interval_cases l <;> decide

private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem isPrimitiveRoot_ten_zmod37 : IsPrimitiveRoot (10 : ZMod 37) 3 :=
  IsPrimitiveRoot.mk_of_lt (10 : ZMod 37) (by decide) (by decide) fun l hl1 hl2 => by
    interval_cases l <;> decide

private theorem lt_one_div13 {k : ℕ} (hk : k < 13) : ((k : ℝ≥0∞) / 13 < 1) := by
  rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
  exact_mod_cast hk

/-- Sharpness of the `|t| ≥ 2` guard: for a length-1 table `t = ![0] : Fin 1 → ZMod 7`, there are
`0` consecutive table pairs, so the naive length-1 Plookup identity holds for `f = ![5]` and
`s = ![5, 5]` even though `5 ∉ Set.range t`. -/
example :
    let f : Fin 1 → ZMod 7 := ![5]
    let t : Fin 1 → ZMod 7 := ![0]
    let s : Fin 2 → ZMod 7 := ![5, 5]
    (C (1 + X)) ^ 1 *
        (∏ i : Fin 1, (X + C (C (f i)))) *
        (∏ _j : Fin 0, (1 : (ZMod 7)[X][X])) =
      (∏ k : Fin 1, plookupPairPoly (s k.castSucc) (s k.succ)) ∧
      ∃ i : Fin 1, f i ∉ Set.range t := by
  intro f t s
  refine ⟨?_, 0, ?_⟩
  · simp only [pow_one, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one, f, s,
      plookupPairPoly, map_add, map_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rintro ⟨j, hj⟩
    fin_cases j
    exact absurd hj (by decide)

/-- Bivariate core witness over `ℤ` (integral domain, not a field) and `ZMod 13`: exercises
`plookup_polyIdentity_iff`, `exists_plookup_polyIdentity_of_subset`,
`plookup_pairMultiset_eq_of_polyIdentity`, and `toOuterMeasure_plookupEval_eq_le` (`8 / 13 < 1`). -/
example :
    let tZ : Fin 3 → ℤ := ![1, 3, 5]
    let fZ : Fin 2 → ℤ := ![3, 1]
    let t : Fin 3 → ZMod 13 := ![1, 3, 5]
    let fBad : Fin 2 → ZMod 13 := ![2, 1]
    let s : Fin 5 → ZMod 13 := ![1, 1, 3, 3, 5]
    (∃ sZ : Fin 5 → ℤ,
      plookupLHS fZ tZ = plookupRHS (n := 2) (d := 1) sZ ∧
        (Finset.univ.val.map fun i : Fin 2 => (fZ i, fZ i)) +
          (Finset.univ.val.map fun j : Fin 2 => (tZ j.castSucc, tZ j.succ)) =
        Finset.univ.val.map fun k : Fin 4 => (sZ k.castSucc, sZ k.succ)) ∧
      ((∀ i : Fin 2, fZ i ∈ Set.range tZ) ↔
        ∃ sZ : Fin 5 → ℤ, plookupLHS fZ tZ = plookupRHS (n := 2) (d := 1) sZ) ∧
      ((PMF.uniformOfFintype (ZMod 13 × ZMod 13)).toOuterMeasure
          {p : ZMod 13 × ZMod 13 |
            plookupEvalLHS fBad t p.1 p.2 = plookupEvalRHS (n := 2) (d := 1) s p.1 p.2} ≤
        (8 : ℝ≥0∞) / 13 ∧ (8 : ℝ≥0∞) / 13 < 1) := by
  intro tZ fZ t fBad s
  have hfZ : ∀ i : Fin 2, fZ i ∈ Set.range tZ := fun i => by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨sZ, hsZ⟩ := exists_plookup_polyIdentity_of_subset hfZ
  have hbad : ∃ i : Fin 2, fBad i ∉ Set.range t := ⟨0, by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)⟩
  have hsz : (PMF.uniformOfFintype (ZMod 13 × ZMod 13)).toOuterMeasure
      {p : ZMod 13 × ZMod 13 |
        plookupEvalLHS fBad t p.1 p.2 = plookupEvalRHS (n := 2) (d := 1) s p.1 p.2} ≤
      (8 : ℝ≥0∞) / 13 := by
    simpa only [ZMod.card, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] using
      toOuterMeasure_plookupEval_eq_le hbad s
  exact ⟨⟨sZ, hsZ, plookup_pairMultiset_eq_of_polyIdentity hsZ⟩,
    plookup_polyIdentity_iff fZ tZ, hsz, lt_one_div13 (by decide)⟩

/-- Commutative-monoid grand-product witness (`prod_eq_of_grandProd_step` over `ℕ`) and subgroup IOP
completeness, quotient degree bound, and unconditional soundness over `ZMod 13` with an explicit
non-vacuous denominator-safe challenge `(0, γ)`. -/
example :
    let t : Fin 3 → ZMod 13 := ![1, 3, 5]
    let f : Fin 2 → ZMod 13 := ![3, 1]
    (∏ k : Fin 2, (![6, 1] : Fin 2 → ℕ) k = ∏ k : Fin 2, (![2, 3] : Fin 2 → ℕ) k) ∧
    (∃ (s' : Fin 5 → ZMod 13) (γ : ZMod 13),
      let fPoly := plookupInterp 1 (3 : ZMod 13) (Fin.snoc f 0)
      let tPoly := plookupInterp 1 (3 : ZMod 13) t
      let h₁Poly := plookupInterp 1 (3 : ZMod 13) (plookupSplitH₁ s')
      let h₂Poly := plookupInterp 1 (3 : ZMod 13) (plookupSplitH₂ s')
      let zPoly := plookupInterp 1 (3 : ZMod 13)
        (plookupGrandProd f t (plookupSplitH₁ s') (plookupSplitH₂ s') 0 γ)
      PlookupSubgroupCheck 1 (3 : ZMod 13) 0 γ fPoly tPoly h₁Poly h₂Poly zPoly ∧
        (plookupQuotPoly 1 (3 : ZMod 13) 0 γ 1 fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ 4 ∧
        plookupEvalLHS (fun k : Fin 2 => fPoly.eval ((3 : ZMod 13) ^ k.val))
          (fun k : Fin 3 => tPoly.eval ((3 : ZMod 13) ^ k.val)) 0 γ =
        plookupEvalRHS
          (plookupGlueS (fun k : Fin 3 => h₁Poly.eval ((3 : ZMod 13) ^ k.val))
            (fun k : Fin 3 => h₂Poly.eval ((3 : ZMod 13) ^ k.val))) 0 γ) := by
  intro t f
  have hnat : ∏ k : Fin 2, (![6, 1] : Fin 2 → ℕ) k = ∏ k : Fin 2, (![2, 3] : Fin 2 → ℕ) k :=
    Cslib.Crypto.Protocols.PolynomialIOP.prod_eq_of_grandProd_step (z := (![1, 3, 1] : Fin 3 → ℕ))
      rfl rfl fun k => by
      fin_cases k <;> decide
  have hf : ∀ i : Fin 2, f i ∈ Set.range t := fun i => by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨s', hs'⟩ := plookupIOP_complete isPrimitiveRoot_three_zmod13 hf
  let bad : Finset (ZMod 13) :=
    {-plookupSplitH₁ (d := 1) s' 0, -plookupSplitH₁ (d := 1) s' 1,
      -plookupSplitH₂ (d := 1) s' 0, -plookupSplitH₂ (d := 1) s' 1}
  have hbad_lt : bad.card < (Finset.univ : Finset (ZMod 13)).card := by
    calc bad.card ≤ 4 := by
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          simp
      _ < 13 := by decide
      _ = (Finset.univ : Finset (ZMod 13)).card := by simp [ZMod.card]
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hden : ∀ k : Fin 2, plookupDen (plookupSplitH₁ s') (plookupSplitH₂ s') 0 γ k ≠ 0 := by
    intro k
    have hne : ∀ x : ZMod 13, -x ∈ bad → γ + x ≠ 0 := fun x hx h0 =>
      hγ (by rwa [eq_neg_of_add_eq_zero_left h0])
    fin_cases k <;> simp only [plookupDen, add_zero, mul_one, zero_mul] <;>
      exact mul_ne_zero (hne _ (by simp [bad])) (hne _ (by simp [bad]))
  have _ : plookupGrandProd f t (plookupSplitH₁ s') (plookupSplitH₂ s') 0 γ 0 = 1 :=
    plookupGrandProd_zero f t _ _ 0 γ
  have _ := plookupGrandProd_step f t (plookupSplitH₁ s') (plookupSplitH₂ s') 0 γ hden 0
  have _ : plookupGrandProd f t (plookupSplitH₁ s') (plookupSplitH₂ s') 0 γ (Fin.last 2) = 1 := by
    have heval :=
      ((plookupSubgroupCheck_iff isPrimitiveRoot_three_zmod13).mp (hs' 0 γ 1 hden).1).2.2.2
    exact (eval_plookupInterp isPrimitiveRoot_three_zmod13 _ (Fin.last 2)).symm.trans heval
  exact ⟨hnat, s', γ, (hs' 0 γ 1 hden).1,
    natDegree_plookupQuotPoly_le 0 γ 1 (natDegree_plookupInterp_le _) (natDegree_plookupInterp_le _)
      (natDegree_plookupInterp_le _) (natDegree_plookupInterp_le _) (natDegree_plookupInterp_le _),
    plookupIOP_evalEq_of_subgroupCheck isPrimitiveRoot_three_zmod13 (hs' 0 γ 1 hden).1⟩

/-- Non-trivial aggregation (`3 / 13 < 1`) and quotient-check (`7 / 13 < 1`) soundness witness over
`ZMod 13` using non-zero interpolated witness/table polynomials (`fBad`, `t`, `s`), `zPoly = C 2`,
`qPoly = X`, and nonzero challenges `β = 1`, `γ = 2`. -/
example :
    let t : Fin 3 → ZMod 13 := ![1, 3, 5]
    let fBad : Fin 2 → ZMod 13 := ![2, 1]
    let s : Fin 5 → ZMod 13 := ![1, 1, 3, 3, 5]
    let fPoly := plookupInterp 1 (3 : ZMod 13) (Fin.snoc fBad 0)
    let tPoly := plookupInterp 1 (3 : ZMod 13) t
    let h₁Poly := plookupInterp 1 (3 : ZMod 13) (plookupSplitH₁ s)
    let h₂Poly := plookupInterp 1 (3 : ZMod 13) (plookupSplitH₂ s)
    let zPoly : (ZMod 13)[X] := C 2
    let qPoly : (ZMod 13)[X] := X
    ((PMF.uniformOfFintype (ZMod 13)).toOuterMeasure
        {v : ZMod 13 | X ^ 3 - 1 ∣
          plookupAggPoly 1 (3 : ZMod 13) 1 2 v fPoly tPoly h₁Poly h₂Poly zPoly} ≤
      (3 : ℝ≥0∞) / 13 ∧ (3 : ℝ≥0∞) / 13 < 1) ∧
    ((PMF.uniformOfFintype (ZMod 13)).toOuterMeasure
        {ζ : ZMod 13 |
          (plookupAggPoly 1 (3 : ZMod 13) 1 2 0 fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
            qPoly.eval ζ * (ζ ^ 3 - 1)} ≤
      (7 : ℝ≥0∞) / 13 ∧ (7 : ℝ≥0∞) / 13 < 1) := by
  intro t fBad s fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  have hl0 : (Lagrange.basis Finset.univ (plookupNodes 1 (3 : ZMod 13)) 0).eval (1 : ZMod 13) =
      1 := by
    simpa [plookupNodes_apply] using Lagrange.eval_basis_self
      (plookupNodes_injective isPrimitiveRoot_three_zmod13).injOn (Finset.mem_univ (0 : Fin 3))
  have hagg1 : (plookupAggPoly 1 (3 : ZMod 13) 1 2 0 fPoly tPoly h₁Poly h₂Poly zPoly).eval 1 =
      1 := by
    rw [eval_plookupAggPoly]
    simp only [zPoly, hl0, eval_C, one_mul, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0)]
    decide
  have hndvd : ¬ (X ^ 3 - 1 ∣
      plookupAggPoly 1 (3 : ZMod 13) 1 2 0 fPoly tPoly h₁Poly h₂Poly zPoly) := by
    rintro ⟨q, hq⟩
    have hev := congrArg (eval (1 : ZMod 13)) hq
    simp [hagg1] at hev
  have hbadChk : ¬ PlookupSubgroupCheck 1 (3 : ZMod 13) 1 2 fPoly tPoly h₁Poly h₂Poly zPoly := by
    intro hchk
    have hz1 := ((plookupSubgroupCheck_iff isPrimitiveRoot_three_zmod13).mp hchk).1
    simp only [zPoly, eval_C] at hz1
    exact absurd hz1 (by decide)
  have hagg : (PMF.uniformOfFintype (ZMod 13)).toOuterMeasure
      {v : ZMod 13 | X ^ 3 - 1 ∣
        plookupAggPoly 1 (3 : ZMod 13) 1 2 v fPoly tPoly h₁Poly h₂Poly zPoly} ≤
      (3 : ℝ≥0∞) / 13 := by
    simpa only [ZMod.card, Nat.cast_ofNat] using toOuterMeasure_plookupAgg_dvd_le hbadChk
  have hquot : (PMF.uniformOfFintype (ZMod 13)).toOuterMeasure
      {ζ : ZMod 13 |
        (plookupAggPoly 1 (3 : ZMod 13) 1 2 0 fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
          qPoly.eval ζ * (ζ ^ 3 - 1)} ≤ (7 : ℝ≥0∞) / 13 := by
    simpa only [ZMod.card, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] using
      toOuterMeasure_plookupQuot_eval_eq_le (D := 2) (qPoly := qPoly) hndvd le_rfl
        (natDegree_plookupInterp_le _) (natDegree_plookupInterp_le _)
        (natDegree_plookupInterp_le _) (natDegree_plookupInterp_le _)
        (by simp [zPoly]) (by simp [qPoly])
  exact ⟨⟨hagg, lt_one_div13 (by decide)⟩, ⟨hquot, lt_one_div13 (by decide)⟩⟩

/-- Non-trivial composed soundness witness over `ZMod 37` (`d = 1`, `ω = 10`, degree bound
`D = 2`): for the interpolated bad witness `fBad = (2, 1)` against the table `t = (1, 3, 5)`
(`2 ∉ Set.range t`), merged vector `s = (1, 1, 3, 3, 5)` and strategies `zStrat = C 2`,
`qStrat = X`, `plookupIOP_sound_le` bounds the acceptance probability by `18 / 37 < 1`. -/
example :
    let t : Fin 3 → ZMod 37 := ![1, 3, 5]
    let fBad : Fin 2 → ZMod 37 := ![2, 1]
    let s : Fin 5 → ZMod 37 := ![1, 1, 3, 3, 5]
    let fPoly := plookupInterp 1 (10 : ZMod 37) (Fin.snoc fBad 0)
    let tPoly := plookupInterp 1 (10 : ZMod 37) t
    let h₁Poly := plookupInterp 1 (10 : ZMod 37) (plookupSplitH₁ s)
    let h₂Poly := plookupInterp 1 (10 : ZMod 37) (plookupSplitH₂ s)
    (PMF.uniformOfFintype (GrandProdChallenges (ZMod 37))).toOuterMeasure
        {ch | (plookupAggPoly 1 (10 : ZMod 37) ch.β ch.γ ch.α fPoly tPoly h₁Poly h₂Poly
            (C 2)).eval ch.ζ = (X : (ZMod 37)[X]).eval ch.ζ * (ch.ζ ^ 3 - 1)} ≤
      (18 : ℝ≥0∞) / 37 ∧ (18 : ℝ≥0∞) / 37 < 1 := by
  intro t fBad s fPoly tPoly h₁Poly h₂Poly
  have hω := isPrimitiveRoot_ten_zmod37
  have hbad : ∃ i : Fin 2, fPoly.eval ((10 : ZMod 37) ^ i.val) ∉
      Set.range fun k : Fin 3 => tPoly.eval ((10 : ZMod 37) ^ k.val) := by
    refine ⟨0, ?_⟩
    rintro ⟨k, hk⟩
    have hf0 : fPoly.eval ((10 : ZMod 37) ^ (0 : Fin 2).val) = 2 :=
      eval_plookupInterp hω (Fin.snoc fBad 0) 0
    rw [hf0] at hk
    change tPoly.eval ((10 : ZMod 37) ^ k.val) = 2 at hk
    rw [eval_plookupInterp hω t k] at hk
    fin_cases k <;> exact absurd hk (by decide)
  have hsound := plookupIOP_sound_le (D := 2) (fPoly := fPoly) (tPoly := tPoly)
    (h₁Poly := h₁Poly) (h₂Poly := h₂Poly) hω le_rfl
    (natDegree_plookupInterp_le _) (natDegree_plookupInterp_le _)
    (natDegree_plookupInterp_le _) (natDegree_plookupInterp_le _)
    (fun _ _ => C 2) (fun _ _ => by simp) (fun _ _ _ => X) (fun _ _ _ => by simp) hbad
  refine ⟨by simpa only [ZMod.card, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] using hsound, ?_⟩
  rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
  norm_num

/-- Exercises `PMF.toOuterMeasure_uniformOfFintype_dvd_sum_pow_le` at a non-monic divisor
`g = C 2 * X` and at `g = 0` over `ZMod 13` (showing no `g.Monic` assumption is needed). -/
example :
    let p : Fin 2 → (ZMod 13)[X] := ![1, X]
    ((PMF.uniformOfFintype (ZMod 13)).toOuterMeasure
        {v : ZMod 13 | C (2 : ZMod 13) * X ∣ ∑ i : Fin 2, C (v ^ i.val) * p i} ≤
      (1 : ℝ≥0∞) / 13) ∧
    ((PMF.uniformOfFintype (ZMod 13)).toOuterMeasure
        {v : ZMod 13 | (0 : (ZMod 13)[X]) ∣ ∑ i : Fin 2, C (v ^ i.val) * p i} ≤
      (1 : ℝ≥0∞) / 13) := by
  intro p
  have h1 : ¬ (C (2 : ZMod 13) * X ∣ p 0) := by
    rintro ⟨q, hq⟩
    have h0 := congrArg (eval (0 : ZMod 13)) hq
    simp [p] at h0
  have h0 : ¬ ((0 : (ZMod 13)[X]) ∣ p 0) := by
    simp [p]
  exact ⟨by simpa only [ZMod.card, Nat.cast_one, Nat.cast_ofNat] using
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_dvd_sum_pow_le (g := C 2 * X) p ⟨0, h1⟩,
    by simpa only [ZMod.card, Nat.cast_one, Nat.cast_ofNat] using
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_dvd_sum_pow_le (g := 0) p ⟨0, h0⟩⟩
