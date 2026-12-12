/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.ExpectedRuns
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AFK22 Multi-Round Extraction Probability and Markov Truncation

Proves the multi-round tree-extraction success probability lower bound
`(ε - κ_tree) / (1 - κ_tree)` (`treeExtract_prob_ge_exact`), additive product-form and
unconditional sum-form corollaries (`treeExtract_prob_ge`, `treeExtract_prob_ge_sum`), worst-case
Markov-truncated extraction bounds (`treeExtract_truncated_prob_ge`,
`treeExtract_truncated_half_loss`) via `CslibFrontier.Probability.PMF.Markov`, and constructive
`RelaxedSpecialSound` composition (`treeExtractWith`, `treeExtractWith_sound`,
`treeExtractWith_prob_ge_exact`, `treeExtractWith_truncated_half_loss`) toward #12979.

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.InteractiveProver.acceptProb`: real-valued single-run
  acceptance probability of an interactive prover.
* `Cslib.Crypto.Protocols.TreeSpecialSound.retainProb`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.knowledgeErrorProd`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.knowledgeErrorSum`: survival factor
  `∏ (1 - (k_i - 1) / |Chal_i|)`, product-form knowledge error `κ_tree`, and additive union-bound
  knowledge error `∑ (k_i - 1) / |Chal_i|`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.MultiRoundProtocol`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.MultiRoundProtocol.ValidTree`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.RelaxedSpecialSound`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWith`: protocol record, valid transcript tree
  predicate, constructive relaxed special soundness, and composed extractor.

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.detExtract_succ_true_iff`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.detExtract_succ_prob_eq`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.detExtract_succ_prob_ge`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.detExtract_pi_succ_prob_ge`: 1-round exact success
  characterization, fixed-table probability bound, and product-distribution lower bound for
  `detExtract (k' + 1)`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_prob_step`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_prob_ge_exact`: one-round probability
  unfolding and multi-round exact extraction bound `(ε - κ_tree) / (1 - κ_tree) ≤ Pr[TreeFound]`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_prob_ge`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_prob_ge_sum`: additive product-form and
  unconditional sum-form extraction bounds.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_truncated_prob_ge`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_truncated_half_loss`: worst-case
  Markov-truncated bounds (`≥ ε - κ_tree - K / maxRuns` and half-loss `≥ (ε - κ_tree) / 2`).
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWith_sound`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWith_prob_ge_exact`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWith_truncated_half_loss`: constructive
  `RelaxedSpecialSound` composition.

## References

* [T. Attema, S. Fehr, and M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022] (step toward #12979, locator not verified).
* `CslibFrontier.Crypto.Protocols.TreeSpecialSound.ExpectedRuns`,
  `CslibFrontier.Probability.PMF.Markov`.
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ## 1. Prover Acceptance Probability and Knowledge Error -/

/-- Real-valued single-run acceptance probability of an interactive prover against `check`. -/
@[expose] noncomputable def InteractiveProver.acceptProb {Resp : Type}
    {rs : List RoundSpec} (P : InteractiveProver Resp rs)
    (check : AllMsgs rs → AllChals rs → Resp → Bool) : ℝ :=
  ((P.run.map fun (ms, cs, r) => check ms cs r) true).toReal

/-- One-round unfolding of `InteractiveProver.acceptProb`. -/
theorem InteractiveProver.acceptProb_step {Resp : Type} {hd : RoundSpec} {tl : List RoundSpec}
    {State : Type} (first : PMF (hd.Msg × State))
    (next : State → hd.Chal → InteractiveProver Resp tl)
    (check : AllMsgs (hd :: tl) → AllChals (hd :: tl) → Resp → Bool) :
    (InteractiveProver.step State first next).acceptProb check =
      ∑' p : hd.Msg × State, (first p).toReal *
        𝔼 c : hd.Chal, (next p.2 c).acceptProb fun ms cs r => check (p.1, ms) (c, cs) r := by
  classical
  have hrun : ((InteractiveProver.step State first next).run.map
      fun (ms, cs, r) => check ms cs r) =
      first.bind fun p => (PMF.uniformOfFintype hd.Chal).bind fun c =>
        (next p.2 c).run.map fun (ms, cs, r) => check (p.1, ms) (c, cs) r := by
    simp only [InteractiveProver.run, monad_bind_eq_bind, monad_pure_eq_pure, PMF.map_bind,
      PMF.pure_map]
    rfl
  rw [InteractiveProver.acceptProb, hrun, PMF.bind_apply,
    ENNReal.tsum_toReal_eq fun p =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine tsum_congr fun p => ?_
  rw [ENNReal.toReal_mul]
  congr 1
  exact toReal_uniformOfFintype_bind_apply
    (fun c => (next p.2 c).run.map fun (ms, cs, r) => check (p.1, ms) (c, cs) r) true

/-- Multiplicative survival factor `∏ (1 - (k_i - 1) / |Chal_i|)`. -/
@[expose] noncomputable def retainProb : (rs : List RoundSpec) → (ks : List ℕ) → ℝ
  | [], _ => 1
  | _, [] => 1
  | hd :: tl, k :: rest =>
    (1 - ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal) * retainProb tl rest

/-- Product-form knowledge error `κ_tree := 1 - ∏ (1 - (k_i - 1) / |Chal_i|)`. -/
@[expose] noncomputable def knowledgeErrorProd (rs : List RoundSpec) (ks : List ℕ) : ℝ :=
  1 - retainProb rs ks

/-- Additive union-bound knowledge error `∑ (k_i - 1) / |Chal_i|`. -/
@[expose] noncomputable def knowledgeErrorSum : (rs : List RoundSpec) → (ks : List ℕ) → ℝ
  | [], _ => 0
  | _, [] => 0
  | hd :: tl, k :: rest =>
    ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal + knowledgeErrorSum tl rest

/-- `retainProb rs ks` is strictly positive whenever `k_i ≤ |Chal_i|` for every round. -/
theorem retainProb_pos : ∀ (rs : List RoundSpec) (ks : List ℕ),
    (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) → 0 < retainProb rs ks
  | [], _, _ => by simp only [retainProb, zero_lt_one]
  | _ :: _, [], _ => by simp only [retainProb, zero_lt_one]
  | hd :: tl, k :: rest, h => by
    simp only [retainProb]
    have hhd : k ≤ Fintype.card hd.Chal :=
      h (hd, k) (by simp only [List.zip_cons_cons, List.mem_cons, true_or])
    have hN : (0 : ℝ) < Fintype.card hd.Chal := Nat.cast_pos.mpr Fintype.card_pos
    have hk : ((k - 1 : ℕ) : ℝ) < Fintype.card hd.Chal := by
      cases k with
      | zero => simpa only [Nat.zero_sub, Nat.cast_zero] using hN
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hhd
    exact mul_pos (sub_pos.mpr ((div_lt_one hN).mpr hk))
      (retainProb_pos tl rest fun rk hrk =>
        h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true]))

/-- `retainProb rs ks` is at most `1` whenever `k_i ≤ |Chal_i|` for every round. -/
theorem retainProb_le_one : ∀ (rs : List RoundSpec) (ks : List ℕ),
    (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) → retainProb rs ks ≤ 1
  | [], _, _ => by simp only [retainProb, le_refl]
  | _ :: _, [], _ => by simp only [retainProb, le_refl]
  | hd :: tl, k :: rest, h => by
    simp only [retainProb]
    have htl := retainProb_le_one tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    have htl0 := retainProb_pos tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    have hdiv : 0 ≤ ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal := by positivity
    nlinarith

/-- The product-form knowledge error `1 - ∏ (1 - (k_i - 1) / N_i)` is bounded above by the sum
`∑ (k_i - 1) / N_i` whenever `k_i ≤ N_i`. -/
theorem knowledgeErrorProd_le_sum : ∀ (rs : List RoundSpec) (ks : List ℕ),
    (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) →
      knowledgeErrorProd rs ks ≤ knowledgeErrorSum rs ks
  | [], _, _ => by simp only [knowledgeErrorProd, retainProb, knowledgeErrorSum, sub_self, le_refl]
  | _ :: _, [], _ => by
    simp only [knowledgeErrorProd, retainProb, knowledgeErrorSum, sub_self, le_refl]
  | hd :: tl, k :: rest, h => by
    simp only [knowledgeErrorProd, retainProb, knowledgeErrorSum]
    have htl_pos := retainProb_pos tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    have htl_le := retainProb_le_one tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    have ih := knowledgeErrorProd_le_sum tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    simp only [knowledgeErrorProd] at ih
    have hhd : 0 ≤ ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal := by positivity
    nlinarith

/-! ## 2. 1-Round Deterministic Extraction Lower Bound -/

private theorem detScan_true_iff {C : Type} {M : ℕ} (ω : C → Bool × Fin (M + 1)) :
    ∀ (need : ℕ) (cs : List C) (cost : ℕ),
      (detScan ω need cs cost).1 = true ↔ need ≤ cs.countP (fun c => (ω c).1)
  | 0, _, _ => by simp only [detScan, Nat.zero_le]
  | _ + 1, [], _ => by
    simp only [detScan, Bool.false_eq_true, List.countP_nil, false_iff]
    omega
  | need' + 1, c :: cs', cost => by
    simp only [detScan, List.countP_cons]
    cases hc : (ω c).1 with
    | true =>
      simp only [↓reduceIte, detScan_true_iff, Nat.add_le_add_iff_right]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, detScan_true_iff]

/-- Exact success characterization of `detExtract (k' + 1) ω π`: it succeeds iff the first
challenge `π 0` succeeds and at least `k' + 1` challenges succeed in total. -/
theorem detExtract_succ_true_iff {C : Type} [Fintype C] [Nonempty C]
    {M : ℕ} (k' : ℕ) (ω : C → Bool × Fin (M + 1)) (π : Fin (Fintype.card C) ≃ C) :
    (detExtract (k' + 1) ω π).1 = true ↔
      (ω (π ⟨0, Fintype.card_pos⟩)).1 = true ∧
        k' + 1 ≤ (Finset.univ.filter fun c : C => (ω c).1 = true).card := by
  classical
  let c0 := π ⟨0, Fintype.card_pos⟩
  have hHead : List.ofFn π = c0 :: (List.ofFn π).tail := by
    have hne : List.ofFn π ≠ [] := by
      simp only [ne_eq, List.ofFn_eq_nil_iff]
      exact Fintype.card_ne_zero
    cases h : List.ofFn π with
    | nil => exact absurd h hne
    | cons a l =>
      have h0 : a = c0 := by
        have hget := congrArg (fun xs => xs[0]?) h
        simp only [List.getElem?_cons_zero, List.getElem?_ofFn, Fintype.card_pos,
          ↓reduceDIte] at hget
        exact Option.some.inj hget.symm
      rw [h0, List.tail_cons]
  have hCountEq : (List.ofFn π).countP (fun c => (ω c).1) =
      (Finset.univ.filter fun c : C => (ω c).1 = true).card := by
    have hOfFn : ∀ {n : ℕ} (f : Fin n → C),
        (List.ofFn f).countP (fun c => (ω c).1) = ∑ i : Fin n, if (ω (f i)).1 then 1 else 0 := by
      intro n
      induction n with
      | zero => intro _; simp only [List.ofFn_zero, List.countP_nil, Finset.univ_eq_empty,
          Finset.sum_empty]
      | succ n ih =>
        intro f
        rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih (fun i => f i.succ)]
        cases (ω (f 0)).1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_comm]
    rw [hOfFn, Equiv.sum_comp π fun c => if (ω c).1 = true then 1 else 0, Finset.card_filter]
  simp only [detExtract]
  cases h0 : (ω c0).1 with
  | false =>
    simp only [c0] at h0
    simp only [Bool.false_eq_true, ↓reduceIte, false_and]
  | true =>
    simp only [c0] at h0
    simp only [↓reduceIte, detScan_true_iff, true_and]
    rw [← hCountEq, hHead, List.countP_cons, h0]
    simp only [List.tail_cons, ↓reduceIte, Nat.add_le_add_iff_right]

private theorem equiv_eval_zero_uniform (C : Type) [Fintype C] [Nonempty C] [DecidableEq C] :
    (@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _ ⟨(Fintype.equivFin C).symm⟩).map
        (fun π => π ⟨0, Fintype.card_pos⟩) =
      PMF.uniformOfFintype C := by
  classical
  let N := Fintype.card C
  let i0 : Fin N := ⟨0, Fintype.card_pos⟩
  have hNon : Nonempty (Fin N ≃ C) := ⟨(Fintype.equivFin C).symm⟩
  let fiber : C → ℕ := fun c => (Finset.univ.filter fun π : Fin N ≃ C => π i0 = c).card
  have hConst : ∀ c₁ c₂ : C, fiber c₁ = fiber c₂ := fun c₁ c₂ =>
    Finset.card_equiv (Equiv.equivCongr (Equiv.refl _) (Equiv.swap c₁ c₂)) fun π => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.equivCongr_apply_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  obtain ⟨c0⟩ := ‹Nonempty C›
  have hsum : N * fiber c0 = Fintype.card (Fin N ≃ C) := by
    have hcard : ∑ c : C, fiber c = Fintype.card (Fin N ≃ C) := by
      rw [← Finset.card_univ (α := Fin N ≃ C)]
      exact (Finset.card_eq_sum_card_fiberwise (f := fun π : Fin N ≃ C => π i0)
        fun _ _ => Finset.mem_univ _).symm
    calc N * fiber c0 = ∑ _ : C, fiber c0 := by
          simp only [N, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ c : C, fiber c := Finset.sum_congr rfl fun c _ => (hConst c c0).symm
      _ = Fintype.card (Fin N ≃ C) := hcard
  ext c
  rw [PMF.map_apply, tsum_fintype, uniformOfFintype_apply]
  trans (fiber c : ℝ≥0∞) * (Fintype.card (Fin N ≃ C) : ℝ≥0∞)⁻¹
  · trans ∑ π : Fin N ≃ C, if π i0 = c then (Fintype.card (Fin N ≃ C) : ℝ≥0∞)⁻¹ else 0
    · refine Finset.sum_congr rfl fun π _ => ?_
      by_cases h : π i0 = c
      · dsimp only [i0] at h ⊢
        simp only [h, ↓reduceIte, uniformOfFintype_apply]
        rfl
      · dsimp only [i0] at h ⊢
        simp only [Ne.symm h, h, ↓reduceIte]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · rw [hConst c c0, ← hsum, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr
      Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm (fiber c0 : ℝ≥0∞)]
    have hf0 : (fiber c0 : ℝ≥0∞) ≠ 0 := by
      have hpos : 0 < N * fiber c0 := hsum ▸ Fintype.card_pos
      exact Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left hpos).ne'
    rw [mul_assoc, ENNReal.inv_mul_cancel hf0 (ENNReal.natCast_ne_top _), mul_one]

/-- Exact success probability of `detExtract (k' + 1) ω π` over uniform `π`. -/
theorem detExtract_succ_prob_eq {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M : ℕ} (k' : ℕ) (ω : C → Bool × Fin (M + 1)) :
    (((@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _
        ⟨(Fintype.equivFin C).symm⟩).map fun π => (detExtract (k' + 1) ω π).1) true).toReal =
      if k' + 1 ≤ (Finset.univ.filter fun c : C => (ω c).1 = true).card then
        ((Finset.univ.filter fun c : C => (ω c).1 = true).card : ℝ) / Fintype.card C
      else 0 := by
  classical
  let hNon : Nonempty (Fin (Fintype.card C) ≃ C) := ⟨(Fintype.equivFin C).symm⟩
  let uPerm := @PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _ hNon
  let g := (Finset.univ.filter fun c : C => (ω c).1 = true).card
  by_cases hg : k' + 1 ≤ g
  · rw [ite_eq_left_iff.mpr fun h => absurd hg h]
    have hFun : (fun π : Fin (Fintype.card C) ≃ C => (detExtract (k' + 1) ω π).1) =
        fun π => (ω (π ⟨0, Fintype.card_pos⟩)).1 := funext fun π =>
      Bool.eq_iff_iff.mpr ((detExtract_succ_true_iff k' ω π).trans
        (and_iff_left (by simpa only [g] using hg)))
    have hDist : uPerm.map (fun π => (detExtract (k' + 1) ω π).1) =
        (PMF.uniformOfFintype C).map fun c => (ω c).1 := by
      rw [hFun, ← Function.comp_def (fun c => (ω c).1), ← PMF.map_comp, equiv_eval_zero_uniform]
    rw [hDist, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun c _ => by
        split_ifs <;> simp only [ne_eq, PMF.apply_ne_top, not_false_eq_true, ENNReal.zero_ne_top]]
    trans ∑ c : C, if (ω c).1 = true then (Fintype.card C : ℝ)⁻¹ else 0
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp only [eq_comm (a := true)]
      split_ifs
      · rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      · exact ENNReal.toReal_zero.symm
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hg]
    have hZero : (uPerm.map fun π => (detExtract (k' + 1) ω π).1) true = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun π _ => ?_
      split_ifs with hEq
      · exact absurd ((detExtract_succ_true_iff k' ω π).mp hEq.symm).2 hg
      · rfl
    rw [hZero, ENNReal.toReal_zero]

/-- 1-round quantitative bound for `detExtract`: `(g/|C| - k'/|C|) / (1 - k'/|C|) ≤ Pr`. -/
theorem detExtract_succ_prob_ge {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M : ℕ} (k' : ℕ) (hk : k' + 1 ≤ Fintype.card C) (ω : C → Bool × Fin (M + 1)) :
    (((Finset.univ.filter fun c : C => (ω c).1 = true).card : ℝ) / Fintype.card C -
        (k' : ℝ) / Fintype.card C) / (1 - (k' : ℝ) / Fintype.card C) ≤
      (((@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _
          ⟨(Fintype.equivFin C).symm⟩).map fun π => (detExtract (k' + 1) ω π).1) true).toReal := by
  rw [detExtract_succ_prob_eq]
  let g := (Finset.univ.filter fun c : C => (ω c).1 = true).card
  let N : ℝ := Fintype.card C
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hkLtN : (k' : ℝ) < N := by
    dsimp only [N]
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hk
  have hDenPos : 0 < 1 - (k' : ℝ) / N := sub_pos.mpr ((div_lt_one hNpos).mpr hkLtN)
  by_cases hg : k' + 1 ≤ g
  · rw [ite_eq_left_iff.mpr fun h => absurd hg h]
    have hgLeN : (g : ℝ) ≤ N := by
      dsimp only [g, N]
      exact_mod_cast (Finset.card_filter_le Finset.univ _)
    have hSimp : ((g : ℝ) / N - (k' : ℝ) / N) / (1 - (k' : ℝ) / N) =
        ((g : ℝ) - k') / (N - k') := by
      have hNne : N ≠ 0 := hNpos.ne'
      have hDne : (N - (k' : ℝ)) ≠ 0 := sub_ne_zero.mpr hkLtN.ne'
      field_simp
    rw [hSimp, div_le_div_iff₀ (sub_pos.mpr hkLtN) hNpos]
    nlinarith [show (0 : ℝ) ≤ k' from Nat.cast_nonneg k']
  · rw [ite_eq_right_iff.mpr fun h => absurd h hg]
    have hgLeK : (g : ℝ) ≤ k' := by exact_mod_cast Nat.le_of_lt_succ (Nat.lt_of_not_ge hg)
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (div_le_div_of_nonneg_right hgLeK hNpos.le)) hDenPos.le

/-- 1-round product-distribution lower bound for `detExtract`: over independent per-challenge
summaries `ω ← PMF.pi pSub` and uniform permutation `π`, the success probability is at least
`(𝔼 c, Pr[(pSub c).1 = true] - k'/|C|) / (1 - k'/|C|)`. -/
theorem detExtract_pi_succ_prob_ge {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M : ℕ} (k' : ℕ) (hk : k' + 1 ≤ Fintype.card C) (pSub : C → PMF (Bool × Fin (M + 1))) :
    ((𝔼 c : C, ((pSub c).map Prod.fst true).toReal) - (k' : ℝ) / Fintype.card C) /
        (1 - (k' : ℝ) / Fintype.card C) ≤
      (((Probability.PMF.pi pSub).bind fun ω =>
          (@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _
            ⟨(Fintype.equivFin C).symm⟩).map fun π => detExtract (k' + 1) ω π).map
          Prod.fst true).toReal := by
  classical
  let N : ℝ := Fintype.card C
  let uPerm := @PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _ ⟨(Fintype.equivFin C).symm⟩
  let gFun : (C → Bool × Fin (M + 1)) → ℝ := fun ω =>
    ((Finset.univ.filter fun c : C => (ω c).1 = true).card : ℝ) / N
  have hAvg : (∑ ω, (Probability.PMF.pi pSub ω).toReal * gFun ω) =
      𝔼 c : C, ((pSub c).map Prod.fst true).toReal := by
    have hRew : (fun ω : C → Bool × Fin (M + 1) => (Probability.PMF.pi pSub ω).toReal * gFun ω) =
        fun ω => (1 / N) * ((Probability.PMF.pi pSub ω).toReal *
          ∑ c : C, if (ω c).1 = true then (1 : ℝ) else 0) := funext fun ω => by
      simp only [gFun, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      ring
    rw [hRew, ← Finset.mul_sum,
      sum_pi_mul_sum (p := pSub) (score := fun (_ : C) (a : Bool × Fin (M + 1)) =>
        if a.1 = true then (1 : ℝ) else 0),
      Fintype.expect_eq_sum_div_card]
    have hEach : ∀ c : C,
        (∑ a : Bool × Fin (M + 1), (pSub c a).toReal * if a.1 = true then (1 : ℝ) else 0) =
          ((pSub c).map Prod.fst true).toReal := fun c => by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun a _ => by
          split_ifs <;> simp only [ne_eq, PMF.apply_ne_top, not_false_eq_true, ENNReal.zero_ne_top]]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [eq_comm (a := true)]
      split_ifs <;> simp only [mul_one, mul_zero, ENNReal.toReal_zero]
    simp_rw [hEach]
    ring
  have hBindEq : (((Probability.PMF.pi pSub).bind fun ω =>
        uPerm.map fun π => detExtract (k' + 1) ω π).map Prod.fst true).toReal =
      ∑ ω, (Probability.PMF.pi pSub ω).toReal *
        ((uPerm.map fun π => (detExtract (k' + 1) ω π).1) true).toReal := by
    rw [PMF.map_bind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun ω _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ENNReal.toReal_mul, PMF.map_comp]
    rfl
  have hAvgLin : (∑ ω, (Probability.PMF.pi pSub ω).toReal *
        ((gFun ω - (k' : ℝ) / N) / (1 - (k' : ℝ) / N))) =
      ((∑ ω, (Probability.PMF.pi pSub ω).toReal * gFun ω) - (k' : ℝ) / N) /
        (1 - (k' : ℝ) / N) := by
    have hSplit : (fun ω : C → Bool × Fin (M + 1) =>
        (Probability.PMF.pi pSub ω).toReal * ((gFun ω - (k' : ℝ) / N) / (1 - (k' : ℝ) / N))) =
        fun ω => ((1 - (k' : ℝ) / N)⁻¹) * ((Probability.PMF.pi pSub ω).toReal * gFun ω) -
          (((k' : ℝ) / N) / (1 - (k' : ℝ) / N)) * (Probability.PMF.pi pSub ω).toReal :=
      funext fun ω => by ring
    rw [hSplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_toReal]
    ring
  rw [← hAvg, ← hAvgLin, hBindEq]
  exact Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (detExtract_succ_prob_ge k' hk ω) ENNReal.toReal_nonneg

/-! ## 3. Multi-Round Exact, Additive, and Markov-Truncated Extraction Theorems -/

private theorem retainProb_cons_sub_div {hd : RoundSpec} {tl : List RoundSpec}
    (k' : ℕ) (rest : List ℕ) (hBoundHd : k' + 1 ≤ Fintype.card hd.Chal)
    (hBoundsTl : ∀ rk ∈ tl.zip rest, rk.2 ≤ Fintype.card rk.1.Chal) (e : ℝ) :
    (e - knowledgeErrorProd (hd :: tl) ((k' + 1) :: rest)) /
        retainProb (hd :: tl) ((k' + 1) :: rest) =
      ((e - knowledgeErrorProd tl rest) / retainProb tl rest -
          (k' : ℝ) / Fintype.card hd.Chal) /
        (1 - (k' : ℝ) / Fintype.card hd.Chal) := by
  have hNpos : (0 : ℝ) < Fintype.card hd.Chal := Nat.cast_pos.mpr Fintype.card_pos
  have hkLtN : (k' : ℝ) < Fintype.card hd.Chal := by
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hBoundHd
  have hRne : retainProb tl rest ≠ 0 := (retainProb_pos tl rest hBoundsTl).ne'
  have hFne : (1 - (k' : ℝ) / Fintype.card hd.Chal) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hNpos).mpr hkLtN)).ne'
  simp only [knowledgeErrorProd, retainProb, Nat.add_sub_cancel]
  field_simp
  ring

/-- One-round unfolding of the tree-extraction success probability in terms of `detExtract`. -/
theorem treeExtract_prob_step {Resp : Type} {hd : RoundSpec} {tl : List RoundSpec}
    {k' : ℕ} {rest : List ℕ} (hLen : ((k' + 1) :: rest).length = (hd :: tl).length)
    {State : Type} (first : PMF (hd.Msg × State))
    (next : State → hd.Chal → InteractiveProver Resp tl)
    (check : AllMsgs (hd :: tl) → AllChals (hd :: tl) → Resp → Bool) :
    ((treeExtract hLen (.step State first next) check).map (fun x => x.1.isSome) true).toReal =
      ∑' p : hd.Msg × State, (first p).toReal *
        (((Probability.PMF.pi fun c : hd.Chal =>
          (treeExtract (Nat.succ.inj hLen) (next p.2 c)
            fun ms cs r => check (p.1, ms) (c, cs) r).map (summary (maxExtractRuns tl))).bind
          fun ω => (@PMF.uniformOfFintype (Fin (Fintype.card hd.Chal) ≃ hd.Chal) _
            ⟨(Fintype.equivFin hd.Chal).symm⟩).map fun π => detExtract (k' + 1) ω π).map
          Prod.fst true).toReal := by
  have hMap : (treeExtract hLen (.step State first next) check).map (fun x => x.1.isSome) =
      ((treeExtract hLen (.step State first next) check).map fun x => (x.1.isSome, x.2)).map
        Prod.fst := by
    rw [PMF.map_comp]
    rfl
  rw [hMap, treeExtract_round_map_eq_detExtract (Nat.succ.inj hLen) first next check, PMF.map_bind,
    PMF.bind_apply, ENNReal.tsum_toReal_eq fun p =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact tsum_congr fun _ => ENNReal.toReal_mul

/-- **Exact multi-round extraction probability theorem**: under `k_i ≤ |Chal_i|`, `treeExtract`
recovers an accepting `(k_1, ..., k_μ)` transcript tree with probability at least
`(ε - κ_tree) / (1 - κ_tree)`, where `κ_tree = 1 - ∏ (1 - (k_i - 1) / |Chal_i|)`. -/
theorem treeExtract_prob_ge_exact {Resp : Type} :
    ∀ {rs : List RoundSpec} {ks : List ℕ} (hLen : ks.length = rs.length),
      (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) →
      ∀ (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool),
        (P.acceptProb check - knowledgeErrorProd rs ks) / retainProb rs ks ≤
          ((treeExtract hLen P check).map (fun x => x.1.isSome) true).toReal
  | [], [], _, _, .done resp, check => by
    simp only [knowledgeErrorProd, retainProb, sub_self, sub_zero, div_one,
      InteractiveProver.acceptProb, InteractiveProver.run, treeExtract_done, PMF.map_comp,
      Function.comp_def]
    refine le_of_eq (congrArg (fun f => ((resp.map f) true).toReal) (funext fun x => by
      cases check PUnit.unit PUnit.unit x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some]))
  | hd :: tl, 0 :: rest, hLen, hBounds, .step State first next, check => by
    have hAcc : (InteractiveProver.step State first next).acceptProb check ≤ 1 :=
      toReal_apply_le_one _ _
    simp only [treeExtract_zero, PMF.map_comp, Function.comp_def, Option.isSome_some, PMF.map_apply,
      ↓reduceIte, PMF.tsum_coe, ENNReal.toReal_one]
    rw [div_le_one (retainProb_pos _ _ hBounds), knowledgeErrorProd]
    linarith
  | hd :: tl, (k' + 1) :: rest, hLen, hBounds, .step State first next, check => by
    classical
    have hLenTl : rest.length = tl.length := Nat.succ.inj hLen
    have hBoundHd : k' + 1 ≤ Fintype.card hd.Chal := hBounds (hd, k' + 1) List.mem_cons_self
    have hBoundsTl : ∀ rk ∈ tl.zip rest, rk.2 ≤ Fintype.card rk.1.Chal := fun rk hrk =>
      hBounds rk (List.mem_cons_of_mem _ hrk)
    have hNpos : (0 : ℝ) < Fintype.card hd.Chal := Nat.cast_pos.mpr Fintype.card_pos
    have hFacPos : 0 < 1 - (k' : ℝ) / Fintype.card hd.Chal := sub_pos.mpr ((div_lt_one hNpos).mpr
      (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hBoundHd))
    let chk (p : hd.Msg × State) (c : hd.Chal) ms cs r := check (p.1, ms) (c, cs) r
    let sub p c := treeExtract hLenTl (next p.2 c) (chk p c)
    let expFn p : ℝ := 𝔼 c : hd.Chal, (next p.2 c).acceptProb (chk p c)
    have hExpSumm : Summable fun p => (first p).toReal * expFn p :=
      ((summable_toReal first).mul_right 1).of_nonneg_of_le
        (fun p => mul_nonneg ENNReal.toReal_nonneg <|
          Finset.expect_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (fun p => mul_le_mul_of_nonneg_left
          ((Finset.expect_le_expect fun _ _ => toReal_apply_le_one _ _).trans_eq
            (Finset.expect_const Finset.univ_nonempty _))
          ENNReal.toReal_nonneg)
    rw [div_le_iff₀ (retainProb_pos _ _ hBounds), sub_le_iff_le_add', treeExtract_prob_step,
      InteractiveProver.acceptProb_step, mul_comm _ (retainProb _ _)]
    refine tsum_toReal_mul_le_affine_of_support first hExpSumm
      (((summable_toReal first).mul_right 1).of_nonneg_of_le
        (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun _ => mul_le_mul_of_nonneg_left (toReal_apply_le_one _ _) ENNReal.toReal_nonneg))
      fun p _ => ?_
    rw [← sub_le_iff_le_add', mul_comm (retainProb _ _), ← div_le_iff₀ (retainProb_pos _ _ hBounds),
      retainProb_cons_sub_div k' rest hBoundHd hBoundsTl]
    have hSub : (expFn p - knowledgeErrorProd tl rest) / retainProb tl rest ≤
        𝔼 c : hd.Chal, ((sub p c).map (fun x => x.1.isSome) true).toReal := by
      dsimp only [expFn]
      rw [div_le_iff₀ (retainProb_pos tl rest hBoundsTl), sub_le_iff_le_add',
        Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_le_iff₀ hNpos,
        add_mul, mul_comm _ (retainProb tl rest), mul_assoc, div_mul_cancel₀ _ hNpos.ne',
        mul_comm (knowledgeErrorProd tl rest)]
      have hSum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
        (sub_le_iff_le_add'.mp <| (div_le_iff₀ (retainProb_pos tl rest hBoundsTl)).mp <|
          treeExtract_prob_ge_exact hLenTl hBoundsTl (next p.2 c) (chk p c))
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, mul_comm _ (retainProb tl rest)] using hSum
    refine (div_le_div_of_nonneg_right (sub_le_sub_right hSub _) hFacPos.le).trans ?_
    simpa only [sub, PMF.map_comp, Function.comp_def, summary] using
      detExtract_pi_succ_prob_ge k' hBoundHd fun c =>
        (sub p c).map (summary (maxExtractRuns tl))

/-- **Additive product-form extraction lower bound**: under `k_i ≤ |Chal_i|`,
`ε - κ_tree ≤ Pr[TreeFound]`. -/
theorem treeExtract_prob_ge {Resp : Type} {rs : List RoundSpec} {ks : List ℕ}
    (hLen : ks.length = rs.length)
    (hBounds : ∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool) :
    P.acceptProb check - knowledgeErrorProd rs ks ≤
      ((treeExtract hLen P check).map (fun x => x.1.isSome) true).toReal := by
  have hRPos : 0 < retainProb rs ks := retainProb_pos rs ks hBounds
  have hRLe : retainProb rs ks ≤ 1 := retainProb_le_one rs ks hBounds
  by_cases hPos : 0 ≤ P.acceptProb check - knowledgeErrorProd rs ks
  · exact ((le_div_iff₀ hRPos).mpr (by nlinarith)).trans
      (treeExtract_prob_ge_exact hLen hBounds P check)
  · exact (le_of_not_ge hPos).trans ENNReal.toReal_nonneg

private theorem knowledgeErrorSum_ge_one_of_not_le :
    ∀ {rs : List RoundSpec} {ks : List ℕ},
      ¬ (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) → 1 ≤ knowledgeErrorSum rs ks
  | [], _, h => absurd (fun _ hmem => by simp only [List.zip_nil_left, List.not_mem_nil] at hmem) h
  | _ :: _, [], h => absurd (fun _ hmem => by
      simp only [List.zip_nil_right, List.not_mem_nil] at hmem) h
  | hd :: tl, k :: rest, h => by
    simp only [knowledgeErrorSum]
    by_cases hhd : k ≤ Fintype.card hd.Chal
    · have htl : ¬ (∀ rk ∈ tl.zip rest, rk.2 ≤ Fintype.card rk.1.Chal) := fun ht =>
        h fun rk hrk => by
          rcases List.mem_cons.mp (by simpa only [List.zip_cons_cons] using hrk) with rfl | hrk'
          · exact hhd
          · exact ht rk hrk'
      linarith [knowledgeErrorSum_ge_one_of_not_le htl,
        show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal by positivity]
    · have hOne : 1 ≤ ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal :=
        (one_le_div (Nat.cast_pos.mpr Fintype.card_pos)).mpr
          (by exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_of_not_ge hhd))
      have hTlNonneg : 0 ≤ knowledgeErrorSum tl rest := by
        clear h hhd hOne
        induction tl generalizing rest with
        | nil => simp only [knowledgeErrorSum, le_refl]
        | cons _ _ ih =>
          cases rest with
          | nil => simp only [knowledgeErrorSum, le_refl]
          | cons _ _ => simp only [knowledgeErrorSum]; exact add_nonneg (by positivity) (ih _)
      linarith

/-- **Unconditional additive extraction lower bound**: for arbitrary `(k_1, ..., k_μ)` (no
`k_i ≤ |Chal_i|` hypothesis required), `ε - ∑ (k_i - 1) / |Chal_i| ≤ Pr[TreeFound]`. -/
theorem treeExtract_prob_ge_sum {Resp : Type} {rs : List RoundSpec} {ks : List ℕ}
    (hLen : ks.length = rs.length)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool) :
    P.acceptProb check - knowledgeErrorSum rs ks ≤
      ((treeExtract hLen P check).map (fun x => x.1.isSome) true).toReal := by
  by_cases hBounds : ∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal
  · linarith [knowledgeErrorProd_le_sum rs ks hBounds, treeExtract_prob_ge hLen hBounds P check]
  · have hGe1 := knowledgeErrorSum_ge_one_of_not_le hBounds
    have hAccLe : P.acceptProb check ≤ 1 := toReal_apply_le_one _ _
    exact (show P.acceptProb check - knowledgeErrorSum rs ks ≤ 0 by linarith).trans
      ENNReal.toReal_nonneg

/-- **Markov-truncated worst-case extraction bound**: truncating `treeExtract` at hard run ceiling
`1 ≤ maxRuns` yields an accepting transcript tree with probability at least
`(ε - κ_tree) - K / maxRuns` (`K = ks.prod`). -/
theorem treeExtract_truncated_prob_ge {Resp : Type} {rs : List RoundSpec} {ks : List ℕ}
    (hLen : ks.length = rs.length)
    (hBounds : ∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool)
    {maxRuns : ℕ} (hM : 1 ≤ maxRuns) :
    P.acceptProb check - knowledgeErrorProd rs ks - (ks.prod : ℝ) / maxRuns ≤
      ((treeExtract hLen P check).toOuterMeasure
        {out | out.1.isSome = true ∧ out.2 ≤ maxRuns}).toReal := by
  let q := treeExtract hLen P check
  have hS : P.acceptProb check - knowledgeErrorProd rs ks ≤
      (q.toOuterMeasure {out | out.1.isSome = true}).toReal := by
    have hEq : (q.map (fun x => x.1.isSome)) true = q.toOuterMeasure {out | out.1.isSome = true} :=
      by rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
    rw [← hEq]
    exact treeExtract_prob_ge hLen hBounds P check
  have hMarkov := markov_truncation_nat_toReal q {out | out.1.isSome = true}
    (treeExtract_runs_summable hLen P check) (treeExtract_expected_runs_le hLen P check) hM
  have hSet : {out | out.1.isSome = true} ∩ {i | i.2 ≤ maxRuns} =
      {out : Option (TranscriptTree Resp rs ks) × ℕ | out.1.isSome = true ∧ out.2 ≤ maxRuns} := rfl
  rw [hSet] at hMarkov
  linarith

/-- **Half-loss Markov truncation corollary**: choosing `maxRuns ≥ 2 * K / ε` (for
`ε := P.acceptProb check - κ_tree > 0` and `1 ≤ maxRuns`) achieves worst-case truncated extraction
probability at least `ε / 2`. -/
theorem treeExtract_truncated_half_loss {Resp : Type} {rs : List RoundSpec} {ks : List ℕ}
    (hLen : ks.length = rs.length)
    (hBounds : ∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool)
    (hε0 : 0 < P.acceptProb check - knowledgeErrorProd rs ks)
    {maxRuns : ℕ} (hM : 1 ≤ maxRuns)
    (hcap : 2 * (ks.prod : ℝ) / (P.acceptProb check - knowledgeErrorProd rs ks) ≤ maxRuns) :
    (P.acceptProb check - knowledgeErrorProd rs ks) / 2 ≤
      ((treeExtract hLen P check).toOuterMeasure
        {out | out.1.isSome = true ∧ out.2 ≤ maxRuns}).toReal := by
  let q := treeExtract hLen P check
  have hS : P.acceptProb check - knowledgeErrorProd rs ks ≤
      (q.toOuterMeasure {out | out.1.isSome = true}).toReal := by
    have hEq : (q.map (fun x => x.1.isSome)) true = q.toOuterMeasure {out | out.1.isSome = true} :=
      by rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
    rw [← hEq]
    exact treeExtract_prob_ge hLen hBounds P check
  exact markov_truncation_half_loss q {out | out.1.isSome = true}
    (treeExtract_runs_summable hLen P check) hε0 hS
    (treeExtract_expected_runs_le hLen P check) hM hcap

/-! ## 4. Constructive `RelaxedSpecialSound` Composition -/

/-- A `μ`-round public-coin interactive protocol on instances `X`. -/
structure MultiRoundProtocol (X : Type) where
  /-- Sequence of public-coin rounds. -/
  rounds : List RoundSpec
  /-- Final prover response type after all challenges. -/
  Resp : Type
  /-- Deterministic verification predicate on `(instance, messages, challenges, response)`. -/
  verify : X → AllMsgs rounds → AllChals rounds → Resp → Bool

/-- A `TranscriptTree` is valid for protocol `proto`, branching vector `ks`, and instance `x` when
every root-to-leaf transcript passes `proto.verify x`. -/
@[expose] def MultiRoundProtocol.ValidTree {X : Type} (proto : MultiRoundProtocol X)
    (ks : List ℕ) (x : X) (t : TranscriptTree proto.Resp proto.rounds ks) : Prop :=
  t.AllAccept (proto.verify x)

/-- Constructive relaxed `ks`-tree special soundness with explicit extractor
`extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad`: every valid tree yields
either a witness `w` for `R x w` (`.inl w`) or a break `b` for `B x b` (`.inr b`). -/
@[expose] def RelaxedSpecialSound {X W Bad : Type} (R : X → W → Prop) (B : X → Bad → Prop)
    (proto : MultiRoundProtocol X) (ks : List ℕ)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad) : Prop :=
  ∀ (x : X) (t : TranscriptTree proto.Resp proto.rounds ks),
    proto.ValidTree ks x t →
      match extract x t with
      | .inl w => R x w
      | .inr b => B x b

/-- Run `treeExtract` and apply constructive `extract : X → TranscriptTree ... → W ⊕ Bad`. -/
@[expose] noncomputable def treeExtractWith {X W Bad : Type} (proto : MultiRoundProtocol X)
    {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad)
    (x : X) (P : InteractiveProver proto.Resp proto.rounds) : PMF (Option (W ⊕ Bad) × ℕ) :=
  (treeExtract hLen P (proto.verify x)).map fun (ot, cost) => (ot.map (extract x), cost)

/-- **Constructive relaxed special-soundness composition**: any `(some res, cost)` in the support
of `treeExtractWith` yields either a witness `w` with `R x w` or a break `b` with `B x b`. -/
theorem treeExtractWith_sound {X W Bad : Type} {R : X → W → Prop} {B : X → Bad → Prop}
    {proto : MultiRoundProtocol X} {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    {extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad}
    (hRel : RelaxedSpecialSound R B proto ks extract)
    (x : X) (P : InteractiveProver proto.Resp proto.rounds)
    {res : W ⊕ Bad} {cost : ℕ}
    (hw : (some res, cost) ∈ (treeExtractWith proto hLen extract x P).support) :
    match res with
    | .inl w => R x w
    | .inr b => B x b := by
  simp only [treeExtractWith, PMF.mem_support_map_iff] at hw
  obtain ⟨⟨ot, _⟩, hSupp, hEq⟩ := hw
  obtain ⟨hOpt, _⟩ := Prod.mk.inj hEq
  cases ot with
  | none => cases hOpt
  | some t =>
    simp only [Option.map_some, Option.some.injEq] at hOpt
    have h := hRel x t (treeExtract_sound hSupp)
    cases res with
    | inl w => rw [hOpt] at h; exact h
    | inr b => rw [hOpt] at h; exact h

/-- **Exact advantage bound for `treeExtractWith`**: `treeExtractWith` succeeds with probability at
least `(ε - κ_tree) / (1 - κ_tree)`. -/
theorem treeExtractWith_prob_ge_exact {X W Bad : Type}
    (proto : MultiRoundProtocol X) {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    (hBounds : ∀ rk ∈ proto.rounds.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad)
    (x : X) (P : InteractiveProver proto.Resp proto.rounds) :
    (P.acceptProb (proto.verify x) - knowledgeErrorProd proto.rounds ks) /
      (1 - knowledgeErrorProd proto.rounds ks) ≤
      ((treeExtractWith proto hLen extract x P).map (fun r => r.1.isSome) true).toReal := by
  have hMap : (treeExtractWith proto hLen extract x P).map (fun r => r.1.isSome) =
      (treeExtract hLen P (proto.verify x)).map (fun r => r.1.isSome) := by
    rw [treeExtractWith, PMF.map_comp]
    refine congrArg (fun f => PMF.map f (treeExtract hLen P (proto.verify x)))
      (funext fun ⟨ot, _⟩ => by cases ot <;> rfl)
  rw [hMap, show 1 - knowledgeErrorProd proto.rounds ks = retainProb proto.rounds ks by
    simp only [knowledgeErrorProd, sub_sub_cancel]]
  exact treeExtract_prob_ge_exact hLen hBounds P (proto.verify x)

/-- **Markov-truncated half-loss extraction bound for `treeExtractWith`**. -/
theorem treeExtractWith_truncated_half_loss {X W Bad : Type}
    (proto : MultiRoundProtocol X) {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    (hBounds : ∀ rk ∈ proto.rounds.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad)
    (x : X) (P : InteractiveProver proto.Resp proto.rounds)
    (hε0 : 0 < P.acceptProb (proto.verify x) - knowledgeErrorProd proto.rounds ks)
    {maxRuns : ℕ} (hM : 1 ≤ maxRuns)
    (hcap : 2 * (ks.prod : ℝ) /
      (P.acceptProb (proto.verify x) - knowledgeErrorProd proto.rounds ks) ≤ maxRuns) :
    (P.acceptProb (proto.verify x) - knowledgeErrorProd proto.rounds ks) / 2 ≤
      ((treeExtractWith proto hLen extract x P).toOuterMeasure
        {out | out.1.isSome = true ∧ out.2 ≤ maxRuns}).toReal := by
  let S : Set (Option (TranscriptTree proto.Resp proto.rounds ks) × ℕ) :=
    {out | out.1.isSome = true ∧ out.2 ≤ maxRuns}
  let T : Set (Option (W ⊕ Bad) × ℕ) := {out | out.1.isSome = true ∧ out.2 ≤ maxRuns}
  have hSub : S ⊆ (fun r : Option (TranscriptTree proto.Resp proto.rounds ks) × ℕ =>
      (r.1.map (extract x), r.2)) ⁻¹' T := fun ⟨ot, _⟩ ⟨hSome, hLe⟩ => by
    cases ot with
    | none => simp only [Option.isSome_none, Bool.false_eq_true] at hSome
    | some _ => exact ⟨by simp only [Option.map_some, Option.isSome_some], hLe⟩
  have hReal : ((treeExtract hLen P (proto.verify x)).toOuterMeasure S).toReal ≤
      ((treeExtractWith proto hLen extract x P).toOuterMeasure T).toReal := by
    rw [treeExtractWith, PMF.toOuterMeasure_map_apply]
    exact toOuterMeasure_toReal_mono _ hSub
  exact (treeExtract_truncated_half_loss hLen hBounds P (proto.verify x) hε0 hM hcap).trans hReal

-- Concrete non-vacuous `0 < κ_tree < ε < 1` witness: `Fin 4` challenges with `k = 2` and a prover
-- accepting on `{1, 2, 3} ⊂ Fin 4`, giving `κ_tree = 1/4 < ε = 3/4 < 1`, exact lower bound `2/3`,
-- and Markov-truncated `maxRuns = 8` bound `1/4 ≤ Pr[isSome ∧ cost ≤ 8]`.
private example :
    let r : RoundSpec := ⟨PUnit, Fin 4⟩
    let P : InteractiveProver Bool [r] :=
      .step PUnit (PMF.pure (PUnit.unit, PUnit.unit)) fun _ _ => .done (PMF.pure false)
    let check : AllMsgs [r] → AllChals [r] → Bool → Bool := fun _ cs _ => decide (cs.1 ≠ 0)
    knowledgeErrorProd [r] [2] = 1 / 4 ∧ P.acceptProb check = 3 / 4 ∧
    (2 : ℝ) / 3 ≤
      ((treeExtract (rfl : [2].length = [r].length) P check).map
        (fun x => x.1.isSome) true).toReal ∧
    (1 : ℝ) / 4 ≤
      ((treeExtract (rfl : [2].length = [r].length) P check).toOuterMeasure
        {out | out.1.isSome = true ∧ out.2 ≤ 8}).toReal := by
  intro r P check
  have hκ : knowledgeErrorProd [r] [2] = 1 / 4 := by
    simp only [knowledgeErrorProd, retainProb, r, Fintype.card_fin]; norm_num
  have hε : P.acceptProb check = 3 / 4 := by
    rw [InteractiveProver.acceptProb_step, tsum_fintype]
    dsimp only [r]
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Fintype.expect_eq_sum_div_card]
    have hTerm : ∀ c : Fin 4, (InteractiveProver.done (PMF.pure false)).acceptProb
        (fun ms cs resp => check (PUnit.unit, ms) (c, cs) resp) = if c = 0 then 0 else 1 :=
      fun c => by
        simp only [InteractiveProver.acceptProb, InteractiveProver.run, PMF.pure_map,
          PMF.pure_apply, check]
        by_cases hc : c = 0
        · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte,
            ENNReal.toReal_zero]
        · simp only [hc, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, ENNReal.toReal_one]
    simp_rw [show (default : PUnit) = PUnit.unit from rfl, hTerm]
    simp only [Fin.sum_univ_four, Fintype.card_fin]
    norm_num
  have hBounds : ∀ rk ∈ [r].zip [2], rk.2 ≤ Fintype.card rk.1.Chal := by
    intro rk hrk
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false] at hrk
    subst hrk
    simp only [r, Fintype.card_fin]
    decide
  have hEx := treeExtract_prob_ge_exact (rfl : [2].length = [r].length) hBounds P check
  have hRet : retainProb [r] [2] = 1 - 1 / 4 := by
    simp only [retainProb, r, Fintype.card_fin]; norm_num
  have hTrunc := treeExtract_truncated_half_loss (rfl : [2].length = [r].length) hBounds P check
    (by rw [hε, hκ]; norm_num) (maxRuns := 8) (by decide)
    (by rw [hε, hκ]; norm_num [List.prod_cons, List.prod_nil])
  rw [hκ, hε, hRet] at hEx
  rw [hκ, hε] at hTrunc
  refine ⟨hκ, hε, (by norm_num : (2 : ℝ) / 3 = (3 / 4 - 1 / 4) / (1 - 1 / 4)) ▸ hEx,
    (by norm_num : (1 : ℝ) / 4 = (3 / 4 - 1 / 4) / 2) ▸ hTrunc⟩

end Cslib.Crypto.Protocols.TreeSpecialSound
