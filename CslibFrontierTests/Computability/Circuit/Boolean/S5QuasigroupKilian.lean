/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.S5QuasigroupKilian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# External-Client Tests & Matched Controls for `S5QuasigroupKilian` and `SymmetricTranspositionGap`

Verifies every headline theorem of `CslibFrontier.Foundations.GroupTheory.SymmetricTranspositionGap`
and `CslibFrontier.Computability.Circuit.Boolean.S5QuasigroupKilian` through ordinary `import`
(no `import all`), including:

1. Exact sharpness of the `S_n` transposition spectral gap `2 / (n - 1)` on `S_4` (`n = 4`) via
   the centered point-indicator test function `h(x) = if x 0 = 0 then 3 else -1`.
2. Non-triviality of `psiBal`, missing mass `defectDist (swap 0 1) = 0`, positive mass
   `defectDist (swap 2 3) = 1 / 10`, and exact single-step sign annihilation `T_μ(sgn) = 0`.
3. Strict separation between twisted exponential mixing (`dist < 119 / 120` at `m = 26`) and the
   untwisted Kilian control (frozen at `dist = 119 / 120`).
4. Concrete `L²` contraction witness for `kilianAvg phiStar` (`l2Inner phiStar phiStar = 1`).
5. Concrete `m`-wise independence (`J = {0, 1}`, unique completion count `1`), all-subset sign
   orthogonality, Albert non-isotopy on `H = S5`, identity-padding projection, `Γ ≤ A₁₂₀` with
   `|Γ| ≥ 960`, and untwisted Kilian marginal uniformity.
6. `#guard_msgs (whitespace := lax) in #print axioms` standard-axiom verification on all headline
   theorems.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.S5QuasigroupKilian

open Equiv Finset Cslib Cslib.SymmetricTranspositionGap Cslib.S5QuasigroupKilian
open Cslib.Probability.PMF

/-! ### 1. Sharpness of `SymmetricTranspositionGap` on `S_4` (`n = 4`) -/

/-- The centered indicator `x ↦ if x 0 = 0 then 3 else -1` on `S₄` sums to `0`. -/
theorem fin4_indicator_sum_zero :
    ∑ x : Perm (Fin 4), (if x 0 = 0 then (3 : ℝ) else -1) = 0 := by
  have h1 : (univ.filter fun x : Perm (Fin 4) => x 0 = 0).card = 6 := by decide
  have h2 : (univ.filter fun x : Perm (Fin 4) => ¬x 0 = 0).card = 18 := by decide
  rw [Finset.sum_ite, sum_const, sum_const, h1, h2, nsmul_eq_mul, nsmul_eq_mul]
  norm_num

/-- Non-vacuous instantiation of `avg_swapDirichlet_ge` on `S₄` (`n = 4`, gap `2 / 3`):
the centered point indicator achieves `l2Inner = 3` and `2 ≤ avg swapDirichlet`. -/
theorem fin4_avg_swapDirichlet_ge_two :
    (2 : ℝ) ≤ (2 / ((4 : ℝ) * ((4 : ℝ) - 1))) *
      ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j),
        swapDirichlet (swap i j) (fun x : Perm (Fin 4) => if x 0 = 0 then (3 : ℝ) else -1) := by
  have hgap := avg_swapDirichlet_ge (n := 4) (by decide) fin4_indicator_sum_zero
  have hl2 : l2Inner (fun x : Perm (Fin 4) => if x 0 = 0 then (3 : ℝ) else -1)
      (fun x : Perm (Fin 4) => if x 0 = 0 then (3 : ℝ) else -1) = 3 := by
    have hcard : (Fintype.card (Perm (Fin 4)) : ℝ) = 24 := by norm_num [Fintype.card_perm]
    have h1 : (univ.filter fun x : Perm (Fin 4) => x 0 = 0).card = 6 := by decide
    have h2 : (univ.filter fun x : Perm (Fin 4) => ¬x 0 = 0).card = 18 := by decide
    simp only [l2Inner, convInner, hcard, star_trivial]
    have hpt (x : Perm (Fin 4)) :
        (if x 0 = 0 then (3 : ℝ) else -1) * (if x 0 = 0 then (3 : ℝ) else -1) =
          if x 0 = 0 then 9 else 1 := by split_ifs <;> norm_num
    simp_rw [hpt]
    rw [Finset.sum_ite, sum_const, sum_const, h1, h2, nsmul_eq_mul, nsmul_eq_mul]
    norm_num
  rw [hl2] at hgap
  norm_num at hgap ⊢
  exact hgap

/-! ### 2. Non-triviality of `psiBal`, exact `defectDist` masses, and sign annihilation -/

/-- `psiBal` fixes `1` and moves `swap 0 4`. -/
theorem psiBal_nontrivial : psiBal 1 = 1 ∧ psiBal (swap 0 4) ≠ swap 0 4 := by decide

/-- `defectDist` vanishes on the excluded transposition `(0 1)` and equals `1 / 10` on `(2 3)`. -/
theorem defectDist_point_masses :
    defectDist (swap 0 1) = 0 ∧ defectDist (swap 2 3) = 1 / 10 := by
  have h01 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 0 1).card = 0 := by decide
  have h23 : (univ.filter fun u : S5 => psiBal u * u⁻¹ = swap 2 3).card = 12 := by decide
  constructor <;> simp only [defectDist, h01, h23] <;> norm_num

/-- Single-step sign annihilation witness: `T_μ(sgn)(1) = 0`. -/
theorem defectDist_kills_sign_at_one :
    groupConv defectDist (fun y => ((Perm.sign y : ℤ) : ℝ)) 1 = 0 :=
  groupConv_defectDist_sign 1

/-! ### 3. Twisted Mixing vs Untwisted Control & `L²` Contraction -/

/-- Strict quantitative separation between twisted `Q_{ψ_bal}` and untwisted `wordProd` at
`m = 26` (word length `27`): `kilianQPsiPMF` mixes below `11 / 20 < 119 / 120`, whereas untwisted
`wordProd` stays frozen at `119 / 120`. -/
theorem twisted_beats_untwisted_at_m26 (σ : Fin 27 → S5) :
    dist (kilianQPsiPMF σ) (uniformOfFintype S5) <
      dist ((uniformOfFintype (Fin 26 → S5)).map fun r => wordProd (kilianAct r σ))
        (uniformOfFintype S5) := by
  rw [dist_kilian_wordProd_uniform σ]
  have h := kilian_qPsi_mixing (by decide : 1 ≤ 26) σ
  have hsqrt : Real.sqrt 119 < 11 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpow : (41 / 45 : ℝ) ^ 25 < 1 / 10 := by norm_num
  have hpos : (0 : ℝ) < (41 / 45 : ℝ) ^ 25 := by positivity
  calc dist (kilianQPsiPMF σ) (uniformOfFintype S5)
      ≤ Real.sqrt 119 / 2 * (41 / 45 : ℝ) ^ 25 := h
    _ < (11 / 2) * (41 / 45 : ℝ) ^ 25 := by nlinarith
    _ < 119 / 120 := by linarith

/-- `phiStar` is a `±1`-valued balanced observable with `l2Inner phiStar phiStar = 1`. -/
theorem l2Inner_phiStar_self : l2Inner phiStar phiStar = 1 := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by norm_num [Fintype.card_perm]
  have hsq (u : S5) : phiStar u * phiStar u = 1 := by
    simp only [phiStar, phi0]; split_ifs <;> norm_num
  simp only [l2Inner, convInner, hcard, star_trivial, hsq, sum_const, card_univ, nsmul_eq_mul]
  norm_num

/-- Concrete `L²` contraction witness for `K_{φ̃_*}` at `m = 2` (word length `3`):
`𝔼_σ [K_{φ̃_*}(σ)²] ≤ (41 / 45)²`. -/
theorem kilianAvg_phiStar_l2_m2 :
    (∑ σ : Fin 3 → S5, (kilianAvg phiStar σ) ^ 2) / (Fintype.card (Fin 3 → S5) : ℝ) ≤
      (41 / 45 : ℝ) ^ 2 := by
  have h := kilianAvg_l2_sq_le (m := 2) (by decide) sum_phiStar_eq_zero
  rw [l2Inner_phiStar_self, mul_one, show 2 - 1 = 1 from rfl, pow_one] at h
  exact h

/-! ### 4. `m`-wise Independence, Sign Orthogonality, Non-Isotopy, `Γ`, Padding, & RSR Control -/

/-- Exact `2`-wise independence witness at `m = 2`: fixing coordinates `{0, 1}` leaves a unique
completion `σ 2` hitting any target `y : S₅`. -/
theorem qPsi_m2_unique_completion (y : S5) (τ : Fin 3 → S5) :
    (univ.filter fun σ : Fin 3 → S5 =>
      qPsi σ = y ∧ ∀ i ∈ ({0, 1} : Finset (Fin 3)), σ i = τ i).card = 1 := by
  have h := card_filter_qPsi_and_restrict_eq (m := 2) ({0, 1} : Finset (Fin 3)) (by decide) y τ
  simpa only [show ({0, 1} : Finset (Fin 3)).card = 2 by decide, Nat.sub_self, pow_zero] using h

/-- Concrete sign-product orthogonality at `m = 2` against full parity `∏ i : Fin 3, sgn(σ i)`. -/
theorem phiStar_orthogonal_full_parity_m2 :
    ∑ σ : Fin 3 → S5, phiStar (qPsi σ) * (∏ i : Fin 3, ((Perm.sign (σ i) : ℤ) : ℝ)) = 0 :=
  sum_phiStar_qPsi_mul_prod_sign_eq_zero (m := 2) (by decide) univ

/-- Non-vacuous instantiation of Albert's non-isotopy theorem on `H = S5` (`m = 2`):
`qPsi` does not agree with standard ternary multiplication `σ 0 * σ 1 * σ 2`. -/
theorem qPsi_ne_ternary_prod :
    ∃ σ : Fin 3 → S5, qPsi σ ≠ σ 0 * σ 1 * σ 2 := by
  obtain ⟨σ, hσ⟩ := qPsi_not_group_isotopic (H := S5) (m := 2) (by decide)
    (fun _ => Equiv.refl S5) (Equiv.refl S5)
  refine ⟨σ, fun h => hσ ?_⟩
  simp only [Equiv.refl_apply, List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  exact h

/-- Concrete identity-padding projection witness on a 2-element word `![swap 0 4, swap 1 2]`. -/
theorem qPsi_padId_witness :
    let σ : Fin 2 → S5 := ![swap 0 4, swap 1 2]
    qPsi (padId σ) = swap 0 4 * swap 1 2 := by
  intro σ
  rw [qPsi_padId_eq_wordProd σ]
  rfl

/-- Combined transition subgroup witness: `Γ ≤ A₁₂₀` and `960 ≤ |Γ|`. -/
theorem transitionGroup_witness :
    transitionGroup ≤ alternatingGroup S5 ∧ 960 ≤ Nat.card transitionGroup :=
  ⟨transitionGroup_le_alternatingGroup, card_transitionGroup_ge⟩

/-- Untwisted RSR marginal-uniformity witness omitting coordinate `1` at `m = 2`. -/
theorem kilianAct_omit_middle_bijective :
    Function.Bijective
      (fun r : Fin 2 → S5 => fun i : Fin 2 => kilianAct r (fun _ => 1) ((1 : Fin 3).succAbove i)) :=
  kilianAct_omit_bijective (m := 2) (fun _ => 1) 1

/-! ### 5. Standard-Axiom Audits (`#guard_msgs`) -/

/-- info: 'Cslib.SymmetricTranspositionGap.sum_swap_inner_le' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_swap_inner_le

/-- info: 'Cslib.SymmetricTranspositionGap.sum_swapDirichlet_ge' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_swapDirichlet_ge

/-- info: 'Cslib.SymmetricTranspositionGap.avg_swapDirichlet_ge' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms avg_swapDirichlet_ge

/-- info: 'Cslib.S5QuasigroupKilian.groupConv_defectDist_sign' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms groupConv_defectDist_sign

/-- info: 'Cslib.S5QuasigroupKilian.rayleigh_defectDist_le' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rayleigh_defectDist_le

/-- info: 'Cslib.S5QuasigroupKilian.l2Inner_groupConv_defectDist_le' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l2Inner_groupConv_defectDist_le

/-- info: 'Cslib.S5QuasigroupKilian.kilian_qPsi_mixing' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kilian_qPsi_mixing

/-- info: 'Cslib.S5QuasigroupKilian.kilianAvg_l2_sq_le' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kilianAvg_l2_sq_le

/-- info: 'Cslib.S5QuasigroupKilian.qPsi_update_bijective' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qPsi_update_bijective

/-- info: 'Cslib.S5QuasigroupKilian.card_filter_qPsi_and_restrict_eq' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_filter_qPsi_and_restrict_eq

/-- info: 'Cslib.S5QuasigroupKilian.sum_phiStar_qPsi_mul_prod_sign_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_phiStar_qPsi_mul_prod_sign_eq_zero

/-- info: 'Cslib.S5QuasigroupKilian.qPsi_not_group_isotopic' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qPsi_not_group_isotopic

/-- info: 'Cslib.S5QuasigroupKilian.transitionGroup_le_alternatingGroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transitionGroup_le_alternatingGroup

/-- info: 'Cslib.S5QuasigroupKilian.card_transitionGroup_ge' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_transitionGroup_ge

/-- info: 'Cslib.S5QuasigroupKilian.qPsi_padId_eq_wordProd' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qPsi_padId_eq_wordProd

/-- info: 'Cslib.S5QuasigroupKilian.wordProd_kilianAct' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wordProd_kilianAct

/-- info: 'Cslib.S5QuasigroupKilian.dist_kilian_wordProd_uniform' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dist_kilian_wordProd_uniform

/-- info: 'Cslib.S5QuasigroupKilian.kilianAct_omit_bijective' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kilianAct_omit_bijective

end CslibFrontierTests.S5QuasigroupKilian
