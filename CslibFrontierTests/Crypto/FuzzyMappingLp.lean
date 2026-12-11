/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.FuzzyMapping.LpThreshold
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for General-`L_p` Additive-Share Threshold `FuzzyMapping`

Concrete non-vacuity witness `witness_vbp24_L2_d2_delta2` for [vanBaarsenPu2024] at
`p = 2, d = 2, δ = 2, δ ^ 2 = 4, M = 101, B = 6, Y = ZMod 17`:

* `R = [(0, 0), (5, 0)]` is strictly `2 * δ`-separated (`dist^2 = 25 > 16`), so `L_2` balls around
  the centers are pairwise disjoint.
* `S = [(1, 1), (2, 2)]` gives `fuzzyInter = {0}` (`dist^2((1, 1), (0, 0)) = 2 ≤ 4`,
  `dist^2((2, 2), (0, 0)) = 8 > 4`, `dist^2((2, 2), (5, 0)) = 13 > 4`).
* Correctness failure and sender-privacy simulation distance are both `≤ 4 / 17 < 1`, `OPRF2`
  receiver privacy holds identically (`dist = 0`), and `M = 72 = 2 * 6 ^ 2` witnesses wraparound
  false matching (`lp_wraparound_false_match`).
-/

public section

namespace CslibFrontierTests.Crypto.FuzzyMappingLp

open Cslib.Crypto.Protocols.FuzzyPSI
open scoped Cslib.Probability.PMF

private def witnessR : Fin 2 → Fin 2 → Fin 6 := ![ ![(0 : Fin 6), 0], ![(5 : Fin 6), 0] ]
private def witnessS : Fin 2 → Fin 2 → Fin 6 := ![ ![(1 : Fin 6), 1], ![(2 : Fin 6), 2] ]

private theorem witness_sep : IsSeparatedBox 2 2 witnessR := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem witness_inter_eq : fuzzyInter (boxBall 2 2) witnessR witnessS = {0} := by
  ext i
  fin_cases i <;>
    simp only [fuzzyInter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, by change distLpPow 2 _ _ ≤ 4; decide⟩⟩
  · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rintro ⟨j, hj⟩
    fin_cases j
    · exact absurd hj (by change ¬ distLpPow 2 _ _ ≤ 4; decide)
    · exact absurd hj (by change ¬ distLpPow 2 _ _ ≤ 4; decide)

/-- Concrete non-vacuity witness for van Baarsen–Pu (EUROCRYPT '24) at `p = 2, d = 2, δ = 2`,
`δ ^ 2 = 4, M = 101, B = 6, Y = ZMod 17`. -/
theorem witness_vbp24_L2_d2_delta2 :
    let R : Fin 2 → Fin 2 → Fin 6 := ![ ![(0 : Fin 6), 0], ![(5 : Fin 6), 0] ]
    let S : Fin 2 → Fin 2 → Fin 6 := ![ ![(1 : Fin 6), 1], ![(2 : Fin 6), 2] ]
    let fm := vbp24LpFuzzyMapping 2 2 6 101 2 2 (ZMod 17)
    let inter := fuzzyInter (boxBall 2 2) R S
    let matchIdx : Fin 2 → Fin 2 := fun _ ↦ 0
    let dh := dhOPRF2ExactFuzzyMapping (nR := 2) (q := 17) (X := Fin 2 → Fin 6)
      (1 : ZMod 17) (fun v ↦ ((v 0 : ℕ) : ZMod 17))
    Pairwise (fun i j ↦ Disjoint (ballLp 2 2 (toIntVec (R i))) (ballLp 2 2 (toIntVec (R j)))) ∧
    distLpPow 2 (toIntVec (S 0)) (toIntVec (R 0)) = 2 ∧
    distLpPow 2 (toIntVec (S 1)) (toIntVec (R 0)) = 8 ∧
    distLpPow 2 (toIntVec (S 1)) (toIntVec (R 1)) = 13 ∧
    inter = {0} ∧
    ((psiOutputDist fm R S).toOuterMeasure {out | out ≠ inter}).toReal ≤ (4 : ℝ) / 17 ∧
    dist (psiRealReceiverJoint fm R S) (psiIdealReceiverJoint fm R inter matchIdx) ≤
      (4 : ℝ) / 17 ∧
    ((4 : ℝ) / 17 < 1) ∧
    (∃ x y : Fin 2 → ℤ, (∀ i : Fin 2, (x i - y i).natAbs ≤ 6) ∧
      x ∉ ballLp 2 2 y ∧ (distLpPowMod 72 2 x y).val ≤ 2 ^ 2) ∧
    dist (psiSenderView dh R S) (psiSenderView dh S S) = 0 := by
  intro R S fm inter matchIdx dh
  have hM : 2 * (6 - 1) ^ 2 < 101 := by norm_num
  have hcorr := vbp24LpFuzzyMapping_consistent (nR := 2) (δ := 2) (Y := ZMod 17) (by omega) hM
  have hout := vbp24LpFuzzyMapping_outOfBallUniform (nR := 2) (δ := 2) (Y := ZMod 17) hM
  have hsep : IsSeparatedBox 2 2 R := witness_sep
  have hinter : inter = {0} := witness_inter_eq
  have hpsi_corr :
      ((psiOutputDist fm R S).toOuterMeasure {out | out ≠ inter}).toReal ≤ (4 : ℝ) / 17 :=
    (fuzzyPSI_of_fuzzyMapping_correct fm (boxBall 2 2) (IsSeparatedBox 2 2)
      (le_refl 0) (le_refl 0) hcorr hout hsep S).trans_eq (by rw [ZMod.card]; norm_num)
  have hS_inj : Function.Injective S := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrFun hij 0) (by decide)
  have hmatch : ∀ i, i ∈ inter → S i ∈ boxBall 2 2 (R (matchIdx i)) := by
    intro i hi
    rw [hinter, Finset.mem_singleton] at hi
    subst hi
    change distLpPow 2 (toIntVec (S 0)) (toIntVec (R 0)) ≤ 2 ^ 2
    decide
  have hpsi_sim :
      dist (psiRealReceiverJoint fm R S) (psiIdealReceiverJoint fm R inter matchIdx) ≤
        (4 : ℝ) / 17 :=
    (fuzzyPSI_of_fuzzyMapping_sender_private fm (boxBall 2 2) (IsSeparatedBox 2 2)
      (le_refl 0) hcorr hout hsep hS_inj matchIdx hmatch).trans_eq (by rw [ZMod.card]; norm_num)
  have hwrap : ∃ x y : Fin 2 → ℤ, (∀ i : Fin 2, (x i - y i).natAbs ≤ 6) ∧
      x ∉ ballLp 2 2 y ∧ (distLpPowMod 72 2 x y).val ≤ 2 ^ 2 := by
    rcases lp_wraparound_false_match (d := 2) (p := 2) (maxDiff := 6) (δ := 2) (by norm_num) with
      ⟨x, y, hb, hnot, hmod, _⟩
    exact ⟨x, y, hb, hnot, hmod⟩
  have hpriv := dhOPRF2ExactFuzzyMapping_receiver_private (nR := 2) (q := 17)
    (X := Fin 2 → Fin 6) (g := (1 : ZMod 17)) (fun z ↦ ⟨z, by simp⟩)
    (fun v ↦ ((v 0 : ℕ) : ZMod 17))
  have hdh : dist (psiSenderView dh R S) (psiSenderView dh S S) = 0 :=
    le_antisymm
      (fuzzyPSI_of_fuzzyMapping_receiver_private _ (fun _ ↦ True) hpriv trivial trivial S)
      dist_nonneg
  exact ⟨disjoint_ballLp_of_separated (by omega : 1 ≤ 2) (fun j ↦ toIntVec (R j)) hsep,
    by decide, by decide, by decide, hinter, hpsi_corr, hpsi_sim, by norm_num, hwrap, hdh⟩

end CslibFrontierTests.Crypto.FuzzyMappingLp
