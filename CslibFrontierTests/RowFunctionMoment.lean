/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
-- upstream: candidate

import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.ActualMoment

/-! The moment bound for a general row function: the bins of the copies get one constant, chosen
before the bin, the copy, the scales and the rate, for concrete polynomial cutoffs. -/

namespace RowFunctionMomentTests

open Matrix Matrix.FourthRootHierarchyParams.NormalizedRow
  Matrix.HierarchyParams.H4RankEnvironment.NormalizedMoments
open Finset Cslib Cslib.RowCompression Matrix.HierarchyParams.H4RankEnvironment

/-- The bins with polynomial cutoffs are row functions with the same constants. -/
private theorem bins (HP : FourthRootHierarchyParams 16 1 16 32 8) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ L : ℝ, ∀ (b : ℕ → ℝ) (f : ℝ) (i : ℕ) (j : Fin (HP.m + 1)), 0 < f →
      (∀ i, 0 < b i) → (∀ i, b i = 16 * b (i + 1)) → b i ≤ 256 * f →
      RowFunction (entryOutput HP (boundedRoutedBinCutoff (polynomialSwitch4 (1 / 2) 1) b 8 i
        fun w => copyFraction (fun t => HP.χ (t / f)) HP.m w j) ζ) (1 / 2) HP.η₂ HP.η
        (max 8 16) (2 * (1 + max 8 16)) L := by
  obtain ⟨K₁, h₁⟩ := exists_lipschitzWith_polynomialSwitch4_root (1 / 2) 1
  obtain ⟨K₂, h₂⟩ := exists_lipschitzWith_one_sub_polynomialSwitch4_root (1 / 2) 1
  obtain ⟨⟨K₃, h₃⟩, _⟩ := HP.cutoff_roots HP.χ (by simp)
  have hle {F : ℝ → ℝ} {K : NNReal} (h : LipschitzWith K F) (hK : K ≤ K₁ + K₂ + K₃) (s t : ℝ) :
      |F s - F t| ≤ ((K₁ + K₂ + K₃ : NNReal) : ℝ) * |s - t| := by
    simpa only [Real.dist_eq] using (h.weaken hK).dist_le_mul s t
  exact exists_copyBin_rowFunction HP hζ (by norm_num) (by norm_num) (NNReal.coe_nonneg _)
    (by norm_num) (polynomialSwitch4_nonneg _ _) (polynomialSwitch4_le_one _ _)
    (fun t ht => polynomialSwitch4_of_le (by norm_num) ht)
    (fun t ht => polynomialSwitch4_of_ge (by norm_num) ht)
    (hle h₁ (by rw [add_assoc]; exact le_self_add)) (hle h₂ (by
      rw [add_right_comm]; exact le_add_self)) (hle h₃ le_add_self)

open Classical in
/-- One constant bounds the moments of all bins of all copies, from the first mean and noise. -/
example (HP : FourthRootHierarchyParams 16 1 16 32 8) {ζ scale η M : ℝ} (hζ : 0 < ζ)
    (hs : 0 < scale) (hscale : scale ≤ HP.η) (hsmall : ζ ≤ scale / 2)
    (hcap : scale ≤ max 8 16 / 10000)
    (hM : 0 ≤ M) (hη : 0 < η) (hηs : η ≤ scale) (hη1 : η ≤ 1) :
    ∃ C : ℝ, ∀ (b : ℕ → ℝ) (f : ℝ) (i : ℕ) (j : Fin (HP.m + 1)), 0 < f →
      (∀ i, 0 < b i) → (∀ i, b i = 16 * b (i + 1)) → b i ≤ 256 * f →
      ∀ (P J : ℕ) [Fact P.Prime] (s t : Fin J), t ≠ s → ∀ (D : ZMod P), D ≠ 0 →
      ∀ (Hz : Horizon P) (k : ℕ), k ≤ Hz.maxExponent →
      ∀ G q : Matrix (ZMod P) (ZMod P) ℝ, (∀ x y, 0 ≤ G x y) → (∀ x, ∑ y, G x y ≤ M) →
      (∀ x y, q x y ∈ Set.Icc 0 1) → (∀ x y, G x y / rate k ≤ 1 / 4 → q x y = 0) →
      ∀ ε : ℝ, 0 ≤ ε → ∀ (Δ : Environment P J → ZMod P → ℕ → ZMod P → Fin 2 → ℝ)
        (B : Fin 2 → Matrix (ZMod P) (ZMod P) ℝ), (∀ ν x y, 0 ≤ B ν x y) →
      (∀ ν i, i < 1 → ∀ x y, |actualClippedMean s t P (side P k) (side P k) D [] [] k G q ζ Δ
        (fun _ _ _ _ => 0) ν i x y| ≤ B ν x y * 2 ^ dyadicSlack 1 i) →
      (∀ ν : Fin 2, rowNormPow 4 P 1 (retainedMask s P D []) (retainedMask t (side P k) D [])
        (fun _ x y => B ν x y) ≤ ε ^ 4) →
      (∀ ν i, i < 1 → rowNormPow 4 P 1 (retainedMask s P D [])
        (retainedMask t (side P k) D []) (actualNoiseEntry s t P (side P k) (side P k) D [] []
          k G Δ (fun _ _ _ _ => 0) ν i) ≤ (ε * (1 / 64 : ℝ) ^ dyadicSlack 1 i) ^ 4) →
      (∀ i σ x y, ¬retainedMask t (side P k) D [] σ y →
        actualPrefix Δ (fun _ _ _ _ => 0) i σ x y 1 = 0) →
      rowNormPow 4 P 1 (retainedMask s P D []) (retainedMask t (side P k) D [])
        (fun σ x y => stateRootError (entryOutput HP
            (boundedRoutedBinCutoff (polynomialSwitch4 (1 / 2) 1) b 8 i
              fun w => copyFraction (fun t => HP.χ (t / f)) HP.m w j) ζ)
          {z | retainedMask t (side P k) D [] σ z} HP.K
          (iterate {z | retainedMask t (side P k) D [] σ z} (compatibleCapacity HP.K 1)
            (fun _ => HP.K) (dyadicFloor η 1) (Δ σ x) ⟨0, fun _ _ => 0⟩ 1)
          ⟨0, twoSignalTarget t (side P k) D [] k G q ζ σ x⟩ y) ≤ C * ε ^ 4 := by
  obtain ⟨L, hL⟩ := bins HP hζ
  obtain ⟨C, _, hC⟩ := rowFunction_fourth_moment (e := 1 / 2) (g := HP.η₂) (L := L) (τ := 1 / 4)
    (R₀ := 2 * (1 + max 8 16)) (rank_pos HP) hs hscale (by rwa [abs_of_pos hζ]) hcap hM hη hηs
    hη1 (by linarith)
  refine ⟨C, fun b f i j hf hb hbq hbf P J _ s t hst D hD Hz k hk G q hG hmass hq hq0 ε hε Δ B
    hB hμ hrow hnoise hzero => ?_⟩
  exact hC (hL b f i j hf hb hbq hbf) P J s t hst P (side P k) D hD [] [] Hz k hk le_rfl G q hG
    hmass hq hq0 P 1 ε (by positivity) hε 1 one_pos (compatibleCapacity HP.K 1)
    (fun i _ => (compatibleCapacity_bounds HP.K 1 i).1)
    (fun i _ => (compatibleCapacity_bounds HP.K 1 i).2) Δ (fun _ _ _ _ => 0) B hB hμ
    (fun ν => by simpa only [ite_self] using hrow ν)
    (fun ν i hi => by simpa only [ite_self] using hnoise ν i hi) hzero

end RowFunctionMomentTests
