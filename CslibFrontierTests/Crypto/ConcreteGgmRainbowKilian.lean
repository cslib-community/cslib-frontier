/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.GenericGroup.Concrete
public import CslibFrontier.Crypto.Computational.Kilian.MicaliConcrete
public import CslibFrontier.Crypto.Computational.Kilian.Concrete
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-! # Concrete instantiation checks for GenericGroup, Micali, and Kilian -/

public section

namespace CslibFrontierTests.Crypto.ConcreteGgmRainbowKilian

open Cslib Probability Cslib.Crypto Cslib.Crypto.GenericGroup
open scoped NNReal

section
local instance : Nonempty (ZMod 7 ↪ ZMod 7) := ⟨Function.Embedding.refl _⟩

/-- Concrete `ZMod 7` generic-group DLOG `Game.SuccWithin` instantiation. -/
theorem ggm_dlog7_succWithin : Game.SuccWithin (dlogFamilyGame (fun _ => 7) (fun _ => ZMod 7))
    (WithinGroupDlog (fun _ => 7) (fun _ => ZMod 7))
    (fun _ T => (((3 * T + 2).choose 2 + 1 : ℕ) : ℝ≥0) / 7) :=
  succWithin_dlogFamilyGame_choose (fun _ => 7) (fun _ => ZMod 7) (fun _ => by decide)

/-- Concrete `ZMod 7` generic-group CDH `Game.SuccWithin` instantiation. -/
theorem ggm_cdh7_succWithin : Game.SuccWithin (cdhFamilyGame (fun _ => 7) (fun _ => ZMod 7))
    (WithinGroupCdh (fun _ => 7) (fun _ => ZMod 7))
    (fun _ T => (((3 * T + 4).choose 2 + 2 : ℕ) : ℝ≥0) / 7) :=
  succWithin_cdhFamilyGame_choose (fun _ => 7) (fun _ => ZMod 7) (fun _ => by decide)

/-- BSGS 4-query DLOG refutation and 8-query CDH refutation on `ZMod 7`. -/
theorem ggm_bsgs7_breaks :
    ¬ Game.SuccWithin (dlogFamilyGame (fun _ => 7) (fun _ => ZMod 7))
      (WithinGroupDlog (fun _ => 7) (fun _ => ZMod 7)) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (cdhFamilyGame (fun _ => 7) (fun _ => ZMod 7))
      (WithinGroupCdh (fun _ => 7) (fun _ => ZMod 7)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsqrt : Nat.sqrt (7 - 1) < 3 := Nat.sqrt_lt'.mpr (by decide)
  have hlog : Nat.log 2 (7 - 1) < 3 := Nat.log_lt_of_lt_pow (by decide) (by decide)
  exact ⟨not_succWithin_dlogFamilyGame_of_bsgs (q := fun _ => 7) (S := fun _ => ZMod 7) (n₀ := 0)
    (T := 4) (by omega) (by norm_num),
    not_succWithin_cdhFamilyGame_of_bsgs (q := fun _ => 7) (S := fun _ => ZMod 7) (n₀ := 0)
      (T := 8) (by omega) (by norm_num)⟩
end

section
local instance : Nonempty (ZMod (2 ^ 23) ↪ ZMod (2 ^ 23)) := ⟨Function.Embedding.refl _⟩

/-- Composite `ZMod (2 ^ 23)` refutation of the prime-order DLOG `Game.SuccWithin` bound. -/
theorem ggm_two_pow_23_break :
    ¬ Game.SuccWithin (dlogFamilyGame (fun _ => 2 ^ 23) (fun _ => ZMod (2 ^ 23)))
      (WithinGroupDlog (fun _ => 2 ^ 23) (fun _ => ZMod (2 ^ 23)))
      (fun _ T => (((3 * T + 2).choose 2 + 1 : ℕ) : ℝ≥0) / (2 ^ 23 : ℕ)) := by
  refine not_succWithin_dlogFamilyGame_of_two_pow (ℓ := 23) (n₀ := 0) (T := 736)
    (by omega) (by rw [show Nat.clog 2 23 = 5 by decide]) ?_
  rw [Nat.choose_two_right]
  norm_num

end

/-- Concrete calibrated Micali `(m, σ)` values, `2⁻⁴` bound, and `Game.SuccWithin` check. -/
theorem micali_calibrated_four :
    micaliCalibratedReps 4 3 = 7 ∧ micaliCalibratedDigest 4 1 3 1 = 10 ∧
      micaliSoundnessErr (fun _ => micaliCalibratedDigest 4 1 3 1)
        (fun _ => micaliCalibratedReps 4 3) 0 ⟨1, 3, 1⟩ ≤ ((2 : ℝ≥0)⁻¹) ^ 4 ∧
      Game.SuccWithin (fun P n => micaliSoundnessGame grindVerifier {false} (P n)
        (micaliCalibratedDigest 4 1 3 1) (micaliCalibratedReps 4 3))
        (fun n _ P => WithinMicali grindVerifier n ⟨1, 3, 1⟩ P)
        (fun _ (_ : Unit) => ((2 : ℝ≥0)⁻¹) ^ 4) :=
  ⟨rfl, rfl, micaliSoundnessErr_calibrated_le 4 ⟨1, 3, 1⟩,
    succWithin_micaliSoundnessGame_calibrated grindVerifier {false} (fun _ => 4)
      (fun _ => ⟨1, 3, 1⟩) grindVerifier_sound⟩

/-- Two-query Fiat–Shamir grinding (`3 / 4`) break in Micali ROM. -/
theorem micali_grinding_breaks :
    Game.succProbability (micaliSoundnessGame grindVerifier {false} (fsGrindProver 2) 4 1) =
      3 / 4 ∧
    ¬ Game.SuccWithin (fun P n => micaliSoundnessGame grindVerifier {false} (P n) 4 1)
      (WithinMicali grindVerifier) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsub : (1 / 2 : ℝ≥0) ^ 2 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [succProbability_micali_grinding (by decide), ← NNReal.coe_inj, NNReal.coe_sub hsub]
    norm_num
  · refine not_succWithin_micali_grinding (fun _ => 4) (n₀ := 0) (r := ⟨0, 2, 0⟩) (by decide) ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub hsub]
    norm_num

/-- Concrete Kilian rewinding/amplification parameters and `Game.SuccWithin` extraction check. -/
theorem kilian_extraction_concrete :
    kilianRewindAttempts 1 2 4 3 = 35 ∧ kilianAmplifyRounds 3 4 = 16 ∧
    Game.SuccWithin
      (kilianExtractionFailGame (fun _ _ => []) grindVerifier (fun _ => 1)
        (fun _ => kilianAmplifyRounds 3 4) 1 2)
      (fun n (_ : Unit) P => ((3 + 1 : ℕ) : ℝ≥0)⁻¹ ≤ Game.succProbability (ProbComp.eval
        (kilianExtractionFracGame (fun _ _ => []) grindVerifier (P n) (fun _ => 1) 1 2 n)))
      (fun _ (_ : Unit) => (1 / 2 : ℝ≥0) ^ 4) :=
  ⟨rfl, rfl, succWithin_kilianExtractionFailGame (fun _ _ => []) grindVerifier (fun _ => 1)
    (fun _ => 3) (fun _ => 4) 1 2⟩

private def equivZeroHashKilianProver : KilianProver Bool where
  commit _ _ := pure { stmt := true, root := [], state := [] }
  answer _ _ ρs := pure (ρs.map fun ρ => [(⟨ρ.headD false, [[]]⟩ : MerkleOpening Bool)])

private theorem succProbability_kilianSoundnessGame_zeroHash
    {H : List Bool → List Bool → List Bool} (hH : ∀ k y, H k y = []) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (kilianSoundnessGame H equivVerifier {false} equivZeroHashKilianProver n)) = 1 := by
  have heq : ProbComp.eval
      (kilianSoundnessGame H equivVerifier {false} equivZeroHashKilianProver n) =
      PMF.pure true := by
    unfold kilianSoundnessGame equivZeroHashKilianProver
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun k _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun ρs hρs => ?_).trans (PMF.bind_const _ _)
    have hρs' := (ProbComp.mem_support_replicate_iff _ _ _).mp
      (by simpa [kilianChallenges] using hρs)
    have hdepth : kilianDepth equivVerifier true = 1 := by
      simp [kilianDepth, equivVerifier, Complexity.PCPVerifier.queryTable, BitString.enumList,
        show Nat.clog 2 2 = 1 by decide]
    have hpos0 : kilianPosition equivVerifier true 0 = 0 := by
      simp [kilianPosition, equivVerifier, Complexity.PCPVerifier.queryTable, BitString.enumList]
    have hok : kilianVerify H equivVerifier k true [] ρs
        (ρs.map fun ρ => [(⟨ρ.headD false, [[]]⟩ : MerkleOpening Bool)]) = true := by
      simp only [kilianVerify, List.length_map, beq_self_eq_true, Bool.true_and,
        List.zip_eq_zipWith, List.zipWith_map_right, List.zipWith_self, List.all_map,
        List.all_eq_true, Function.comp_def]
      intro ρ hρ
      have hlen1 : ρ.length = 1 := BitString.length_of_mem_support_uniformList
        (by simpa [equivVerifier] using hρs'.2 ρ hρ)
      have hρ_eq : [ρ.head?.getD false] = ρ := by
        cases ρ with
        | nil => simp at hlen1
        | cons _ tl =>
          cases tl with
          | nil => rfl
          | cons _ _ => simp at hlen1
      unfold kilianCheck
      dsimp only
      rw [show equivVerifier.queries (true, ρ) = [0] from rfl, hdepth]
      simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
        hpos0, List.map_cons, List.map_nil]
      simp [equivVerifier, merkleVerify, merkleRootOfPath, merkleInputs, hH, hρ_eq]
    rw [hok]
    simp
  simp [Game.succProbability, heq]

/-- Tight `1 / 4` witness (`n = 2`) and `1`-prob zero-hash attack (`n = 3`) in `Kilian`. -/
theorem kilian_witness_and_zero_hash :
    Game.succProbability (ProbComp.eval
      (kilianSoundnessGame (fun k _ => List.replicate k.length false) equivVerifier {false}
        (constLeafKilianProver (fun k _ => List.replicate k.length false) true) 2)) = 1 / 4 ∧
    Game.succProbability (ProbComp.eval
      (kilianSoundnessGame (fun _ _ => []) equivVerifier {false}
        { commit := fun _ _ => pure { stmt := true, root := [], state := [] }
          answer := fun _ _ ρs =>
            pure (ρs.map fun ρ => [(⟨ρ.headD false, [[]]⟩ : MerkleOpening Bool)]) } 3)) =
      1 := by
  refine ⟨?_, succProbability_kilianSoundnessGame_zeroHash (fun _ _ => rfl) 3⟩
  rw [succProbability_kilianSoundnessGame_constLeaf (fun _ _ => List.length_replicate)]
  norm_num

end CslibFrontierTests.Crypto.ConcreteGgmRainbowKilian
