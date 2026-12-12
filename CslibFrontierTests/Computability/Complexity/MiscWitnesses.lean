/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.TruncatedSum
import CslibFrontier.Computability.Complexity.Classes.Measure.Supermartingale
import CslibFrontier.Computability.Complexity.ExplicitObstructions
import CslibFrontier.Computability.Complexity.HPV.BlockTrajectory
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontierTests.Computability.Circuit.Frontier.TensorNetworkTruncatedAlgorithm

/-!
# Miscellaneous Complexity Concrete Witnesses

Consolidated concrete witnesses for counting truncated sums, P-supermartingales, explicit
obstructions, and HPV block trajectories.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.TruncatedSum

open Cslib Cslib.GenericRAM Cslib.Circuits.Frontier Cslib.Complexity.CountingSimulation
  Turing.MultiTapeTM Finset CslibFrontierTests.TensorNetworkTruncatedAlgorithm

/-- The empty network, at precision and truncation order `n + 1`, for every index. -/
def build (q : ℕ × ℕ) : ℕ × ℕ × ℕ × DescribedNetwork (List ℕ) :=
  (q.1 + 1, q.1 + 1, 0, ⟨0, []⟩)

theorem build_polyTime :
    ComputableInPolyTime build (encProd encUnary encNat) (encTrunc (encList encNat)) := by
  unfold build
  fun_prop

theorem modulus_polyTime :
    ComputableInPolyTime (fun n : ℕ => 2 ^ (n + 1)) encUnary encNat :=
  ComputableInPolyTime.binary_two_pow.comp
    (by fun_prop : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary)

theorem count_polyTime : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encNat := by
  fun_prop

/-- **The resource bound applies to every context**: the empty networks have no edges, and
precision and truncation order `n + 1` lie between `1` and `n + 2`. -/
example : ∃ (cs : NativeCertificate
      (truncSum constEntry build (fun n => 2 ^ (n + 1)) fun _ => 2) encUnary encNat) (K : ℕ),
    ∀ n : ℕ, cs.time n ≤ 3 * (K * ((encUnary n).length + 1) ^ K *
        2 ^ (K * (n + 2) / Nat.sqrt (Nat.log 2 (n + 2)))) ∧
      cs.space n ≤ K * ((encUnary n).length + 1) ^ K := by
  obtain ⟨cs, K, hK⟩ := exists_truncSum_certificate boundedAlgorithm build_polyTime
    modulus_polyTime count_polyTime (fun n => Nat.two_pow_pos _) 0 1 (fun n => n + 2)
  refine ⟨cs, K, fun n => hK n (by omega) fun i _ => ?_⟩
  simp only [build, BoundedEdges, le_refl, and_true]
  omega

/-- The empty network contracts to `1`, so its truncated contraction is `[1, 0, …, 0]` and each
term is `1`; the loop over two networks is `2` modulo `2 ^ (n + 1)`. -/
example (n : ℕ) :
    truncSum constEntry build (fun n => 2 ^ (n + 1)) (fun _ => 2) n = 2 % 2 ^ (n + 1) := by
  have hpoly : DescribedNetwork.polyContraction constEntry
      (⟨0, []⟩ : DescribedNetwork (List ℕ)) = 1 := by
    simp [DescribedNetwork.polyContraction, DescribedNetwork.contraction]
  have hterm : ∀ i, truncCoeffSum constEntry (build (n, i)) = 1 := by
    intro i
    rw [build, truncCoeffSum_eq, hpoly, sum_range_succ']
    simp [Polynomial.coeff_one, Nat.one_mod_two_pow]
  rw [truncSum_eq]
  simp [hterm]

end CslibFrontierTests.TruncatedSum

namespace CslibFrontierTests.Computability.Complexity.Classes.Measure.Supermartingale

open Cslib.Complexity Cslib.Complexity.Measure Turing Turing.MultiTapeTM

/-- Strict (non-martingale) dyadic p-supermartingale `halfDecay w = 1 / 2 ^ w.length`, whose
one-step average is `(1 / 2) * halfDecay w < halfDecay w`, exercising polynomial-time
exactification `IsPSupermartingale.isPMartingale_exactify` and Ville's inequality. -/
private noncomputable def halfDecay (w : List Bool) : ℝ :=
  1 / (2 : ℝ) ^ w.length

private theorem isPSupermartingale_halfDecay : IsPSupermartingale halfDecay where
  isSupermartingale :=
    { nonneg := fun _ => by unfold halfDecay; positivity
      super := fun w => by
        simp only [halfDecay, List.length_append, List.length_singleton, pow_succ]
        have h : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ w.length := by positivity
        linarith [show (1 / ((2 : ℝ) ^ w.length * 2) + 1 / ((2 : ℝ) ^ w.length * 2)) / 2 =
          (1 / 2) * (1 / (2 : ℝ) ^ w.length) by ring] }
  exists_approx := by
    refine ⟨fun p => 2 ^ p.1 >>> p.2.length, ?_, fun r w => ?_⟩
    · open ComputableInPolyTime in
      exact binary_shiftRight' (binary_two_pow.comp (fst encUnary encBits))
        (unary_to_binary.comp (length_bits.comp (snd encUnary encBits)))
    · dsimp only
      rw [Nat.shiftRight_eq_div_pow]
      set q : ℕ := 2 ^ r / 2 ^ w.length
      have hP : (0 : ℝ) < 2 ^ r := by positivity
      have hL : (0 : ℝ) < 2 ^ w.length := by positivity
      have h1 : (q : ℝ) ≤ (2 ^ r : ℝ) / 2 ^ w.length :=
        (le_div_iff₀ hL).mpr (by exact_mod_cast Nat.div_mul_le_self (2 ^ r) (2 ^ w.length))
      have h2 : (2 ^ r : ℝ) / 2 ^ w.length < q + 1 :=
        (div_lt_iff₀ hL).mpr <| by
          exact_mod_cast (Nat.add_one_mul q (2 ^ w.length)).symm ▸
            Nat.lt_div_mul_add (a := 2 ^ r) (by positivity)
      rw [show halfDecay w = (2 ^ r : ℝ) / 2 ^ w.length / 2 ^ r by unfold halfDecay; field_simp,
        ← sub_div, abs_div, abs_of_pos hP, div_le_div_iff_of_pos_right hP]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

-- Concrete verification that `halfDecay` is strictly non-conservative, while `exactify halfDecay`
-- is a genuine p-martingale with `exactify halfDecay [false] = 1 > halfDecay [false] = 1 / 2`.
example :
    ¬ IsMartingale halfDecay ∧
    IsPMartingale (exactify halfDecay) ∧
    exactify halfDecay [] = 1 ∧
    exactify halfDecay [false] = 1 ∧
    halfDecay [false] < exactify halfDecay [false] ∧
    (∑ u : Fin 2 → Bool, halfDecay ([] ++ List.ofFn u)) ≤ (2 : ℝ) ^ 2 * halfDecay [] ∧
    (∑ u : Fin 2 → Bool, exactify halfDecay ([] ++ List.ofFn u)) =
      (2 : ℝ) ^ 2 * exactify halfDecay [] ∧
    (∃ A ∈ cylinder [true], A ∉ successSet halfDecay) ∧
    ¬ HasPMeasureZero (cylinder [true]) := by
  refine ⟨fun hm => ?_, isPSupermartingale_halfDecay.isPMartingale_exactify,
    by simp [halfDecay], ?_, ?_,
    isPSupermartingale_halfDecay.isSupermartingale.sum_extensions_le [] 2,
    isPSupermartingale_halfDecay.isSupermartingale.isMartingale_exactify.sum_extensions_eq [] 2,
    isPSupermartingale_halfDecay.isSupermartingale.exists_mem_cylinder_notMem_successSet [true],
    not_hasPMeasureZero_cylinder [true]⟩
  · have h := hm.average []
    norm_num [halfDecay] at h
  · norm_num [exactify, halfDecay]
  · norm_num [exactify, halfDecay]

-- Concrete verification of Ville's inequality on `biasedMartingale` over the two-element
-- prefix-free set `{[false, false], [true, false, false, false, false]}` (total cylinder measure
-- `9 / 32 ≤ 4 / 9`), the p-supermartingale characterizations, and the uncountable p-measure-zero
-- class `twoThirdsSparse`.
example :
    let S : Finset (List Bool) := {[false, false], [true, false, false, false, false]}
    (∑ w ∈ S, (1 : ℝ) / (2 : ℝ) ^ w.length) ≤ 4 / 9 ∧
    HasPMeasureZero twoThirdsSparse ∧
    HasMeasureZeroInE twoThirdsSparse ∧
    (∃ d, IsPSupermartingale d ∧ twoThirdsSparse ⊆ successSet d) ∧
    (∃ d, IsPSupermartingale d ∧ twoThirdsSparse ∩ E encBits ⊆ successSet d) ∧
    ¬ twoThirdsSparse.Countable := by
  intro S
  have hpf : ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v := by decide
  have hge : ∀ w ∈ S, (9 / 4 : ℝ) ≤ biasedMartingale w := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> norm_num [biasedMartingale]
  have hville := isMartingale_biasedMartingale.isSupermartingale.cylinderMeasure_le_div hpf
    (by norm_num : (0 : ℝ) < 9 / 4) hge
  exact ⟨hville.trans_eq (by norm_num [biasedMartingale]), hasPMeasureZero_twoThirdsSparse,
    hasPMeasureZero_twoThirdsSparse.hasMeasureZeroInE,
    hasPMeasureZero_iff_exists_pSupermartingale.mp hasPMeasureZero_twoThirdsSparse,
    hasMeasureZeroInE_iff_exists_pSupermartingale.mp
      hasPMeasureZero_twoThirdsSparse.hasMeasureZeroInE,
    not_countable_twoThirdsSparse⟩

end CslibFrontierTests.Computability.Complexity.Classes.Measure.Supermartingale

namespace CslibFrontierTests.Computability.Complexity.ExplicitObstructions

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Filter Turing.MultiTapeTM

/-- Concrete evaluations of `orSensitivityObstruction 3` and `polyHashMod` in `𝔽₂[X] / (1+X+X²)`. -/
example :
    orSensitivityObstruction 3 =
      [([false, false, false], false), ([true, false, false], true),
        ([false, true, false], true), ([false, false, true], true)] ∧
    polyHashMod [true, true, true] [false, true] [true, false, true] = [false, true] :=
  ⟨rfl, rfl⟩

/-- Boundary witnesses: duplicate inputs and wrong input widths fail `IsValidObstructionTable`. -/
example :
    ¬ IsValidObstructionTable 2 [([false, false], false), ([false, false], true)] ∧
    ¬ IsValidObstructionTable 2 [([false], false)] := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hnd := h.2
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, not_true_eq_false,
      false_and] at hnd
  · have hlen := h.1 ([false], false) (by simp)
    simp at hlen

/-- `orSensitivityObstruction 3` obstructs `1`-gate circuits while `OR₃` realizes the table. -/
example :
    IsCircuitObstruction 3 1 (orSensitivityObstruction 3) ∧
    AgreesWithTable (fun x : BitString 3 => x 0 || x 1 || x 2) (orSensitivityObstruction 3) := by
  refine ⟨isCircuitObstruction_orSensitivityObstruction (by omega), fun x b hmem => ?_⟩
  change (List.ofFn x, b) ∈
    [([false, false, false], false), ([true, false, false], true),
      ([false, true, false], true), ([false, false, true], true)] at hmem
  have hof : List.ofFn x = [x 0, x 1, x 2] := by rfl
  rw [hof] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
    and_true] at hmem
  rcases hmem with ⟨⟨h0, h1, h2⟩, rfl⟩ | ⟨⟨h0, h1, h2⟩, rfl⟩ |
      ⟨⟨h0, h1, h2⟩, rfl⟩ | ⟨⟨h0, h1, h2⟩, rfl⟩ <;>
    simp [h0, h1, h2]

/-- `hammingLayerObstruction 1 3` obstructs `3`-leaf De Morgan formulas while `MAJ₃` realizes it. -/
example :
    IsFormulaObstruction 3 3 (hammingLayerObstruction 1 3) ∧
    AgreesWithTable
      (fun x : BitString 3 => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2))
      (hammingLayerObstruction 1 3) := by
  refine ⟨isFormulaObstruction_hammingLayerObstruction (by omega), fun x b hmem => ?_⟩
  rw [mem_hammingLayerObstruction] at hmem
  have hcnt := hmem.2
  have hof : List.ofFn x = [x 0, x 1, x 2] := rfl
  rw [hof] at hcnt
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> cases b <;>
    simp [hx0, hx1, hx2] at hcnt ⊢

-- Exposed `hammingLayerObstruction` unfolds definitionally cross-module and its validity and
-- polytime bounds are publicly accessible alongside `computableInPolyTime_polyHashMod`.
example (n : ℕ) :
    hammingLayerObstruction 0 1 = [([false], false), ([true], true)] ∧
    IsValidObstructionTable n (hammingLayerObstruction 0 n) ∧
    ComputableInPolyTime (hammingLayerObstruction 1) encUnary encObstruction ∧
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => polyHashMod p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBits :=
  ⟨rfl, isValid_hammingLayerObstruction 0 n, computableInPolyTime_hammingLayerObstruction 1,
    computableInPolyTime_polyHashMod⟩

-- `exists_injective_polyHashMod` holds at `w = 0` for `n = 0` or `S = ∅`, and the public
-- `polyHashMod` specification lemmas require no redundant hypotheses.
example (n : ℕ) (S : Finset (BitString 0)) (T : Finset (BitString n))
    (hT : T = ∅) {w : ℕ} (hw : w ≠ 0) (α x : List Bool) (i : Fin w) :
    (∃ α₀ : BitString 0, ∀ x ∈ S, ∀ y ∈ S,
      polyHashMod (BinaryField.modulusBits 0) (List.ofFn α₀) (List.ofFn x) =
        polyHashMod (BinaryField.modulusBits 0) (List.ofFn α₀) (List.ofFn y) → x = y) ∧
    (∃ α₀ : BitString 0, ∀ x ∈ T, ∀ y ∈ T,
      polyHashMod (BinaryField.modulusBits 0) (List.ofFn α₀) (List.ofFn x) =
        polyHashMod (BinaryField.modulusBits 0) (List.ofFn α₀) (List.ofFn y) → x = y) ∧
    (polyHashMod [] α x).length = 0 ∧
    BinaryField.fieldOfBits (BinaryField.basis hw)
        (polyHashMod (BinaryField.modulusBits w) α x) =
      Polynomial.aeval (BinaryField.fieldOfBits (BinaryField.basis hw) α) (polyOfBits x) ∧
    (∃ mask : Fin n → Bool, ∀ z : BitString n,
      (polyHashMod (BinaryField.modulusBits w) α (List.ofFn z)).getD i.val false =
        xorMask mask z) :=
  ⟨exists_injective_polyHashMod S (by simp),
   exists_injective_polyHashMod T (by simp [hT]),
   length_polyHashMod [] α x,
   fieldOfBits_polyHashMod hw α x,
   polyHashMod_eq_xorMask α i⟩

end CslibFrontierTests.Computability.Complexity.ExplicitObstructions

namespace CslibFrontierTests.Computability.Complexity.HPV.BlockTrajectory

open Cslib.Complexity.HPV

/-- Non-vacuous check of `hybridSavitchHPVEnvelope_div_logb_le` at `t = 16`. -/
example :
    hybridSavitchHPVEnvelope 16 (16 / Real.logb 2 16) ≤
      16 * Real.logb 2 (Real.logb 2 16) / Real.logb 2 16 :=
  hybridSavitchHPVEnvelope_div_logb_le (by norm_num)

/-- Concrete 1-epoch, 1-tape `EpochSystem` verifying `contraction_liveFactorGraph` counts the
unique accepting witness (`w 0 = true`) on the zero schedule. -/
example :
    let S : EpochSystem 1 1 Bool Bool Bool :=
      { initControl := false
        blankBlock := false
        stepEpoch := fun _ we _ win =>
          { nextControl := we
            shift := fun _ => 0
            outWindow := win }
        isAccept := id }
    let τ : Turing.MultiTapePTM.Schedule 1 1 := fun _ _ => 0
    let code : Bool → Fin 1 → Bool := fun b _ => b
    (S.liveFactorGraph τ code code).contraction = 1 := by
  intro S τ code
  have hinj : Function.Injective code := fun a b h => congrFun h 0
  rw [S.contraction_liveFactorGraph τ hinj hinj]
  have hfilt :
      (Finset.univ.filter fun w : Fin 1 → Bool => S.accepts w = true ∧ S.trajectory w = τ) =
        {fun _ => true} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hacc, _⟩
      funext i
      fin_cases i
      simpa [S, EpochSystem.accepts, EpochSystem.runUpTo, EpochSystem.stepGlobal] using hacc
    · rintro rfl
      refine ⟨rfl, ?_⟩
      funext e head
      fin_cases e
      rfl
  rw [hfilt, Finset.card_singleton]

end CslibFrontierTests.Computability.Complexity.HPV.BlockTrajectory
