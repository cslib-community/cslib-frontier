-- upstream: local-only (tests)

module

import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.WidthTwo
import CslibFrontier.Computability.Circuit.Boolean.HardCore
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization
import CslibFrontier.Computability.Complexity.Classes.BPP.ExpanderAmplification
import CslibFrontier.Crypto.Computational.PRGToOneWay.Concrete
import CslibFrontier.Probability.SmallBias
import CslibFrontier.Tactic.PolyTime

/-! Cross-area stress test: Circuit hardness & PRG/OWF → BPP amplification & derandomization. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Integration.HardnessPRGToDerand

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Crypto Cslib.Probability Filter Turing.MultiTapeTM

theorem additiveRandomness_mem_P_of_isAverageCaseHard {L : Language Bool} {c : ℕ}
    (hL : (L : Set (List Bool)) ∈ E encBits) (hc : 0 < c)
    (hard : ∀ᶠ n in atTop, IsAverageCaseHard (L.slice n) (2 ^ (n / c)))
    {α : Type} (enc : α ↪ List Bool) {A : Set α}
    (hamp : ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
      ComputableInPolyTime V (encProd enc encBits) encBool ∧
        DecidesWithErrorExponent enc q (p + Polynomial.C C * q) V A) :
    A ∈ P enc :=
  BPP_subset_P_of_isAverageCaseHard hL hc hard enc (mem_BPP_iff_exists_additiveRandomness.mpr hamp)

theorem hardCore_and_xorPower_of_mild_hardness {n s T k : ℕ} {f : BooleanFunction n} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * (s + 3) + (2 + T * (2 * (T + 2))) →
        ((Finset.univ.filter fun x => g x = f x).card : ℝ) / 2 ^ n ≤ 1 - δ)
    (hk : (ε + (1 / 2 - ε) * (1 - δ) ^ k) * s ≤ 1) :
    (∃ M, IsHardCoreMeasure f s δ ε M) ∧ IsAverageCaseHard (xorPower f k) s :=
  ⟨exists_isHardCoreMeasure hδ hε hT fun g hg =>
      hf g (hg.trans (Nat.add_le_add_right (Nat.mul_le_mul_left T (Nat.le_add_right s 3)) _)),
    isAverageCaseHard_xorPower hδ hε hε' hT hf hk⟩

example :
    (∃ (t : ℕ → ℕ → ℕ) (c d : ℕ),
      ComputesInTime encBool (fun n m => 2 * t n m + c * (n + m + t n m + 1) ^ d)
        (PRGToOneWay.test (fun s : List Bool => s ++ s) (fun _ _ => pure []))) ∧
      Fools (PMF.uniformOfFintype (BitString 3)) 0
        (fun x => bitVal ℝ
          (({ start := (0 : Fin 2)
              step := fun _ st b => if b then 1 - st else st
              accept := fun st => decide (st = 1) } :
            ReadOnceProgram 3 (Fin 2) Bool).evalPerm (Equiv.swap 0 2) x)) := by
  have hgen : ComputableInPolyTime (fun s : List Bool => s ++ s) encBits encBits := by polytime
  obtain ⟨c, d, htest⟩ := PRGToOneWay.exists_computesInTime_test hgen
  have hinv_ppt : IsPPT encBits (fun (_ : ℕ) (_ : List Bool) => pure ([] : List Bool)) :=
    (ComputableInPolyTime.const (encIn := encProd encUnary encBits) ([] : List Bool)).isPPTOn.isPPT
  obtain ⟨t, -, hinv⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hinv_ppt
  refine ⟨⟨t, c, d, htest _ t hinv⟩, ?_⟩
  simpa only [mul_zero] using isSmallBias_fools_widthTwo_evalPerm (State := Fin 2) le_rfl
    (isSmallBias_uniformOfFintype (ι := Fin 3)) (by decide) _ (Equiv.swap (0 : Fin 3) 2)

end CslibFrontierTests.Integration.HardnessPRGToDerand
