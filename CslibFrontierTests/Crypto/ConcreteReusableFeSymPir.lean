/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.FuzzyExtractor.DecodeThenExtract.Concrete
import CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Concrete
import CslibFrontier.Crypto.Protocols.PIR.Symmetric.Concrete
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product

/-!
# Checked concrete bounds and attack instantiations for Reusable FE, DecodeThenExtract FE, and SPIR

Exercises every public bound, concrete-to-asymptotic PPT transfer, uniform-source boundary, and
sharpness/attack refutation across:
* `CslibFrontier/Crypto/Protocols/PIR/Symmetric/Concrete.lean`
* `CslibFrontier/Crypto/Computational/FuzzyExtractor/DecodeThenExtract/Concrete.lean`
* `CslibFrontier/Crypto/Computational/FuzzyExtractor/Reusable/Concrete.lean`

All instantiations use explicit non-vacuous finite parameter tuples and uncontradictory
predicates/distributions (`0` refutable or `False` hypotheses).
-/

namespace Cslib.Tests.ConcreteReusableFeSymPir

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

private theorem pi_uniformOfFintype_eq (l : ℕ) (α : Type) [Fintype α] [Nonempty α] :
    Probability.PMF.pi (fun _ : Fin l => PMF.uniformOfFintype α) =
      PMF.uniformOfFintype (Fin l → α) := by
  ext f
  simp [Probability.PMF.pi_apply, PMF.uniformOfFintype_apply, ENNReal.inv_pow]

/-! ### 1. Symmetric PIR (`PIR/Symmetric/Concrete.lean`) -/

section PIRTests

open Protocols.PIR.Symmetric.Preprocessing

private abbrev ToyServAdv (n k : ℕ → ℕ) :=
  ServerPrivacyAdversary n k (fun κ => Fin (n κ) → Bool) (fun _ => Unit)
    (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool)

private abbrev ToyDataAdv (n k : ℕ → ℕ) :=
  DataPrivacyAdversary n k (fun κ => ToyState (n κ)) (fun _ => Unit)
    (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool)

private abbrev ParServAdv (n k : ℕ → ℕ) :=
  ServerPrivacyAdversary n k (fun κ => Fin (k κ) → Fin (n κ) → Bool) (fun _ => Unit)
    (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool)

private abbrev ParDataAdv (n k : ℕ → ℕ) :=
  DataPrivacyAdversary n k (fun κ => ParallelToyState (n κ) (k κ)) (fun _ => Unit)
    (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool)

/-- Unconditional `0`-error query privacy of `toyScheme` for `k = 1, n = 2`. -/
theorem pir_toy_k1_privacy :
    Game.IndistinguishableWithin
      (fun (adv : ToyServAdv (fun _ => 2) (fun _ => 1)) κ => ProbComp.eval
        ((toyScheme 2 1).privacyExperiment (adv.db κ) (adv.q₀ κ) (adv.distinguish κ)))
      (fun (adv : ToyServAdv (fun _ => 2) (fun _ => 1)) κ => ProbComp.eval
        ((toyScheme 2 1).privacyExperiment (adv.db κ) (adv.q₁ κ) (adv.distinguish κ)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  toyScheme_privacy_indistinguishableWithin_of_le_one (fun _ => le_rfl) _

/-- Explicit injective `2`-query `ServerPrivacyAdversary` on `3`-bit databases. -/
def injPirAdversary : ToyServAdv (fun _ => 3) (fun _ => 2) where
  db _ _ := false
  q₀ _ j := ⟨j.val, by omega⟩
  q₁ _ j := ⟨2 - j.val, by omega⟩
  distinguish _ _ := pure false

/-- Concrete `0`-error query privacy of `toyScheme` for injective `2`-query adversaries on
`3`-bit databases, together with witness satisfiability of `injPirAdversary`. -/
theorem pir_toy_injective_privacy :
    Game.IndistinguishableWithin
      (fun (adv : ToyServAdv (fun _ => 3) (fun _ => 2)) κ => ProbComp.eval
        ((toyScheme 3 2).privacyExperiment (adv.db κ) (adv.q₀ κ) (adv.distinguish κ)))
      (fun (adv : ToyServAdv (fun _ => 3) (fun _ => 2)) κ => ProbComp.eval
        ((toyScheme 3 2).privacyExperiment (adv.db κ) (adv.q₁ κ) (adv.distinguish κ)))
      (fun κ (_ : Unit) adv => Function.Injective (adv.q₀ κ) ∧ Function.Injective (adv.q₁ κ))
      (fun _ _ => 0) ∧
      (Function.Injective (injPirAdversary.q₀ 0) ∧
        Function.Injective (injPirAdversary.q₁ 0)) := by
  refine ⟨toyScheme_injective_privacy_indistinguishableWithin _ fun _ _ _ h => h, ?_⟩
  constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;> simp_all [injPirAdversary]

/-- Concrete `0`-error data privacy of `toyScheme` when challenged databases agree on the batch. -/
theorem pir_toy_dataPrivacy :
    Game.IndistinguishableWithin
      (fun (adv : ToyDataAdv (fun _ => 2) (fun _ => 2)) κ => ProbComp.eval
        ((toyScheme 2 2).dataPrivacyExperiment (adv.d₀ κ) (adv.q κ) (adv.distinguish κ)))
      (fun (adv : ToyDataAdv (fun _ => 2) (fun _ => 2)) κ => ProbComp.eval
        ((toyScheme 2 2).dataPrivacyExperiment (adv.d₁ κ) (adv.q κ) (adv.distinguish κ)))
      (fun κ (_ : Unit) adv => adv.d₀ κ ∘ adv.q κ = adv.d₁ κ ∘ adv.q κ) (fun _ _ => 0) :=
  toyScheme_dataPrivacy_indistinguishableWithin _ fun _ _ _ h => h

/-- Unconditional `0`-error query privacy of `parallelToyScheme` for `n = 2, k = 2`. -/
theorem pir_parallel_privacy :
    Game.IndistinguishableWithin
      (fun (adv : ParServAdv (fun _ => 2) (fun _ => 2)) κ => ProbComp.eval
        ((parallelToyScheme 2 2).privacyExperiment (adv.db κ) (adv.q₀ κ) (adv.distinguish κ)))
      (fun (adv : ParServAdv (fun _ => 2) (fun _ => 2)) κ => ProbComp.eval
        ((parallelToyScheme 2 2).privacyExperiment (adv.db κ) (adv.q₁ κ) (adv.distinguish κ)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  parallelToyScheme_privacy_indistinguishableWithin _

/-- Concrete `0`-error data privacy of `parallelToyScheme` when challenged databases agree on
the batch. -/
theorem pir_parallel_dataPrivacy :
    Game.IndistinguishableWithin
      (fun (adv : ParDataAdv (fun _ => 2) (fun _ => 2)) κ => ProbComp.eval
        ((parallelToyScheme 2 2).dataPrivacyExperiment (adv.d₀ κ) (adv.q κ) (adv.distinguish κ)))
      (fun (adv : ParDataAdv (fun _ => 2) (fun _ => 2)) κ => ProbComp.eval
        ((parallelToyScheme 2 2).dataPrivacyExperiment (adv.d₁ κ) (adv.q κ) (adv.distinguish κ)))
      (fun κ (_ : Unit) adv => adv.d₀ κ ∘ adv.q κ = adv.d₁ κ ∘ adv.q κ) (fun _ _ => 0) :=
  parallelToyScheme_dataPrivacy_indistinguishableWithin _ fun _ _ _ h => h

/-- Concrete equality attack on `toyScheme 2 2` evaluates `q₀` to `true` and `q₁` to `false`. -/
theorem pir_toyEqualityAttack_eval :
    ProbComp.eval ((toyScheme 2 2).privacyExperiment
        ((toyEqualityAttack (fun _ => 2) (fun _ => 2)).db 0)
        ((toyEqualityAttack (fun _ => 2) (fun _ => 2)).q₀ 0)
        ((toyEqualityAttack (fun _ => 2) (fun _ => 2)).distinguish 0)) = PMF.pure true ∧
    ProbComp.eval ((toyScheme 2 2).privacyExperiment
        ((toyEqualityAttack (fun _ => 2) (fun _ => 2)).db 0)
        ((toyEqualityAttack (fun _ => 2) (fun _ => 2)).q₁ 0)
        ((toyEqualityAttack (fun _ => 2) (fun _ => 2)).distinguish 0)) = PMF.pure false :=
  ⟨privacyExperiment_toyEqualityAttack_q₀ (n := fun _ => 2) (k := fun _ => 2) (κ := 0)
     (by norm_num),
   privacyExperiment_toyEqualityAttack_q₁ (n := fun _ => 2) (k := fun _ => 2) (κ := 0)
     (by norm_num) (by norm_num)⟩

/-- Concrete equality attack on `toyScheme 2 2` refutes `Game.IndistinguishableWithin` below `1`. -/
theorem pir_toyEqualityAttack_refutation :
    ¬ Game.IndistinguishableWithin
      (fun (adv : ToyServAdv (fun _ => 2) (fun _ => 2)) κ => ProbComp.eval
        ((toyScheme 2 2).privacyExperiment (adv.db κ) (adv.q₀ κ) (adv.distinguish κ)))
      (fun (adv : ToyServAdv (fun _ => 2) (fun _ => 2)) κ => ProbComp.eval
        ((toyScheme 2 2).privacyExperiment (adv.db κ) (adv.q₁ κ) (adv.distinguish κ)))
      (fun _ (_ : Unit) adv => adv = toyEqualityAttack (fun _ => 2) (fun _ => 2))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_toyScheme_privacy_indistinguishableWithin (n := fun _ => 2) (k := fun _ => 2)
    (Within := fun _ (_ : Unit) adv => adv = toyEqualityAttack (fun _ => 2) (fun _ => 2))
    (κ := 0) (r := ()) (by norm_num) (by norm_num) rfl (by norm_num)

end PIRTests

/-! ### 2. LWE Decode-Then-Extract FE (`DecodeThenExtract/Concrete.lean`) -/

section DecodeThenExtractTests

open FuzzyExtractor

/-- Nonzero vector collision bound `((2 : ℝ≥0∞) ^ 2)⁻¹` for a uniform `2 × 1` matrix over
`ZMod 4`. -/
theorem dte_uniform_collision_quarter :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin 2) (Fin 1) (ZMod 4))).bind fun A =>
      PMF.pure (decide (A.mulVec (fun _ : Fin 1 => (1 : ZMod 4)) = 0))) true ≤
      ((2 : ℝ≥0∞) ^ 2)⁻¹ :=
  prob_uniform_matrix_mulVec_eq_le (fun h => absurd (congrFun h 0) (by decide)) 0

/-- Concrete `2 * 0` LWE transfer for `lweFuzzyExtractor` on the uniform source, discharging
`hLWE` directly from `LWE.advantage_uniform_error_eq_zero`. -/
theorem dte_lwe_transfer_uniform :
    Game.IndistinguishableWithin
      (fun (D : LWEFamily.Distinguisher (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)) κ =>
        (lweFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none)).realGame
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun (D : LWEFamily.Distinguisher (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)) κ =>
        (lweFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none)).idealGame
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => 2 * (0 : ℝ≥0)) := by
  have hm : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := ComputableInPolyTime.const 2
  have hk : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hl : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hw : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hLWE : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 1)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1)))
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 1)) κ =>
        LWE.randomGame (D κ))
      (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => (0 : ℝ≥0)) := fun _ _ _ _ =>
    le_of_eq (LWE.advantage_uniform_error_eq_zero _ _)
  exact lweFamily_indistinguishableWithin_of_lwe (m := fun _ => 2) (k := fun _ => 1)
    (l := fun _ => 1) (w := fun _ => 1) (fun _ _ _ => pure none)
    (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1)))
    (fun _ (_ : Unit) D => D.IsPPT) (fun _ r => r) hLWE (fun _ _ _ hD =>
      ⟨LWEFamily.isPPT_keyReduction hm hk hl hw hD,
       LWEFamily.isPPT_uniformReduction hm hk hl hw hD⟩)

/-- Concrete-to-asymptotic `ComputationallySecure` bridge for `lweFuzzyExtractor` on the uniform
source via `computationallySecure_lweFuzzyExtractor_of_indistinguishableWithin`. -/
theorem dte_asymptotic_uniform :
    ComputationallySecure
      (fun _ => lweFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none))
      {fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))}
      (LWEFamily.Distinguisher.IsPPT (m := fun _ => 2) (k := fun _ => 1)
        (l := fun _ => 1) (w := fun _ => 1)) := by
  have hm : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := ComputableInPolyTime.const 2
  have hk : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hl : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hw : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hLWE : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 1)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1)))
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 1)) κ =>
        LWE.randomGame (D κ))
      (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => (0 : ℝ≥0)) := fun _ _ _ _ =>
    le_of_eq (LWE.advantage_uniform_error_eq_zero _ _)
  exact computationallySecure_lweFuzzyExtractor_of_indistinguishableWithin hm hk hl hw
    (fun _ _ _ => pure none) (fun (_ : ℕ → Unit) => True)
    (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => 0)
    (fun _ hsrc => hsrc.symm ▸ hLWE)
    (fun D hD => ⟨fun _ => (), trivial, fun _ => hD⟩)
    (fun _ _ => negligible_zero)

/-- Unconditional `0`-error uniform-source real distribution equality for `lweFuzzyExtractor`. -/
theorem dte_uniform_realDistribution :
    (lweFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none)).realDistribution
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) =
      (lweFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none)).idealDistribution
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) :=
  realDistribution_lweFuzzyExtractor_uniform 2 1 1 (2 ^ 1) (fun _ _ => pure none)

/-- Unconditional `0`-error uniform-source `Game.IndistinguishableWithin` for
`lweFuzzyExtractor`. -/
theorem dte_uniform_indistinguishableWithin :
    Game.IndistinguishableWithin
      (fun (D : LWEFamily.Distinguisher (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)) κ =>
        (lweFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none)).realGame
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun (D : LWEFamily.Distinguisher (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)) κ =>
        (lweFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none)).idealGame
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  lweFuzzyExtractor_indistinguishableWithin_uniform (fun _ _ _ => pure none) _

/-- Zero-entropy source `PMF.pure 0` wins `realGame` (`= pure true`) and bounds `idealGame`
at `m = 3, k = 1, l = 1, q = 2`. -/
theorem dte_zeroEntropy_games :
    (lweFuzzyExtractor 3 1 1 2 (fun _ _ => pure none)).realGame (PMF.pure 0)
        (zeroResidualDistinguisher (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 2)
          (fun _ => 0) 0) =
      PMF.pure true ∧
    Game.succProbability
        ((lweFuzzyExtractor 3 1 1 2 (fun _ _ => pure none)).idealGame (PMF.pure 0)
          (zeroResidualDistinguisher (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 2)
            (fun _ => 0) 0)) ≤
      ((2 : ℝ≥0) ^ 1)⁻¹ + (2 : ℝ≥0) ^ 1 * ((2 : ℝ≥0) ^ 3)⁻¹ :=
  ⟨realGame_zeroResidualDistinguisher_eq_pure_true (m := fun _ => 3) (k := fun _ => 1)
     (l := fun _ => 1) (q := fun _ => 2) (fun _ => 0) (fun _ _ _ => pure none) 0,
   idealGame_zeroResidualDistinguisher_le (m := fun _ => 3) (k := fun _ => 1)
     (l := fun _ => 1) (q := fun _ => 2) (fun _ => 0) (fun _ _ _ => pure none) 0⟩

/-- Zero-entropy source `PMF.pure 0` refutes `Game.IndistinguishableWithin` below `1 - 1 / 4`. -/
theorem dte_zeroEntropy_refutation :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ _ : ℕ, (Fin 1 → ZMod 2) → DecodeHelper 3 (1 + 1) 2 Unit → Experiment) i =>
        (lweFuzzyExtractor 3 1 1 2 (fun _ _ => pure none)).realGame (PMF.pure 0) (D i))
      (fun (D : ∀ _ : ℕ, (Fin 1 → ZMod 2) → DecodeHelper 3 (1 + 1) 2 Unit → Experiment) i =>
        (lweFuzzyExtractor 3 1 1 2 (fun _ _ => pure none)).idealGame (PMF.pure 0) (D i))
      (fun _ (_ : Unit) D =>
        D = zeroResidualDistinguisher (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 2)
          (fun _ => 0))
      (fun _ _ => (1 / 8 : ℝ≥0)) :=
  not_lweFuzzyExtractor_indistinguishableWithin_zeroEntropy
    (m := fun _ => 3) (k := fun _ => 1) (l := fun _ => 1) (q := fun _ => 2)
    (fun _ => 0) (fun _ _ _ => pure none)
    (Within := fun _ (_ : Unit) D =>
      D = zeroResidualDistinguisher (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 2)
        (fun _ => 0))
    (κ := 0) (r := ()) rfl (by norm_num)

/-- Strict PPT zero-leftover (`l = 0`) refutation of `ComputationallySecure` for `m = 2, k = 1`,
`w = 1` on `PMF.pure 0`. -/
theorem dte_zeroLeftover_ppt_break :
    (zeroResidualWordDistinguisher (fun _ => 2) (fun _ => 1) (fun _ => 1)).IsPPT ∧
    ¬ ComputationallySecure
      (fun _ => lweFuzzyExtractor 2 1 0 (2 ^ 1) (fun _ _ => pure none))
      {fun _ => PMF.pure 0}
      (LWEFamily.Distinguisher.IsPPT (m := fun _ => 2) (k := fun _ => 1)
        (l := fun _ => 0) (w := fun _ => 1)) :=
  ⟨isPPT_zeroResidualWordDistinguisher (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1),
   not_computationallySecure_lweFuzzyExtractor_zero_leftover
     (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
     (ComputableInPolyTime.const 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
     (fun _ _ _ => pure none)⟩

end DecodeThenExtractTests

/-! ### 3. Reusable Fuzzy Extractors (`FuzzyExtractor/Reusable/Concrete.lean`) -/

section ReusableFETests

open FuzzyExtractor

/-- Unconditional `0`-error weak reusability of `commonMatrixFuzzyExtractor` on the uniform
source. -/
theorem reusable_weak_uniform :
    Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => weakReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none))
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 1
        (A.toReuseAdversary 2 1 (LWEFamily.encView 2 (1 + 1) 1) (LWEFamily.encVector 2 1)
          (LWEFamily.encVector 1 1) κ))
      (fun (A : WordReuseAdversary) κ => weakReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none))
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 1
        (A.toReuseAdversary 2 1 (LWEFamily.encView 2 (1 + 1) 1) (LWEFamily.encVector 2 1)
          (LWEFamily.encVector 1 1) κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  commonMatrixWordWeakReuse_indistinguishableWithin_uniform (fun _ _ _ => pure none) _ _

/-- Concrete `2 * 0` LWE transfer for word-level weak reusability of `commonMatrixFuzzyExtractor`
on the uniform source, discharging `hLWE` from `LWE.advantage_uniform_error_eq_zero`. -/
theorem reusable_weak_transfer :
    Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => weakReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none))
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 1
        (A.toReuseAdversary 2 1 (LWEFamily.encView 2 (1 + 1) 1) (LWEFamily.encVector 2 1)
          (LWEFamily.encVector 1 1) κ))
      (fun (A : WordReuseAdversary) κ => weakReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none))
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 1
        (A.toReuseAdversary 2 1 (LWEFamily.encView 2 (1 + 1) 1) (LWEFamily.encVector 2 1)
          (LWEFamily.encVector 1 1) κ))
      (fun _ (_ : Unit) A => A.IsPPT) (fun _ _ => 2 * (0 : ℝ≥0)) := by
  have hm : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := ComputableInPolyTime.const 2
  have hk : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hl : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hw : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have ht : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hLWE : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 1)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1)))
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 1)) κ =>
        LWE.randomGame (D κ))
      (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => (0 : ℝ≥0)) := fun _ _ _ _ =>
    le_of_eq (LWE.advantage_uniform_error_eq_zero _ _)
  exact commonMatrixWordWeakReuse_indistinguishableWithin_of_lwe (m := fun _ => 2)
    (k := fun _ => 1) (l := fun _ => 1) (w := fun _ => 1) (fun _ _ _ => pure none) (fun _ => 1)
    (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1)))
    (fun _ (_ : Unit) A => A.IsPPT) (fun _ r => r) hLWE (fun _ _ _ hA => by
      have hSim := LWEFamily.isPPT_commonMatrixSimulator hm hk hl hw ht hA
      exact ⟨LWEFamily.isPPT_keyReduction hm hk hl hw hSim,
        LWEFamily.isPPT_uniformReduction hm hk hl hw hSim⟩)

/-- Concrete-to-asymptotic `WeaklyReusable` bridge instantiation on the uniform source. -/
theorem reusable_weak_asymptotic_uniform :
    WeaklyReusable
      (fun _ => ProbComp.uniform (_root_.Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1))))
      (fun _ => commonMatrixFuzzyExtractor 2 1 1 (2 ^ 1) (fun _ _ => pure none)) (fun _ => 1)
      {fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))}
      (fun _ => LWEFamily.encView 2 (1 + 1) 1) (fun _ => LWEFamily.encVector 2 1)
      (fun _ => LWEFamily.encVector 1 1) WordReuseAdversary.IsPPT := by
  have hm : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := ComputableInPolyTime.const 2
  have hk : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hl : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hw : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have ht : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hLWE : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 1)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1)))
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 1)) κ =>
        LWE.randomGame (D κ))
      (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => (0 : ℝ≥0)) := fun _ _ _ _ =>
    le_of_eq (LWE.advantage_uniform_error_eq_zero _ _)
  exact weaklyReusable_commonMatrix_of_indistinguishableWithin hm hk hl hw ht
    (fun _ _ _ => pure none) (fun (_ : ℕ → Unit) => True)
    (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => 0)
    (fun _ hsrc => hsrc.symm ▸ hLWE)
    (fun D hD => ⟨fun _ => (), trivial, fun _ => hD⟩)
    (fun _ _ => negligible_zero)

/-- Concrete `1`-query strong-reuse transfer for Section 5 `lweEncryptFuzzyExtractor` with
product-uniform error law `PMF.pi (fun _ => PMF.uniformOfFintype _)`. -/
theorem reusable_strong_encrypt_pi_transfer :
    Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => strongReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (fun A' => lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
          (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (fun _ _ => pure none) A')
        (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype (ZMod (2 ^ 1))) 1
        (lweEncryptTypedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) A κ))
      (fun (A : WordReuseAdversary) κ => strongReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (fun A' => lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
          (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (fun _ _ => pure none) A')
        (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype (ZMod (2 ^ 1))) 1
        (lweEncryptTypedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) A κ))
      (fun κ (_ : Unit) A => A.IsPPT ∧ ∀ view, (A.query κ view).IsQueryBounded 1)
      (fun _ _ => 2 * (0 : ℝ≥0)) := by
  have hm : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := ComputableInPolyTime.const 2
  have hn : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hl : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hw : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have ht : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hE : ∀ _ : ℕ, (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))).eval =
      Probability.PMF.pi (fun _ : Fin 1 => PMF.uniformOfFintype (ZMod (2 ^ 1))) :=
    fun _ => (ProbComp.eval_uniform _).trans (pi_uniformOfFintype_eq 1 (ZMod (2 ^ 1))).symm
  have hLWE : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2 + (1 + 1) * 1) (fun _ => 1)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1)))
          (Probability.PMF.pi fun _ : Fin (2 + (1 + 1) * 1) =>
            PMF.uniformOfFintype (ZMod (2 ^ 1))) (D κ))
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2 + (1 + 1) * 1) (fun _ => 1)) κ =>
        LWE.randomGame (D κ))
      (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => (0 : ℝ≥0)) := fun _ _ _ _ => by
    rw [pi_uniformOfFintype_eq]
    exact le_of_eq (LWE.advantage_uniform_error_eq_zero _ _)
  exact lweEncryptWordStrongReuse_pi_indistinguishableWithin_of_lwe (m := fun _ => 2)
    (n := fun _ => 1) (l := fun _ => 1) (w := fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => PMF.uniformOfFintype (ZMod (2 ^ 1)))
    (fun _ => ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) hE (fun _ _ _ => pure none)
    (fun κ (_ : Unit) A => A.IsPPT ∧ ∀ view, (A.query κ view).IsQueryBounded 1)
    (fun _ r => r) (fun _ _ _ h => h.2) hLWE (fun _ _ _ h =>
      ⟨LWEFamily.isPPT_encryptRealReduction hm hn hl hw ht (Q := fun _ => 1) h.1,
       LWEFamily.isPPT_encryptIdealReduction hm hn hl hw ht (Q := fun _ => 1) h.1⟩)

/-- Concrete-to-asymptotic `StronglyReusable` bridge instantiation for Section 5
`lweEncryptFuzzyExtractor`. -/
theorem reusable_strong_encrypt_asymptotic_uniform :
    StronglyReusable
      (fun _ => ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
      (fun _ => lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
        (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (fun _ _ => pure none))
      (fun _ => 1)
      {fun _ => Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype (ZMod (2 ^ 1))}
      (fun _ => Encoding.encProd (Cslib.Matrix.encBinary 2 1 1) (encEncryptHelper 2 1 1 1))
      (fun _ => encEncryptHelper 2 1 1 1) (fun _ => encBitString 1)
      (fun A => A.IsPPT ∧ ∀ κ view, (A.query κ view).IsQueryBounded 1) := by
  have hm : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := ComputableInPolyTime.const 2
  have hn : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hl : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hw : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have ht : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := ComputableInPolyTime.const 1
  have hE : ∀ _ : ℕ, (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))).eval =
      Probability.PMF.pi (fun _ : Fin 1 => PMF.uniformOfFintype (ZMod (2 ^ 1))) :=
    fun _ => (ProbComp.eval_uniform _).trans (pi_uniformOfFintype_eq 1 (ZMod (2 ^ 1))).symm
  have hLWE : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2 + (1 + 1) * 1) (fun _ => 1)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1)))
          (Probability.PMF.pi fun _ : Fin (2 + (1 + 1) * 1) =>
            PMF.uniformOfFintype (ZMod (2 ^ 1))) (D κ))
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2 + (1 + 1) * 1) (fun _ => 1)) κ =>
        LWE.randomGame (D κ))
      (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => (0 : ℝ≥0)) := fun _ _ _ _ => by
    rw [pi_uniformOfFintype_eq]
    exact le_of_eq (LWE.advantage_uniform_error_eq_zero _ _)
  exact stronglyReusable_lweEncrypt_of_indistinguishableWithin hm hn hl hw ht (fun _ => 1)
    (fun _ => PMF.uniformOfFintype (ZMod (2 ^ 1)))
    (fun _ => ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) hE
    (fun _ _ _ => pure none) (fun (_ : ℕ → Unit) => True)
    (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => 0) hLWE
    (fun D hD => ⟨fun _ => (), trivial, fun _ => hD⟩) (fun _ _ => negligible_zero)

/-- Direct instantiation of `lweEncryptWordStrongReuse_indistinguishableWithin_of_lwe` over
`encryptLWEErrorLaw` with uniform source and uniform error sampler. -/
theorem reusable_strong_encrypt_raw_transfer :
    Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => strongReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (fun A' => lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
          (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (fun _ _ => pure none) A')
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 1
        (lweEncryptTypedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) A κ))
      (fun (A : WordReuseAdversary) κ => strongReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (fun A' => lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
          (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (fun _ _ => pure none) A')
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 1
        (lweEncryptTypedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) A κ))
      (fun κ (_ : Unit) A => ∀ view, (A.query κ view).IsQueryBounded 1)
      (fun _ _ => 2 * (0 : ℝ≥0)) := by
  have hlaw : ∀ _ : ℕ, encryptLWEErrorLaw (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1)))
      (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))).eval 1 =
      PMF.uniformOfFintype (Fin (2 + (1 + 1) * 1) → ZMod (2 ^ 1)) := fun _ => by
    rw [← pi_uniformOfFintype_eq 2, ProbComp.eval_uniform, ← pi_uniformOfFintype_eq 1,
      encryptLWEErrorLaw_pi, pi_uniformOfFintype_eq]
  refine lweEncryptWordStrongReuse_indistinguishableWithin_of_lwe (m := fun _ => 2)
    (n := fun _ => 1) (l := fun _ => 1) (w := fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (fun _ _ _ => pure none)
    (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1)))
    (fun κ (_ : Unit) A => ∀ view, (A.query κ view).IsQueryBounded 1)
    (LWEWithin := fun _ (_ : Unit) _ => True) (fun _ r => r) (fun _ _ _ h => h)
    (fun κ _ D _ => by
      rw [hlaw κ]
      exact le_of_eq (LWE.advantage_uniform_error_eq_zero _ _))
    (fun _ _ _ _ => ⟨trivial, trivial⟩)

/-- `commonMatrixWordStrongAttack` query bound (`≤ 1`) and real-game exact win (`= pure true`)
at `m = 3, k = 1, l = 1, w = 1`. -/
theorem reusable_commonMatrix_strong_attack_real :
    (commonMatrixWordQuery (fun _ => 3) (fun _ => 1) (fun _ => 1) 0 []).IsQueryBounded 1 ∧
    strongReuseRealGame (ProbComp.uniform (_root_.Matrix (Fin 3) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 3 1 1 (2 ^ 1) (fun _ _ => pure none))
        (PMF.uniformOfFintype (Fin 3 → ZMod (2 ^ 1))) 1
        ((commonMatrixWordStrongAttack (fun _ => 3) (fun _ => 1) (fun _ => 1)
          (fun _ => 1)).toReuseAdversary 3 1
          (LWEFamily.encView 3 (1 + 1) 1)
          (Encoding.encProd (LWEFamily.encVector 3 1) (LWEFamily.encVector 1 1))
          (LWEFamily.encVector 1 1) 0) = PMF.pure true :=
  ⟨isQueryBounded_commonMatrixWordQuery (fun _ => 3) (fun _ => 1) (fun _ => 1) 0 [],
   strongReuseRealGame_commonMatrixWordStrongAttack_eq_pure_true (m := fun _ => 3) (k := fun _ => 1)
     (l := fun _ => 1) (w := fun _ => 1) (fun _ => 1) 0
     (PMF.uniformOfFintype (Fin 3 → ZMod (2 ^ 1))) (fun _ _ _ => pure none)⟩

/-- Ideal-game upper bound for `commonMatrixWordStrongAttack` at `m = 3, k = 1, l = 1, w = 1`. -/
theorem reusable_commonMatrix_strong_attack_ideal :
    Game.succProbability
        (strongReuseIdealGame
          (ProbComp.uniform (_root_.Matrix (Fin 3) (Fin (1 + 1)) (ZMod (2 ^ 1))))
          (commonMatrixFuzzyExtractor 3 1 1 (2 ^ 1) (fun _ _ => pure none))
          (PMF.uniformOfFintype (Fin 3 → ZMod (2 ^ 1))) 1
          ((commonMatrixWordStrongAttack (fun _ => 3) (fun _ => 1) (fun _ => 1)
            (fun _ => 1)).toReuseAdversary 3 1
            (LWEFamily.encView 3 (1 + 1) 1)
            (Encoding.encProd (LWEFamily.encVector 3 1) (LWEFamily.encVector 1 1))
            (LWEFamily.encVector 1 1) 0)) ≤
      ((2 ^ 1 : ℝ≥0) ^ 1)⁻¹ + (2 ^ 1 : ℝ≥0) ^ 1 * ((2 : ℝ≥0) ^ 3)⁻¹ :=
  strongReuseIdealGame_commonMatrixWordStrongAttack_le (m := fun _ => 3) (k := fun _ => 1)
    (l := fun _ => 1) (w := fun _ => 1) (fun _ => 1) 0
    (PMF.uniformOfFintype (Fin 3 → ZMod (2 ^ 1))) (fun _ _ _ => pure none)

/-- Concrete refutation for `commonMatrixWordStrongAttack` at `m = 3, k = 1, l = 1, w = 1` on the
uniform source. -/
theorem reusable_commonMatrix_strong_attack_refutation :
    ¬ Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => strongReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin 3) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 3 1 1 (2 ^ 1) (fun _ _ => pure none))
        (PMF.uniformOfFintype (Fin 3 → ZMod (2 ^ 1))) 1
        (A.toReuseAdversary 3 1 (LWEFamily.encView 3 (1 + 1) 1)
          (Encoding.encProd (LWEFamily.encVector 3 1) (LWEFamily.encVector 1 1))
          (LWEFamily.encVector 1 1) κ))
      (fun (A : WordReuseAdversary) κ => strongReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin 3) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 3 1 1 (2 ^ 1) (fun _ _ => pure none))
        (PMF.uniformOfFintype (Fin 3 → ZMod (2 ^ 1))) 1
        (A.toReuseAdversary 3 1 (LWEFamily.encView 3 (1 + 1) 1)
          (Encoding.encProd (LWEFamily.encVector 3 1) (LWEFamily.encVector 1 1))
          (LWEFamily.encVector 1 1) κ))
      (fun _ (_ : Unit) A =>
        A = commonMatrixWordStrongAttack (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 1))
      (fun _ _ => (1 / 8 : ℝ≥0)) :=
  not_commonMatrix_wordStrongReuse_indistinguishableWithin (m := fun _ => 3) (k := fun _ => 1)
    (l := fun _ => 1) (w := fun _ => 1) (fun _ => 1)
    (fun _ => PMF.uniformOfFintype (Fin 3 → ZMod (2 ^ 1))) (fun _ _ _ => pure none)
    (fun _ (_ : Unit) A =>
      A = commonMatrixWordStrongAttack (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 1))
    (κ := 0) (r := ()) rfl (by norm_num)

/-- Strict PPT `1`-query refutation of `StronglyReusable` for `commonMatrixFuzzyExtractor` at
`l = 0, m = 2, k = 1, w = 1` on the uniform source. -/
theorem reusable_commonMatrix_zeroLeftover_ppt_break :
    (commonMatrixWordZeroLeftoverAttack (fun _ => 2) (fun _ => 1) (fun _ => 1)).IsPPT ∧
    ¬ StronglyReusable
      (fun _ => ProbComp.uniform (_root_.Matrix (Fin 2) (Fin (1 + 0)) (ZMod (2 ^ 1))))
      (fun _ => commonMatrixFuzzyExtractor 2 1 0 (2 ^ 1) (fun _ _ => pure none)) (fun _ => 1)
      {fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))}
      (fun _ => LWEFamily.encView 2 (1 + 0) 1) (fun _ => LWEFamily.encVector 2 1)
      (fun _ => LWEFamily.encVector 1 1)
      (fun A => A.IsPPT ∧ ∀ κ view, (A.query κ view).IsQueryBounded 1) :=
  ⟨isPPT_commonMatrixWordZeroLeftoverAttack (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1),
   not_stronglyReusable_commonMatrix_zero_leftover
     (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
     (ComputableInPolyTime.const 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
     (fun _ => 1) (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (fun _ _ _ => pure none)⟩

/-- Threshold-decoding sharpness against `symDecrypt_symEncrypt_eq` at `q = 4, l = 1, n = 1`. -/
theorem reusable_symDecrypt_half_threshold :
    symDecrypt (n := 1) (l := 1) (q := 4) 0 0
      ((0 : _root_.Matrix (Fin 1) (Fin 1) (ZMod 4)).mulVec 0 + (fun _ => ((2 : ℕ) : ZMod 4)) +
        encodeHalfBits 4 (fun _ => false)) ≠ fun _ => false :=
  symDecrypt_false_ne_at_half (n := 1) (l := 1) (q := 4) (by norm_num) le_rfl 0 0

/-- Zero-query bound and real-game exact win for `lweEncryptZeroNoiseAttack` at
`m = 2, n = 1, l = 3, w = 1`. -/
theorem reusable_encrypt_zeroNoise_real :
    ((lweEncryptZeroNoiseAttack (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ => 1)
      (fun _ _ => 0)).query 0 []).IsQueryBounded 0 ∧
    strongReuseRealGame (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (fun A => lweEncryptFuzzyExtractor 2 1 3 (2 ^ 1) (pure (fun _ => 0))
          (fun _ _ => pure none) A)
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 1
        (lweEncryptTypedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ => 1)
          (lweEncryptZeroNoiseAttack (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ => 1)
            (fun _ _ => 0)) 0) = PMF.pure true :=
  ⟨isQueryBounded_lweEncryptZeroNoiseAttack (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ => 1)
     (fun _ _ => 0) 0 [],
   strongReuseRealGame_lweEncryptZeroNoiseAttack_eq_pure_true (m := fun _ => 2) (n := fun _ => 1)
     (l := fun _ => 3) (w := fun _ => 1) (fun _ _ => 0) (fun _ => 1) 0
     (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (fun _ _ _ => pure none)⟩

/-- Ideal-game upper bound for `lweEncryptZeroNoiseAttack` at `m = 2, n = 1, l = 3, w = 1`. -/
theorem reusable_encrypt_zeroNoise_ideal :
    Game.succProbability
        (strongReuseIdealGame (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
          (fun A => lweEncryptFuzzyExtractor 2 1 3 (2 ^ 1) (pure (fun _ => 0))
            (fun _ _ => pure none) A)
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 1
          (lweEncryptTypedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ => 1)
            (lweEncryptZeroNoiseAttack (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ => 1)
              (fun _ _ => 0)) 0)) ≤
      ((2 : ℝ≥0) ^ 3)⁻¹ + (2 ^ 1 : ℝ≥0) ^ 1 * ((2 : ℝ≥0) ^ 3)⁻¹ :=
  strongReuseIdealGame_lweEncryptZeroNoiseAttack_le (m := fun _ => 2) (n := fun _ => 1)
    (l := fun _ => 3) (w := fun _ => 1) 0 le_rfl (fun _ _ => 0) (fun _ => 1)
    (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (fun _ _ _ => pure none)

/-- Concrete refutation for `lweEncryptZeroNoiseAttack` at `m = 2, n = 1, l = 3, w = 1`. -/
theorem reusable_encrypt_zeroNoise_refutation :
    ¬ Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => strongReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (fun A' => lweEncryptFuzzyExtractor 2 1 3 (2 ^ 1) (pure (fun _ => 0))
          (fun _ _ => pure none) A')
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 1
        (lweEncryptTypedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ => 1) A κ))
      (fun (A : WordReuseAdversary) κ => strongReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (fun A' => lweEncryptFuzzyExtractor 2 1 3 (2 ^ 1) (pure (fun _ => 0))
          (fun _ _ => pure none) A')
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 1
        (lweEncryptTypedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ => 1) A κ))
      (fun _ (_ : Unit) A =>
        A = lweEncryptZeroNoiseAttack (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ => 1)
          (fun _ _ => 0))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_lweEncrypt_zeroNoise_indistinguishableWithin (m := fun _ => 2) (n := fun _ => 1)
    (l := fun _ => 3) (w := fun _ => 1) (fun _ _ => (0 : ZMod (2 ^ 1))) (fun _ => 1)
    (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (fun _ _ _ => pure none)
    (fun _ (_ : Unit) A =>
      A = lweEncryptZeroNoiseAttack (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ => 1)
        (fun _ _ => 0))
    (κ := 0) (r := ()) le_rfl rfl (by norm_num)

end ReusableFETests

end Cslib.Tests.ConcreteReusableFeSymPir
