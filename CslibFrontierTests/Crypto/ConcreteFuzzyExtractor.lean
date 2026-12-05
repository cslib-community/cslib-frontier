/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum

/-!
# Tests for concrete fuzzy extractor security, correctness, and reusability

Non-vacuity witnesses and concrete instantiations for
`CslibFrontier.Crypto.Computational.FuzzyExtractor.Concrete`:

* Exact uniform-additive `decodeThenExtract` concrete security (`ε = 0`) and fixed-parameter
  `ComputationallySecureFor` extraction.
* Axiom-free concrete LWE instantiations with uniform noise (`ε = 0`) transferred through
  `indistinguishableWithin_lweFuzzyExtractor_of_lweWithErrors`,
  `weakReuse_indistinguishableWithin_commonMatrix_of_lweWithErrors`, and
  `strongReuse_indistinguishableWithin_lweEncrypt_of_lwe`, plus asymptotic recovery.
* Exact `DecoderCorrectWithError (toyBinaryDecoder 3) 0 (1 / 8)` over `Fin 3 → ZMod 2`, giving
  concrete `Game.SuccWithin` setup correctness for `commonMatrixFuzzyExtractor`.
* Non-vacuous concrete adversary-executing separations over `ZMod 2`:
  non-strong-reusability (`not_strongReuseWithin_commonMatrix_of_attack` at `1 / 4 < 3 / 8`),
  seed key leakage (`not_indistinguishableWithin_decodeThenExtract_id` at `1 / 4 < 1 / 2`), and
  none-decoder correctness failure (`not_succWithin_reproduceFailureGame_lwe_noneDecoder` at
  `1 / 4 < 1 / 2`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteFuzzyExtractor

open Cslib Cslib.Crypto Cslib.Crypto.FuzzyExtractor Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal

private instance : NeZero (2 : ℕ) := ⟨by decide⟩

private theorem uniformOfFintype_pi_eq {m : ℕ} {α : Type} [Fintype α] [Nonempty α] :
    PMF.pi (fun _ : Fin m => PMF.uniformOfFintype α) = PMF.uniformOfFintype (Fin m → α) := by
  ext f
  simp [PMF.pi_apply, PMF.uniformOfFintype_apply, Finset.prod_const,
    Nat.cast_pow, ENNReal.inv_pow]

/-- Uniform `ZMod` LWE noise has zero concrete distinguishing error for any resource predicate. -/
private theorem lweWithErrors_indistinguishableWithin_uniform {n m w : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → LWE.Distinguisher n m w → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ w κ))) (D κ))
      (fun D κ => LWE.randomGame (D κ)) Within (fun _ _ => 0) := by
  intro κ r D _
  change LWE.advantage _ _ (D κ) ≤ 0
  rw [LWE.advantage_uniform_error_eq_zero]

private theorem lwe_indistinguishableWithin_uniform {n m w : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → LWE.Distinguisher n m w → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (ZMod (2 ^ w κ))) (D κ))
      (fun D κ => LWE.randomGame (D κ)) Within (fun _ _ => 0) := by
  simp only [uniformOfFintype_pi_eq]
  exact lweWithErrors_indistinguishableWithin_uniform (n := n) (m := m) (w := w) Within

/-- Concrete uniform-additive `decodeThenExtract` security with error `0`, plus fixed-parameter
extraction via `computationallySecureFor_of_indistinguishableWithin`. -/
theorem decodeThenExtract_add_uniform_concrete :
    ComputationallySecureFor
      (decodeThenExtract 2 1 2 (fun _ _ => pure none)
        (fun (s x : Fin 1 → ZMod 2) => s + x))
      {PMF.uniformOfFintype (Fin 2 → ZMod 2)} (fun _ => True) 0 := by
  have hwithin : ∀ source ∈ ({fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 2)} :
        Set (ℕ → PMF (Fin 2 → ZMod 2))),
      Game.IndistinguishableWithin
        (fun (D : ℕ → (Fin 1 → ZMod 2) → DecodeHelper 2 1 2 (Fin 1 → ZMod 2) → Experiment) κ =>
          (decodeThenExtract 2 1 2 (fun _ _ => pure none)
            (fun (s x : Fin 1 → ZMod 2) => s + x)).realGame (source κ) (D κ))
        (fun D κ => (decodeThenExtract 2 1 2 (fun _ _ => pure none)
          (fun (s x : Fin 1 → ZMod 2) => s + x)).idealGame (source κ) (D κ))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    rintro _ rfl
    exact indistinguishableWithin_decodeThenExtract_add_uniform
      (m := fun _ => 2) (n := fun _ => 1) (q := fun _ => 2)
      (fun _ _ _ => pure none) (fun _ (_ : Unit) _ => True)
  exact computationallySecureFor_of_indistinguishableWithin hwithin 0 ()
    (by rintro _ rfl; exact ⟨_, rfl, rfl⟩)
    (fun D _ => ⟨fun _ => D, trivial, rfl⟩)

/-- Concrete `lweFuzzyExtractor` security transferred from uniform-noise concrete LWE. -/
theorem lweFuzzyExtractor_uniformNoise_concrete
    (decode : (κ : ℕ) → Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1)) →
      (Fin 2 → ZMod (2 ^ 1)) → ProbComp (Option (Fin (1 + 1) → ZMod (2 ^ 1)))) :
    Game.IndistinguishableWithin
      (fun (D : LWEFamily.Distinguisher (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)) κ =>
        (lweFuzzyExtractor 2 1 1 (2 ^ 1) (decode κ)).realGame
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun D κ => (lweFuzzyExtractor 2 1 1 (2 ^ 1) (decode κ)).idealGame
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  simpa using indistinguishableWithin_lweFuzzyExtractor_of_lweWithErrors
    (m := fun _ => 2) (k := fun _ => 1) (l := fun _ => 1) (w := fun _ => 1)
    decode (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1)))
    (lweWithErrors_indistinguishableWithin_uniform (fun _ (_ : Unit) _ => True))
    (fun _ r => r) (fun _ r => r)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)

/-- Exact zero-error LWE decoder over `ZMod 2` for 1-column matrices `Fin m × Fin 1`: picks any
nonzero row of `A` and returns its syndrome bit, or `none` when `A = 0`. -/
private noncomputable def toyBinaryDecoder (m : ℕ)
    (A : Matrix (Fin m) (Fin 1) (ZMod 2)) (y : Fin m → ZMod 2) :
    ProbComp (Option (Fin 1 → ZMod 2)) :=
  letI := Classical.dec
  if h : ∃ i : Fin m, A i 0 ≠ 0 then
    pure (some fun _ => y (Classical.choose h))
  else
    pure none

private theorem zmod2_ne_zero_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private theorem toyBinaryDecoder_eval_eq_pure {m : ℕ}
    (s : Fin 1 → ZMod 2) {A : Matrix (Fin m) (Fin 1) (ZMod 2)} (hA : A ≠ 0) :
    ProbComp.eval (toyBinaryDecoder m A (A.mulVec s + 0)) = PMF.pure (some s) := by
  classical
  have hex : ∃ i : Fin m, A i 0 ≠ 0 := by
    by_contra hnone
    apply hA
    ext i j
    rw [Subsingleton.elim j 0]
    exact not_not.mp fun h => hnone ⟨i, h⟩
  simp only [toyBinaryDecoder]
  rw [dite_eq_left_of_eq_true (eq_true hex), ProbComp.eval_pure]
  refine congrArg PMF.pure (congrArg some (funext fun j => ?_))
  rw [Subsingleton.elim j 0]
  have hentry := zmod2_ne_zero_eq_one (A (Classical.choose hex) 0) (Classical.choose_spec hex)
  simp [Matrix.mulVec, dotProduct, hentry]

private theorem toyBinaryDecoder_correct (m : ℕ) :
    DecoderCorrectWithError (toyBinaryDecoder m) 0 ((2 ^ m : ℝ≥0)⁻¹) := by
  intro s e he
  have he0 : e = 0 := by
    rw [← hammingNorm_eq_zero]
    exact Nat.eq_zero_of_le_zero he
  subst he0
  rw [← ENNReal.coe_le_coe]
  simp only [Game.failProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    decodeGame, decodeCheck, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rw [PMF.bind_apply, tsum_eq_single (0 : Matrix (Fin m) (Fin 1) (ZMod 2))]
  · have hle : ((ProbComp.eval (toyBinaryDecoder m 0
          ((0 : Matrix (Fin m) (Fin 1) (ZMod 2)).mulVec s + 0))).bind
        (fun sOpt => PMF.pure (decide (sOpt = some s)))) false ≤ 1 := PMF.coe_le_one _ _
    have hunif : (PMF.uniformOfFintype (Matrix (Fin m) (Fin 1) (ZMod 2))) 0 =
        (((2 ^ m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [PMF.uniformOfFintype_apply]
      change ((Fintype.card (Fin m → Fin 1 → ZMod 2) : ℝ≥0∞))⁻¹ = _
      simp [ZMod.card]
    refine (mul_le_mul_of_nonneg_left hle zero_le).trans_eq ?_
    simp [hunif]
  · intro A hA
    rw [toyBinaryDecoder_eval_eq_pure s hA, PMF.pure_bind]
    simp

/-- Concrete `Game.SuccWithin` setup correctness bound `1 / 8` for `commonMatrixFuzzyExtractor`
instantiated with `toyBinaryDecoder 3` on `Fin 3 → ZMod 2`. -/
private theorem commonMatrix_setupCorrect_concrete :
    Game.SuccWithin
      (fun (pair : ℕ → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) κ =>
        setupReproduceFailureGame
          (ProbComp.uniform (Matrix (Fin 3) (Fin (1 + 0)) (ZMod 2)))
          (commonMatrixFuzzyExtractor 3 1 0 2 (toyBinaryDecoder 3))
          (pair κ).1 (pair κ).2)
      (fun κ (_ : Unit) pair => (pair κ).1 = (pair κ).2)
      (fun _ _ => (1 / 8 : ℝ≥0)) := by
  have hdec : DecoderCorrectWithError (toyBinaryDecoder 3) 0 (1 / 8 : ℝ≥0) := by
    rw [show (1 / 8 : ℝ≥0) = (2 ^ 3 : ℝ≥0)⁻¹ by norm_num]
    exact toyBinaryDecoder_correct 3
  exact succWithin_setupReproduceFailureGame_commonMatrix
    (m := fun _ => 3) (k := fun _ => 1) (l := fun _ => 0) (q := fun _ => 2)
    (t := fun _ => 0) (δ := fun _ => (1 / 8 : ℝ≥0))
    (fun _ => toyBinaryDecoder 3) (fun _ => hdec) (fun pair => pair)
    (fun κ _ pair => (pair κ).1 = (pair κ).2)
    (fun κ _ pair heq => by simp [heq])

/-- Concrete weak-reusability instantiation for `commonMatrixFuzzyExtractor` under
uniform-noise concrete LWE. -/
theorem commonMatrix_weaklyReusable_uniformNoise_concrete
    (decode : (κ : ℕ) → Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1)) →
      (Fin 2 → ZMod (2 ^ 1)) → ProbComp (Option (Fin (1 + 1) → ZMod (2 ^ 1)))) :
    Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => weakReuseRealGame
        (ProbComp.uniform (Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 2 1 1 (2 ^ 1) (decode κ))
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 0
        (A.toReuseAdversary 2 1 (LWEFamily.encView 2 (1 + 1) 1)
          (LWEFamily.encVector 2 1) (LWEFamily.encVector 1 1) κ))
      (fun A κ => weakReuseIdealGame
        (ProbComp.uniform (Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 2 1 1 (2 ^ 1) (decode κ))
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 0
        (A.toReuseAdversary 2 1 (LWEFamily.encView 2 (1 + 1) 1)
          (LWEFamily.encVector 2 1) (LWEFamily.encVector 1 1) κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  simpa using weakReuse_indistinguishableWithin_commonMatrix_of_lweWithErrors
    (m := fun _ => 2) (k := fun _ => 1) (l := fun _ => 1) (w := fun _ => 1)
    decode (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1)))
    (lweWithErrors_indistinguishableWithin_uniform (fun _ (_ : Unit) _ => True))
    (fun _ r => r) (fun _ r => r) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)

/-- Concrete strong-reusability instantiation for the Section 5 scheme
`lweEncryptFuzzyExtractor` with `Q = fun _ => 1` and uniform noise. -/
theorem lweEncrypt_stronglyReusable_uniformNoise_concrete
    (decode : (κ : ℕ) → Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1)) →
      (Fin 2 → ZMod (2 ^ 1)) → ProbComp (Option (Fin 1 → ZMod (2 ^ 1)))) :
    Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
          (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (decode κ))
        (PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype (ZMod (2 ^ 1))) 0
        (A.toReuseAdversary 2 1
          (encProd (Cslib.Matrix.encBinary 2 1 1) (encEncryptHelper 2 1 1 1))
          (encProd (encEncryptHelper 2 1 1 1) (encBitString 1)) (encBitString 1) κ))
      (fun A κ => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
          (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (decode κ))
        (PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype (ZMod (2 ^ 1))) 0
        (A.toReuseAdversary 2 1
          (encProd (Cslib.Matrix.encBinary 2 1 1) (encEncryptHelper 2 1 1 1))
          (encProd (encEncryptHelper 2 1 1 1) (encBitString 1)) (encBitString 1) κ))
      (fun κ (_ : Unit) A => ∀ view, (A.query κ view).IsQueryBounded 1)
      (fun _ _ => 0) := by
  have hE : ∀ κ : ℕ, ProbComp.eval (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) =
      PMF.pi fun _ : Fin 1 => PMF.uniformOfFintype (ZMod (2 ^ 1)) := fun _ => by
    rw [ProbComp.eval_uniform, uniformOfFintype_pi_eq]
  simpa using strongReuse_indistinguishableWithin_lweEncrypt_of_lwe
    (m := fun _ => 2) (n := fun _ => 1) (l := fun _ => 1) (w := fun _ => 1)
    (t := fun _ => 0) (Q := fun _ => 1)
    (fun _ => PMF.uniformOfFintype (ZMod (2 ^ 1)))
    (fun _ => ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) hE decode
    (lwe_indistinguishableWithin_uniform (fun _ (_ : Unit) _ => True))
    (fun _ _ _ hq view => hq view)
    (fun _ r => r) (fun _ r => r) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)

/-- Concrete-to-asymptotic recovery for `lweEncryptFuzzyExtractor` via
`stronglyReusable_of_indistinguishableWithin` on `WordReuseAdversary.IsPPT ∧ IsQueryBounded 1`. -/
theorem lweEncrypt_stronglyReusable_uniformNoise_asymptotic
    (decode : (κ : ℕ) → Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1)) →
      (Fin 2 → ZMod (2 ^ 1)) → ProbComp (Option (Fin 1 → ZMod (2 ^ 1)))) :
    StronglyReusable
      (fun _ => ProbComp.uniform (Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
      (fun κ => lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
        (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (decode κ))
      (fun _ => 0)
      {fun _ => PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype (ZMod (2 ^ 1))}
      (fun _ => encProd (Cslib.Matrix.encBinary 2 1 1) (encEncryptHelper 2 1 1 1))
      (fun _ => encEncryptHelper 2 1 1 1)
      (fun _ => encBitString 1)
      (fun A => A.IsPPT ∧ ∀ κ view, (A.query κ view).IsQueryBounded 1) :=
  stronglyReusable_of_indistinguishableWithin
    (fun (_ : ℕ → Unit) => True)
    (by rintro _ rfl; exact lweEncrypt_stronglyReusable_uniformNoise_concrete decode)
    (fun _ hA => ⟨fun _ => (), trivial, fun κ => hA.2 κ⟩)
    (fun _ _ => negligible_zero)

/-- Non-vacuous strong-reusability separation on `commonMatrixFuzzyExtractor` (`m = 3, k = 1,
l = 0, q = 2`, decoder error `1 / 8`): the attacker `commonMatrixStrongAttack (toyBinaryDecoder 3)`
witnesses a refutation of concrete strong reusability at bound `1 / 4 < 3 / 8`. -/
private theorem commonMatrix_not_strongReuseWithin_concrete :
    ¬ Game.IndistinguishableWithin
      (fun (adv : ℕ → StrongReuseAdversary (Matrix (Fin 3) (Fin (1 + 0)) (ZMod 2)) 3 2
          (Fin 1 → ZMod 2) (Fin 3 → ZMod 2) (Fin 1 → ZMod 2)) κ =>
        strongReuseRealGame (ProbComp.uniform (Matrix (Fin 3) (Fin (1 + 0)) (ZMod 2)))
          (commonMatrixFuzzyExtractor 3 1 0 2 (toyBinaryDecoder 3))
          (PMF.uniformOfFintype (Fin 3 → ZMod 2)) 0 (adv κ))
      (fun adv κ =>
        strongReuseIdealGame (ProbComp.uniform (Matrix (Fin 3) (Fin (1 + 0)) (ZMod 2)))
          (commonMatrixFuzzyExtractor 3 1 0 2 (toyBinaryDecoder 3))
          (PMF.uniformOfFintype (Fin 3 → ZMod 2)) 0 (adv κ))
      (fun κ (_ : Unit) adv => adv κ = commonMatrixStrongAttack (toyBinaryDecoder 3))
      (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hdec : DecoderCorrectWithError (toyBinaryDecoder 3) 0 (1 / 8 : ℝ≥0) := by
    rw [show (1 / 8 : ℝ≥0) = (2 ^ 3 : ℝ≥0)⁻¹ by norm_num]
    exact toyBinaryDecoder_correct 3
  exact not_strongReuseWithin_commonMatrix_of_attack
    (m := fun _ => 3) (k := fun _ => 1) (l := fun _ => 0) (q := fun _ => 2)
    (fun _ => toyBinaryDecoder 3)
    (fun _ => PMF.uniformOfFintype (Fin 3 → ZMod 2)) (fun _ => 0)
    (fun κ (_ : Unit) adv => adv κ = commonMatrixStrongAttack (toyBinaryDecoder 3))
    (fun _ _ => (1 / 4 : ℝ≥0)) 0 () hdec rfl (by norm_num)

/-- Non-vacuous key-leakage separation for `decodeThenExtract` with `ext _ s := s` on `ZMod 2`:
refutes concrete `Game.IndistinguishableWithin` at error `1 / 4 < 1 / 2`. -/
theorem decodeThenExtract_id_not_secureWithin_concrete :
    ¬ Game.IndistinguishableWithin
      (fun (D : ℕ → (Fin 1 → ZMod 2) → DecodeHelper 2 1 2 (Fin 1 → ZMod 2) → Experiment) κ =>
        (decodeThenExtract 2 1 2 (fun _ _ => pure none)
          (fun _ (s : Fin 1 → ZMod 2) => s)).realGame
            (PMF.uniformOfFintype (Fin 2 → ZMod 2)) (D κ))
      (fun D κ => (decodeThenExtract 2 1 2 (fun _ _ => pure none)
        (fun _ (s : Fin 1 → ZMod 2) => s)).idealGame
          (PMF.uniformOfFintype (Fin 2 → ZMod 2)) (D κ))
      (fun _ (_ : Unit) D => D 0 = keyLeakageDistinguisher)
      (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine not_indistinguishableWithin_decodeThenExtract_id
    (m := fun _ => 2) (n := fun _ => 1) (q := fun _ => 2) (Key := fun _ => Fin 1 → ZMod 2)
    (fun _ _ _ => pure none) (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 2))
    (fun _ (_ : Unit) D => D 0 = keyLeakageDistinguisher)
    (fun _ _ => (1 / 4 : ℝ≥0)) 0 () rfl ?_
  have hcard : Fintype.card (Fin 1 → ZMod 2) = 2 := by
    simp [ZMod.card]
  rw [hcard]
  norm_num

/-- Non-vacuous correctness barrier: with the failing decoder `fun _ _ => pure none`,
`reproduceFailureGame` succeeds with probability at least `1 / 2` even at `w = w' = 0`, refuting
`Game.SuccWithin` at error `1 / 4`. -/
theorem lwe_noneDecoder_not_correctWithin_concrete :
    ¬ Game.SuccWithin
      (fun (_ : Unit) _ => reproduceFailureGame
        (lweFuzzyExtractor 1 1 0 2 fun _ _ => pure none) 0 0)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine not_succWithin_reproduceFailureGame_lwe_noneDecoder
    (m := fun _ => 1) (k := fun _ => 1) (l := fun _ => 0) (q := fun _ => 2)
    (fun _ _ => (0, 0)) (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0))
    0 () () trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcreteFuzzyExtractor
