/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.FuzzyExtractor.DecodeThenExtract.Concrete
import CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Concrete
import CslibFrontier.Crypto.Protocols.PIR.Symmetric.Concrete
import CslibFrontier.Probability.HashFamily.Matrix
import CslibFrontier.Probability.PMF.Union

/-!
# Boundary and refutation witnesses for reusable fuzzy extractors and symmetric PIR

Private regression tests checking non-vacuous instantiations of:

* `Cslib.Probability.prob_uniform_matrix_mulVec_eq_le` and
  `Cslib.Probability.PMF.sum_exists_eq_true_bind_le` (moved into shared probability modules).
* `DecodeThenExtract/Concrete`: non-power-of-two uniform-source zero advantage, positive-leftover
  (`l = 1`) concrete refutation via `Game.IndistinguishableWithin.not_of_lt`, and eventually-valid
  (`id` parameters failing at `κ = 0, 1`) asymptotic PPT refutation.
* `Reusable/Concrete`: non-power-of-two uniform weak reusability, `1`-query
  `commonMatrixFuzzyExtractor` strong-reuse concrete and PPT refutations, `0`-query
  `lweEncryptFuzzyExtractor` refutation at `1 + (2 ^ w) ^ n < 2 ^ l`, and concrete threshold
  decoding boundary witness at `q = 5`.
* `PIR/Symmetric/Concrete`: `Scheme`-level query- and data-privacy instantiations on `toyScheme`
  and `parallelToyScheme`, and exact advantage-`1` refutation via `toyEqualityAttack`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteReusableFeSymPir

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Cslib.Crypto.FuzzyExtractor
open Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing
open scoped _root_.Matrix ENNReal NNReal

private noncomputable def dummyDecode (m n q : ℕ) :
    _root_.Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) →
      ProbComp (Option (Fin n → ZMod q)) :=
  fun _ _ => pure none

/-! ### Shared probability helper witnesses -/

private theorem uniform_matrix_mulVec_fin2_le :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2))).bind fun A =>
      _root_.PMF.pure (decide (A *ᵥ ![1, 0] = ![0, 1]))) true ≤ (4 : ℝ≥0∞)⁻¹ := by
  have hv : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp at h0
  exact (Probability.prob_uniform_matrix_mulVec_eq_le hv ![0, 1]).trans_eq (by norm_num)

private theorem sum_exists_eq_true_bind_fin2_witness :
    ((PMF.uniformOfFintype (Fin 2 → Bool)).bind fun f =>
      _root_.PMF.pure (decide (∃ b : Fin 2, f b = true))) true ≤
      ∑ b : Fin 2, ((PMF.uniformOfFintype (Fin 2 → Bool)).bind fun f =>
        _root_.PMF.pure (f b)) true :=
  Probability.PMF.sum_exists_eq_true_bind_le _ (fun (f : Fin 2 → Bool) b => f b)
    (fun f => decide (∃ b : Fin 2, f b = true))
    (fun _ h => decide_eq_true_eq.mp h)

/-! ### Decode-then-extract boundary and refutation witnesses -/

private theorem lweFE_uniform_mod3 :
    Game.IndistinguishableWithin
      (fun (D : ∀ _κ, (Fin 1 → ZMod 3) → DecodeHelper 2 (1 + 1) 3 Unit → Experiment) κ =>
        (lweFuzzyExtractor 2 1 1 3 (dummyDecode 2 2 3)).realGame
          (PMF.uniformOfFintype (Fin 2 → ZMod 3)) (D κ))
      (fun D κ => (lweFuzzyExtractor 2 1 1 3 (dummyDecode 2 2 3)).idealGame
        (PMF.uniformOfFintype (Fin 2 → ZMod 3)) (D κ))
      (fun _ (b : Bool) _ => b = true) (fun _ _ => 0) :=
  lweFuzzyExtractor_indistinguishableWithin_uniform (m := fun _ => 2) (k := fun _ => 1)
    (l := fun _ => 1) (q := fun _ => 3) (fun _ => dummyDecode 2 2 3) _

private theorem not_lweFE_positive_leftover_concrete :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ _κ, (Fin 1 → ZMod 2) → DecodeHelper 3 (1 + 1) 2 Unit → Experiment) κ =>
        (lweFuzzyExtractor 3 1 1 2 (dummyDecode 3 2 2)).realGame (PMF.pure 0) (D κ))
      (fun D κ => (lweFuzzyExtractor 3 1 1 2 (dummyDecode 3 2 2)).idealGame (PMF.pure 0) (D κ))
      (fun κ (_ : Unit) D => ∀ r p, D κ r p =
        zeroResidualDistinguisher (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 2)
          (fun _ => 0) κ r p)
      (fun _ _ => 1 / 8) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 ()
    (zeroResidualDistinguisher (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 2)
      (fun _ => 0))
    (fun _ _ => rfl) (NNReal.coe_lt_coe.mp ?_)
  have hadv := securityAdvantage_zeroResidualDistinguisher_ge (m := fun _ => 3)
    (k := fun _ => 1) (l := fun _ => 1) (q := fun _ => 2) (fun _ => 0)
    (fun _ => dummyDecode 3 2 2) 0
  have h14 : 1 - (((2 : ℕ) : ℝ) ^ 1)⁻¹ - ((2 : ℕ) : ℝ) ^ 1 * ((2 : ℝ) ^ 3)⁻¹ = 1 / 4 := by
    norm_num
  rw [h14] at hadv
  calc (((fun _ (_ : Unit) => (1 / 8 : ℝ≥0)) 0 () : ℝ≥0) : ℝ)
      = 1 / 8 := by norm_num
    _ < 1 / 4 := by norm_num
    _ ≤ _ := hadv

private theorem not_lweFE_zero_leftover_id_params :
    ¬ ComputationallySecure
      (fun κ => lweFuzzyExtractor κ κ 0 (2 ^ κ) (dummyDecode κ (κ + 0) (2 ^ κ)))
      {fun _ => PMF.pure 0} LWEFamily.Distinguisher.IsPPT :=
  not_computationallySecure_lweFuzzyExtractor_zero_leftover
    ComputableInPolyTime.id' ComputableInPolyTime.id' ComputableInPolyTime.id'
    (Filter.eventually_ge_atTop 1) (Filter.eventually_ge_atTop 1)
    (Filter.eventually_ge_atTop 2) (fun κ => dummyDecode κ (κ + 0) (2 ^ κ))

/-! ### Reusable fuzzy extractor uniform and leakage witnesses -/

private theorem commonMatrix_weakReuse_uniform_mod3 :
    Game.IndistinguishableWithin
      (fun (adv : ∀ _κ, WeakReuseAdversary (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)) 2 3
          (Fin 1 → ZMod 3) (Fin 2 → ZMod 3) Unit) κ =>
        weakReuseRealGame (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)))
          (commonMatrixFuzzyExtractor 2 1 1 3 (dummyDecode 2 2 3))
          (PMF.uniformOfFintype (Fin 2 → ZMod 3)) 0 (adv κ))
      (fun adv κ => weakReuseIdealGame (ProbComp.uniform (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)))
        (commonMatrixFuzzyExtractor 2 1 1 3 (dummyDecode 2 2 3))
        (PMF.uniformOfFintype (Fin 2 → ZMod 3)) 0 (adv κ))
      (fun _ (b : Bool) _ => b = true) (fun _ _ => 0) :=
  weakReuse_indistinguishableWithin_commonMatrix_uniform (m := fun _ => 2) (k := fun _ => 1)
    (l := fun _ => 1) (q := fun _ => 3) (σ := fun _ => Unit)
    (fun _ => dummyDecode 2 2 3) (fun _ => 0) _

private theorem not_commonMatrix_strongReuse_1query :
    ¬ Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => strongReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin 3) (Fin 2) (ZMod 2)))
        (commonMatrixFuzzyExtractor 3 1 1 2 (dummyDecode 3 2 2))
        (PMF.uniformOfFintype (Fin 3 → ZMod 2)) 0
        (A.toReuseAdversary 3 1 (LWEFamily.encView 3 2 1)
          (Encoding.encProd (LWEFamily.encVector 3 1) (LWEFamily.encVector 1 1))
          (LWEFamily.encVector 1 1) κ))
      (fun (A : WordReuseAdversary) κ => strongReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin 3) (Fin 2) (ZMod 2)))
        (commonMatrixFuzzyExtractor 3 1 1 2 (dummyDecode 3 2 2))
        (PMF.uniformOfFintype (Fin 3 → ZMod 2)) 0
        (A.toReuseAdversary 3 1 (LWEFamily.encView 3 2 1)
          (Encoding.encProd (LWEFamily.encVector 3 1) (LWEFamily.encVector 1 1))
          (LWEFamily.encVector 1 1) κ))
      (fun _ (qBound : ℕ) (A : WordReuseAdversary) =>
        ∀ κ view, (A.query κ view).IsQueryBounded qBound)
      (fun _ _ => 1 / 8) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 1
    (commonMatrixWordStrongAttack (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 1))
    (isQueryBounded_commonMatrixWordQuery _ _ _) (NNReal.coe_lt_coe.mp ?_)
  have hadv := strongReuseAdvantage_commonMatrixWordStrongAttack_ge
    (m := fun _ => 3) (k := fun _ => 1) (l := fun _ => 1) (w := fun _ => 1)
    (fun _ => 0) 0 (PMF.uniformOfFintype (Fin 3 → ZMod 2)) (fun _ => dummyDecode 3 2 2)
  have h14 : 1 - ((2 ^ 1 : ℝ) ^ 1)⁻¹ - (2 ^ 1 : ℝ) ^ 1 * ((2 : ℝ) ^ 3)⁻¹ = 1 / 4 := by
    norm_num
  rw [h14] at hadv
  calc (((fun _ (_ : ℕ) => (1 / 8 : ℝ≥0)) 0 1 : ℝ≥0) : ℝ)
      = 1 / 8 := by norm_num
    _ < 1 / 4 := by norm_num
    _ ≤ _ := hadv

private theorem not_commonMatrix_stronglyReusable_id_params :
    ¬ StronglyReusable
      (fun κ => ProbComp.uniform (_root_.Matrix (Fin κ) (Fin (κ + 0)) (ZMod (2 ^ κ))))
      (fun κ => commonMatrixFuzzyExtractor κ κ 0 (2 ^ κ) (dummyDecode κ (κ + 0) (2 ^ κ)))
      (fun _ => 0) {fun κ => PMF.uniformOfFintype (Fin κ → ZMod (2 ^ κ))}
      (fun κ => LWEFamily.encView κ (κ + 0) κ)
      (fun κ => LWEFamily.encVector κ κ)
      (fun κ => LWEFamily.encVector κ κ)
      (fun A => A.IsPPT ∧ ∀ κ view, (A.query κ view).IsQueryBounded 1) :=
  not_stronglyReusable_commonMatrix_zero_leftover
    ComputableInPolyTime.id' ComputableInPolyTime.id' ComputableInPolyTime.id'
    (Filter.eventually_ge_atTop 1) (Filter.eventually_ge_atTop 1)
    (Filter.eventually_ge_atTop 2) (fun _ => 0) _
    (fun κ => dummyDecode κ (κ + 0) (2 ^ κ))

private theorem not_lweEncrypt_zeroNoise_0query :
    ¬ Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => strongReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin 1) (Fin 1) (ZMod 2)))
        (fun B => lweEncryptFuzzyExtractor 1 1 2 2 (pure 0) (dummyDecode 1 1 2) B)
        (PMF.uniformOfFintype (Fin 1 → ZMod 2)) 0
        (LWEFamily.typedAdversary (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) A κ))
      (fun (A : WordReuseAdversary) κ => strongReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin 1) (Fin 1) (ZMod 2)))
        (fun B => lweEncryptFuzzyExtractor 1 1 2 2 (pure 0) (dummyDecode 1 1 2) B)
        (PMF.uniformOfFintype (Fin 1 → ZMod 2)) 0
        (LWEFamily.typedAdversary (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) A κ))
      (fun _ (qBound : ℕ) (A : WordReuseAdversary) =>
        ∀ κ view, (A.query κ view).IsQueryBounded qBound)
      (fun _ _ => 1 / 8) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (lweEncryptZeroNoiseAttack (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0))
    (fun _ _ => OracleComp.IsCostBounded.pure _ 0) (NNReal.coe_lt_coe.mp ?_)
  have hadv := strongReuseAdvantage_lweEncryptZeroNoiseAttack_ge
    (m := fun _ => 1) (n := fun _ => 1) (l := fun _ => 2) (w := fun _ => 1) 0 (le_refl 1)
    (fun _ => 0) (fun _ => 0) (PMF.uniformOfFintype (Fin 1 → ZMod 2))
    (fun _ => dummyDecode 1 1 2)
  have h14 : 1 - ((2 : ℝ) ^ 2)⁻¹ - (2 ^ 1 : ℝ) ^ 1 * ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 := by
    norm_num
  rw [h14] at hadv
  calc (((fun _ (_ : ℕ) => (1 / 8 : ℝ≥0)) 0 0 : ℝ≥0) : ℝ)
      = 1 / 8 := by norm_num
    _ < 1 / 4 := by norm_num
    _ ≤ _ := hadv

private theorem symDecrypt_tight_at_q5 (s : Fin 1 → ZMod 5)
    (B : _root_.Matrix (Fin 1) (Fin 1) (ZMod 5)) :
    symDecrypt s B (B.mulVec s + (fun _ => (-1 : ZMod 5)) + encodeHalfBits 5 (fun _ => true)) ≠
      fun _ => true := by
  intro h
  have hc := congrFun h 0
  have hring : (B *ᵥ s) 0 + (-1 : ZMod 5) + ((5 / 2 : ℕ) : ZMod 5) - (B *ᵥ s) 0 = (1 : ZMod 5) := by
    have h2 : ((5 / 2 : ℕ) : ZMod 5) = 2 := by norm_num
    rw [h2]
    ring
  simp only [symDecrypt, decodeThresholdBits, decodeThresholdBit, encodeHalfBits, encodeHalfBit,
    Pi.add_apply, Pi.sub_apply, ↓reduceIte] at hc
  rw [hring] at hc
  have hval : ((1 : ℕ) : ZMod 5).val = 1 := ZMod.val_natCast_of_lt (by omega)
  simp only [Nat.cast_one] at hval
  rw [hval] at hc
  simp at hc

/-! ### Symmetric PIR concrete privacy bounds and equality-attack witnesses -/

private theorem parallelToyScheme_privacy_witness (n k : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (adv : ServerPrivacyAdversary n k (fun κ => Fin (k κ) → Fin (n κ) → Bool)
          (fun _ => Unit) (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool)) κ =>
        (parallelToyScheme (n κ) (k κ)).privacyGame (adv.db κ) (adv.q₀ κ) (adv.distinguish κ))
      (fun adv κ => (parallelToyScheme (n κ) (k κ)).privacyGame (adv.db κ) (adv.q₁ κ)
        (adv.distinguish κ))
      (fun _ (b : Bool) _ => b = true) (fun _ _ => 0) :=
  indistinguishableWithin_privacyGame_of_isPerfectlyPrivate
    (fun κ => parallelToyScheme (n κ) (k κ))
    (fun κ => parallelToyScheme_isPerfectlyPrivate (n κ) (k κ)) _

private theorem toyScheme_injective_privacy_witness (n k : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (adv : ServerPrivacyAdversary n k (fun κ => Fin (n κ) → Bool) (fun _ => Unit)
          (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool)) κ =>
        (toyScheme (n κ) (k κ)).privacyGame (adv.db κ) (adv.q₀ κ) (adv.distinguish κ))
      (fun adv κ => (toyScheme (n κ) (k κ)).privacyGame (adv.db κ) (adv.q₁ κ)
        (adv.distinguish κ))
      (fun κ (_ : Unit) adv => Function.Injective (adv.q₀ κ) ∧ Function.Injective (adv.q₁ κ))
      (fun _ _ => 0) :=
  indistinguishableWithin_privacyGame_of_isPerfectlyPrivateOn
    (fun κ => toyScheme (n κ) (k κ)) (fun _ => {Q | Function.Injective Q})
    (fun κ => toyScheme_isPerfectlyPrivateOn_injective (n κ) (k κ)) _ fun _ _ _ h => h

private theorem toyScheme_dataPrivacy_witness (n k : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (adv : DataPrivacyAdversary n k (fun κ => ToyState (n κ)) (fun _ => Unit)
          (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool)) κ =>
        (toyScheme (n κ) (k κ)).dataPrivacyGame (adv.d₀ κ) (adv.q κ) (adv.distinguish κ))
      (fun adv κ => (toyScheme (n κ) (k κ)).dataPrivacyGame (adv.d₁ κ) (adv.q κ)
        (adv.distinguish κ))
      (fun κ (_ : Unit) adv => adv.d₀ κ ∘ adv.q κ = adv.d₁ κ ∘ adv.q κ)
      (fun _ _ => 0) :=
  indistinguishableWithin_dataPrivacyGame_of_isPerfectlyDataPrivate
    (fun κ => toyScheme (n κ) (k κ)) (fun κ => toyScheme_isPerfectlyDataPrivate (n κ) (k κ)) _
    fun _ _ _ h => h

private theorem not_toyScheme_privacy_concrete_2_2 :
    ¬ Game.IndistinguishableWithin
      (fun (adv : ServerPrivacyAdversary (fun _ => 2) (fun _ => 2)
          (fun _ => Fin 2 → Bool) (fun _ => Unit)
          (fun _ => Fin 2 → Fin 2) (fun _ => Fin 2 → Bool)) κ =>
        (toyScheme 2 2).privacyGame (adv.db κ) (adv.q₀ κ) (adv.distinguish κ))
      (fun adv κ => (toyScheme 2 2).privacyGame (adv.db κ) (adv.q₁ κ) (adv.distinguish κ))
      (fun _ (b : Bool) _ => b = true) (fun _ _ => 1 / 2) :=
  Game.IndistinguishableWithin.not_of_lt 0 true
    (toyEqualityAttack (fun _ => 2) (fun _ => 2)) rfl
    (by
      have h1 := privacyAdvantage_toyEqualityAttack_eq_one
        (n := fun _ => 2) (k := fun _ => 2) (κ := 0) (le_refl 2) (le_refl 2)
      rw [advantage_privacyGame_eq_privacyAdvantage, h1]
      norm_num)

end CslibFrontierTests.Crypto.ConcreteReusableFeSymPir
