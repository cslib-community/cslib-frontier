/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Crypto.Computational.RabinFactoring
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.UniformGGM
public import CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.UniformPAC
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.BlumGoldwasser.HardCore
import CslibFrontier.Crypto.Computational.GoldwasserMicali
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Cryptographic decryption and inversion hardness of uniform PPT PAC learning

This module proves four uniform polynomial-time distribution-free PAC unlearnability results on
`UniformPAC.lean`: (1) IND-CPA bit-encryption decryption unlearnability
([KearnsValiant1994, Sections 4-5, pp. 15-26], [KlivansSherstov2009, Section 3, Lemma 3.1,
ECCC TR06-057, pp. 6-8]); (2) trapdoor hard-core predicate unlearnability; (3) Kearns-Valiant
Theorem 7 trapdoor one-way function and `RSAOneWay` strong-learning hardness via bit-by-bit
reconstruction ([KearnsValiant1994, Section 7, Theorem 7, pp. 29-30]); and (4) weak-learning
hardness of unbounded-depth `P/poly` (`circuitSizeClass`) from `QuadraticResiduosityHard`
(Blum-modulus Goldwasser-Micali) and `RabinOneWay` / `FactoringHard`
(`BlumGoldwasser.RabinOneWay.negligible_rabinParityGame`).

## Main definitions

* `indcpaLearnerAdversary`, `trapdoorHardCoreGame`, `trapdoorLearnerPredictor`, `bitInvConcept`,
  `trapdoorInversionGame`, `bitInvInverter`, `rsaBitInvConcept`, `rabinParityConcept`.

## Main results

* `exists_circuitSize_of_polyTime_keyed`, `not_weakUniformPACLearnable_of_indcpa`,
  `not_weakUniformPACLearnable_of_trapdoorHardCore`.
* `isPPTOn_bitInvInverter`, `bitByBit_reconstruct_prob_ge`, `bitInvInverter_prob_ge_of_learnsAt`,
  `not_uniformPACLearnable_of_trapdoorOneWay`, `RSAOneWay.not_uniformPACLearnable`,
  `RSAOneWay.exists_not_uniformPACLearnable` ([KearnsValiant1994, Theorem 7, pp. 29-30]).
* `rabinParityConcept_sq`, `exists_circuitSize_rabinParityConcept`,
  `QuadraticResiduosityHard.exists_not_weakUniformPACLearnable`,
  `RabinOneWay.exists_not_weakUniformPACLearnable`,
  `FactoringHard.exists_not_weakUniformPACLearnable`.

## References

* [M. Kearns, L. G. Valiant, *Cryptographic Limitations on Learning Boolean Formulae and Finite
  Automata*][KearnsValiant1994], Sections 4-5 (author PDF pp. 15-26) and Section 7, Theorem 7
  (author PDF pp. 29-30).
* [A. R. Klivans, A. A. Sherstov, *Cryptographic Hardness for Learning Intersections of
  Halfspaces*][KlivansSherstov2009], Section 3, Lemma 3.1 (ECCC TR06-057, pp. 6-8).
* Reuses in-repo interfaces authored by Karn Seth (`Crypto.Computational.GoldwasserMicali`,
  `Crypto.Computational.QuadraticResiduosity`, `Crypto.Computational.RabinFactoring`,
  `Crypto.Computational.RSATrapdoor`, `Crypto.Computational.UnitSampling`,
  `Foundations.Data.BitString.List.LowBits`),
  Phillipp Schoppmann (`Crypto.Computational.BlumGoldwasser.HardCore`), Christian Reitwiessner
  (`Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits`), and Josha Dekker, Devon Tuma,
  Kexing Ying, Karn Seth, and Renfei Zhou (`Probability.PMF.Bind`, `Probability.PMF.Event`,
  `Probability.PMF.EventCalculus`, `Probability.PMF.SupportTsum`, `Probability.PMF.Uniform`).
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib.Crypto Cslib.Probability PACLearning Turing.MultiTapeTM Filter Finset
open scoped BigOperators ENNReal NNReal

/-! ### Shared polynomial-margin, word-padding, averaging, and `P/poly` hardwiring helpers -/

private def polyMargin (c d κ : ℕ) : ℕ := (c + 1) * (κ + 1) ^ d

private theorem one_le_polyMargin (c d κ : ℕ) : 1 ≤ polyMargin c d κ :=
  Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (Nat.succ_pos κ))

private theorem exists_polyMargin_ge {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ c d, ∀ κ, f κ ≤ polyMargin c d κ := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hf
  exact ⟨c, d, fun κ => (hcd κ).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))⟩

private theorem computableInPolyTime_polyMargin (c d : ℕ) :
    ComputableInPolyTime (polyMargin c d) encUnary encUnary := by
  have hpow : ∀ k : ℕ, ComputableInPolyTime (fun n : ℕ => (n + 1) ^ k) encUnary encUnary := by
    intro k
    induction k with
    | zero => simpa using ComputableInPolyTime.const (1 : ℕ)
    | succ k _ =>
      simp_rw [pow_succ]
      realize_ppt
  have _ := hpow d
  realize_ppt [polyMargin]

private def padWordLen (W : ℕ) (w : List Bool) : List Bool :=
  w.take W ++ List.replicate (W - w.length) false

private theorem length_padWordLen (W : ℕ) (w : List Bool) : (padWordLen W w).length = W := by
  grind [padWordLen]

private theorem ofBits_padWordLen {W : ℕ} {w : List Bool} (hw : w.length ≤ W) :
    ofBits (padWordLen W w) = ofBits w := by
  rw [padWordLen, List.take_of_length_le hw, ofBits_append, ofBits_replicate_false, mul_zero,
    add_zero]

private theorem computableInPolyTime_padWordLen :
    ComputableInPolyTime (fun p : ℕ × List Bool => padWordLen p.1 p.2)
      (encProd encUnary encBits) encBits := by realize_ppt [padWordLen]

private theorem summable_toReal_mul_apply {α β : Type*} (μ : PMF α) (f : α → PMF β) (b : β) :
    Summable fun a => (μ a).toReal * (f a b).toReal :=
  PMF.summable_toReal_mul_of_abs_le μ (fun a => (f a b).toReal) (C := 1) fun _ _ =>
    (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (PMF.toReal_apply_le_one _ _)

private theorem le_bind_apply_toReal_of_forall {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (b : β) (c : ℝ) (h : ∀ a ∈ μ.support, c ≤ (f a b).toReal) : c ≤ ((μ.bind f) b).toReal := by
  rw [PMF.bind_apply_toReal_tsum,
    show c = ∑' a, (μ a).toReal * c by rw [tsum_mul_right, PMF.tsum_toReal, one_mul]]
  exact PMF.tsum_toReal_mul_mono_support μ ((PMF.summable_toReal μ).mul_right c)
    (summable_toReal_mul_apply μ f b) h

private theorem le_bind_apply_toReal_sub_of_forall {α β : Type*} (μ : PMF α) (f g : α → PMF β)
    (b : β) (c : ℝ) (h : ∀ a ∈ μ.support, c ≤ (f a b).toReal - (g a b).toReal) :
    c ≤ ((μ.bind f) b).toReal - ((μ.bind g) b).toReal := by
  have hs1 := summable_toReal_mul_apply μ f b
  have hs0 := summable_toReal_mul_apply μ g b
  have hsub : (fun a => (μ a).toReal * (f a b).toReal - (μ a).toReal * (g a b).toReal) =
      fun a => (μ a).toReal * ((f a b).toReal - (g a b).toReal) := funext fun _ => (mul_sub ..).symm
  rw [PMF.bind_apply_toReal_tsum, PMF.bind_apply_toReal_tsum, ← hs1.tsum_sub hs0,
    show c = ∑' a, (μ a).toReal * c by rw [tsum_mul_right, PMF.tsum_toReal, one_mul], hsub]
  exact PMF.tsum_toReal_mul_mono_support μ ((PMF.summable_toReal μ).mul_right c)
    (hsub ▸ hs1.sub hs0) h

private theorem mul_toOuterMeasure_le_bind_toReal {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (b : β) (S : Set α) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : ∀ a ∈ S, c ≤ (f a b).toReal) :
    c * (μ.toOuterMeasure S).toReal ≤ ((μ.bind f) b).toReal := by
  classical
  have hsg := PMF.summable_toReal_mul_of_abs_le μ (fun a => if a ∈ S then c else 0) (C := 1)
    fun _ _ => by split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hmono := PMF.tsum_toReal_mul_mono_support μ hsg (summable_toReal_mul_apply μ f b) fun a _ =>
    by split_ifs with ha
       · exact h a ha
       · exact ENNReal.toReal_nonneg
  have heq : μ.toOuterMeasure S = (μ.map fun a => decide (a ∈ S)) true := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun _ => by simp)
  rw [PMF.bind_apply_toReal_tsum, heq, PMF.map, PMF.bind_apply_toReal_tsum, ← tsum_mul_left]
  exact (tsum_congr fun a => by by_cases ha : a ∈ S <;> simp [ha, mul_comm]).trans_le hmono

private theorem advantage_bind_sampleModNat_le_inv_two_pow (κ M : ℕ) [NeZero M] (f : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (κ + (encNat M).length) M)).bind f)
      ((PMF.uniformOfFintype (Fin M)).bind fun i => f i.val) ≤ (1 : ℝ≥0) / 2 ^ κ := by
  refine (Game.advantage_bind_sampleModNat_fin_le (κ + (encNat M).length) M f).trans ?_
  rw [pow_add, mul_comm ((2 : ℝ≥0) ^ κ), div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.size_eq_bits_len M ▸ Nat.lt_size_self M).le) zero_le

private theorem tendsto_of_negligible_ge_inv_two_pow {f : ℕ → ℝ≥0} {g : ℕ → ℕ}
    (hf : Negligible f) (hge : ∀ κ, (1 : ℝ≥0) / 2 ^ g κ ≤ f κ) :
    Tendsto g atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun M => ?_
  filter_upwards [hf.eventually_le_inv_polynomial (p := fun _ => 2 ^ M + 1)
    (PolynomiallyBounded.const _) (fun _ => Nat.succ_pos _)] with κ hκ
  have h1 : (1 : ℝ) / (2 : ℝ) ^ g κ ≤ 1 / ((2 ^ M + 1 : ℕ) : ℝ) :=
    (by exact_mod_cast hge κ : (1 : ℝ) / (2 : ℝ) ^ g κ ≤ f κ).trans hκ
  have hle : ((2 ^ M + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ g κ :=
    (one_div_le_one_div (by positivity) (by positivity)).mp h1
  exact ((Nat.pow_lt_pow_iff_right one_lt_two).mp (by exact_mod_cast hle)).le

private theorem contradiction_of_negligible_ge_inv_sub_exp {f : ℕ → ℝ≥0} {P R : ℕ → ℕ}
    (hf : Negligible f) (hP : PolynomiallyBounded P) (hR : PolynomiallyBounded R)
    (hP0 : ∀ κ, 0 < P κ) (hR0 : ∀ κ, 0 < R κ) {a : ℝ} (ha : 0 < a)
    (hge : ∀ᶠ κ in atTop, a / ((P κ : ℝ) * (R κ : ℝ)) - Real.exp (-((κ + 2 : ℕ) : ℝ)) ≤ f κ) :
    False := by
  let q (κ : ℕ) : ℕ := max 1 ⌈3 / a⌉₊ * (P κ * R κ)
  have hq : PolynomiallyBounded q := (PolynomiallyBounded.const _).mul (hP.mul hR)
  have hq0 (κ : ℕ) : 0 < q κ :=
    Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (Nat.mul_pos (hP0 κ) (hR0 κ))
  have hexp_neg : Negligible fun κ => ((2 : ℝ≥0) ^ κ)⁻¹ := by
    simpa [one_div] using (show Negligible fun κ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ κ by negligible)
  have hcontra : ∀ᶠ (_κ : ℕ) in atTop, False := by
    filter_upwards [hge, hf.eventually_le_inv_polynomial hq hq0,
      hexp_neg.eventually_le_inv_polynomial hq hq0] with κ hκ hsm hexp
    have hPR : (0 : ℝ) < (P κ : ℝ) * (R κ : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (hP0 κ)) (Nat.cast_pos.mpr (hR0 κ))
    have hinv : 1 / (q κ : ℝ) ≤ a / (3 * ((P κ : ℝ) * (R κ : ℝ))) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hq0 κ)) (by positivity)]
      have hceil : (3 / a) * ((P κ : ℝ) * (R κ : ℝ)) ≤ (q κ : ℝ) := by
        simpa only [q, Nat.cast_mul] using mul_le_mul_of_nonneg_right
          ((Nat.le_ceil (3 / a)).trans (Nat.cast_le.mpr (le_max_right 1 ⌈3 / a⌉₊))) hPR.le
      nlinarith [mul_le_mul_of_nonneg_right hceil ha.le,
        show (3 / a) * ((P κ : ℝ) * (R κ : ℝ)) * a = 3 * ((P κ : ℝ) * (R κ : ℝ)) by
          field_simp [ha.ne']]
    have h2e : (2 : ℝ) ^ κ ≤ Real.exp ((κ + 2 : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ^ κ ≤ Real.exp (κ : ℝ) := by
        rw [show (κ : ℝ) = κ * 1 by ring, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) κ
      exact h1.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr (Nat.le_add_right κ 2)))
    have hexpR : Real.exp (-((κ + 2 : ℕ) : ℝ)) ≤ 1 / (q κ : ℝ) :=
      ((Real.exp_neg _).symm ▸ inv_anti₀ (by positivity) h2e).trans
        (by simpa [NNReal.coe_inv, NNReal.coe_pow] using hexp)
    linarith [hsm, show 0 < a / (3 * ((P κ : ℝ) * (R κ : ℝ))) by positivity,
      show a / ((P κ : ℝ) * (R κ : ℝ)) = 3 * (a / (3 * ((P κ : ℝ) * (R κ : ℝ)))) by ring]
  exact (Filter.eventually_atTop.mp hcontra).elim fun N hN => hN N le_rfl

private theorem not_weakUniformPACLearnable_of_margin_contra
    {inLen : ℕ → ℕ} {C : ∀ n, ConceptClass (BitString n) Bool} {a : ℝ} (ha : 0 < a)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) (hinLen_top : Tendsto inLen atTop atTop)
    (hstep : ∀ (L : UniformPACLearner) (m : ℕ → ℕ) (c d : ℕ),
      ComputableInPolyTime m encUnary encUnary →
      ∃ f : ℕ → ℝ≥0, Negligible f ∧ ∀ R : ℕ → ℕ, (∀ κ, 0 < R κ) →
        (∀ᶠ κ in atTop, L.LearnsAt (inLen κ) (m (inLen κ)) (C (inLen κ))
          (1 / 2 - 1 / (polyMargin c d κ : ℝ)) (1 - 1 / (R κ : ℝ))) →
        ∀ᶠ κ in atTop, a / ((polyMargin c d κ : ℝ) * (R κ : ℝ)) -
          Real.exp (-((κ + 2 : ℕ) : ℝ)) ≤ f κ) :
    ¬ WeakUniformPACLearnable C := by
  rw [weakUniformPACLearnable_iff]
  rintro ⟨L, m, p, r, hm, hp, hr, hp0, hr0, hLe⟩
  obtain ⟨c, d, hPge⟩ := exists_polyMargin_ge (hp.comp hinLen.polynomiallyBounded)
  obtain ⟨f, hneg, hbound⟩ := hstep L m c d hm
  refine contradiction_of_negligible_ge_inv_sub_exp hneg
    (computableInPolyTime_polyMargin c d).polynomiallyBounded (hr.comp hinLen.polynomiallyBounded)
    (one_le_polyMargin c d) (fun κ => hr0 (inLen κ)) ha
    (hbound (fun κ => r (inLen κ)) (fun κ => hr0 (inLen κ)) ?_)
  filter_upwards [hinLen_top.eventually hLe] with κ hLκ
  have h1 := one_div_le_one_div_of_le (Nat.cast_pos (α := ℝ).mpr (hp0 (inLen κ)))
    (Nat.cast_le (α := ℝ).mpr (hPge κ))
  exact hLκ.mono subset_rfl (by linarith) le_rfl

private noncomputable def trainAndValidate {PK : Type}
    (sample : ℕ → PK → ProbComp (List Bool × Bool)) (inLen : ℕ → ℕ)
    (L : UniformPACLearner) (m : ℕ → ℕ) (c d κ : ℕ) (pk : PK) :
    ProbComp (List Bool × List (List Bool × Bool)) := do
  let trainRows ← OracleComp.replicate (m (inLen κ)) (sample κ pk)
  let h ← L.learn (inLen κ) trainRows
  let valRows ← OracleComp.replicate (validationSamples (polyMargin c d κ) κ) (sample κ pk)
  return (h, valRows)

private theorem isPPTOn_trainAndValidate {PK : Type} {encPK : PK ↪ List Bool}
    {sample : ℕ → PK → ProbComp (List Bool × Bool)} {inLen m : ℕ → ℕ}
    (hsamp : IsPPTOn (encProd encUnary encPK) (encProd encBits encBool) (fun p => sample p.1 p.2))
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) (L : UniformPACLearner) (c d : ℕ) :
    IsPPTOn (encProd encUnary encPK) (encProd encBits Validation.encRows)
      (fun p => trainAndValidate sample inLen L m c d p.1 p.2) := by
  have _ := computableInPolyTime_polyMargin c d
  let encP := encProd encUnary encPK
  have htrain := hsamp.replicate ((hm.comp hinLen).comp (ComputableInPolyTime.fst encUnary encPK))
  have hval := hsamp.replicate (computableInPolyTime_validationSamples.comp
    (show ComputableInPolyTime (fun p : ℕ × PK => (polyMargin c d p.1, p.1))
      encP (encProd encUnary encUnary) by realize_ppt [encP]))
  unfold trainAndValidate
  let encR := Validation.encRows
  let T1 := (ℕ × PK) × List (List Bool × Bool)
  let T2 := T1 × List Bool
  refine htrain.bind_with ((L.learn_ppt.preprocess (input := encProd encP encR)
    (prepare := fun p : T1 => (inLen p.1.1, p.2))
    (by realize_ppt [encP, encR, Validation.encRows])).bind_with
    ((hval.preprocess (input := encProd (encProd encP encR) encBits)
      (prepare := fun p : T2 => p.1.1) (by realize_ppt [encP, encR, Validation.encRows])).bind_with
      (show ComputableInPolyTime (fun p : T2 × List (List Bool × Bool) => (p.1.2, p.2)) _
        (encProd encBits encR) by realize_ppt [encP, encR, Validation.encRows]).isPPTOn))

private theorem circuitSizeClass_poly_mono {n c a b : ℕ} (h : a ≤ b) :
    circuitSizeClass n (c * a ^ c + 2) ⊆ circuitSizeClass n (c * b ^ c + 2) :=
  circuitSizeClass_mono (Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h c)) 2)

private theorem mul_lt_two_pow_two_mul {p q B : ℕ} (hp : p.size ≤ B) (hq : q.size ≤ B) :
    p * q < 2 ^ (2 * B) :=
  (Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)).trans_eq (by rw [two_mul, pow_add])

/-- Hardwiring a key `sk` into any polynomial-time two-word Boolean predicate yields a De Morgan
circuit of size polynomial in `sk.length + n`. -/
theorem exists_circuitSize_of_polyTime_keyed {F : List Bool × List Bool → Bool}
    (hF : ComputableInPolyTime F (encProd encBits encBits) encBool) :
    ∃ c : ℕ, ∀ (sk : List Bool) (n : ℕ),
      (fun x : BitString n => F (sk, List.ofFn x)) ∈
        circuitSizeClass n (c * (2 * sk.length + 1 + n + 1) ^ c + 2) := by
  obtain ⟨L, hL, hFL⟩ := Circuits.Boolean.PPoly.exists_of_polyTime hF
  obtain ⟨c, hc⟩ := Circuits.Boolean.mem_PPoly_iff_exists_mem_SIZE.mp hL
  refine ⟨c, fun sk n => ?_⟩
  set t : List (Fin n ⊕ Bool) := (delimit sk).map Sum.inr ++ List.ofFn Sum.inl
  have hlen : t.length = 2 * sk.length + 1 + n := by simp [t, length_delimit]
  rw [mem_circuitSizeClass_iff, show (fun x : BitString n => F (sk, List.ofFn x)) =
      fun x => L.slice t.length (Circuits.Boolean.substitute (fun j => t[j]) x) from
    funext fun x => by
      have hsub : List.ofFn (Circuits.Boolean.substitute (fun j : Fin t.length => t[j]) x) =
          delimit sk ++ List.ofFn x :=
        (List.ext_getElem (by simp) fun _ _ _ => by simp [Circuits.Boolean.substitute] :
          List.ofFn (Circuits.Boolean.substitute (fun j : Fin t.length => t[j]) x) =
            t.map (fun e => e.elim x id)).trans (by simp [t, List.map_ofFn, Function.comp_def])
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, hsub]
      simpa only [encProd_apply, encBits_apply] using hFL (sk, List.ofFn x)]
  exact (Circuits.Boolean.complexity_substitute_le _ _).trans
    (Nat.add_le_add_right (hlen ▸ hc t.length) 2)

/-! ### 1. General IND-CPA Bit-Encryption Decryption Unlearnability Theorem -/

section INDCPA

private noncomputable def indcpaSampleRow
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (ctToBits : ℕ → List Bool → List Bool) (κ : ℕ) (pk : List Bool) :
    ProbComp (List Bool × Bool) := do
  let b ← ProbComp.uniform Bool
  let ct ← encrypt κ pk b
  return (ctToBits κ ct, b)

/-- **Uniform strict-PPT IND-CPA adversary built from a weak PAC learner**: samples training and
validation encryptions under `pk`, trains `L`, checks empirical accuracy via `Validation.check`,
and saves `ok :: h` to predict the challenge plaintext bit (or output a fair coin on rejection). -/
noncomputable def indcpaLearnerAdversary
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (ctToBits : ℕ → List Bool → List Bool) (inLen : ℕ → ℕ)
    (L : UniformPACLearner) (m : ℕ → ℕ) (c d : ℕ) : Encryption.Adversary where
  choose κ pk := do
    let hv ← trainAndValidate (indcpaSampleRow encrypt ctToBits) inLen L m c d κ pk
    let ok := Validation.check L.eval ⟨validationCutoff (polyMargin c d κ) κ, hv.1, hv.2⟩
    return ⟨⟨false, true⟩, ok :: hv.1⟩
  guess κ state ct :=
    if state.headD false then pure (L.eval (state.tail, ctToBits κ ct)) else ProbComp.uniform Bool

variable {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
  {ctToBits : ℕ → List Bool → List Bool} {inLen : ℕ → ℕ}

/-- Uniform strict-PPT certificate for `indcpaLearnerAdversary`. -/
theorem isPPT_indcpaLearnerAdversary {m : ℕ → ℕ}
    (henc : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨κ, pk, b⟩ => encrypt κ pk b))
    (hct : ComputableInPolyTime (fun p : ℕ × List Bool => ctToBits p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) (L : UniformPACLearner) (c d : ℕ) :
    (indcpaLearnerAdversary encrypt ctToBits inLen L m c d).IsPPT := by
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encBits encBool)
      (fun p => indcpaSampleRow encrypt ctToBits p.1 p.2) := by realize_ppt [indcpaSampleRow]
  have htv := isPPTOn_trainAndValidate hsamp hinLen hm L c d
  have _ := computableInPolyTime_polyMargin c d
  refine ⟨IsPPTOn.isPPT ?_, ?_⟩
  · unfold indcpaLearnerAdversary
    let T := (ℕ × List Bool) × List Bool × List (List Bool × Bool)
    let encIn := encProd (encProd encUnary encBits) (encProd encBits Validation.encRows)
    have _ := computableInPolyTime_validationCutoff.comp
      (show ComputableInPolyTime (fun p : T => (polyMargin c d p.1.1, p.1.1))
        encIn (encProd encUnary encUnary) by realize_ppt [encIn, Validation.encRows])
    have _ := L.computableInPolyTime_check.comp
      (show ComputableInPolyTime
        (fun p : T => (validationCutoff (polyMargin c d p.1.1) p.1.1, p.2.1, p.2.2))
        encIn (encProd encUnary (encProd encBits Validation.encRows)) by
        realize_ppt [encIn, Validation.encRows])
    have hpair : ComputableInPolyTime (fun p : T => ((⟨false, true⟩ : MessagePair Bool),
        Validation.check L.eval ⟨validationCutoff (polyMargin c d p.1.1) p.1.1, p.2.1, p.2.2⟩ ::
          p.2.1)) encIn (encProd (encMessagePair encBool) encBits) := by
      realize_ppt [encIn, Validation.encRows]
    exact htv.bind_with
      (hpair.of_enc_eq (encD := Encryption.encChoiceOut encBool) fun _ => rfl).isPPTOn
  · unfold indcpaLearnerAdversary
    let G := ℕ × List Bool × List Bool
    have _ := hct.comp (show ComputableInPolyTime (fun p : G => (p.1, p.2.2))
      Encryption.encGuessInput (encProd encUnary encBits) by realize_ppt [Encryption.encGuessInput])
    exact IsPPTOn.ite (by realize_ppt [Encryption.encGuessInput])
      (L.eval_ppt.comp (show ComputableInPolyTime (fun p : G => (p.2.1.tail, ctToBits p.1 p.2.2))
        Encryption.encGuessInput Validation.encEval by
        realize_ppt [Encryption.encGuessInput, Validation.encEval])).isPPTOn
      (by realize_ppt [Encryption.encGuessInput])

private theorem indcpa_gPK_diff_ge {m : ℕ → ℕ} {C : ∀ n, ConceptClass (BitString n) Bool}
    (L : UniformPACLearner) (c d κ R : ℕ) (pk : List Bool)
    (hlen : ∀ b : Bool, ∀ ct ∈ (ProbComp.eval (encrypt κ pk b)).support,
      (ctToBits κ ct).length = inLen κ)
    (hL : L.LearnsAt (inLen κ) (m (inLen κ)) (C (inLen κ))
      (1 / 2 - 1 / (polyMargin c d κ : ℝ)) (1 - 1 / (R : ℝ)))
    (hdec : ∃ f ∈ C (inLen κ), ∀ b : Bool, ∀ ct ∈ (ProbComp.eval (encrypt κ pk b)).support,
      f (BitString.ofList (inLen κ) (ctToBits κ ct)) = b) :
    let adv := indcpaLearnerAdversary encrypt ctToBits inLen L m c d
    let gPK (bit : Bool) : Game := (ProbComp.eval (adv.choose κ pk)).bind fun ch =>
      (ProbComp.eval (encrypt κ pk bit)).bind fun ct => ProbComp.eval (adv.guess κ ch.state ct)
    1 / ((polyMargin c d κ : ℝ) * (R : ℝ)) - Real.exp (-((κ + 2 : ℕ) : ℝ)) ≤
      (gPK true true).toReal - (gPK false true).toReal := by
  intro adv gPK
  let P := polyMargin c d κ
  obtain ⟨f, hfC, hfdec⟩ := hdec
  let Db (b : Bool) := (ProbComp.eval (encrypt κ pk b)).map fun ct =>
    BitString.ofList (inLen κ) (ctToBits κ ct)
  let D := (PMF.uniformOfFintype Bool).bind fun b => if b then Db true else Db false
  have hfb (b : Bool) : ∀ x ∈ (Db b).support, f x = b := fun x hx => by
    obtain ⟨ct, hct, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact hfdec b ct hct
  have hsamp : ProbComp.eval (indcpaSampleRow encrypt ctToBits κ pk) =
      D.map fun x => (List.ofFn x, f x) := by
    simp only [indcpaSampleRow, D, Db, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    cases b <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map, PMF.bind_bind]
        exact PMF.bind_congr_on_support _ _ _ fun ct hct => by
          simp [Function.comp_def, BitString.ofFn_ofList (hlen _ ct hct), hfdec _ ct hct]
  have hgPK (bit : Bool) : gPK bit = (sampleRows D f (m (inLen κ))).bind fun trainRows =>
      (ProbComp.eval (L.learn (inLen κ) trainRows)).bind fun h =>
        (sampleRows D f (validationSamples P κ)).bind fun valRows =>
          (if bit then Db true else Db false).bind fun x =>
            ProbComp.eval (L.validatedPredict (validationCutoff P κ) h valRows (List.ofFn x)) := by
    simp only [gPK, adv, indcpaLearnerAdversary, trainAndValidate, ProbComp.eval_bind,
      ProbComp.eval_pure, eval_replicate_eq_sampleRows hsamp, PMF.bind_bind, PMF.pure_bind,
      List.headD_cons, List.tail_cons, P]
    refine PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_congr_on_support _ _ _ fun _ _ =>
      PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    cases bit <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, Db, PMF.bind_map]
        exact PMF.bind_congr_on_support _ _ _ fun ct hct => by
          simp only [Function.comp_apply, BitString.ofFn_ofList (hlen _ ct hct),
            UniformPACLearner.validatedPredict_eq]
          rfl
  simpa only [hgPK true, hgPK false, ↓reduceIte, Bool.false_eq_true] using
    prob_validatedPredict_diff_ge (k := κ) (one_le_polyMargin c d κ) L (Db false) (Db true) f
      (hfb false) (hfb true) (hL.learnsOn hfC D)

/-- **General IND-CPA Bit-Encryption Decryption Unlearnability Theorem**
([KearnsValiant1994, Sections 4-5, pp. 15-26], [KlivansSherstov2009, Section 3, Lemma 3.1,
ECCC TR06-057, pp. 6-8]): if `(keyGen, encrypt)` is a single-bit IND-CPA public-key encryption
scheme whose decryption functions (on `inLen κ`-bit normalized ciphertexts) eventually lie in
concept family `C`, then `C` is not `WeakUniformPACLearnable`. This formalizes the
zero-decryption-error (`eps = 0`, exact decryption on the full support of `keyGen` and `encrypt`
via `hdec`) polynomial-time specialization of Klivans-Sherstov Lemma 3.1 (which TR06-057 states
for arbitrary time `t(n)` and nonzero decryption error `eps(n)` with
`t(n) * eps(n) = 1 / n^(omega(1))`). -/
theorem not_weakUniformPACLearnable_of_indcpa
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {C : ∀ n, ConceptClass (BitString n) Bool}
    (henc : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨κ, pk, b⟩ => encrypt κ pk b))
    (hINDCPA : Encryption.INDCPA keyGen encrypt)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) (hinLen_top : Tendsto inLen atTop atTop)
    (hct : ComputableInPolyTime (fun p : ℕ × List Bool => ctToBits p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hlen : ∀ κ, ∀ keys ∈ (ProbComp.eval (keyGen κ)).support, ∀ b : Bool,
      ∀ ct ∈ (ProbComp.eval (encrypt κ keys.1 b)).support, (ctToBits κ ct).length = inLen κ)
    (hdec : ∀ᶠ κ in atTop, ∀ keys ∈ (ProbComp.eval (keyGen κ)).support, ∃ f ∈ C (inLen κ),
      ∀ b : Bool, ∀ ct ∈ (ProbComp.eval (encrypt κ keys.1 b)).support,
        f (BitString.ofList (inLen κ) (ctToBits κ ct)) = b) :
    ¬ WeakUniformPACLearnable C := by
  refine not_weakUniformPACLearnable_of_margin_contra one_pos hinLen hinLen_top
    fun L m c d hm => ?_
  let adv := indcpaLearnerAdversary encrypt ctToBits inLen L m c d
  refine ⟨Encryption.advantage (Encryption.game keyGen encrypt adv),
    hINDCPA adv (isPPT_indcpaLearnerAdversary henc hct hinLen hm L c d), fun R _ hLe => ?_⟩
  filter_upwards [hLe, hdec] with κ hLκ hdecκ
  have hgame (bit : Bool) : ProbComp.eval (Encryption.game keyGen encrypt adv bit κ) =
      (ProbComp.eval (keyGen κ)).bind fun keys => (ProbComp.eval (adv.choose κ keys.1)).bind
        fun ch => (ProbComp.eval (encrypt κ keys.1 bit)).bind fun ct =>
          ProbComp.eval (adv.guess κ ch.state ct) := by
    simp only [Encryption.game, Encryption.gameOn, ↓reduceIte, ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
    simp only [adv, indcpaLearnerAdversary, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    cases bit <;> rfl
  have hdiff_all : 1 / ((polyMargin c d κ : ℝ) * (R κ : ℝ)) - Real.exp (-((κ + 2 : ℕ) : ℝ)) ≤
      ((ProbComp.eval (Encryption.game keyGen encrypt adv true κ)) true).toReal -
        ((ProbComp.eval (Encryption.game keyGen encrypt adv false κ)) true).toReal := by
    rw [hgame true, hgame false]
    exact le_bind_apply_toReal_sub_of_forall _ _ _ true _ fun keys hkeys =>
      indcpa_gPK_diff_ge L c d κ (R κ) keys.1 (hlen κ keys hkeys) hLκ (hdecκ keys hkeys)
  rw [Encryption.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  linarith [neg_le_abs (((ProbComp.eval (Encryption.game keyGen encrypt adv false κ)) true).toReal
    - ((ProbComp.eval (Encryption.game keyGen encrypt adv true κ)) true).toReal)]

end INDCPA

/-! ### 2. General Trapdoor Hard-Core Predicate Unlearnability Theorem -/

section TrapdoorHardCore

/-- Challenge-bit prediction game for a trapdoor hard-core predicate: draw `(pk, sk) ← keyGen κ`,
sample `(x, b) ← sampleExample κ pk`, and test whether `P κ (pk, x)` predicts `b`. -/
@[expose] noncomputable def trapdoorHardCoreGame {PK SK : Type}
    (keyGen : ℕ → PMF (PK × SK)) (sampleExample : ℕ → PK → ProbComp (List Bool × Bool))
    (P : ℕ → PK × List Bool → ProbComp Bool) (κ : ℕ) : Game :=
  (keyGen κ).bind fun keys => (ProbComp.eval (sampleExample κ keys.1)).bind fun xb =>
    (ProbComp.eval (P κ (keys.1, xb.1))).map fun guess => decide (guess = xb.2)

/-- Uniform PPT hard-core bit predictor constructed from a weak PAC learner `L` and a PPT example
sampler `sampleExample` via `L.validatedPredict`. -/
noncomputable def trapdoorLearnerPredictor {PK : Type}
    (sampleExample : ℕ → PK → ProbComp (List Bool × Bool)) (inLen : ℕ → ℕ)
    (L : UniformPACLearner) (m : ℕ → ℕ) (c d κ : ℕ) (pkx : PK × List Bool) : ProbComp Bool := do
  let hv ← trainAndValidate sampleExample inLen L m c d κ pkx.1
  L.validatedPredict (validationCutoff (polyMargin c d κ) κ) hv.1 hv.2 pkx.2

variable {PK : Type} {sampleExample : ℕ → PK → ProbComp (List Bool × Bool)} {inLen : ℕ → ℕ}

/-- Uniform strict-PPT certificate for `trapdoorLearnerPredictor`. -/
theorem isPPTOn_trapdoorLearnerPredictor {encPK : PK ↪ List Bool} {m : ℕ → ℕ}
    (hsamp : IsPPTOn (encProd encUnary encPK) (encProd encBits encBool)
      (fun p => sampleExample p.1 p.2))
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) (L : UniformPACLearner) (c d : ℕ) :
    IsPPTOn (encProd encUnary (encProd encPK encBits)) encBool
      (fun p => trapdoorLearnerPredictor sampleExample inLen L m c d p.1 p.2) := by
  have htv := (isPPTOn_trainAndValidate hsamp hinLen hm L c d).preprocess
    (show ComputableInPolyTime (fun p : ℕ × PK × List Bool => (p.1, p.2.1))
      (encProd encUnary (encProd encPK encBits)) (encProd encUnary encPK) by realize_ppt)
  have _ := computableInPolyTime_polyMargin c d
  let T := (ℕ × PK × List Bool) × List Bool × List (List Bool × Bool)
  let encR := Validation.encRows
  let encIn := encProd (encProd encUnary (encProd encPK encBits)) (encProd encBits encR)
  have _ := computableInPolyTime_validationCutoff.comp
    (show ComputableInPolyTime (fun p : T => (polyMargin c d p.1.1, p.1.1))
      encIn (encProd encUnary encUnary) by realize_ppt [encIn, encR, Validation.encRows])
  unfold trapdoorLearnerPredictor
  exact htv.bind_with (L.isPPTOn_validatedPredict.preprocess
    (prepare := fun p : T => (validationCutoff (polyMargin c d p.1.1) p.1.1, p.2.1, p.2.2, p.1.2.2))
    (by realize_ppt [Validation.encRows]))

private theorem trapdoorHardCore_guessingAdvantage_ge_of_learnsAt {SK : Type}
    {keyGen : ℕ → PMF (PK × SK)} {m : ℕ → ℕ} {C : ∀ n, ConceptClass (BitString n) Bool}
    (hsamp_len : ∀ κ pk xb, xb ∈ (ProbComp.eval (sampleExample κ pk)).support →
      xb.1.length = inLen κ)
    (L : UniformPACLearner) (c d κ R : ℕ)
    (hL : L.LearnsAt (inLen κ) (m (inLen κ)) (C (inLen κ))
      (1 / 2 - 1 / (polyMargin c d κ : ℝ)) (1 - 1 / (R : ℝ)))
    (hconcept : ∀ keys ∈ (keyGen κ).support, ∃ f ∈ C (inLen κ),
      ∀ xb ∈ (ProbComp.eval (sampleExample κ keys.1)).support,
        f (BitString.ofList (inLen κ) xb.1) = xb.2) :
    (1 / 2 : ℝ) / ((polyMargin c d κ : ℝ) * (R : ℝ)) - Real.exp (-((κ + 2 : ℕ) : ℝ)) ≤
      (Game.guessingAdvantage (trapdoorHardCoreGame keyGen sampleExample
        (trapdoorLearnerPredictor sampleExample inLen L m c d) κ) : ℝ) := by
  let P := polyMargin c d κ
  let pred := trapdoorLearnerPredictor sampleExample inLen L m c d
  have havg : 1 / 2 + 1 / (2 * (P : ℝ) * (R : ℝ)) - Real.exp (-((κ + 2 : ℕ) : ℝ)) / 2 ≤
      ((trapdoorHardCoreGame keyGen sampleExample pred κ) true).toReal := by
    refine le_bind_apply_toReal_of_forall (keyGen κ) _ true _ fun keys hkeys => ?_
    obtain ⟨f, hfC, hfsamp⟩ := hconcept keys hkeys
    let D := (ProbComp.eval (sampleExample κ keys.1)).map fun xb => BitString.ofList (inLen κ) xb.1
    have hsamp_eq : ProbComp.eval (sampleExample κ keys.1) = D.map fun x => (List.ofFn x, f x) := by
      simp only [D, PMF.map, PMF.bind_bind]
      exact (PMF.bind_pure _).symm.trans (PMF.bind_congr_on_support _ _ _ fun xb hxb => by
        simp [Function.comp_def, BitString.ofFn_ofList (hsamp_len κ keys.1 xb hxb), hfsamp xb hxb])
    have hcomm : ((ProbComp.eval (sampleExample κ keys.1)).bind fun xb =>
          (ProbComp.eval (pred κ (keys.1, xb.1))).map fun guess => decide (guess = xb.2)) =
        (sampleRows D f (m (inLen κ))).bind fun trainRows =>
          (ProbComp.eval (L.learn (inLen κ) trainRows)).bind fun h =>
            (sampleRows D f (validationSamples P κ)).bind fun valRows =>
              D.bind fun x => (ProbComp.eval (L.validatedPredict (validationCutoff P κ) h valRows
                (List.ofFn x))).map fun b => decide (b = f x) := by
      simp only [pred, trapdoorLearnerPredictor, trainAndValidate, ProbComp.eval_bind,
        ProbComp.eval_pure, eval_replicate_eq_sampleRows hsamp_eq, PMF.map_bind, PMF.bind_bind,
        PMF.pure_bind, P]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun _ => (PMF.bind_comm _ _ _).trans
        (congrArg (PMF.bind _) (funext fun _ => (PMF.bind_comm _ _ _).trans
          (congrArg (PMF.bind _) (funext fun _ => by
            rw [hsamp_eq, PMF.bind_map]
            rfl)))))
    rw [hcomm]
    exact prob_validatedPredict_eq_ge (k := κ) (one_le_polyMargin c d κ) L D f
      (hL.learnsOn hfC D)
  rw [Game.coe_guessingAdvantage, Game.coe_succProbability]
  linarith [(Real.exp_pos (-((κ + 2 : ℕ) : ℝ))).le,
    show (1 / 2 : ℝ) / ((P : ℝ) * (R : ℝ)) = 1 / (2 * (P : ℝ) * (R : ℝ)) by ring,
    le_abs_self (((trapdoorHardCoreGame keyGen sampleExample pred κ) true).toReal - 1 / 2)]

/-- **General Trapdoor Hard-Core Predicate Unlearnability Theorem**: if `(pk, sk) ← keyGen κ` has a
uniform PPT example sampler `sampleExample κ pk` generating `(x, b)` of length `inLen κ` whose
label `b` agrees with a concept `c_sk ∈ C (inLen κ)` and is computationally unpredictable from
`(pk, x)` by uniform PPT predictors, then `C` is not `WeakUniformPACLearnable`. -/
theorem not_weakUniformPACLearnable_of_trapdoorHardCore {SK : Type} {encPK : PK ↪ List Bool}
    {keyGen : ℕ → PMF (PK × SK)} {C : ∀ n, ConceptClass (BitString n) Bool}
    (hsamp_ppt : IsPPTOn (encProd encUnary encPK) (encProd encBits encBool)
      (fun p => sampleExample p.1 p.2))
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) (hinLen_top : Tendsto inLen atTop atTop)
    (hsamp_len : ∀ κ pk xb, xb ∈ (ProbComp.eval (sampleExample κ pk)).support →
      xb.1.length = inLen κ)
    (hconcept : ∀ᶠ κ in atTop, ∀ keys ∈ (keyGen κ).support, ∃ f ∈ C (inLen κ),
      ∀ xb ∈ (ProbComp.eval (sampleExample κ keys.1)).support,
        f (BitString.ofList (inLen κ) xb.1) = xb.2)
    (hHard : ∀ P : ℕ → PK × List Bool → ProbComp Bool,
      IsPPTOn (encProd encUnary (encProd encPK encBits)) encBool (fun p => P p.1 p.2) →
      Negligible fun κ => Game.guessingAdvantage (trapdoorHardCoreGame keyGen sampleExample P κ)) :
    ¬ WeakUniformPACLearnable C := by
  refine not_weakUniformPACLearnable_of_margin_contra (by norm_num : (0 : ℝ) < 1 / 2)
    hinLen hinLen_top fun L m c d hm => ?_
  let pred := trapdoorLearnerPredictor sampleExample inLen L m c d
  refine ⟨fun κ => Game.guessingAdvantage (trapdoorHardCoreGame keyGen sampleExample pred κ),
    hHard pred (isPPTOn_trapdoorLearnerPredictor hsamp_ppt hinLen hm L c d), fun R _ hLe => ?_⟩
  filter_upwards [hLe, hconcept] with κ hLκ hconκ using
    trapdoorHardCore_guessingAdvantage_ge_of_learnsAt hsamp_len L c d κ (R κ) hLκ hconκ

end TrapdoorHardCore

/-! ### 3. Kearns-Valiant (1994) Theorem 7: Trapdoor OWF & RSA Strong-Learning Hardness -/

/-- The bit-inversion concept on `imgLen + idxLen` input bits for trapdoor inverter `inv : ℕ → ℕ`:
reads the `imgLen`-bit image `y` and `idxLen`-bit index `i` and outputs `(inv y).testBit i`
([KearnsValiant1994, Section 7, Theorem 7, pp. 29-30]). Rather than the paper's `n` separate
fixed-bit-index concepts `c_i`, this bundles `(y, i)` into one indexed concept, yielding the same
`P/poly` headline while running the learner once. -/
def bitInvConcept (imgLen idxLen : ℕ) (inv : ℕ → ℕ) : BooleanFunction (imgLen + idxLen) :=
  fun z => (inv (ofBits ((List.ofFn z).take imgLen))).testBit (ofBits ((List.ofFn z).drop imgLen))

/-- Pointwise evaluation of `bitInvConcept`. -/
@[simp, scoped grind =]
theorem bitInvConcept_apply (imgLen idxLen : ℕ) (inv : ℕ → ℕ) (z : BitString (imgLen + idxLen)) :
    bitInvConcept imgLen idxLen inv z =
      (inv (ofBits ((List.ofFn z).take imgLen))).testBit (ofBits ((List.ofFn z).drop imgLen)) := by
  unfold bitInvConcept
  rfl

/-- Evaluating `bitInvConcept` on concatenated fixed-width `lowBits` encodings of `y < 2 ^ imgLen`
and `i < 2 ^ idxLen` yields `(inv y).testBit i`. -/
theorem bitInvConcept_lowBits {imgLen idxLen y i : ℕ} (hy : y < 2 ^ imgLen) (hi : i < 2 ^ idxLen)
    (inv : ℕ → ℕ) : bitInvConcept imgLen idxLen inv (BitString.ofList (imgLen + idxLen)
      (BitString.lowBits imgLen y ++ BitString.lowBits idxLen i)) = (inv y).testBit i := by
  rw [bitInvConcept_apply, BitString.ofFn_ofList (by simp), List.take_left' (by simp),
    List.drop_left' (by simp), ofBits_lowBits hy, ofBits_lowBits hi]

/-- Generic inversion game for a trapdoor one-way function family `(gen, eval, samplePreimage)`. -/
@[expose] noncomputable def trapdoorInversionGame {PK Desc : Type}
    (getPK : Desc → PK) (gen : ℕ → PMF Desc) (eval : ℕ → PK → ℕ → ℕ)
    (samplePreimage : ℕ → PK → ProbComp ℕ) (I : ℕ → PK × ℕ → ProbComp ℕ) (κ : ℕ) : Game :=
  (gen κ).bind fun desc =>
    (ProbComp.eval (samplePreimage κ (getPK desc))).bind fun x =>
      (ProbComp.eval (I κ (getPK desc, eval κ (getPK desc) x))).map fun x' => decide (x' = x)

private abbrev bitInvQuery (imgLen L y i : ℕ) : BitString (imgLen + L.size) :=
  BitString.ofList (imgLen + L.size) (BitString.lowBits imgLen y ++ BitString.lowBits L.size i)

private noncomputable def bitInvSampleRow {PK : Type} (eval : ℕ → PK → ℕ → ℕ)
    (samplePreimage : ℕ → PK → ProbComp ℕ) (imgLen bitLen : ℕ → ℕ) (κ : ℕ) (pk : PK) :
    ProbComp (List Bool × Bool) := do
  let x ← samplePreimage κ pk
  let i ← ProbComp.sampleModNat (κ + (encNat (bitLen κ)).length) (bitLen κ)
  return (BitString.lowBits (imgLen κ) (eval κ pk x) ++
    BitString.lowBits (bitLen κ).size i, x.testBit i)

/-- **Kearns-Valiant Theorem 7 bit-by-bit inverter**: trains a strong PAC learner on labeled
bit-inversion examples `(eval κ pk x, i) ↦ x.testBit i` at accuracy `1 / (4 * bitLen κ)` and
reconstructs all `bitLen κ` bits of the preimage of `y` ([KearnsValiant1994, pp. 29-30]). -/
noncomputable def bitInvInverter {PK : Type} (eval : ℕ → PK → ℕ → ℕ)
    (samplePreimage : ℕ → PK → ProbComp ℕ) (imgLen bitLen : ℕ → ℕ)
    (learn : ℕ → ℕ → ℕ → List (List Bool × Bool) → ProbComp (List Bool))
    (evalH : List Bool × List Bool → Bool) (m : ℕ → ℕ → ℕ → ℕ)
    (κ : ℕ) (pky : PK × ℕ) : ProbComp ℕ := do
  let inLen := imgLen κ + (bitLen κ).size
  let trainRows ← OracleComp.replicate (m inLen (4 * bitLen κ) 2)
    (bitInvSampleRow eval samplePreimage imgLen bitLen κ pky.1)
  let h ← learn inLen (4 * bitLen κ) 2 trainRows
  let yBits := BitString.lowBits (imgLen κ) pky.2
  let bits := (List.range (bitLen κ)).map fun i =>
    evalH (h, yBits ++ BitString.lowBits (bitLen κ).size i)
  return ofBits bits

section BitInv

variable {PK : Type} {eval : ℕ → PK → ℕ → ℕ} {samplePreimage : ℕ → PK → ProbComp ℕ}
  {imgLen bitLen : ℕ → ℕ}

private theorem computableInPolyTime_size {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun κ => (f κ).size) encUnary encUnary :=
  ((ComputableInPolyTime.encoding_length encNat).comp
    (ComputableInPolyTime.unary_to_binary.comp hf)).of_enc_eq fun κ =>
      congrArg encUnary (Nat.size_eq_bits_len (f κ)).symm

private theorem isPPTOn_bitInvSampleRow {encPK : PK ↪ List Bool}
    (heval : ComputableInPolyTime (fun p : ℕ × PK × ℕ => eval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encPK encNat)) encNat)
    (hsamp : IsPPTOn (encProd encUnary encPK) encNat (fun p => samplePreimage p.1 p.2))
    (himg : ComputableInPolyTime imgLen encUnary encUnary)
    (hbit : ComputableInPolyTime bitLen encUnary encUnary) :
    IsPPTOn (encProd encUnary encPK) (encProd encBits encBool)
      (fun p => bitInvSampleRow eval samplePreimage imgLen bitLen p.1 p.2) := by
  have hbitNat := ComputableInPolyTime.unary_to_binary.comp hbit
  have hsize := computableInPolyTime_size hbit
  let enc1 := encProd (encProd encUnary encPK) encNat
  let encS := encProd enc1 encNat
  have hbit1 := hbitNat.comp (show ComputableInPolyTime (fun p : (ℕ × PK) × ℕ => p.1.1)
    enc1 encUnary by realize_ppt [enc1])
  have hi : IsPPTOn enc1 encNat (fun p =>
      ProbComp.sampleModNat (p.1.1 + (encNat (bitLen p.1.1)).length) (bitLen p.1.1)) :=
    isPPTOn_sampleModNat (by
      have _ := (ComputableInPolyTime.encoding_length encNat).comp hbit1
      realize_ppt [enc1]) hbit1
  have hq1 : ComputableInPolyTime (fun p : ((ℕ × PK) × ℕ) × ℕ => p.1.1.1) encS encUnary := by
    realize_ppt [encS, enc1]
  have _ := ComputableInPolyTime.bitsLow (himg.comp hq1) (heval.comp (show ComputableInPolyTime
    (fun p : ((ℕ × PK) × ℕ) × ℕ => (p.1.1.1, p.1.1.2, p.1.2)) encS
    (encProd encUnary (encProd encPK encNat)) by realize_ppt [encS, enc1]))
  have _ := ComputableInPolyTime.bitsLow (hsize.comp hq1) (ComputableInPolyTime.snd enc1 encNat)
  have _ := ComputableInPolyTime.binary_testBit_binary
    (show ComputableInPolyTime (fun p : ((ℕ × PK) × ℕ) × ℕ => p.1.2) encS encNat by
      realize_ppt [encS, enc1]) (ComputableInPolyTime.snd enc1 encNat)
  unfold bitInvSampleRow
  exact hsamp.bind_with (hi.bind_with (show ComputableInPolyTime _ encS (encProd encBits encBool) by
    realize_ppt [encS, enc1]).isPPTOn)

/-- Uniform strict-PPT certificate for `bitInvInverter`. -/
theorem isPPTOn_bitInvInverter {encPK : PK ↪ List Bool}
    {learn : ℕ → ℕ → ℕ → List (List Bool × Bool) → ProbComp (List Bool)}
    {evalH : List Bool × List Bool → Bool} {m : ℕ → ℕ → ℕ → ℕ}
    (heval : ComputableInPolyTime (fun p : ℕ × PK × ℕ => eval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encPK encNat)) encNat)
    (hsamp : IsPPTOn (encProd encUnary encPK) encNat (fun p => samplePreimage p.1 p.2))
    (himg : ComputableInPolyTime imgLen encUnary encUnary)
    (hbit : ComputableInPolyTime bitLen encUnary encUnary)
    (hlearn : IsPPTOn (encProd encUnary (encProd encUnary (encProd encUnary Validation.encRows)))
      encBits (fun p => learn p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hevalH : ComputableInPolyTime evalH Validation.encEval encBool)
    (hm : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => m p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encUnary) :
    IsPPTOn (encProd encUnary (encProd encPK encNat)) encNat
      (fun p => bitInvInverter eval samplePreimage imgLen bitLen learn evalH m p.1 p.2) := by
  have hsize := computableInPolyTime_size hbit
  have _ : ComputableInPolyTime (fun κ => imgLen κ + (bitLen κ).size) encUnary encUnary := by
    realize_ppt
  let encA := encProd encUnary (encProd encPK encNat)
  let encR := Validation.encRows
  let encB := encProd encA (encProd encR encBits)
  let encQ := encProd encB encUnary
  let B := (ℕ × PK × ℕ) × List (List Bool × Bool) × List Bool
  have htrain := ((isPPTOn_bitInvSampleRow heval hsamp himg hbit).preprocess
    (show ComputableInPolyTime (fun p : ℕ × PK × ℕ => (p.1, p.2.1)) encA
      (encProd encUnary encPK) by realize_ppt [encA])).replicate (hm.comp
    (show ComputableInPolyTime
      (fun p : ℕ × PK × ℕ => (imgLen p.1 + (bitLen p.1).size, 4 * bitLen p.1, 2)) encA
      (encProd encUnary (encProd encUnary encUnary)) by realize_ppt [encA]))
  unfold bitInvInverter
  refine htrain.bind_with ((hlearn.preprocess (input := encProd encA encR)
    (prepare := fun p : (ℕ × PK × ℕ) × List (List Bool × Bool) =>
      (imgLen p.1.1 + (bitLen p.1.1).size, 4 * bitLen p.1.1, 2, p.2))
    (by realize_ppt [encA, encR, Validation.encRows])).bind_with ?_)
  have hqκ : ComputableInPolyTime (fun q : B × ℕ => q.1.1.1) encQ encUnary := by
    realize_ppt [encQ, encB, encA, encR, Validation.encRows]
  have hbitFn : ComputableInPolyTime (fun q : B × ℕ => evalH (q.1.2.2,
      BitString.lowBits (imgLen q.1.1.1) q.1.1.2.2 ++ BitString.lowBits (bitLen q.1.1.1).size q.2))
      encQ encBool := by
    have _ := ComputableInPolyTime.bitsLow (himg.comp hqκ)
      (show ComputableInPolyTime (fun q : B × ℕ => q.1.1.2.2) encQ encNat by
        realize_ppt [encQ, encB, encA, encR, Validation.encRows])
    have _ := ComputableInPolyTime.bitsLow (hsize.comp hqκ)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encB encUnary))
    exact hevalH.comp
      (by realize_ppt [encQ, encB, encA, encR, Validation.encEval, Validation.encRows])
  have hrange := ComputableInPolyTime.range.comp (hbit.comp
    ((ComputableInPolyTime.fst encUnary (encProd encPK encNat)).comp
      (ComputableInPolyTime.fst encA (encProd encR encBits))))
  exact (ComputableInPolyTime.bitsToNat.comp ((ComputableInPolyTime.mapToBitsWithInput
    (f := fun (p : B) (i : ℕ) => evalH (p.2.2, BitString.lowBits (imgLen p.1.1) p.1.2.2 ++
      BitString.lowBits (bitLen p.1.1).size i)) hrange hbitFn).comp
    (show ComputableInPolyTime (fun p : ((ℕ × PK × ℕ) × List (List Bool × Bool)) × List Bool =>
      (p.1.1, p.1.2, p.2)) (encProd (encProd encA encR) encBits) encB by
      realize_ppt [encB, encA, encR, Validation.encRows]))).isPPTOn

end BitInv

section BitByBit

variable {imgLen L κ : ℕ} (hLpos : 0 < L) (μx : PMF ℕ) (evalFn inv : ℕ → ℕ)
  (hpred : BitString (imgLen + L.size) → Bool)

private theorem bitByBit_uniform_err_le
    (herr : distError (μx.bind fun x => (ProbComp.eval (ProbComp.sampleModNat
      (κ + (encNat L).length) L)).map fun i => bitInvQuery imgLen L (evalFn x) i)
      (bitInvConcept imgLen L.size inv) hpred ≤ 1 / (4 * (L : ℝ))) :
    haveI : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
    ((μx.bind fun x => (PMF.uniformOfFintype (Fin L)).map fun i =>
        decide (hpred (bitInvQuery imgLen L (evalFn x) i.val) ≠
          bitInvConcept imgLen L.size inv (bitInvQuery imgLen L (evalFn x) i.val))) true).toReal ≤
      1 / (4 * (L : ℝ)) + 1 / (2 : ℝ) ^ κ := by
  have : NeZero L := ⟨hLpos.ne'⟩
  have : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
  let f (x i : ℕ) := decide (hpred (bitInvQuery imgLen L (evalFn x) i) ≠
    bitInvConcept imgLen L.size inv (bitInvQuery imgLen L (evalFn x) i))
  let g₁ (x : ℕ) : Game := (ProbComp.eval (ProbComp.sampleModNat (κ + (encNat L).length) L)).bind
    fun i => PMF.pure (f x i)
  let g₂ (x : ℕ) : Game := (PMF.uniformOfFintype (Fin L)).bind fun i => PMF.pure (f x i.val)
  have hcoe : (Game.advantage (μx.bind g₁) (μx.bind g₂) : ℝ) ≤ 1 / (2 : ℝ) ^ κ := by
    exact_mod_cast Game.advantage_bind_le_of_support μx g₁ g₂ fun _ _ =>
      advantage_bind_sampleModNat_le_inv_two_pow κ L _
  have hsamp_err : ((μx.bind g₁) true).toReal = distError (μx.bind fun x =>
      (ProbComp.eval (ProbComp.sampleModNat (κ + (encNat L).length) L)).map
        fun i => bitInvQuery imgLen L (evalFn x) i) (bitInvConcept imgLen L.size inv) hpred := by
    rw [distError_eq_map_true]
    exact congrArg (fun p : PMF Bool => (p true).toReal)
      (by simp [g₁, f, PMF.map, PMF.bind_bind, Function.comp_def])
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hsamp_err] at hcoe
  simpa only [g₂, f, PMF.map, Function.comp_def] using
    (show ((μx.bind g₂) true).toReal ≤ 1 / (4 * (L : ℝ)) + 1 / (2 : ℝ) ^ κ by
      linarith [(abs_le.mp hcoe).1])

include hLpos in
private theorem bitByBit_sum_bad_le
    (hsupp : ∀ x ∈ μx.support, x < 2 ^ L ∧ evalFn x < 2 ^ imgLen ∧ inv (evalFn x) = x)
    (herr : distError (μx.bind fun x => (ProbComp.eval (ProbComp.sampleModNat
      (κ + (encNat L).length) L)).map fun i => bitInvQuery imgLen L (evalFn x) i)
      (bitInvConcept imgLen L.size inv) hpred ≤ 1 / (4 * (L : ℝ))) :
    ∑ i : Fin L, (μx.toOuterMeasure
        {x | hpred (bitInvQuery imgLen L (evalFn x) i.val) ≠ x.testBit i.val}).toReal ≤
      1 / 4 + (L : ℝ) / (2 : ℝ) ^ κ := by
  have : NeZero L := ⟨hLpos.ne'⟩
  have : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
  let q (x i : ℕ) := bitInvQuery imgLen L (evalFn x) i
  let c := bitInvConcept imgLen L.size inv
  let S : ℝ := ∑ i : Fin L, (μx.toOuterMeasure {x | hpred (q x i.val) ≠ x.testBit i.val}).toReal
  have havg : S / (L : ℝ) = ((μx.bind fun x => (PMF.uniformOfFintype (Fin L)).map fun i =>
        decide (hpred (q x i.val) ≠ c (q x i.val))) true).toReal := by
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm μx (PMF.uniformOfFintype (Fin L)) _, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)]
    simp only [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum, div_eq_inv_mul, S]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← PMF.toOuterMeasure_apply_singleton,
      show (μx.bind fun x => PMF.pure (decide (hpred (q x i.val) ≠ c (q x i.val)))) =
        μx.map _ from rfl, PMF.toOuterMeasure_map_apply]
    exact congrArg ENNReal.toReal (PMF.toOuterMeasure_congr_on_support μx fun x hx => by
      obtain ⟨_, hy, hinv⟩ := hsupp x hx
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
        c, q, bitInvQuery, bitInvConcept_lowBits hy (i.isLt.trans (Nat.lt_size_self L)) inv, hinv])
  have hLposR : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  have hle := (div_le_iff₀ hLposR).mp
    (havg.trans_le (bitByBit_uniform_err_le (κ := κ) hLpos μx evalFn inv hpred herr))
  linarith [show (1 / (4 * (L : ℝ)) + 1 / (2 : ℝ) ^ κ) * L = 1 / 4 + (L : ℝ) / (2 : ℝ) ^ κ by
    field_simp [hLposR.ne']]

end BitByBit

/-- Bit-by-bit reconstruction union bound ([KearnsValiant1994, Section 7, Theorem 7, pp. 29-30]):
any hypothesis with error at most `1 / (4 * L)` on bit-inversion queries recovers the full `L`-bit
preimage `x` with probability at least `3 / 4 - L / 2 ^ κ`. -/
theorem bitByBit_reconstruct_prob_ge {imgLen L κ : ℕ} (hLpos : 0 < L)
    (μx : PMF ℕ) (evalFn : ℕ → ℕ) (inv : ℕ → ℕ) (hpred : BitString (imgLen + L.size) → Bool)
    (hsupp : ∀ x ∈ μx.support, x < 2 ^ L ∧ evalFn x < 2 ^ imgLen ∧ inv (evalFn x) = x)
    (herr : distError (μx.bind fun x => (ProbComp.eval (ProbComp.sampleModNat
        (κ + (encNat L).length) L)).map fun i => BitString.ofList (imgLen + L.size)
          (BitString.lowBits imgLen (evalFn x) ++ BitString.lowBits L.size i))
      (bitInvConcept imgLen L.size inv) hpred ≤ 1 / (4 * (L : ℝ))) :
    3 / 4 - (L : ℝ) / (2 : ℝ) ^ κ ≤
      ((μx.map fun x => decide (ofBits ((List.range L).map fun i =>
        hpred (BitString.ofList (imgLen + L.size)
          (BitString.lowBits imgLen (evalFn x) ++ BitString.lowBits L.size i))) = x))
        true).toReal := by
  let r (x : ℕ) := ofBits ((List.range L).map fun i => hpred (bitInvQuery imgLen L (evalFn x) i))
  let bad (i : Fin L) : Set ℕ :=
    {x | hpred (bitInvQuery imgLen L (evalFn x) i.val) ≠ x.testBit i.val}
  have hsub : μx.toOuterMeasure {x | r x ≠ x} ≤ μx.toOuterMeasure (⋃ i : Fin L, bad i) := by
    refine (PMF.toOuterMeasure_congr_on_support μx (t := {x | x ∈ μx.support ∧ r x ≠ x})
      fun _ hx => (and_iff_right hx).symm).trans_le (μx.toOuterMeasure.mono fun x ⟨hx, hne⟩ => ?_)
    by_contra hall
    simp only [Set.mem_iUnion, bad, Set.mem_ofPred_eq, not_exists, not_not] at hall
    have hlist : ((List.range L).map fun i => hpred (bitInvQuery imgLen L (evalFn x) i)) =
        BitString.lowBits L x := List.ext_getElem (by simp) fun j hj _ => by
      simpa [BitString.lowBits] using hall ⟨j, by simpa using hj⟩
    exact hne (by simpa only [r, hlist] using ofBits_lowBits (hsupp x hx).1)
  have hfail : (μx.toOuterMeasure {x | r x ≠ x}).toReal ≤ 1 / 4 + (L : ℝ) / (2 : ℝ) ^ κ := by
    have htr := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun i _ => PMF.toOuterMeasure_ne_top μx (bad i))
      (hsub.trans (MeasureTheory.measure_iUnion_fintype_le μx.toOuterMeasure bad))
    rw [ENNReal.toReal_sum fun _ _ => PMF.toOuterMeasure_ne_top _ _] at htr
    exact htr.trans (bitByBit_sum_bad_le (κ := κ) hLpos μx evalFn inv hpred hsupp herr)
  have : (μx.toOuterMeasure {x | r x = x}).toReal + (μx.toOuterMeasure {x | r x ≠ x}).toReal = 1 :=
    PMF.toOuterMeasure_toReal_add_compl μx {x | r x = x}
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    show (fun x => decide (r x = x)) ⁻¹' {true} = {x | r x = x} from Set.ext fun _ => by simp]
  linarith

section TrapdoorOWF

variable {PK : Type} {eval : ℕ → PK → ℕ → ℕ} {samplePreimage : ℕ → PK → ProbComp ℕ}
  {imgLen bitLen : ℕ → ℕ} {C : ∀ n, ConceptClass (BitString n) Bool}

/-- Per-key quantitative inversion lower bound for `bitInvInverter`
([KearnsValiant1994, Section 7, Theorem 7, pp. 29-30]): if the strong learner achieves error
`1 / (4 * bitLen κ)` with failure at most `1 / 2`, then `bitInvInverter` inverts a fresh image with
probability at least `(1 / 2) * (3 / 4 - bitLen κ / 2 ^ κ)`. -/
theorem bitInvInverter_prob_ge_of_learnsAt
    {learn : ℕ → ℕ → ℕ → List (List Bool × Bool) → ProbComp (List Bool)}
    {evalH : List Bool × List Bool → Bool} {m : ℕ → ℕ → ℕ → ℕ}
    (κ : ℕ) (pk : PK) (hbit0 : 0 < bitLen κ)
    (hLκ : ∀ a b : ℕ, 0 < a → 0 < b → ∀ f ∈ C (imgLen κ + (bitLen κ).size),
      ∀ D : PMF (BitString (imgLen κ + (bitLen κ).size)),
        (((sampleRows D f (m (imgLen κ + (bitLen κ).size) a b)).bind fun rows =>
            ProbComp.eval (learn (imgLen κ + (bitLen κ).size) a b rows)).toOuterMeasure
          {h | 1 / (a : ℝ) < distError D f (fun x => evalH (h, List.ofFn x))}).toReal ≤ 1 / (b : ℝ))
    (hcon : ∃ inv : ℕ → ℕ, bitInvConcept (imgLen κ) (bitLen κ).size inv ∈
        C (imgLen κ + (bitLen κ).size) ∧
      ∀ x ∈ (ProbComp.eval (samplePreimage κ pk)).support,
        x < 2 ^ bitLen κ ∧ eval κ pk x < 2 ^ imgLen κ ∧ inv (eval κ pk x) = x) :
    (1 / 2 : ℝ) * (3 / 4 - (bitLen κ : ℝ) / (2 : ℝ) ^ κ) ≤
      (((ProbComp.eval (samplePreimage κ pk)).bind fun x =>
        (ProbComp.eval (bitInvInverter eval samplePreimage imgLen bitLen learn evalH m κ
          (pk, eval κ pk x))).map fun x' => decide (x' = x)) true).toReal := by
  by_cases hneg : 3 / 4 - (bitLen κ : ℝ) / (2 : ℝ) ^ κ ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg).trans ENNReal.toReal_nonneg
  let inLen := imgLen κ + (bitLen κ).size
  obtain ⟨inv, hinvC, hsupp⟩ := hcon
  let μx := ProbComp.eval (samplePreimage κ pk)
  let D : PMF (BitString inLen) := μx.bind fun x =>
    (ProbComp.eval (ProbComp.sampleModNat (κ + (encNat (bitLen κ)).length) (bitLen κ))).map
      fun i => bitInvQuery (imgLen κ) (bitLen κ) (eval κ pk x) i
  let c := bitInvConcept (imgLen κ) (bitLen κ).size inv
  have hsamp_row : ProbComp.eval (bitInvSampleRow eval samplePreimage imgLen bitLen κ pk) =
      D.map fun z => (List.ofFn z, c z) := by
    simp only [bitInvSampleRow, D, μx, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun x hx =>
      PMF.bind_congr_on_support _ _ _ fun i hi => ?_
    obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (ProbComp.eval_sampleModNat .. ▸ hi)
    simp only [Function.comp_def, PMF.pure_bind, c, bitInvQuery,
      BitString.ofFn_ofList (by simp : (BitString.lowBits (imgLen κ) (eval κ pk x) ++
        BitString.lowBits (bitLen κ).size (r.val % bitLen κ)).length = imgLen κ + (bitLen κ).size),
      bitInvConcept_lowBits (hsupp x hx).2.1 ((Nat.mod_lt _ hbit0).trans (Nat.lt_size_self _)) inv,
      (hsupp x hx).2.2]
  let μh := (sampleRows D c (m inLen (4 * bitLen κ) 2)).bind fun rows =>
    ProbComp.eval (learn inLen (4 * bitLen κ) 2 rows)
  let good : Set (List Bool) :=
    {h | distError D c (fun z => evalH (h, List.ofFn z)) ≤ 1 / (4 * (bitLen κ : ℝ))}
  have hgood : (1 / 2 : ℝ) ≤ (μh.toOuterMeasure good).toReal := by
    have hbad : (μh.toOuterMeasure goodᶜ).toReal ≤ 1 / ((2 : ℕ) : ℝ) :=
      (Set.ext fun _ => by simp [good, Nat.cast_mul] : goodᶜ =
        {h | 1 / ((4 * bitLen κ : ℕ) : ℝ) < distError D c (fun z => evalH (h, List.ofFn z))}) ▸
        hLκ (4 * bitLen κ) 2 (Nat.mul_pos (by decide) hbit0) (by decide) c hinvC D
    linarith [PMF.toOuterMeasure_toReal_add_compl μh good,
      show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
  let fH (h : List Bool) := μx.map fun x => decide (ofBits ((List.range (bitLen κ)).map fun i =>
    evalH (h, BitString.lowBits (imgLen κ) (eval κ pk x) ++
      BitString.lowBits (bitLen κ).size i)) = x)
  have hswap : ((μx.bind fun x => (ProbComp.eval (bitInvInverter eval samplePreimage imgLen bitLen
      learn evalH m κ (pk, eval κ pk x))).map fun x' => decide (x' = x))) = μh.bind fH := by
    simp only [bitInvInverter, μh, fH, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_replicate_eq_sampleRows hsamp_row, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
  rw [hswap]
  have hbound := mul_toOuterMeasure_le_bind_toReal μh fH true good
    (c := 3 / 4 - (bitLen κ : ℝ) / (2 : ℝ) ^ κ) (le_of_not_ge hneg)
    (by linarith [show (0 : ℝ) ≤ (bitLen κ : ℝ) / (2 : ℝ) ^ κ by positivity]) fun h hh => by
    refine (bitByBit_reconstruct_prob_ge (κ := κ) hbit0 μx (eval κ pk) inv
      (fun z => evalH (h, List.ofFn z)) hsupp hh).trans_eq (congrArg (fun p : PMF Bool =>
        (p true).toReal) (congrArg (fun g => μx.map g) (funext fun x => ?_)))
    congr 3
    exact List.map_congr_left fun _ _ => congrArg (fun w => evalH (h, w))
      (BitString.ofFn_ofList (by simp))
  nlinarith

/-- **Kearns-Valiant (1994) Theorem 7 (general trapdoor one-way function form)**
([KearnsValiant1994, Section 7, Theorem 7, pp. 29-30]): any strong trapdoor one-way function
family implies strong uniform PPT PAC unlearnability (`¬ UniformPACLearnable C`) of any concept
family `C` containing its single-indexed bit-inversion concepts `bitInvConcept` (bundling the
paper's `n` fixed-bit-index concepts `c_i` into one concept so the learner is run once). Whereas
Kearns-Valiant Section 7 Theorem 7 (pp. 29-30) assumes only weak `alpha(n) >= 1 / p(n)` trapdoor
schemes (inversion failure probability `>= 1 / p(n)`), this theorem specializes Theorem 7 to strong
(`Negligible` inversion probability) trapdoor one-way functions, invoking the learner at fixed
confidence `1 / 2` to achieve inversion probability converging to `3 / 8`. -/
theorem not_uniformPACLearnable_of_trapdoorOneWay {Desc : Type} {encPK : PK ↪ List Bool}
    {getPK : Desc → PK} {gen : ℕ → PMF Desc}
    (heval : ComputableInPolyTime (fun p : ℕ × PK × ℕ => eval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encPK encNat)) encNat)
    (hsamp : IsPPTOn (encProd encUnary encPK) encNat (fun p => samplePreimage p.1 p.2))
    (himg : ComputableInPolyTime imgLen encUnary encUnary)
    (hbit : ComputableInPolyTime bitLen encUnary encUnary)
    (hbit0 : ∀ᶠ κ in atTop, 0 < bitLen κ)
    (hinLen_top : Tendsto (fun κ => imgLen κ + (bitLen κ).size) atTop atTop)
    (hconcept : ∀ᶠ κ in atTop, ∀ desc ∈ (gen κ).support, ∃ inv : ℕ → ℕ,
      bitInvConcept (imgLen κ) (bitLen κ).size inv ∈ C (imgLen κ + (bitLen κ).size) ∧
      ∀ x ∈ (ProbComp.eval (samplePreimage κ (getPK desc))).support,
        x < 2 ^ bitLen κ ∧ eval κ (getPK desc) x < 2 ^ imgLen κ ∧ inv (eval κ (getPK desc) x) = x)
    (hOWF : ∀ I : ℕ → PK × ℕ → ProbComp ℕ,
      IsPPTOn (encProd encUnary (encProd encPK encNat)) encNat (fun p => I p.1 p.2) →
      Negligible fun κ => Game.succProbability
        (trapdoorInversionGame getPK gen eval samplePreimage I κ)) :
    ¬ UniformPACLearnable C := by
  rw [uniformPACLearnable_iff]
  rintro ⟨learn, evalH, m, hlearn, hevalH, hm, hLe⟩
  let I := bitInvInverter eval samplePreimage imgLen bitLen learn evalH m
  have hneg := hOWF I (isPPTOn_bitInvInverter heval hsamp himg hbit hlearn hevalH hm)
  have _ : PolynomiallyBounded bitLen := hbit.polynomiallyBounded
  have hLtail : Negligible fun κ => (bitLen κ : ℝ≥0) / (2 : ℝ≥0) ^ κ := by negligible
  have hcontra : ∀ᶠ (_κ : ℕ) in atTop, False := by
    filter_upwards [hinLen_top.eventually hLe, hbit0, hconcept,
      hneg.eventually_le_inv_polynomial (p := fun _ => 8) (PolynomiallyBounded.const 8)
        (fun _ => by decide),
      hLtail.eventually_le_inv_polynomial (p := fun _ => 4) (PolynomiallyBounded.const 4)
        (fun _ => by decide)] with κ hLκ hbit0κ hconκ hsm hLsm
    have hLsmR : (bitLen κ : ℝ) / (2 : ℝ) ^ κ ≤ 1 / 4 := by
      simpa [NNReal.coe_div, NNReal.coe_pow] using
        (hLsm : (((bitLen κ : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ) ≤ (1 / (4 : ℕ) : ℝ))
    have havg : (1 / 2 : ℝ) * (3 / 4 - (bitLen κ : ℝ) / (2 : ℝ) ^ κ) ≤
        (Game.succProbability (trapdoorInversionGame getPK gen eval samplePreimage I κ) : ℝ) :=
      (Game.coe_succProbability _).symm ▸ le_bind_apply_toReal_of_forall (gen κ) _ true _
        fun desc hdesc => bitInvInverter_prob_ge_of_learnsAt κ (getPK desc) hbit0κ hLκ
          (hconκ desc hdesc)
    linarith [show (Game.succProbability
        (trapdoorInversionGame getPK gen eval samplePreimage I κ) : ℝ) ≤ 1 / 8 by simpa using hsm]
  exact (Filter.eventually_atTop.mp hcontra).elim fun N hN => hN N le_rfl

end TrapdoorOWF

/-- Canonical reduced-exponent RSA bit-inversion concept on `B + B.size` input bits
([KearnsValiant1994, Section 7, Theorem 7, pp. 29-30]): uses `desc.d % desc.totient` so the secret
exponent is always bounded by `desc.modulus < 2 ^ B`. -/
def rsaBitInvConcept (B : ℕ) (desc : RSADesc) : BooleanFunction (B + B.size) :=
  bitInvConcept B B.size (rsaInvert desc.modulus (desc.d % desc.totient))

/-- Unfolding equation for `rsaBitInvConcept`. -/
@[simp, scoped grind =]
theorem rsaBitInvConcept_eq (B : ℕ) (desc : RSADesc) :
    rsaBitInvConcept B desc =
      bitInvConcept B B.size (rsaInvert desc.modulus (desc.d % desc.totient)) := by
  unfold rsaBitInvConcept
  rfl

section RSA

variable {gen : RSAGen} {B : ℕ → ℕ}

/-- **Kearns-Valiant (1994) Theorem 7 instantiated on `RSAOneWay`**
([KearnsValiant1994, Section 7, Theorem 7, pp. 29-30]): under `RSAOneWay gen` with a polynomial-time
modulus bit-length bound `B`, no concept family eventually containing `rsaBitInvConcept (B κ) desc`
is strongly uniformly PPT PAC learnable (requiring no noisy-LSB assumption). -/
theorem RSAOneWay.not_uniformPACLearnable {C : ∀ n, ConceptClass (BitString n) Bool}
    (hRSA : RSAOneWay gen) (hB : ComputableInPolyTime B encUnary encUnary)
    (hsize : ∀ κ, ∀ desc ∈ (gen κ).support, desc.modulus.size ≤ B κ)
    (hC : ∀ᶠ κ in atTop, ∀ desc ∈ (gen κ).support,
      rsaBitInvConcept (B κ) desc ∈ C (B κ + (B κ).size)) :
    ¬ UniformPACLearnable C := by
  let PK := {pk : RSAPublicKey // 0 < pk.N}
  let encPK : PK ↪ List Bool :=
    (Function.Embedding.subtype fun pk : RSAPublicKey => 0 < pk.N).trans encRSAPublicKey
  let getPK (desc : RSADesc) : PK := ⟨desc.publicKey, desc.modulus_pos⟩
  let eval (_ : ℕ) (pk : PK) (x : ℕ) := rsaEval pk.val.N pk.val.e x
  let sampleX (κ : ℕ) (pk : PK) := ProbComp.sampleModNat (κ + (encNat pk.val.N).length) pk.val.N
  have hpk : ComputableInPolyTime (fun p : PK => p.val) encPK encRSAPublicKey := .of_eq fun _ => rfl
  have hN := encRSAPublicKey_N_polyTime hpk
  let encI := encProd encUnary (encProd encPK encNat)
  have hproj1 : ComputableInPolyTime (fun p : ℕ × PK × ℕ => p.2.1) encI encPK := by
    realize_ppt [encI]
  have heval : ComputableInPolyTime (fun p : ℕ × PK × ℕ => eval p.1 p.2.1 p.2.2) encI encNat :=
    computableInPolyTime_rsaEval (hN.comp hproj1) ((encRSAPublicKey_e_polyTime hpk).comp hproj1)
      (by realize_ppt [encI]) fun p => p.2.1.property
  have hsamp : IsPPTOn (encProd encUnary encPK) encNat (fun p => sampleX p.1 p.2) := by
    have hN2 := hN.comp (ComputableInPolyTime.snd encUnary encPK)
    have _ := (ComputableInPolyTime.encoding_length encNat).comp hN2
    exact isPPTOn_sampleModNat (by realize_ppt) hN2
  have hB_top : Tendsto B atTop atTop :=
    tendsto_of_negligible_ge_inv_two_pow
      ((rsaOneWay_iff_encoded gen).mp hRSA (fun _ _ => pure 0) (by realize_ppt)) fun κ => by
      rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind,
        PMF.bind_apply]
      refine PMF.le_tsum_mul_of_support (gen κ) fun desc hdesc => ?_
      have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
      refine le_trans ?_ (le_tsum (f := fun x : Fin desc.modulus =>
        PMF.uniformOfFintype (Fin desc.modulus) x * PMF.pure (decide (0 = x.val)) true)
        ⟨0, desc.modulus_pos⟩)
      simp only [PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply, Fintype.card_fin,
        decide_true, one_div, ENNReal.coe_inv (by positivity : (0 : ℝ≥0) < 2 ^ B κ).ne',
        ENNReal.coe_pow, ENNReal.coe_ofNat]
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast (Nat.size_le.mp (hsize κ desc hdesc)).le)
  refine not_uniformPACLearnable_of_trapdoorOneWay (encPK := encPK) (getPK := getPK) (gen := gen)
    (eval := eval) (samplePreimage := sampleX) (imgLen := B) (bitLen := B) heval hsamp hB hB
    (Eventually.of_forall fun κ => let ⟨d, hd⟩ := (gen κ).support_nonempty
      (Nat.size_pos.mpr d.modulus_pos).trans_le (hsize κ d hd))
    (tendsto_atTop_mono (fun κ => Nat.le_add_right _ _) hB_top) ?_ fun I hI => ?_
  · filter_upwards [hC] with κ hCκ desc hdesc
    refine ⟨rsaInvert desc.modulus (desc.d % desc.totient), hCκ desc hdesc, fun x hx => ?_⟩
    obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (ProbComp.eval_sampleModNat .. ▸ hx)
    have hxLt : r.val % desc.modulus < desc.modulus := Nat.mod_lt _ desc.modulus_pos
    exact ⟨hxLt.trans (Nat.size_le.mp (hsize κ desc hdesc)),
      (Nat.mod_lt _ desc.modulus_pos).trans (Nat.size_le.mp (hsize κ desc hdesc)), rsaInvert_rsaEval
      { desc with d := desc.d % desc.totient
                  hed := (Nat.ModEq.mul_left desc.e (Nat.mod_modEq _ _)).trans desc.hed } hxLt⟩
  · exact negligible_of_le (((rsaOneWay_iff_encoded gen).mp hRSA I hI).add
        (show Negligible fun κ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ κ by negligible)) fun κ =>
      Game.succProbability_le_add_of_advantage_le
        (Game.advantage_bind_le_of_support (gen κ) _ _ fun desc _ => by
          have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
          exact advantage_bind_sampleModNat_le_inv_two_pow κ desc.modulus _)

/-- **Strong uniform PPT PAC unlearnability of `P/poly` from `RSAOneWay`**
([KearnsValiant1994, Section 7, Theorem 7, pp. 29-30]): under `RSAOneWay gen` with a polynomially
bounded modulus bit-length upper bound `B`, there exists a polynomially bounded `s` such that
`circuitSizeClass n (s n)` is not `UniformPACLearnable`. -/
theorem RSAOneWay.exists_not_uniformPACLearnable (hRSA : RSAOneWay gen)
    (hB : PolynomiallyBounded B)
    (hsize : ∀ κ, ∀ desc ∈ (gen κ).support, desc.modulus.size ≤ B κ) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ¬ UniformPACLearnable (fun n => circuitSizeClass n (s n)) := by
  obtain ⟨cb, db, hBle⟩ := exists_polyMargin_ge hB
  let B' := polyMargin cb db
  have hsize' : ∀ κ, ∀ desc ∈ (gen κ).support, desc.modulus.size ≤ B' κ :=
    fun κ desc hd => (hsize κ desc hd).trans (hBle κ)
  let encIn := encProd encBits encBits
  let F : List Bool × List Bool → Bool := fun p =>
    let rest := dropDelimited p.1
    (rsaInvert (if ofBits (undelimit rest) = 0 then 1 else ofBits (undelimit rest))
      (ofBits (dropDelimited rest)) (ofBits (p.2.take (undelimit p.1).length))).testBit
      (ofBits (p.2.drop (undelimit p.1).length))
  have hF : ComputableInPolyTime F encIn encBool := by
    let P := List Bool × List Bool
    let toN := ComputableInPolyTime.bitsToNat
    have hBval : ComputableInPolyTime (fun p : P => (undelimit p.1).length) encIn encUnary := by
      realize_ppt [encIn]
    have _ : ComputableInPolyTime (fun p : P => ofBits (undelimit (dropDelimited p.1)))
        encIn encNat := toN.comp (by realize_ppt [encIn])
    have hsnd := ComputableInPolyTime.snd encBits encBits
    exact ComputableInPolyTime.binary_testBit_binary
      (computableInPolyTime_rsaInvert
        (show ComputableInPolyTime (fun p : P => if ofBits (undelimit (dropDelimited p.1)) = 0
          then 1 else ofBits (undelimit (dropDelimited p.1))) encIn encNat by realize_ppt [encIn])
        (toN.comp (by realize_ppt [encIn]))
        (toN.comp (ComputableInPolyTime.bitsTakeWithInput hsnd hBval))
        fun _ => by split_ifs <;> omega)
      (toN.comp (ComputableInPolyTime.bitsDropWithInput hsnd hBval))
  obtain ⟨c, hc⟩ := exists_circuitSize_of_polyTime_keyed hF
  refine ⟨fun n => c * (11 * n + 6) ^ c + 2, by fun_prop,
    RSAOneWay.not_uniformPACLearnable (B := B') hRSA (computableInPolyTime_polyMargin cb db) hsize'
      (Eventually.of_forall fun κ desc hd => ?_)⟩
  let sk := encProd encUnary (encProd encNat encNat) (B' κ, desc.modulus, desc.d % desc.totient)
  have hsk : sk.length ≤ 5 * (B' κ + (B' κ).size) + 2 := by
    have hdlen : (desc.d % desc.totient).size ≤ B' κ := Nat.size_le.mpr
      (((Nat.mod_lt _ (lt_trans Nat.zero_lt_one desc.totient_gt_one)).trans
        (Nat.mul_lt_mul_of_lt_of_le (Nat.sub_lt desc.hp.pos Nat.zero_lt_one)
          (Nat.sub_le desc.q 1) desc.hq.pos)).trans (Nat.size_le.mp (hsize' κ desc hd)))
    have hNlen := hsize' κ desc hd
    simp only [sk, length_encProd, encUnary_apply, List.length_replicate, encNat_apply,
      Nat.size_eq_bits_len] at hNlen hdlen ⊢
    omega
  rw [show rsaBitInvConcept (B' κ) desc = fun x => F (sk, List.ofFn x) from funext fun x => by
    simp [rsaBitInvConcept_eq, bitInvConcept_apply, F, sk, encUnary_apply, desc.modulus_pos.ne']]
  exact circuitSizeClass_poly_mono (by omega) (hc sk (B' κ + (B' κ).size))

end RSA

/-! ### 4. Concrete weak-learning hardness of `P/poly` from QR and Factoring / Rabin -/

/-- **Weak uniform PPT PAC unlearnability of `P/poly` from `QuadraticResiduosityHard`**
([KearnsValiant1994, Sections 4-5, pp. 15-26]) via Blum-modulus Goldwasser-Micali
(`GoldwasserMicali.indcpa_blumGoldwasserMicali`), requiring only a polynomially bounded prime
bit-length upper bound `B`. Unlike Kearns-Valiant Section 5 (logarithmic-depth `NC^1` learning
problems via precomputed powers; general odd-prime moduli `N = pq` in Section 5.2, pp. 21-24),
this proves unbounded-depth `P/poly` (`circuitSizeClass`) weak unlearnability restricted to Blum
moduli (`IsBlumModulus`). -/
theorem QuadraticResiduosityHard.exists_not_weakUniformPACLearnable
    {gen : ℕ → ProbComp ModulusDesc} {B : ℕ → ℕ}
    (hB : PolynomiallyBounded B)
    (hblum : ∀ κ, ∀ d ∈ (ProbComp.eval (gen κ)).support, IsBlumModulus d.p d.q)
    (hupper : ∀ κ, ∀ d ∈ (ProbComp.eval (gen κ)).support, d.p.size ≤ B κ ∧ d.q.size ≤ B κ)
    (hQR : QuadraticResiduosityHard fun κ => ProbComp.eval (gen κ)) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ¬ WeakUniformPACLearnable (fun n => circuitSizeClass n (s n)) := by
  obtain ⟨cb, db, hBle⟩ := exists_polyMargin_ge hB
  let B' := polyMargin cb db
  have _ := computableInPolyTime_polyMargin cb db
  have hupper' : ∀ κ, ∀ d ∈ (ProbComp.eval (gen κ)).support, d.p.size ≤ B' κ ∧ d.q.size ≤ B' κ :=
    fun κ d hd => ⟨(hupper κ d hd).1.trans (hBle κ), (hupper κ d hd).2.trans (hBle κ)⟩
  let F : List Bool × List Bool → Bool := fun p =>
    GoldwasserMicali.decryptNat (ofBits (undelimit p.1)) (ofBits (dropDelimited p.1)) (ofBits p.2)
  have hF : ComputableInPolyTime F (encProd encBits encBits) encBool :=
    GoldwasserMicali.computableInPolyTime_decryptNat
      (ComputableInPolyTime.bitsToNat.comp (by realize_ppt))
      (ComputableInPolyTime.bitsToNat.comp (by realize_ppt))
      (ComputableInPolyTime.bitsToNat.comp (by realize_ppt))
  obtain ⟨c, hc⟩ := exists_circuitSize_of_polyTime_keyed hF
  refine ⟨fun n => c * (5 * n + 4) ^ c + 2, by fun_prop, ?_⟩
  let inLen (κ : ℕ) : ℕ := 2 * B' κ
  have hinLen : ComputableInPolyTime inLen encUnary encUnary := by realize_ppt [inLen, B']
  have hinLen_top : Tendsto inLen atTop atTop :=
    tendsto_of_negligible_ge_inv_two_pow hQR.negligible_expectedNonUnitFraction fun κ => by
      rw [← ENNReal.coe_le_coe, coe_expectedNonUnitFraction]
      refine PMF.le_tsum_mul_of_support ((ProbComp.eval (gen κ)).map ModulusDesc.modulus)
        fun N hN => ENNReal.coe_le_coe.mpr ?_
      obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hN
      have h1 : 1 ≤ d.modulus - d.modulus.totient :=
        Nat.sub_pos_of_lt (Nat.totient_lt d.modulus d.one_lt_mul)
      have hpos : (0 : ℝ≥0) < d.modulus := by exact_mod_cast d.one_lt_mul.trans' Nat.zero_lt_one
      exact (div_le_div_of_nonneg_left zero_le hpos (by exact_mod_cast
        (mul_lt_two_pow_two_mul (hupper' κ d hd).1 (hupper' κ d hd).2).le)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast h1) zero_le)
  refine not_weakUniformPACLearnable_of_indcpa (ctToBits := fun κ ct => padWordLen (inLen κ) ct)
    GoldwasserMicali.isPPTOn_encrypt (GoldwasserMicali.indcpa_blumGoldwasserMicali hblum hQR)
    hinLen hinLen_top
    (computableInPolyTime_padWordLen.comp (show ComputableInPolyTime
      (fun p : ℕ × List Bool => (inLen p.1, p.2)) (encProd encUnary encBits)
      (encProd encUnary encBits) by realize_ppt))
    (fun κ _ _ _ ct _ => length_padWordLen (inLen κ) ct)
    (Eventually.of_forall fun κ keys hkeys => ?_)
  obtain ⟨d, hd, hkeys_eq⟩ := by
    simpa only [GoldwasserMicali.blumKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] using hkeys
  refine ⟨fun x => F (keys.2, List.ofFn x), ?_, fun b ct hctMem => ?_⟩
  · have hsk : keys.2.length ≤ 2 * inLen κ + 1 := by
      have ⟨hp, hq⟩ := hupper' κ d hd
      simp only [congrArg Prod.snd hkeys_eq, length_encProd, encNat_apply, Nat.size_eq_bits_len,
        inLen] at hp hq ⊢
      omega
    exact circuitSizeClass_poly_mono (by omega) (hc keys.2 (inLen κ))
  · obtain ⟨r, hr, rfl⟩ := GoldwasserMicali.exists_of_mem_support_encrypt
      (N := d.p * d.q) (z := d.p * d.q - 1) (by rw [GoldwasserMicali.blumPublicKey])
      (GoldwasserMicali.validPublicKey_blum d) (congrArg Prod.fst hkeys_eq ▸ hctMem)
    have hlt : GoldwasserMicali.ciphertext (d.p * d.q) (d.p * d.q - 1) b r < 2 ^ (2 * B' κ) :=
      (Nat.mod_lt _ (Nat.mul_pos d.prime_p.pos d.prime_q.pos)).trans
        (mul_lt_two_pow_two_mul (hupper' κ d hd).1 (hupper' κ d hd).2)
    have hlen_ct : (encNat (GoldwasserMicali.ciphertext (d.p * d.q) (d.p * d.q - 1) b r)).length ≤
        inLen κ := by
      simpa only [encNat_apply, Nat.size_eq_bits_len, inLen] using Nat.size_le.mpr hlt
    simp only [F, BitString.ofFn_ofList (length_padWordLen (inLen κ) _), ofBits_padWordLen hlen_ct,
      ofBits_encNat, congrArg Prod.snd hkeys_eq, undelimit_encProd, dropDelimited_encProd]
    exact (GoldwasserMicali.KeyDesc.ofBlum d (hblum κ d hd)).decryptNat_ciphertext hr b

/-- Rabin principal-square-root parity concept on `4 * B` input bits: splits the input into a
`2 * B`-bit residue `y` and a `2 * B`-bit mask `mask`, extracts the principal square root via
`crtSqrt y d.p d.q`, and outputs `listDot mask (crtSqrt y d.p d.q).bits`. -/
def rabinParityConcept (B : ℕ) (d : BlumDesc) : BooleanFunction (4 * B) := fun x =>
  BitString.listDot ((List.ofFn x).drop (2 * B))
    (crtSqrt (ofBits ((List.ofFn x).take (2 * B))) d.p d.q).bits

/-- Pointwise evaluation of `rabinParityConcept`. -/
@[simp, scoped grind =]
theorem rabinParityConcept_apply (B : ℕ) (d : BlumDesc) (x : BitString (4 * B)) :
    rabinParityConcept B d x = BitString.listDot ((List.ofFn x).drop (2 * B))
      (crtSqrt (ofBits ((List.ofFn x).take (2 * B))) d.p d.q).bits := by
  unfold rabinParityConcept
  rfl

private theorem listDot_append_replicate_false (mask right : List Bool) (k : ℕ) :
    BitString.listDot (mask ++ List.replicate k false) right = BitString.listDot mask right := by
  rw [BitString.listDot_eq_sum_getD, BitString.listDot_eq_sum_getD]
  have hlen : (mask ++ List.replicate k false).length = mask.length + k := by simp
  rw [← (finCongr hlen.symm).sum_comp, Fin.sum_univ_add]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, ← Bool.zero_eq_false]

private theorem pow_add_one_div_four_modEq_of_sq {N p : ℕ} [NeZero N] (hp : p.Prime)
    (hp3 : p % 4 = 3) (hdvd : p ∣ N) (r s : (ZMod N)ˣ) (hr : s = r ^ 2) :
    (((s ^ 2 : (ZMod N)ˣ) : ZMod N).val) ^ ((p + 1) / 4) ≡ (s : ZMod N).val [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow (k : ℕ) : (((r ^ k : (ZMod N)ˣ) : ZMod N).val : ZMod p) =
      ((r : ZMod N).val : ZMod p) ^ k := by
    have h1 : ((r ^ k : (ZMod N)ˣ) : ZMod N).val ≡ (r : ZMod N).val ^ k [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val]
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h1.of_dvd hdvd)
  have hr0 : ((r : ZMod N).val : ZMod p) ≠ 0 := fun h0 => hp.not_isUnit (isUnit_of_dvd_one
    (((ZMod.val_coe_unit_coprime r).coprime_dvd_right hdvd) ▸
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp h0) dvd_rfl))
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
    show s ^ 2 = r ^ 4 from hr ▸ (pow_mul r 2 2).symm, hr, hpow 4, hpow 2, ← pow_mul,
    show 4 * ((p + 1) / 4) = (p - 1) + 2 by grind [hp.two_le], pow_add,
    ZMod.pow_card_sub_one_eq_one hr0, one_mul]

private theorem crtSqrt_sq_of_mem_quadResidueSet (d : BlumDesc) (s : (ZMod d.modulus)ˣ)
    (hs : s ∈ @quadResidueSet d.p d.q ⟨d.modulus_pos.ne'⟩) :
    crtSqrt ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val d.p d.q =
      (s : ZMod d.modulus).val := by
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hs).2
  set y := ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val
  set sp := y ^ ((d.p + 1) / 4) % d.p
  set sq := y ^ ((d.q + 1) / 4) % d.q
  set u := (sp + d.p - sq % d.p) * (d.q ^ (d.p - 2) % d.p) % d.p
  have hcrt : crtSqrt y d.p d.q = sq + d.q * u := by
    simp [crtSqrt, d.hp.ne_zero, d.hq.ne_zero, Nat.powMod_def, sp, sq, u]
  have hlt : sq + d.q * u < d.modulus := by
    change sq + d.q * u < d.p * d.q
    nlinarith [show sq < d.q from Nat.mod_lt _ d.hq.pos, show u < d.p from Nat.mod_lt _ d.hp.pos]
  have hcrt_p : sq + d.q * u ≡ sp [MOD d.p] := by
    have : Fact d.p.Prime := ⟨d.hp⟩
    have hpow : (d.q : ZMod d.p) * (d.q : ZMod d.p) ^ (d.p - 2) = 1 := by
      rw [← pow_succ', show d.p - 2 + 1 = d.p - 1 by grind [d.three_le_p],
        ZMod.pow_card_sub_one_eq_one fun h0 => d.hpq.symm ((d.hq.dvd_iff_eq d.hp.ne_one).mp
          ((ZMod.natCast_eq_zero_iff d.q d.p).mp h0))]
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [u, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod,
      Nat.cast_sub (le_trans (Nat.mod_lt _ d.hp.pos).le (Nat.le_add_left d.p sp)),
      ZMod.natCast_self, add_zero, Nat.cast_pow]
    linear_combination ((sp : ZMod d.p) - (sq : ZMod d.p)) * hpow
  have hmodEq : sq + d.q * u ≡ (s : ZMod d.modulus).val [MOD d.modulus] :=
    (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes d.hp d.hq).mpr d.hpq)).mp
      ⟨hcrt_p.trans ((Nat.mod_modEq _ d.p).trans (pow_add_one_div_four_modEq_of_sq d.hp d.hp3
          (dvd_mul_right d.p d.q) r s (hr.trans (pow_two r).symm))),
       (Nat.add_mul_mod_self_left sq d.q u).trans ((Nat.mod_modEq _ d.q).trans
          (pow_add_one_div_four_modEq_of_sq d.hq d.hq3 (dvd_mul_left d.q d.p) r s
            (hr.trans (pow_two r).symm)))⟩
  rw [hcrt, ← Nat.mod_eq_of_lt hlt, hmodEq, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- On any `(2 * B)`-bit encoding `yBits` of `s ^ 2` (`s ∈ quadResidueSet d.p d.q`) and
`(2 * B)`-bit mask `mBits`, `rabinParityConcept B d` gives `BitString.listDot mBits s.val.bits`. -/
theorem rabinParityConcept_sq {B : ℕ} {d : BlumDesc}
    (s : (ZMod d.modulus)ˣ) (hs : s ∈ @quadResidueSet d.p d.q ⟨d.modulus_pos.ne'⟩)
    {yBits mBits : List Bool} (hyLen : yBits.length = 2 * B) (hmLen : mBits.length = 2 * B)
    (hyVal : ofBits yBits = ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val) :
    rabinParityConcept B d (BitString.ofList (4 * B) (yBits ++ mBits)) =
      BitString.listDot mBits (s : ZMod d.modulus).val.bits := by
  rw [rabinParityConcept_apply, BitString.ofFn_ofList (by grind [List.length_append]),
    List.take_left' hyLen, List.drop_left' hyLen, hyVal, crtSqrt_sq_of_mem_quadResidueSet d s hs]

private noncomputable def rabinSampleExample (B : ℕ → ℕ) (κ N : ℕ) :
    ProbComp (List Bool × Bool) := do
  let r ← ProbComp.sampleModNat (κ + (encNat N).length) N
  let s := rabinEval N (unitOrOne N r)
  let mask ← BitString.sampleList (encNat N).length
  return (padWordLen (2 * B κ) (encNat (rabinEval N s)) ++ padWordLen (2 * B κ) mask,
    BitString.listDot mask s.bits)

private theorem rabinEval_zmod_val {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    rabinEval N (u : ZMod N).val = ((u ^ 2 : (ZMod N)ˣ) : ZMod N).val := by
  rw [rabinEval, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val,
    ← Units.val_pow_eq_pow_val]

private theorem rabinSampleExample_consistent {B : ℕ → ℕ} {κ : ℕ} {d : BlumDesc}
    (hupper : d.p.size ≤ B κ ∧ d.q.size ≤ B κ) {xb : List Bool × Bool}
    (hxb : xb ∈ (ProbComp.eval (rabinSampleExample B κ d.modulus)).support) :
    rabinParityConcept (B κ) d (BitString.ofList (4 * B κ) xb.1) = xb.2 := by
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  simp only [rabinSampleExample, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hxb
  obtain ⟨r, -, mask, hmask, rfl⟩ := hxb
  have hNlt : d.modulus < 2 ^ (2 * B κ) := mul_lt_two_pow_two_mul hupper.1 hupper.2
  have hylen : (encNat (rabinEval d.modulus (rabinEval d.modulus (unitOrOne d.modulus r)))).length ≤
      2 * B κ := by simpa only [rabinEval, encNat_apply, Nat.size_eq_bits_len] using
        Nat.size_le.mpr ((Nat.mod_lt _ d.modulus_pos).trans hNlt)
  have hmlen : mask.length ≤ 2 * B κ :=
    (BitString.length_of_mem_support_uniformList hmask).trans_le
      (by simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hNlt)
  let uUnit := ZMod.unitOfCoprime (unitOrOne d.modulus r) (coprime_unitOrOne d.modulus r)
  have hsVal : rabinEval d.modulus (unitOrOne d.modulus r) =
      ((uUnit ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val := by
    rw [rabinEval, ← ZMod.val_natCast, Nat.cast_pow]
    simp [uUnit, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  rw [rabinParityConcept_sq (uUnit ^ 2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨uUnit, pow_two uUnit⟩⟩)
      (length_padWordLen _ _) (length_padWordLen _ _)
      (by rw [ofBits_padWordLen hylen, ofBits_encNat, hsVal, rabinEval_zmod_val]),
    ← hsVal, padWordLen, List.take_of_length_le hmlen, listDot_append_replicate_false]

private theorem advantage_rabinSampleExample_rabinParityGame_le {gen : BlumGen} {B : ℕ → ℕ}
    (hlow : ∀ κ, ∀ d ∈ (gen κ).support, κ ≤ d.p.size ∧ κ ≤ d.q.size)
    (P : ℕ → ℕ × List Bool → ProbComp Bool) (κ : ℕ) :
    Game.advantage (trapdoorHardCoreGame (fun κ => (gen κ).map fun d => (d.modulus, d))
        (rabinSampleExample B) P κ)
      (BlumGoldwasser.rabinParityGame gen (fun κ Nym =>
        P κ (Nym.1.1, padWordLen (2 * B κ) (encNat Nym.1.2) ++ padWordLen (2 * B κ) Nym.2)) κ) ≤
      (5 : ℝ≥0) / 2 ^ κ := by
  simp only [trapdoorHardCoreGame, BlumGoldwasser.rabinParityGame, PMF.bind_map,
    rabinSampleExample, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.bind_bind, PMF.pure_bind]
  refine Game.advantage_bind_le_of_support (gen κ) _ _ fun d hd => ?_
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  let body (u : ℕ) : Game := (BitString.uniformList (encNat d.modulus).length).bind fun mask =>
    (ProbComp.eval (P κ (d.modulus, padWordLen (2 * B κ) (encNat (rabinEval d.modulus
      (rabinEval d.modulus u))) ++ padWordLen (2 * B κ) mask))).map fun guess =>
        decide (guess = BitString.listDot mask (rabinEval d.modulus u).bits)
  have h1 : Game.advantage ((ProbComp.eval (ProbComp.sampleModNat
      (κ + (encNat d.modulus).length) d.modulus)).bind fun r => body (unitOrOne d.modulus r))
      ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun u => body u.val.val) ≤
      (5 : ℝ≥0) / 2 ^ κ := by
    simpa only [unitOrOne_val_coe_unit] using
      Game.advantage_sampleModNat_units_le d.hp d.hq d.hpq (hlow κ d hd).1 (hlow κ d hd).2
        fun r => body (unitOrOne d.modulus r)
  have h2 : ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun u => body u.val.val) =
      (BlumGoldwasser.uniformQR d).bind fun s => (BitString.uniformList d.modulus.bits.length).bind
        fun mask => (ProbComp.eval (P κ (d.modulus, padWordLen (2 * B κ) (encNat
          ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val) ++ padWordLen (2 * B κ) mask))).map
          fun guess => guess == BitString.listDot mask (s : ZMod d.modulus).val.bits := by
    rw [BlumGoldwasser.uniformQR, ← uniform_units_map_sq d.p d.q, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun u => ?_)
    simp only [body, Function.comp_apply, rabinEval_zmod_val u, rabinEval_zmod_val (u ^ 2),
      beq_eq_decide, encNat_apply]
  rwa [h2] at h1

/-- Every Rabin principal-square-root parity concept `rabinParityConcept B d` with `p.size,
q.size ≤ B` admits a polynomial-size De Morgan circuit. -/
theorem exists_circuitSize_rabinParityConcept :
    ∃ c : ℕ, ∀ (B : ℕ) (d : BlumDesc), d.p.size ≤ B → d.q.size ≤ B →
      rabinParityConcept B d ∈ circuitSizeClass (4 * B) (c * (3 * (4 * B) + 4) ^ c + 2) := by
  let F : List Bool × List Bool → Bool := fun p => BitString.listDot (p.2.drop (p.2.length / 2))
    (crtSqrt (ofBits (p.2.take (p.2.length / 2)))
      (ofBits (undelimit p.1)) (ofBits (dropDelimited p.1))).bits
  let toN := ComputableInPolyTime.bitsToNat
  have hF : ComputableInPolyTime F (encProd encBits encBits) encBool :=
    ComputableInPolyTime.bitsListDot (by realize_ppt)
      ((computableInPolyTime_crtSqrt (α := List Bool × List Bool) (enc := encProd encBits encBits)
        (y := fun p => ofBits (p.2.take (p.2.length / 2))) (a := fun p => ofBits (undelimit p.1))
        (b := fun p => ofBits (dropDelimited p.1)) (toN.comp (by realize_ppt))
        (toN.comp (by realize_ppt)) (toN.comp (by realize_ppt))).of_enc_eq fun _ => rfl)
  obtain ⟨c, hc⟩ := exists_circuitSize_of_polyTime_keyed hF
  refine ⟨c, fun B d hp hq => ?_⟩
  have hsk : (encProd encNat encNat (d.p, d.q)).length ≤ 4 * B + 1 := by
    simp only [length_encProd, encNat_apply, Nat.size_eq_bits_len] at hp hq ⊢
    omega
  rw [show rabinParityConcept B d = fun x => F (encProd encNat encNat (d.p, d.q), List.ofFn x) from
    funext fun x => by simp [rabinParityConcept_apply, F, show (4 * B) / 2 = 2 * B by omega]]
  exact circuitSizeClass_poly_mono (by omega) (hc (encProd encNat encNat (d.p, d.q)) (4 * B))

section Rabin

variable {gen : BlumGen} {B : ℕ → ℕ}

/-- **Weak uniform PPT PAC unlearnability of `P/poly` from `RabinOneWay`**
([KearnsValiant1994, Sections 4-5, pp. 15-26]) via
`BlumGoldwasser.RabinOneWay.negligible_rabinParityGame`, requiring only a polynomially bounded
prime bit-length upper bound `B`. Unlike Kearns-Valiant Sections 4-5 (the modified-Rabin
Alexi-Chor-Goldreich-Schnorr LSB predicate on `MR(x, N)`, pp. 17-18, 24-25, Theorem 3; and
logarithmic-depth `NC^1` learning problems via precomputed powers), this uses the Goldreich-Levin
inner-product predicate (`rabinParityConcept`) and proves unbounded-depth `P/poly`
(`circuitSizeClass`) weak unlearnability. -/
theorem RabinOneWay.exists_not_weakUniformPACLearnable
    (hB : PolynomiallyBounded B)
    (hlow : ∀ κ, ∀ d ∈ (gen κ).support, κ ≤ d.p.size ∧ κ ≤ d.q.size)
    (hupper : ∀ κ, ∀ d ∈ (gen κ).support, d.p.size ≤ B κ ∧ d.q.size ≤ B κ)
    (hRabin : RabinOneWay gen) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ¬ WeakUniformPACLearnable (fun n => circuitSizeClass n (s n)) := by
  obtain ⟨cb, db, hBle⟩ := exists_polyMargin_ge hB
  let B' := polyMargin cb db
  have _ := computableInPolyTime_polyMargin cb db
  have hupper' : ∀ κ, ∀ d ∈ (gen κ).support, d.p.size ≤ B' κ ∧ d.q.size ≤ B' κ :=
    fun κ d hd => ⟨(hupper κ d hd).1.trans (hBle κ), (hupper κ d hd).2.trans (hBle κ)⟩
  obtain ⟨c, hc⟩ := exists_circuitSize_rabinParityConcept
  refine ⟨fun n => c * (3 * n + 4) ^ c + 2, by fun_prop, ?_⟩
  let keyGen : ℕ → PMF (ℕ × BlumDesc) := fun κ => (gen κ).map fun d => (d.modulus, d)
  let inLen (κ : ℕ) : ℕ := 4 * B' κ
  have hsamp_ppt : IsPPTOn (encProd encUnary encNat) (encProd encBits encBool)
      (fun p => rabinSampleExample B' p.1 p.2) := by
    have _ := @computableInPolyTime_rabinEval
    have _ := @isPPTOn_sampleModNat
    have _ := @computableInPolyTime_unitOrOne
    have _ := computableInPolyTime_padWordLen
    have _ := @ComputableInPolyTime.bitsListDot
    realize_ppt [rabinSampleExample, B']
  refine not_weakUniformPACLearnable_of_trapdoorHardCore (encPK := encNat) (keyGen := keyGen)
    (sampleExample := rabinSampleExample B') (inLen := inLen) hsamp_ppt (by realize_ppt [inLen, B'])
    (tendsto_atTop_mono (fun κ => let ⟨d, hd⟩ := (gen κ).support_nonempty
      ((hlow κ d hd).1.trans (hupper' κ d hd).1).trans (Nat.le_mul_of_pos_left _ (by decide)))
      tendsto_id)
    (fun κ N xb hxb => by
      obtain ⟨_, -, _, -, rfl⟩ := by
        simpa only [rabinSampleExample, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] using hxb
      simp only [List.length_append, length_padWordLen, inLen]
      omega) (Eventually.of_forall fun κ keys hkeys => by
      obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
      exact ⟨rabinParityConcept (B' κ) d, hc (B' κ) d (hupper' κ d hd).1 (hupper' κ d hd).2,
        fun xb hxb => rabinSampleExample_consistent (hupper' κ d hd) hxb⟩) fun P hP => ?_
  let P_bg (κ : ℕ) (Nym : (ℕ × ℕ) × List Bool) :=
    P κ (Nym.1.1, padWordLen (2 * B' κ) (encNat Nym.1.2) ++ padWordLen (2 * B' κ) Nym.2)
  have hP_bg : IsPPTOn BlumGoldwasser.encRabinPredictorInput encBool (fun p => P_bg p.1 p.2) := by
    have _ := computableInPolyTime_padWordLen
    exact hP.preprocess (prepare := fun p : ℕ × (ℕ × ℕ) × List Bool =>
      (p.1, p.2.1.1, padWordLen (2 * B' p.1) (encNat p.2.1.2) ++ padWordLen (2 * B' p.1) p.2.2))
      (by realize_ppt [BlumGoldwasser.encRabinPredictorInput, B'])
  refine negligible_of_le ((BlumGoldwasser.RabinOneWay.negligible_rabinParityGame hlow hRabin
    hP_bg).add (show Negligible fun κ => (5 : ℝ≥0) / (2 : ℝ≥0) ^ κ by negligible)) fun κ =>
      (Game.advantage_triangle (trapdoorHardCoreGame keyGen (rabinSampleExample B') P κ)
        (BlumGoldwasser.rabinParityGame gen P_bg κ) (PMF.uniformOfFintype Bool)).trans
        ((add_le_add (advantage_rabinSampleExample_rabinParityGame_le hlow P κ) le_rfl).trans
          (le_of_eq (add_comm _ _)))

/-- **Weak uniform PPT PAC unlearnability of `P/poly` from `FactoringHard`**
([KearnsValiant1994, Sections 4-5, pp. 15-26]) via `rabinOneWay_iff_factoringHard` and
`BlumGoldwasser.RabinOneWay.negligible_rabinParityGame`, requiring only a polynomially bounded
prime bit-length upper bound `B`. As in `RabinOneWay.exists_not_weakUniformPACLearnable`, this
uses the Goldreich-Levin inner-product predicate (`rabinParityConcept`) rather than the
modified-Rabin Alexi-Chor-Goldreich-Schnorr LSB predicate and proves unbounded-depth `P/poly`
(`circuitSizeClass`) rather than logarithmic-depth `NC^1` weak unlearnability. -/
theorem FactoringHard.exists_not_weakUniformPACLearnable
    (hB : PolynomiallyBounded B)
    (hlow : ∀ κ, ∀ d ∈ (gen κ).support, κ ≤ d.p.size ∧ κ ≤ d.q.size)
    (hupper : ∀ κ, ∀ d ∈ (gen κ).support, d.p.size ≤ B κ ∧ d.q.size ≤ B κ)
    (hFact : FactoringHard gen) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ¬ WeakUniformPACLearnable (fun n => circuitSizeClass n (s n)) :=
  RabinOneWay.exists_not_weakUniformPACLearnable hB hlow hupper
    ((rabinOneWay_iff_factoringHard gen).mpr hFact)

end Rabin

/-! ### Inline boundary witnesses -/

-- Non-vacuity witness: concrete RSA bit-inversion concept evaluates cleanly on `N = 15 = 3 * 5`.
private example :
    bitInvConcept 4 2 (rsaInvert 15 3) (BitString.ofList 6
      (BitString.lowBits 4 (rsaEval 15 3 2) ++ BitString.lowBits 2 1)) = true := by
  rw [bitInvConcept_lowBits (by decide) (by decide)]
  decide

end Cslib.MachineLearning.UniformLearning
