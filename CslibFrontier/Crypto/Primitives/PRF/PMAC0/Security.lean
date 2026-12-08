/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.InnerBound
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.OuterGames
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.PRF.PMAC0.InnerSwitch
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr

/-!
# Uniform PMAC0 word security

The two strict oracle-PPT reductions transfer the inner and outer PRF bounds to the
encoded PMAC0 message game. Polynomial query and block caps turn the finite collision losses
into negligible errors when the modulus and digest range have negligible reciprocals.
The inner challenger is queried only on the fixed-width encodings of canonical residues.

## Main definitions

* `Cslib.Crypto.PRF.pmac0ResidueWordValid`: the inner PRF domain of encoded residues.

## Main results

* `Cslib.Crypto.PRF.advantage_pmac0RealWordGame_le`: the pointwise two-reduction bound.
* `Cslib.Crypto.PRF.pmac0Word_indistinguishable`: the fair-bit PMAC0 word game's uniform security.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Recognize the fixed-width binary encodings of residues modulo `p`. -/
@[expose] def pmac0ResidueWordValid (p width : ℕ) (word : List Bool) : Bool :=
  word.length == width && decide (BitString.binaryValue word < p)

private theorem advantage_prfGames_eq_on_pmac0Residues (p width digestWidth : ℕ → ℕ)
    (inner : List Bool → List Bool → List Bool) (B : OracleDistinguisher) (n : ℕ)
    (hB : (B n []).QueriesSatisfy
      (fun q => q.2.length = width n ∧ BitString.binaryValue q.2 < p n)) :
    Game.advantage
      (ProbComp.eval (prfRealGame width inner B n))
      (ProbComp.eval (prfIdealGame width digestWidth B n)) =
    Game.advantage
      (ProbComp.eval (prfRealGameOn (fun k => pmac0ResidueWordValid (p k) (width k)) inner B n))
      (ProbComp.eval (prfIdealGameOn (fun k => pmac0ResidueWordValid (p k) (width k))
        digestWidth B n)) := by
  congr 1
  · simp only [prfRealGame, prfRealGameOn, ProbComp.eval_bind, BitString.eval_sampleList]
    refine congrArg (PMF.bind _) (funext fun key => ?_)
    refine ProbOracleComp.QueriesSatisfy.eval_run_congr hB fun q ⟨hlen, hres⟩ => ?_
    simp [prfOracle, prfOracleOn, pmac0ResidueWordValid, hlen, hres]
  · rw [← eval_prfIdealGameOn_length_eq]
    simp only [prfIdealGameOn, ProbComp.eval_map]
    apply congrArg (fun run : StateT (List (List Bool × List Bool)) ProbComp Bool =>
      (ProbComp.eval (run.run [])).map Prod.fst)
    refine runState_cachedSamplerOracle_congr (BitString.sampleList (digestWidth n)) ?_
    exact hB.mono fun q ⟨hlen, hres⟩ => by simp [pmac0ResidueWordValid, hlen, hres]

/-- A pointwise word-game bound toward (6.28) of [BonehShoup2023], v0.6, §6.11.
The inner and outer PRF advantages are measured on the explicit reductions. The encoded
mask draws fair bits, with one additional `2⁻ⁿ` term for the sampling error. The inner
collision term counts pairs of tagged calls and the outer term counts pairs of messages.
The inner replies on encoded residues supply at least the digest-width prefix. -/
theorem advantage_pmac0RealWordGame_le {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (inner outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n Q : ℕ) [Fact (p n).Prime]
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → digestWidth n ≤ (inner key query).length)
    (hfit : p n ≤ 2 ^ width n) (hQ : (A n []).IsQueryBounded Q) :
    let innerTest := hashThenPRFWordReduction (fun k => pmac0MaskKeyWidth (p k) k) digestWidth
      (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)) (pmac0MaskWordHash p ℓ width)
      (pmac0DigestReduction p ℓ width digestWidth outWidth outer A)
    let outerTest := pmac0OuterReduction p ℓ width digestWidth outWidth A
    (Game.advantage
      (ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n))
      ((ProbComp.eval (hashThenPRFWordIdealRun outWidth
        (fun k => pmac0MessageWordValid (p k) (ℓ k) (width k)) A (n, []))).map Prod.fst) :
        ℝ≥0∞) ≤
      (Game.advantage (ProbComp.eval (prfRealGame width inner innerTest n))
        (ProbComp.eval (prfIdealGame width digestWidth innerTest n)) : ℝ≥0∞) +
      (Game.advantage (ProbComp.eval (prfRealGame digestWidth outer outerTest n))
        (ProbComp.eval (prfIdealGame digestWidth outWidth outerTest n)) : ℝ≥0∞) +
      (((Q * ℓ n).choose 2 : ℕ) : ℝ≥0∞) / p n + 1 / 2 ^ n +
      (Q.choose 2 : ℕ) / (Fintype.card (BitString (digestWidth n)) : ℝ≥0∞) := by
  intro innerTest outerTest
  have hInner := advantage_pmac0DigestInner_le (p := p) (ℓ := ℓ) (width := width)
    (digestWidth := digestWidth) (outWidth := outWidth) inner outer A n Q hinner hfit hQ
  dsimp only at hInner
  rw [← eval_pmac0DigestReduction_idealRun, ← eval_prfRealGame_pmac0OuterReduction] at hInner
  have hOuter :=
    advantage_prfIdealGame_pmac0OuterReduction_le p ℓ width digestWidth outWidth A n Q hQ
  have htriangle (first middle last : Game) :
      (Game.advantage first last : ℝ≥0∞) ≤
        (Game.advantage first middle : ℝ≥0∞) + (Game.advantage middle last : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.mpr (Game.advantage_triangle first middle last)
  refine (htriangle _ (ProbComp.eval (prfRealGame digestWidth outer outerTest n)) _).trans ?_
  refine (add_le_add hInner ((htriangle _
    (ProbComp.eval (prfIdealGame digestWidth outWidth outerTest n)) _).trans
      (add_le_add le_rfl hOuter))).trans_eq ?_
  ac_rfl

/-- Word-game security for PMAC0, [BonehShoup2023], v0.6, §6.11, Theorem 6.11, printed p. 243.
The inner PRF takes fixed-width encodings of `ZMod (p n)`. Its digest words give the full
input domain of the outer PRF. Both use independent uniform `n`-bit keys. The polynomial-time
modulus and block-width schedules make the residue encoding efficient, and the modulus and
digest range have negligible reciprocals. The game admits the empty message and returns the
empty word on malformed requests. Its bounded fair-bit mask sampler reduces the sample modulo
`p n`, with a negligible sampling error compared with the source's uniform residue. -/
theorem pmac0Word_indistinguishable
    {p ℓ width digestWidth outWidth : ℕ → ℕ}
    {inner outer : List Bool → List Bool → List Bool}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hprime : ∀ n, (p n).Prime) (hfit : ∀ n, p n ≤ 2 ^ width n)
    (hPrimeSize : Negligible (fun n => (p n : ℝ≥0)⁻¹))
    (hDigestSize : Negligible (fun n => (Fintype.card (BitString (digestWidth n)) : ℝ≥0)⁻¹))
    (hInnerPRF : PseudorandomFunctionOn (fun n => pmac0ResidueWordValid (p n) (width n))
      digestWidth inner)
    (hOuterPRF : PseudorandomFunctionOver digestWidth outWidth outer) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun outWidth
        (fun k => pmac0MessageWordValid (p k) (ℓ k) (width k)) A (n, []))).map Prod.fst)
      (IsOraclePPT encBool) := by
  intro A hA
  obtain ⟨Q, _, hQpoly, hQ⟩ := hA.exists_computable_queryBound
  let zeros := ComputableInPolyTime.bitsReplicate false
  have hdigest : ComputableInPolyTime digestWidth encUnary encUnary := by
    refine (ComputableInPolyTime.length_bits.comp
      (hInnerPRF.polyTime.comp (zeros.prod (zeros.comp hwidth)))).of_enc_eq fun n => ?_
    have hwidthAtZero := hInnerPRF.length_eq (List.replicate n false)
      (List.replicate (width n) false) (by
        simp [pmac0ResidueWordValid, BitString.binaryValue_replicate_false, (hprime n).pos])
    simpa only [zeros, List.length_replicate, Function.comp_def] using
      congrArg encUnary hwidthAtZero.symm
  have hout := hOuterPRF.outLen_polyTime hdigest
  have hDigestTest :=
    isOraclePPT_pmac0DigestReduction hp hℓ hwidth hdigest hout hOuterPRF.polyTime hA
  have hInnerTest := isOraclePPT_pmac0MaskReduction
    (valid := fun n => pmac0TaggedWordValid (p n) (ℓ n) (width n)) hp hℓ hwidth hdigest
    (computableInPolyTime_pmac0TaggedWordValid hp hℓ hwidth) hDigestTest
  have hOuterTest := isOraclePPT_pmac0OuterReduction hp hℓ hwidth hdigest hout hA
  have hInnerError := Negligible.polynomiallyBounded_div
    (hQpoly.mul hℓ.polynomiallyBounded).choose_two hPrimeSize
  have hOuterError := Negligible.polynomiallyBounded_div hQpoly.choose_two hDigestSize
  have hReductionAdv := (hInnerPRF.secure _ hInnerTest).add (hOuterPRF.secure _ hOuterTest)
  have hAdv := ((hReductionAdv.add hInnerError).add negligible_inv_two_pow).add hOuterError
  apply negligible_of_le hAdv
  intro n
  have : Fact (p n).Prime := ⟨hprime n⟩
  have hpNe : (p n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (hprime n).ne_zero
  have hdNe : (Fintype.card (BitString (digestWidth n)) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hBound := advantage_pmac0RealWordGame_le (p := p) (ℓ := ℓ) (width := width)
    (digestWidth := digestWidth) (outWidth := outWidth) inner outer A n (Q n)
    (fun key query hk hlen hres => by
      simpa only [hk] using (hInnerPRF.length_eq key query
        (by simp [pmac0ResidueWordValid, hk, hlen, hres])).ge) (hfit n) (hQ n []).1
  have hInnerQueries := queriesSatisfy_pmac0MaskReduction_residue
    (p := p) (ℓ := ℓ) (width := width) (digestWidth := digestWidth)
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A) n [] (hfit n)
  dsimp only at hBound
  rw [advantage_prfGames_eq_on_pmac0Residues p width digestWidth inner _ n hInnerQueries] at hBound
  apply ENNReal.coe_le_coe.mp
  simpa [Pi.add_apply, ENNReal.coe_div hpNe, ENNReal.coe_div hdNe, one_div,
    ENNReal.coe_inv (pow_ne_zero n (by norm_num : (2 : ℝ≥0) ≠ 0))] using hBound

end Cslib.Crypto.PRF
