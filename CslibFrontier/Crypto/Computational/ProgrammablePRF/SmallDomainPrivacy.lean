/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.BinPuncture
import CslibFrontier.Crypto.Computational.ProgrammablePRF.BinPunctureCertificates
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainEfficiency
import CslibFrontier.Tactic.PPT
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PMFSwap

/-!
# Lemma B.1 and XOR functional programming privacy of Figure 2 on GGM (Theorem 5.1)

Lemma B.1 and the privacy half of Theorem 5.1 of Ghoshal, Zhou, Shi and Peng
[GhoshalZhouShiPeng2025] (Section 5.1 and Appendix B.1) for Figure 2 on GGM
(`Cslib.Crypto.GGM.smallDomainPRF`): with `n = 2 ^ binBits λ` bins and `m = 2 ^ ballBits λ`
balls, the programmed key is `√(n/m)/2`-simulatable when the adversary programs a point to the XOR
of its value with a word of its choice, and the simulator is the paper's.

## Deviations from Theorem 5.1

* **A smaller error, without `m = ω(n log λ)`.** The error is `√(n/m)/2`, half the paper's
  `√(n/m)`, and privacy does not assume `m = ω(n log λ)`, which the paper's Lemma B.1 states and
  its privacy proof applies. The error is below one exactly when `m > n/4`; at a `λ` with
  `m ≤ n/4` privacy says nothing.
* **GGM only, on padded inputs.** Both PRFs are the GGM tree of a length-doubling generator on
  inputs padded to `λ` bits (`Cslib.Crypto.GGM.smallDomainPRF`), not arbitrary secure (puncturable)
  PRFs.
* **The simulator is certified.** `smallDomainSim` samples as the ideal ensemble of Lemma B.1 and
  adds a fresh padding key, as the paper's simulator does; #12291's `FunctionalProgPrivate` also
  asks that it be strict PPT, which is proved here.
* **Model.** Adversaries are uniform strict PPT, and a programming point outside the domain makes
  both experiments output `false` (#12291). The deviations of Lemma B.1 itself are listed in
  `CslibFrontier.Crypto.Computational.ProgrammablePRF.BinPuncture`.

## Main definitions

* `Cslib.Crypto.GGM.smallDomainSim`: the simulator of the paper's proof, a GGM key punctured at a
  uniform ball with a fresh padding key and a uniform offset.
* `Cslib.Crypto.GGM.privacyToBinPuncture`: the adversary of Lemma B.1 built from a programming
  privacy adversary.

## Main results

* `Cslib.Crypto.PseudorandomGenerator.ggmBinPuncture`: Lemma B.1 for GGM, puncturing at a uniform
  ball of a chosen bin is `√(n/m)/2`-indistinguishable from puncturing at a uniform ball.
* `Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_xorFunctionalProgPrivate`: Theorem 5.1,
  XOR functional programming privacy with error `√(n/m)/2`.

## Proof

Lemma B.1 combines the statistical and game-hopping steps of
`CslibFrontier/Crypto/Computational/ProgrammablePRF/BinPuncture.lean` with the efficiency
certificates of `CslibFrontier/Crypto/Computational/ProgrammablePRF/BinPunctureCertificates.lean`.

For the XOR family the programmed value equals the current value exactly when the chosen word's
first bit is `false`, so the bin that programming punctures in does not depend on the master key:
it is the special bin for `f⁰` and the bin of `x` for `f¹`. Programming privacy is then Lemma B.1
for the adversary that chooses this bin (`xorTarget`) and adds a fresh padding key to the
challenge. The paper writes out the case `f⁰` and says that `f¹` is similar; both are proved
here.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.1,
  Theorem 5.1; Appendix B.1, Lemma B.1 and the proof of Theorem 5.1 (functional programming
  privacy).
-/
@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM GGM
open scoped NNReal

/-- From the point where `binBits n ≤ n` and `ballBits n ≤ n`, the advantage of Lemma B.1 is at most
`binBallError` plus the sampler's failure probability `2⁻ⁿ`, the advantage of
`deficitDistinguisher` against the GGM leaves of the balls (`advD`) and the selective punctured
advantage of `binPunctureSelective` (`advSel`). -/
private theorem advantage_binPunctureRealGame_idealGame_le {generator : List Bool → List Bool}
    (hlength : ∀ seed, 2 * seed.length ≤ (generator seed).length) {binBits ballBits : ℕ → ℕ}
    {σ : Type} (adversary : ℕ → TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ)
    {n : ℕ} (hb : binBits n ≤ n) (ha : ballBits n ≤ n) :
    Game.advantage
        (ProbComp.eval (binPunctureRealGame generator binBits ballBits adversary n))
        (ProbComp.eval (binPunctureIdealGame generator binBits ballBits adversary n)) ≤
      binBallError binBits ballBits n + (((2 : ℝ≥0) ^ n)⁻¹ +
        Game.advantage
          (distinguishingGame (generatorEnsemble (ballLeaves generator ballBits) n)
            (deficitDistinguisher binBits ballBits n))
          (distinguishingGame (BitString.uniformList (2 ^ statBallBits ballBits n * n))
            (deficitDistinguisher binBits ballBits n)) +
        Game.advantage
          (ProbComp.eval (pprfSelectiveRealGame generator (fun n => n)
            (binPunctureSelective binBits ballBits adversary) n))
          (ProbComp.eval (pprfSelectiveIdealGame generator (fun n => n)
            (binPunctureSelective binBits ballBits adversary) n))) := by
  set advD := Game.advantage
    (distinguishingGame (generatorEnsemble (ballLeaves generator ballBits) n)
      (deficitDistinguisher binBits ballBits n))
    (distinguishingGame (BitString.uniformList (2 ^ statBallBits ballBits n * n))
      (deficitDistinguisher binBits ballBits n)) with hadvD
  set advSel := Game.advantage
    (ProbComp.eval (pprfSelectiveRealGame generator (fun n => n)
      (binPunctureSelective binBits ballBits adversary) n))
    (ProbComp.eval (pprfSelectiveIdealGame generator (fun n => n)
      (binPunctureSelective binBits ballBits adversary) n)) with hadvSel
  have hreal : Game.advantage
      (ProbComp.eval (binPunctureRealGame generator binBits ballBits adversary n))
      (ProbComp.eval (binPunctureAltGame generator binBits ballBits adversary n)) ≤
      ((2 : ℝ≥0) ^ n)⁻¹ + Game.succProbability
        (distinguishingGame (generatorEnsemble (ballLeaves generator ballBits) n)
          (deficitDistinguisher binBits ballBits n)) := by
    have h := Game.closeTo_iff_coe_advantage_le.1
      (closeTo_binPunctureRealGame_altGame generator binBits ballBits adversary n)
    rw [tsum_loadDeficit_eq_distinguishingGame generator binBits ballBits hlength n ha,
      ← Game.coe_succProbability_ennreal] at h
    rw [← ENNReal.coe_le_coe, ENNReal.coe_add]
    convert h using 2
    simp [one_div, ENNReal.inv_pow]
  have huniform : Game.succProbability
      (distinguishingGame (BitString.uniformList (2 ^ statBallBits ballBits n * n))
        (deficitDistinguisher binBits ballBits n)) ≤ binBallError binBits ballBits n :=
    (ENNReal.toNNReal_le_toNNReal (PMF.apply_ne_top _ _) ENNReal.coe_ne_top).2
      (distinguishingGame_uniformList_deficitDistinguisher_le binBits ballBits n hb ha)
  have hideal : Game.advantage
      (ProbComp.eval (binPunctureAltGame generator binBits ballBits adversary n))
      (ProbComp.eval (binPunctureIdealGame generator binBits ballBits adversary n)) =
      advSel := by
    rw [hadvSel, eval_pprfSelectiveRealGame_binPunctureSelective generator binBits ballBits
      adversary n ha, eval_pprfSelectiveIdealGame_binPunctureSelective generator binBits
      ballBits adversary n hb ha]
  calc Game.advantage
        (ProbComp.eval (binPunctureRealGame generator binBits ballBits adversary n))
        (ProbComp.eval (binPunctureIdealGame generator binBits ballBits adversary n)) ≤
      Game.advantage
        (ProbComp.eval (binPunctureRealGame generator binBits ballBits adversary n))
        (ProbComp.eval (binPunctureAltGame generator binBits ballBits adversary n)) +
      Game.advantage
        (ProbComp.eval (binPunctureAltGame generator binBits ballBits adversary n))
        (ProbComp.eval (binPunctureIdealGame generator binBits ballBits adversary n)) :=
        Game.advantage_triangle _ _ _
    _ ≤ (((2 : ℝ≥0) ^ n)⁻¹ + (binBallError binBits ballBits n + advD)) + advSel := by
        rw [hideal]
        gcongr
        exact hreal.trans (add_le_add le_rfl
          ((Game.succProbability_le_add_of_advantage_le le_rfl).trans
            (add_le_add huniform le_rfl)))
    _ = binBallError binBits ballBits n + (((2 : ℝ≥0) ^ n)⁻¹ + advD + advSel) := by
        ring

/-- **Lemma B.1** ([GhoshalZhouShiPeng2025], Appendix B.1, imported there from Boyle, Gilboa, Ishai
and Kolobov without proof) for the GGM puncturable PRF of a pseudorandom generator: puncturing at a
uniform ball of an adversarially chosen bin (`binPunctureRealGame`) and at a uniform ball
(`binPunctureIdealGame`) are `√(n/m)/2`-computationally indistinguishable, where `n = 2 ^ binBits`
bins and `m = 2 ^ ballBits` balls.

Compared with the paper: the bound is half the paper's `√(n/m)`, and the hypothesis
`m = ω(n log λ)` is not needed. The number of balls is polynomially bounded and the logarithms of
both numbers are computable in polynomial time (which the reductions need to be uniform strict
PPT); the paper's Section 5.1 also bounds `n` polynomially, which is not needed, since where
`n ≥ 4m` the error is at least one, and elsewhere `n < 4m`. The adversary chooses the bin before
the key is sampled, where the paper fixes it; `pPRF` is GGM on balls padded to `λ` bits (module
docstring of `CslibFrontier.Crypto.Computational.ProgrammablePRF.BinPuncture`).

Lengths and error: at security parameter `λ` the adversary chooses a bin as a `binBits λ`-bit
word, and the challenge is a GGM key punctured at a ball padded to `λ` bits with a `binBits λ`-bit
offset. The error `√(n/m)/2` is below one exactly when `m > n/4` (`binBallError_lt_one_iff`); at
a `λ` with `m ≤ n/4` the lemma says nothing. Under the paper's `m = ω(n log λ)` it tends to `0`.
-/
theorem PseudorandomGenerator.ggmBinPuncture {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hgenerator : PseudorandomGenerator generator length)
    (hdouble : ∀ n, 2 * n ≤ length n) {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    {σ : Type} (encσ : σ ↪ List Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ)
    (hadversary : TwoStage.IsPPT encUnit encBits (encOption encPuncturedOffset) encBool encσ
      adversary) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      Game.advantage
          (ProbComp.eval (binPunctureRealGame generator binBits ballBits adversary n))
          (ProbComp.eval (binPunctureIdealGame generator binBits ballBits adversary n)) ≤
        binBallError binBits ballBits n + ν n := by
  -- The deficit distinguisher reads at most `4m` bins; where `n ≥ 4m` the error is at least one.
  have h4 : PolynomiallyBounded fun n => 2 ^ (ballBits n + 2) := by
    simpa only [pow_add] using hballs.mul (.const (2 ^ 2))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1
    ((PolynomiallyBounded.eventually_lt_two_pow h4).mono fun _ hn =>
      ((Nat.pow_lt_pow_iff_right one_lt_two).1 hn).le)
  have hlength : ∀ seed, 2 * seed.length ≤ (generator seed).length := fun seed => by
    rw [hgenerator.length_eq]
    exact hdouble _
  have hD := hgenerator.indistinguishable_ballLeaves hdouble hballBits hballs
    (deficitDistinguisher (fun n => min (binBits n) (ballBits n + 2)) ballBits)
    (isPPT_deficitDistinguisher (by polytime) hballBits
      (h4.mono_of_le fun n => Nat.pow_le_pow_right two_pos (min_le_right _ _)) hballs)
  have hsel := hgenerator.ggmSelectivePuncturedSecure hdouble (inLen := fun n => n)
    ComputableInPolyTime.id' (encProd encσ encBits)
    (binPunctureSelective binBits ballBits adversary)
    (isPPT_binPunctureSelective hbinBits hballBits encσ adversary hadversary)
  set advD : ℕ → ℝ≥0 := fun n => Game.advantage
    (distinguishingGame (generatorEnsemble (ballLeaves generator ballBits) n)
      (deficitDistinguisher (fun n => min (binBits n) (ballBits n + 2)) ballBits n))
    (distinguishingGame (BitString.uniformList (2 ^ statBallBits ballBits n * n))
      (deficitDistinguisher (fun n => min (binBits n) (ballBits n + 2)) ballBits n)) with hadvD
  set advSel : ℕ → ℝ≥0 := fun n => Game.advantage
    (ProbComp.eval (pprfSelectiveRealGame generator (fun n => n)
      (binPunctureSelective binBits ballBits adversary) n))
    (ProbComp.eval (pprfSelectiveIdealGame generator (fun n => n)
      (binPunctureSelective binBits ballBits adversary) n)) with hadvSel
  refine ⟨fun n => if n < N0 then 1 else ((2 : ℝ≥0) ^ n)⁻¹ + advD n + advSel n, ?_, fun n => ?_⟩
  · refine ((negligible_inv_two_pow.add hD).add hsel).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N0] with n hn
    simp only [Pi.add_apply, not_lt.2 hn, ↓reduceIte]
  · dsimp only
    split_ifs with hn
    · exact (Game.advantage_le_one _ _).trans le_add_self
    by_cases hcap : binBits n < ballBits n + 2
    · have hN := hN0 n (not_lt.1 hn)
      have h := advantage_binPunctureRealGame_idealGame_le hlength (binBits := binBits)
        (ballBits := ballBits) adversary (n := n) (by omega) (by omega)
      have hdist : deficitDistinguisher (fun n => min (binBits n) (ballBits n + 2)) ballBits n =
          deficitDistinguisher binBits ballBits n := by
        funext word
        simp only [deficitDistinguisher, min_eq_left hcap.le]
      rwa [← hdist] at h
    · exact (Game.advantage_le_one _ _).trans
        (le_add_right (not_lt.1 ((binBallError_lt_one_iff binBits ballBits n).not.2 hcap)))

end Cslib.Crypto

namespace Cslib.Crypto.GGM

open Probability Turing.MultiTapeTM BitString
open scoped NNReal

variable (generator : List Bool → List Bool) (binBits ballBits : ℕ → ℕ)

/-- The simulator of Theorem 5.1: a GGM key punctured at a uniform ball, a uniform offset and a
fresh padding key. -/
noncomputable def smallDomainSim (n : ℕ) : ProbComp SmallDomainProgKey := do
  let key ← BitString.sampleList n
  let offset ← BitString.sampleList (binBits n)
  let ball ← BitString.sampleList (ballBits n)
  let padding ← BitString.sampleList n
  pure ⟨ggmPunctureWord generator key (padTo n ball), padding, offset⟩

/-- The bin word that programming a valid point `x` to `Eval(x) ⊕ Δ` punctures in: `x` if the
first bit of `Δ` is `true`, the all-ones word (the special bin) otherwise. Invalid points give a
word of the wrong length, so that the experiment of Lemma B.1 rejects as the privacy experiment
does. -/
def xorTarget (n : ℕ) (x Δ : List Bool) : List Bool :=
  if (x.length == binBits n && x != List.replicate (binBits n) true) = true then
    if BitString.listXor 1 [[false], Δ] = [false] then List.replicate (binBits n) true else x
  else
    List.replicate (binBits n + 1) false

/-- The adversary of Lemma B.1 built from an XOR functional programming privacy adversary: choose
the bin `xorTarget`, and complete the challenge with a fresh padding key. -/
noncomputable def privacyToBinPuncture {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool σ)
    (n : ℕ) : TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ where
  choose _ := do
    let ((x, Δ), state) ← (adversary n).choose ()
    pure (xorTarget binBits n x Δ, state)
  guess state challenge := do
    let padding ← BitString.sampleList n
    (adversary n).guess state
      (challenge.map fun punctured => ⟨punctured.punctured, padding, punctured.offset⟩)

/-- XORing a one-bit word with `Δ` keeps it exactly when `XOR`ing `[false]` with `Δ` does. -/
private theorem listXor_one_eq_self_iff (bit : Bool) (Δ : List Bool) :
    BitString.listXor 1 [[bit], Δ] = [bit] ↔ BitString.listXor 1 [[false], Δ] = [false] := by
  cases bit <;> cases h : Δ[0]?.getD false <;> simp [BitString.listXor, h]

/-- `xorTarget` has `binBits n` bits exactly on valid points. -/
private theorem length_xorTarget_iff (n : ℕ) (x Δ : List Bool) :
    (xorTarget binBits n x Δ).length = binBits n ↔
      (smallDomainPRF generator binBits ballBits).valid n x = true := by
  change _ ↔ (x.length == binBits n && x != List.replicate (binBits n) true) = true
  unfold xorTarget
  split_ifs with hvalid hflip
  · simp only [List.length_replicate, hvalid]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
    simp only [hvalid.1, Bool.and_eq_true, beq_iff_eq, true_and, hvalid.2]
  · simp only [List.length_replicate]
    exact ⟨fun h => absurd h (by omega), fun h => absurd h hvalid⟩

/-- On a valid point, the bin of `xorTarget` is the bin that programming to `Eval ⊕ Δ`
punctures in. -/
private theorem binaryValue_xorTarget (n : ℕ) (msk : SmallDomainKey) {x : List Bool} (Δ : List Bool)
    (hvalid : (smallDomainPRF generator binBits ballBits).valid n x = true) :
    binaryValue (xorTarget binBits n x Δ) =
      if BitString.listXor 1 [smallDomainEval generator binBits ballBits n msk x, Δ] =
          smallDomainEval generator binBits ballBits n msk x then
        specialBin (binBits n) else binaryValue x := by
  have hvalid' : (x.length == binBits n && x != List.replicate (binBits n) true) = true := hvalid
  rw [xorTarget, ite_eq_left hvalid', smallDomainEval]
  simp only [listXor_one_eq_self_iff]
  split_ifs
  · have := binaryValue_replicate_true (binBits n)
    simp only [specialBin]
    omega
  · rfl

/-- Programming a valid point to `Eval ⊕ Δ` punctures in the bin of `xorTarget`. -/
private theorem eval_smallDomainProg_xor (n : ℕ) (msk : SmallDomainKey) {x : List Bool}
    (Δ : List Bool) (hvalid : (smallDomainPRF generator binBits ballBits).valid n x = true) :
    ProbComp.eval (smallDomainProg generator binBits ballBits n msk x
        (BitString.listXor 1 [smallDomainEval generator binBits ballBits n msk x, Δ])) =
      (ProbComp.eval (punctureInBin generator binBits ballBits n msk.puncturable msk.offset
        (binaryValue (xorTarget binBits n x Δ)))).map
          (Option.map fun punctured => ⟨punctured, msk.padding, msk.offset⟩) := by
  rw [binaryValue_xorTarget generator binBits ballBits n msk Δ hvalid]
  simp only [smallDomainProg, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- The real programming privacy experiment for the XOR family is the real experiment of
Lemma B.1 against `privacyToBinPuncture`. -/
theorem eval_progPrivRealGame_xor {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool σ)
    (n : ℕ) :
    ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivRealGame
        (xorFamily (smallDomainPRF generator binBits ballBits).outLen) adversary n) =
      ProbComp.eval (binPunctureRealGame generator binBits ballBits
        (privacyToBinPuncture binBits adversary) n) := by
  simp only [ProgrammablePRF.progPrivRealGame, binPunctureRealGame, privacyToBinPuncture,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1
  funext ⟨⟨x, Δ⟩, state⟩
  dsimp only
  by_cases hvalid : (smallDomainPRF generator binBits ballBits).valid n x = true
  · have hlen := (length_xorTarget_iff generator binBits ballBits n x Δ).2 hvalid
    simp only [hvalid, hlen, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList]
    simp only [smallDomainPRF, xorFamily, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
    simp only [eval_smallDomainProg_xor generator binBits ballBits n _ Δ hvalid, PMF.bind_map]
    pmf_swap
    simp [Option.map_map, Function.comp_def]
  · have hlen := mt (length_xorTarget_iff generator binBits ballBits n x Δ).1 hvalid
    simp only [hvalid, hlen, ↓reduceIte, Bool.false_eq_true]

/-- The ideal programming privacy experiment with `smallDomainSim` is the ideal experiment of
Lemma B.1 against `privacyToBinPuncture`. -/
theorem eval_progPrivIdealGame_smallDomainSim {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool σ)
    (n : ℕ) :
    ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivIdealGame
        (smallDomainSim generator binBits ballBits) adversary n) =
      ProbComp.eval (binPunctureIdealGame generator binBits ballBits
        (privacyToBinPuncture binBits adversary) n) := by
  simp only [ProgrammablePRF.progPrivIdealGame, binPunctureIdealGame, privacyToBinPuncture,
    smallDomainSim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1
  funext ⟨⟨x, Δ⟩, state⟩
  dsimp only
  by_cases hvalid : (smallDomainPRF generator binBits ballBits).valid n x = true
  · have hlen := (length_xorTarget_iff generator binBits ballBits n x Δ).2 hvalid
    simp only [hvalid, hlen, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, Option.map_some]
  · have hlen := mt (length_xorTarget_iff generator binBits ballBits n x Δ).1 hvalid
    simp only [hvalid, hlen, ↓reduceIte, Bool.false_eq_true]

end Cslib.Crypto.GGM

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM GGM
open scoped NNReal

/-- **Efficiency certificate** of the simulator `smallDomainSim`: it samples a GGM key, an offset,
a ball and a padding key, and punctures the key at the padded ball. -/
private theorem isPPTOn_smallDomainSim {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits) {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary) :
    IsPPTOn encUnary encSmallDomainProgKey (smallDomainSim generator binBits ballBits) := by
  have hpuncture := computableInPolyTime_ggmPunctureWord hgenerator
  ppt [smallDomainSim]

/-- **Efficiency certificate** of the reduction `privacyToBinPuncture`: its first stage runs the
adversary's first stage and computes `xorTarget`, its second stage samples a padding key and runs
the adversary's second stage on the completed challenge. -/
theorem isPPT_privacyToBinPuncture {binBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    {σ : Type} (encσ : σ ↪ List Bool)
    (adversary : ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool σ)
    (hadversary : TwoStage.IsPPT encUnit (encProd encBits encBits)
      (encOption encSmallDomainProgKey) encBool encσ adversary) :
    TwoStage.IsPPT encUnit encBits (encOption encPuncturedOffset) encBool encσ
      (privacyToBinPuncture binBits adversary) where
  choose := by ppt [privacyToBinPuncture, xorTarget]
  guess := by ppt [privacyToBinPuncture]

/-- **Theorem 5.1, privacy** ([GhoshalZhouShiPeng2025], Section 5.1) for Figure 2 on GGM:
with `n = 2 ^ binBits` bins and `m = 2 ^ ballBits` balls, the small-domain programmable PRF has
`√(n/m)/2`-XOR functional programming privacy, with the simulator `smallDomainSim`.

Compared with the paper: the error is half the paper's `√(n/m)`, and the hypothesis
`m = ω(n log λ)` (assumed by the paper's Lemma B.1) is not used; `m` is polynomially bounded, and
the logarithms of `n` and `m` are computable in polynomial time (which the simulator and the
reduction need to be uniform strict PPT). The paper's Section 5.1 also bounds `n` polynomially,
which is not needed, as in `PseudorandomGenerator.ggmBinPuncture`. The puncturable PRF and the
padding PRF are both the GGM tree of a length-doubling pseudorandom generator, not arbitrary secure
puncturable PRFs.

Lengths and error: at security parameter `λ` the valid points are the `log n`-bit words other than
the all-ones word (`n - 1` points, `log n = binBits λ`) and `outLen λ = 1`. Without
`m = ω(n log λ)` the error `√(n/m)/2` need not be below one: it is below one exactly when
`m > n/4` (`binBallError_lt_one_iff`), and at a `λ` with `m ≤ n/4` privacy says nothing. -/
theorem PseudorandomGenerator.smallDomainPRF_xorFunctionalProgPrivate
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n)
    {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    (smallDomainPRF generator binBits ballBits).XorFunctionalProgPrivate encSmallDomainProgKey
      (binBallError binBits ballBits) := by
  unfold ProgrammablePRF.XorFunctionalProgPrivate ProgrammablePRF.FunctionalProgPrivate
  refine ⟨smallDomainSim generator binBits ballBits,
    isPPTOn_smallDomainSim hgenerator.polyTime hbinBits hballBits,
    fun encσ adversary hadversary => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hgenerator.ggmBinPuncture hdouble hbinBits hballBits hballs encσ
    (privacyToBinPuncture binBits adversary)
    (isPPT_privacyToBinPuncture hbinBits encσ adversary hadversary)
  refine ⟨ν, hν, fun n => ?_⟩
  rw [eval_progPrivRealGame_xor, eval_progPrivIdealGame_smallDomainSim]
  exact hbound n

end Cslib.Crypto
