/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainPrivacy
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainEfficiency
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Tactic.PPT
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# A simulator that outputs uniform strings (Corollary 5.2)

Corollary 5.2 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025] for Figure 2 on GGM
(`Cslib.Crypto.GGM.smallDomainPRF`): with `n = 2 ^ binBits λ` bins and `m = 2 ^ ballBits λ`
balls, XOR functional programming privacy with error `√(n/m)/2` holds with a simulator that outputs
uniform strings of the appropriate lengths, namely a uniform ball (padded with zeros to the GGM
depth `λ`), `λ` uniform `λ`-bit co-path seeds, a uniform padding key and a uniform offset.
Appendix B.1 proves the corollary under the name "Theorem 5.2".

## Deviations from Corollary 5.2

* **A smaller error, without `m = ω(n log λ)`.** As for Theorem 5.1's privacy
  (`Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_xorFunctionalProgPrivate`), the error is half
  the paper's `√(n/m)` and is below one exactly when `m > n/4`.
* **"A random string of appropriate length".** The simulated key is read as uniform components of
  fixed lengths: the ball is padded with zeros, because the GGM tree has depth `λ` rather than
  `log m` once `m ≤ 2 ^ λ` (for all large `λ`; the negligible term covers the others), and
  the encoded key also carries the encoding's field framing, so it is not a uniform bit string.
  The simulator outputs a key, which the ideal experiment hands to the adversary as `some sk`.
* **Model.** Adversaries are uniform strict PPT, where the paper's are non-uniform.

## Main definitions

* `Cslib.Crypto.GGM.smallDomainRandomSim`: the simulator of Corollary 5.2.

## Main results

* `Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_xorProgPrivate_randomSim`: Corollary 5.2.

## Proof

The simulator of Theorem 5.1 (`Cslib.Crypto.GGM.smallDomainSim`) outputs a GGM key punctured at a
uniform ball. By the co-path claim (Claim B.2, `Cslib.Crypto.PseudorandomGenerator.ggmCopathSecure`)
for the adversary that chooses the padded ball (`privacyToCopath`, built from the programming
privacy adversary), it is indistinguishable from the ball with uniform co-path seeds.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.1,
  Corollary 5.2; Appendix B.1, Claim B.2 and the proof of Theorem 5.2.
-/

@[expose] public section

namespace Cslib.Crypto.GGM

open Probability Turing.MultiTapeTM BitString
open scoped NNReal

variable (binBits ballBits : ℕ → ℕ)

/-- The simulator of Corollary 5.2: a uniform ball padded with zeros to `n` bits, `n` uniform
`n`-bit co-path seeds, a uniform offset and a uniform padding key. -/
noncomputable def smallDomainRandomSim (n : ℕ) : ProbComp SmallDomainProgKey := do
  let ball ← BitString.sampleList (ballBits n)
  let copath ← OracleComp.replicate n (BitString.sampleList n)
  let offset ← BitString.sampleList (binBits n)
  let padding ← BitString.sampleList n
  pure ⟨⟨padTo n ball, copath⟩, padding, offset⟩

/-- The co-path adversary built from a programming privacy adversary: on a valid point it chooses
a uniform padded ball, and completes the punctured key it receives with a uniform offset and a
uniform padding key. Invalid points give a word of the wrong length, so that the co-path
experiments reject as the privacy experiments do. -/
private noncomputable def privacyToCopath {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool σ)
    (n : ℕ) : TwoStage Unit (List Bool) PuncturedKeyWord Bool σ where
  choose _ := do
    let ((x, _), state) ← (adversary n).choose ()
    let ball ← BitString.sampleList (ballBits n)
    pure (if (x.length == binBits n && x != List.replicate (binBits n) true) = true then
      padTo n ball else List.replicate (n + 1) false, state)
  guess state punctured := do
    let offset ← BitString.sampleList (binBits n)
    let padding ← BitString.sampleList n
    (adversary n).guess state (some ⟨punctured, padding, offset⟩)

variable (generator : List Bool → List Bool)

/-- Against `privacyToCopath`, a co-path experiment that challenges a point with `challenge point`
is the ideal programming privacy experiment for a simulator that runs `challenge` on a uniform
ball padded to `n` bits and adds a uniform offset and padding key, once balls fit in the GGM depth:
on a valid point the padded ball has `n` bits, and on an invalid point both experiments reject. -/
private theorem eval_progPrivIdealGame_eq_copath {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool σ)
    (n : ℕ) (ha : ballBits n ≤ n) (challenge : List Bool → ProbComp PuncturedKeyWord)
    {sim : ℕ → ProbComp SmallDomainProgKey}
    (hsim : ProbComp.eval (sim n) = ProbComp.eval (do
      let ball ← BitString.sampleList (ballBits n)
      let punctured ← challenge (padTo n ball)
      let offset ← BitString.sampleList (binBits n)
      let padding ← BitString.sampleList n
      pure ⟨punctured, padding, offset⟩)) :
    ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivIdealGame sim adversary n) =
      ProbComp.eval (do
        let (point, state) ← (privacyToCopath binBits ballBits adversary n).choose ()
        if point.length = n then
          let punctured ← challenge point
          (privacyToCopath binBits ballBits adversary n).guess state punctured
        else pure false) := by
  simp only [ProgrammablePRF.progPrivIdealGame, privacyToCopath, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1
  funext ⟨⟨x, Δ⟩, state⟩
  dsimp only
  by_cases hvalid : (smallDomainPRF generator binBits ballBits).valid n x = true
  · have hvalid' : (x.length == binBits n && x != List.replicate (binBits n) true) = true :=
      hvalid
    simp only [hvalid, hvalid', ↓reduceIte, hsim, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support (uniformList (ballBits n)) _ _ fun ball hball => ?_
    simp only [length_padTo ((length_of_mem_support_uniformList hball).trans_le ha), ↓reduceIte,
      ProbComp.eval_bind, BitString.eval_sampleList]
  · have hvalid' : ¬(x.length == binBits n && x != List.replicate (binBits n) true) = true :=
      hvalid
    simp [hvalid, hvalid', PMF.bind_const]

/-- The ideal programming privacy experiment with `smallDomainSim` is the real co-path experiment
against `privacyToCopath`, once balls fit in the GGM depth. -/
private theorem eval_progPrivIdealGame_smallDomainSim_eq_copathReal {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool σ)
    (n : ℕ) (ha : ballBits n ≤ n) :
    ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivIdealGame
        (smallDomainSim generator binBits ballBits) adversary n) =
      ProbComp.eval (pprfCopathRealGame generator (fun n => n)
        (privacyToCopath binBits ballBits adversary) n) := by
  rw [eval_progPrivIdealGame_eq_copath binBits ballBits generator adversary n ha
    (fun point => do let key ← BitString.sampleList n; pure (ggmPunctureWord generator key point))]
  · simp only [pprfCopathRealGame, bind_assoc, pure_bind]
  · simp only [smallDomainSim, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.bind_bind, PMF.pure_bind]
    pmf_swap

/-- The ideal programming privacy experiment with `smallDomainRandomSim` is the ideal co-path
experiment against `privacyToCopath`, once balls fit in the GGM depth. -/
private theorem eval_progPrivIdealGame_randomSim_eq_copathIdeal {σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool σ)
    (n : ℕ) (ha : ballBits n ≤ n) :
    ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivIdealGame
        (smallDomainRandomSim binBits ballBits) adversary n) =
      ProbComp.eval (pprfCopathIdealGame (fun n => n)
        (privacyToCopath binBits ballBits adversary) n) := by
  rw [eval_progPrivIdealGame_eq_copath binBits ballBits generator adversary n ha (fun point => do
    let copath ← OracleComp.replicate n (BitString.sampleList n); pure ⟨point, copath⟩)]
  · simp only [pprfCopathIdealGame, bind_assoc, pure_bind]
  · simp only [smallDomainRandomSim, bind_assoc, pure_bind]

end Cslib.Crypto.GGM

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM GGM
open scoped NNReal

/-- **Efficiency certificate** of the simulator `smallDomainRandomSim`: it samples `ballBits n`,
`n · n`, `binBits n` and `n` bits and pads the ball. -/
private theorem isPPTOn_smallDomainRandomSim {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary) :
    IsPPTOn encUnary encSmallDomainProgKey (smallDomainRandomSim binBits ballBits) := by
  ppt [smallDomainRandomSim]

/-- **Efficiency certificate** of the reduction `privacyToCopath`: its first stage runs the
adversary's first stage, samples and pads a ball and tests validity, its second stage samples an
offset and a padding key and runs the adversary's second stage. -/
private theorem isPPT_privacyToCopath {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    {σ : Type} (encσ : σ ↪ List Bool)
    (adversary : ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool σ)
    (hadversary : TwoStage.IsPPT encUnit (encProd encBits encBits)
      (encOption encSmallDomainProgKey) encBool encσ adversary) :
    TwoStage.IsPPT encUnit encBits encPuncturedKeyWord encBool encσ
      (privacyToCopath binBits ballBits adversary) where
  choose := by ppt [privacyToCopath]
  guess := by ppt [privacyToCopath]

/-- **Corollary 5.2** ([GhoshalZhouShiPeng2025], Section 5.1) for Figure 2 on GGM: with
`n = 2 ^ binBits` bins and `m = 2 ^ ballBits` balls, the small-domain programmable PRF has
`√(n/m)/2`-XOR functional programming privacy with the simulator `smallDomainRandomSim`, which
outputs uniform strings of the appropriate lengths (a uniform ball padded with zeros to `λ` bits,
`λ` uniform `λ`-bit co-path seeds, a uniform padding key and a uniform offset), together with a
strict-PPT certificate for that simulator.

Compared with the paper: the error is half the paper's `√(n/m)` and `m = ω(n log λ)` is not used,
as in `PseudorandomGenerator.smallDomainPRF_xorFunctionalProgPrivate`; the ball in the simulated
key is padded with zeros, because the GGM tree has depth `λ` rather than `log m` once
`m ≤ 2 ^ λ`. "A random string of appropriate length" is read as uniform components of fixed
lengths: the encoded key also carries field framing and those zeros. The simulator outputs a key,
which the ideal experiment hands to the adversary as `some sk`.

Lengths and error are those of `PseudorandomGenerator.smallDomainPRF_xorFunctionalProgPrivate`:
`binBits λ`-bit points other than the all-ones word, `outLen λ = 1`, and the error `√(n/m)/2`,
below one exactly when `m > n/4`; at a `λ` with `m ≤ n/4` the corollary says nothing. -/
theorem PseudorandomGenerator.smallDomainPRF_xorProgPrivate_randomSim
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n)
    {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    IsPPTOn encUnary encSmallDomainProgKey (smallDomainRandomSim binBits ballBits) ∧
      (smallDomainPRF generator binBits ballBits).FunctionalProgPrivateWith
        encSmallDomainProgKey encBits
        (xorFamily (smallDomainPRF generator binBits ballBits).outLen)
        (smallDomainRandomSim binBits ballBits) (binBallError binBits ballBits) := by
  refine ⟨isPPTOn_smallDomainRandomSim hbinBits hballBits, ?_⟩
  intro σ encσ adversary hadversary
  obtain ⟨ν, hν, hbound⟩ := hgenerator.ggmBinPuncture hdouble hbinBits hballBits hballs encσ
    (privacyToBinPuncture binBits adversary)
    (isPPT_privacyToBinPuncture hbinBits encσ adversary hadversary)
  have hcopath := hgenerator.ggmCopathSecure hdouble (inLen := fun n => n)
    ComputableInPolyTime.id' encσ (privacyToCopath binBits ballBits adversary)
    (isPPT_privacyToCopath hbinBits hballBits encσ adversary hadversary)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1
    ((PolynomiallyBounded.eventually_lt_two_pow hballs).mono fun _ hn =>
      ((Nat.pow_lt_pow_iff_right one_lt_two).1 hn).le)
  set advC : ℕ → ℝ≥0 := fun n => Game.advantage
    (ProbComp.eval (pprfCopathRealGame generator (fun n => n)
      (privacyToCopath binBits ballBits adversary) n))
    (ProbComp.eval (pprfCopathIdealGame (fun n => n)
      (privacyToCopath binBits ballBits adversary) n)) with hadvC
  refine ⟨fun n => if n < N0 then 1 else ν n + advC n, ?_, fun n => ?_⟩
  · refine (hν.add hcopath).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N0] with n hn
    simp only [Pi.add_apply, not_lt.2 hn, ↓reduceIte]
  · dsimp only
    split_ifs with hn
    · exact (Game.advantage_le_one _ _).trans le_add_self
    have ha := hN0 n (not_lt.1 hn)
    have hreal := hbound n
    rw [← eval_progPrivRealGame_xor, ← eval_progPrivIdealGame_smallDomainSim] at hreal
    have hsim : Game.advantage
        (ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivIdealGame
          (smallDomainSim generator binBits ballBits) adversary n))
        (ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivIdealGame
          (smallDomainRandomSim binBits ballBits) adversary n)) = advC n := by
      rw [hadvC]
      dsimp only
      rw [eval_progPrivIdealGame_smallDomainSim_eq_copathReal binBits ballBits generator
        adversary n ha, eval_progPrivIdealGame_randomSim_eq_copathIdeal binBits ballBits
        generator adversary n ha]
    calc _ ≤ _ := Game.advantage_triangle _
          (ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivIdealGame
            (smallDomainSim generator binBits ballBits) adversary n)) _
      _ ≤ (binBallError binBits ballBits n + ν n) + advC n := by
          rw [hsim]
          gcongr
      _ = binBallError binBits ballBits n + (ν n + advC n) := add_assoc _ _ _

end Cslib.Crypto
