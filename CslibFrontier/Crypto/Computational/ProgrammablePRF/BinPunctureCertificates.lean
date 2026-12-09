/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.BinPuncture
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainEfficiency
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Tactic.RealizePPT

/-!
# Efficiency certificates of the reductions of Lemma B.1

The two reductions in the proof of Lemma B.1 of Ghoshal, Zhou, Shi and Peng
[GhoshalZhouShiPeng2025] (`Cslib.Crypto.PseudorandomGenerator.ggmBinPuncture`) are uniform strict
PPT.

## Main results

* `Cslib.Crypto.isPPT_binPunctureSelective`: the selective-puncturing reduction
  `Cslib.Crypto.GGM.binPunctureSelective`.
* `Cslib.Crypto.isPPT_deficitDistinguisher`: the distinguisher
  `Cslib.Crypto.GGM.deficitDistinguisher` of the PRF hop.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Appendix B.1,
  Lemma B.1.
-/

public section

namespace Cslib.Crypto.GGM

open Probability Turing.MultiTapeTM BitString

variable {α : Type} {input : α ↪ List Bool}

-- The library does not tag the `binaryWord` certificate for `fun_prop`.
attribute [local fun_prop] Cslib.Complexity.binaryWord_polyTime

/-- The offset that puts a computed leaf in a computed bin is polynomial time in a unary number of
bin bits. -/
private theorem computableInPolyTime_offsetFor {binBits target : α → ℕ} {leaf : α → List Bool}
    (hbinBits : ComputableInPolyTime binBits input encUnary)
    (htarget : ComputableInPolyTime target input encNat)
    (hleaf : ComputableInPolyTime leaf input encBits) :
    ComputableInPolyTime (fun a => offsetFor (binBits a) (target a) (leaf a)) input encBits := by
  unfold offsetFor
  realize_ppt

/-- `deficitCount` as the sum of a list over the bins. -/
private theorem deficitCount_eq_sum (b a : ℕ) (bins : List ℕ) :
    deficitCount b a bins = ((List.range (2 ^ b)).map fun c => 2 ^ a - 2 ^ b * bins.count c).sum :=
  rfl

end Cslib.Crypto.GGM

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM GGM

attribute [local fun_prop] GGM.computableInPolyTime_offsetFor

/-- **Efficiency certificate** of `deficitDistinguisher`: it samples
`binBits n + statBallBits ballBits n` bits, reads the bins of `2 ^ statBallBits ballBits n` rows,
computes `deficitCount` (a sum over the `2 ^ binBits n` bins) and compares. -/
theorem isPPT_deficitDistinguisher {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hbins : PolynomiallyBounded fun n => 2 ^ binBits n)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    IsPPT encBool (deficitDistinguisher binBits ballBits) := by
  have hbinCount := computableInPolyTime_two_pow_unary hbinBits hbins
  have hrows := computableInPolyTime_two_pow_statBallBits hballBits hballs
  simp only [statBallBits] at hrows
  unfold IsPPT deficitDistinguisher statBallBits
  simp only [deficitCount_eq_sum]
  realize_ppt

/-- **Efficiency certificate** of the selective-puncturing reduction `binPunctureSelective`: its
first stage runs the adversary's first stage and samples and pads a ball, its second stage computes
`offsetFor` and runs the adversary's second stage. -/
theorem isPPT_binPunctureSelective {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    {σ : Type} (encσ : σ ↪ List Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) (Option PuncturedOffset) Bool σ)
    (hadversary : TwoStage.IsPPT encUnit encBits (encOption encPuncturedOffset) encBool encσ
      adversary) :
    TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool (encProd encσ encBits)
      (binPunctureSelective binBits ballBits adversary) where
  choose := by ppt [binPunctureSelective]
  guess := by realize_ppt [binPunctureSelective]

end Cslib.Crypto
