/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomain
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
import CslibFrontier.Crypto.Computational.GGM.Security
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainEfficiency
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# The GGM leaves of all balls, as a pseudorandom generator

The PRF hop in the proof of programming correctness of Theorem 5.1 of Ghoshal, Zhou, Shi and Peng
[GhoshalZhouShiPeng2025] (Appendix B.1) for Figure 2 on GGM (`Cslib.Crypto.GGM.smallDomainPRF`).
Statistics of the bins of all `m` balls, such as whether a bin is empty, are computed from the
concatenated GGM leaves of the padded balls. GGM pseudorandomness makes this word
indistinguishable from a uniform word, whose rows give a uniform function from balls to bins.

## Deviations from Appendix B.1

* **The hop is made explicit.** The paper's correctness proof cites the pseudorandomness of `pPRF`
  in one sentence. Here the statistic reads the leaves of all balls as one word (`prgFromPRF`),
  and the library's GGM pseudorandomness (`PseudorandomGenerator.ggm`) makes that word
  pseudorandom.
* **Padded balls.** As in `smallDomainPRF`, the balls are padded to `n`-bit GGM inputs. The
  statistics read `statBallBits ballBits n = min (ballBits n) n` ball bits, so that padded balls
  stay distinct `n`-bit words; this is `ballBits n` for all large `n` when `2 ^ ballBits n` is
  polynomially bounded (`Cslib.PolynomiallyBounded.eventually_lt_two_pow`), and the remaining
  finitely many `n` are absorbed into negligible bounds.

## Main definitions

* `Cslib.Crypto.GGM.ballPoint`: the `i`-th ball padded to `n` bits, as a GGM query point.
* `Cslib.Crypto.GGM.ballLeaves`: the concatenated GGM leaves of all balls (`prgFromPRF`).

## Main results

* `Cslib.Crypto.GGM.listRows_ballLeaves_of_length`: for a generator providing two full labels,
  the rows of `ballLeaves` are the GGM leaves of the padded balls.
* `Cslib.Crypto.GGM.uniformList_map_listRows_leafBin`: the bins read from the rows of a uniform
  word form a uniform function from balls to bins.
* `Cslib.Crypto.PseudorandomGenerator.indistinguishable_ballLeaves`: `ballLeaves` is
  computationally indistinguishable from a uniform word.
* `Cslib.Crypto.computableInPolyTime_two_pow_statBallBits`: the number of balls read by the
  statistics is computable in unary.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Appendix B.1, proof of
  Theorem 5.1 (correctness).
-/

@[expose] public section

namespace Cslib.Crypto.GGM

open Probability Turing.MultiTapeTM BitString Filter
open scoped NNReal

variable (generator : List Bool → List Bool) (ballBits : ℕ → ℕ)

/-- The number of ball bits read by the statistics at parameter `n`: `min (ballBits n) n`, which
is `ballBits n` from some point on and keeps the padded balls distinct `n`-bit words. -/
def statBallBits (n : ℕ) : ℕ := min (ballBits n) n

/-- The `i`-th ball (`binaryWord` of `i`), padded to `n` bits, as a query point of the GGM tree. -/
noncomputable def ballPoint (n : ℕ) : Fin (2 ^ statBallBits ballBits n) ↪ BitString n where
  toFun i := BitString.ofList n (padTo n (binaryWord (statBallBits ballBits n) i))
  inj' i j h := by
    have hk : statBallBits ballBits n ≤ n := min_le_right _ _
    have hi := length_binaryWord i.isLt
    have hj := length_binaryWord j.isLt
    have h' := congrArg List.ofFn h
    simp only at h'
    rw [ofFn_ofList (length_padTo (hi.trans_le hk)),
      ofFn_ofList (length_padTo (hj.trans_le hk))] at h'
    simpa only [binaryValue_binaryWord, Fin.val_inj] using
      congrArg binaryValue (padTo_injective_of_length_eq (hi.trans hj.symm) h')

/-- The `i`-th padded ball, as a word: `binaryWord` of `i`, padded to `n` bits. -/
private theorem ofFn_ballPoint (n : ℕ) (i : Fin (2 ^ statBallBits ballBits n)) :
    List.ofFn (ballPoint ballBits n i) = padTo n (binaryWord (statBallBits ballBits n) i) :=
  ofFn_ofList (length_padTo ((length_binaryWord i.isLt).trans_le (min_le_right _ _)))

/-- The concatenated GGM leaves of all `2 ^ statBallBits ballBits n` padded balls, for a seed of
`n` bits. -/
noncomputable def ballLeaves (seed : List Bool) : List Bool :=
  prgFromPRF (eval generator) (fun n => 2 ^ statBallBits ballBits n) (fun n => n)
    (ballPoint ballBits) seed

/-- The rows of `ballLeaves` are the GGM leaves of the padded balls, in the order of `allWords`,
for a generator providing two full labels, the hypothesis under which the GGM leaves have the
seed's length (`length_eval`). Without it the statement fails: for `generator := fun _ => []`,
`ballBits := fun _ => 0` and `seed := [true]`, its left side is `[[false]]` and its right side
`[[]]`. -/
theorem listRows_ballLeaves_of_length
    (hlength : ∀ seed, 2 * seed.length ≤ (generator seed).length) (seed : List Bool)
    (h : ballBits seed.length ≤ seed.length) :
    listRows (2 ^ ballBits seed.length) seed.length (ballLeaves generator ballBits seed) =
      (allWords (ballBits seed.length)).map fun w => eval generator seed (padTo seed.length w) := by
  have hs : statBallBits ballBits seed.length = ballBits seed.length := min_eq_left h
  set words := (List.ofFn fun i : Fin (2 ^ statBallBits ballBits seed.length) =>
    List.ofFn (ballPoint ballBits seed.length i)).map (eval generator seed) with hwords
  have hrows := listRows_flatten words fun w hw => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hw
    exact length_eval hlength seed q
  rw [hwords, List.length_map, List.length_ofFn] at hrows
  rw [← hs]
  change listRows _ _ words.flatten = _
  rw [hrows]
  apply List.ext_getElem (by simp [allWords])
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_ofFn, allWords, List.getElem_range, ofFn_ballPoint]

/-- The bins (`leafBin b`) read from the `2 ^ a` rows of `n` bits of a uniform word form a uniform
function from the balls `Fin (2 ^ a)` to the bins `Fin (2 ^ b)`, when `b ≤ n`. -/
theorem uniformList_map_listRows_leafBin {a b n : ℕ} (hb : b ≤ n) :
    (uniformList (2 ^ a * n)).map (fun word => (listRows (2 ^ a) n word).map (leafBin b)) =
      (PMF.uniformOfFintype (Fin (2 ^ a) → Fin (2 ^ b))).map
        fun F => List.ofFn fun i => (F i : ℕ) := by
  let bin : BitString n → Fin (2 ^ b) := fun row =>
    ⟨leafBin b (List.ofFn row), by
      simpa only [leafBin, List.length_take, List.length_ofFn, min_eq_left hb] using
        binaryValue_lt_two_pow ((List.ofFn row).take b)⟩
  have hbin : (PMF.uniformOfFintype (BitString n)).map bin =
      PMF.uniformOfFintype (Fin (2 ^ b)) := by
    apply Probability.PMF.map_injective Fin.val_injective
    rw [PMF.map_comp, ← uniformList_binaryValue, ← uniformList_take hb]
    simp only [uniformList, PMF.map_comp]
    rfl
  calc (uniformList (2 ^ a * n)).map (fun word => (listRows (2 ^ a) n word).map (leafBin b))
      = ((uniformList (2 ^ a * n)).map (listRows (2 ^ a) n)).map (List.map (leafBin b)) := by
        rw [PMF.map_comp]
        rfl
    _ = ((PMF.uniformOfFintype (Fin (2 ^ a) → BitString n)).map fun rows i => bin (rows i)).map
          fun F => List.ofFn fun i => (F i : ℕ) := by
        rw [uniformList_listRows, PMF.map_comp, PMF.map_comp]
        congr 1
        funext rows
        simp only [Function.comp_apply, List.map_ofFn]
        rfl
    _ = _ := by
        rw [← Probability.PMF.pi_uniformOfFintype, ← Probability.PMF.pi_map, hbin,
          Probability.PMF.pi_uniformOfFintype]

end Cslib.Crypto.GGM

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM GGM

attribute [local fun_prop] Cslib.Complexity.binaryWord_polyTime

/-- The number of balls read by the statistics, `2 ^ statBallBits ballBits n`, is computable in
unary in polynomial time from unary `n`, when `ballBits` is and `2 ^ ballBits n` is polynomially
bounded. -/
theorem computableInPolyTime_two_pow_statBallBits {ballBits : ℕ → ℕ}
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    ComputableInPolyTime (fun n => 2 ^ statBallBits ballBits n) encUnary encUnary :=
  computableInPolyTime_two_pow_unary (by polytime [statBallBits])
    (hballs.mono (.of_forall fun _ => Nat.pow_le_pow_right two_pos (min_le_left _ _)))

/-- The padded balls are listed in polynomial time from unary `n`, when `ballBits` is computable
in polynomial time and `2 ^ ballBits n` is polynomially bounded. -/
private theorem computableInPolyTime_ballPoints {ballBits : ℕ → ℕ}
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (2 ^ statBallBits ballBits n) =>
        List.ofFn (ballPoint ballBits n i)) encUnary (encList encBits) := by
  have hcount := computableInPolyTime_two_pow_statBallBits hballBits hballs
  have hlist : ComputableInPolyTime (fun n => (List.range (2 ^ statBallBits ballBits n)).map
      fun i => padTo n (BitString.binaryWord (statBallBits ballBits n) i)) encUnary
      (encList encBits) := by
    simp only [statBallBits] at hcount ⊢
    realize_ppt
  convert hlist using 1
  funext n
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, ofFn_ballPoint]

/-- The concatenated GGM leaves of all padded balls are computationally indistinguishable from a
uniform word, for a secure length-doubling generator and a polynomially bounded number of balls
whose logarithm is computable in polynomial time. -/
theorem PseudorandomGenerator.indistinguishable_ballLeaves {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hgenerator : PseudorandomGenerator generator length)
    (hdouble : ∀ n, 2 * n ≤ length n) {ballBits : ℕ → ℕ}
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    ComputationallyIndistinguishable (generatorEnsemble (ballLeaves generator ballBits))
      (fun n => BitString.uniformList (2 ^ statBallBits ballBits n * n)) :=
  indistinguishable_prgFromPRF (hgenerator.ggm hdouble) (ballPoint ballBits)
    (computableInPolyTime_ballPoints hballBits hballs) ComputableInPolyTime.id'

end Cslib.Crypto
