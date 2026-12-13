/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.ProxySignature.Security
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete ROM Forking Bounds, Finite-Control Transfers, and Refutations for Proxy Signatures

Concrete quantitative security bounds, finite-control resource reductions, and unconditional
attack witnesses for `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyWarrantNativeROMScheme`
and `wordProxyProtectionGame` (`CslibFrontier/Crypto/Computational/ProxySignature/Scheme.lean` and
`Security.lean`).

Following `CslibFrontier/Crypto/Computational/SchnorrSignature/Concrete.lean` and
`CslibFrontier/Crypto/Computational/DiscreteLog/Concrete.lean`, finite-control resource tracking
(`#5285`) bounds both tape count and finite-control cardinality alongside step count so lookup-table
cheating in `(k, |Control|)` is excluded:

* `proxyConcreteError` and `proxyConcreteError_lt_one`: explicit two-order forking error surface
  and a non-trivial parameter regime certifying `proxyConcreteError clock qOrd n m wDL < 1`.
* `proxyConcreteForkingAdversary`, `isPPTOn_proxyConcreteForkingAdversary`, and
  `exists_withinDiscreteLogControl_proxyConcreteForkingAdversary`: concrete two-order forking
  discrete-logarithm extractor and its uniform PPT / finite-control certificates.
* `succProbability_wordProxyWarrantEufCmaGame_le_of_runOracle`,
  `exists_proxyConcreteForkingReduction_of_computesOracleInTime`, and
  `succProbability_wordProxyWarrantEufCmaGame_le_of_controlWithin`: single-`(n, d)` and uniform
  concrete ROM warrant-EUF-CMA bounds from `runOracle`, `ComputesOracleInTime`, and
  `WithinProxyWarrantControl`.
* `ProxyWarrantControlBudget`, `WithinProxyWarrantControl`, and
  `proxyWarrantEUFCMA_of_controlWithin`: finite-control admissibility predicate and recovery of
  asymptotic `ProxyWarrantEUFCMA`.
* `isQueryBounded_originalSignerCancellationForger` and `not_wordProxyProtection_succWithin`:
  unconditional `≤ 2`-RO-query (`0` delegation query), probability-`1` concrete refutation of
  proxy protection for KPW97.
* `zeroChallengeWarrantForger`,
  `inv_two_pow_le_succProbability_wordProxyWarrantEufCmaGame_zeroChallenge`,
  and `not_proxyWarrantEUFCMA_of_not_negligible`: explicit `0`-query strict-PPT forger achieving
  exact `1 / 2 ^ m` success (`1` at `m = 0`), proving that negligible challenge width
  `1 / 2 ^ width n` is necessary for `ProxyWarrantEUFCMA`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyConcreteError`: concrete two-order ROM
  forking error term.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyConcreteForkingAdversary`: concrete
  `(clock, keysLen)` discrete-logarithm extractor.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.ProxyWarrantControlBudget`,
  `WithinProxyWarrantControl`: finite-control and clock resource predicate (`#5285`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.zeroChallengeWarrantForger`: `0`-query `1 / 2 ^ m`
  challenge-collision warrant forger.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyConcreteError_lt_one`
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_proxyConcreteForkingAdversary`
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_wordProxyWarrantEufCmaGame_le`
* `exists_proxyConcreteForkingReduction_of_computesOracleInTime`
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyWarrantEUFCMA_of_controlWithin`
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_wordProxyProtection_succWithin`
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_proxyWarrantEUFCMA_of_not_negligible`

## References

* [D. Pointcheval, J. Stern,
  *Security Arguments for Digital Signatures and Blind Signatures*][PointchevalStern2000]
* [M. Bellare, G. Neven,
  *Multi-Signatures in the Plain Public-Key Model and a General Forking Lemma*][BellareNeven2006]
* [C. P. Schnorr, *Efficient Signature Generation by Smart Cards*][Schnorr1991]
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.ProxySignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

section ConcreteError

/-- Concrete two-order forking ROM EUF-CMA error bound for `proxyWarrantNativeROMScheme` at
private-coin/step clock `clock`, group order `qOrd`, scalar-sampling parameter `n`, challenge width
`m`, and discrete-logarithm advantage `wDL`. -/
@[expose] noncomputable def proxyConcreteError (clock qOrd n m : ℕ) (wDL : ℝ≥0) : ℝ≥0 :=
  let Q : ℕ := clock + 2
  ((clock * (2 * clock) : ℕ) : ℝ≥0) / (qOrd : ℝ≥0) +
    ((3 * clock + 2 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
    (Q : ℝ≥0) / (2 ^ m : ℝ≥0) +
    2 * (Q : ℝ≥0) ^ 2 / (2 ^ m : ℝ≥0) +
    (Q : ℝ≥0) * NNReal.sqrt (6 * (wDL + 1 / (2 ^ n : ℝ≥0))) +
    NNReal.sqrt ((Q : ℝ≥0) ^ 3 / (2 ^ m : ℝ≥0) +
      (Q : ℝ≥0) ^ 2 * NNReal.sqrt (6 * (Q : ℝ≥0) ^ 2 * (wDL + 1 / (2 ^ n : ℝ≥0))))

private theorem coe_proxyConcreteError (clock qOrd n m : ℕ) (wDL : ℝ≥0) :
    (proxyConcreteError clock qOrd n m wDL : ℝ) =
      ((clock * (2 * clock) : ℕ) : ℝ) / qOrd +
        ((3 * clock + 2 : ℕ) : ℝ) / 2 ^ n +
        ((clock + 2 : ℕ) : ℝ) / 2 ^ m +
        2 * ((clock + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m +
        ((clock + 2 : ℕ) : ℝ) * √(6 * ((wDL : ℝ) + 1 / 2 ^ n)) +
        √(((clock + 2 : ℕ) : ℝ) ^ 3 / 2 ^ m +
          ((clock + 2 : ℕ) : ℝ) ^ 2 *
            √(6 * ((clock + 2 : ℕ) : ℝ) ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n))) := by
  simp only [proxyConcreteError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one, Real.coe_sqrt]

private theorem sqrt_mul_inv_lt {Q x : ℝ} (hQ : 0 ≤ Q) (hx : 0 ≤ x)
    (h : 6 * Q ^ 2 * x < 1 / 324) :
    Q * √(6 * x) < 1 / 18 := by
  have hsq : Q * √(6 * x) = √(6 * Q ^ 2 * x) := by
    calc Q * √(6 * x) = √(Q ^ 2) * √(6 * x) := by rw [Real.sqrt_sq hQ]
      _ = √(Q ^ 2 * (6 * x)) := by rw [← Real.sqrt_mul (sq_nonneg Q)]
      _ = √(6 * Q ^ 2 * x) := by ring_nf
  rw [hsq]
  calc √(6 * Q ^ 2 * x) < √(1 / 324) := Real.sqrt_lt_sqrt (by positivity) h
    _ = 1 / 18 := by rw [show (1 / 324 : ℝ) = (1 / 18) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Non-trivial concrete security regime**: whenever the group order, scalar-sampling parameter
`n`, challenge width `m`, and discrete-logarithm advantage `wDL` satisfy explicit polynomial
margins relative to `clock`, `proxyConcreteError clock qOrd n m wDL < 1`. -/
theorem proxyConcreteError_lt_one (clock qOrd n m : ℕ) (wDL : ℝ≥0)
    (hord : 12 * clock ^ 2 < qOrd)
    (hn : 6 * (3 * clock + 2) < 2 ^ n)
    (hm : 18 * (clock + 2) ^ 3 < 2 ^ m)
    (hw : (wDL : ℝ) + 1 / (2 ^ n : ℝ) < 1 / (1944 * ((clock + 2 : ℕ) : ℝ) ^ 6)) :
    proxyConcreteError clock qOrd n m wDL < 1 := by
  rw [← NNReal.coe_lt_coe, coe_proxyConcreteError, NNReal.coe_one]
  set Q : ℝ := ((clock + 2 : ℕ) : ℝ)
  have hQ2 : (2 : ℝ) ≤ Q := by simp only [Q]; exact_mod_cast (by omega : 2 ≤ clock + 2)
  have hQpos : (0 : ℝ) < Q := by linarith
  have hqpos : (0 : ℝ) < qOrd := by exact_mod_cast (by omega : 0 < qOrd)
  have ht1 : ((clock * (2 * clock) : ℕ) : ℝ) / qOrd < 1 / 6 := by
    rw [div_lt_div_iff₀ hqpos (by norm_num)]
    exact_mod_cast (by nlinarith : (clock * (2 * clock)) * 6 < 1 * qOrd)
  have ht2 : ((3 * clock + 2 : ℕ) : ℝ) / 2 ^ n < 1 / 6 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by omega : (3 * clock + 2) * 6 < 1 * 2 ^ n)
  have ht34 : Q / 2 ^ m + 2 * Q ^ 2 / 2 ^ m < 1 / 6 := by
    have hsum : Q / 2 ^ m + 2 * Q ^ 2 / 2 ^ m =
        (((clock + 2) + 2 * (clock + 2) ^ 2 : ℕ) : ℝ) / 2 ^ m := by
      simp only [Q]; push_cast; ring
    have hc2 : 2 ≤ clock + 2 := by omega
    have hm' : ((clock + 2) + 2 * (clock + 2) ^ 2) * 6 < 2 ^ m :=
      lt_of_le_of_lt (by nlinarith) hm
    rw [hsum, div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by simpa using hm')
  have hQ6 : 6 * Q ^ 6 * ((wDL : ℝ) + 1 / 2 ^ n) < 1 / 324 := by
    calc 6 * Q ^ 6 * ((wDL : ℝ) + 1 / 2 ^ n)
        < 6 * Q ^ 6 * (1 / (1944 * Q ^ 6)) := mul_lt_mul_of_pos_left hw (by positivity)
      _ = 1 / 324 := by field_simp; ring
  have hQ2_le : 6 * Q ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n) < 1 / 324 := by
    have hpow : Q ^ 2 ≤ Q ^ 6 := by
      have hQ4 : (1 : ℝ) ≤ Q ^ 4 := one_le_pow₀ (by linarith)
      calc Q ^ 2 = Q ^ 2 * 1 := (mul_one _).symm
        _ ≤ Q ^ 2 * Q ^ 4 := mul_le_mul_of_nonneg_left hQ4 (sq_nonneg Q)
        _ = Q ^ 6 := by ring
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)) hQ6
  have ht5 : Q * √(6 * ((wDL : ℝ) + 1 / 2 ^ n)) < 1 / 18 :=
    sqrt_mul_inv_lt hQpos.le (by positivity) hQ2_le
  have ht6_sub1 : Q ^ 3 / 2 ^ m < 1 / 18 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hnat : ((clock + 2) ^ 3 * 18 : ℕ) < 1 * 2 ^ m := by omega
    have hreal : (((clock + 2 : ℕ) : ℝ) ^ 3 * 18) < 2 ^ m := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul] using
        (by exact_mod_cast hnat : (((clock + 2) ^ 3 * 18 : ℕ) : ℝ) < ((1 * 2 ^ m : ℕ) : ℝ))
    simpa only [Q, one_mul] using hreal
  have ht6_sub2 : Q ^ 2 * √(6 * Q ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n)) < 1 / 18 := by
    rw [mul_assoc 6 (Q ^ 2)]
    refine sqrt_mul_inv_lt (sq_nonneg Q) (by positivity) ?_
    calc 6 * (Q ^ 2) ^ 2 * (Q ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n))
        = 6 * Q ^ 6 * ((wDL : ℝ) + 1 / 2 ^ n) := by ring
      _ < 1 / 324 := hQ6
  have ht6 : √(Q ^ 3 / 2 ^ m + Q ^ 2 * √(6 * Q ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n))) < 1 / 3 := by
    calc √(Q ^ 3 / 2 ^ m + Q ^ 2 * √(6 * Q ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n)))
        < √(1 / 9) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 1 / 3 := by rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

end ConcreteError

section ConcreteReduction

variable (F : DecodablePrimeOrderGroupFamily)

/-- Concrete `(clock, keysLen)` discrete-logarithm forking extractor obtained by instantiating
`proxyForkingAdversary` with constant coin/step budget `clock` and public-key length guard
`keysLen`. -/
@[expose] noncomputable def proxyConcreteForkingAdversary {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ) (clock keysLen : ℕ)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.proxyForkingAdversary machine clock 0 keysLen 0 width n input

/-- `proxyConcreteForkingAdversary` is uniform strict PPT for every `(clock, keysLen)`. -/
@[program_certificate]
theorem isPPTOn_proxyConcreteForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) (clock keysLen : ℕ) :
    IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
      (fun input => F.proxyConcreteForkingAdversary machine width clock keysLen input.1 input.2) :=
  F.isPPTOn_proxyForkingAdversary machine clock 0 keysLen 0 width hwidth

/-- Finite-control `ControlProfile` certificate for `proxyConcreteForkingAdversary` in
`WithinDiscreteLogControl`. -/
theorem exists_withinDiscreteLogControl_proxyConcreteForkingAdversary {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) (clock keysLen : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B
        (F.proxyConcreteForkingAdversary machine width clock keysLen) :=
  exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_proxyConcreteForkingAdversary machine hwidth clock keysLen)

private theorem runWith_runOracle_eq_coins {k : ℕ} {Control Store : Type}
    (machine : MultiTapePTM k Bool Control Bool) (clock : ℕ) (input : List Bool)
    (h : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store) :
    ProbOracleComp.runWith h (machine.runOracle clock input) s =
      (BitString.uniformList clock).bind fun coins =>
        ProbOracleComp.runWith h
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input) s := by
  rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_eq_run_interpret]
  dsimp only [MultiTapePTM.runOracleConfigFrom]
  rw [MultiTapePTM.run_interpret_runConfigFrom_eq_coins machine
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h)
    (fun st => by simp only [ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform])
    clock (machine.initialConfig input) s]
  rw [PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  rw [MultiTapePTM.runCoins, MultiTapePTM.runFromCoins,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_eq_run_interpret]

/-- **Concrete fixed-parameter ROM warrant-EUF-CMA reduction** for any native word forger realized
on keys of length at most `keysLen` by `machine.runOracle clock`. -/
theorem succProbability_wordProxyWarrantEufCmaGame_le_of_runOracle
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (n clock keysLen : ℕ) (hn : 2 ^ width n ≤ F.order (description n))
    (hkeys : ∀ keys ∈ (ProbComp.eval (F.proxyWarrantNativeKeyGen n (description n))).support,
      keys.1.length ≤ keysLen)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hadv : ∀ keysWord : List Bool, keysWord.length ≤ keysLen →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv keysWord) s =
          ProbOracleComp.runWith oracle
            (machine.runOracle clock (encProd encUnary encBits (n, keysWord))) s) :
    Game.succProbability (wordProxyWarrantEufCmaGame (encBitString (width n))
      (F.proxyWarrantNativeROMScheme n (description n) (width n)) adv) ≤
      proxyConcreteError clock (F.order (description n)) n (width n)
        (Game.succProbability (F.discreteLogGame (fun j => PMF.pure (description j))
          (F.proxyConcreteForkingAdversary machine width clock keysLen) n)) := by
  have hbudget : savedCoinBudget clock 0 keysLen 0 n = clock := by simp [savedCoinBudget]
  have hclose := F.closeTo_wordProxyWarrantEufCmaGame_of_savedWordReplay (description n) n
    (width n) machine clock 0 keysLen 0 adv fun keys hmem Store h s => by
      have hlen : keys.1.length ≤ keysLen := hkeys keys hmem
      rw [hadv keys.1 hlen Store h s, runWith_runOracle_eq_coins, hbudget]
      refine PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
      have hcl : coins.length = clock := BitString.length_of_mem_support_uniformList hcoins
      have htake : coins.take (clock * ((encProd encUnary encBits (n, keys.1)).length + 1) ^ 0) =
          coins := by
        simpa only [pow_zero, mul_one] using List.take_of_length_le hcl.le
      have hkl : keys.1.length ≤ keysLen * (n + 1) ^ 0 := by simpa only [pow_zero, mul_one]
      simp only [savedRawWordReplay, ite_eq_left hkl, htake]
  have hbound := F.succProbability_wordProxyWarrantEufCmaGame_of_closeTo description width
    machine clock 0 keysLen 0 n hn adv hclose
  dsimp only at hbound
  rw [hbudget] at hbound
  rw [← NNReal.coe_le_coe, coe_proxyConcreteError]
  push_cast at hbound ⊢
  exact hbound

/-- **Concrete reduction certificate from `ComputesOracleInTime`**: unpacking
`ComputesOracleInTime` yields one fixed `MultiTapePTM` certifying `IsPPTOn`,
`WithinDiscreteLogControl`, and `proxyConcreteError` simultaneously across all `n`, `clock`, and
`keysLen` covering the runtime schedule and generated key lengths. -/
theorem exists_proxyConcreteForkingReduction_of_computesOracleInTime
    (description : ℕ → F.Desc) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    {t : ℕ → ℕ → ℕ} {adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hcomp : ComputesOracleInTime (encProd encBits encBits) t adv) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool),
      ∀ n clock keysLen : ℕ,
        (∀ m ≤ keysLen, t n m ≤ clock) →
        (∀ keys ∈ (ProbComp.eval (F.proxyWarrantNativeKeyGen n (description n))).support,
          keys.1.length ≤ keysLen) →
        IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
          (fun input => F.proxyConcreteForkingAdversary machine width clock keysLen
            input.1 input.2) ∧
        (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
          ∀ j, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl j B
            (F.proxyConcreteForkingAdversary machine width clock keysLen)) ∧
        Game.succProbability (wordProxyWarrantEufCmaGame (encBitString (width n))
          (F.proxyWarrantNativeROMScheme n (description n) (width n)) (adv n)) ≤
          proxyConcreteError clock (F.order (description n)) n (width n)
            (Game.succProbability (F.discreteLogGame (fun j => PMF.pure (description j))
              (F.proxyConcreteForkingAdversary machine width clock keysLen) n)) := by
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  refine ⟨k, Control, hfin, machine, fun n clock keysLen hclock hkeys => ?_⟩
  refine ⟨F.isPPTOn_proxyConcreteForkingAdversary machine hwidth clock keysLen,
    F.exists_withinDiscreteLogControl_proxyConcreteForkingAdversary machine hwidth clock keysLen,
    F.succProbability_wordProxyWarrantEufCmaGame_le_of_runOracle description width machine n clock
      keysLen (hwq n) hkeys (adv n) fun keysWord hlen State oracle s => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hmach (n, keysWord) State oracle s
  have hcfg := run_interpret_runOracleConfigFrom_eq_of_halted machine oracle
    (machine.initialConfig (encProd encUnary encBits (n, keysWord)))
    (hclock keysWord.length hlen) s hhalt
  rw [hlaw, MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, hcfg]

end ConcreteReduction

section FiniteControl

variable (F : DecodablePrimeOrderGroupFamily)

/-- Finite-control admissibility predicate for native proxy-signature word forgers at security
parameter `n`: `forger n` is realized at every public key `keysWord` by a halting `MultiTapePTM`
within `B.tapes` tapes, `B.states` control states, and step schedule
`B.profile ((encProd encUnary encBits (n, keysWord)).length)` (`#5285`). -/
@[expose] def WithinProxyWarrantControl (n : ℕ) (B : ControlProfile)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Prop :=
  ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool),
    k ≤ B.tapes ∧ Nat.card Control ≤ B.states ∧
    ∀ keysWord : List Bool,
      let stepBound := B.profile ((encProd encUnary encBits (n, keysWord)).length)
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> forger n keysWord) s =
          ProbOracleComp.runWith oracle
            (machine.runOracle stepBound (encProd encUnary encBits (n, keysWord))) s ∧
        ∀ final ∈ (ProbOracleComp.runWith oracle
            (machine.runOracleConfigFrom stepBound
              (machine.initialConfig (encProd encUnary encBits (n, keysWord)))) s).support,
          final.1.tapes.state = none

/-- Monotonicity of `WithinProxyWarrantControl` under larger `(tapes, states, profile)`. -/
theorem WithinProxyWarrantControl.mono {n : ℕ} {B₁ B₂ : ControlProfile}
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (h : WithinProxyWarrantControl n B₁ forger)
    (ht : B₁.tapes ≤ B₂.tapes) (hs : B₁.states ≤ B₂.states)
    (hp : ∀ m, B₁.profile m ≤ B₂.profile m) :
    WithinProxyWarrantControl n B₂ forger := by
  obtain ⟨k, Control, hfin, machine, hk_le, hs_le, hrun⟩ := h
  refine ⟨k, Control, hfin, machine, hk_le.trans ht, hs_le.trans hs,
    fun keysWord Store oracle s => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hrun keysWord Store oracle s
  have hcfg := run_interpret_runOracleConfigFrom_eq_of_halted machine oracle
    (machine.initialConfig (encProd encUnary encBits (n, keysWord)))
    (hp _) s hhalt
  refine ⟨?_, ?_⟩
  · rw [hlaw, MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, hcfg]
  · intro final hmem
    rw [hcfg] at hmem
    exact hhalt final hmem

/-- **Concrete finite-control EUF-CMA reduction**: any native forger satisfying
`WithinProxyWarrantControl n B` whose step schedule over keys up to `keysLen` is bounded by
`clock` transfers to an explicit `proxyConcreteForkingAdversary` extracted from a realizing machine
within `(B.tapes, B.states)`. -/
theorem succProbability_wordProxyWarrantEufCmaGame_le_of_controlWithin
    (description : ℕ → F.Desc) (width : ℕ → ℕ) (n clock keysLen : ℕ) (B : ControlProfile)
    (hn : 2 ^ width n ≤ F.order (description n))
    (hclock : ∀ m ≤ keysLen, B.profile (2 * n + 1 + m) ≤ clock)
    (hkeys : ∀ keys ∈ (ProbComp.eval (F.proxyWarrantNativeKeyGen n (description n))).support,
      keys.1.length ≤ keysLen)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hadv : WithinProxyWarrantControl n B forger) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool),
      k ≤ B.tapes ∧ Nat.card Control ≤ B.states ∧
      Game.succProbability (wordProxyWarrantEufCmaGame (encBitString (width n))
        (F.proxyWarrantNativeROMScheme n (description n) (width n)) (forger n)) ≤
        proxyConcreteError clock (F.order (description n)) n (width n)
          (Game.succProbability (F.discreteLogGame (fun j => PMF.pure (description j))
            (F.proxyConcreteForkingAdversary machine width clock keysLen) n)) := by
  obtain ⟨k, Control, hfin, machine, hk, hs, hrun⟩ := hadv
  refine ⟨k, Control, hfin, machine, hk, hs, ?_⟩
  refine F.succProbability_wordProxyWarrantEufCmaGame_le_of_runOracle description width machine n
    clock keysLen hn hkeys (forger n) fun keysWord hlen Store oracle s => ?_
  obtain ⟨hlaw, hhalt⟩ := hrun keysWord Store oracle s
  have hlen_enc : (encProd encUnary encBits (n, keysWord)).length =
      2 * n + 1 + keysWord.length := by
    enc_len
  have hle : B.profile ((encProd encUnary encBits (n, keysWord)).length) ≤ clock := by
    rw [hlen_enc]
    exact hclock keysWord.length hlen
  have hcfg := run_interpret_runOracleConfigFrom_eq_of_halted machine oracle
    (machine.initialConfig (encProd encUnary encBits (n, keysWord))) hle s hhalt
  rw [hlaw, MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, hcfg]

/-- Recover asymptotic `ProxyWarrantEUFCMA` from `Game.SuccWithin` bounds under finite-control
admissibility `WithinProxyWarrantControl`. -/
theorem proxyWarrantEUFCMA_of_controlWithin {description : ℕ → F.Desc} {width : ℕ → ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsec : Game.SuccWithin
      (fun forger n => wordProxyWarrantEufCmaGame (encBitString (width n))
        (F.proxyWarrantNativeROMScheme n (description n) (width n)) (forger n))
      WithinProxyWarrantControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.ProxyWarrantEUFCMA description width := by
  refine Game.Indistinguishable.of_negligible_succProbability fun program hprog => ?_
  obtain ⟨t₀, ht₀, hcomp⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hprog.on
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  let prof : ℕ → ℕ := fun len => c * (len + 1) ^ d
  have hprof : PolynomiallyBounded prof :=
    (PolynomiallyBounded.const c).mul
      ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow d)
  let b : ControlProfile := ⟨k, Nat.card Control, prof⟩
  have hb_within : ∀ n, WithinProxyWarrantControl n b program := fun n => by
    refine ⟨k, Control, hfin, machine, le_rfl, le_rfl, fun keysWord Store oracle s => ?_⟩
    obtain ⟨hlaw, hhalt⟩ := hmach (n, keysWord) Store oracle s
    have hcfg := run_interpret_runOracleConfigFrom_eq_of_halted machine oracle
      (machine.initialConfig (encProd encUnary encBits (n, keysWord)))
      (hle (n, keysWord)) s hhalt
    refine ⟨?_, ?_⟩
    · rw [hlaw, MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, hcfg]
    · intro final hmem
      change final ∈ (ProbOracleComp.runWith oracle
        (machine.runOracleConfigFrom (c * ((encProd encUnary encBits (n, keysWord)).length + 1) ^ d)
          (machine.initialConfig (encProd encUnary encBits (n, keysWord)))) s).support at hmem
      rw [hcfg] at hmem
      exact hhalt final hmem
  exact negligible_of_le (hneg b hprof) fun n => hsec n b program (hb_within n)

end FiniteControl

section Refutations

variable (F : DecodablePrimeOrderGroupFamily)

/-- Explicit query bound: the KPW97 rogue-original-signer cancellation attack
`originalSignerCancellationForger` makes at most `2` total random-oracle queries and `0` delegation
queries. -/
theorem isQueryBounded_originalSignerCancellationForger (d : F.Desc) (m : ℕ)
    (keysWord : List Bool) :
    (F.originalSignerCancellationForger d m keysWord).IsQueryBounded 2 ∧
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) (fun q : Bool × List Bool => q.1 = true))
        (F.originalSignerCancellationForger d m keysWord) := by
  unfold originalSignerCancellationForger
  dsimp only
  constructor
  · unfold ProbOracleComp.IsQueryBounded
    rw [show (2 : ℕ) = 1 + (1 + 0) from rfl]
    refine OracleComp.IsCostBounded.bind ?_ fun _ =>
      OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ _
    · rw [OracleComp.isCostBounded_map_iff]
      exact OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) fun _ => 1) (Sum.inr _)
    · rw [OracleComp.isCostBounded_map_iff]
      exact OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) fun _ => 1) (Sum.inr _)
  · refine OracleComp.QueriesSatisfy.bind
        ((OracleComp.queriesSatisfy_map_iff _ _).mpr
          (OracleComp.QueriesSatisfy.query (q := Sum.inr _) rfl)) fun _ =>
      OracleComp.QueriesSatisfy.bind
        ((OracleComp.queriesSatisfy_map_iff _ _).mpr
          (OracleComp.QueriesSatisfy.query (q := Sum.inr _) rfl)) fun _ =>
        OracleComp.QueriesSatisfy.pure _

/-- **Unconditional concrete refutation of proxy protection for KPW97**: at every `(d, m, n)` and
every concrete bound `ε < 1`, `originalSignerCancellationForger d m` (using at most `2` ROM
queries and `0` delegation queries) beats `ε` with probability `1`. -/
theorem not_wordProxyProtection_succWithin (d : F.Desc) (m n : ℕ) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ (Game.succProbability (F.wordProxyProtectionGame d m n
        (F.originalSignerCancellationForger d m)) ≤ ε) := by
  rw [F.succProbability_originalSignerCancellation_eq_one]
  exact not_le_of_gt hε

/-- **Zero-query challenge-collision warrant forger**: sets `warrant = []`,
`commitK = 0 - pkP`, `sigR = 0`, `sigS = []`, making `0` queries (`IsQueryBounded 0`). Whenever
the verifier's lazy oracle maps `Hw([], pkP, commitK)` to all-false bits (`0`), verification passes
for every `Hm` response. -/
@[expose] def zeroChallengeWarrantForger (d : F.Desc) (keysWord : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) :=
  let keys := decodeProxyWarrantKeys.decode keysWord
  let zeroPt := F.toPrimeOrderGroupFamily.schnorrCommitBits (d, [])
  let commitK := F.add (d, zeroPt, F.smul (d, F.order d - 1, keys.pkP))
  pure ([], encWordProxySig ⟨[], commitK, zeroPt, []⟩)

/-- `zeroChallengeWarrantForger` makes `0` queries on every input. -/
theorem isQueryBounded_zeroChallengeWarrantForger (d : F.Desc) (keysWord : List Bool) :
    (F.zeroChallengeWarrantForger d keysWord).IsQueryBounded 0 := by
  unfold zeroChallengeWarrantForger
  exact OracleComp.IsCostBounded.pure _ _

/-- `zeroChallengeWarrantForger` is uniformly strict oracle-PPT in `(d, keysWord)`. -/
@[fun_prop]
theorem isOraclePPTOn_zeroChallengeWarrantForger :
    IsOraclePPTOn (encProd F.encDesc encBits) (encProd encBits encBits)
      (fun p : F.Desc × List Bool => F.zeroChallengeWarrantForger p.1 p.2) := by
  ppt [zeroChallengeWarrantForger]

/-- Instantiating `zeroChallengeWarrantForger` at any poly-time computable group family
`description` yields a uniform oracle-PPT forger. -/
theorem isOraclePPT_zeroChallengeWarrantForger {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc) :
    IsOraclePPT (encProd encBits encBits)
      (fun n keysWord => F.zeroChallengeWarrantForger (description n) keysWord) := by
  have := F.isOraclePPTOn_zeroChallengeWarrantForger
  ppt

private theorem proxyVerifyWord_zeroChallenge_true (d : F.Desc) (m : ℕ)
    (uO uP : F.Carrier d) (eM : BitString m) :
    F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨[], F.encode d (-uP), F.encode d 0, []⟩,
      List.ofFn (fun _ : Fin m => false), List.ofFn eM) = true := by
  have hw0 : (ofBits (List.ofFn (fun _ : Fin m => false)) : ZMod (F.order d)) = 0 := by
    have hfalse : List.ofFn (fun _ : Fin m => false) = List.replicate m false := by
      apply List.ext_getElem <;> simp
    rw [hfalse]
    suffices ∀ k : ℕ, ofBits (List.replicate k false) = 0 by simp [this]
    intro k
    induction k with
    | zero => rfl
    | succ k _ => simp [List.replicate_succ, ofBits]
  rw [F.proxyVerifyWord_encode]
  refine ⟨-uP, 0, rfl, rfl, ?_⟩
  have hnil : (ofBits [] : ZMod (F.order d)) = 0 := by simp [ofBits]
  simp only [hw0, hnil, zero_smul, add_zero, neg_add_cancel, smul_zero]

private theorem mem_support_proxyWarrantNativeKeyGen_iff (d : F.Desc) (n : ℕ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.proxyWarrantNativeKeyGen n d)).support) :
    ∃ kO kP : ℕ,
      keys = (encProxyWarrantKeys ⟨F.encode d ((kO : ZMod (F.order d)) • F.generator d),
        F.encode d ((kP : ZMod (F.order d)) • F.generator d),
        F.toPrimeOrderGroupFamily.encScalar d (kP : ZMod (F.order d))⟩,
        encProd encBits encBits (F.toPrimeOrderGroupFamily.encScalar d kO,
          F.encode d ((kP : ZMod (F.order d)) • F.generator d))) := by
  dsimp only [proxyWarrantNativeKeyGen, PrimeOrderGroupFamily.schnorrSigKeyGen] at hkeys
  supp_cases hkeys with ⟨_, ⟨kO, _, rfl⟩, _, ⟨kP, _, rfl⟩, rfl⟩
  have hsk (k : ℕ) : (k % F.order d).bits =
      F.toPrimeOrderGroupFamily.encScalar d (k : ZMod (F.order d)) := by
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply, ZMod.val_natCast]
  exact ⟨kO, kP, by simp only [F.smul_encode, hsk]⟩

/-- **Exact `1 / 2 ^ m` concrete challenge-collision lower bound**: the `0`-query forger
`zeroChallengeWarrantForger` wins `wordProxyWarrantEufCmaGame` with probability at least
`1 / 2 ^ m` for every `(n, d, m)`. -/
theorem inv_two_pow_le_succProbability_wordProxyWarrantEufCmaGame_zeroChallenge
    (d : F.Desc) (m n : ℕ) :
    (1 / 2 ^ m : ℝ≥0) ≤
      Game.succProbability (wordProxyWarrantEufCmaGame (encBitString m)
        (F.proxyWarrantNativeROMScheme n d m) (F.zeroChallengeWarrantForger d)) := by
  classical
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  have hpow : (((1 / 2 ^ m : ℝ≥0) : ℝ≥0∞)) = (Fintype.card (BitString m) : ℝ≥0∞)⁻¹ := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp [one_div]
  rw [hpow]
  unfold wordProxyWarrantEufCmaGame worldGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, eval_world_worldRealize]
  refine Probability.PMF.le_bind_apply_on_support _ fun keys hkeys => ?_
  obtain ⟨kO, kP, rfl⟩ := F.mem_support_proxyWarrantNativeKeyGen_iff d n hkeys
  dsimp only
  simp only [zeroChallengeWarrantForger, decodeProxyWarrantKeys.decode_enc]
  rw [ROMSignature.runWith_runLogged_routeWordProgram]
  simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
    List.map_nil, List.contains_nil, Bool.not_false, Bool.and_true]
  simp only [proxyWarrantNativeROMScheme, proxyWarrantEncodedROMScheme,
    decodeProxyWarrantKeys.decode_enc, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  have hzero : F.toPrimeOrderGroupFamily.schnorrCommitBits (d, []) = F.encode d 0 := by
    have hnil : ofBits [] = 0 := rfl
    simp [PrimeOrderGroupFamily.schnorrCommitBits, F.smul_encode, hnil]
  have hneg : F.add (d, F.encode d 0,
      F.smul (d, F.order d - 1, F.encode d ((kP : ZMod (F.order d)) • F.generator d))) =
      F.encode d (-((kP : ZMod (F.order d)) • F.generator d)) := by
    simp only [F.smul_encode, F.add_encode, zero_add]
    rw [Nat.cast_sub (F.prime_order d).pos, ZMod.natCast_self, zero_sub, Nat.cast_one,
      neg_one_smul]
  rw [hzero, hneg]
  simp only [decodeWordProxySig.decode_enc]
  let uO := (kO : ZMod (F.order d)) • F.generator d
  let uP := (kP : ZMod (F.order d)) • F.generator d
  let qW := proxyHwPoint ([], F.encode d uP, F.encode d (-uP))
  let qM := proxyHmPoint ([], F.encode d (-uP), [], F.encode d 0)
  let c0 : BitString m := fun _ => false
  have hinner :
      (((oracle (BitString m) qM).run [(qW, c0)]).bind fun eRes =>
        PMF.pure (F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
          ⟨[], F.encode d (-uP), F.encode d 0, []⟩, List.ofFn c0, List.ofFn eRes.1))) true = 1 := by
    have hfn : (fun eRes : BitString m × List (List Bool × BitString m) =>
        PMF.pure (F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
          ⟨[], F.encode d (-uP), F.encode d 0, []⟩, List.ofFn c0, List.ofFn eRes.1))) =
        fun _ => PMF.pure true :=
      funext fun eRes => congrArg PMF.pure (F.proxyVerifyWord_zeroChallenge_true d m uO uP eRes.1)
    rw [hfn, PMF.bind_const]
    simp
  calc (Fintype.card (BitString m) : ℝ≥0∞)⁻¹
      = (oracle (BitString m) qW).run [] (c0, [(qW, c0)]) := by
        simp [oracle, memoize, StateT.run]
    _ = (oracle (BitString m) qW).run [] (c0, [(qW, c0)]) *
          (((oracle (BitString m) qM).run [(qW, c0)]).bind fun eRes =>
            PMF.pure (F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
              ⟨[], F.encode d (-uP), F.encode d 0, []⟩, List.ofFn c0, List.ofFn eRes.1))) true := by
        rw [hinner, mul_one]
    _ ≤ _ := by
        rw [PMF.bind_apply]
        exact le_tsum (α := ℝ≥0∞) (fun a => ((oracle (BitString m) qW).run [] a) *
          (((oracle (BitString m) qM).run a.2).bind fun eRes =>
            PMF.pure (F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
              ⟨[], F.encode d (-uP), F.encode d 0, []⟩,
              List.ofFn a.1, List.ofFn eRes.1))) true) (c0, [(qW, c0)])

/-- At zero challenge width (`m = 0`), `zeroChallengeWarrantForger` succeeds with exact probability
`1`. -/
theorem succProbability_wordProxyWarrantEufCmaGame_zeroChallenge_zero_width
    (d : F.Desc) (n : ℕ) :
    Game.succProbability (wordProxyWarrantEufCmaGame (encBitString 0)
      (F.proxyWarrantNativeROMScheme n d 0) (F.zeroChallengeWarrantForger d)) = 1 := by
  have hle := F.inv_two_pow_le_succProbability_wordProxyWarrantEufCmaGame_zeroChallenge d 0 n
  have h1 : (1 : ℝ≥0) ≤ Game.succProbability (wordProxyWarrantEufCmaGame (encBitString 0)
      (F.proxyWarrantNativeROMScheme n d 0) (F.zeroChallengeWarrantForger d)) := by
    simpa using hle
  exact le_antisymm (Game.succProbability_le_one _) h1

/-- **Concrete necessity of `1 / 2 ^ m` error**: no bound strictly smaller than `1 / 2 ^ m` can
hold against `zeroChallengeWarrantForger d` (`0` queries, uniform strict oracle-PPT). -/
theorem not_proxyWarrant_succWithin_lt_inv_two_pow (d : F.Desc) (m n : ℕ) {ε : ℝ≥0}
    (hε : ε < 1 / 2 ^ m) :
    ¬ (Game.succProbability (wordProxyWarrantEufCmaGame (encBitString m)
        (F.proxyWarrantNativeROMScheme n d m) (F.zeroChallengeWarrantForger d)) ≤ ε) :=
  not_le_of_gt (lt_of_lt_of_le hε
    (F.inv_two_pow_le_succProbability_wordProxyWarrantEufCmaGame_zeroChallenge d m n))

/-- **Necessity of the challenge-width condition in `warrantEufCma_proxyNativeROMScheme`**: if
`description` is computable in polynomial time and `1 / 2 ^ width n` is not negligible, then
`proxyWarrantNativeROMScheme` unconditionally fails `ProxyWarrantEUFCMA` (proved by the `0`-query
PPT witness `zeroChallengeWarrantForger`). -/
theorem not_proxyWarrantEUFCMA_of_not_negligible {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc) {width : ℕ → ℕ}
    (hnot : ¬ Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ¬ F.ProxyWarrantEUFCMA description width := by
  intro heuf
  apply hnot
  have hneg := Game.Indistinguishable.negligible_succProbability heuf
    (fun n keysWord => F.zeroChallengeWarrantForger (description n) keysWord)
    (F.isOraclePPT_zeroChallengeWarrantForger hdesc)
  exact negligible_of_le hneg fun n =>
    F.inv_two_pow_le_succProbability_wordProxyWarrantEufCmaGame_zeroChallenge
      (description n) (width n) n

end Refutations

end Cslib.Crypto.DecodablePrimeOrderGroupFamily

