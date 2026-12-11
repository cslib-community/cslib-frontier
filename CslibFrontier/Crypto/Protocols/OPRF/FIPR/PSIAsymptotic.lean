/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSI

import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Protocols.OPRF.FIPR.NRUnitCollision
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Ideal-Sampling Asymptotic DDH Bounds for OPRF-Hybrid FIPR OPRF-PSI

Derives ideal-sampling, unrestricted-simulator asymptotic bounds for `oprfPSIProtocol` (with
`nrUnitEval`) in the batched-OPRF hybrid model `batchOPRFWorld` solely from `F.DDH setup` (no
separate PRF-hop negligibility assumption; tracked under #5293):

1. **Setup-averaged non-receiver bound (`advantage_oprfPSI_setup_ne_receiver_le`)**: for every
   coalition `I ≠ {1}`, `setupSemiHonestAdvantage` is bounded by `(2 * mY * maxX) * E[1 / q]` via
   `semiHonestAdvantage_oprfPSI_ne_receiver_le_stat` and
   `PrimeOrderGroupFamily.advantage_bind_le_mul_expected_inv_order`.
2. **Setup-averaged receiver bound (`advantage_oprfPSI_setup_receiver_le`)**: for corrupted
   receiver `I = {1}`, any function-oracle adversary `A` satisfying `OraclePSITestMatch` induces a
   single `nrUnitWordRealGame` vs. `PrimeOrderGroupFamily.naorReingoldWordIdealGame` advantage
   term outside the `setup` expectation, plus `(mY n * maxX) * E[1 / q]`.
3. **Ideal-sampling reduction step (`negligible_oprfPSI_hybrid_ideal_of_DDH_of_oracle`)**:
   for polynomial-time `L`, polynomially bounded `mY` and `maxX`, and `F.DDH setup`, every coalition
   has negligible `setupSemiHonestAdvantage` against the unrestricted `noncomputable` `ProbComp`
   simulator `oprfPSISim` whenever at `I = {1}` a caller-supplied `IsOraclePPT encBool` word
   adversary realizes `OraclePSITestMatch` (discharged for word-level PPT inputs and distinguishers
   in `CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSIOraclePPT`).

## Scope and modeling boundaries

* **OPRF-hybrid model with ideal uniform key sampling and unrestricted simulator (`#5293`).**
  Protocol execution runs in `batchOPRFWorld (nrUnitEval (F.generator d))` with ideal uniform
  `NRUnitKey` sampling (`ProbComp.uniform`, matching `nrUnitWordRealGame`) and the unrestricted
  `noncomputable` `ProbComp` simulator `oprfPSISim` (not `ProtocolFamily.SemiHonestSecure`).
  Non-receiver coalitions `I ≠ {1}` hold statistically over unbounded distinguishers; corrupted
  receiver `I = {1}` takes a caller-supplied `IsOraclePPT` realization of `OraclePSITestMatch`
  (discharged for word-level PPT tests in `FIPR.PSIOraclePPT`).
* **No unverified internal PDF locators.** Background references cite already-registered
  bibliography keys without claiming internal section/theorem numbers.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.PSIReceiverView`: receiver-coalition view and output tuple of
  `oprfPSIProtocol`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.OraclePSITestMatch`: exact distributional match between a
  function-oracle adversary against `F.naorReingoldFunctionOracle d fn` and the receiver test `D` on
  `oprfPSIReceiverJoint`.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_oprfPSI_setup_ne_receiver_le`: setup-averaged
  statistical non-receiver bound `(2 * mY * maxX) * E[1 / q]`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_oprfPSI_setup_receiver_le`: setup-averaged
  corrupted-receiver reduction to a single `nrUnitWordRealGame` vs. `naorReingoldWordIdealGame`
  pair.
* `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_oprfPSI_hybrid_ideal_of_DDH_of_oracle`:
  ideal-sampling, unrestricted-simulator asymptotic reduction step from `F.DDH setup` and a
  caller-supplied `IsOraclePPT` test realization at `I = {1}`.

## References

* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
* [M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Journal of the ACM 51(2), 2004, pp. 231–262.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section Family

variable (F : PrimeOrderGroupFamily)

/-- Coalition `I` view and output tuple of `oprfPSIProtocol` over the group of `d`. -/
@[expose, reducible] def PSIReceiverView (I : Finset (Fin 2)) (d : F.Desc) (L mY : ℕ) : Type :=
  ((i : I) → PartyView (PSIIn (BitString L) mY)
    (oprfPSICoins (NRUnitKey (F.order d) L))
    (oprfPSISchedule mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)) i) ×
  ((i : Fin 2) → PSIOut (BitString L) i)

/-- A function-oracle adversary `A` satisfies `OraclePSITestMatch` when running `A n (F.encDesc d)`
against `F.naorReingoldFunctionOracle d fn` induces the exact same `PMF Bool` as running the
receiver distinguisher `D n d` on `oprfPSIReceiverJoint`. -/
@[expose] def OraclePSITestMatch (L mY : ℕ → ℕ)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (D : (n : ℕ) → (d : F.Desc) → PSIReceiverView F {1} d (L n) (mY n) → ProbComp Bool)
    (A : OracleDistinguisher) : Prop :=
  ∀ (n : ℕ) (d : F.Desc) (fn : BitString (L n) → F.Carrier d),
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
        PMF.pure (F.naorReingoldFunctionOracle d fn request.2)) (A n (F.encDesc d)) =
      ProbComp.eval
        (D n d (oprfPSIReceiverJoint (K := NRUnitKey (F.order d) (L n)) fn (x n d)))

/-- **Setup-averaged non-receiver bound**: for every coalition `I ≠ {1}`, `setupSemiHonestAdvantage`
of `oprfPSIProtocol` is at most `(2 * (mY * maxX)) * E[1 / q]`. -/
theorem advantage_oprfPSI_setup_ne_receiver_le (setup : PMF F.Desc) (L mY maxX : ℕ)
    {I : Finset (Fin 2)} (h1 : I ≠ {1})
    (x : (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) mY i)
    (hx : ∀ d ∈ setup.support, (x d 0).card ≤ maxX)
    (D : (d : F.Desc) → _ → ProbComp Bool) :
    setupSemiHonestAdvantage setup (fun d => oprfPSIProtocol (F.generator d) (F.order d) L mY)
        (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) I
        (fun d => oprfPSISim (F.generator d) (F.order d) L mY I) x D ≤
      ((2 * (mY * maxX) : ℕ) : ℝ≥0) * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  refine F.advantage_bind_le_mul_expected_inv_order setup ((2 * (mY * maxX) : ℕ) : ℝ≥0) _ _
    fun d hd => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have h := semiHonestAdvantage_oprfPSI_ne_receiver_le_stat (F.generator_ne_zero d) h1 (x d) (D d)
  simp only [semiHonestAdvantage, ProbComp.eval_bind] at h
  refine h.trans ?_
  gcongr
  exact hx d hd

/-- **Setup-averaged corrupted-receiver bound**: for `I = {1}`, `setupSemiHonestAdvantage` of
`oprfPSIProtocol` is at most `(mY n * maxX) * E[1 / q]` plus the advantage of a single
function-oracle adversary `A` satisfying `OraclePSITestMatch` between `nrUnitWordRealGame` and
`F.naorReingoldWordIdealGame`. -/
theorem advantage_oprfPSI_setup_receiver_le (setup : ℕ → PMF F.Desc) (L mY : ℕ → ℕ) (maxX n : ℕ)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (hx : ∀ d ∈ (setup n).support, (x n d 0).card ≤ maxX)
    (D : (n : ℕ) → (d : F.Desc) → PSIReceiverView F {1} d (L n) (mY n) → ProbComp Bool)
    (A : OracleDistinguisher) (hA : OraclePSITestMatch F L mY x D A) :
    setupSemiHonestAdvantage (setup n)
        (fun d => oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n))
        (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) {1}
        (fun d => oprfPSISim (F.generator d) (F.order d) (L n) (mY n) {1}) (x n) (D n) ≤
      ((mY n * maxX : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        Game.advantage (nrUnitWordRealGame F setup L A n)
          (F.naorReingoldWordIdealGame setup L A n) := by
  let RF : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (BitString (L n) → ZMod (F.order d))).bind fun R =>
      ProbComp.eval (D n d
        (oprfPSIReceiverJoint (K := NRUnitKey (F.order d) (L n)) (fun a => R a • F.generator d)
          (x n d)))
  have hreal : ((setup n).bind fun d =>
      ((oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n)).realJoint
        (batchOPRFWorld (nrUnitEval (F.generator d))) {1} (x n d)).bind
          fun r => ProbComp.eval (D n d r)) = nrUnitWordRealGame F setup L A n := by
    refine Cslib.Probability.PMF.bind_congr_on_support (setup n) _ _ fun d _ => ?_
    rw [realJoint_oprfPSI_receiver_eq, PMF.bind_map]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k _ => (hA n d _).symm
  have hRF : RF = F.naorReingoldWordIdealGame setup L A n := by
    refine Cslib.Probability.PMF.bind_congr_on_support (setup n) _ _ fun d _ => ?_
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun R _ => (hA n d _).symm
  have hideal : Game.advantage ((setup n).bind fun d =>
      (ProbComp.eval (idealJoint psiFunctionality {1}
        (oprfPSISim (F.generator d) (F.order d) (L n) (mY n) {1}) (x n d))).bind
          fun r => ProbComp.eval (D n d r)) RF ≤
      ((mY n * maxX : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    refine F.advantage_bind_le_mul_expected_inv_order (setup n) ((mY n * maxX : ℕ) : ℝ≥0) _ _
      fun d hd => ?_
    have hinj := smul_left_injective (ZMod (F.order d)) (F.generator_ne_zero d)
    refine (advantage_oprfPSI_ideal_rf_le (F.generator d) (F.order d) hinj (x n d)
      (D n d)).trans ?_
    gcongr
    exact hx d hd
  unfold setupSemiHonestAdvantage
  rw [hreal, ← hRF]
  game_trans RF using [hideal, (Game.advantage_comm _ _).le]

/-- Ideal-sampling, unrestricted-simulator asymptotic reduction step for `oprfPSIProtocol` in
`batchOPRFWorld` (tracked under #5293, not `ProtocolFamily.SemiHonestSecure`). Using ideal uniform
`NRUnitKey` sampling and the unrestricted `noncomputable` `ProbComp` simulator `oprfPSISim`, for
every coalition `I`, polynomial-time `L`, polynomially bounded `mY` and `maxX`, and `F.DDH setup`,
if a caller-supplied `IsOraclePPT encBool` word adversary realizes `OraclePSITestMatch` at `I = {1}`
(discharged for word-level PPT inputs and distinguishers in `FIPR.PSIOraclePPT`), then
`setupSemiHonestAdvantage` is negligible. -/
theorem negligible_oprfPSI_hybrid_ideal_of_DDH_of_oracle {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) {L mY maxX : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    (hmY : PolynomiallyBounded mY) (hmaxX : PolynomiallyBounded maxX) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (hx : ∀ n, ∀ d ∈ (setup n).support, (x n d 0).card ≤ maxX n)
    (D : (n : ℕ) → (d : F.Desc) → PSIReceiverView F I d (L n) (mY n) → ProbComp Bool)
    (hA : ∀ h1 : I = {1}, ∃ A : OracleDistinguisher, IsOraclePPT encBool A ∧
      OraclePSITestMatch F L mY x (h1 ▸ D) A) :
    Negligible fun n => setupSemiHonestAdvantage (setup n)
      (fun d => oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n))
      (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) I
      (fun d => oprfPSISim (F.generator d) (F.order d) (L n) (mY n) I) (x n) (D n) := by
  have hE := hDDH.negligible_expected_inv_order
  by_cases h1 : I = {1}
  · subst h1
    obtain ⟨A, hA, hmatch⟩ := hA rfl
    have hprf := negligible_nrUnitWordGame_ideal_of_DDH F hDDH hL hA
    have hstat : Negligible fun n => ((mY n * maxX n : ℕ) : ℝ≥0) *
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
      have hmYmax : PolynomiallyBounded fun n => mY n * maxX n := hmY.mul hmaxX
      negligible
    have hsum : Negligible fun n => ((mY n * maxX n : ℕ) : ℝ≥0) *
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        Game.advantage (nrUnitWordRealGame F setup L A n)
          (F.naorReingoldWordIdealGame setup L A n) := hstat.add hprf
    have hle := fun n => advantage_oprfPSI_setup_receiver_le F setup L mY (maxX n) n x (hx n) D A
      hmatch
    negligible using hle
  · have hstat : Negligible fun n => ((2 * (mY n * maxX n) : ℕ) : ℝ≥0) *
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
      have hmYmax : PolynomiallyBounded fun n => 2 * (mY n * maxX n) :=
        (PolynomiallyBounded.const 2).mul (hmY.mul hmaxX)
      negligible
    have hle := fun n => advantage_oprfPSI_setup_ne_receiver_le F (setup n) (L n) (mY n) (maxX n)
      h1 (x n) (hx n) (D n)
    negligible using hle

end Family

end Cslib.Crypto.Protocols.OPRF.FIPR
