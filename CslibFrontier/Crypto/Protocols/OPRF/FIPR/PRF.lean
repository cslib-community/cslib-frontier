/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.NaorReingold.Security
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol

import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.UniformRelabel

/-!
# Ideal-Sampling Pseudorandomness of Unit-Exponent Naor–Reingold Keys under DDH

Bridges the unit-exponent key space `NRUnitKey q L` used by the FIPR OPRF
(`CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol`) to the full-exponent Naor–Reingold PRF
(`CslibFrontier.Crypto.Computational.NaorReingold.Security`):

1. **Statistical unit-key bridge** (`advantage_uniform_units_fun_le`, `advantage_nrUnitFn_nrFn_le`,
   `advantage_nrUnitWordRealGame_le`): for prime `q`, restricting each of the `L` bit-position
   exponents from `ZMod q` to `(ZMod q)ˣ` changes any randomized function test's acceptance
   probability by at most `L / q`.
2. **Ideal-sampling word-level PRF security** (`negligible_nrUnitWordGame_ideal_of_DDH`): under
   `F.DDH setup` and polynomial-time `inLen`, every `IsOraclePPT encBool` adversary has negligible
   advantage distinguishing `nrUnitWordRealGame` (with ideal exact uniform `NRUnitKey` sampling)
   from `F.naorReingoldWordIdealGame`.

## Scope and modeling boundaries

* **Ideal-sampling step (`#5293`).** `nrUnitWordRealGame` draws keys via ideal exact uniform
  sampling (`PMF.uniformOfFintype (NRUnitKey (F.order d) (inLen n))`), mirroring
  `PrimeOrderGroupFamily.DDH.negligible_naorReingoldWordGame_ideal` in
  `CslibFrontier.Crypto.Computational.NaorReingold.Security`. Executable fair-coin unit-key
  sampling is tracked under #5293.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitFnRealGame`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nrFnRealGame`: unit-key and full-key Naor–Reingold
  function-test games.
* `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitWordRealGame`: setup-parameterized word-level real
  `NRUnitKey` PRF game (ideal uniform key sampling) against `OracleDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_uniform_units_fun_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_nrUnitFn_nrFn_le`: total variation bound `≤ L / q`
  between uniform unit exponents and uniform `ZMod q` exponents for prime `q`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_nrUnitWordRealGame_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_nrUnitWordGame_ideal_of_DDH`: setup-averaged
  word-level statistical bridge and ideal-sampling asymptotic DDH PRF security of `NRUnitKey`
  against `IsOraclePPT` adversaries.

## References

* [M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Journal of the ACM 51(2), 2004, pp. 231–262.
* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Unit-vector vs. full-vector total variation bound (`≤ L / q` for prime `q`). -/
theorem advantage_uniform_units_fun_le (q L : ℕ) [Fact q.Prime]
    (f : (Fin L → ZMod q) → PMF Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).bind fun u => f (fun i => (u i : ZMod q)))
      ((PMF.uniformOfFintype (Fin L → ZMod q)).bind f) ≤ (L : ℝ≥0) / (q : ℝ≥0) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let A : Finset (ZMod q) := Finset.univ.erase 0
  have hA : A.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  have h1 : (PMF.uniformOfFintype (ZMod q)ˣ).map Units.val = PMF.uniformOfFinset A hA := by
    ext x
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply, A]
    by_cases hx : x = 0
    · subst hx
      simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte, tsum_fintype]
      exact Finset.sum_eq_zero fun u _ => ite_eq_right fun h => u.ne_zero h.symm
    · rw [tsum_eq_single (Units.mk0 x hx) fun u hu =>
          ite_eq_right fun h => hu (Units.ext h.symm)]
      simp [hx, Finset.card_erase_of_mem, ZMod.card_units_eq_totient,
        Nat.totient_prime (Fact.out : q.Prime)]
  have h2 : PMF.uniformOfFintype (ZMod q) = PMF.uniformOfFinset Finset.univ Finset.univ_nonempty :=
    by ext a; simp [PMF.uniformOfFinset_apply]
  have hcoord : dist ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val)
      (PMF.uniformOfFintype (ZMod q)) = 1 / (q : ℝ) := by
    rw [h1, h2, PMF.dist_uniformOfFinset_of_card_le hA Finset.univ_nonempty (Finset.card_le_univ A)]
    have hsdiff : (Finset.univ : Finset (ZMod q)) \ A = {0} := by ext a; simp [A]
    simp [hsdiff]
  rw [← NNReal.coe_le_coe, Game.advantage_eq_nnDist, coe_nnDist]
  change dist ((PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).bind
      (f ∘ fun u i => (u i : ZMod q))) _ ≤ _
  rw [← PMF.bind_map, ← PMF.pi_uniformOfFintype, ← PMF.pi_map, ← PMF.pi_uniformOfFintype]
  exact ((PMF.dist_bind_le _ _ f).trans (PMF.dist_pi_le_sum _ _)).trans_eq (by
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_div, NNReal.coe_natCast, mul_one_div])

section NRUnitSecurity

variable (F : PrimeOrderGroupFamily)

/-- Real `NRUnitKey` function-test game for an arbitrary randomized test `test`. -/
@[expose] noncomputable def nrUnitFnRealGame (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) : Game :=
  (PMF.uniformOfFintype (NRUnitKey (F.order d) L)).bind fun k => test (nrUnitEval (F.generator d) k)

/-- Full `ZMod (F.order d)` Naor–Reingold function-test game for `test`. -/
@[expose] noncomputable def nrFnRealGame (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α₀ =>
    (PMF.uniformOfFintype (Fin L → ZMod (F.order d))).bind fun α =>
      test (F.naorReingoldEval d α₀ α)

/-- Statistical bridge between `NRUnitKey` and full `ZMod (F.order d)` Naor–Reingold (`≤ L / q`).
-/
theorem advantage_nrUnitFn_nrFn_le (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    Game.advantage (nrUnitFnRealGame F d L test) (nrFnRealGame F d L test) ≤
      (L : ℝ≥0) / (F.order d : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [show nrUnitFnRealGame F d L test = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α₀ =>
      (PMF.uniformOfFintype (Fin L → (ZMod (F.order d))ˣ)).bind fun u =>
        test (F.naorReingoldEval d α₀ (fun i => (u i : ZMod (F.order d)))) by
    unfold nrUnitFnRealGame
    symm
    calc (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α₀ =>
          (PMF.uniformOfFintype (Fin L → (ZMod (F.order d))ˣ)).bind fun u =>
            test (F.naorReingoldEval d α₀ (fun i => (u i : ZMod (F.order d)))))
        = (PMF.uniformOfFintype (ZMod (F.order d) × (Fin L → (ZMod (F.order d))ˣ))).bind
            fun p => test (F.naorReingoldEval d p.1 (fun i => (p.2 i : ZMod (F.order d)))) := by
          rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
          simp only [PMF.bind_map, Function.comp_def]
      _ = (PMF.uniformOfFintype (NRUnitKey (F.order d) L)).bind fun k =>
            test (nrUnitEval (F.generator d) k) := by
          relabel_uniform (nrUnitKeyEquiv (F.order d) L).symm with k]
  exact Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun α₀ =>
    advantage_uniform_units_fun_le (F.order d) L (fun α => test (F.naorReingoldEval d α₀ α))

/-- Setup-parameterized word-level real `NRUnitKey` PRF game (ideal exact uniform key sampling)
against `OracleDistinguisher`. -/
@[expose] noncomputable def nrUnitWordRealGame (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let k ← PMF.uniformOfFintype (NRUnitKey (F.order d) (inLen n))
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
      PMF.pure (F.naorReingoldWordOracle d (nrUnitEval (F.generator d) k) request.2))
    (adversary n (F.encDesc d))

/-- Pointwise-averaged statistical bridge between `nrUnitWordRealGame` and
`F.naorReingoldWordRealGame`. -/
theorem advantage_nrUnitWordRealGame_le (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
        (F.naorReingoldWordRealGame setup inLen adversary n) ≤
      (inLen n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let run (d : F.Desc) (fn : BitString (inLen n) → F.Carrier d) : PMF Bool :=
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
        PMF.pure (F.naorReingoldWordOracle d fn request.2)) (adversary n (F.encDesc d))
  have hfin : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
      (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).one_le)) zero_le).trans_eq
      (by simp [PMF.tsum_coe]))
  have hle : (Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
      (F.naorReingoldWordRealGame setup inLen adversary n) : ℝ≥0∞) ≤
      (inLen n : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
    refine (Game.coe_advantage_bind_le_tsum (setup n)
      (fun d => nrUnitFnRealGame F d (inLen n) (run d))
      (fun d => nrFnRealGame F d (inLen n) (run d))).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun d => ?_
    have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    calc setup n d * (Game.advantage (nrUnitFnRealGame F d (inLen n) (run d))
            (nrFnRealGame F d (inLen n) (run d)) : ℝ≥0∞)
        ≤ setup n d * (((inLen n : ℝ≥0) / (F.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left
            (ENNReal.coe_le_coe.mpr (advantage_nrUnitFn_nrFn_le F d (inLen n) (run d))) zero_le
      _ = (inLen n : ℝ≥0∞) * (setup n d * (F.order d : ℝ≥0∞)⁻¹) := by
          rw [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv hq0,
            ENNReal.coe_natCast]
          ring
  exact ENNReal.coe_le_coe.mp (hle.trans_eq (by
    rw [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_toNNReal hfin]))

/-- **Ideal-sampling word-level DDH PRF security of unit-exponent Naor–Reingold keys**:
ideal-sampling step (`nrUnitWordRealGame` draws keys from `PMF.uniformOfFintype (NRUnitKey ...)`
rather than an executable fair-coin sampler; executable fair-coin unit-key sampling is tracked
under #5293). Under `F.DDH setup` and polynomial-time `inLen`, every `IsOraclePPT encBool`
adversary has negligible advantage distinguishing `nrUnitWordRealGame` from
`F.naorReingoldWordIdealGame` (via
`PrimeOrderGroupFamily.DDH.negligible_naorReingoldWordGame_ideal`). -/
theorem negligible_nrUnitWordGame_ideal_of_DDH {setup : ℕ → PMF F.Desc} {inLen : ℕ → ℕ}
    (hDDH : F.DDH setup) (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n =>
      Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
        (F.naorReingoldWordIdealGame setup inLen adversary n) := by
  have hbridge : Negligible fun n =>
      Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
        (F.naorReingoldWordRealGame setup inLen adversary n) := by
    have hpoly : PolynomiallyBounded inLen := hinLen.polynomiallyBounded
    have hinv : Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
      hDDH.negligible_expected_inv_order
    have hle : ∀ n, Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
        (F.naorReingoldWordRealGame setup inLen adversary n) ≤
        (inLen n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
      advantage_nrUnitWordRealGame_le F setup inLen adversary
    negligible using hle
  have hnr := hDDH.negligible_naorReingoldWordGame_ideal hinLen hadversary
  have htri : ∀ n, Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
        (F.naorReingoldWordRealGame setup inLen adversary n) +
      Game.advantage (F.naorReingoldWordRealGame setup inLen adversary n)
        (F.naorReingoldWordIdealGame setup inLen adversary n) := fun n =>
    Game.advantage_triangle _ _ _
  negligible using htri

end NRUnitSecurity

end Cslib.Crypto.Protocols.OPRF.FIPR
