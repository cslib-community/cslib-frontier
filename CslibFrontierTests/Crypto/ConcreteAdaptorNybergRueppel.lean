/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.AdaptorSig.Concrete
import CslibFrontier.Crypto.Protocols.NybergRueppelSig.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Coin

/-!
# Checked tests for `AdaptorSig.Concrete` and `NybergRueppelSig.Concrete`

Exercises concrete `Game.IndistinguishableWithin`, `Game.Indistinguishable`, `Game.SuccWithin`,
and parameterized honest-game attacks over `ZMod 7`:

* **`AdaptorSig.Concrete`:** multi-session `2`-query unlinkability under both exact uniform and
  dyadic-biased nonces (`adaptMultiGame_uniform_indistinguishableWithin`,
  `adaptMultiGame_indistinguishableWithin`, `adaptMultiGame_indistinguishable`) and the
  `advantage = 1` joint `(ps, sig)` witness-extraction attack
  (`advantage_jointPreAndAdaptGame_distinguisher`).
* **`NybergRueppelSig.Concrete`:** `2`-query `r`-component message privacy
  (`nrPartRMultiGame_uniform_indistinguishableWithin`, `nrPartRMultiGame_indistinguishableWithin`,
  `nrPartRMultiGame_indistinguishable`) and `s`-component nonce privacy
  (`nrPartSMultiGame_indistinguishableWithin`), exact `advantage = 1` full-signature recovery
  (`advantage_nrFullSigGame_recoverDistinguisher`), exact `1 / 7` single-signature key-guessing
  bound (`nrSingleSigKeyGame_succWithin`), and exact `1` nonce-reuse key recovery
  (`nrNonceReuseKeyGame_extractSK_succ`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteAdaptorNybergRueppel

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.AdaptorSig Cslib.Crypto.Protocols.NybergRueppelSig
open scoped ENNReal NNReal unitInterval

private instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Dyadic weight `2 ^ (-(k + 1))` in `[0, 1]`. -/
private noncomputable def dyadicBiasProb (k : ℕ) : I :=
  ⟨((2 : ℝ) ^ (k + 1))⁻¹,
    inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩

/-- Biased distribution on `ZMod 7` deviating from `PMF.uniformOfFintype (ZMod 7)` toward `0` by
dyadic weight `2 ^ (-(k + 1))`. -/
private noncomputable def dyadicBiasedUniform7 (k : ℕ) : PMF (ZMod 7) :=
  (PMF.coin (dyadicBiasProb k)).bind fun b =>
    if b then PMF.pure 0 else PMF.uniformOfFintype (ZMod 7)

/-- Exact `CloseTo` bound `((2 : ℝ≥0) ^ (k + 1))⁻¹` between `dyadicBiasedUniform7 k` and
`PMF.uniformOfFintype (ZMod 7)`. -/
private theorem closeTo_dyadicBiasedUniform7 (k : ℕ) :
    CloseTo (dyadicBiasedUniform7 k) (PMF.uniformOfFintype (ZMod 7))
      ((((2 : ℝ≥0) ^ (k + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hfalse : PMF.coin (dyadicBiasProb k) false = 1 - ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ := by
    rw [PMF.coin_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, dyadicBiasProb]
    rw [ENNReal.ofReal_sub _ (inv_nonneg.mpr (by positivity)), ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  have hcast : ((((2 : ℝ≥0) ^ (k + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ := by
    push_cast
    rfl
  rw [hcast]
  refine CloseTo.of_one_sub_mul_le fun x => ?_
  rw [dyadicBiasedUniform7, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, hfalse]
  exact le_add_self

private theorem negligible_dyadicBias :
    Negligible (fun k => ((2 : ℝ≥0) ^ (k + 1))⁻¹) :=
  negligible_inv_two_pow_comp_of_le fun k => Nat.le_succ k

/-! ### 1. `AdaptorSig.Concrete` checked instantiations -/

/-- Linear challenge function over `ZMod 7` used in `AdaptorSig` concrete tests. -/
private def testHash7 (_pk R : ZMod 7) (m : ZMod 7) : ZMod 7 := R + m

/-- Concrete `2`-query `ProbOracleComp` distinguisher for `AdaptorSig` multi-session games. -/
private def twoQueryAdaptorAdv :
    ℕ → List Bool → ProbOracleComp (AdaptorQuerySpec (ZMod 7) (ZMod 7) 7) Bool :=
  fun _ _ => do
    let s₁ ← ProbOracleComp.query ((1 : ZMod 7), (2 : ZMod 7))
    let s₂ ← ProbOracleComp.query ((4 : ZMod 7), (5 : ZMod 7))
    pure (decide (s₁.s + s₂.s = 0))

private theorem isQueryBounded_twoQueryAdaptorAdv (n : ℕ) :
    Game.WithinQueries n 2 twoQueryAdaptorAdv := by
  change (twoQueryAdaptorAdv n []).IsQueryBounded 2
  rw [twoQueryAdaptorAdv]
  refine (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Concrete `2`-query uniform and dyadic-biased marginal unlinkability checks for `AdaptorSig`. -/
private theorem check_adaptorSig_multiSession (n : ℕ) :
    Game.advantage
        (adaptMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) testHash7 3
          twoQueryAdaptorAdv n)
        (schnorrMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) testHash7 3
          twoQueryAdaptorAdv n) = 0 ∧
      Game.advantage
        (adaptMultiGame dyadicBiasedUniform7 (1 : ZMod 7) testHash7 3 twoQueryAdaptorAdv n)
        (schnorrMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) testHash7 3
          twoQueryAdaptorAdv n) ≤
        2 * ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
  have h0 := adaptMultiGame_uniform_indistinguishableWithin (q := 7) (1 : ZMod 7) testHash7 3
    (fun _ (_ : Unit) _ => True) n () twoQueryAdaptorAdv trivial
  have hbias := adaptMultiGame_indistinguishableWithin (q := 7)
    dyadicBiasedUniform7 (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) testHash7 3
    (fun k => ((2 : ℝ≥0) ^ (k + 1))⁻¹) (fun _ => 0)
    closeTo_dyadicBiasedUniform7 (fun _ => by simp) n 2 twoQueryAdaptorAdv
    (isQueryBounded_twoQueryAdaptorAdv n)
  exact ⟨le_antisymm h0 zero_le, by simpa only [add_zero, Nat.cast_ofNat] using hbias⟩

/-- Asymptotic instantiation of `adaptMultiGame_indistinguishable` against `twoQueryAdaptorAdv`. -/
private theorem check_adaptorSig_asymptotic :
    Negligible (fun n => Game.advantage
      (adaptMultiGame dyadicBiasedUniform7 (1 : ZMod 7) testHash7 3 twoQueryAdaptorAdv n)
      (schnorrMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) testHash7 3
        twoQueryAdaptorAdv n)) := by
  have hind := adaptMultiGame_indistinguishable (q := 7)
    dyadicBiasedUniform7 (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) testHash7 3
    (fun k => ((2 : ℝ≥0) ^ (k + 1))⁻¹) (fun _ => 0)
    closeTo_dyadicBiasedUniform7 (fun _ => by simp)
    negligible_dyadicBias (negligible_of_le negligible_dyadicBias fun _ => zero_le)
  exact hind twoQueryAdaptorAdv ⟨fun _ => 2, Cslib.PolynomiallyBounded.const 2,
    isQueryBounded_twoQueryAdaptorAdv⟩

/-- Joint `(ps, sig)` observation distinguishes `t₀ = 2` vs `t₁ = 5` with exact advantage `1`. -/
private theorem check_adaptorSig_jointLeakage (n : ℕ) :
    Game.advantage
        (jointPreAndAdaptGame (1 : ZMod 7) testHash7 dyadicBiasedUniform7 3 4 2
          (jointExtractDistinguisher (2 : ZMod 7)) n)
        (jointPreAndAdaptGame (1 : ZMod 7) testHash7 dyadicBiasedUniform7 3 4 5
          (jointExtractDistinguisher (2 : ZMod 7)) n) = 1 :=
  advantage_jointPreAndAdaptGame_distinguisher (1 : ZMod 7) testHash7 dyadicBiasedUniform7 3 4
    (by decide : (2 : ZMod 7) ≠ 5) n

/-! ### 2. `NybergRueppelSig.Concrete` checked instantiations -/

/-- Concrete `2`-query `ProbOracleComp` distinguisher for Nyberg–Rueppel component games. -/
private def twoQueryNRAdv : ℕ → List Bool → ProbOracleComp (NRComponentQuerySpec 7) Bool :=
  fun _ _ => do
    let v₁ ← ProbOracleComp.query ((2 : ZMod 7), (4 : ZMod 7))
    let v₂ ← ProbOracleComp.query ((1 : ZMod 7), (6 : ZMod 7))
    pure (decide (v₁ + v₂ = 0))

private theorem isQueryBounded_twoQueryNRAdv (n : ℕ) :
    Game.WithinQueries n 2 twoQueryNRAdv := by
  change (twoQueryNRAdv n []).IsQueryBounded 2
  rw [twoQueryNRAdv]
  refine (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Concrete `2`-query `r`-component and `s`-component privacy checks over `ZMod 7`. -/
private theorem check_nr_multiQuery (n : ℕ) :
    Game.advantage
        (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) id 3 false
          twoQueryNRAdv n)
        (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) id 3 true
          twoQueryNRAdv n) = 0 ∧
      Game.advantage
        (nrPartRMultiGame dyadicBiasedUniform7 (1 : ZMod 7) id 3 false twoQueryNRAdv n)
        (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) id 3 true
          twoQueryNRAdv n) ≤
        2 * ((2 : ℝ≥0) ^ (n + 1))⁻¹ ∧
      Game.advantage
        (nrPartSMultiGame dyadicBiasedUniform7 (1 : ZMod 7) id 3 false twoQueryNRAdv n)
        (nrPartSMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) id 3 true
          twoQueryNRAdv n) ≤
        2 * ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
  have hr0 := nrPartRMultiGame_uniform_indistinguishableWithin (q := 7) (g := (1 : ZMod 7))
    (by decide) id Function.injective_id 3 (fun _ (_ : Unit) _ => True) n () twoQueryNRAdv
    trivial
  have hrb := nrPartRMultiGame_indistinguishableWithin (q := 7) (g := (1 : ZMod 7))
    (by decide) id Function.injective_id dyadicBiasedUniform7
    (fun _ => PMF.uniformOfFintype (ZMod 7)) 3
    (fun k => ((2 : ℝ≥0) ^ (k + 1))⁻¹) (fun _ => 0)
    closeTo_dyadicBiasedUniform7 (fun _ => by simp) n 2 twoQueryNRAdv
    (isQueryBounded_twoQueryNRAdv n)
  have hsb := nrPartSMultiGame_indistinguishableWithin (q := 7) (1 : ZMod 7) id
    dyadicBiasedUniform7 (fun _ => PMF.uniformOfFintype (ZMod 7))
    (by decide : (3 : ZMod 7) ≠ 0)
    (fun k => ((2 : ℝ≥0) ^ (k + 1))⁻¹) (fun _ => 0)
    closeTo_dyadicBiasedUniform7 (fun _ => by simp) n 2 twoQueryNRAdv
    (isQueryBounded_twoQueryNRAdv n)
  exact ⟨le_antisymm hr0 zero_le, by simpa only [add_zero, Nat.cast_ofNat] using hrb,
    by simpa only [add_zero, Nat.cast_ofNat] using hsb⟩

/-- Asymptotic instantiation of `nrPartRMultiGame_indistinguishable` against `twoQueryNRAdv`. -/
private theorem check_nr_asymptotic :
    Negligible (fun n => Game.advantage
      (nrPartRMultiGame dyadicBiasedUniform7 (1 : ZMod 7) id 3 false twoQueryNRAdv n)
      (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) id 3 true
        twoQueryNRAdv n)) := by
  have hind := nrPartRMultiGame_indistinguishable (q := 7) (g := (1 : ZMod 7))
    (by decide) id Function.injective_id dyadicBiasedUniform7
    (fun _ => PMF.uniformOfFintype (ZMod 7)) 3
    (fun k => ((2 : ℝ≥0) ^ (k + 1))⁻¹) (fun _ => 0)
    closeTo_dyadicBiasedUniform7 (fun _ => by simp)
    negligible_dyadicBias (negligible_of_le negligible_dyadicBias fun _ => zero_le)
  exact hind twoQueryNRAdv ⟨fun _ => 2, Cslib.PolynomiallyBounded.const 2,
    isQueryBounded_twoQueryNRAdv⟩

/-- Sharp contrast checks for Nyberg–Rueppel: full-signature recovery (`1`), single-signature
key-guessing (`1 / 7`), and nonce-reuse key recovery (`1`). -/
private theorem check_nr_attacks (n : ℕ) :
    Game.advantage
        (nrFullSigGame (1 : ZMod 7) id dyadicBiasedUniform7 3 2
          (nrRecoverDistinguisher (1 : ZMod 7) id (3 • (1 : ZMod 7)) 2) n)
        (nrFullSigGame (1 : ZMod 7) id dyadicBiasedUniform7 3 4
          (nrRecoverDistinguisher (1 : ZMod 7) id (3 • (1 : ZMod 7)) 2) n) = 1 ∧
      Game.succProbability
        (nrSingleSigKeyGame (1 : ZMod 7) id (fun _ => PMF.pure (0 : ZMod 7))) ≤
        (7 : ℝ≥0)⁻¹ ∧
      Game.succProbability
        (nrNonceReuseKeyGame (1 : ZMod 7) id (fun _ => PMF.uniformOfFintype (ZMod 7))
          dyadicBiasedUniform7 1 4 nrNonceReuseKeyAttack n) = 1 := by
  have hrec := advantage_nrFullSigGame_recoverDistinguisher (1 : ZMod 7) id
    dyadicBiasedUniform7 3 (by decide : (2 : ZMod 7) ≠ 4) n
  have hguess := nrSingleSigKeyGame_succWithin (q := 7) (1 : ZMod 7) id
    (fun _ (_ : Unit) _ => True) n () (fun _ _ => PMF.pure (0 : ZMod 7)) trivial
  have hreuse := nrNonceReuseKeyGame_extractSK_succ (1 : ZMod 7) id
    (fun _ => PMF.uniformOfFintype (ZMod 7)) dyadicBiasedUniform7
    (by decide : (1 : ZMod 7) ≠ 4) n
  exact ⟨hrec, hguess, hreuse⟩

end CslibFrontierTests.Crypto.ConcreteAdaptorNybergRueppel
