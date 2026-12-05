/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.AdaptorSig.Concrete
public import CslibFrontier.Crypto.Protocols.NybergRueppelSig.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind

/-!
# Checked tests for `AdaptorSig.Concrete` and `NybergRueppelSig.Concrete`

Exercises concrete `Game.IndistinguishableWithin`, `Game.Indistinguishable`, `Game.SuccWithin`,
parameterized honest-game attacks, and conditional extraction reductions over `ZMod 7`:

* **`AdaptorSig.Concrete`:** multi-session `2`-query unlinkability under both exact uniform and
  dyadic-biased nonces (`adaptMultiGame_uniform_indistinguishableWithin`,
  `adaptMultiGame_indistinguishableWithin`, `adaptMultiGame_indistinguishable`), the `advantage = 1`
  joint `(ps, sig)` witness-extraction attack (`advantage_jointPreAndAdaptGame_distinguisher`), and
  witness-recovery / cross-chain atomic-swap `SuccWithin` transfers with non-`False` premises.
* **`NybergRueppelSig.Concrete`:** `2`-query `r`-component message privacy
  (`nrPartRMultiGame_indistinguishableWithin`, `nrPartRMultiGame_indistinguishable`) and
  `s`-component nonce privacy (`nrPartSMultiGame_indistinguishableWithin`), exact `advantage = 1`
  full-signature recovery (`advantage_nrFullSigGame_recoverDistinguisher`), exact `1 / 7`
  single-signature key-guessing bound (`nrSingleSigKeyGame_succWithin`), exact `1` nonce-reuse key
  recovery (`nrNonceReuseKeyGame_extractSK_succ`), and two-fork key extraction with non-`False`
  premises.
* **Excluded deterministic modules:** `CslibFrontier.Crypto.Protocols.ThresholdRSA` and
  `CslibFrontier.Crypto.Protocols.LinkableRingSig` contain purely deterministic algebraic
  definitions with no `PMF` or game model and are intentionally not given `Concrete` wrappers.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.ConcreteThresholdAdaptorRingNR

open Cslib Cslib.Crypto Cslib.Probability Cslib.Interactive
open Cslib.Crypto.Protocols.AdaptorSig Cslib.Crypto.Protocols.NybergRueppelSig
open scoped ENNReal NNReal

private instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Explicit coin outputting `true` with dyadic probability `2 ^ (-(k + 1))`. -/
noncomputable def dyadicBiasCoin (k : ℕ) : PMF Bool :=
  ⟨fun b => if b then ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ else 1 - ((2 : ℝ≥0∞) ^ (k + 1))⁻¹, by
    have hle : ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have hsum : (∑ b : Bool,
        if b then ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ else 1 - ((2 : ℝ≥0∞) ^ (k + 1))⁻¹) = 1 := by
      simp [add_tsub_cancel_of_le hle]
    convert hasSum_fintype
      (fun b : Bool => if b then ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ else 1 - ((2 : ℝ≥0∞) ^ (k + 1))⁻¹)
    exact hsum.symm⟩

/-- Biased distribution on `ZMod 7` deviating from `PMF.uniformOfFintype (ZMod 7)` toward `0` by
dyadic weight `2 ^ (-(k + 1))`. -/
noncomputable def dyadicBiasedUniform7 (k : ℕ) : PMF (ZMod 7) :=
  (dyadicBiasCoin k).bind fun b =>
    if b then PMF.pure 0 else PMF.uniformOfFintype (ZMod 7)

/-- Exact `CloseTo` bound `((2 : ℝ≥0) ^ (k + 1))⁻¹` between `dyadicBiasedUniform7 k` and
`PMF.uniformOfFintype (ZMod 7)`. -/
theorem closeTo_dyadicBiasedUniform7 (k : ℕ) :
    CloseTo (dyadicBiasedUniform7 k) (PMF.uniformOfFintype (ZMod 7))
      ((((2 : ℝ≥0) ^ (k + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hcast : ((((2 : ℝ≥0) ^ (k + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ := by
    push_cast
    rfl
  rw [hcast]
  refine CloseTo.of_one_sub_mul_le fun x => ?_
  rw [dyadicBiasedUniform7, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hfalse : dyadicBiasCoin k false = 1 - ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ := rfl
  simp only [↓reduceIte, Bool.false_eq_true, hfalse]
  exact le_add_self

private theorem negligible_dyadicBias :
    Negligible (fun k => ((2 : ℝ≥0) ^ (k + 1))⁻¹) :=
  negligible_inv_two_pow_comp_of_le fun k => Nat.le_succ k

/-! ### 1. `AdaptorSig.Concrete` checked instantiations -/

/-- Linear challenge function over `ZMod 7` used in `AdaptorSig` concrete tests. -/
def testHash7 (_pk R : ZMod 7) (m : ZMod 7) : ZMod 7 := R + m

/-- Concrete `2`-query `ProbOracleComp` distinguisher for `AdaptorSig` multi-session games. -/
def twoQueryAdaptorAdv :
    ℕ → List Bool → ProbOracleComp (AdaptorQuerySpec (ZMod 7) (ZMod 7) 7) Bool :=
  fun _ _ => do
    let s₁ ← ProbOracleComp.query ((1 : ZMod 7), (2 : ZMod 7))
    let s₂ ← ProbOracleComp.query ((4 : ZMod 7), (5 : ZMod 7))
    pure (decide (s₁.s + s₂.s = 0))

theorem isQueryBounded_twoQueryAdaptorAdv (n : ℕ) :
    Game.WithinQueries n 2 twoQueryAdaptorAdv := by
  change (twoQueryAdaptorAdv n []).IsQueryBounded 2
  rw [twoQueryAdaptorAdv]
  refine (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Concrete `2`-query uniform and dyadic-biased marginal unlinkability checks for `AdaptorSig`. -/
theorem check_adaptorSig_multiSession (n : ℕ) :
    Game.advantage
        (adaptMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) testHash7 3
          twoQueryAdaptorAdv n)
        (schnorrMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) testHash7 3
          twoQueryAdaptorAdv n) = 0 ∧
      Game.advantage
        (adaptMultiGame dyadicBiasedUniform7 (1 : ZMod 7) testHash7 3 twoQueryAdaptorAdv n)
        (schnorrMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) testHash7 3
          twoQueryAdaptorAdv n) ≤
        2 * (((2 : ℝ≥0) ^ (n + 1))⁻¹ + 0) := by
  have h0 := adaptMultiGame_uniform_indistinguishableWithin (q := 7) (1 : ZMod 7) testHash7 3
    n 2 twoQueryAdaptorAdv (isQueryBounded_twoQueryAdaptorAdv n)
  have hbias := adaptMultiGame_indistinguishableWithin (q := 7)
    dyadicBiasedUniform7 (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) testHash7 3
    (fun k => ((2 : ℝ≥0) ^ (k + 1))⁻¹) (fun _ => 0)
    closeTo_dyadicBiasedUniform7 (fun _ => by simp) n 2 twoQueryAdaptorAdv
    (isQueryBounded_twoQueryAdaptorAdv n)
  exact ⟨le_antisymm h0 zero_le, hbias⟩

/-- Asymptotic instantiation of `adaptMultiGame_indistinguishable` against `twoQueryAdaptorAdv`. -/
theorem check_adaptorSig_asymptotic :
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
theorem check_adaptorSig_jointLeakage (n : ℕ) :
    Game.advantage
        (jointPreAndAdaptGame (1 : ZMod 7) testHash7 dyadicBiasedUniform7 3 4 2
          (jointExtractDistinguisher (2 : ZMod 7)) n)
        (jointPreAndAdaptGame (1 : ZMod 7) testHash7 dyadicBiasedUniform7 3 4 5
          (jointExtractDistinguisher (2 : ZMod 7)) n) = 1 :=
  advantage_jointPreAndAdaptGame_distinguisher (1 : ZMod 7) testHash7 dyadicBiasedUniform7 3 4
    (by decide : (2 : ZMod 7) ≠ 5) n

/-- Non-vacuous `SuccWithin` transfers for `adaptComplete_succWithin_of_reduction_le` and
`atomicSwap_succWithin_of_reduction_le` over `ZMod 7` with concrete valid pre-signatures. -/
theorem check_adaptorSig_reductions :
    Game.SuccWithin
        (adaptCompleteGame (q := fun _ => 7) (G := fun _ => ZMod 7) (M := fun _ => ZMod 7)
          (fun _ => 1) (fun _ => 3 • (1 : ZMod 7)) (fun _ => testHash7) (fun _ => 4)
          (fun _ => 2) (fun _ => preSign (1 : ZMod 7) testHash7 3 4 ((2 : ZMod 7) • 1) 6))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1) ∧
      Game.SuccWithin
        (adaptCompleteGame (q := fun _ => 7) (G := fun _ => ZMod 7) (M := fun _ => ZMod 7)
          (fun _ => 2) (fun _ => 5 • (2 : ZMod 7)) (fun _ => testHash7) (fun _ => 1)
          (fun _ => 2) (fun _ => preSign (2 : ZMod 7) testHash7 5 1 ((2 : ZMod 7) • 2) 4))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1) := by
  have h1 : Game.SuccWithin
      (adaptCompleteGame (q := fun _ => 7) (G := fun _ => ZMod 7) (M := fun _ => ZMod 7)
        (fun _ => 1) (fun _ => 3 • (1 : ZMod 7)) (fun _ => testHash7) (fun _ => 4)
        (fun _ => 2) (fun _ => preSign (1 : ZMod 7) testHash7 3 4 ((2 : ZMod 7) • 1) 6))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 1) :=
    adaptComplete_succWithin_of_reduction_le
      (g := fun _ => (1 : ZMod 7)) (fun _ => by decide)
      (fun _ => testHash7) (fun _ => 4) (fun _ => 2)
      (fun _ => preVerify_preSign (1 : ZMod 7) testHash7 3 4 ((2 : ZMod 7) • 1) 6)
      (SourceWithin := fun _ (_ : Unit) _ => True) (ε := fun _ _ => 1)
      (fun n _ adv _ => Game.succProbability_le_one _)
      (fun _ r => r) (fun _ _ _ _ => trivial)
  have h2 : Game.SuccWithin
      (adaptCompleteGame (q := fun _ => 7) (G := fun _ => ZMod 7) (M := fun _ => ZMod 7)
        (fun _ => 2) (fun _ => 5 • (2 : ZMod 7)) (fun _ => testHash7) (fun _ => 1)
        (fun _ => 2) (fun _ => preSign (2 : ZMod 7) testHash7 5 1 ((2 : ZMod 7) • 2) 4))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 1) :=
    atomicSwap_succWithin_of_reduction_le
      (g₁ := fun _ => (1 : ZMod 7)) (g₂ := fun _ => (2 : ZMod 7)) (fun _ => by decide)
      (fun _ => 3 • (1 : ZMod 7)) (fun _ => 5 • (2 : ZMod 7))
      (fun _ => testHash7) (fun _ => testHash7)
      (fun _ => 4) (fun _ => 1) (fun _ => 2)
      (fun _ => preVerify_preSign (1 : ZMod 7) testHash7 3 4 ((2 : ZMod 7) • 1) 6)
      (fun _ => preVerify_preSign (2 : ZMod 7) testHash7 5 1 ((2 : ZMod 7) • 2) 4)
      h1 (fun _ r => r) (fun _ _ _ _ => trivial)
  exact ⟨h1, h2⟩

/-! ### 2. `NybergRueppelSig.Concrete` checked instantiations -/

/-- Concrete `2`-query `ProbOracleComp` distinguisher for Nyberg–Rueppel component games. -/
def twoQueryNRAdv : ℕ → List Bool → ProbOracleComp (NRComponentQuerySpec 7) Bool :=
  fun _ _ => do
    let v₁ ← ProbOracleComp.query ((2 : ZMod 7), (4 : ZMod 7))
    let v₂ ← ProbOracleComp.query ((1 : ZMod 7), (6 : ZMod 7))
    pure (decide (v₁ + v₂ = 0))

theorem isQueryBounded_twoQueryNRAdv (n : ℕ) :
    Game.WithinQueries n 2 twoQueryNRAdv := by
  change (twoQueryNRAdv n []).IsQueryBounded 2
  rw [twoQueryNRAdv]
  refine (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Concrete `2`-query `r`-component and `s`-component privacy checks over `ZMod 7`. -/
theorem check_nr_multiQuery (n : ℕ) :
    Game.advantage
        (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) id 3 false
          twoQueryNRAdv n)
        (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) id 3 true
          twoQueryNRAdv n) = 0 ∧
      Game.advantage
        (nrPartRMultiGame dyadicBiasedUniform7 (1 : ZMod 7) id 3 false twoQueryNRAdv n)
        (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) id 3 true
          twoQueryNRAdv n) ≤
        2 * (((2 : ℝ≥0) ^ (n + 1))⁻¹ + 0) ∧
      Game.advantage
        (nrPartSMultiGame dyadicBiasedUniform7 (1 : ZMod 7) id 3 false twoQueryNRAdv n)
        (nrPartSMultiGame (fun _ => PMF.uniformOfFintype (ZMod 7)) (1 : ZMod 7) id 3 true
          twoQueryNRAdv n) ≤
        2 * (((2 : ℝ≥0) ^ (n + 1))⁻¹ + 0) := by
  have hr0 := nrPartRMultiGame_uniform_indistinguishableWithin (q := 7) (g := (1 : ZMod 7))
    (by decide) id Function.injective_id 3 n 2 twoQueryNRAdv (isQueryBounded_twoQueryNRAdv n)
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
  exact ⟨le_antisymm hr0 zero_le, hrb, hsb⟩

/-- Sharp contrast checks for Nyberg–Rueppel: full-signature recovery (`1`), single-signature
key-guessing (`1 / 7`), nonce-reuse key recovery (`1`), and two-fork key extraction. -/
theorem check_nr_attacks_and_fork (n : ℕ) :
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
          dyadicBiasedUniform7 1 4 nrNonceReuseKeyAttack n) = 1 ∧
      Game.SuccWithin
        (nrForkGame (q := fun _ => 7) (G := fun _ => ZMod 7) (fun _ => 1) (fun _ => 3))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1) := by
  have hrec := advantage_nrFullSigGame_recoverDistinguisher (1 : ZMod 7) id
    dyadicBiasedUniform7 3 (by decide : (2 : ZMod 7) ≠ 4) n
  have hguess := nrSingleSigKeyGame_succWithin (q := 7) (1 : ZMod 7) id n ()
    (fun _ _ => PMF.pure (0 : ZMod 7)) trivial
  have hreuse := nrNonceReuseKeyGame_extractSK_succ (1 : ZMod 7) id
    (fun _ => PMF.uniformOfFintype (ZMod 7)) dyadicBiasedUniform7
    (by decide : (1 : ZMod 7) ≠ 4) n
  have hfork : Game.SuccWithin
      (nrForkGame (q := fun _ => 7) (G := fun _ => ZMod 7) (fun _ => 1) (fun _ => 3))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 1) :=
    nrFork_succWithin_of_reduction_le
      (g := fun _ => (1 : ZMod 7)) (fun _ => by decide) (fun _ => 3)
      (SourceWithin := fun _ (_ : Unit) _ => True) (ε := fun _ _ => 1)
      (fun n _ adv _ => Game.succProbability_le_one _)
      (fun _ r => r) (fun _ _ _ _ => trivial)
  exact ⟨hrec, hguess, hreuse, hfork⟩

end CslibFrontierTests.Crypto.ConcreteThresholdAdaptorRingNR
