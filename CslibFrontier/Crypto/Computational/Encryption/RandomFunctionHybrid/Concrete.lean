/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RandomFunctionHybrid
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete security of the lazy-vs-fresh random function hybrid

Concrete `Game.IndistinguishableWithin` transfers, query/block-cost bounds, and an exact `2`-query
repeated-input distinguishing attack for `Cslib.Crypto.lazyStep`, `Cslib.Crypto.freshStep`, and
`Cslib.Crypto.blockModeIdealExperiment` from
`CslibFrontier/Crypto/Computational/Encryption/RandomFunctionHybrid.lean`:

* **Concrete bad-flag switching transfer (`idealExperiment` vs `freshStep`):**
  `WithinFreshRepeatProb` bounds the repetition-flag probability under `freshStep` by `δ`, yielding
  `idealExperiment_freshStep_indistinguishableWithin_of_repeatProb` via
  `advantage_idealExperiment_freshStep_le`.
* **Concrete birthday-bound transfer (`PRF.idealExperiment` vs `blockModeIdealExperiment`):**
  `WithinBlockCost ℓ n K` captures `OracleComp.IsCostBounded (blockModeCost ℓ) (A n) K`, yielding
  `blockModeIdeal_simulate_indistinguishableWithin_withinBlockCost` with explicit concrete error
  `(K.choose 2 : ℝ≥0) / 2 ^ n` via `advantage_idealExperiment_simulate_le`, together with a
  fixed-dimension `Game.IndistinguishableWithin` variant for a fixed `n`.
* **Certified `2`-query repeated-input distinguisher (`twoQueryRepeatDistinguisher`):** queries `0`
  twice in `BitString n` (`WithinRFQueries n 2`), triggers the repetition flag deterministically
  under `freshStep` (`toOuterMeasure_repeated_freshStep_twoQueryRepeat = 1`), accepts with
  probability `1` in `PRF.idealExperiment` vs `(2 ^ n)⁻¹` under `freshStep`, achieves exact
  distinguishing advantage `1 - ((2 : ℝ≥0) ^ n)⁻¹` (`advantage_twoQueryRepeatDistinguisher_eq`),
  and refutes every `Game.IndistinguishableWithin` bound strictly below `1 - ((2 : ℝ≥0) ^ n)⁻¹`
  over arbitrary `{Within}` admitting it (`not_ideal_freshStep_indistinguishableWithin_lt`,
  `not_ideal_freshStep_indistinguishableWithin_withinRFQueries`).
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete resource predicates and switching transfers -/

/-- Query-count predicate at parameter `n` for indexed random-function distinguishers on
`BitString n`. -/
def WithinRFQueries (n q : ℕ)
    (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) : Prop :=
  (A n).IsQueryBounded q

/-- Fresh-sampling repetition-flag probability predicate at parameter `n`
(`Pr[repeated = true] ≤ δ`). -/
def WithinFreshRepeatProb (n : ℕ) (δ : ℝ≥0)
    (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) : Prop :=
  ((ProbOracleComp.runWith freshStep (A n) ([], false)).toOuterMeasure
    {x | x.2.repeated = true}).toReal ≤ δ

/-- Block-cost budget `K` at parameter `n` for indexed block-mode adversaries `A k`. -/
def WithinBlockCost (ℓ n K : ℕ) (A : ∀ k, BlockModeAdversary k) : Prop :=
  OracleComp.IsCostBounded (blockModeCost ℓ) (A n) K

/-- Concrete switching bound between `PRF.idealExperiment` and fresh sampling `freshStep` under
`WithinFreshRepeatProb`: `Game.IndistinguishableWithin` holds with error `fun n δ => δ`. -/
theorem idealExperiment_freshStep_indistinguishableWithin_of_repeatProb :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) n =>
        ProbComp.eval (PRF.idealExperiment (A n)))
      (fun A n => (ProbOracleComp.runWith freshStep (A n) ([], false)).map Prod.fst)
      WithinFreshRepeatProb (fun _ δ => δ) := by
  intro n δ A hw
  exact NNReal.coe_le_coe.mp ((advantage_idealExperiment_freshStep_le (A n)).trans hw)

/-- Resource-mapping variant of `idealExperiment_freshStep_indistinguishableWithin_of_repeatProb`
over arbitrary `{Within}` certifying the fresh-sampling bad-flag probability bound `ε n r`. -/
theorem idealExperiment_freshStep_indistinguishableWithin_of_badBound {Resource : Type*}
    {Within : ℕ → Resource → (∀ k, PRF.Adversary (BitString k) (BitString k)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hbad : ∀ n r A, Within n r A → WithinFreshRepeatProb n (ε n r) A) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) n =>
        ProbComp.eval (PRF.idealExperiment (A n)))
      (fun A n => (ProbOracleComp.runWith freshStep (A n) ([], false)).map Prod.fst)
      Within ε :=
  fun n r A hw =>
    idealExperiment_freshStep_indistinguishableWithin_of_repeatProb n (ε n r) A (hbad n r A hw)

/-- **Concrete birthday-bound transfer (`PRF.idealExperiment` vs `blockModeIdealExperiment`):**
when every per-query block program `program n` satisfies the fresh-sampling ideal-law, per-query
flag-growth, and table-growth conditions of `advantage_idealExperiment_simulate_le`, concrete
`Game.IndistinguishableWithin` holds under `WithinBlockCost ℓ` with exact concrete error
`(K.choose 2 : ℝ≥0) / 2 ^ n`. -/
theorem blockModeIdeal_simulate_indistinguishableWithin_withinBlockCost
    (program : ∀ n, BlockModeQuery n →
      ProbOracleComp (fun _ : BitString n => BitString n) (BitString n × List (BitString n)))
    (ℓ : ℕ → ℕ)
    (hprogram : ∀ n q s,
      (ProbOracleComp.runWith freshStep (program n q) s).map (fun x => (x.1, ())) =
        (ProbComp.eval (blockModeIdealOracle (ℓ n) q)).map (·, ()))
    (hbad : ∀ n q (s : FlagState n), ¬s.repeated = true →
      (ProbOracleComp.runWith freshStep (program n q) s).toOuterMeasure {x | x.2.repeated = true} ≤
        ((blockModeBlocks (ℓ n) q * s.1.length + (blockModeBlocks (ℓ n) q).choose 2 : ℕ) : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ n)⁻¹)
    (hlen : ∀ n q (s : FlagState n) a (t : List (BitString n × BitString n)) (f : Bool),
      (a, t, f) ∈ (ProbOracleComp.runWith freshStep (program n q) s).support →
        t.length ≤ s.1.length + blockModeBlocks (ℓ n) q) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, BlockModeAdversary k) n =>
        ProbComp.eval (PRF.idealExperiment (ProbOracleComp.simulate (program n) (A n))))
      (fun A n => ProbComp.eval (blockModeIdealExperiment (ℓ n) (A n)))
      (fun n K A => WithinBlockCost (ℓ n) n K A)
      (fun n K => (K.choose 2 : ℝ≥0) / 2 ^ n) := by
  intro n K A hK
  exact NNReal.coe_le_coe.mp <| by
    simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using
      advantage_idealExperiment_simulate_le (program n) (ℓ n) (hprogram n) (hbad n) (hlen n) hK

/-- Fixed-dimension variant of `blockModeIdeal_simulate_indistinguishableWithin_withinBlockCost` for
a single block size `n` and arbitrary `{Within}` certifying `IsCostBounded (blockModeCost ℓ) · K`.
-/
theorem blockModeIdeal_simulate_indistinguishableWithin_fixed {n : ℕ} {Resource : Type*}
    (program : BlockModeQuery n →
      ProbOracleComp (fun _ : BitString n => BitString n) (BitString n × List (BitString n)))
    (ℓ : ℕ)
    (hprogram : ∀ q s,
      (ProbOracleComp.runWith freshStep (program q) s).map (fun x => (x.1, ())) =
        (ProbComp.eval (blockModeIdealOracle ℓ q)).map (·, ()))
    (hbad : ∀ q (s : FlagState n), ¬s.repeated = true →
      (ProbOracleComp.runWith freshStep (program q) s).toOuterMeasure {x | x.2.repeated = true} ≤
        ((blockModeBlocks ℓ q * s.1.length + (blockModeBlocks ℓ q).choose 2 : ℕ) : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ n)⁻¹)
    (hlen : ∀ q (s : FlagState n) a (t : List (BitString n × BitString n)) (f : Bool),
      (a, t, f) ∈ (ProbOracleComp.runWith freshStep (program q) s).support →
        t.length ≤ s.1.length + blockModeBlocks ℓ q)
    {Within : ℕ → Resource → BlockModeAdversary n → Prop} (budget : ℕ → Resource → ℕ)
    (hcost : ∀ sec r A,
      Within sec r A → OracleComp.IsCostBounded (blockModeCost ℓ) A (budget sec r)) :
    Game.IndistinguishableWithin
      (fun (A : BlockModeAdversary n) _ =>
        ProbComp.eval (PRF.idealExperiment (ProbOracleComp.simulate program A)))
      (fun A _ => ProbComp.eval (blockModeIdealExperiment ℓ A))
      Within (fun sec r => ((budget sec r).choose 2 : ℝ≥0) / 2 ^ n) := by
  intro sec r A hw
  exact NNReal.coe_le_coe.mp <| by
    simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using
      advantage_idealExperiment_simulate_le program ℓ hprogram hbad hlen (hcost sec r A hw)

/-! ### Certified `2`-query repeated-input distinguisher (`1 - 2⁻ⁿ` separation) -/

/-- Explicit `2`-query random-function distinguisher querying `(0 : BitString n)` twice and
checking whether the two replies coincide. -/
def twoQueryRepeatDistinguisher (n : ℕ) : PRF.Adversary (BitString n) (BitString n) :=
  show ProbOracleComp (fun _ : BitString n => BitString n) Bool from do
    let y₁ ← ProbOracleComp.query (0 : BitString n)
    let y₂ ← ProbOracleComp.query (0 : BitString n)
    return decide (y₁ = y₂)

/-- `twoQueryRepeatDistinguisher n` makes at most `2` oracle queries (`WithinRFQueries n 2`). -/
theorem withinRFQueries_twoQueryRepeatDistinguisher (n : ℕ) :
    WithinRFQueries n 2 twoQueryRepeatDistinguisher :=
  OracleComp.IsCostBounded.bind
    (ProbOracleComp.IsQueryBounded.query (spec := fun _ : BitString n => BitString n)
      (0 : BitString n))
    fun _ =>
      OracleComp.IsCostBounded.bind
        (ProbOracleComp.IsQueryBounded.query (spec := fun _ : BitString n => BitString n)
          (0 : BitString n))
        fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Under `PRF.idealExperiment`, `twoQueryRepeatDistinguisher n` always outputs `true`. -/
theorem eval_idealExperiment_twoQueryRepeatDistinguisher (n : ℕ) :
    ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher n)) = PMF.pure true := by
  rw [PRF.eval_idealExperiment, ← PMF.bind_const
    (PMF.uniformOfFintype (BitString n → BitString n)) (PMF.pure true)]
  refine PMF.bind_congr_on_support _ _ _ fun f _ => ?_
  simp [twoQueryRepeatDistinguisher, OracleComp.interpret_bind]

/-- Under fresh sampling `freshStep`, `twoQueryRepeatDistinguisher n` sets the repetition flag on
every execution (`toOuterMeasure {repeated = true} = 1`). -/
theorem toOuterMeasure_repeated_freshStep_twoQueryRepeat (n : ℕ) :
    (ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n) ([], false)).toOuterMeasure
        {x | x.2.repeated = true} = 1 := by
  have hmap :
      ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n) ([], false)).map
        (fun x => x.2.repeated)) = PMF.pure true := by
    simp only [twoQueryRepeatDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, freshStep, FlagState.repeated,
      PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, List.lookup, beq_self_eq_true,
      Option.isSome_none, Bool.or_false, Option.isSome_some, Bool.or_true, PMF.bind_const]
  have hset : {x : Bool × FlagState n | x.2.repeated = true} =
      (fun x : Bool × FlagState n => x.2.repeated) ⁻¹' {true} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_pure_apply]
  simp

/-- Under fresh sampling `freshStep`, `twoQueryRepeatDistinguisher n` outputs `true` with exact
probability `(2 ^ n)⁻¹`. -/
theorem eval_freshStep_twoQueryRepeatDistinguisher_true (n : ℕ) :
    ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n)
      ([], false)).map Prod.fst) true = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have hdist :
      ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n) ([], false)).map
        Prod.fst) =
      (PMF.uniformOfFintype (BitString n)).bind fun y₁ =>
        (PMF.uniformOfFintype (BitString n)).map fun y₂ => decide (y₁ = y₂) := by
    simp only [twoQueryRepeatDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, freshStep, PMF.map_bind,
      PMF.pure_map, PMF.bind_map, Function.comp_def]
    rfl
  rw [hdist, PMF.bind_apply]
  have hinner (y₁ : BitString n) :
      ((PMF.uniformOfFintype (BitString n)).map fun y₂ => decide (y₁ = y₂)) true =
        ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single y₁]
    · simp [PMF.uniformOfFintype_apply]
    · intro y₂ hy₂
      have hne : decide (y₁ = y₂) = false := decide_eq_false hy₂.symm
      simp [hne]
  simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- `twoQueryRepeatDistinguisher n` achieves exact distinguishing advantage
`1 - ((2 : ℝ≥0) ^ n)⁻¹` between `PRF.idealExperiment` and `freshStep`. -/
theorem advantage_twoQueryRepeatDistinguisher_eq (n : ℕ) :
    Game.advantage (ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher n)))
        ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher n)
          ([], false)).map Prod.fst) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  apply NNReal.eq
  rw [Game.coe_advantage, eval_idealExperiment_twoQueryRepeatDistinguisher]
  have hideal : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
    simp [Game.succProbability]
  have hfresh : (Game.succProbability ((ProbOracleComp.runWith freshStep
      (twoQueryRepeatDistinguisher n) ([], false)).map Prod.fst) : ℝ) = ((2 : ℝ) ^ n)⁻¹ := by
    simp only [Game.succProbability, eval_freshStep_twoQueryRepeatDistinguisher_true,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat, NNReal.coe_inv,
      NNReal.coe_pow, NNReal.coe_ofNat]
  rw [hideal, hfresh]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact inv_le_one_of_one_le₀ this
  rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by simpa using hinv_le)), NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, abs_of_nonneg (sub_nonneg.mpr hinv_le)]

/-- `twoQueryRepeatDistinguisher` refutes every concrete `Game.IndistinguishableWithin` bound
strictly below `1 - ((2 : ℝ≥0) ^ n)⁻¹` between `PRF.idealExperiment` and `freshStep` over
arbitrary `{Within}` admitting it. -/
theorem not_ideal_freshStep_indistinguishableWithin_lt {Resource : Type*}
    {Within : ℕ → Resource → (∀ k, PRF.Adversary (BitString k) (BitString k)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r twoQueryRepeatDistinguisher) (hε : ε n r < 1 - ((2 : ℝ≥0) ^ n)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) k =>
        ProbComp.eval (PRF.idealExperiment (A k)))
      (fun A k => (ProbOracleComp.runWith freshStep (A k) ([], false)).map Prod.fst)
      Within ε := by
  intro hsec
  have hadv := advantage_twoQueryRepeatDistinguisher_eq n
  exact absurd (hadv.symm.le.trans (hsec n r twoQueryRepeatDistinguisher hw)) (not_le_of_gt hε)

/-- Under query count `q = 2` alone (`WithinRFQueries`), `PRF.idealExperiment` and `freshStep`
cannot satisfy any `Game.IndistinguishableWithin` bound strictly below `1 - ((2 : ℝ≥0) ^ n)⁻¹`.
-/
theorem not_ideal_freshStep_indistinguishableWithin_withinRFQueries
    {ε : ℕ → ℕ → ℝ≥0} (n : ℕ) (hε : ε n 2 < 1 - ((2 : ℝ≥0) ^ n)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) k =>
        ProbComp.eval (PRF.idealExperiment (A k)))
      (fun A k => (ProbOracleComp.runWith freshStep (A k) ([], false)).map Prod.fst)
      WithinRFQueries ε :=
  not_ideal_freshStep_indistinguishableWithin_lt n 2
    (withinRFQueries_twoQueryRepeatDistinguisher n) hε

end Cslib.Crypto
