/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import Cslib.Crypto.Primitives.PRG.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Crypto.Computational.FuzzyExtractor.Basic
import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomGenerator.ModReduction
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.PRG.ModReduction
import CslibFrontier.Crypto.Primitives.PRG.ModReductionConcrete
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.Computational.FuzzyExtractorTest

set_option linter.privateModule false

/-!
# Non-vacuity witnesses for PRG, condEP-PRG, fuzzy-extractor, and `ModReduction` assumptions

Ordinary `module` test suite supplying positive and negative non-vacuity checks for:

1. **`PRG.Generator.Secure`** (`Cslib.Crypto.Primitives.PRG.Defs`):
   * Positive check: `idBoolPRG : PRG.Generator Bool Bool` satisfies `Secure Admissible 0` for every
     admissible predicate `Admissible`.
   * Negative check: the expanding constant generator `constFalsePRG : PRG.Generator Unit Bool`
     satisfies `IsExpanding` yet has advantage `1 / 2` against `fun b => PMF.pure (!b)`, refuting
     `Secure Admissible ε` whenever `Admissible` admits that test and `ε < 1 / 2`.
2. **`CondEPPRG`** (`OneWay/CondEPPRG.lean`):
   * `zeroPadLog2 z := List.replicate (Nat.log 2 z.length) false ++ z` is deterministic polytime
     and satisfies the exact stretch length `n + 1 * Nat.log 2 n`, yet fails `CondEPPRG zeroPadLog2
     (fun _ => 1 / 4) 1 α` for every `α : ℕ` because its leading bit is `false` for all `n ≥ 2`.
3. **`FuzzyExtractor.ComputationallySecureFor` and `FuzzyExtractor.ComputationallySecure`**
   (`FuzzyExtractor/Basic.lean`):
   * Positive checks: `uniformKeyExtractor : FuzzyExtractor Bool Bool Unit` achieves `0` advantage
     against arbitrary distinguisher families and every source in `Set.univ`.
   * Negative checks: reuses `revealingFuzzyExtractor`, `eqBitDistinguisher`, and
     `securityAdvantage_revealingFuzzyExtractor` from
     `CslibFrontierTests.Crypto.Computational.FuzzyExtractorTest` to refute both
     `ComputationallySecureFor` (for `ε < 1 / 2`) and `ComputationallySecure`.
4. **Pseudorandom residues (`ModReduction`, absorbed from `PseudorandomResidues`)**:
   * Exercises `CslibFrontier.Crypto.Computational.PseudorandomGenerator.ModReduction` and
     `CslibFrontier.Crypto.Primitives.PRG.ModReduction`: hypothesis-necessity counterexamples for
     Boneh–Shoup Example 3.3 (`modWord 3` on `BitString.uniformList 2` and `PMF.pure []`), plus
     finite `PRG.Generator.modNat 3` evaluation and `2 / 3` distinguishing advantage on the
     constant-zero generator.
5. **Concrete modular PRG transfers and bias separations (`ModReductionConcrete`)**:
   * Exercises all public `ModReductionConcrete` transfers under `module` `import` with
     deterministic-budget predicates (`WithinDetBudget`), including the exact `(N % m) / N` B1
     power-of-two regime (`N n = 2 ^ (n + 1), m n = 2 ^ n`) and `not_of_lt` bias separations.
-/

namespace CslibFrontierTests.Crypto.PRGAndFuzzyExtractorNonvacuity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PRG Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Computational.FuzzyExtractorTest
open scoped NNReal ENNReal

/-! ### 1. `Cslib.Crypto.PRG.Generator.Secure` -/

/-- The identity generator on `Bool` (positive witness for `PRG.Generator.Secure`). -/
private def idBoolPRG : PRG.Generator Bool Bool :=
  ⟨id⟩

/-- Constant-false expanding generator `Unit → Bool` (negative witness for `Secure`). -/
private def constFalsePRG : PRG.Generator Unit Bool :=
  ⟨fun _ => false⟩

/-- `constFalsePRG` strictly expands its seed space (`1 < 2`). -/
theorem isExpanding_constFalsePRG : constFalsePRG.IsExpanding := by
  unfold PRG.Generator.IsExpanding
  decide

/-- The identity generator `idBoolPRG` has `0` advantage against every test and therefore satisfies
`PRG.Generator.Secure Admissible 0` for every `Admissible`. -/
theorem prgGeneratorSecure_idBool (Admissible : PRG.Adversary Bool → Prop) :
    idBoolPRG.Secure Admissible 0 := by
  intro adv _
  have hout : idBoolPRG.outputDist = Probability.PMF.uniformOfFintype Bool := by
    simp only [PRG.Generator.outputDist, idBoolPRG, PRG.Generator.coe_mk, PMF.map_id]
  simp only [PRG.Generator.advantage, PRG.Generator.realExperiment, hout,
    PRG.Generator.idealExperiment, sub_self, abs_zero, NNReal.coe_zero, le_refl]

/-- The test `fun b => PMF.pure (!b)` achieves advantage `1 / 2` against `constFalsePRG`. -/
theorem advantage_constFalsePRG_not :
    constFalsePRG.advantage (fun b => PMF.pure (!b)) = 1 / 2 := by
  have hreal : (constFalsePRG.realExperiment (fun b => PMF.pure (!b)) true).toReal = 1 := by
    simp [PRG.Generator.realExperiment, PRG.Generator.outputDist, constFalsePRG]
  have hideal : (PRG.Generator.idealExperiment (fun b => PMF.pure (!b)) true).toReal = 1 / 2 := by
    have hp : (PRG.Generator.idealExperiment (fun b => PMF.pure (!b)) true) = (2 : ENNReal)⁻¹ := by
      simp [PRG.Generator.idealExperiment]
    rw [hp, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [PRG.Generator.advantage, hreal, hideal]
  norm_num

/-- For every distinguisher class admitting `fun b => PMF.pure (!b)` and every `ε < 1 / 2`, the
expanding generator `constFalsePRG` fails `PRG.Generator.Secure Admissible ε`. -/
theorem not_prgGeneratorSecure_constFalse (Admissible : PRG.Adversary Bool → Prop)
    (hadm : Admissible (fun b => PMF.pure (!b))) {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    ¬ constFalsePRG.Secure Admissible ε := by
  intro hsec
  have hle := hsec _ hadm
  rw [advantage_constFalsePRG_not] at hle
  linarith

/-! ### 2. `CondEPPRG` -/

/-- Candidate `(·, 1)`-stretching map that prepends `⌊log₂ |z|⌋` zero bits to `z`. -/
private def zeroPadLog2 (z : List Bool) : List Bool :=
  List.replicate (Nat.log 2 z.length) false ++ z

theorem computableInPolyTime_zeroPadLog2 :
    ComputableInPolyTime zeroPadLog2 encBits encBits := by
  have hz : ComputableInPolyTime (fun z : List Bool => z) encBits encBits := by fun_prop
  have hpad : ComputableInPolyTime (fun z : List Bool => List.replicate (Nat.log 2 z.length) false)
      encBits encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.unary_log_two.comp hz.length_bits_comp)
  exact ComputableInPolyTime.bitsAppend hpad hz

theorem length_zeroPadLog2 (z : List Bool) :
    (zeroPadLog2 z).length = z.length + 1 * Nat.log 2 z.length := by
  simp only [zeroPadLog2, List.length_append, List.length_replicate, one_mul, Nat.add_comm]

/-- `zeroPadLog2` satisfies both the polytime and exact `n + ⌊log₂ n⌋` length conditions of
`CondEPPRG`, yet fails `CondEPPRG zeroPadLog2 (fun _ => 1 / 4) 1 α` for every entropy-loss
parameter `α`. -/
theorem not_condEPPRG_zeroPadLog2 (α : ℕ) :
    ¬ CondEPPRG zeroPadLog2 (fun _ => (1 : ℝ) / 4) 1 α := by
  apply not_condEPPRG_of_head_false
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  refine ⟨fun z hz => ?_, by norm_num⟩
  have hlog : 1 ≤ Nat.log 2 z.length := by
    rw [hz]
    exact (show 1 ≤ Nat.log 2 2 by decide).trans (Nat.log_mono_right hn)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hlog
  simp only [zeroPadLog2, hk, List.replicate_succ, List.cons_append, List.headD_cons]

/-! ### 3. `FuzzyExtractor.ComputationallySecureFor` and `ComputationallySecure` -/

/-- Trivial source-ignoring fuzzy extractor that outputs a uniformly random `Bool` key directly,
establishing positive satisfiability of both `ComputationallySecureFor` and
`ComputationallySecure` for any source family and distinguisher class. -/
private noncomputable def uniformKeyExtractor : FuzzyExtractor Bool Bool Unit where
  gen _ := (·, ()) <$> ProbComp.uniform Bool
  rep _ _ := pure false

private theorem realDistribution_eq_ideal_uniformKeyExtractor (W : PMF Bool) :
    uniformKeyExtractor.realDistribution W = uniformKeyExtractor.idealDistribution W := by
  simp only [FuzzyExtractor.realDistribution, FuzzyExtractor.idealDistribution,
    uniformKeyExtractor, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map, Function.comp_def,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]

/-- `uniformKeyExtractor` achieves `ComputationallySecureFor` with `0` error over `Set.univ`
against any distinguisher class `Admissible`. -/
theorem computationallySecureFor_uniformKeyExtractor
    (Admissible : (Bool → Unit → Experiment) → Prop) :
    uniformKeyExtractor.ComputationallySecureFor Set.univ Admissible 0 :=
  FuzzyExtractor.computationallySecureFor_zero_of_realDistribution_eq
    (fun W _ => realDistribution_eq_ideal_uniformKeyExtractor W) Admissible

/-- `uniformKeyExtractor` achieves asymptotic `ComputationallySecure` over `Set.univ` against any
distinguisher-family class `Admissible`. -/
theorem computationallySecure_uniformKeyExtractor
    (Admissible : ((κ : ℕ) → Bool → Unit → Experiment) → Prop) :
    FuzzyExtractor.ComputationallySecure (fun _ => uniformKeyExtractor) Set.univ Admissible := by
  intro source _ D _
  have heq (κ : ℕ) :
      uniformKeyExtractor.securityAdvantage (source κ) (D κ) = 0 :=
    FuzzyExtractor.securityAdvantage_eq_zero_of_realDistribution_eq
      (realDistribution_eq_ideal_uniformKeyExtractor (source κ)) (D κ)
  simpa only [FuzzyExtractor.securityAdvantage, heq] using negligible_zero

/-- Reuses `revealingFuzzyExtractor` and `securityAdvantage_revealingFuzzyExtractor` from
`FuzzyExtractorTest` to refute `FuzzyExtractor.ComputationallySecureFor` whenever
`Admissible` admits `eqBitDistinguisher` and `ε < 1 / 2`. -/
theorem not_computationallySecureFor_revealingFuzzyExtractor
    (Admissible : (Bool → Bool → Experiment) → Prop)
    (hadm : Admissible eqBitDistinguisher) {ε : ℝ≥0} (hε : ε < (1 : ℝ≥0) / 2) :
    ¬ revealingFuzzyExtractor.ComputationallySecureFor {PMF.uniformOfFintype Bool}
        Admissible ε := by
  intro hsec
  have hle := hsec (PMF.uniformOfFintype Bool) rfl eqBitDistinguisher hadm
  rw [securityAdvantage_revealingFuzzyExtractor] at hle
  exact (not_le_of_gt hε) hle

/-- Refutes asymptotic `FuzzyExtractor.ComputationallySecure` for `revealingFuzzyExtractor` against
any class `Admissible` admitting the constant `eqBitDistinguisher` family. -/
theorem not_computationallySecure_revealingFuzzyExtractor
    (Admissible : ((κ : ℕ) → Bool → Bool → Experiment) → Prop)
    (hadm : Admissible (fun _ => eqBitDistinguisher)) :
    ¬ FuzzyExtractor.ComputationallySecure
        (fun _ => revealingFuzzyExtractor) {fun _ => PMF.uniformOfFintype Bool} Admissible := by
  intro hsec
  have hneg := hsec _ rfl (fun _ => eqBitDistinguisher) hadm
  simp only [securityAdvantage_revealingFuzzyExtractor] at hneg
  exact not_negligible_const (by norm_num) hneg

/-! ### 4. Pseudorandom-residue hypothesis-necessity counterexamples (`modWord 3`, `modNat 3`) -/

private theorem toReal_uniformList_two_map_modWord_three_zero :
    (((BitString.uniformList 2).map (modWord 3)) (encNat 0)).toReal = 1 / 2 := by
  rw [uniformList_map_modWord, ProbComp.eval_sampleModNat, PMF.map_comp,
    PMF.toReal_uniformOfFintype_map_apply]
  simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]
  have hset : (Finset.univ.filter fun a : Fin (2 ^ 2) => a.val % 3 = 0) = {0, 3} := by decide
  rw [hset]
  simp [Finset.dens]
  norm_num

private theorem toReal_uniform_residue_three_zero :
    (((PMF.uniformOfFintype (Fin 3)).map fun i => encNat i.val) (encNat 0)).toReal = 1 / 3 := by
  rw [PMF.toReal_uniformOfFintype_map_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  have hset : (Finset.univ.filter fun a : Fin 3 => a.val = 0) = {0} := by decide
  rw [hset]
  simp [Finset.dens]

private theorem distinguishingGame_isEmpty_true (D : PMF (List Bool)) :
    (distinguishingGame D fun word => (pure word.isEmpty : ProbComp Bool)) true =
      D (encNat 0) := by
  rw [distinguishingGame_eq_bind]
  simp only [ProbComp.eval_pure, PMF.monad_bind_eq_bind]
  change (D.map List.isEmpty) true = _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    ← PMF.toOuterMeasure_apply_singleton D]
  have hzero : encNat 0 = [] := Nat.zero_bits
  congr 1
  ext word
  simp [hzero]

private theorem isPPT_isEmpty : IsPPT encBool
    (fun (_ : ℕ) (word : List Bool) => (pure word.isEmpty : ProbComp Bool)) := by ppt

-- Necessity of `hneg` and `hX` in Boneh–Shoup Example 3.3, plus finite `modNat 3` advantage `2/3`.
example :
    ¬ ComputationallyIndistinguishable
      (fun _ : ℕ => (BitString.uniformList 2).map (modWord 3))
      (fun _ : ℕ => (PMF.uniformOfFintype (Fin 3)).map fun i => encNat i.val) ∧
    ¬ ComputationallyIndistinguishable
      (fun _ : ℕ => (PMF.pure ([] : List Bool)).map (modWord 3))
      (fun _ : ℕ => (PMF.uniformOfFintype (Fin 3)).map fun i => encNat i.val) ∧
    (PRG.Generator.mk fun _ : Unit => (200 : Fin 256)).modNat 3 () = (2 : ZMod 3) ∧
    ((PRG.Generator.mk fun _ : Unit => (0 : Fin 256)).modNat 3).advantage
      (fun y => PMF.pure (decide (y = 0))) = 2 / 3 := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro h
    refine not_negligible_const (c := 1 / 6) (by norm_num)
      (negligible_of_le (h _ isPPT_isEmpty) fun n => ?_)
    rw [← NNReal.coe_le_coe, Game.coe_advantage]
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
      distinguishingGame_isEmpty_true, toReal_uniformList_two_map_modWord_three_zero,
      toReal_uniform_residue_three_zero]
    norm_num
  · intro h
    refine not_negligible_const (c := 1 / 6) (by norm_num)
      (negligible_of_le (h _ isPPT_isEmpty) fun n => ?_)
    have hpure : ((PMF.pure ([] : List Bool)).map (modWord 3)) (encNat 0) = 1 := by
      rw [PMF.pure_map]
      exact PMF.pure_apply_self _
    rw [← NNReal.coe_le_coe, Game.coe_advantage]
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
      distinguishingGame_isEmpty_true, hpure, toReal_uniform_residue_three_zero]
    norm_num
  · have hreal : ((PRG.Generator.mk fun _ : Unit => (0 : Fin 256)).modNat 3).realExperiment
        (fun y => PMF.pure (decide (y = 0))) = PMF.pure true := by
      simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist]
      rw [show (⇑((PRG.Generator.mk fun _ : Unit => (0 : Fin 256)).modNat 3)) =
        Function.const Unit (0 : ZMod 3) from by funext s; simp, PMF.map_const, PMF.pure_bind]
      simp
    have hideal : ((PRG.Generator.idealExperiment (Output := ZMod 3)
        fun y => PMF.pure (decide (y = 0))) true).toReal = 1 / 3 := by
      simp only [PRG.Generator.idealExperiment]
      change (((PMF.uniformOfFintype (ZMod 3)).map fun y => decide (y = 0)) true).toReal = 1 / 3
      rw [PMF.toReal_uniformOfFintype_map_apply]
      have hset : (Finset.univ.filter fun a : ZMod 3 => decide (a = 0) = true) = {0} := by decide
      rw [hset]
      simp [Finset.dens]
    unfold PRG.Generator.advantage
    rw [hreal, hideal]
    simp
    norm_num

/-! ### 5. Concrete security transfers and bias separations (`ModReductionConcrete`) -/

private def WithinDetBudget {Out : ℕ → Type*}
    (n r : ℕ) (A : ∀ k, PRG.Adversary (Out k)) : Prop :=
  1 ≤ r ∧ ∀ y, ∃ b : Bool, A n y = PMF.pure b

private noncomputable def modRemainderDistinguisher (N m : ℕ) : PRG.Adversary (ZMod m) :=
  fun r => PMF.pure (decide (r.val < N % m))

private theorem toReal_bind_modRemainderDistinguisher (N m : ℕ) [NeZero m] (μ : PMF (ZMod m)) :
    ((μ.bind (modRemainderDistinguisher N m)) true).toReal =
      ∑ r : ZMod m, if r.val < N % m then (μ r).toReal else 0 := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r.val < N % m <;> simp [modRemainderDistinguisher, hr]

private theorem advantage_uniformModNat_modRemainderDistinguisher
    (N m : ℕ) [NeZero N] [NeZero m] :
    Game.advantage
        ((((PRG.Generator.mk (id : Fin N → Fin N)).modNat m).realExperiment
          (modRemainderDistinguisher N m)))
        (Generator.idealExperiment (modRemainderDistinguisher N m)) =
      ((N % m * (m - N % m) : ℕ) : ℝ≥0) / (m * N) := by
  classical
  have hreal :
      ((((PRG.Generator.mk (id : Fin N → Fin N)).modNat m).realExperiment
        (modRemainderDistinguisher N m)) true).toReal =
        ∑ r : ZMod m, if r.val < N % m then ((N / m + 1 : ℕ) : ℝ) / N else 0 := by
    change (((((PMF.uniformOfFintype (Fin N)).map fun x => (x.val : ZMod m)).bind
      (modRemainderDistinguisher N m))) true).toReal = _
    rw [toReal_bind_modRemainderDistinguisher]
    exact Finset.sum_congr rfl fun r _ => by
      split_ifs with hr
      · simp only [PMF.toReal_map_natCast_apply, hr, ↓reduceIte]
      · rfl
  have hideal :
      ((Generator.idealExperiment (modRemainderDistinguisher N m)) true).toReal =
        ∑ r : ZMod m, if r.val < N % m then (m : ℝ)⁻¹ else 0 := by
    change (((PMF.uniformOfFintype (ZMod m)).bind
      (modRemainderDistinguisher N m)) true).toReal = _
    rw [toReal_bind_modRemainderDistinguisher]
    exact Finset.sum_congr rfl fun r _ => by
      split_ifs with hr <;> simp [PMF.uniformOfFintype_apply]
  have hcard : (∑ r : ZMod m, if r.val < N % m then (1 : ℝ) else 0) = (N % m : ℕ) := by
    rw [Finset.sum_boole]
    have hinj : Finset.filter (fun r : ZMod m => r.val < N % m) Finset.univ =
        (Finset.range (N % m)).image (Nat.cast : ℕ → ZMod m) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      refine ⟨fun hr => ⟨r.val, hr, ZMod.natCast_zmod_val r⟩, ?_⟩
      rintro ⟨k, hk, rfl⟩
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (hk.trans (Nat.mod_lt N (NeZero.pos m)))]
    rw [hinj, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have ha' := (Finset.mem_range.mp ha).trans (Nat.mod_lt N (NeZero.pos m))
      have hb' := (Finset.mem_range.mp hb).trans (Nat.mod_lt N (NeZero.pos m))
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using
        congrArg ZMod.val hab
  have hmod : N % m ≤ m := (Nat.mod_lt N (NeZero.pos m)).le
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    hreal, hideal, ← Finset.sum_sub_distrib]
  have hterm : ∑ r : ZMod m, ((if r.val < N % m then ((N / m + 1 : ℕ) : ℝ) / N else 0) -
      if r.val < N % m then (m : ℝ)⁻¹ else 0) =
      ((N % m : ℕ) : ℝ) * (((N / m + 1 : ℕ) : ℝ) / N - (m : ℝ)⁻¹) := by
    rw [← hcard, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by by_cases hr : r.val < N % m <;> simp [hr]
  rw [hterm, show ((N % m : ℕ) : ℝ) * (((N / m + 1 : ℕ) : ℝ) / N - (m : ℝ)⁻¹) =
      ((N % m * (m - N % m) : ℕ) : ℝ) / (m * N) by
    have hdiv : (N : ℝ) = m * (N / m : ℕ) + (N % m : ℕ) := mod_cast (Nat.div_add_mod N m).symm
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    rw [Nat.cast_mul, Nat.cast_sub hmod]
    push_cast
    field_simp
    nlinarith [hdiv]]
  rw [abs_of_nonneg (by positivity), NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_natCast, NNReal.coe_natCast]

-- Non-vacuity of `WithinDetBudget`, concrete `modNat` transfers, `m ∣ N`, and `m = 1`.
example (A : PRG.Adversary (ZMod 3)) :
    ¬ WithinDetBudget (Out := fun _ => ZMod 3) 0 0 (fun _ => modRemainderDistinguisher 4 3) ∧
    ¬ WithinDetBudget (Out := fun _ => ZMod 3) 0 1 (fun _ _ => PMF.uniformOfFintype Bool) ∧
    Game.advantage (((PRG.Generator.mk (id : Fin 8 → Fin 8)).modNat 3).realExperiment A)
      (Generator.idealExperiment A) ≤ 1 / 4 ∧
    Game.IndistinguishableWithin
      (fun B n => ((PRG.Generator.mk (id : Fin 8 → Fin 8)).modNat 3).realExperiment (B n))
      (fun B n => Generator.idealExperiment (Output := ZMod 3) (B n))
      WithinDetBudget (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    Game.IndistinguishableWithin
      (fun B n => ((PRG.Generator.mk (id : Fin 5 → Fin 5)).modNat 2).realExperiment (B n))
      (fun B n => Generator.idealExperiment (Output := ZMod 2) (B n))
      WithinDetBudget (fun _ _ => (2 / 5 : ℝ≥0)) ∧
    Game.IndistinguishableWithin
      (fun B n => ((PRG.Generator.mk (id : Fin 6 → Fin 6)).modNat 3).realExperiment (B n))
      (fun B n => Generator.idealExperiment (Output := ZMod 3) (B n))
      WithinDetBudget (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (fun B n =>
        ((PRG.Generator.mk (fun _ : Fin 5 => (0 : Fin 5))).modNat 1).realExperiment (B n))
      (fun B n => Generator.idealExperiment (Output := ZMod 1) (B n))
      WithinDetBudget (fun _ _ => 0) := by
  have hunif : ∀ {K : ℕ} [NeZero K],
      Game.IndistinguishableWithin
        (fun B n => (PRG.Generator.mk (id : Fin K → Fin K)).realExperiment (B n))
        (fun B n => Generator.idealExperiment (Output := Fin K) (B n))
        WithinDetBudget (fun _ _ => 0) := by
    intro K _ _ _ B _
    have hout : (PRG.Generator.mk (id : Fin K → Fin K)).outputDist =
        PMF.uniformOfFintype (Fin K) := by
      simp [PRG.Generator.outputDist, PMF.map_id]
    simp [PRG.Generator.realExperiment, PRG.Generator.idealExperiment, hout]
  have hwith : ∀ {M K : ℕ} (n r : ℕ) (B : ∀ k, PRG.Adversary (ZMod K)),
      WithinDetBudget n r B →
        WithinDetBudget n (r + 1) fun k (y : Fin M) => B k (y.val : ZMod K) :=
    fun _ _ _ ⟨hr, hdet⟩ => ⟨Nat.le_add_left 1 _, fun y => hdet _⟩
  refine ⟨fun h => Nat.not_succ_le_zero 0 h.1, fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := h.2 0
    have hval := congrArg (fun p : PMF Bool => (p true : ENNReal)) hb
    cases b <;> simp [PMF.uniformOfFintype_apply] at hval
  · have h0 : Game.advantage ((PRG.Generator.mk (id : Fin 8 → Fin 8)).realExperiment
        fun y : Fin 8 => A (y.val : ZMod 3))
        (Generator.idealExperiment fun y : Fin 8 => A (y.val : ZMod 3)) = 0 := by
      have hout : (PRG.Generator.mk (id : Fin 8 → Fin 8)).outputDist =
          PMF.uniformOfFintype (Fin 8) := by
        simp [PRG.Generator.outputDist, PMF.map_id]
      simp [PRG.Generator.realExperiment, PRG.Generator.idealExperiment, hout]
    have hle := Generator.gameAdvantage_modNat_le_mod (PRG.Generator.mk (id : Fin 8 → Fin 8)) 3 A
    rw [h0, zero_add] at hle
    exact hle.trans (by norm_num)
  · have hdiv : ((8 % 3 : ℕ) : ℝ≥0) / ((8 : ℕ) : ℝ≥0) = (1 / 4 : ℝ≥0) := by norm_num
    simpa only [zero_add, hdiv] using
      Generator.modNat_indistinguishableWithin_mod (N := fun _ => 8) (m := fun _ => 3)
        (fun _ => PRG.Generator.mk id) (fun _ r => r + 1) hunif hwith
  · have hdiv : ((2 : ℕ) : ℝ≥0) / ((5 : ℕ) : ℝ≥0) = (2 / 5 : ℝ≥0) := by norm_num
    simpa only [zero_add, hdiv] using
      Generator.modNat_indistinguishableWithin (N := fun _ => 5) (m := fun _ => 2)
        (fun _ => PRG.Generator.mk id) (fun _ r => r + 1) hunif hwith
  · simpa only [zero_add] using
      Generator.modNat_indistinguishableWithin_of_dvd (N := fun _ => 6) (m := fun _ => 3)
        (fun _ => PRG.Generator.mk id) (fun _ r => r + 1) (fun _ => ⟨2, rfl⟩) hunif hwith
  · exact Generator.modNat_one_indistinguishableWithin
      (fun _ => PRG.Generator.mk (fun _ : Fin 5 => (0 : Fin 5)))

-- Remainder-tight asymptotic recovery when `m n ∣ N n` (`m n / N n = 1 / 2` is non-negligible).
example :
    Game.Indistinguishable
      (fun (A : ∀ n, PRG.Adversary (ZMod (2 ^ n))) n =>
        ((PRG.Generator.mk (id : Fin (2 ^ (n + 1)) → Fin (2 ^ (n + 1)))).modNat
          (2 ^ n)).realExperiment (A n))
      (fun (A : ∀ n, PRG.Adversary (ZMod (2 ^ n))) n =>
        Generator.idealExperiment (Output := ZMod (2 ^ n)) (A n))
      (fun A => ∀ n y, ∃ b : Bool, A n y = PMF.pure b) ∧
    ¬ Negligible (fun n => ((2 ^ n : ℕ) : ℝ≥0) / (2 ^ (n + 1) : ℕ)) := by
  refine ⟨?_, ?_⟩
  · have hunif : Game.IndistinguishableWithin
        (fun (B : ∀ n, PRG.Adversary (Fin (2 ^ (n + 1)))) n =>
          (PRG.Generator.mk (id : Fin (2 ^ (n + 1)) → Fin (2 ^ (n + 1)))).realExperiment (B n))
        (fun B n => Generator.idealExperiment (Output := Fin (2 ^ (n + 1))) (B n))
        WithinDetBudget (fun _ _ => 0) := by
      intro n _ B _
      have hout : (PRG.Generator.mk (id : Fin (2 ^ (n + 1)) → Fin (2 ^ (n + 1)))).outputDist =
          PMF.uniformOfFintype (Fin (2 ^ (n + 1))) := by
        simp [PRG.Generator.outputDist, PMF.map_id]
      simp [PRG.Generator.realExperiment, PRG.Generator.idealExperiment, hout]
    have hrem : (fun n => ((2 ^ (n + 1) % 2 ^ n : ℕ) : ℝ≥0) / (2 ^ (n + 1) : ℕ)) = 0 := by
      funext n
      have h0 : 2 ^ (n + 1) % 2 ^ n = 0 := Nat.mod_eq_zero_of_dvd ⟨2, (pow_succ 2 n).symm⟩
      simp [h0]
    refine Generator.modNat_indistinguishable (N := fun n => 2 ^ (n + 1)) (m := fun n => 2 ^ n)
      (SourceWithin := WithinDetBudget) (TargetWithin := WithinDetBudget)
      (fun r : ℕ → ℕ => ∃ c, ∀ n, r n ≤ c)
      (fun n => PRG.Generator.mk id) (fun _ r => r + 1) hunif
      (fun _ _ _ ⟨hr, hdet⟩ => ⟨Nat.le_add_left 1 _, fun y => hdet _⟩)
      (fun A hA => ⟨fun _ => 1, ⟨1, fun _ => le_rfl⟩,
        Filter.Eventually.of_forall fun n => ⟨le_rfl, hA n⟩⟩)
      (fun _ _ => by simp) ?_
    rw [hrem]
    exact negligible_zero
  · have hhalf : (fun n => ((2 ^ n : ℕ) : ℝ≥0) / (2 ^ (n + 1) : ℕ)) = fun _ => (2⁻¹ : ℝ≥0) := by
      funext n
      rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_ofNat, pow_succ]
      push_cast
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    rw [hhalf]
    exact not_negligible_const (by norm_num : (2⁻¹ : ℝ≥0) ≠ 0)

-- Residue-bias separations (`m > N`, `¬ m ∣ N`, and insecure base with `m ∣ N`).
example :
    (¬ Game.IndistinguishableWithin
        (fun A n => ((PRG.Generator.mk (id : Fin 3 → Fin 3)).modNat 4).realExperiment (A n))
        (fun A n => Generator.idealExperiment (Output := ZMod 4) (A n))
        WithinDetBudget (fun _ _ => (1 / 5 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
        (fun A n => ((PRG.Generator.mk (id : Fin 7 → Fin 7)).modNat 3).realExperiment (A n))
        (fun A n => Generator.idealExperiment (Output := ZMod 3) (A n))
        WithinDetBudget (fun _ _ => 0)) ∧
    (¬ Game.IndistinguishableWithin
        (fun A n =>
          ((PRG.Generator.mk (fun _ : Fin 6 => (0 : Fin 6))).modNat 3).realExperiment (A n))
        (fun A n => Generator.idealExperiment (Output := ZMod 3) (A n))
        WithinDetBudget (fun _ _ => (1 / 2 : ℝ≥0))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 0 1
      (fun _ => modRemainderDistinguisher 3 4) ⟨le_rfl, fun _ => ⟨_, rfl⟩⟩ ?_
    rw [advantage_uniformModNat_modRemainderDistinguisher 3 4]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 1
      (fun _ => modRemainderDistinguisher 7 3) ⟨le_rfl, fun _ => ⟨_, rfl⟩⟩ ?_
    rw [advantage_uniformModNat_modRemainderDistinguisher 7 3]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 1
      (fun _ => modRemainderDistinguisher 1 3) ⟨le_rfl, fun _ => ⟨_, rfl⟩⟩ ?_
    have hreal :
        (((PRG.Generator.mk (fun _ : Fin 6 => (0 : Fin 6))).modNat 3).realExperiment
          (modRemainderDistinguisher 1 3) true).toReal = 1 := by
      have hconst : (⇑((PRG.Generator.mk (fun _ : Fin 6 => (0 : Fin 6))).modNat 3)) =
          fun _ : Fin 6 => (0 : ZMod 3) := funext fun _ => rfl
      simp [PRG.Generator.realExperiment, PRG.Generator.outputDist, hconst,
        modRemainderDistinguisher]
    have hideal :
        ((Generator.idealExperiment (modRemainderDistinguisher 1 3)) true).toReal = 1 / 3 := by
      change (((PMF.uniformOfFintype (ZMod 3)).bind
        (modRemainderDistinguisher 1 3)) true).toReal = _
      rw [toReal_bind_modRemainderDistinguisher]
      simp [PMF.uniformOfFintype_apply]
    rw [← NNReal.coe_lt_coe, Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability, hreal, hideal]
    norm_num

-- Non-equality of the reduced uniform vs ideal distributions on `Fin 8` mod `3`.
example :
    ((PRG.Generator.mk (id : Fin 8 → Fin 8)).modNat 3).realExperiment
        (modRemainderDistinguisher 8 3) ≠
      Generator.idealExperiment (modRemainderDistinguisher 8 3) := by
  intro h
  have hadv : Game.advantage
      (((PRG.Generator.mk (id : Fin 8 → Fin 8)).modNat 3).realExperiment
        (modRemainderDistinguisher 8 3))
      (Generator.idealExperiment (modRemainderDistinguisher 8 3)) = 0 := by
    simp [h]
  rw [advantage_uniformModNat_modRemainderDistinguisher 8 3] at hadv
  norm_num at hadv

end CslibFrontierTests.Crypto.PRGAndFuzzyExtractorNonvacuity
