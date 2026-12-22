/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.StatisticalQuery.Simulation
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Private statistical query learning

Every statistical query learner can be simulated with pure differential privacy from labelled
examples [Vadhan2016, §8.2, Theorem 8.4], originally due to Blum, Dwork, McSherry, and Nissim.
Following the block simulation of `CslibFrontier.MachineLearning.StatisticalQuery.Simulation`, a
learner `A` making at most `q` adaptive statistical queries is run on `q` disjoint blocks of `m`
labelled examples (`q * m` examples in total). For each query `φ : X → Bool → ℝ` with `|φ x y| ≤ 1`
on a block `s` of `m` examples:

* the quantized sum `quantizedQuerySum φ s = ⌊(∑ k, φ (s k).1 (s k).2) / 2⌋` has Hamming
  sensitivity at most `1` (`sensitivity_quantizedQuerySum`), so adding discrete Laplace noise of
  scale `1 / ε` and rescaling via `(2 * (quantizedQuerySum φ s + z) + 1) / m` (`noisyEmpirical`,
  `privateEmpirical`) is `(ε, 0)`-differentially private (`differentiallyPrivate_privateEmpirical`);
* because the `q` blocks are disjoint, changing a single example in the `q * m`-sample modifies at
  most one block, so the adaptive block simulation `privateSimulateLearner A q m hε` is
  `(ε, 0)`-differentially private (`differentiallyPrivate_privateSimulateLearner`) without paying a
  composition factor in `q`;
* on `m > 0` i.i.d. examples of a target `c` under `D`, the rounding and discrete-Laplace noise
  deviate from the empirical mean by at most `(1 + 2 |z|) / m`
  (`abs_noisyEmpirical_sub_empirical_le`), giving a single-query failure probability at most
  `2 exp (-m τ² / 8) + 2 exp (-ε (m τ / 4 - 1 / 2))`
  (`toOuterMeasure_privateEmpirical_notMem_valid_le`);
* by an adaptive union bound along the query tree (`toOuterMeasure_privateSimulate_notMem_le`), any
  SQ learner `A` learning `C` under `D` with tolerance `τ` and error `ε_err` using at most `q`
  queries yields the randomized learner `privateSimulateLearner A q m hε_dp` (realized by
  `privateSimulateLearnerDet A q m` with noise law `privateSQNoise hε_dp q`) that is
  simultaneously `(ε_dp, 0)`-differentially private and an `(ε_err, δ_conf)`-randomized PAC learner
  for `realizable D C` (`privateSimulateLearner_error_bound`,
  `isRPACLearnerFor_of_privateSimulate`, and `privateSimulate_of_sampleSize`).

## Main definitions

* `Cslib.Privacy.quantizedQuerySum`: integer-quantized sum of a statistical query on a block.
* `Cslib.Privacy.noisyEmpirical`: quantized empirical mean perturbed by an integer noise draw.
* `Cslib.Privacy.privateEmpirical`: `(ε, 0)`-differentially private empirical statistical query
  answer on a block of examples.
* `Cslib.Privacy.privateSQNoise`: `n` independent discrete-Laplace draws of scale `1 / ε`.
* `Cslib.Privacy.privateSimulateDet`: deterministic run of an SQ algorithm on blocks given a noise
  vector.
* `Cslib.Privacy.privateSimulate`: randomized private block simulation of an SQ algorithm.
* `Cslib.Privacy.privateSimulateLearnerDet`, `Cslib.Privacy.privateSimulateLearner`: the private
  PAC learner on `q * m` labelled examples.

## Main results

* `Cslib.Privacy.sensitivity_quantizedQuerySum`: `quantizedQuerySum` has Hamming sensitivity `≤ 1`.
* `Cslib.Privacy.differentiallyPrivate_privateEmpirical`: single-block `(ε, 0)`-privacy.
* `Cslib.Privacy.differentiallyPrivate_privateSimulateLearner`,
  `Cslib.Privacy.differentiallyPrivateWithValidBudget_privateSimulateLearner`: worst-case
  `(ε, 0)`-privacy of the adaptive `q`-block simulation.
* `Cslib.Privacy.toOuterMeasure_privateEmpirical_notMem_valid_le`: single-query accuracy tail.
* `Cslib.Privacy.toOuterMeasure_privateSimulate_notMem_le`,
  `Cslib.Privacy.toOuterMeasure_lt_disagreement_privateSimulate_le`: adaptive union bound and
  disagreement tail.
* `Cslib.Privacy.privateSimulateLearner_error_bound`,
  `Cslib.Privacy.isRPACLearnerFor_of_privateSimulate`,
  `Cslib.Privacy.privateSimulate_of_sampleSize`: private SQ learning implies pure-DP randomized PAC
  learning ([Vadhan2016, §8.2, Theorem 8.4]).

## References

* [Vadhan2016]
* [Kearns1998]
* [CanonneKamathSteinke2020]
-/

public section

namespace Cslib.Privacy

open Finset MeasureTheory Cslib.MachineLearning Cslib.MachineLearning.StatisticalQuery
open Cslib.MachineLearning.PACLearning Cslib.Probability
open scoped ENNReal NNReal

variable {X : Type}

/-! ### Private single-block empirical statistical query -/

/-- Integer-quantized sum `⌊(∑ k, φ (s k).1 (s k).2) / 2⌋` of a statistical query `φ` on a block
`s` of `m` labelled examples. Since `|φ x y| ≤ 1`, changing one example shifts the unquantized
sum by at most `2`, so this integer query has Hamming sensitivity at most `1`. -/
noncomputable def quantizedQuerySum {m : ℕ} (φ : Query X) (s : Fin m → X × Bool) : ℤ :=
  ⌊(∑ k, φ (s k).1 (s k).2) / 2⌋

/-- Specification equation for `quantizedQuerySum`. -/
@[simp] theorem quantizedQuerySum_eq {m : ℕ} (φ : Query X) (s : Fin m → X × Bool) :
    quantizedQuerySum φ s = ⌊(∑ k, φ (s k).1 (s k).2) / 2⌋ := by
  rfl

private theorem abs_floor_sub_floor_le_one {a b : ℝ} (h : |a - b| ≤ 1) :
    |((⌊a⌋ : ℤ) : ℝ) - ((⌊b⌋ : ℤ) : ℝ)| ≤ 1 := by
  have hab : a ≤ b + 1 := by linarith [(abs_sub_le_iff.mp h).1]
  have hba : b ≤ a + 1 := by linarith [(abs_sub_le_iff.mp h).2]
  have h1 : ⌊a⌋ ≤ ⌊b⌋ + 1 := by
    simpa only [Int.floor_add_one] using Int.floor_mono hab
  have h2 : ⌊b⌋ ≤ ⌊a⌋ + 1 := by
    simpa only [Int.floor_add_one] using Int.floor_mono hba
  rw [abs_sub_le_iff]
  constructor <;> exact_mod_cast (by omega : _ ≤ _)

/-- Changing one labelled example changes `quantizedQuerySum φ` by at most `1`. -/
theorem sensitivity_quantizedQuerySum {m : ℕ} (φ : Query X) :
    Sensitivity HammingAdjacent (fun s : Fin m → X × Bool => (quantizedQuerySum φ s : ℝ)) 1 := by
  intro s₁ s₂ hadj
  refine abs_floor_sub_floor_le_one ?_
  by_cases heq : s₁ = s₂
  · subst heq; simp
  · obtain ⟨i, hi⟩ : ∃ i, s₁ i ≠ s₂ i := by
      by_contra h
      push Not at h
      exact heq (funext h)
    have hother : ∀ k : Fin m, k ≠ i → s₁ k = s₂ k := fun k hk => by
      by_contra hne
      exact hk (hadj hne hi)
    have hdiff :
        (∑ k, φ (s₁ k).1 (s₁ k).2) - (∑ k, φ (s₂ k).1 (s₂ k).2) =
          φ (s₁ i).1 (s₁ i).2 - φ (s₂ i).1 (s₂ i).2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · intro k _ hk
        rw [hother k hk, sub_self]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have h2 : |φ (s₁ i).1 (s₁ i).2 - φ (s₂ i).1 (s₂ i).2| ≤ 2 := by
      calc |φ (s₁ i).1 (s₁ i).2 - φ (s₂ i).1 (s₂ i).2|
          ≤ |φ (s₁ i).1 (s₁ i).2| + |φ (s₂ i).1 (s₂ i).2| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (φ.abs_le_one _ _) (φ.abs_le_one _ _)
        _ = 2 := by norm_num
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hdiff]
    linarith

/-- Perturbed empirical mean `(2 * (quantizedQuerySum φ s + z) + 1) / m` obtained from a block `s`
and an integer noise draw `z`. The `+ 1` midpoint keeps quantization error at most `1 / m`. -/
noncomputable def noisyEmpirical {m : ℕ} (φ : Query X) (s : Fin m → X × Bool) (z : ℤ) : ℝ :=
  (2 * ((quantizedQuerySum φ s + z : ℤ) : ℝ) + 1) / m

/-- Specification equation for `noisyEmpirical`. -/
@[simp] theorem noisyEmpirical_eq {m : ℕ} (φ : Query X) (s : Fin m → X × Bool) (z : ℤ) :
    noisyEmpirical φ s z = (2 * ((quantizedQuerySum φ s + z : ℤ) : ℝ) + 1) / m := by
  rfl

/-- On a nonempty block of `m` examples, `noisyEmpirical φ s z` differs from `empirical φ s` by at
most `(1 + 2 |z|) / m`. -/
theorem abs_noisyEmpirical_sub_empirical_le {m : ℕ} (hm : 0 < m) (φ : Query X)
    (s : Fin m → X × Bool) (z : ℤ) :
    |noisyEmpirical φ s z - empirical φ s| ≤ (1 + 2 * |(z : ℝ)|) / m := by
  set u : ℝ := ∑ k, φ (s k).1 (s k).2
  have hlo : (⌊u / 2⌋ : ℝ) ≤ u / 2 := Int.floor_le (u / 2)
  have hhi : u / 2 < (⌊u / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (u / 2)
  have hround : |2 * (⌊u / 2⌋ : ℝ) + 1 - u| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnum : noisyEmpirical φ s z - empirical φ s =
      ((2 * (⌊u / 2⌋ : ℝ) + 1 - u) + 2 * (z : ℝ)) / m := by
    simp only [noisyEmpirical, empirical, quantizedQuerySum, u, Int.cast_add]
    ring
  rw [hnum, abs_div, abs_of_pos hmR]
  refine div_le_div_of_nonneg_right ?_ hmR.le
  calc |(2 * (⌊u / 2⌋ : ℝ) + 1 - u) + 2 * (z : ℝ)|
      ≤ |2 * (⌊u / 2⌋ : ℝ) + 1 - u| + |2 * (z : ℝ)| := abs_add_le _ _
    _ = |2 * (⌊u / 2⌋ : ℝ) + 1 - u| + 2 * |(z : ℝ)| := by
          rw [abs_mul (2 : ℝ) (z : ℝ), abs_of_pos (a := (2 : ℝ)) (by norm_num)]
    _ ≤ 1 + 2 * |(z : ℝ)| := add_le_add hround le_rfl

/-- The `(ε, 0)`-differentially private empirical answer to a statistical query `φ` on a block `s`
of `m` labelled examples, using discrete Laplace noise of scale `1 / ε`. -/
noncomputable def privateEmpirical {m : ℕ} {ε : ℝ} (hε : 0 < ε) (φ : Query X)
    (s : Fin m → X × Bool) : PMF ℝ :=
  (addNoise (quantizedQuerySum φ) (discreteLaplace (1 / ε) (by positivity)) s).map
    fun w : ℤ => (2 * (w : ℝ) + 1) / m

/-- `privateEmpirical` is the pushforward of `discreteLaplace (1 / ε)` by `noisyEmpirical`. -/
theorem privateEmpirical_eq_map_discreteLaplace {m : ℕ} {ε : ℝ} (hε : 0 < ε) (φ : Query X)
    (s : Fin m → X × Bool) :
    privateEmpirical hε φ s =
      (discreteLaplace (1 / ε) (by positivity)).map (noisyEmpirical φ s) := by
  ext r
  rw [privateEmpirical, PMF.map_apply, PMF.map_apply,
    ← (Equiv.addLeft (quantizedQuerySum φ s)).tsum_eq
      (fun w => if r = (2 * (w : ℝ) + 1) / m then
        addNoise (quantizedQuerySum φ) (discreteLaplace (1 / ε) (by positivity)) s w else 0)]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addLeft, addNoise_apply, add_sub_cancel_left, noisyEmpirical]
  rfl

/-- `privateEmpirical` is `(ε, 0)`-differentially private under `HammingAdjacent`. -/
theorem differentiallyPrivate_privateEmpirical {m : ℕ} {ε : ℝ} (hε : 0 < ε) (φ : Query X) :
    DifferentiallyPrivate HammingAdjacent (privateEmpirical (m := m) hε φ) ε 0 := by
  exact (differentiallyPrivate_addNoise_discreteLaplace (Δ := 1) one_pos
    (sensitivity_quantizedQuerySum φ) hε).map (fun w : ℤ => (2 * (w : ℝ) + 1) / m)

/-- For any fixed block `s` of `m > 0` examples and any `η : ℝ`, `privateEmpirical hε φ s` deviates
from `empirical φ s` by more than `η` with probability at most
`2 exp (-ε (m η / 2 - 1 / 2))`. -/
theorem toOuterMeasure_privateEmpirical_sub_empirical_gt_le {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) (φ : Query X) (s : Fin m → X × Bool) {η : ℝ} :
    (privateEmpirical hε φ s).toOuterMeasure {a | η < |a - empirical φ s|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε * (m * η / 2 - 1 / 2))) := by
  by_cases ha : 0 ≤ m * η / 2 - 1 / 2
  · have hsub :
        (noisyEmpirical φ s) ⁻¹' {a | η < |a - empirical φ s|} ⊆
          {z : ℤ | m * η / 2 - 1 / 2 < |(z : ℝ)|} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
      have hle := abs_noisyEmpirical_sub_empirical_le hm φ s z
      have hlt : η < (1 + 2 * |(z : ℝ)|) / m := hz.trans_le hle
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hmul : m * η < 1 + 2 * |(z : ℝ)| := by
        have := (lt_div_iff₀ hmR).mp hlt
        linarith
      linarith
    rw [privateEmpirical_eq_map_discreteLaplace, PMF.toOuterMeasure_map_apply]
    refine (measure_mono hsub).trans ?_
    simpa only [show -(m * η / 2 - 1 / 2) / (1 / ε) = -ε * (m * η / 2 - 1 / 2) by field_simp] using
      discreteLaplace_toOuterMeasure_lt_abs_le (1 / ε) (by positivity) ha
  · push Not at ha
    have hexp : 1 ≤ Real.exp (-ε * (m * η / 2 - 1 / 2)) :=
      Real.one_le_exp (by nlinarith)
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.exp (-ε * (m * η / 2 - 1 / 2))) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (PMF.toOuterMeasure_le_one _ _).trans h2

/-- **Single-query private accuracy**: on `m > 0` independent examples of target `c` under `D`,
`privateEmpirical hε φ` falls outside tolerance `τ ≥ 0` of `expect D c φ` with probability at most
`2 exp (-m τ² / 8) + 2 exp (-ε (m τ / 4 - 1 / 2))`. -/
theorem toOuterMeasure_privateEmpirical_notMem_valid_le [Fintype X] (D : PMF X) (c : X → Bool)
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) (φ : Query X) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((PMF.pi fun _ : Fin m => labelled D c).bind fun s => privateEmpirical hε φ s).toOuterMeasure
      {a | a ∉ valid D c τ φ} ≤
        ENNReal.ofReal (2 * Real.exp (-(m * τ ^ 2) / 8)) +
          ENNReal.ofReal (2 * Real.exp (-ε * (m * τ / 4 - 1 / 2))) := by
  have hstep : ∀ s ∈ (PMF.pi fun _ : Fin m => labelled D c).support,
      s ∈ {s | empirical φ s ∈ valid D c (τ / 2) φ} →
      (privateEmpirical hε φ s).toOuterMeasure {a | a ∉ valid D c τ φ} ≤
        ENNReal.ofReal (2 * Real.exp (-ε * (m * τ / 4 - 1 / 2))) := by
    intro s _ hs
    have hsub : {a | a ∉ valid D c τ φ} ⊆ {a | τ / 2 < |a - empirical φ s|} := by
      intro a ha
      simp only [valid, Set.mem_ofPred_eq, not_le] at hs ha ⊢
      have htri := abs_sub_le a (empirical φ s) (expect D c φ)
      linarith
    refine (measure_mono hsub).trans ?_
    simpa only [show (m : ℝ) * (τ / 2) / 2 - 1 / 2 = m * τ / 4 - 1 / 2 by ring] using
      toOuterMeasure_privateEmpirical_sub_empirical_gt_le hm hε φ s (η := τ / 2)
  refine (PMF.toOuterMeasure_bind_failure_le _ _ {s | empirical φ s ∈ valid D c (τ / 2) φ} _ _
    hstep).trans ?_
  rw [Set.compl_ofPred]
  refine add_le_add ?_ le_rfl
  simpa only [show -((m : ℝ) * (τ / 2) ^ 2) / 2 = -(m * τ ^ 2) / 8 by ring] using
    toOuterMeasure_empirical_notMem_valid_le D c m hm φ (by linarith : 0 ≤ τ / 2)

/-! ### Adaptive private block simulation -/

/-- `n` independent draws from `discreteLaplace (1 / ε)`. -/
noncomputable def privateSQNoise {ε : ℝ} (hε : 0 < ε) : (n : ℕ) → PMF (Fin n → ℤ)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (discreteLaplace (1 / ε) (by positivity)).bind fun z =>
      (privateSQNoise hε n).map (Fin.cons z)

/-- Deterministic run of the statistical query program `A` on `n` blocks of `m` labelled examples
using the pre-sampled integer noise vector `noise : Fin n → ℤ`. Once the blocks run out, remaining
calls are answered by `0`. -/
noncomputable def privateSimulateDet {m : ℕ} {α : Type} :
    (n : ℕ) → (Fin n → ℤ) → (Fin n → Fin m → X × Bool) → OracleComp (spec X) α → α
  | _, _, _, .pure a => a
  | 0, _, _, .liftBind _ next => OracleComp.interpret (m := Id) (fun _ => (0 : ℝ)) (next 0)
  | n + 1, noise, blocks, .liftBind φ next =>
      privateSimulateDet n (Fin.tail noise) (Fin.tail blocks)
        (next (noisyEmpirical φ (blocks 0) (noise 0)))

@[simp] theorem privateSimulateDet_pure {m : ℕ} {α : Type} (n : ℕ) (noise : Fin n → ℤ)
    (blocks : Fin n → Fin m → X × Bool) (a : α) :
    privateSimulateDet n noise blocks (pure a : OracleComp (spec X) α) = a := by
  cases n <;> rfl

@[simp] theorem privateSimulateDet_query_bind {m : ℕ} {α : Type} (n : ℕ)
    (noise : Fin (n + 1) → ℤ) (blocks : Fin (n + 1) → Fin m → X × Bool)
    (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    privateSimulateDet (n + 1) noise blocks (OracleComp.query φ >>= next) =
      privateSimulateDet n (Fin.tail noise) (Fin.tail blocks)
        (next (noisyEmpirical φ (blocks 0) (noise 0))) := by
  rfl

/-- Randomized private simulation of the statistical query program `A` on `n` blocks of `m`
labelled examples, perturbing each block's quantized query sum with independent
`discreteLaplace (1 / ε)` noise. -/
noncomputable def privateSimulate {m : ℕ} {ε : ℝ} (hε : 0 < ε) {α : Type}
    (n : ℕ) (blocks : Fin n → Fin m → X × Bool) (A : OracleComp (spec X) α) : PMF α :=
  (privateSQNoise hε n).map fun noise => privateSimulateDet n noise blocks A

@[simp] theorem privateSimulate_pure {m : ℕ} {ε : ℝ} (hε : 0 < ε) {α : Type} (n : ℕ)
    (blocks : Fin n → Fin m → X × Bool) (a : α) :
    privateSimulate hε n blocks (pure a : OracleComp (spec X) α) = PMF.pure a := by
  rw [privateSimulate]
  simp only [privateSimulateDet_pure, PMF.map, Function.comp_def, PMF.bind_const]

theorem privateSimulate_query_bind {m : ℕ} {ε : ℝ} (hε : 0 < ε) {α : Type} (n : ℕ)
    (blocks : Fin (n + 1) → Fin m → X × Bool) (φ : Query X)
    (next : ℝ → OracleComp (spec X) α) :
    privateSimulate hε (n + 1) blocks (OracleComp.query φ >>= next) =
      (privateEmpirical hε φ (blocks 0)).bind fun a =>
        privateSimulate hε n (Fin.tail blocks) (next a) := by
  rw [privateSimulate, privateSQNoise, PMF.map_bind, privateEmpirical_eq_map_discreteLaplace,
    PMF.bind_map]
  refine congrArg ((discreteLaplace (1 / ε) (by positivity)).bind ·) (funext fun z => ?_)
  simp only [PMF.map_comp, Function.comp_def, privateSimulate, privateSimulateDet_query_bind,
    Fin.cons_zero, Fin.tail_cons]

/-- The deterministic randomized-learner family on `q * m` labelled examples indexed by noise
vector `noise : Fin q → ℤ`, splitting the sample via `finProdFinEquiv` and running
`privateSimulateDet`. -/
noncomputable def privateSimulateLearnerDet (A : Algorithm X) (q m : ℕ) (noise : Fin q → ℤ) :
    Learner X Bool (q * m) :=
  fun S => privateSimulateDet q noise (fun j k => S (finProdFinEquiv (j, k))) A

/-- Evaluating `privateSimulateLearnerDet` splits the sample via `finProdFinEquiv` and runs
`privateSimulateDet`. -/
@[simp] theorem privateSimulateLearnerDet_apply (A : Algorithm X) (q m : ℕ) (noise : Fin q → ℤ)
    (S : LabeledSample X Bool (q * m)) :
    privateSimulateLearnerDet A q m noise S =
      privateSimulateDet q noise (fun j k => S (finProdFinEquiv (j, k))) A := by
  rfl

/-- The private randomized PAC learner on `q * m` labelled examples induced by simulating the
statistical query algorithm `A` on `q` disjoint blocks of `m` examples with discrete Laplace noise
of scale `1 / ε`. -/
noncomputable def privateSimulateLearner (A : Algorithm X) (q m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    LabeledSample X Bool (q * m) → PMF (X → Bool) :=
  fun S => (privateSQNoise hε q).map fun noise => privateSimulateLearnerDet A q m noise S

/-- `privateSimulateLearner` is `privateSimulate` on the `finProdFinEquiv` block split. -/
theorem privateSimulateLearner_eq_privateSimulate (A : Algorithm X) (q m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (S : LabeledSample X Bool (q * m)) :
    privateSimulateLearner A q m hε S =
      privateSimulate hε q (fun j k => S (finProdFinEquiv (j, k))) A := by
  rfl

/-! ### Differential privacy of the adaptive block simulation -/

private theorem privateSimulate_apply_le_of_block_adjacent {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {α : Type} :
    ∀ {n : ℕ} {b₁ b₂ : Fin n → Fin m → X × Bool} (A : OracleComp (spec X) α),
      (∃ j₀ : Fin n, (∀ j ≠ j₀, b₁ j = b₂ j) ∧ HammingAdjacent (b₁ j₀) (b₂ j₀)) →
      ∀ r, privateSimulate hε n b₁ A r ≤
        ENNReal.ofReal (Real.exp ε) * privateSimulate hε n b₂ A r
  | 0, _, _, _, ⟨j₀, _, _⟩, _ => Fin.elim0 j₀
  | n + 1, b₁, b₂, .pure a, _, r => by
      change privateSimulate hε (n + 1) b₁ (pure a) r ≤
        ENNReal.ofReal (Real.exp ε) * privateSimulate hε (n + 1) b₂ (pure a) r
      rw [privateSimulate_pure, privateSimulate_pure]
      exact le_mul_of_one_le_left'
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le))
  | n + 1, b₁, b₂, .liftBind φ next, ⟨j₀, hother, hadj⟩, r => by
      change privateSimulate hε (n + 1) b₁ (OracleComp.query φ >>= next) r ≤
        ENNReal.ofReal (Real.exp ε) *
          privateSimulate hε (n + 1) b₂ (OracleComp.query φ >>= next) r
      rw [privateSimulate_query_bind, privateSimulate_query_bind,
        PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      rcases Fin.eq_zero_or_eq_succ j₀ with rfl | ⟨j', rfl⟩
      · have htail : Fin.tail b₁ = Fin.tail b₂ :=
          funext fun j => hother j.succ (Fin.succ_ne_zero j)
        rw [htail]
        refine tsum_le_tsum fun a => ?_
        have hdp := (DifferentiallyPrivate.iff_apply_le.mp
          (differentiallyPrivate_privateEmpirical (m := m) hε φ)) hadj a
        calc privateEmpirical hε φ (b₁ 0) a * privateSimulate hε n (Fin.tail b₂) (next a) r
            ≤ (ENNReal.ofReal (Real.exp ε) * privateEmpirical hε φ (b₂ 0) a) *
                privateSimulate hε n (Fin.tail b₂) (next a) r := by gcongr
          _ = ENNReal.ofReal (Real.exp ε) *
                (privateEmpirical hε φ (b₂ 0) a *
                  privateSimulate hε n (Fin.tail b₂) (next a) r) := mul_assoc _ _ _
      · have hhead : b₁ 0 = b₂ 0 := hother 0 (Fin.succ_ne_zero j').symm
        rw [hhead]
        have htail_adj : ∃ j₀' : Fin n,
            (∀ j ≠ j₀', Fin.tail b₁ j = Fin.tail b₂ j) ∧
              HammingAdjacent (Fin.tail b₁ j₀') (Fin.tail b₂ j₀') :=
          ⟨j', fun j hj => hother j.succ (by simpa [Fin.succ_inj] using hj), hadj⟩
        refine tsum_le_tsum fun a => ?_
        have hrec := privateSimulate_apply_le_of_block_adjacent hε (next a) htail_adj r
        calc privateEmpirical hε φ (b₂ 0) a * privateSimulate hε n (Fin.tail b₁) (next a) r
            ≤ privateEmpirical hε φ (b₂ 0) a *
                (ENNReal.ofReal (Real.exp ε) *
                  privateSimulate hε n (Fin.tail b₂) (next a) r) := by gcongr
          _ = ENNReal.ofReal (Real.exp ε) *
                (privateEmpirical hε φ (b₂ 0) a *
                  privateSimulate hε n (Fin.tail b₂) (next a) r) := mul_left_comm _ _ _

/-- **Pure differential privacy of private SQ simulation**: running any statistical query algorithm
`A` on `q` disjoint blocks of `m` labelled examples with `discreteLaplace (1 / ε)` noise is
`(ε, 0)`-differentially private under `HammingAdjacent` on all worst-case neighboring samples of
size `q * m`, with no query-count composition loss in `ε`. -/
theorem differentiallyPrivate_privateSimulateLearner (A : Algorithm X) (q m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent (privateSimulateLearner A q m hε) ε 0 := by
  refine DifferentiallyPrivate.of_apply_le fun S₁ S₂ hadj r => ?_
  by_cases heq : S₁ = S₂
  · subst heq
    exact le_mul_of_one_le_left'
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le))
  · obtain ⟨idx, hidx⟩ : ∃ idx, S₁ idx ≠ S₂ idx := by
      by_contra h; push Not at h; exact heq (funext h)
    set p := finProdFinEquiv.symm idx
    have hj₀ : finProdFinEquiv p = idx := finProdFinEquiv.apply_symm_apply idx
    have hother_idx : ∀ idx' ≠ idx, S₁ idx' = S₂ idx' := fun idx' hne => by
      by_contra h; exact hne (hadj h hidx)
    refine privateSimulate_apply_le_of_block_adjacent hε A ⟨p.1, fun j hj => ?_, ?_⟩ r
    · funext k
      exact hother_idx _ fun h =>
        hj (congrArg Prod.fst (finProdFinEquiv.injective (h.trans hj₀.symm)))
    · intro k₁ hk₁ k₂ hk₂
      have h1 : finProdFinEquiv (p.1, k₁) = idx := by
        by_contra hne; exact hk₁ (hother_idx _ hne)
      have h2 : finProdFinEquiv (p.1, k₂) = idx := by
        by_contra hne; exact hk₂ (hother_idx _ hne)
      exact congrArg Prod.snd (finProdFinEquiv.injective (h1.trans h2.symm))

/-- `privateSimulateLearner A q m hε` satisfies `DifferentiallyPrivateWithValidBudget` at budget
`(ε, 0)` for every `ε > 0`. -/
theorem differentiallyPrivateWithValidBudget_privateSimulateLearner (A : Algorithm X) (q m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent (privateSimulateLearner A q m hε) ε 0 :=
  ⟨hε.le, zero_lt_one, differentiallyPrivate_privateSimulateLearner A q m hε⟩

/-! ### Adaptive randomized union bound and PAC learning -/

/-- **Adaptive union bound for private SQ simulation**: if `A` makes at most `n` queries and
produces an outcome in `good` whenever every query `φ` is answered in `possible φ`, and each
query's private empirical answer on a fresh block from `P` falls outside `possible φ` with
probability at most `β`, then the randomized simulation fails with probability at most `n β`. -/
theorem toOuterMeasure_privateSimulate_notMem_le [Finite X] {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {α : Type} {A : OracleComp (spec X) α} {n : ℕ} (hA : OracleComp.IsQueryBounded A n)
    {possible : Query X → Set ℝ} {good : Set α}
    (hgood : OracleComp.supportWith possible A ⊆ good) (P : PMF (Fin m → X × Bool)) {β : ℝ≥0∞}
    (hP : ∀ φ, (P.bind fun s => privateEmpirical hε φ s).toOuterMeasure {a | a ∉ possible φ} ≤ β) :
    ((PMF.pi fun _ : Fin n => P).bind fun b => privateSimulate hε n b A).toOuterMeasure
      {a | a ∉ good} ≤ n * β := by
  induction hA generalizing good with
  | pure a n =>
      have hbind :
          ((PMF.pi fun _ : Fin n => P).bind fun b =>
            privateSimulate hε n b (pure a : OracleComp (spec X) α)) = PMF.pure a := by
        simp only [privateSimulate_pure, PMF.bind_const]
      rw [hbind, PMF.toOuterMeasure_pure_apply]
      have ha : a ∈ good := hgood rfl
      simp [ha]
  | liftBind φ next n _ ih =>
      have hbind :
          ((PMF.pi fun _ : Fin (n + 1) => P).bind fun b =>
            privateSimulate hε (n + 1) b (OracleComp.query φ >>= next)) =
          (P.bind fun s => privateEmpirical hε φ s).bind fun a =>
            (PMF.pi fun _ : Fin n => P).bind fun tail =>
              privateSimulate hε n tail (next a) := by
        rw [PMF.pi_fin_succ, PMF.bind_bind]
        simp only [PMF.bind_bind, PMF.bind_map, privateSimulate_query_bind, Function.comp_def,
          Fin.cons_zero, Fin.tail_cons]
        refine congrArg (P.bind ·) (funext fun s => ?_)
        rw [PMF.bind_comm]
      rw [hbind]
      refine (PMF.toOuterMeasure_bind_failure_le _ _ (possible φ) _ (↑n * β) fun a _ ha => ?_).trans
        ?_
      · exact ih a fun _ hh => hgood (Set.mem_biUnion ha hh)
      · calc (P.bind fun s => privateEmpirical hε φ s).toOuterMeasure (possible φ)ᶜ + ↑n * β
            ≤ β + ↑n * β := add_le_add (hP φ) le_rfl
          _ = ↑(n + 1) * β := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- **Private SQ simulation disagreement tail**: if `A` learns `C` under `D` with tolerance `τ` and
error `ε_err` using at most `q` queries, then running `privateSimulate hε_dp q` on `q` independent
blocks of `m > 0` examples of `c ∈ C` yields a hypothesis of disagreement above `ε_err` with
probability at most `q * (2 exp (-m τ² / 8) + 2 exp (-ε_dp (m τ / 4 - 1 / 2)))`. -/
theorem toOuterMeasure_lt_disagreement_privateSimulate_le [Fintype X] {A : Algorithm X} {D : PMF X}
    {C : ConceptClass X Bool} {τ ε_err : ℝ} (hA : Learns A D C τ ε_err) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {c : X → Bool} (hc : c ∈ C) {m : ℕ} (hm : 0 < m)
    {ε_dp : ℝ} (hε_dp : 0 < ε_dp) :
    ((PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => labelled D c).bind
      fun b => privateSimulate hε_dp q b A).toOuterMeasure
        {h | ε_err < disagreement D c h} ≤
      q * (ENNReal.ofReal (2 * Real.exp (-(m * τ ^ 2) / 8)) +
        ENNReal.ofReal (2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2)))) := by
  have h := toOuterMeasure_privateSimulate_notMem_le hε_dp hq
    (good := {h | disagreement D c h ≤ ε_err}) (hA.2 c hc)
    (PMF.pi fun _ : Fin m => labelled D c) fun φ =>
      toOuterMeasure_privateEmpirical_notMem_valid_le D c hm hε_dp φ hA.1
  simpa only [Set.mem_ofPred_eq, not_le] using h

private theorem lintegral_toOuterMeasure_eq_bind_map {Ω S R : Type*} [MeasurableSpace Ω]
    (Q : PMF Ω) (P : PMF S) (f : Ω → S → R) (E : Set R)
    (hmeas : Measurable fun ω => P.toOuterMeasure {s | f ω s ∈ E}) :
    ∫⁻ ω, P.toOuterMeasure {s | f ω s ∈ E} ∂Q.toMeasure =
      (P.bind fun s => Q.map fun ω => f ω s).toOuterMeasure E := by
  classical
  rw [Q.lintegral_toMeasure hmeas, PMF.toOuterMeasure_bind_apply]
  have h1 : ∀ ω, P.toOuterMeasure {s | f ω s ∈ E} = ∑' s, if f ω s ∈ E then P s else 0 := fun ω =>
    by rw [PMF.toOuterMeasure_apply]; exact tsum_congr fun s => by simp [Set.indicator_apply]
  have h2 : ∀ s, (Q.map fun ω => f ω s).toOuterMeasure E =
      ∑' ω, if f ω s ∈ E then Q ω else 0 := fun s => by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    exact tsum_congr fun ω => by simp [Set.indicator_apply]
  simp_rw [h1, h2, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun s => tsum_congr fun ω => ?_
  split_ifs <;> simp [mul_comm]

/-- **Explicit randomized PAC error bound for `privateSimulateLearnerDet`**: under the discrete
Laplace noise law `privateSQNoise hε_dp q` on `Ω = Fin q → ℤ` (with discrete `MeasurableSpace ⊤`),
for every `μ ∈ realizable D C` the expected PAC excess-error failure probability of
`privateSimulateLearnerDet A q m` is at most `δ_conf` whenever
`q * (2 exp (-m τ² / 8) + 2 exp (-ε_dp (m τ / 4 - 1 / 2))) ≤ δ_conf`. -/
theorem privateSimulateLearner_error_bound [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Algorithm X} {D : PMF X} {C : ConceptClass X Bool}
    {τ : ℝ} {ε_err δ_conf : Set.Ioo (0 : ℝ≥0) 1} (hA : Learns A D C τ ε_err.val) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {m : ℕ} {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (hm : q * (2 * Real.exp (-(m * τ ^ 2) / 8) +
      2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2))) ≤ δ_conf.val)
    (μ : Measure (X × Bool)) [IsProbabilityMeasure μ] (hμ : μ ∈ realizable D C) :
    @AEMeasurable (Fin q → ℤ) ℝ≥0∞ _ ⊤
      (fun noise => (Measure.pi fun _ : Fin (q * m) => μ)
        {S : LabeledSample X Bool (q * m) |
          optimalError μ C + ↑ε_err.val < error μ (privateSimulateLearnerDet A q m noise S)})
      (@PMF.toMeasure (Fin q → ℤ) ⊤ (privateSQNoise hε_dp q)) ∧
    @lintegral (Fin q → ℤ) ⊤ (@PMF.toMeasure (Fin q → ℤ) ⊤ (privateSQNoise hε_dp q))
      (fun noise => (Measure.pi fun _ : Fin (q * m) => μ)
        {S : LabeledSample X Bool (q * m) |
          optimalError μ C + ↑ε_err.val < error μ (privateSimulateLearnerDet A q m noise S)}) ≤
      ↑δ_conf.val := by
  refine ⟨(@measurable_from_top (Fin q → ℤ) ℝ≥0∞ _ _).aemeasurable, ?_⟩
  obtain ⟨c, hc, rfl⟩ := hμ
  have hopt : optimalError (labelled D c).toMeasure C = 0 :=
    le_antisymm ((iInf₂_le c hc).trans (by simp [error_labelled, disagreement])) zero_le
  have hpoint (noise : Fin q → ℤ) :
      (Measure.pi fun _ : Fin (q * m) => (labelled D c).toMeasure)
        {S | optimalError (labelled D c).toMeasure C + ↑ε_err.val <
          error (labelled D c).toMeasure (privateSimulateLearnerDet A q m noise S)} ≤
      (PMF.pi fun _ : Fin (q * m) => labelled D c).toOuterMeasure
        {S | (ε_err.val : ℝ) < disagreement D c (privateSimulateLearnerDet A q m noise S)} := by
    rw [← PMF.toMeasure_pi,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ ((Set.to_countable _).measurableSet)]
    refine measure_mono fun S hS => ?_
    simp only [Set.mem_ofPred_eq, hopt, zero_add, error_labelled] at hS
    ennreal_to_real using hS
  have hreidx :
      ((PMF.pi fun _ : Fin (q * m) => labelled D c).bind fun S =>
        privateSimulateLearner A q m hε_dp S) =
      (PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => labelled D c).bind fun b =>
        privateSimulate hε_dp q b A := by
    rw [← PMF.pi_map_finProdFinEquiv (labelled D c) q m, PMF.bind_map]
    rfl
  calc @lintegral (Fin q → ℤ) ⊤ (@PMF.toMeasure (Fin q → ℤ) ⊤ (privateSQNoise hε_dp q))
        (fun noise => (Measure.pi fun _ : Fin (q * m) => (labelled D c).toMeasure)
          {S | optimalError (labelled D c).toMeasure C + ↑ε_err.val <
            error (labelled D c).toMeasure (privateSimulateLearnerDet A q m noise S)})
      ≤ @lintegral (Fin q → ℤ) ⊤ (@PMF.toMeasure (Fin q → ℤ) ⊤ (privateSQNoise hε_dp q))
        (fun noise => (PMF.pi fun _ : Fin (q * m) => labelled D c).toOuterMeasure
          {S | (ε_err.val : ℝ) < disagreement D c (privateSimulateLearnerDet A q m noise S)}) :=
        @lintegral_mono (Fin q → ℤ) ⊤ _ _ _ hpoint
    _ = ((PMF.pi fun _ : Fin (q * m) => labelled D c).bind fun S =>
          privateSimulateLearner A q m hε_dp S).toOuterMeasure
          {h | (ε_err.val : ℝ) < disagreement D c h} :=
        @lintegral_toOuterMeasure_eq_bind_map (Fin q → ℤ) _ _ ⊤ (privateSQNoise hε_dp q)
          (PMF.pi fun _ : Fin (q * m) => labelled D c) (privateSimulateLearnerDet A q m)
          {h | (ε_err.val : ℝ) < disagreement D c h}
          (@measurable_from_top (Fin q → ℤ) ℝ≥0∞ _ _)
    _ = ((PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => labelled D c).bind fun b =>
          privateSimulate hε_dp q b A).toOuterMeasure
          {h | (ε_err.val : ℝ) < disagreement D c h} := by rw [hreidx]
    _ ≤ q * (ENNReal.ofReal (2 * Real.exp (-(m * τ ^ 2) / 8)) +
          ENNReal.ofReal (2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2)))) := by
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · have h0 := toOuterMeasure_privateSimulate_notMem_le hε_dp hq
            (good := {h | disagreement D c h ≤ (ε_err.val : ℝ)}) (hA.2 c hc)
            (PMF.pi fun _ : Fin m => labelled D c) fun _ => PMF.toOuterMeasure_le_one _ _
          simpa only [Set.mem_ofPred_eq, not_le, Nat.cast_zero, zero_mul] using h0
        have hm0 : 0 < m := by
          by_contra! hm0
          rw [Nat.le_zero.mp hm0] at hm
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
          have hδ1 : (δ_conf.val : ℝ) < 1 := δ_conf.property.2
          have hexp2 : 0 < Real.exp (-ε_dp * (0 - 1 / 2)) := Real.exp_pos _
          simp only [Nat.cast_zero, zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one] at hm
          nlinarith
        exact toOuterMeasure_lt_disagreement_privateSimulate_le hA hq hc hm0 hε_dp
    _ ≤ ↑δ_conf.val := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ennreal_to_real using hm

/-- **Private statistical query learning** ([Vadhan2016, §8.2, Theorem 8.4]): if `A` learns `C`
under `D` from at most `q` statistical queries of tolerance `τ ≥ 0` with error `ε_err`, and
`q * (2 exp (-m τ² / 8) + 2 exp (-ε_dp (m τ / 4 - 1 / 2))) ≤ δ_conf`, then
`privateSimulateLearner A q m hε_dp` is `(ε_dp, 0)`-differentially private (with valid budget) and
witnesses randomized `(ε_err, δ_conf)`-PAC learning for `realizable D C` from `q * m` examples. -/
theorem isRPACLearnerFor_of_privateSimulate [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Algorithm X} {D : PMF X} {C : ConceptClass X Bool}
    {τ : ℝ} {ε_err δ_conf : Set.Ioo (0 : ℝ≥0) 1} (hA : Learns A D C τ ε_err.val) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {m : ℕ} {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (hm : q * (2 * Real.exp (-(m * τ ^ 2) / 8) +
      2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2))) ≤ δ_conf.val) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent
      (privateSimulateLearner A q m hε_dp) ε_dp 0 ∧
    IsRPACLearnerFor.{0, 0, 0} (q * m) ε_err δ_conf C (realizable D C) := by
  refine ⟨differentiallyPrivateWithValidBudget_privateSimulateLearner A q m hε_dp, ?_⟩
  exact ⟨Fin q → ℤ, ⊤, @PMF.toMeasure (Fin q → ℤ) ⊤ (privateSQNoise hε_dp q),
    @PMF.toMeasure.isProbabilityMeasure (Fin q → ℤ) ⊤ (privateSQNoise hε_dp q),
    privateSimulateLearnerDet A q m,
    fun μ _ hμ => privateSimulateLearner_error_bound hA hq hε_dp hm μ hμ⟩

/-- **Explicit finite-sample private SQ learning** ([Vadhan2016, §8.2, Theorem 8.4]): for positive
tolerance `τ > 0` and privacy parameter `ε_dp > 0`, choosing block size
`m ≥ max (8 log (4 q / δ_conf) / τ², 4 (log (4 q / δ_conf) / ε_dp + 1 / 2) / τ)` guarantees both
pure `(ε_dp, 0)`-differential privacy and `(ε_err, δ_conf)`-randomized PAC learning from `q * m`
labelled examples. -/
theorem privateSimulate_of_sampleSize [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Algorithm X} {D : PMF X} {C : ConceptClass X Bool}
    {τ : ℝ} (hτ : 0 < τ) {ε_err δ_conf : Set.Ioo (0 : ℝ≥0) 1} (hA : Learns A D C τ ε_err.val)
    {q : ℕ} (hq : OracleComp.IsQueryBounded A q) {m : ℕ} {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (hm_stat : 8 * Real.log (4 * q / δ_conf.val) / τ ^ 2 ≤ m)
    (hm_dp : 4 * (Real.log (4 * q / δ_conf.val) / ε_dp + 1 / 2) / τ ≤ m) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent
      (privateSimulateLearner A q m hε_dp) ε_dp 0 ∧
    IsRPACLearnerFor.{0, 0, 0} (q * m) ε_err δ_conf C (realizable D C) := by
  refine isRPACLearnerFor_of_privateSimulate hA hq hε_dp ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp
  set δR : ℝ := (δ_conf.val : ℝ)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hδ0 : 0 < δR := δ_conf.property.1
  have hratio : 0 < 4 * (q : ℝ) / δR := by positivity
  have hexp1 : Real.exp (-(m * τ ^ 2) / 8) ≤ δR / (4 * q) := by
    have hle : Real.log (4 * q / δR) ≤ (m : ℝ) * τ ^ 2 / 8 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < τ ^ 2)).mp hm_stat
      linarith
    calc Real.exp (-(m * τ ^ 2) / 8)
        ≤ Real.exp (-Real.log (4 * q / δR)) := Real.exp_le_exp.mpr (by linarith)
      _ = (4 * (q : ℝ) / δR)⁻¹ := by rw [Real.exp_neg, Real.exp_log hratio]
      _ = δR / (4 * q) := by field_simp
  have hexp2 : Real.exp (-ε_dp * (m * τ / 4 - 1 / 2)) ≤ δR / (4 * q) := by
    have hle1 : Real.log (4 * q / δR) / ε_dp ≤ (m : ℝ) * τ / 4 - 1 / 2 := by
      have := (div_le_iff₀ hτ).mp hm_dp
      linarith
    have hle2 : Real.log (4 * q / δR) ≤ ε_dp * ((m : ℝ) * τ / 4 - 1 / 2) := by
      have := (div_le_iff₀ hε_dp).mp hle1
      linarith
    calc Real.exp (-ε_dp * (m * τ / 4 - 1 / 2))
        ≤ Real.exp (-Real.log (4 * q / δR)) := Real.exp_le_exp.mpr (by linarith)
      _ = (4 * (q : ℝ) / δR)⁻¹ := by rw [Real.exp_neg, Real.exp_log hratio]
      _ = δR / (4 * q) := by field_simp
  calc (q : ℝ) * (2 * Real.exp (-(m * τ ^ 2) / 8) +
        2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2)))
      ≤ q * (2 * (δR / (4 * q)) + 2 * (δR / (4 * q))) := by gcongr
    _ = δR := by field_simp; ring

end Cslib.Privacy
