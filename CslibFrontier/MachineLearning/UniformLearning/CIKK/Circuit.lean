/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.PPoly
public import CslibFrontier.MachineLearning.UniformLearning.NonadaptiveCircuit
import CslibFrontier.Computability.Circuit.Boolean.AtLeast
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DirectProduct.Complexity
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.GLAmpDecode
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.AmpGeneratorDeMorgan
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Circuit
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Adaptive Circuit Size Bounds for the CIKK Learner

This module establishes `QueryLearner.HasCircuit` bounds for the three stages of the CIKK learner
(`nwLearner`, `ampLearner`, and exposed best-of-`k` selection `bestOfCircuit`), yielding an
explicit non-adaptive circuit complexity bound and learning guarantee for `cikkCircuitLearner`.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.ampCircuitBound`: explicit circuit size bound for
  `ampLearner`.
* `Cslib.MachineLearning.UniformLearning.agreeCountCircuit`: exposed empirical agreement
  count on a sample.
* `Cslib.MachineLearning.UniformLearning.selectBestCircuit`: exposed first-maximizer
  selection index.
* `Cslib.MachineLearning.UniformLearning.bestOfCircuit`: best-of-`k` selection query
  learner with exposed agreement-count selection.
* `Cslib.MachineLearning.UniformLearning.bestOfCircuitBound`: explicit circuit size bound
  for `bestOfCircuit`.
* `Cslib.MachineLearning.UniformLearning.cikkCircuitLearner`: three-stage CIKK learner
  using `bestOfCircuit`.

## Main results

* `Cslib.MachineLearning.UniformLearning.hasCircuit_nwLearner`: `nwLearner` is a
  non-adaptive circuit learner.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_ampLearner`: `ampLearner` preserves
  `HasCircuit`.
* `Cslib.MachineLearning.UniformLearning.learns_bestOfCircuit_of_success`: confidence
  boosting for `bestOfCircuit`.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_bestOfCircuit`: `bestOfCircuit`
  preserves `HasCircuit`.
* `Cslib.MachineLearning.UniformLearning.learns_cikkCircuitLearner_of_lt_complexity`:
  learning guarantee for `cikkCircuitLearner` from a dense useful property.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_cikkCircuitLearner_two_pow`:
  closed-form non-adaptive query and circuit size bound for `cikkCircuitLearner`.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.DirectProduct
open Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson Cslib.MachineLearning.UniformLearning
open Cslib.Probability MeasureTheory Finset

/-! ### Stage 1: `nwLearner` has a small non-adaptive circuit -/

/-- **Non-adaptive circuit bound for `nwLearner`**: on every trial `t`, the Nisan–Wigderson
reconstruction queries at most `m * 2 ^ a` fixed points and computes its hypothesis from the
answers and input with a De Morgan circuit of size at most
`complexity(test) + m * (2 ^ a * (2 * a + 3) + 1) + 1`. -/
theorem hasCircuit_nwLearner {ℓ n a m : ℕ} (D : Design ℓ n a m) (test : BooleanFunction m) :
    (nwLearner D test).HasCircuit (m * 2 ^ a)
      (complexity interpretation (single test) + m * (2 ^ a * (2 * a + 3) + 1) + 1) := by
  intro t
  have hlen := length_trialPoints_le D t
  obtain ⟨F, hF_comp, hF_eval⟩ := complexity_trialGuess_answers_le D test t hlen
  let pts : Fin (m * 2 ^ a) → BitString n := fun i =>
    if hi : i.val < (trialPoints D t).length then (trialPoints D t)[i.val] else fun _ => false
  refine ⟨pts, F, hF_comp, fun f x => ?_⟩
  rw [eval_nwLearner]
  refine hF_eval f (fun i => f (pts i)) (fun i hi => ?_) x
  simp [pts, hi]

/-! ### Stage 2: `ampLearner` preserves `HasCircuit` -/

/-- Explicit circuit size bound for `ampLearner A s m K` given `A.HasCircuit q S`. -/
@[expose] def ampCircuitBound (k q S s m K : ℕ) : ℕ :=
  m * (s + 1) *
    (2 * ((2 ^ K - 1) * (q * (4 * k + 1) + S + 1) +
      (4 + 2 * (2 ^ K - 1) * (2 ^ K + 1))) + 10) + 1

/-- Circuit complexity of computing the inner product `v ⬝ᵥ mask` of a `k`-bit subvector of an
`N`-bit input against a fixed `mask : BitString k`. -/
private theorem complexity_dotProduct_const_le {N k : ℕ} (idx : Fin k → Fin N)
    (mask : BitString k) :
    complexity interpretation
        (single fun w : BitString N => (fun r => w (idx r)) ⬝ᵥ mask) ≤ 4 * k + 1 := by
  classical
  let active : Finset (Fin k) := Finset.univ.filter fun r => mask r = true
  have hsyn := Synthesis.sum (s := inputs N) active (fun r w => w (idx r)) (fun _ => 0)
    fun r _ => Synthesis.of_mem ⟨idx r, rfl⟩
  have hfun : (fun w : BitString N => ∑ r ∈ active, w (idx r)) =
      fun w => (fun r => w (idx r)) ⬝ᵥ mask := by
    funext w
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => mask r = true)]
    have h0 : ∑ r ∈ Finset.univ.filter (fun r => ¬(mask r = true)), w (idx r) * mask r = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hf : mask r = false := Bool.eq_false_iff.2 (Finset.mem_filter.1 hr).2
        rw [hf]
        cases w (idx r) <;> rfl
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have ht : mask r = true := (Finset.mem_filter.1 hr).2
    rw [ht]
    cases w (idx r) <;> rfl
  rw [hfun] at hsyn
  refine hsyn.complexity_le.trans ?_
  simp only [zero_add, Finset.sum_const, smul_eq_mul]
  have hcard : #active ≤ k := (Finset.card_le_univ active).trans_eq (Fintype.card_fin k)
  omega

/-- **Non-adaptive circuit preservation for `ampLearner`**: if `A` has a non-adaptive circuit of
size `S` making `q` queries to `glAmp f k`, then `ampLearner A s m K` has a non-adaptive circuit
of size `ampCircuitBound k q S s m K` making `q * k` queries to `f`. -/
theorem hasCircuit_ampLearner {n k q S s m K : ℕ} {Ω : Type*}
    {A : QueryLearner (Fin (k * n + k)) Ω} (hA : A.HasCircuit q S) :
    (ampLearner A s m K).HasCircuit (q * k) (ampCircuitBound k q S s m K) := by
  rintro ⟨ω, ⟨masks, guess⟩, P, b₀, v⟩
  obtain ⟨ptsA, FA, hFA_comp, hFA_eval⟩ := hA ω
  let pts : Fin (q * k) → BitString n := fun p =>
    let ij := finProdFinEquiv.symm p
    BitString.block (fun a => ptsA ij.1 (Fin.castAdd k a)) ij.2
  let ansMap (w : BitString (q * k)) : BitString q := fun i =>
    (fun r : Fin k => w (finProdFinEquiv (i, r))) ⬝ᵥ
      (fun r : Fin k => ptsA i (Fin.natAdd (k * n) r))
  have hansMap_eval (f : BooleanFunction n) (i : Fin q) :
      ansMap (fun p => f (pts p)) i = glAmp f k (ptsA i) := by
    simp only [ansMap, pts, glAmp, Equiv.symm_apply_apply]
  have hansMap_comp : complexity interpretation ansMap ≤ q * (4 * k + 1) := by
    refine (complexity_pi_le (I := interpretation) (fun i w => ansMap w i)).trans ?_
    calc ∑ i : Fin q, complexity interpretation (single fun w => ansMap w i)
        ≤ ∑ _i : Fin q, (4 * k + 1) :=
          Finset.sum_le_sum fun i _ =>
            complexity_dotProduct_const_le (fun r => finProdFinEquiv (i, r)) _
      _ = q * (4 * k + 1) := by simp
  let Fgl : BooleanFunction (q * k + (k * n + k)) := fun wy =>
    FA (Fin.append (ansMap (fun p => wy (Fin.castAdd (k * n + k) p)))
      (fun a => wy (Fin.natAdd (q * k) a)))
  have hFgl_comp : complexity interpretation (single Fgl) ≤ q * (4 * k + 1) + S := by
    have hcomp_eq : single Fgl = single FA ∘ fun wy : BitString (q * k + (k * n + k)) =>
        Fin.append (ansMap (fun p => wy (Fin.castAdd (k * n + k) p)))
          (fun a => wy (Fin.natAdd (q * k) a)) := rfl
    rw [hcomp_eq]
    refine (complexity_comp_le (I := interpretation) _ _).trans ?_
    have hleft : complexity interpretation (fun wy : BitString (q * k + (k * n + k)) =>
        ansMap (fun p => wy (Fin.castAdd (k * n + k) p))) ≤ q * (4 * k + 1) := by
      have h1 := complexity_comp_le (I := interpretation)
        (fun wy : BitString (q * k + (k * n + k)) => wy ∘ Fin.castAdd (k * n + k)) ansMap
      rw [complexity_wiring, zero_add] at h1
      exact h1.trans hansMap_comp
    have hright : complexity interpretation (fun wy : BitString (q * k + (k * n + k)) =>
        fun a : Fin (k * n + k) => wy (Fin.natAdd (q * k) a)) = 0 :=
      complexity_wiring (Fin.natAdd (q * k))
    have happ := complexity_append_le (I := interpretation)
      (fun wy : BitString (q * k + (k * n + k)) =>
        ansMap (fun p => wy (Fin.castAdd (k * n + k) p)))
      (fun wy : BitString (q * k + (k * n + k)) =>
        fun a : Fin (k * n + k) => wy (Fin.natAdd (q * k) a))
    rw [hright, add_zero] at happ
    exact Nat.add_le_add (happ.trans hleft) hFA_comp
  let C' (w : BitString (q * k)) (y : Fin k → BitString n) : BitString k :=
    glAmpCandidate (fun u => Fgl (Fin.append w u)) masks guess y
  have hC'_comp : ∀ j : Fin k,
      complexity interpretation (single fun wy : BitString (q * k + k * n) =>
        C' (fun i => wy (Fin.castAdd (k * n) i))
          (BitString.block fun i => wy (Fin.natAdd (q * k) i)) j) ≤
      (2 ^ K - 1) * (q * (4 * k + 1) + S + 1) + (4 + 2 * (2 ^ K - 1) * (2 ^ K + 1)) := fun j =>
    complexity_glAmpCandidate_answers_apply_le hFgl_comp masks guess j
  let Famp : BooleanFunction (q * k + n) := fun wx =>
    dpDecode (C' fun i => wx (Fin.castAdd n i)) false (P : Finset (Fin k)) b₀ v
      fun i => wx (Fin.natAdd (q * k) i)
  have hFamp_comp : complexity interpretation (single Famp) ≤ ampCircuitBound k q S s m K := by
    have hP : #(P : Finset (Fin k)) = s := (Finset.mem_powersetCard.1 P.property).2
    have h := complexity_dpDecode_answers_le C' false (P : Finset (Fin k)) b₀ v hC'_comp
    rw [hP] at h
    exact h
  refine ⟨pts, Famp, hFamp_comp, fun f x => ?_⟩
  rw [eval_ampLearner]
  have hpred : (A ω).eval (glAmp f k) = fun u => Fgl (Fin.append (fun p => f (pts p)) u) := by
    funext u
    rw [hFA_eval]
    simp only [Fgl, Fin.append_left, Fin.append_right]
    congr 1
    funext idx
    refine Fin.addCases (fun i => ?_) (fun a => ?_) idx
    · simp only [Fin.append_left, hansMap_eval]
    · simp only [Fin.append_right]
  simp only [Famp, C', Fin.append_left, Fin.append_right, hpred]

/-! ### Stage 3: Exposed `bestOfCircuit` selection and circuit preservation -/

/-- Number of sample points `x i` at which hypothesis `h` agrees with target `g`. -/
@[expose] def agreeCountCircuit {ι : Type*} {t : ℕ} (g h : (ι → Bool) → Bool)
    (x : Fin t → ι → Bool) : ℕ :=
  (Finset.univ.filter fun i => h (x i) = g (x i)).card

/-- First index in `Fin k` maximizing `agreeCountCircuit g (hs j) x`. -/
@[expose] def selectBestCircuit {ι : Type*} {k t : ℕ} [NeZero k] (g : (ι → Bool) → Bool)
    (hs : Fin k → (ι → Bool) → Bool) (x : Fin t → ι → Bool) : Fin k :=
  ((List.finRange k).argmax fun j => agreeCountCircuit g (hs j) x).getD 0

private theorem agreeCountCircuit_le_selectBestCircuit {ι : Type*} {k t : ℕ} [NeZero k]
    (g : (ι → Bool) → Bool) (hs : Fin k → (ι → Bool) → Bool) (x : Fin t → ι → Bool)
    (j : Fin k) :
    agreeCountCircuit g (hs j) x ≤
      agreeCountCircuit g (hs (selectBestCircuit g hs x)) x := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1
    (mt List.argmax_eq_none.1 (List.ne_nil_of_mem (List.mem_finRange j)) :
      (List.finRange k).argmax (fun j => agreeCountCircuit g (hs j) x) ≠ none)
  rw [selectBestCircuit, hm, Option.getD_some]
  exact List.le_of_mem_argmax (List.mem_finRange j) hm

private theorem selectBestCircuit_congr {ι : Type*} {k t : ℕ} [NeZero k]
    {g g' : (ι → Bool) → Bool} (hs : Fin k → (ι → Bool) → Bool)
    (x : Fin t → ι → Bool) (h : ∀ i, g (x i) = g' (x i)) :
    selectBestCircuit g hs x = selectBestCircuit g' hs x := by
  simp only [selectBestCircuit, agreeCountCircuit, h]

/-- Best-of-`k` selection query learner using transparent empirical-agreement selection. -/
def bestOfCircuit {ι Ω : Type*} [Fintype ι] (A : QueryLearner ι Ω) (k t : ℕ) [NeZero k] :
    QueryLearner ι ((Fin k → Ω) × (Fin t → ι → Bool)) := fun s =>
  (DecisionTree.seqFin fun j => A (s.1 j)).bind fun hs =>
    DecisionTree.queryAll (fun g => hs (selectBestCircuit g hs s.2)) (List.ofFn s.2) fun _ => false

/-- Evaluation formula for `bestOfCircuit`. -/
theorem eval_bestOfCircuit {ι Ω : Type*} [Fintype ι] (A : QueryLearner ι Ω) (k t : ℕ) [NeZero k]
    (f : (ι → Bool) → Bool) (ω : Fin k → Ω) (x : Fin t → ι → Bool) :
    (bestOfCircuit A k t (ω, x)).eval f =
      (A (ω (selectBestCircuit f (fun j => (A (ω j)).eval f) x))).eval f := by
  simp only [bestOfCircuit, DecisionTree.eval_bind, DecisionTree.eval_seqFin,
    DecisionTree.eval_queryAll]
  refine congrArg (fun j => (A (ω j)).eval f) ?_
  exact selectBestCircuit_congr _ _ fun i => ite_eq_left (List.mem_ofFn.2 ⟨i, rfl⟩)

/-- Seed distribution for `bestOfCircuit`: `k` independent seeds from `μ` and `t` uniform sample
points. -/
@[expose] noncomputable def bestOfCircuitSeed {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF Ω) (k t : ℕ) :
    PMF ((Fin k → Ω) × (Fin t → ι → Bool)) :=
  (PMF.iid μ k).bind fun ω => (PMF.uniformOfFintype (Fin t → ι → Bool)).map (ω, ·)

private theorem sum_uniform_agree_circuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f h : (ι → Bool) → Bool) :
    ∑ a, ((PMF.uniformOfFintype (ι → Bool)) a).toReal * (if h a = f a then 1 else 0) =
      1 - uniformError f h := by
  have h2 := PMF.toOuterMeasure_toReal_add_compl (PMF.uniformOfFintype (ι → Bool))
    {a | h a = f a}
  change ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {a | h a = f a}).toReal +
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {a | h a ≠ f a}).toReal = 1 at h2
  rw [toOuterMeasure_uniformOfFintype_ne, ENNReal.toReal_ofReal (uniformError_nonneg f h)] at h2
  have h4 : ∑ a, ((PMF.uniformOfFintype (ι → Bool)) a).toReal * (if h a = f a then 1 else 0) =
      ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {a | h a = f a}).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun a _ => by by_cases ha : h a = f a <;> simp [ha]
  linarith

private theorem toOuterMeasure_agreeCountCircuit_dev_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (f h : (ι → Bool) → Bool) {θ : ℝ} (hθ : 0 ≤ θ) :
    (PMF.uniformOfFintype (Fin t → ι → Bool)).toOuterMeasure
      {x | (t : ℝ) * θ ≤ |(agreeCountCircuit f h x : ℝ) - t * (1 - uniformError f h)|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t * θ ^ 2)) := by
  rw [← PMF.pi_uniformOfFintype (ι := Fin t) (α := fun _ => ι → Bool)]
  have hsum : ∀ x : Fin t → ι → Bool,
      (∑ i, if h (x i) = f (x i) then (1 : ℝ) else 0) = agreeCountCircuit f h x := fun x => by
    rw [agreeCountCircuit, Finset.natCast_card_filter]
  have hH := PMF.pi_sum_abs_sub_mean_ge_card_mul
    (fun _ : Fin t => PMF.uniformOfFintype (ι → Bool))
    (fun _ a => if h a = f a then (1 : ℝ) else 0)
    (fun _ a _ => by split_ifs <;> norm_num) hθ
  simp only [Fintype.card_fin, hsum, sum_uniform_agree_circuit, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hH
  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)).2 hH

/-- Confidence bound for `bestOfCircuit`. -/
theorem learns_bestOfCircuit {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {k t : ℕ} [NeZero k]
    {A : QueryLearner ι Ω} {μ : PMF Ω} {C : Set ((ι → Bool) → Bool)}
    {ε δ θ : ℝ} (hA : A.Learns μ C ε δ) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) :
    (bestOfCircuit A k t).Learns (bestOfCircuitSeed μ k t) C (ε + 2 * θ)
      (δ ^ k + 2 * k * Real.exp (-2 * t * θ ^ 2)) := by
  rw [QueryLearner.learns_iff]
  intro f hf
  let pre : Set (Fin k → Ω) := {ω | ∃ j, uniformError f ((A (ω j)).eval f) ≤ ε}
  have hpre : (PMF.iid μ k).toOuterMeasure preᶜ ≤ ENNReal.ofReal (δ ^ k) := by
    have hc : preᶜ = {ω : Fin k → Ω | ∀ i, ω i ∈ {a | ε < uniformError f ((A a).eval f)}} := by
      ext ω; simp [pre]
    rw [hc, PMF.toOuterMeasure_iid_forall, ENNReal.ofReal_pow hδ]
    gcongr
    exact QueryLearner.learns_iff.1 hA f hf
  have hstep : ∀ ω ∈ (PMF.iid μ k).support, ω ∈ pre →
      ((PMF.uniformOfFintype (Fin t → ι → Bool)).map (ω, ·)).toOuterMeasure
        {s | ε + 2 * θ < uniformError f ((bestOfCircuit A k t s).eval f)} ≤
        ENNReal.ofReal (2 * k * Real.exp (-2 * t * θ ^ 2)) := by
    rintro ω - ⟨j₀, hj₀⟩
    let hs : Fin k → (ι → Bool) → Bool := fun j => (A (ω j)).eval f
    let E (j : Fin k) : Set (Fin t → ι → Bool) :=
      {x | (t : ℝ) * θ ≤ |(agreeCountCircuit f (hs j) x : ℝ) - t * (1 - uniformError f (hs j))|}
    have hsub : (fun x => (ω, x)) ⁻¹'
        {s | ε + 2 * θ < uniformError f ((bestOfCircuit A k t s).eval f)} ⊆ ⋃ j, E j := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval_bestOfCircuit] at hx
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists, E, Set.mem_ofPred_eq, not_le] at hnot
      have h1 := abs_lt.1 (hnot (selectBestCircuit f hs x))
      have h2 := abs_lt.1 (hnot j₀)
      have hle : (agreeCountCircuit f (hs j₀) x : ℝ) ≤
          agreeCountCircuit f (hs (selectBestCircuit f hs x)) x := by
        exact_mod_cast agreeCountCircuit_le_selectBestCircuit f hs x j₀
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have h3 := mul_le_mul_of_nonneg_left hj₀ ht
      have h4 : (t : ℝ) * uniformError f (hs (selectBestCircuit f hs x)) < t * (ε + 2 * θ) := by
        linarith
      linarith [lt_of_mul_lt_mul_left h4 ht]
    rw [PMF.toOuterMeasure_map_apply]
    calc _ ≤ (PMF.uniformOfFintype (Fin t → ι → Bool)).toOuterMeasure (⋃ j, E j) :=
          measure_mono hsub
      _ ≤ ∑ j, (PMF.uniformOfFintype (Fin t → ι → Bool)).toOuterMeasure (E j) :=
          measure_iUnion_fintype_le _ _
      _ ≤ k • ENNReal.ofReal (2 * Real.exp (-2 * t * θ ^ 2)) :=
          (Finset.sum_le_card_nsmul _ _ _ fun j _ =>
            toOuterMeasure_agreeCountCircuit_dev_le f (hs j) hθ).trans_eq (by rw [Finset.card_univ,
              Fintype.card_fin])
      _ = _ := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        congr 1; ring
  simp only [bestOfCircuitSeed]
  calc _ ≤ (PMF.iid μ k).toOuterMeasure preᶜ +
        ENNReal.ofReal (2 * k * Real.exp (-2 * t * θ ^ 2)) :=
        PMF.toOuterMeasure_bind_failure_le _ _ pre _ _ hstep
    _ ≤ ENNReal.ofReal (δ ^ k) + ENNReal.ofReal (2 * k * Real.exp (-2 * t * θ ^ 2)) := by gcongr
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- Confidence boosting for `bestOfCircuit` from success probability `p`. -/
theorem learns_bestOfCircuit_of_success {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {k t : ℕ}
    [NeZero k] {A : QueryLearner ι Ω} {μ : PMF Ω}
    {C : Set ((ι → Bool) → Bool)} {ε p θ η : ℝ}
    (hA : A.Learns μ C ε (1 - p)) (hp : p ≤ 1) (hθ : 0 ≤ θ) (hη : 0 < η)
    (hk : Real.log (2 / η) ≤ p * k) (ht : Real.log (4 * k / η) ≤ 2 * t * θ ^ 2) :
    (bestOfCircuit A k t).Learns (bestOfCircuitSeed μ k t) C (ε + 2 * θ) η := by
  refine (learns_bestOfCircuit hA (by linarith) hθ).mono le_rfl le_rfl ?_
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have h1 : (1 - p) ^ k ≤ η / 2 := by
    calc (1 - p) ^ k ≤ Real.exp (-Real.log (2 / η)) :=
          Real.one_sub_pow_le_exp hp (by linarith)
      _ = η / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have h3 : 2 * k * Real.exp (-2 * t * θ ^ 2) ≤ η / 2 := by
    rw [show -2 * t * θ ^ 2 = -(1 * (2 * t * θ ^ 2)) by ring]
    exact Real.mul_exp_neg_le_of_log le_rfl (by positivity) one_pos (by positivity)
      (by rwa [div_one, show 2 * (k : ℝ) / (η / 2) = 4 * k / η by ring])
  linarith

/-- Explicit circuit size bound for `bestOfCircuit A k t` given `A.HasCircuit q S`. -/
@[expose] def bestOfCircuitBound (k t S : ℕ) : ℕ :=
  let cThr := t * (S + 7) + (2 + t * (2 * (t + 2)))
  let cLe := (t + 1) * (2 * cThr + 3) + 1
  let cWin := k * (cLe + 2) + 1
  k * (cWin + S + 2) + 1

/-- Tie-breaking characterization of `selectBestCircuit`: `j` is the selected index iff it has
maximal agreement count and strictly beats every earlier index `j' < j`. -/
private theorem selectBestCircuit_eq_iff {ι : Type*} {k t : ℕ} [NeZero k] (g : (ι → Bool) → Bool)
    (hs : Fin k → (ι → Bool) → Bool) (sample : Fin t → ι → Bool) (j : Fin k) :
    selectBestCircuit g hs sample = j ↔
      ∀ j' : Fin k,
        if j'.val < j.val then
          agreeCountCircuit g (hs j') sample < agreeCountCircuit g (hs j) sample
        else
          agreeCountCircuit g (hs j') sample ≤ agreeCountCircuit g (hs j) sample := by
  have hne : (List.finRange k).argmax (fun a => agreeCountCircuit g (hs a) sample) ≠ none :=
    mt List.argmax_eq_none.1 (List.ne_nil_of_mem (List.mem_finRange j))
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 hne
  have hsel : selectBestCircuit g hs sample = m := by
    simp only [selectBestCircuit, hm, Option.getD_some]
  rw [hsel]
  have hm_spec := List.argmax_eq_some_iff.1 hm
  have hidx : ∀ a : Fin k, (List.finRange k).idxOf a = a.val := fun a => by
    have h := List.Nodup.idxOf_getElem (List.nodup_finRange k) a.val (by simp)
    simp only [List.getElem_finRange] at h
    exact h
  constructor
  · rintro rfl j'
    split_ifs with hlt
    · by_contra hge
      push Not at hge
      have hle_idx := hm_spec.2.2 j' (List.mem_finRange j') hge
      rw [hidx m, hidx j'] at hle_idx
      omega
    · exact hm_spec.2.1 j' (List.mem_finRange j')
  · intro hj
    by_contra hne_mj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_mj) with hmlt | hjlt
    · have h1 := hj m
      simp only [hmlt, ↓reduceIte] at h1
      have h2 := hm_spec.2.1 j (List.mem_finRange j)
      omega
    · have h1 := hj m
      have hnot : ¬(m.val < j.val) := by omega
      simp only [hnot, ↓reduceIte] at h1
      have hle_idx := hm_spec.2.2 j (List.mem_finRange j) h1
      rw [hidx m, hidx j] at hle_idx
      omega

/-- **Non-adaptive circuit preservation for `bestOfCircuit`**: if `A` has a non-adaptive circuit of
size `S` making `q` queries, then `bestOfCircuit A k t` has a non-adaptive circuit of size
`bestOfCircuitBound k t S` making `k * q + t` queries. -/
theorem hasCircuit_bestOfCircuit {n q S k t : ℕ} [NeZero k] {Ω : Type*} {A : QueryLearner (Fin n) Ω}
    (hA : A.HasCircuit q S) :
    (bestOfCircuit A k t).HasCircuit (k * q + t) (bestOfCircuitBound k t S) := by
  rintro ⟨ω, sample⟩
  choose ptsA FA hFA_comp hFA_eval using fun j : Fin k => hA (ω j)
  let pts : Fin (k * q + t) → BitString n :=
    Fin.append (fun p => ptsA (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) sample
  let evalRun (j : Fin k) : BooleanFunction ((k * q + t) + n) := fun zx =>
    FA j (Fin.append (fun a => zx (Fin.castAdd n (Fin.castAdd t (finProdFinEquiv (j, a)))))
      (fun b => zx (Fin.natAdd (k * q + t) b)))
  have hevalRun_comp (j : Fin k) : complexity interpretation (single (evalRun j)) ≤ S := by
    let wire : Fin (q + n) → Fin ((k * q + t) + n) :=
      Fin.append (fun a => Fin.castAdd n (Fin.castAdd t (finProdFinEquiv (j, a))))
        (Fin.natAdd (k * q + t))
    have heq : single (evalRun j) = single (FA j) ∘ fun zx => zx ∘ wire := by
      funext zx o
      fin_cases o
      simp only [single, Function.comp_apply, evalRun]
      congr 1
      funext u
      refine Fin.addCases (fun a => by simp [wire]) (fun b => by simp [wire]) u
    rw [heq]
    refine (complexity_comp_le (I := interpretation) _ _).trans ?_
    rw [complexity_wiring, zero_add]
    exact hFA_comp j
  let evalAt (j : Fin k) (i : Fin t) : BooleanFunction ((k * q + t) + n) := fun zx =>
    FA j (Fin.append (fun a => zx (Fin.castAdd n (Fin.castAdd t (finProdFinEquiv (j, a)))))
      (sample i))
  have hevalAt_comp (j : Fin k) (i : Fin t) :
      complexity interpretation (single (evalAt j i)) ≤ S + 2 := by
    let ρ : Fin (q + n) → Fin ((k * q + t) + n) ⊕ Bool :=
      Fin.append (fun a => .inl (Fin.castAdd n (Fin.castAdd t (finProdFinEquiv (j, a)))))
        (fun b => .inr (sample i b))
    have heq : evalAt j i = fun zx => FA j (substitute ρ zx) := by
      funext zx
      simp only [evalAt]
      congr 1
      funext u
      refine Fin.addCases (fun a => by simp [ρ, substitute]) (fun b => by simp [ρ, substitute]) u
    rw [heq]
    exact (complexity_substitute_le ρ (FA j)).trans (Nat.add_le_add_right (hFA_comp j) 2)
  let eqBit (j : Fin k) (i : Fin t) : BooleanFunction ((k * q + t) + n) := fun zx =>
    !(evalAt j i zx ^^ zx (Fin.castAdd n (Fin.natAdd (k * q) i)))
  have heqBit_comp (j : Fin k) (i : Fin t) :
      complexity interpretation (single (eqBit j i)) ≤ S + 7 := by
    have hproj : complexity interpretation
        (single fun zx : BitString ((k * q + t) + n) =>
          zx (Fin.castAdd n (Fin.natAdd (k * q) i))) = 0 := by
      have heq : (single fun zx : BitString ((k * q + t) + n) =>
          zx (Fin.castAdd n (Fin.natAdd (k * q) i))) =
          fun zx => zx ∘ fun _ : Fin 1 => Fin.castAdd n (Fin.natAdd (k * q) i) := by
        funext zx o; fin_cases o; rfl
      rw [heq, complexity_wiring]
    have hxor := complexity_xor_le (evalAt j i)
      (fun zx => zx (Fin.castAdd n (Fin.natAdd (k * q) i)))
    rw [hproj, add_zero] at hxor
    calc complexity interpretation (single (eqBit j i))
        ≤ complexity interpretation
            (single fun zx => evalAt j i zx ^^ zx (Fin.castAdd n (Fin.natAdd (k * q) i))) + 1 :=
          complexity_not_le _
      _ ≤ (complexity interpretation (single (evalAt j i)) + 4) + 1 :=
          Nat.add_le_add_right hxor 1
      _ ≤ (S + 2 + 4) + 1 := Nat.add_le_add_right (Nat.add_le_add_right (hevalAt_comp j i) 4) 1
      _ = S + 7 := by ring
  let cThr := t * (S + 7) + (2 + t * (2 * (t + 2)))
  let thr (j : Fin k) (r : Fin (t + 1)) : BooleanFunction ((k * q + t) + n) := fun zx =>
    threshold t r.val fun i => eqBit j i zx
  have hthr_comp (j : Fin k) (r : Fin (t + 1)) :
      complexity interpretation (single (thr j r)) ≤ cThr :=
    complexity_threshold_pi_le_of_le (fun i => eqBit j i) (heqBit_comp j)
  let cLe := (t + 1) * (2 * cThr + 3) + 1
  let leCnt (j₁ j₂ : Fin k) : BooleanFunction ((k * q + t) + n) := fun zx =>
    decide (∀ r ∈ (Finset.univ : Finset (Fin (t + 1))), (!thr j₁ r zx || thr j₂ r zx) = true)
  have hleCnt_comp (j₁ j₂ : Fin k) :
      complexity interpretation (single (leCnt j₁ j₂)) ≤ cLe := by
    have h := complexity_decide_forall_mem_le (Finset.univ : Finset (Fin (t + 1)))
      (fun r zx => !thr j₁ r zx || thr j₂ r zx) (c := 2 * cThr + 2) fun r _ =>
      calc complexity interpretation (single fun zx => !thr j₁ r zx || thr j₂ r zx)
          ≤ complexity interpretation (single fun zx => !thr j₁ r zx) +
              complexity interpretation (single (thr j₂ r)) + 1 :=
            complexity_or_le (fun zx => !thr j₁ r zx) (thr j₂ r)
        _ ≤ (complexity interpretation (single (thr j₁ r)) + 1) +
              complexity interpretation (single (thr j₂ r)) + 1 := by
            gcongr; exact complexity_not_le (thr j₁ r)
        _ ≤ (cThr + 1) + cThr + 1 := by
            gcongr
            · exact hthr_comp j₁ r
            · exact hthr_comp j₂ r
        _ = 2 * cThr + 2 := by ring
    have h' : complexity interpretation (single (leCnt j₁ j₂)) ≤
        (t + 1) * (2 * cThr + 2 + 1) + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    exact h'
  let cWin := k * (cLe + 2) + 1
  let isWin (j : Fin k) : BooleanFunction ((k * q + t) + n) := fun zx =>
    decide (∀ j' ∈ (Finset.univ : Finset (Fin k)),
      (if j'.val < j.val then !leCnt j j' zx else leCnt j' j zx) = true)
  have hisWin_comp (j : Fin k) : complexity interpretation (single (isWin j)) ≤ cWin := by
    have h := complexity_decide_forall_mem_le (Finset.univ : Finset (Fin k))
      (fun j' zx => if j'.val < j.val then !leCnt j j' zx else leCnt j' j zx) (c := cLe + 1)
      fun j' _ => by
        split_ifs
        · exact (complexity_not_le (leCnt j j')).trans (Nat.add_le_add_right (hleCnt_comp j j') 1)
        · exact (hleCnt_comp j' j).trans (Nat.le_succ _)
    have h' : complexity interpretation (single (isWin j)) ≤ k * (cLe + 1 + 1) + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    exact h'
  let Fbest : BooleanFunction ((k * q + t) + n) := fun zx =>
    decide (∃ j ∈ (Finset.univ : Finset (Fin k)), (isWin j zx && evalRun j zx) = true)
  have hFbest_comp : complexity interpretation (single Fbest) ≤ bestOfCircuitBound k t S := by
    have h := complexity_decide_exists_mem_le (Finset.univ : Finset (Fin k))
      (fun j zx => isWin j zx && evalRun j zx) (c := cWin + S + 1) fun j _ =>
      calc complexity interpretation (single fun zx => isWin j zx && evalRun j zx)
          ≤ complexity interpretation (single (isWin j)) +
              complexity interpretation (single (evalRun j)) + 1 :=
            complexity_and_le (isWin j) (evalRun j)
        _ ≤ cWin + S + 1 := by
            gcongr
            · exact hisWin_comp j
            · exact hevalRun_comp j
    have h' : complexity interpretation (single Fbest) ≤ k * (cWin + S + 1 + 1) + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    exact h'
  refine ⟨pts, Fbest, hFbest_comp, fun f x => ?_⟩
  rw [eval_bestOfCircuit]
  set zx : BitString ((k * q + t) + n) := Fin.append (fun p => f (pts p)) x
  let hs : Fin k → BooleanFunction n := fun j => (A (ω j)).eval f
  have hevalRun_val (j : Fin k) : evalRun j zx = hs j x := by
    simp only [evalRun, zx, hs, hFA_eval, Fin.append_left, Fin.append_right]
    congr 1
    funext u
    refine Fin.addCases (fun a => ?_) (fun b => ?_) u
    · simp only [Fin.append_left, pts, Equiv.symm_apply_apply]
    · simp only [Fin.append_right]
  have hevalAt_val (j : Fin k) (i : Fin t) : evalAt j i zx = hs j (sample i) := by
    simp only [evalAt, zx, hs, hFA_eval, Fin.append_left]
    congr 1
    funext u
    refine Fin.addCases (fun a => ?_) (fun b => ?_) u
    · simp only [Fin.append_left, pts, Equiv.symm_apply_apply]
    · simp only [Fin.append_right]
  have heqBit_val (j : Fin k) (i : Fin t) :
      eqBit j i zx = decide (hs j (sample i) = f (sample i)) := by
    simp only [eqBit, hevalAt_val, zx, Fin.append_left, pts, Fin.append_right]
    cases hs j (sample i) <;> cases f (sample i) <;> rfl
  have hthr_val (j : Fin k) (r : Fin (t + 1)) :
      thr j r zx = true ↔ r.val ≤ agreeCountCircuit f (hs j) sample := by
    simp only [thr, threshold_eq_true_iff, BitString.weight, heqBit_val,
      agreeCountCircuit, decide_eq_true_eq]
  have hleCnt_val (j₁ j₂ : Fin k) :
      leCnt j₁ j₂ zx = true ↔
        agreeCountCircuit f (hs j₁) sample ≤ agreeCountCircuit f (hs j₂) sample := by
    simp only [leCnt, decide_eq_true_eq, Finset.mem_univ, forall_const, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hthr_val]
    constructor
    · intro hall
      have hle_t : agreeCountCircuit f (hs j₁) sample ≤ t :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin t)
      have h := hall ⟨agreeCountCircuit f (hs j₁) sample, Nat.lt_succ_of_le hle_t⟩
      rcases h with hnot | hok
      · exact absurd le_rfl hnot
      · exact hok
    · intro hle r
      by_cases hr : r.val ≤ agreeCountCircuit f (hs j₁) sample
      · exact Or.inr (hr.trans hle)
      · exact Or.inl hr
  have hisWin_val (j : Fin k) :
      isWin j zx = true ↔ selectBestCircuit f hs sample = j := by
    rw [selectBestCircuit_eq_iff]
    simp only [isWin, decide_eq_true_eq, Finset.mem_univ, forall_const]
    refine forall_congr' fun j' => ?_
    split_ifs
    · simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hleCnt_val, not_le]
    · exact hleCnt_val j' j
  rw [Bool.eq_iff_iff]
  simp only [Fbest, decide_eq_true_eq, Finset.mem_univ, true_and, Bool.and_eq_true,
    hisWin_val, hevalRun_val]
  constructor
  · intro h
    exact ⟨selectBestCircuit f hs sample, rfl, h⟩
  · rintro ⟨j, rfl, hj⟩
    exact hj

/-! ### Stage 4: `cikkCircuitLearner` and closed-form bounds -/

/-- Three-stage CIKK learner using transparent `bestOfCircuit` selection. -/
noncomputable def cikkCircuitLearner (n ℓ e g h : ℕ) (test : BitString (2 ^ ℓ) → Bool) :=
  bestOfCircuit
    (ampLearner
      (nwLearner (Design.binaryPolynomial (cikkK e g * n + cikkK e g) ℓ) fun y => !test y)
      (cikkFixed e g) (cikkTrials e g) (cikkMasks e g))
    (cikkRuns e g h) (cikkSamples e g h)

/-- Seed distribution for `cikkCircuitLearner`. -/
@[expose] noncomputable def cikkCircuitSeed (n ℓ e g h : ℕ) :=
  bestOfCircuitSeed (ι := Fin n)
    (ampSeed (n := n) (PMF.uniformOfFintype (NisanWigderson.Trial ((cikkK e g * n + cikkK e g) *
        2 ^ binaryFieldDegree (cikkK e g * n + cikkK e g)) (2 ^ ℓ)))
      (cikkK e g) (cikkFixed e g) (cikkTrials e g) (cikkMasks e g))
    (cikkRuns e g h) (cikkSamples e g h)

private theorem one_div_two_pow_le_one (j : ℕ) : (1 : ℝ) / 2 ^ j ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

/-- Learning guarantee for `cikkCircuitLearner` from a dense test rejecting all generator outputs.
-/
theorem learns_cikkCircuitLearner {n ℓ : ℕ} (e g h : ℕ) {test : BitString (2 ^ ℓ) → Bool}
    {C : Set (BooleanFunction n)}
    (hdense : 2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1) ≤ 2 ^ g * #{y | test y = true})
    (hrej : ∀ f ∈ C, ∀ z,
      test (generator (Design.binaryPolynomial (cikkK e g * n + cikkK e g) ℓ)
        (glAmp f (cikkK e g)) z) = false) :
    (cikkCircuitLearner n ℓ e g h test).Learns (cikkCircuitSeed n ℓ e g h)
      C (1 / 2 ^ e) (1 / 2 ^ h) := by
  have hδ : (2 : ℝ) ^ (ℓ + 1) / 2 ^ g ≤ dens {y | test y = true} := by
    rw [nnratCast_dens, div_le_div_iff₀ (by positivity) (by positivity)]
    have h' : ((2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1) : ℕ) : ℝ) ≤ ((2 ^ g * #{y | test y = true} : ℕ) : ℝ) :=
      Nat.cast_le.2 hdense
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat] at h' ⊢
    linarith
  have h1 := nwLearner_learns_of_dens (Design.binaryPolynomial (cikkK e g * n + cikkK e g) ℓ)
    test (C := (glAmp · (cikkK e g)) '' C) hδ (by rintro _ ⟨f, hf, rfl⟩; exact hrej f hf)
  have hadv : (2 : ℝ) ^ (ℓ + 1) / 2 ^ g / (2 * ((2 ^ ℓ : ℕ) : ℝ)) = 1 / 2 ^ g := by
    push_cast; field_simp; ring
  rw [hadv] at h1
  have h2 := learns_ampLearner (s := cikkFixed e g) (m := cikkTrials e g) (K := cikkMasks e g)
    (ε := 1 / 2 ^ (e + 1)) h1 (one_div_two_pow_le_one g) (by positivity) (by positivity)
    (one_div_two_pow_le_one _) (cikkK_le_cikkMasks e g)
    (two_mul_cikkFixed_le_cikkK e g) (le_cikkFixed e g) (le_cikkTrials e g)
  have hp : (1 : ℝ) / 2 ^ g * ((1 / 2 ^ g / 2 ^ (cikkMasks e g + 3)) ^ 2 / 8) ≤ 1 := by
    have : (1 / 2 ^ g / 2 ^ (cikkMasks e g + 3) : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
      ((div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans (one_div_two_pow_le_one g))
    exact (mul_le_of_le_one_left (by positivity) (one_div_two_pow_le_one g)).trans (by linarith)
  have h3 := learns_bestOfCircuit_of_success (k := cikkRuns e g h) (t := cikkSamples e g h)
    (θ := 1 / 2 ^ (e + 2)) (η := 1 / 2 ^ h) h2 hp (by positivity) (by positivity)
    (log_le_cikkRuns e g h) (log_le_cikkSamples e g h)
  refine h3.mono Set.Subset.rfl (le_of_eq ?_) le_rfl
  field_simp; ring

/-- Learning guarantee for `cikkCircuitLearner` from a dense useful slice `D`. -/
theorem learns_cikkCircuitLearner_of_lt_complexity {n ℓ : ℕ} (s e g h : ℕ)
    {D : Set (BooleanFunction ℓ)}
    (hdense : 2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1) ≤ 2 ^ g * D.ncard)
    (huse : ∀ F ∈ D, cikkPPolyBound n ℓ e g s < complexity interpretation (single F)) :
    (cikkCircuitLearner n ℓ e g h (truthTableTest D)).Learns (cikkCircuitSeed n ℓ e g h)
      {f | complexity interpretation (single f) ≤ s} (1 / 2 ^ e) (1 / 2 ^ h) := by
  refine learns_cikkCircuitLearner e g h (by rwa [card_filter_truthTableTest]) ?_
  intro f hf z
  rw [Bool.eq_false_iff, ne_eq, truthTableTest_eq_true_iff]
  intro hmem
  have hlt := huse _ hmem
  rw [cikkPPolyBound_def] at hlt
  exact hlt.not_ge (complexity_generator_glAmp_le hf (cikkK e g) ℓ z)

private theorem nwTerm_two_pow (ℓ : ℕ) :
    2 ^ ℓ * (2 ^ (ℓ - 1) * (2 * (ℓ - 1) + 3) + 1) ≤ 2 ^ (3 * ℓ + 3) := by
  have hu : 2 ^ ℓ ≤ 2 * 2 ^ (ℓ - 1) := by
    rcases ℓ with _ | ℓ
    · norm_num
    · rw [pow_succ, Nat.add_sub_cancel]; omega
  have ha : ℓ - 1 < 2 ^ (ℓ - 1) := Nat.lt_two_pow_self
  calc 2 ^ ℓ * (2 ^ (ℓ - 1) * (2 * (ℓ - 1) + 3) + 1)
      ≤ (2 * 2 ^ (ℓ - 1)) * (2 ^ (ℓ - 1) * (3 * 2 ^ (ℓ - 1)) + 2 ^ (ℓ - 1) * 2 ^ (ℓ - 1)) := by
        gcongr
        · omega
        · exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    _ = 8 * (2 ^ (ℓ - 1)) ^ 3 := by ring
    _ ≤ 8 * (2 ^ ℓ) ^ 3 := by gcongr; exact Nat.sub_le _ _
    _ = 2 ^ (3 * ℓ + 3) := by ring

private theorem bestOfCircuitBound_poly_le (R T S : ℕ) :
    bestOfCircuitBound R T S ≤ 16 * (R + 1) ^ 2 * (T + 2) ^ 3 * (S + 10) := by
  simp only [bestOfCircuitBound]
  set cThr := T * (S + 7) + (2 + T * (2 * (T + 2)))
  have hcThr : cThr ≤ 2 * (T + 2) ^ 2 * (S + 10) := by
    have h1 : T * (S + 7) ≤ (T + 2) ^ 2 * (S + 10) :=
      calc T * (S + 7) ≤ (T + 2) * (S + 10) := by gcongr <;> omega
        _ ≤ (T + 2) * (T + 2) * (S + 10) := by
            have : 1 ≤ T + 2 := by omega
            have := Nat.mul_le_mul_left (T + 2) this
            exact Nat.mul_le_mul_right (S + 10) (by rw [mul_one] at this; exact this)
        _ = (T + 2) ^ 2 * (S + 10) := by ring
    have h2 : 2 + T * (2 * (T + 2)) ≤ (T + 2) ^ 2 * (S + 10) :=
      calc 2 + T * (2 * (T + 2)) ≤ 2 * (T + 2) ^ 2 := by
            have : 2 * (T + 2) ^ 2 = 2 * T * T + 8 * T + 8 := by ring
            have : 2 + T * (2 * (T + 2)) = 2 * T * T + 4 * T + 2 := by ring
            omega
        _ ≤ (T + 2) ^ 2 * (S + 10) := by
            rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    calc cThr = T * (S + 7) + (2 + T * (2 * (T + 2))) := rfl
      _ ≤ (T + 2) ^ 2 * (S + 10) + (T + 2) ^ 2 * (S + 10) := Nat.add_le_add h1 h2
      _ = 2 * (T + 2) ^ 2 * (S + 10) := by ring
  set cLe := (T + 1) * (2 * cThr + 3) + 1
  have hbase : 1 ≤ (T + 2) ^ 2 * (S + 10) := Nat.mul_pos (by positivity) (by omega)
  have hcLe : cLe ≤ 5 * (T + 2) ^ 3 * (S + 10) := by
    have h3 : 3 ≤ (T + 2) ^ 2 * (S + 10) := by
      have : 4 ≤ (T + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ T + 2) 2
      exact (by omega : 3 ≤ 4 * 1).trans (Nat.mul_le_mul this (by omega))
    have hin : 2 * cThr + 3 ≤ 5 * (T + 2) ^ 2 * (S + 10) :=
      calc 2 * cThr + 3
          ≤ 2 * (2 * (T + 2) ^ 2 * (S + 10)) + (T + 2) ^ 2 * (S + 10) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 hcThr) h3
        _ = 5 * (T + 2) ^ 2 * (S + 10) := by ring
    calc cLe = (T + 1) * (2 * cThr + 3) + 1 := rfl
      _ ≤ (T + 1) * (5 * (T + 2) ^ 2 * (S + 10)) + 5 * (T + 2) ^ 2 * (S + 10) :=
          Nat.add_le_add (Nat.mul_le_mul_left (T + 1) hin) (by omega)
      _ = 5 * (T + 2) ^ 3 * (S + 10) := by ring
  set cWin := R * (cLe + 2) + 1
  have hbase3 : 2 ≤ (T + 2) ^ 3 * (S + 10) := by
    have : 2 ≤ (T + 2) ^ 3 := (by norm_num : 2 ≤ 2 ^ 3).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ T + 2) 3)
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hcWin : cWin ≤ 6 * (R + 1) * (T + 2) ^ 3 * (S + 10) := by
    have hin : cLe + 2 ≤ 6 * (T + 2) ^ 3 * (S + 10) :=
      calc cLe + 2 ≤ 5 * (T + 2) ^ 3 * (S + 10) + (T + 2) ^ 3 * (S + 10) :=
            Nat.add_le_add hcLe hbase3
        _ = 6 * (T + 2) ^ 3 * (S + 10) := by ring
    calc cWin = R * (cLe + 2) + 1 := rfl
      _ ≤ R * (6 * (T + 2) ^ 3 * (S + 10)) + 6 * (T + 2) ^ 3 * (S + 10) :=
          Nat.add_le_add (Nat.mul_le_mul_left R hin) (by omega)
      _ = 6 * (R + 1) * (T + 2) ^ 3 * (S + 10) := by ring
  have hS2 : S + 2 ≤ (R + 1) * (T + 2) ^ 3 * (S + 10) := by
    have h1 : 1 ≤ (R + 1) * (T + 2) ^ 3 := Nat.mul_pos (by omega) (by positivity)
    calc S + 2 ≤ 1 * (S + 10) := by omega
      _ ≤ (R + 1) * (T + 2) ^ 3 * (S + 10) := Nat.mul_le_mul_right (S + 10) h1
  have hsum : cWin + S + 2 ≤ 7 * (R + 1) * (T + 2) ^ 3 * (S + 10) :=
    calc cWin + S + 2 = cWin + (S + 2) := by ring
      _ ≤ 6 * (R + 1) * (T + 2) ^ 3 * (S + 10) + (R + 1) * (T + 2) ^ 3 * (S + 10) :=
          Nat.add_le_add hcWin hS2
      _ = 7 * (R + 1) * (T + 2) ^ 3 * (S + 10) := by ring
  calc R * (cWin + S + 2) + 1
      ≤ R * (7 * (R + 1) * (T + 2) ^ 3 * (S + 10)) +
          7 * (R + 1) * (T + 2) ^ 3 * (S + 10) :=
        Nat.add_le_add (Nat.mul_le_mul_left R hsum) (by omega)
    _ = 7 * (R + 1) ^ 2 * (T + 2) ^ 3 * (S + 10) := by ring
    _ ≤ 16 * (R + 1) ^ 2 * (T + 2) ^ 3 * (S + 10) := by gcongr; omega

/-- **Closed-form non-adaptive circuit bound for `cikkCircuitLearner`**: for all parameters
`n, ℓ, e, g, h` and test `test : BitString (2 ^ ℓ) → Bool`, `cikkCircuitLearner n ℓ e g h test`
is a non-adaptive circuit learner making `(h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 59)` queries
with De Morgan evaluation circuit size at most
`(h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) * (c + 1)`, where
`c = complexity interpretation (single test)`. -/
theorem hasCircuit_cikkCircuitLearner_two_pow (n ℓ e g h : ℕ) (test : BitString (2 ^ ℓ) → Bool) :
    (cikkCircuitLearner n ℓ e g h test).HasCircuit
      ((h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 59))
      ((h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) *
        (complexity interpretation (single test) + 1)) := by
  unfold cikkCircuitLearner
  set c := complexity interpretation (single test)
  let hnw := hasCircuit_nwLearner
    (Design.binaryPolynomial (cikkK e g * n + cikkK e g) ℓ) (fun y => !test y)
  let hamp := hasCircuit_ampLearner (s := cikkFixed e g) (m := cikkTrials e g) (K := cikkMasks e g)
    hnw
  let hbest := hasCircuit_bestOfCircuit (k := cikkRuns e g h) (t := cikkSamples e g h) hamp
  have hq : cikkRuns e g h * (2 ^ ℓ * 2 ^ (ℓ - 1) * cikkK e g) + cikkSamples e g h ≤
      (h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 59) := by
    have hR := cikkRuns_le e g h
    have hK := cikkK_le_two_pow e g
    have hS := cikkSamples_le e g h
    have hℓ : 2 ^ ℓ * 2 ^ (ℓ - 1) ≤ 2 ^ (2 * ℓ) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : cikkRuns e g h * (2 ^ ℓ * 2 ^ (ℓ - 1) * cikkK e g) ≤
        (h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 58) :=
      calc cikkRuns e g h * (2 ^ ℓ * 2 ^ (ℓ - 1) * cikkK e g)
          ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 43) * (2 ^ (2 * ℓ) * 2 ^ (2 * e + g + 15)) := by gcongr
        _ = (h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 58) := by ring
    have h2 : cikkSamples e g h ≤ (h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 58) := by
      have hZ : 9 * g + 4 * e + 46 < 2 ^ (9 * g + 4 * e + 46) := Nat.lt_two_pow_self
      have hZ2 : 2 ≤ 2 ^ (9 * g + 4 * e + 46) := by omega
      have hmul : 9 * g + 4 * e + 2 * h + 46 ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 46) := by
        have := Nat.mul_le_mul_left h hZ2
        rw [add_one_mul]
        omega
      calc cikkSamples e g h ≤ 2 ^ (2 * e + 3) * (9 * g + 4 * e + 2 * h + 46) := hS
        _ ≤ 2 ^ (2 * e + 3) * ((h + 1) * 2 ^ (9 * g + 4 * e + 46)) := by gcongr
        _ = (h + 1) * 2 ^ (9 * g + 6 * e + 49) := by ring
        _ ≤ (h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 58) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact (Nat.add_le_add h1 h2).trans_eq (by ring)
  refine (hbest.pad hq).mono ?_
  set S_nw := complexity interpretation (single fun y : BitString (2 ^ ℓ) => !test y) +
    2 ^ ℓ * (2 ^ (ℓ - 1) * (2 * (ℓ - 1) + 3) + 1) + 1
  set q_nw := 2 ^ ℓ * 2 ^ (ℓ - 1)
  set S_amp :=
    ampCircuitBound (cikkK e g) q_nw S_nw (cikkFixed e g) (cikkTrials e g) (cikkMasks e g)
  have hS_nw : S_nw ≤ 2 ^ (3 * ℓ + 4) * (c + 1) := by
    have hnot : complexity interpretation (single fun y : BitString (2 ^ ℓ) => !test y) ≤ c + 1 :=
      complexity_not_le test
    have hnwT := nwTerm_two_pow ℓ
    have h2 : c + 2 ≤ 2 ^ (3 * ℓ + 3) * (c + 1) := by
      have : 2 ≤ 2 ^ (3 * ℓ + 3) :=
        calc 2 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (3 * ℓ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have h3 : 2 ^ (3 * ℓ + 3) ≤ 2 ^ (3 * ℓ + 3) * (c + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos c)
    calc S_nw ≤ (c + 1) + 2 ^ (3 * ℓ + 3) + 1 := by
          dsimp only [S_nw]; exact Nat.add_le_add_right (Nat.add_le_add hnot hnwT) 1
      _ = (c + 2) + 2 ^ (3 * ℓ + 3) := by ring
      _ ≤ 2 ^ (3 * ℓ + 3) * (c + 1) + 2 ^ (3 * ℓ + 3) * (c + 1) := Nat.add_le_add h2 h3
      _ = 2 ^ (3 * ℓ + 4) * (c + 1) := by ring
  have hQ_gl : q_nw * (4 * cikkK e g + 1) + S_nw + 1 ≤
      2 ^ (g + 2 * e + 3 * ℓ + 20) * (c + 1) := by
    have hq_le : q_nw ≤ 2 ^ (2 * ℓ) := by
      simp only [q_nw, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hK_le := cikkK_le_two_pow e g
    have h4K : 4 * cikkK e g + 1 ≤ 2 ^ (2 * e + g + 18) := by
      have h1 : 1 ≤ 2 ^ (2 * e + g + 15) := Nat.one_le_two_pow
      calc 4 * cikkK e g + 1 ≤ 4 * 2 ^ (2 * e + g + 15) + 2 ^ (2 * e + g + 15) :=
            Nat.add_le_add (Nat.mul_le_mul_left 4 hK_le) h1
        _ ≤ 8 * 2 ^ (2 * e + g + 15) := by omega
        _ = 2 ^ (2 * e + g + 18) := by ring
    have hterm1 : q_nw * (4 * cikkK e g + 1) ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) := by
      calc q_nw * (4 * cikkK e g + 1)
          ≤ 2 ^ (2 * ℓ) * 2 ^ (2 * e + g + 18) := Nat.mul_le_mul hq_le h4K
        _ = 2 ^ (g + 2 * e + 2 * ℓ + 18) := by ring
        _ ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos c)
    have hterm2 : S_nw + 1 ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) := by
      have hpow : 2 ^ (3 * ℓ + 4) ≤ 2 ^ (g + 2 * e + 3 * ℓ + 17) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : 1 ≤ 2 ^ (g + 2 * e + 3 * ℓ + 17) * (c + 1) :=
        Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos c)
      calc S_nw + 1 ≤ 2 ^ (3 * ℓ + 4) * (c + 1) + 1 := Nat.add_le_add_right hS_nw 1
        _ ≤ 2 ^ (g + 2 * e + 3 * ℓ + 17) * (c + 1) + 2 ^ (g + 2 * e + 3 * ℓ + 17) * (c + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right (c + 1) hpow) h1
        _ = 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) := by ring
    calc q_nw * (4 * cikkK e g + 1) + S_nw + 1
        = q_nw * (4 * cikkK e g + 1) + (S_nw + 1) := by ring
      _ ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) + 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) :=
          Nat.add_le_add hterm1 hterm2
      _ ≤ 4 * (2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1)) := by omega
      _ = 2 ^ (g + 2 * e + 3 * ℓ + 20) * (c + 1) := by ring
  have hS_amp : S_amp ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) := by
    set B := 2 ^ cikkMasks e g
    have hB_le : B ≤ 2 ^ (3 * g + 2 * e + 17) :=
      Nat.pow_le_pow_right (by norm_num) (cikkMasks_le e g)
    have hB1 : 1 ≤ B := Nat.one_le_two_pow
    set X := q_nw * (4 * cikkK e g + 1) + S_nw + 1
    have hX1 : 1 ≤ X := Nat.succ_pos _
    have hInner : 2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10 ≤ 32 * B ^ 2 * X := by
      have h1 : (B - 1) * X ≤ B ^ 2 * X := by
        gcongr
        exact (Nat.sub_le _ _).trans (Nat.le_self_pow (by norm_num) B)
      have h2 : 2 * (B - 1) * (B + 1) ≤ 4 * B ^ 2 :=
        calc 2 * (B - 1) * (B + 1) ≤ 2 * B * (B + B) := by gcongr; omega
          _ = 4 * B ^ 2 := by ring
      have h3 : B ^ 2 ≤ B ^ 2 * X := Nat.le_mul_of_pos_right _ hX1
      have h4 : 1 ≤ B ^ 2 * X := (Nat.one_le_pow 2 B hB1).trans h3
      calc 2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10
          = 2 * ((B - 1) * X) + 2 * (2 * (B - 1) * (B + 1)) + 18 := by ring
        _ ≤ 2 * (B ^ 2 * X) + 2 * (4 * B ^ 2) + 18 * (B ^ 2 * X) := by
            have := Nat.mul_le_mul_left 2 h1
            have := Nat.mul_le_mul_left 2 h2
            have := Nat.mul_le_mul_left 18 h4
            omega
        _ ≤ 2 * (B ^ 2 * X) + 8 * (B ^ 2 * X) + 18 * (B ^ 2 * X) := by
            have := Nat.mul_le_mul_left 8 h3; omega
        _ ≤ 32 * B ^ 2 * X := by
            have : 2 * (B ^ 2 * X) + 8 * (B ^ 2 * X) + 18 * (B ^ 2 * X) = 28 * (B ^ 2 * X) := by
              ring
            have : 32 * B ^ 2 * X = 32 * (B ^ 2 * X) := by ring
            omega
    have hInner' : 2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10 ≤
        2 ^ (7 * g + 6 * e + 3 * ℓ + 59) * (c + 1) := by
      have hB2 : B ^ 2 ≤ 2 ^ (6 * g + 4 * e + 34) :=
        calc B ^ 2 ≤ (2 ^ (3 * g + 2 * e + 17)) ^ 2 := Nat.pow_le_pow_left hB_le 2
          _ = 2 ^ (6 * g + 4 * e + 34) := by ring
      calc 2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10
          ≤ 32 * B ^ 2 * X := hInner
        _ ≤ 32 * 2 ^ (6 * g + 4 * e + 34) * (2 ^ (g + 2 * e + 3 * ℓ + 20) * (c + 1)) := by gcongr
        _ = 2 ^ (7 * g + 6 * e + 3 * ℓ + 59) * (c + 1) := by ring
    have hT : cikkTrials e g ≤ 2 ^ (4 * g + 3 * e + 26) := by
      have he : e < 2 ^ e := Nat.lt_two_pow_self
      calc cikkTrials e g ≤ 2 ^ (4 * g + 2 * e + 24) * (e + 4) := cikkTrials_le e g
        _ ≤ 2 ^ (4 * g + 2 * e + 24) * (4 * 2 ^ e) := by gcongr; omega
        _ = 2 ^ (4 * g + 3 * e + 26) := by ring
    have hF : cikkFixed e g + 1 ≤ 2 ^ (g + 2 * e + 13) := by
      have hge : g + e < 2 ^ (g + e) := Nat.lt_two_pow_self
      have h7 : 1 ≤ 2 ^ (e + 7) := Nat.one_le_two_pow
      calc cikkFixed e g + 1 ≤ 2 ^ (e + 7) * (8 * g + 5 * e + 50) + 2 ^ (e + 7) :=
            Nat.add_le_add (cikkFixed_le e g) h7
        _ = 2 ^ (e + 7) * (8 * g + 5 * e + 51) := by ring
        _ ≤ 2 ^ (e + 7) * (64 * 2 ^ (g + e)) := by gcongr; omega
        _ = 2 ^ (g + 2 * e + 13) := by ring
    have hTF : cikkTrials e g * (cikkFixed e g + 1) ≤ 2 ^ (5 * g + 5 * e + 39) :=
      calc cikkTrials e g * (cikkFixed e g + 1)
          ≤ 2 ^ (4 * g + 3 * e + 26) * 2 ^ (g + 2 * e + 13) := Nat.mul_le_mul hT hF
        _ = 2 ^ (5 * g + 5 * e + 39) := by ring
    have hmain : cikkTrials e g * (cikkFixed e g + 1) *
        (2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10) ≤
        2 ^ (12 * g + 11 * e + 3 * ℓ + 98) * (c + 1) :=
      calc _ ≤ 2 ^ (5 * g + 5 * e + 39) * (2 ^ (7 * g + 6 * e + 3 * ℓ + 59) * (c + 1)) :=
            Nat.mul_le_mul hTF hInner'
        _ = 2 ^ (12 * g + 11 * e + 3 * ℓ + 98) * (c + 1) := by ring
    have h1 : 1 ≤ 2 ^ (12 * g + 11 * e + 3 * ℓ + 98) * (c + 1) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos c)
    calc S_amp = cikkTrials e g * (cikkFixed e g + 1) *
            (2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10) + 1 := rfl
      _ ≤ 2 ^ (12 * g + 11 * e + 3 * ℓ + 98) * (c + 1) +
            2 ^ (12 * g + 11 * e + 3 * ℓ + 98) * (c + 1) := Nat.add_le_add hmain h1
      _ = 2 ^ (12 * g + 11 * e + 3 * ℓ + 99) * (c + 1) := by ring
      _ ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) :=
          Nat.mul_le_mul_right (c + 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  set R := cikkRuns e g h
  set T := cikkSamples e g h
  have hR_le : R ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 43) := cikkRuns_le e g h
  have hT_le : T ≤ (h + 1) * 2 ^ (9 * g + 6 * e + 49) := by
    have hZ : 9 * g + 4 * e + 46 < 2 ^ (9 * g + 4 * e + 46) := Nat.lt_two_pow_self
    have hZ2 : 2 ≤ 2 ^ (9 * g + 4 * e + 46) := by omega
    have hmul : 9 * g + 4 * e + 2 * h + 46 ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 46) := by
      have := Nat.mul_le_mul_left h hZ2
      rw [add_one_mul]
      omega
    calc T ≤ 2 ^ (2 * e + 3) * (9 * g + 4 * e + 2 * h + 46) := cikkSamples_le e g h
      _ ≤ 2 ^ (2 * e + 3) * ((h + 1) * 2 ^ (9 * g + 4 * e + 46)) := by gcongr
      _ = (h + 1) * 2 ^ (9 * g + 6 * e + 49) := by ring
  have hR1 : R + 1 ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 44) := by
    have h1 : 1 ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 43) :=
      Nat.mul_pos (Nat.succ_pos h) (Nat.two_pow_pos _)
    calc R + 1 ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 43) + (h + 1) * 2 ^ (9 * g + 4 * e + 43) :=
          Nat.add_le_add hR_le h1
      _ = (h + 1) * 2 ^ (9 * g + 4 * e + 44) := by ring
  have hT2 : T + 2 ≤ (h + 1) * 2 ^ (9 * g + 6 * e + 50) := by
    have h1 : 2 ≤ (h + 1) * 2 ^ (9 * g + 6 * e + 49) :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (9 * g + 6 * e + 49) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ (h + 1) * 2 ^ (9 * g + 6 * e + 49) := Nat.le_mul_of_pos_left _ (Nat.succ_pos h)
    calc T + 2 ≤ (h + 1) * 2 ^ (9 * g + 6 * e + 49) + (h + 1) * 2 ^ (9 * g + 6 * e + 49) :=
          Nat.add_le_add hT_le h1
      _ = (h + 1) * 2 ^ (9 * g + 6 * e + 50) := by ring
  have hS10 : S_amp + 10 ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 102) * (c + 1) := by
    have h1 : 10 ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) :=
      calc 10 ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos c)
    calc S_amp + 10
        ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) +
            2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) := Nat.add_le_add hS_amp h1
      _ = 2 ^ (13 * g + 12 * e + 3 * ℓ + 102) * (c + 1) := by ring
  have hfact : ∀ a b d : ℕ,
      16 * ((h + 1) * a) ^ 2 * ((h + 1) * b) ^ 3 * (d * (c + 1)) =
        (h + 1) ^ 5 * (2 ^ 4 * a ^ 2 * b ^ 3 * d) * (c + 1) := fun a b d => by ring
  have hpow_comb : ∀ a b d : ℕ,
      2 ^ 4 * (2 ^ a) ^ 2 * (2 ^ b) ^ 3 * 2 ^ d = 2 ^ (4 + 2 * a + 3 * b + d) := fun a b d => by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  refine (bestOfCircuitBound_poly_le R T S_amp).trans ?_
  calc 16 * (R + 1) ^ 2 * (T + 2) ^ 3 * (S_amp + 10)
      ≤ 16 * ((h + 1) * 2 ^ (9 * g + 4 * e + 44)) ^ 2 *
          ((h + 1) * 2 ^ (9 * g + 6 * e + 50)) ^ 3 *
          (2 ^ (13 * g + 12 * e + 3 * ℓ + 102) * (c + 1)) := by gcongr
    _ = (h + 1) ^ 5 *
          (2 ^ 4 * (2 ^ (9 * g + 4 * e + 44)) ^ 2 * (2 ^ (9 * g + 6 * e + 50)) ^ 3 *
            2 ^ (13 * g + 12 * e + 3 * ℓ + 102)) * (c + 1) := hfact _ _ _
    _ = (h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) * (c + 1) := by
          rw [hpow_comb, show 4 + 2 * (9 * g + 4 * e + 44) + 3 * (9 * g + 6 * e + 50) +
            (13 * g + 12 * e + 3 * ℓ + 102) = 58 * g + 38 * e + 3 * ℓ + 344 by omega]

end Cslib.MachineLearning.UniformLearning
