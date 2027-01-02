/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import CslibFrontier.MachineLearning.UniformLearning.Validation
public import CslibFrontier.MachineLearning.UniformLearning.ValidationCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform PPT distribution-free PAC learning and Pitt-Warmuth reductions

This module defines uniform strict polynomial-time distribution-free PAC learning on Boolean cubes
(`BitString n`), a polynomial-time sample-validation prediction wrapper reusing `Validation.check`,
and Pitt-Warmuth prediction-preserving reductions ([KearnsValiant1994, Section 2, pp. 5-11],
[PittWarmuth1990], [KlivansSherstov2009, Section 3, Lemma 3.1, ECCC TR06-057, pp. 6-7]).

## Main definitions

* `distError`, `sampleRows`: distribution-free error `Pr_{x ~ D}[h x ≠ f x]` and i.i.d. labeled
  batches via `Validation.rows`.
* `UniformPACLearner`, `UniformPACLearner.ofCircuitCode`, `UniformPACLearner.hypothesis`,
  `UniformPACLearner.LearnsOn`, `UniformPACLearner.LearnsAt`: uniform strict PPT batch learners
  (including De Morgan circuits via `Validation.runCode`) and fixed-distribution /
  distribution-free learning.
* `UniformPACLearnableAt`, `WeakUniformPACLearnable`, `UniformPACLearnable`: scheduled, weak, and
  strong uniform PPT distribution-free PAC learnability.
* `validationSamples`, `validationCutoff`, `UniformPACLearner.validatedPredict`: sample-validation
  wrapper reusing `Validation.check`.
* `PredictionPreservingReduction`, `PredictionPreservingReduction.mapInput`,
  `PredictionPreservingReduction.refl`, `PredictionPreservingReduction.trans`,
  `PredictionPreservingReduction.pullbackLearner`: Pitt-Warmuth reductions and pullback learners.

## Main results

* `distError_uniformOfFintype`, `distError_map`, `ofReal_distError_eq_error`,
  `eval_replicate_eq_sampleRows`: distribution-free error and sampler bridges.
* `UniformPACLearnable.uniformPACLearnableAt`, `UniformPACLearnable.weakUniformPACLearnable`:
  strong learnability implies every polynomial-time schedule and weak learnability.
* `UniformPACLearner.isPPTOn_validatedPredict`, `validatedPredict_fixed_eq`,
  `prob_validatedPredict_eq_ge`, `prob_validatedPredict_diff_ge`: PPT certificate, exact identity,
  and advantage lower bounds `1 / (2 * P * R) - exp(-(k + 2)) / 2` for `validatedPredict`.
* `PredictionPreservingReduction.weakUniformPACLearnable`,
  `PredictionPreservingReduction.uniformPACLearnable`,
  `PredictionPreservingReduction.not_weakUniformPACLearnable`,
  `PredictionPreservingReduction.not_uniformPACLearnable`: preservation and contrapositive transport
  of weak and strong uniform PPT PAC learnability ([PittWarmuth1990]).

## References

* [M. Kearns, L. G. Valiant, *Cryptographic Limitations on Learning Boolean Formulae and Finite
  Automata*][KearnsValiant1994], Section 2 (author PDF pp. 5-11).
* [L. Pitt, M. K. Warmuth, *Prediction-Preserving Reducibility*][PittWarmuth1990] (bibliographic
  metadata verified, internal journal pagination unverified).
* [A. R. Klivans, A. A. Sherstov, *Cryptographic Hardness for Learning Intersections of
  Halfspaces*][KlivansSherstov2009], Section 3, Lemma 3.1 (ECCC TR06-057, pp. 6-7).
* Reuses in-repo interfaces authored by Vincent Liew (`UniformLearning.Validation`,
  `UniformLearning.ValidationCircuit`), Erik Demaine and Christian Reitwiessner
  (`Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List`), and Josha Dekker,
  Devon Tuma, Kexing Ying, Karn Seth, and Renfei Zhou (`Probability.PMF.Bind`,
  `Probability.PMF.Uniform`).
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib.Probability PACLearning Turing.MultiTapeTM Finset
open scoped BigOperators ENNReal NNReal

/-! ### Distribution-free error and labeled sample batches -/

section DistError

variable {n : ℕ} (D : PMF (BitString n)) (f h : BooleanFunction n)

/-- Misclassification error `Pr_{x ~ D}[h x ≠ f x]` of hypothesis `h` against target `f` under an
arbitrary input distribution `D : PMF (BitString n)`. -/
noncomputable def distError : ℝ :=
  (D.toOuterMeasure {x | h x ≠ f x}).toReal

/-- `distError` is nonnegative. -/
theorem distError_nonneg : 0 ≤ distError D f h :=
  ENNReal.toReal_nonneg

/-- `distError` is at most `1`. -/
theorem distError_le_one : distError D f h ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.toOuterMeasure_le_one D _)

/-- `distError` is symmetric in `f` and `h`. -/
theorem distError_comm : distError D f h = distError D h f := by
  unfold distError
  exact congrArg ENNReal.toReal (congrArg _ (Set.ext fun _ => ne_comm))

/-- The error of a function against itself is zero. -/
@[simp, scoped grind =]
theorem distError_self : distError D f f = 0 := by
  simp [distError]

/-- Under the uniform distribution on `BitString n`, `distError` equals `uniformError`. -/
@[simp, scoped grind =]
theorem distError_uniformOfFintype :
    distError (PMF.uniformOfFintype (BitString n)) f h = uniformError f h := by
  rw [distError, toOuterMeasure_uniformOfFintype_ne,
    ENNReal.toReal_ofReal (uniformError_nonneg f h)]

/-- Pushforward invariance of `distError`: error under `D.map T` equals pulled-back error under
`D`. -/
@[simp, scoped grind =]
theorem distError_map {k : ℕ} (T : BitString n → BitString k) (g h' : BooleanFunction k) :
    distError (D.map T) g h' = distError D (g ∘ T) (h' ∘ T) := by
  rw [distError, PMF.toOuterMeasure_map_apply]
  rfl

/-- `ENNReal.ofReal (distError D f h)` agrees with `PACLearning.error` on the labeled measure. -/
theorem ofReal_distError_eq_error :
    ENNReal.ofReal (distError D f h) =
      PACLearning.error (D.map fun x => (x, f x)).toMeasure h := by
  rw [distError, ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _), PACLearning.error,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
    PMF.toOuterMeasure_map_apply]
  rfl

/-- Express `1 - distError D f h` as the expected agreement indicator under `D`. -/
theorem one_sub_distError_eq_sum :
    1 - distError D f h = ∑ x : BitString n, (D x).toReal * (if h x = f x then (1 : ℝ) else 0) := by
  have hcomp : (D.toOuterMeasure {x | h x = f x}).toReal +
      (D.toOuterMeasure {x | h x ≠ f x}).toReal = 1 :=
    PMF.toOuterMeasure_toReal_add_compl D {x | h x = f x}
  have hsum : (D.toOuterMeasure {x | h x = f x}).toReal =
      ∑ x : BitString n, (D x).toReal * (if h x = f x then (1 : ℝ) else 0) := by
    rw [PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : h x = f x <;> simp [hx]
  unfold distError
  linarith

/-- Express `distError D f h` as the probability that `h x ≠ f x` for `x ~ D`. -/
theorem distError_eq_map_true :
    distError D f h = ((D.map fun x => decide (h x ≠ f x)) true).toReal := by
  rw [distError, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact congrArg ENNReal.toReal (congrArg _ (Set.ext fun _ => by simp))

/-- Express `1 - distError D f h` as the probability that `h x = f x` for `x ~ D`. -/
theorem one_sub_distError_eq_map_true :
    1 - distError D f h = ((D.map fun x => decide (h x = f x)) true).toReal := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    show (fun x : BitString n => decide (h x = f x)) ⁻¹' {true} = {x | h x = f x} from
      Set.ext fun _ => by simp]
  have hcomp : (D.toOuterMeasure {x | h x = f x}).toReal +
      (D.toOuterMeasure {x | h x ≠ f x}).toReal = 1 :=
    PMF.toOuterMeasure_toReal_add_compl D {x | h x = f x}
  unfold distError
  linarith

/-- `m` i.i.d. labeled examples of `f` drawn from `D : PMF (BitString n)`, formatted as
`Validation.rows`. -/
noncomputable def sampleRows (m : ℕ) : PMF (List (List Bool × Bool)) :=
  (PMF.pi fun _ : Fin m => D).map (Validation.rows f)

/-- Zero examples produce the empty row list deterministically. -/
@[simp, scoped grind =]
theorem sampleRows_zero : sampleRows D f 0 = PMF.pure [] := by
  rw [sampleRows, PMF.map, show Validation.rows f = fun _ : Fin 0 → BitString n => [] from
    funext fun _ => by simp [Validation.rows]]
  exact PMF.bind_const _ _

/-- Drawing `m + 1` labeled rows splits into a first example followed by `m` independent rows. -/
theorem sampleRows_succ (m : ℕ) :
    sampleRows D f (m + 1) =
      D.bind fun x => (sampleRows D f m).map fun rest => (List.ofFn x, f x) :: rest := by
  simp only [sampleRows, PMF.pi_fin_succ, PMF.map_bind, PMF.map_comp]
  exact congrArg (PMF.bind D) (funext fun x => congrArg (fun g => PMF.map g _) (funext fun xs => by
    simp [Validation.rows, List.ofFn_succ]))

end DistError

/-- Running `OracleComp.replicate m` on any probabilistic sampler realizing `x ↦ (List.ofFn x, f x)`
under `D` yields `sampleRows D f m`. -/
theorem eval_replicate_eq_sampleRows {n m : ℕ} {D : PMF (BitString n)} {f : BooleanFunction n}
    {sample : ProbComp (List Bool × Bool)}
    (hsamp : ProbComp.eval sample = D.map fun x => (List.ofFn x, f x)) :
    ProbComp.eval (OracleComp.replicate m sample) = sampleRows D f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [OracleComp.replicate_succ, ProbComp.eval_bind, hsamp, PMF.bind_map, sampleRows_succ]
    congr 1 with x : 1
    dsimp only [Function.comp_apply]
    rw [ProbComp.eval_map, ih]

/-- Mapping a length-preserving word transform `T_word` across `sampleRows D f m` yields
`sampleRows (D.map T) g m` whenever `g ∘ T = f`. -/
theorem map_sampleRows {n k m : ℕ} (D : PMF (BitString n)) (f : BooleanFunction n)
    (T : BitString n → BitString k) (T_word : List Bool → List Bool) (g : BooleanFunction k)
    (hT : ∀ x : BitString n, T_word (List.ofFn x) = List.ofFn (T x))
    (hg : ∀ x : BitString n, g (T x) = f x) :
    (sampleRows D f m).map (List.map fun p => (T_word p.1, p.2)) = sampleRows (D.map T) g m := by
  simp only [sampleRows, PMF.pi_map, PMF.map_comp]
  congr 1 with xs : 1
  simp only [Function.comp_def, Validation.rows, List.map_ofFn, hT, hg]

/-! ### Uniform PPT distribution-free PAC learners and learnability -/

/-- A uniform strict PPT distribution-free sample learner outputting hypothesis codes evaluatable in
deterministic polynomial time ([KearnsValiant1994, Section 2, pp. 5-11]). -/
structure UniformPACLearner where
  /-- Randomized batch-learning algorithm: given input dimension `n` in unary and a labeled sample
  batch, outputs a hypothesis code. -/
  learn : ℕ → List (List Bool × Bool) → ProbComp (List Bool)
  /-- Uniform strict PPT certificate for `learn`. -/
  learn_ppt : IsPPTOn (encProd encUnary Validation.encRows) encBits (fun p => learn p.1 p.2)
  /-- Deterministic evaluator mapping `(code, input)` to a predicted Boolean label. -/
  eval : List Bool × List Bool → Bool
  /-- Uniform deterministic polynomial-time certificate for `eval`. -/
  eval_ppt : ComputableInPolyTime eval Validation.encEval encBool

namespace UniformPACLearner

/-- Construct a `UniformPACLearner` emitting De Morgan circuit prefixes evaluated by
`Validation.runCode`. -/
@[expose] def ofCircuitCode
    (learn : ℕ → List (List Bool × Bool) → ProbComp (List Bool))
    (learn_ppt : IsPPTOn (encProd encUnary Validation.encRows) encBits (fun p => learn p.1 p.2)) :
    UniformPACLearner where
  learn := learn
  learn_ppt := learn_ppt
  eval := Validation.runCode
  eval_ppt := Validation.computableInPolyTime_runCode

/-- The `n`-bit Boolean hypothesis denoted by `code` under `L.eval`. -/
def hypothesis (L : UniformPACLearner) (n : ℕ) (code : List Bool) : BooleanFunction n :=
  fun x => L.eval (code, List.ofFn x)

/-- Pointwise evaluation of `L.hypothesis n code`. -/
@[simp, scoped grind =]
theorem hypothesis_apply (L : UniformPACLearner) (n : ℕ) (code : List Bool) (x : BitString n) :
    L.hypothesis n code x = L.eval (code, List.ofFn x) := by
  unfold hypothesis
  rfl

/-- On any well-formed De Morgan circuit prefix, `ofCircuitCode` evaluates to the circuit's Boolean
function. -/
theorem hypothesis_ofCircuitCode_evalPrefix
    (learn : ℕ → List (List Bool × Bool) → ProbComp (List Bool))
    (learn_ppt : IsPPTOn (encProd encUnary Validation.encRows) encBits (fun p => learn p.1 p.2))
    {n : ℕ} (C : Circuits.Circuit Circuits.Boolean.signature n 1) (x : BitString n) :
    (ofCircuitCode learn learn_ppt).hypothesis n (Circuits.Boolean.evalPrefix C) x =
      C.eval Circuits.Boolean.interpretation x 0 :=
  Validation.runCode_evalPrefix C x

/-- Fixed-distribution learning of concept `f` under input distribution `D : PMF (BitString n)`
from `m` i.i.d. examples: `L.learn n` produces a hypothesis of error above `ε` with probability at
most `δ`. -/
def LearnsOn (L : UniformPACLearner) {n : ℕ} (D : PMF (BitString n)) (f : BooleanFunction n)
    (m : ℕ) (ε δ : ℝ) : Prop :=
  (((sampleRows D f m).bind fun rows => ProbComp.eval (L.learn n rows)).toOuterMeasure
    {h | ε < distError D f (L.hypothesis n h)}).toReal ≤ δ

/-- Unfold `LearnsOn`. -/
theorem learnsOn_iff {L : UniformPACLearner} {n m : ℕ} {D : PMF (BitString n)}
    {f : BooleanFunction n} {ε δ : ℝ} : L.LearnsOn D f m ε δ ↔
      (((sampleRows D f m).bind fun rows => ProbComp.eval (L.learn n rows)).toOuterMeasure
        {h | ε < distError D f (L.hypothesis n h)}).toReal ≤ δ :=
  Iff.rfl

/-- `LearnsOn` is monotone in larger error and failure bounds. -/
theorem LearnsOn.mono {L : UniformPACLearner} {n m : ℕ} {D : PMF (BitString n)}
    {f : BooleanFunction n} {ε ε' δ δ' : ℝ}
    (hL : L.LearnsOn D f m ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    L.LearnsOn D f m ε' δ' :=
  (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (((sampleRows D f m).bind _).toOuterMeasure.mono fun _ hh => hε.trans_lt hh)).trans
    (hL.trans hδ)

/-- Distribution-free learning at arity `n` from `m` i.i.d. examples: for every concept `f ∈ C` and
every input distribution `D : PMF (BitString n)`, `L.learn n` learns `f` on `D` with error `ε` and
failure probability `δ`. -/
def LearnsAt (L : UniformPACLearner) (n m : ℕ) (C : ConceptClass (BitString n) Bool)
    (ε δ : ℝ) : Prop :=
  ∀ f ∈ C, ∀ D : PMF (BitString n), L.LearnsOn D f m ε δ

/-- Unfold `LearnsAt`. -/
theorem learnsAt_iff {L : UniformPACLearner} {n m : ℕ} {C : ConceptClass (BitString n) Bool}
    {ε δ : ℝ} : L.LearnsAt n m C ε δ ↔
      ∀ f ∈ C, ∀ D : PMF (BitString n), L.LearnsOn D f m ε δ :=
  Iff.rfl

/-- Specialize `LearnsAt` to a single concept `f ∈ C` and input distribution `D`. -/
theorem LearnsAt.learnsOn {L : UniformPACLearner} {n m : ℕ}
    {C : ConceptClass (BitString n) Bool} {ε δ : ℝ}
    (hL : L.LearnsAt n m C ε δ) {f : BooleanFunction n} (hf : f ∈ C)
    (D : PMF (BitString n)) : L.LearnsOn D f m ε δ :=
  hL f hf D

/-- `LearnsAt` is monotone in smaller concept classes and larger error and failure bounds. -/
theorem LearnsAt.mono {L : UniformPACLearner} {n m : ℕ}
    {C C' : ConceptClass (BitString n) Bool} {ε ε' δ δ' : ℝ}
    (hL : L.LearnsAt n m C ε δ) (hC : C' ⊆ C) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    L.LearnsAt n m C' ε' δ' := fun _ hf D =>
  (hL.learnsOn (hC hf) D).mono hε hδ

end UniformPACLearner

section Learnability

variable {C C' : ∀ n, ConceptClass (BitString n) Bool}

/-- Scheduled distribution-free uniform PPT PAC learnability: some `UniformPACLearner` using a
polynomial-time sample count `m n` learns `C n` with error `ε n` and failure probability `δ n`
for all sufficiently large `n`. -/
def UniformPACLearnableAt (C : ∀ n, ConceptClass (BitString n) Bool) (ε δ : ℕ → ℝ) : Prop :=
  ∃ (L : UniformPACLearner) (m : ℕ → ℕ), ComputableInPolyTime m encUnary encUnary ∧
    ∀ᶠ n in Filter.atTop, L.LearnsAt n (m n) (C n) (ε n) (δ n)

/-- Unfold `UniformPACLearnableAt`. -/
theorem uniformPACLearnableAt_iff {ε δ : ℕ → ℝ} : UniformPACLearnableAt C ε δ ↔
    ∃ (L : UniformPACLearner) (m : ℕ → ℕ), ComputableInPolyTime m encUnary encUnary ∧
      ∀ᶠ n in Filter.atTop, L.LearnsAt n (m n) (C n) (ε n) (δ n) :=
  Iff.rfl

/-- `UniformPACLearnableAt` is monotone in smaller concept classes and weaker schedules. -/
theorem UniformPACLearnableAt.mono {ε ε' δ δ' : ℕ → ℝ} (hL : UniformPACLearnableAt C ε δ)
    (hC : ∀ᶠ n in Filter.atTop, C' n ⊆ C n) (hε : ∀ᶠ n in Filter.atTop, ε n ≤ ε' n)
    (hδ : ∀ᶠ n in Filter.atTop, δ n ≤ δ' n) : UniformPACLearnableAt C' ε' δ' := by
  obtain ⟨L, m, hm, hLe⟩ := hL
  exact ⟨L, m, hm, by
    filter_upwards [hLe, hC, hε, hδ] with n hn hCn hεn hδn using hn.mono hCn hεn hδn⟩

/-- Weak representation-independent uniform PPT distribution-free PAC learnability
([KearnsValiant1994, Section 2, pp. 5-11]): some `UniformPACLearner` with polynomial-time sample
count `m n` achieves error `1 / 2 - 1 / p n` with success probability at least `1 / r n` for
polynomially bounded positive `p, r` and all sufficiently large `n`. -/
def WeakUniformPACLearnable (C : ∀ n, ConceptClass (BitString n) Bool) : Prop :=
  ∃ (L : UniformPACLearner) (m p r : ℕ → ℕ), ComputableInPolyTime m encUnary encUnary ∧
    PolynomiallyBounded p ∧ PolynomiallyBounded r ∧ (∀ n, 0 < p n) ∧ (∀ n, 0 < r n) ∧
    ∀ᶠ n in Filter.atTop, L.LearnsAt n (m n) (C n) (1 / 2 - 1 / (p n : ℝ)) (1 - 1 / (r n : ℝ))

/-- Unfold `WeakUniformPACLearnable`. -/
theorem weakUniformPACLearnable_iff : WeakUniformPACLearnable C ↔
    ∃ (L : UniformPACLearner) (m p r : ℕ → ℕ), ComputableInPolyTime m encUnary encUnary ∧
      PolynomiallyBounded p ∧ PolynomiallyBounded r ∧ (∀ n, 0 < p n) ∧ (∀ n, 0 < r n) ∧
      ∀ᶠ n in Filter.atTop, L.LearnsAt n (m n) (C n) (1 / 2 - 1 / (p n : ℝ)) (1 - 1 / (r n : ℝ)) :=
  Iff.rfl

/-- `WeakUniformPACLearnable` is monotone in smaller concept classes. -/
theorem WeakUniformPACLearnable.mono (hL : WeakUniformPACLearnable C)
    (hC : ∀ᶠ n in Filter.atTop, C' n ⊆ C n) : WeakUniformPACLearnable C' := by
  obtain ⟨L, m, p, r, hm, hp, hr, hp0, hr0, hLe⟩ := hL
  exact ⟨L, m, p, r, hm, hp, hr, hp0, hr0, by
    filter_upwards [hLe, hC] with n hn hCn using hn.mono hCn le_rfl le_rfl⟩

/-- Constant-parameter uniform PAC learnability with `ε < 1 / 2` and `δ < 1` implies
`WeakUniformPACLearnable`. -/
theorem UniformPACLearnableAt.weakUniformPACLearnable {ε δ : ℝ}
    (hL : UniformPACLearnableAt C (fun _ => ε) (fun _ => δ)) (hε : ε < 1 / 2) (hδ : δ < 1) :
    WeakUniformPACLearnable C := by
  obtain ⟨L, m, hm, hLe⟩ := hL
  let P : ℕ := max 1 ⌈(1 / 2 - ε)⁻¹⌉₊
  let R : ℕ := max 1 ⌈(1 - δ)⁻¹⌉₊
  have hceil {t : ℝ} (ht : 0 < t) : 1 / ((max 1 ⌈t⁻¹⌉₊ : ℕ) : ℝ) ≤ t := by
    have hpos : 0 < max 1 ⌈t⁻¹⌉₊ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    rw [one_div]
    exact (inv_le_comm₀ (Nat.cast_pos.mpr hpos) ht).mpr
      ((Nat.le_ceil t⁻¹).trans (by exact_mod_cast le_max_right 1 ⌈t⁻¹⌉₊))
  refine ⟨L, m, fun _ => P, fun _ => R, hm, PolynomiallyBounded.const P,
    PolynomiallyBounded.const R, fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hLe] with n hn using
    hn.mono subset_rfl (by linarith [hceil (by linarith : 0 < 1 / 2 - ε)])
      (by linarith [hceil (by linarith : 0 < 1 - δ)])

/-- Strong representation-independent uniform PPT distribution-free PAC learnability
([KearnsValiant1994, Section 2, pp. 5-11]): a single uniform PPT algorithm `learn n a b rows`
receiving unary `(n, a, b)` and `m n a b` i.i.d. examples outputs a polynomial-time evaluatable
hypothesis of error at most `1 / a` with failure probability at most `1 / b` for every concept in
`C n`, every input distribution `D : PMF (BitString n)`, all `a, b ≥ 1`, and all large `n`. -/
def UniformPACLearnable (C : ∀ n, ConceptClass (BitString n) Bool) : Prop :=
  ∃ (learn : ℕ → ℕ → ℕ → List (List Bool × Bool) → ProbComp (List Bool))
    (eval : List Bool × List Bool → Bool) (m : ℕ → ℕ → ℕ → ℕ),
    IsPPTOn (encProd encUnary (encProd encUnary (encProd encUnary Validation.encRows))) encBits
      (fun p => learn p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    ComputableInPolyTime eval Validation.encEval encBool ∧
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => m p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encUnary ∧
    ∀ᶠ n in Filter.atTop, ∀ a b : ℕ, 0 < a → 0 < b → ∀ f ∈ C n, ∀ D : PMF (BitString n),
      (((sampleRows D f (m n a b)).bind fun rows => ProbComp.eval (learn n a b rows)).toOuterMeasure
        {h | 1 / (a : ℝ) < distError D f (fun x => eval (h, List.ofFn x))}).toReal ≤ 1 / (b : ℝ)

/-- Unfold `UniformPACLearnable`. -/
theorem uniformPACLearnable_iff : UniformPACLearnable C ↔
    ∃ (learn : ℕ → ℕ → ℕ → List (List Bool × Bool) → ProbComp (List Bool))
      (eval : List Bool × List Bool → Bool) (m : ℕ → ℕ → ℕ → ℕ),
      IsPPTOn (encProd encUnary (encProd encUnary (encProd encUnary Validation.encRows))) encBits
        (fun p => learn p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ComputableInPolyTime eval Validation.encEval encBool ∧
      ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => m p.1 p.2.1 p.2.2)
        (encProd encUnary (encProd encUnary encUnary)) encUnary ∧
      ∀ᶠ n in Filter.atTop, ∀ a b : ℕ, 0 < a → 0 < b → ∀ f ∈ C n, ∀ D : PMF (BitString n),
        (((sampleRows D f (m n a b)).bind fun rows =>
          ProbComp.eval (learn n a b rows)).toOuterMeasure
            {h | 1 / (a : ℝ) < distError D f (fun x => eval (h, List.ofFn x))}).toReal ≤
          1 / (b : ℝ) :=
  Iff.rfl

/-- `UniformPACLearnable` is monotone in smaller concept classes. -/
theorem UniformPACLearnable.mono (hL : UniformPACLearnable C)
    (hC : ∀ᶠ n in Filter.atTop, C' n ⊆ C n) : UniformPACLearnable C' := by
  obtain ⟨learn, eval, m, hlearn, heval, hm, hLe⟩ := hL
  refine ⟨learn, eval, m, hlearn, heval, hm, ?_⟩
  filter_upwards [hLe, hC] with n hn hCn a b ha hb f hf D using hn a b ha hb f (hCn hf) D

/-- Specializing a strong uniform PAC learner to any polynomial-time positive schedules `(p, r)`
yields `UniformPACLearnableAt C (1 / p) (1 / r)`. -/
theorem UniformPACLearnable.uniformPACLearnableAt (hC : UniformPACLearnable C)
    {p r : ℕ → ℕ} (hp : ComputableInPolyTime p encUnary encUnary)
    (hr : ComputableInPolyTime r encUnary encUnary)
    (hp0 : ∀ᶠ n in Filter.atTop, 0 < p n) (hr0 : ∀ᶠ n in Filter.atTop, 0 < r n) :
    UniformPACLearnableAt C (fun n => 1 / (p n : ℝ)) (fun n => 1 / (r n : ℝ)) := by
  obtain ⟨learn, eval, m, hlearn, heval, hm, hLe⟩ := hC
  refine ⟨⟨fun n rows => learn n (p n) (r n) rows, hlearn.preprocess
    (prepare := fun q : ℕ × List (List Bool × Bool) => (q.1, p q.1, r q.1, q.2))
    (by realize_ppt [Validation.encRows]), eval, heval⟩, fun n => m n (p n) (r n),
    hm.comp (show ComputableInPolyTime (fun n => (n, p n, r n)) encUnary
      (encProd encUnary (encProd encUnary encUnary)) by realize_ppt), ?_⟩
  filter_upwards [hLe, hp0, hr0] with n hn hp0n hr0n f hf D using
    hn (p n) (r n) hp0n hr0n f hf D

/-- Strong uniform PPT PAC learnability implies weak uniform PPT PAC learnability. -/
theorem UniformPACLearnable.weakUniformPACLearnable (hC : UniformPACLearnable C) :
    WeakUniformPACLearnable C :=
  (hC.uniformPACLearnableAt (ComputableInPolyTime.const 4) (ComputableInPolyTime.const 2)
    (Filter.Eventually.of_forall fun _ => by decide)
    (Filter.Eventually.of_forall fun _ => by decide)).weakUniformPACLearnable
      (by norm_num) (by norm_num)

end Learnability

/-! ### Polynomial-time sample-validation wrapper (`Validation.check`) -/

/-- Holdout batch size `2 * P ^ 2 * (k + 2)` for validating margin `1 / P` at confidence parameter
`k`. -/
@[expose] def validationSamples (P k : ℕ) : ℕ :=
  2 * P ^ 2 * (k + 2)

/-- Agreement cutoff `(P + 1) * P * (k + 2) = validationSamples P k * (1 / 2 + 1 / (2 * P))` for
`Validation.check`. -/
@[expose] def validationCutoff (P k : ℕ) : ℕ :=
  (P + 1) * P * (k + 2)

/-- `validationSamples` is computable in polynomial time in unary `(P, k)`. -/
theorem computableInPolyTime_validationSamples :
    ComputableInPolyTime (fun p : ℕ × ℕ => validationSamples p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold validationSamples
  simp_rw [sq]
  realize_ppt

/-- `validationCutoff` is computable in polynomial time in unary `(P, k)`. -/
theorem computableInPolyTime_validationCutoff :
    ComputableInPolyTime (fun p : ℕ × ℕ => validationCutoff p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold validationCutoff
  realize_ppt

private theorem validationCutoff_eq_samples_mul {P : ℕ} (hP : 0 < P) (k : ℕ) :
    (validationCutoff P k : ℝ) =
      (validationSamples P k : ℝ) * (1 / 2 + 1 / (2 * (P : ℝ))) := by
  have hPne : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  unfold validationCutoff validationSamples
  push_cast
  field_simp [hPne]

private theorem validation_hoeffding_exponent_eq {P : ℕ} (hP : 0 < P) (k : ℕ) :
    -2 * (Fintype.card (Fin (validationSamples P k)) : ℝ) * (1 / (2 * (P : ℝ))) ^ 2 =
      -((k + 2 : ℕ) : ℝ) := by
  have hPne : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  rw [Fintype.card_fin]
  unfold validationSamples
  push_cast
  field_simp [hPne]

private theorem exp_neg_add_two_le_quarter (k : ℕ) : Real.exp (-((k + 2 : ℕ) : ℝ)) ≤ 1 / 4 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h3 : Real.exp (-((k + 2 : ℕ) : ℝ)) ≤ (Real.exp 2)⁻¹ := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by simp)
  rw [one_div]
  exact h3.trans (inv_anti₀ (by norm_num) h2)

/-- Distribution-free Hoeffding lower-tail bound for `Validation.check`: if `L.hypothesis n h` has
error at most `1 / 2 - 1 / P` under `D`, then `Validation.check L.eval` rejects on a holdout batch
of `validationSamples P k` i.i.d. examples with probability at most `exp(-(k + 2))`. -/
theorem toOuterMeasure_check_false_le {n P k : ℕ} (hP : 0 < P) (L : UniformPACLearner)
    (D : PMF (BitString n)) (f : BooleanFunction n) (h : List Bool)
    (herr : distError D f (L.hypothesis n h) ≤ 1 / 2 - 1 / (P : ℝ)) :
    ((sampleRows D f (validationSamples P k)).toOuterMeasure
      {rows | Validation.check L.eval ⟨validationCutoff P k, h, rows⟩ = false}).toReal ≤
      Real.exp (-((k + 2 : ℕ) : ℝ)) := by
  set m : ℕ := validationSamples P k
  have hPne : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  have hH := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin m => D)
    (fun _ a => if L.hypothesis n h a = f a then (1 : ℝ) else 0)
    (fun _ a _ => by split_ifs <;> norm_num) (show 0 ≤ (1 : ℝ) / (2 * P) by positivity)
  rw [validation_hoeffding_exponent_eq hP k] at hH
  rw [sampleRows, PMF.toOuterMeasure_map_apply]
  refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((PMF.pi fun _ : Fin m => D).toOuterMeasure.mono fun xs hxs => ?_)).trans hH
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Validation.check,
    Validation.score_rows h f (L.hypothesis n h) xs (fun _ => rfl), decide_eq_false_iff_not,
    not_le] at hxs
  simp only [Set.mem_ofPred_eq, ← one_sub_distError_eq_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.natCast_card_filter, ← QueryLearner.agreeCount_eq_card]
  have hxsR : (QueryLearner.agreeCount f (L.hypothesis n h) xs : ℝ) < validationCutoff P k := by
    exact_mod_cast hxs
  have hcut := validationCutoff_eq_samples_mul hP k
  have h1 := mul_le_mul_of_nonneg_left (show 1 / 2 + 1 / (P : ℝ) ≤
    1 - distError D f (L.hypothesis n h) by linarith) (Nat.cast_nonneg (α := ℝ) m)
  have h2 : (m : ℝ) * (1 / 2 + 1 / (P : ℝ)) - (m : ℝ) * (1 / (2 * P)) =
      (m : ℝ) * (1 / 2 + 1 / (2 * P)) := by
    field_simp [hPne]
    ring
  linarith

/-- Distribution-free Hoeffding upper-tail bound for `Validation.check`: if `L.hypothesis n h` has
error at least `1 / 2` under `D`, then `Validation.check L.eval` accepts on a holdout batch of
`validationSamples P k` i.i.d. examples with probability at most `exp(-(k + 2))`. -/
theorem toOuterMeasure_check_true_le {n P k : ℕ} (hP : 0 < P) (L : UniformPACLearner)
    (D : PMF (BitString n)) (f : BooleanFunction n) (h : List Bool)
    (herr : 1 / 2 ≤ distError D f (L.hypothesis n h)) :
    ((sampleRows D f (validationSamples P k)).toOuterMeasure
      {rows | Validation.check L.eval ⟨validationCutoff P k, h, rows⟩ = true}).toReal ≤
      Real.exp (-((k + 2 : ℕ) : ℝ)) := by
  set m : ℕ := validationSamples P k
  have hH := PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin m => D)
    (fun _ a => if L.hypothesis n h a = f a then (1 : ℝ) else 0)
    (fun _ a _ => by split_ifs <;> norm_num) (show 0 ≤ (1 : ℝ) / (2 * P) by positivity)
  rw [validation_hoeffding_exponent_eq hP k] at hH
  rw [sampleRows, PMF.toOuterMeasure_map_apply]
  refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((PMF.pi fun _ : Fin m => D).toOuterMeasure.mono fun xs hxs => ?_)).trans hH
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Validation.check,
    Validation.score_rows h f (L.hypothesis n h) xs (fun _ => rfl), decide_eq_true_eq] at hxs
  simp only [Set.mem_ofPred_eq, ← one_sub_distError_eq_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.natCast_card_filter, ← QueryLearner.agreeCount_eq_card]
  have hxsR : (validationCutoff P k : ℝ) ≤ QueryLearner.agreeCount f (L.hypothesis n h) xs := by
    exact_mod_cast hxs
  have hcut := validationCutoff_eq_samples_mul hP k
  have h1 := mul_le_mul_of_nonneg_left (show 1 - distError D f (L.hypothesis n h) ≤ 1 / 2 by
    linarith) (Nat.cast_nonneg (α := ℝ) m)
  linarith

namespace UniformPACLearner

/-- Polynomial-time sample-validation prediction wrapper reusing `Validation.check`: tests
hypothesis `h` on labeled holdout batch `valRows` against `cutoff`, returning `L.eval (h, x)` on
acceptance and a fresh fair coin on rejection. -/
noncomputable def validatedPredict (L : UniformPACLearner) (cutoff : ℕ) (h : List Bool)
    (valRows : List (List Bool × Bool)) (x : List Bool) : ProbComp Bool :=
  if Validation.check L.eval ⟨cutoff, h, valRows⟩ then
    pure (L.eval (h, x))
  else
    ProbComp.uniform Bool

/-- Unfold `L.validatedPredict`. -/
@[simp, scoped grind =]
theorem validatedPredict_eq (L : UniformPACLearner) (cutoff : ℕ) (h : List Bool)
    (valRows : List (List Bool × Bool)) (x : List Bool) :
    L.validatedPredict cutoff h valRows x =
      if Validation.check L.eval ⟨cutoff, h, valRows⟩ then
        pure (L.eval (h, x))
      else
        ProbComp.uniform Bool := by
  unfold validatedPredict
  rfl

/-- `Validation.check L.eval` on `(cutoff, h, rows)` is computable in polynomial time. -/
theorem computableInPolyTime_check (L : UniformPACLearner) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool × Bool) =>
        Validation.check L.eval ⟨p.1, p.2.1, p.2.2⟩)
      (encProd encUnary (encProd encBits Validation.encRows)) encBool := by
  have _ : ComputableInPolyTime L.eval (encProd encBits encBits) encBool := L.eval_ppt
  unfold Validation.check Validation.score Validation.encRows
  polytime

/-- `L.validatedPredict` is uniformly strict PPT. -/
theorem isPPTOn_validatedPredict (L : UniformPACLearner) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd Validation.encRows encBits))) encBool
      (fun p => L.validatedPredict p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let encIn := encProd encUnary (encProd encBits (encProd Validation.encRows encBits))
  have hcond := L.computableInPolyTime_check.comp
    (show ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool × Bool) × List Bool => (p.1, p.2.1, p.2.2.1))
      encIn (encProd encUnary (encProd encBits Validation.encRows)) by
      realize_ppt [encIn, Validation.encRows])
  have hthen : IsPPTOn encIn encBool (fun p => pure (L.eval (p.2.1, p.2.2.2))) :=
    (L.eval_ppt.comp (show ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool × Bool) × List Bool => (p.2.1, p.2.2.2))
      encIn Validation.encEval by
      realize_ppt [encIn, Validation.encEval, Validation.encRows])).isPPTOn
  have helse : IsPPTOn encIn encBool (fun _ => ProbComp.uniform Bool) := by
    realize_ppt [encIn, Validation.encRows]
  simpa only [validatedPredict, Validation.check, decide_eq_true_eq] using
    IsPPTOn.ite hcond hthen helse

end UniformPACLearner

private theorem tsum_toReal_indicator_eq_toOuterMeasure {α : Type*} (μ : PMF α) (s : Set α)
    [DecidablePred (· ∈ s)] :
    (∑' a, (μ a).toReal * (if a ∈ s then (1 : ℝ) else 0)) = (μ.toOuterMeasure s).toReal := by
  have heq : μ.toOuterMeasure s = (μ.bind fun a => PMF.pure (decide (a ∈ s))) true := by
    rw [← PMF.toOuterMeasure_apply_singleton, show (μ.bind fun a => PMF.pure (decide (a ∈ s))) =
      μ.map (fun a => decide (a ∈ s)) from rfl, PMF.toOuterMeasure_map_apply]
    congr 1
    ext a
    simp
  rw [heq, PMF.bind_apply_toReal_tsum]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ s <;> simp [ha]

/-- Exact agreement probability of `L.validatedPredict` for a fixed hypothesis `h` averaged over a
holdout batch distribution `μval`: equals `1 / 2 + Pr[accept] * (1 / 2 - distError D f h)`. -/
theorem validatedPredict_fixed_eq {n : ℕ} (L : UniformPACLearner) (cutoff : ℕ)
    (D : PMF (BitString n)) (f : BooleanFunction n) (h : List Bool)
    (μval : PMF (List (List Bool × Bool))) :
    (((μval.bind fun valRows => D.bind fun x =>
        (ProbComp.eval (L.validatedPredict cutoff h valRows (List.ofFn x))).map fun b =>
          decide (b = f x)) true).toReal) =
      1 / 2 + (μval.toOuterMeasure {rows | Validation.check L.eval ⟨cutoff, h, rows⟩ = true}).toReal
        * (1 / 2 - distError D f (L.hypothesis n h)) := by
  classical
  let acc : Set (List (List Bool × Bool)) :=
    {rows | Validation.check L.eval ⟨cutoff, h, rows⟩ = true}
  have hstep (rows : List (List Bool × Bool)) :
      ((D.bind fun x => (ProbComp.eval (L.validatedPredict cutoff h rows (List.ofFn x))).map
          fun b => decide (b = f x)) true).toReal =
        1 / 2 + (1 / 2 - distError D f (L.hypothesis n h)) *
          (if rows ∈ acc then (1 : ℝ) else 0) := by
    by_cases hr : rows ∈ acc
    · simp only [hr, ↓reduceIte, UniformPACLearner.validatedPredict, show Validation.check L.eval
        ⟨cutoff, h, rows⟩ = true from hr, ProbComp.eval_pure, PMF.pure_map, mul_one]
      rw [show (1 : ℝ) / 2 + (1 / 2 - distError D f (L.hypothesis n h)) =
          1 - distError D f (L.hypothesis n h) by ring, one_sub_distError_eq_map_true]
      rfl
    · have hunif (b0 : Bool) : (((ProbComp.eval (ProbComp.uniform Bool)).map fun b =>
          decide (b = b0)) true).toReal = 1 / 2 := by
        rw [ProbComp.eval_uniform]
        cases b0 <;> simp [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
      simp only [hr, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero,
        UniformPACLearner.validatedPredict, Bool.eq_false_iff.mpr hr]
      rw [PMF.bind_apply_toReal_tsum]
      simp_rw [hunif]
      rw [tsum_mul_right, PMF.tsum_toReal, one_mul]
  rw [PMF.bind_apply_toReal_tsum]
  simp_rw [hstep]
  rw [PMF.tsum_toReal_mul_affine μval (1 / 2) (1 / 2 - distError D f (L.hypothesis n h))
    (PMF.summable_toReal_mul_of_abs_le μval _ (C := 1) fun _ _ => by split_ifs <;> norm_num),
    tsum_toReal_indicator_eq_toOuterMeasure]
  ring

private theorem validatedPredict_step_lower {n P k : ℕ} (hP : 0 < P) (L : UniformPACLearner)
    (D : PMF (BitString n)) (f : BooleanFunction n) (h : List Bool) :
    let acc := ((sampleRows D f (validationSamples P k)).toOuterMeasure
      {rows | Validation.check L.eval ⟨validationCutoff P k, h, rows⟩ = true}).toReal
    (if distError D f (L.hypothesis n h) ≤ 1 / 2 - 1 / (P : ℝ) then
        (1 : ℝ) / (2 * P) else 0) - Real.exp (-((k + 2 : ℕ) : ℝ)) / 2 ≤
      acc * (1 / 2 - distError D f (L.hypothesis n h)) := by
  intro acc
  set e := distError D f (L.hypothesis n h)
  have hacc0 : 0 ≤ acc := ENNReal.toReal_nonneg
  have hexp0 : 0 ≤ Real.exp (-((k + 2 : ℕ) : ℝ)) := (Real.exp_pos _).le
  by_cases hgood : e ≤ 1 / 2 - 1 / (P : ℝ)
  · simp only [hgood, ↓reduceIte]
    have hcomp := PMF.toOuterMeasure_toReal_add_compl (sampleRows D f (validationSamples P k))
      {rows | Validation.check L.eval ⟨validationCutoff P k, h, rows⟩ = true}
    have hfal := (toOuterMeasure_check_false_le hP L D f h hgood).trans
      (exp_neg_add_two_le_quarter k)
    rw [show {rows : List (List Bool × Bool) |
        Validation.check L.eval ⟨validationCutoff P k, h, rows⟩ = true}ᶜ =
        {rows | Validation.check L.eval ⟨validationCutoff P k, h, rows⟩ = false} from
      Set.ext fun _ => by simp] at hcomp
    have h1 : (1 : ℝ) / (2 * P) = 1 / 2 * (1 / (P : ℝ)) := by ring
    nlinarith [show (0 : ℝ) ≤ 1 / (P : ℝ) by positivity]
  · simp only [hgood, ↓reduceIte, zero_sub]
    by_cases hmid : e ≤ 1 / 2
    · nlinarith
    · have := toOuterMeasure_check_true_le (k := k) hP L D f h (le_of_not_ge hmid)
      have := distError_le_one D f (L.hypothesis n h)
      nlinarith

/-- **Validated weak-learner prediction lower bound**: if `L` learns `f` on `D` from `m` examples
with error `1 / 2 - 1 / P` and failure probability `1 - 1 / R`, then training `L` on `m` examples,
validating with `Validation.check` on `validationSamples P k` holdout examples, and predicting with
`L.validatedPredict` agrees with `f` on a fresh draw `x ~ D` with probability at least
`1 / 2 + 1 / (2 * P * R) - exp(-(k + 2)) / 2`. -/
theorem prob_validatedPredict_eq_ge {n m P R k : ℕ} (hP : 0 < P)
    (L : UniformPACLearner) (D : PMF (BitString n)) (f : BooleanFunction n)
    (hL : L.LearnsOn D f m (1 / 2 - 1 / (P : ℝ)) (1 - 1 / (R : ℝ))) :
    1 / 2 + 1 / (2 * (P : ℝ) * (R : ℝ)) - Real.exp (-((k + 2 : ℕ) : ℝ)) / 2 ≤
      ((((sampleRows D f m).bind fun trainRows =>
          (ProbComp.eval (L.learn n trainRows)).bind fun h =>
            (sampleRows D f (validationSamples P k)).bind fun valRows =>
              D.bind fun x =>
                (ProbComp.eval (L.validatedPredict (validationCutoff P k) h valRows
                  (List.ofFn x))).map fun b => decide (b = f x)) true).toReal) := by
  classical
  rw [← PMF.bind_bind]
  set μh := (sampleRows D f m).bind fun rows => ProbComp.eval (L.learn n rows)
  let good : Set (List Bool) := {h | distError D f (L.hypothesis n h) ≤ 1 / 2 - 1 / (P : ℝ)}
  have hgood_prob : 1 / (R : ℝ) ≤ (μh.toOuterMeasure good).toReal := by
    have := PMF.toOuterMeasure_toReal_add_compl μh good
    have heq : goodᶜ = {h | 1 / 2 - 1 / (P : ℝ) < distError D f (L.hypothesis n h)} :=
      Set.ext fun _ => by simp [good]
    linarith [heq ▸ UniformPACLearner.learnsOn_iff.mp hL]
  rw [PMF.bind_apply_toReal_tsum]
  have hsR : Summable fun h => (μh h).toReal *
      (((sampleRows D f (validationSamples P k)).bind fun valRows => D.bind fun x =>
        (ProbComp.eval (L.validatedPredict (validationCutoff P k) h valRows (List.ofFn x))).map
          fun b => decide (b = f x)) true).toReal :=
    PMF.summable_toReal_mul_of_abs_le μh _ (C := 1) fun _ _ =>
      (abs_of_nonneg ENNReal.toReal_nonneg).trans_le
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one _ _))
  simp_rw [validatedPredict_fixed_eq] at hsR ⊢
  have hind : Summable fun h => (μh h).toReal * (if h ∈ good then (1 : ℝ) else 0) :=
    PMF.summable_toReal_mul_of_abs_le μh _ (C := 1) fun _ _ => by split_ifs <;> norm_num
  have hsL : Summable fun h => (μh h).toReal * (1 / 2 - Real.exp (-((k + 2 : ℕ) : ℝ)) / 2 +
      (1 / (2 * (P : ℝ))) * (if h ∈ good then (1 : ℝ) else 0)) := by
    simpa only [mul_add, mul_left_comm _ (1 / (2 * (P : ℝ)))] using
      ((PMF.summable_toReal μh).mul_right _).add (hind.mul_left _)
  have hmono := PMF.tsum_toReal_mul_mono_support μh hsL hsR fun h _ => by
    have hstep := validatedPredict_step_lower (k := k) hP L D f h
    by_cases hh : distError D f (L.hypothesis n h) ≤ 1 / 2 - 1 / (P : ℝ) <;>
      · simp only [good, Set.mem_ofPred_eq, hh, ↓reduceIte, mul_one, mul_zero] at hstep ⊢
        linarith
  rw [PMF.tsum_toReal_mul_affine μh _ _ hind, tsum_toReal_indicator_eq_toOuterMeasure] at hmono
  have := mul_le_mul_of_nonneg_left hgood_prob (show (0 : ℝ) ≤ 1 / (2 * P) by positivity)
  have : (1 : ℝ) / (2 * P) * (1 / (R : ℝ)) = 1 / (2 * (P : ℝ) * (R : ℝ)) := by ring
  linarith

/-- **Two-sided distinguishing advantage of `validatedPredict`**: when `D = (1/2) D₀ + (1/2) D₁`
with `f = false` on `D₀.support` and `f = true` on `D₁.support`, if `L` learns `f` on `D` with
error `1 / 2 - 1 / P` and failure probability `1 - 1 / R`, then running `L` and `validatedPredict`
outputs `true` more often on `D₁` than on `D₀` by at least `1 / (P * R) - exp(-(k + 2))`. -/
theorem prob_validatedPredict_diff_ge {n m P R k : ℕ} (hP : 0 < P)
    (L : UniformPACLearner) (D₀ D₁ : PMF (BitString n)) (f : BooleanFunction n)
    (hf₀ : ∀ x ∈ D₀.support, f x = false) (hf₁ : ∀ x ∈ D₁.support, f x = true)
    (hL : L.LearnsOn ((PMF.uniformOfFintype Bool).bind fun b => if b then D₁ else D₀) f m
      (1 / 2 - 1 / (P : ℝ)) (1 - 1 / (R : ℝ))) :
    let D := (PMF.uniformOfFintype Bool).bind fun b => if b then D₁ else D₀
    let run (Dtest : PMF (BitString n)) : PMF Bool :=
      (sampleRows D f m).bind fun trainRows => (ProbComp.eval (L.learn n trainRows)).bind fun h =>
        (sampleRows D f (validationSamples P k)).bind fun valRows => Dtest.bind fun x =>
          ProbComp.eval (L.validatedPredict (validationCutoff P k) h valRows (List.ofFn x))
    1 / ((P : ℝ) * (R : ℝ)) - Real.exp (-((k + 2 : ℕ) : ℝ)) ≤
      (run D₁ true).toReal - (run D₀ true).toReal := by
  intro D run
  have hmain := prob_validatedPredict_eq_ge (k := k) hP L D f hL
  let pred := (sampleRows D f m).bind fun trainRows => (ProbComp.eval (L.learn n trainRows)).bind
    fun h => (sampleRows D f (validationSamples P k)).map fun valRows => (h, valRows)
  have hrun (Dtest : PMF (BitString n)) : run Dtest = pred.bind fun p => Dtest.bind fun x =>
      ProbComp.eval (L.validatedPredict (validationCutoff P k) p.1 p.2 (List.ofFn x)) := by
    simp [run, pred, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hmix : ((sampleRows D f m).bind fun trainRows => (ProbComp.eval (L.learn n trainRows)).bind
      fun h => (sampleRows D f (validationSamples P k)).bind fun valRows => D.bind fun x =>
        (ProbComp.eval (L.validatedPredict (validationCutoff P k) h valRows (List.ofFn x))).map
          fun b => decide (b = f x)) = (PMF.uniformOfFintype Bool).bind fun bit =>
      if bit then run D₁ else (run D₀).map Bool.not := by
    refine (show _ = pred.bind fun p => (PMF.uniformOfFintype Bool).bind fun bit =>
          (if bit then D₁ else D₀).bind fun x =>
            (ProbComp.eval (L.validatedPredict (validationCutoff P k) p.1 p.2 (List.ofFn x))).map
              fun b => decide (b = f x) by
      simp [pred, D, PMF.bind_bind, PMF.bind_map, Function.comp_def]).trans ?_
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun bit => ?_)
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, hrun D₀, PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_congr_on_support _ _ _ fun x hx =>
        by rw [show (fun b : Bool => decide (b = f x)) = Bool.not from
            funext fun b => by cases b <;> simp [hf₀ x hx]]
    · simp only [↓reduceIte, hrun D₁]
      exact PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_congr_on_support _ _ _ fun x hx =>
        by rw [show (fun b : Bool => decide (b = f x)) = id from
            funext fun b => by cases b <;> simp [hf₁ x hx], PMF.map_id]
  rw [hmix, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hmain
  have hnot : (((run D₀).map Bool.not) true).toReal = 1 - (run D₀ true).toReal := by
    rw [← Cslib.Probability.PMF.toReal_false_eq_one_sub (run D₀)]
    exact congrArg ENNReal.toReal (by simp [PMF.map_apply, tsum_fintype])
  simp only [↓reduceIte, Bool.false_eq_true, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, hnot] at hmain
  have : 1 / ((P : ℝ) * (R : ℝ)) = 2 * (1 / (2 * (P : ℝ) * (R : ℝ))) := by ring
  linarith

/-! ### Pitt-Warmuth (1990) prediction-preserving reductions -/

/-- A uniform polynomial-time **prediction-preserving reduction** from concept family `C₁` to
concept family `C₂` ([PittWarmuth1990]): a polynomial-time instance transformation `mapWord n`
mapping `n`-bit inputs to `dim n`-bit inputs (with `dim n → ∞`) together with a concept mapping
`mapConcept n` sending `C₁ n` into `C₂ (dim n)` while preserving all labels. -/
structure PredictionPreservingReduction
    (C₁ C₂ : ∀ n, ConceptClass (BitString n) Bool) where
  /-- Target dimension `dim n` for source dimension `n`. -/
  dim : ℕ → ℕ
  /-- `dim` is computable in polynomial time in unary. -/
  dim_ppt : ComputableInPolyTime dim encUnary encUnary
  /-- `dim n → ∞` as `n → ∞`. -/
  dim_tendsto : Filter.Tendsto dim Filter.atTop Filter.atTop
  /-- Polynomial-time instance transformation on raw bit words. -/
  mapWord : ℕ → List Bool → List Bool
  /-- `mapWord` is computable in polynomial time. -/
  mapWord_ppt : ComputableInPolyTime (fun p : ℕ × List Bool => mapWord p.1 p.2)
    (encProd encUnary encBits) encBits
  /-- `mapWord n` maps every `n`-bit word to a `(dim n)`-bit word. -/
  length_mapWord : ∀ n (w : List Bool), w.length = n → (mapWord n w).length = dim n
  /-- Concept mapping from `n`-bit Boolean functions to `dim n`-bit Boolean functions. -/
  mapConcept : ∀ n, BooleanFunction n → BooleanFunction (dim n)
  /-- `mapConcept n` sends `C₁ n` into `C₂ (dim n)` for all large `n`. -/
  mapConcept_mem : ∀ᶠ n in Filter.atTop, ∀ f ∈ C₁ n, mapConcept n f ∈ C₂ (dim n)
  /-- Label preservation for all large `n`. -/
  mapConcept_apply : ∀ᶠ n in Filter.atTop, ∀ f ∈ C₁ n, ∀ x : BitString n,
    mapConcept n f (BitString.ofList (dim n) (mapWord n (List.ofFn x))) = f x

namespace PredictionPreservingReduction

section Ops

variable {C₁ C₂ : ∀ n, ConceptClass (BitString n) Bool} (R : PredictionPreservingReduction C₁ C₂)

/-- The bitstring-level instance transformation `BitString n → BitString (R.dim n)`. -/
@[expose] def mapInput (n : ℕ) (x : BitString n) : BitString (R.dim n) :=
  BitString.ofList (R.dim n) (R.mapWord n (List.ofFn x))

/-- Converting `R.mapInput n x` back to a bit list recovers `R.mapWord n (List.ofFn x)`. -/
@[simp, scoped grind =]
theorem ofFn_mapInput (n : ℕ) (x : BitString n) :
    List.ofFn (R.mapInput n x) = R.mapWord n (List.ofFn x) :=
  BitString.ofFn_ofList (R.length_mapWord n (List.ofFn x) List.length_ofFn)

/-- Identity prediction-preserving reduction. -/
@[expose] def refl (C : ∀ n, ConceptClass (BitString n) Bool) :
    PredictionPreservingReduction C C where
  dim := id
  dim_ppt := ComputableInPolyTime.id'
  dim_tendsto := Filter.tendsto_id
  mapWord _ w := w
  mapWord_ppt := by realize_ppt
  length_mapWord _ _ hw := hw
  mapConcept _ f := f
  mapConcept_mem := Filter.Eventually.of_forall fun _ _ hf => hf
  mapConcept_apply := Filter.Eventually.of_forall fun _ _ _ x => by simp

/-- Transitive composition of two prediction-preserving reductions ([PittWarmuth1990]). -/
@[expose] def trans {C₃ : ∀ n, ConceptClass (BitString n) Bool}
    (R₂ : PredictionPreservingReduction C₂ C₃) : PredictionPreservingReduction C₁ C₃ where
  dim n := R₂.dim (R.dim n)
  dim_ppt := R₂.dim_ppt.comp R.dim_ppt
  dim_tendsto := R₂.dim_tendsto.comp R.dim_tendsto
  mapWord n w := R₂.mapWord (R.dim n) (R.mapWord n w)
  mapWord_ppt := by
    have _ := R.dim_ppt
    have _ := R.mapWord_ppt
    exact R₂.mapWord_ppt.comp (show ComputableInPolyTime
      (fun p : ℕ × List Bool => (R.dim p.1, R.mapWord p.1 p.2))
      (encProd encUnary encBits) (encProd encUnary encBits) by realize_ppt)
  length_mapWord n w hw := R₂.length_mapWord (R.dim n) _ (R.length_mapWord n w hw)
  mapConcept n f := R₂.mapConcept (R.dim n) (R.mapConcept n f)
  mapConcept_mem := by
    filter_upwards [R.mapConcept_mem, R.dim_tendsto.eventually R₂.mapConcept_mem] with
      n h1 h2 f hf using h2 _ (h1 f hf)
  mapConcept_apply := by
    filter_upwards [R.mapConcept_mem, R.mapConcept_apply,
      R.dim_tendsto.eventually R₂.mapConcept_apply] with n hmem h1 h2 f hf x
    have hstep := h2 _ (hmem f hf) (BitString.ofList (R.dim n) (R.mapWord n (List.ofFn x)))
    rw [BitString.ofFn_ofList (R.length_mapWord n (List.ofFn x) List.length_ofFn)] at hstep
    exact hstep.trans (h1 f hf x)

private theorem computableInPolyTime_mapRows :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) => p.2.map fun r => (R.mapWord p.1 r.1, r.2))
      (encProd encUnary Validation.encRows) Validation.encRows := by
  have hrow : ComputableInPolyTime
      (fun p : ℕ × (List Bool × Bool) => (R.mapWord p.1 p.2.1, p.2.2))
      (encProd encUnary (encProd encBits encBool)) (encProd encBits encBool) := by
    have _ := R.mapWord_ppt
    realize_ppt
  unfold Validation.encRows
  exact ComputableInPolyTime.mapWith (encP := encUnary) (encA := encProd encBits encBool)
    (encB := encProd encBits encBool) hrow (by realize_ppt) (by realize_ppt)

/-- Pull back a `UniformPACLearner` for `C₂` along `R` to obtain a `UniformPACLearner` for `C₁`. -/
noncomputable def pullbackLearner (L : UniformPACLearner) : UniformPACLearner where
  learn n rows := L.learn (R.dim n) (rows.map fun r => (R.mapWord n r.1, r.2))
  learn_ppt := by
    have _ := R.dim_ppt
    have _ := R.computableInPolyTime_mapRows
    exact L.learn_ppt.preprocess
      (prepare := fun p : ℕ × List (List Bool × Bool) =>
        (R.dim p.1, p.2.map fun r => (R.mapWord p.1 r.1, r.2)))
      (by realize_ppt)
  eval p := L.eval (p.1, R.mapWord p.2.length p.2)
  eval_ppt := by
    have _ := R.mapWord_ppt
    exact L.eval_ppt.comp (show ComputableInPolyTime
      (fun p : List Bool × List Bool => (p.1, R.mapWord p.2.length p.2))
      Validation.encEval Validation.encEval by realize_ppt [Validation.encEval])

/-- Pointwise evaluation of a pulled-back learner's hypothesis composes `L.hypothesis` with
`R.mapInput`. -/
@[scoped grind =]
theorem hypothesis_pullbackLearner (L : UniformPACLearner) (n : ℕ) (code : List Bool)
    (x : BitString n) :
    (R.pullbackLearner L).hypothesis n code x = L.hypothesis (R.dim n) code (R.mapInput n x) := by
  simp only [UniformPACLearner.hypothesis, pullbackLearner, List.length_ofFn, ofFn_mapInput]

private theorem pullback_failProb_eq {n m : ℕ} (D : PMF (BitString n)) (f : BooleanFunction n)
    (learn : List (List Bool × Bool) → ProbComp (List Bool))
    (eval : List Bool × List Bool → Bool) (ε : ℝ)
    (happ : ∀ x : BitString n, R.mapConcept n f (R.mapInput n x) = f x) :
    (((sampleRows D f m).bind fun rows =>
        ProbComp.eval (learn (rows.map fun r => (R.mapWord n r.1, r.2)))).toOuterMeasure
      {h | ε < distError D f (fun x => eval (h, R.mapWord n (List.ofFn x)))}).toReal =
    (((sampleRows (D.map (R.mapInput n)) (R.mapConcept n f) m).bind fun rows =>
        ProbComp.eval (learn rows)).toOuterMeasure
      {h | ε < distError (D.map (R.mapInput n)) (R.mapConcept n f)
        (fun y => eval (h, List.ofFn y))}).toReal := by
  have hrows := map_sampleRows D f (R.mapInput n) (R.mapWord n) (R.mapConcept n f)
    (fun x => (R.ofFn_mapInput n x).symm) happ (m := m)
  have hbind : ((sampleRows D f m).bind fun rows =>
      ProbComp.eval (learn (rows.map fun r => (R.mapWord n r.1, r.2)))) =
      ((sampleRows (D.map (R.mapInput n)) (R.mapConcept n f) m).bind fun rows =>
        ProbComp.eval (learn rows)) := by
    rw [← hrows, PMF.bind_map]
    rfl
  have herr (h : List Bool) :
      distError D f (fun x => eval (h, R.mapWord n (List.ofFn x))) =
        distError (D.map (R.mapInput n)) (R.mapConcept n f) (fun y => eval (h, List.ofFn y)) := by
    rw [distError_map, show R.mapConcept n f ∘ R.mapInput n = f from funext happ]
    congr 1
    funext x
    simp only [Function.comp_apply, ofFn_mapInput]
  simp only [hbind, herr]

/-- Pointwise preservation of `LearnsAt` along a prediction-preserving reduction. -/
theorem learnsAt_pullbackLearner (L : UniformPACLearner) {n m : ℕ} {ε δ : ℝ}
    (hmem : ∀ f ∈ C₁ n, R.mapConcept n f ∈ C₂ (R.dim n))
    (happ : ∀ f ∈ C₁ n, ∀ x : BitString n, R.mapConcept n f (R.mapInput n x) = f x)
    (hL : L.LearnsAt (R.dim n) m (C₂ (R.dim n)) ε δ) :
    (R.pullbackLearner L).LearnsAt n m (C₁ n) ε δ := by
  intro f hf D
  have heq := R.pullback_failProb_eq D f (L.learn (R.dim n)) L.eval ε (happ f hf) (m := m)
  have hhyp (h : List Bool) : (R.pullbackLearner L).hypothesis n h =
      fun x => L.eval (h, R.mapWord n (List.ofFn x)) :=
    funext fun x => by
      simp only [R.hypothesis_pullbackLearner, UniformPACLearner.hypothesis_apply, ofFn_mapInput]
  have hhyp₂ (h : List Bool) : L.hypothesis (R.dim n) h = fun y => L.eval (h, List.ofFn y) := rfl
  simp only [UniformPACLearner.learnsOn_iff, hhyp]
  simpa only [pullbackLearner, hhyp₂, heq] using
    UniformPACLearner.learnsOn_iff.mp (hL.learnsOn (hmem f hf) (D.map (R.mapInput n)))

/-- **Pitt-Warmuth preservation of scheduled uniform PPT PAC learnability** ([PittWarmuth1990]). -/
theorem uniformPACLearnableAt {ε₁ δ₁ ε₂ δ₂ : ℕ → ℝ} (hL : UniformPACLearnableAt C₂ ε₂ δ₂)
    (hε : ∀ᶠ n in Filter.atTop, ε₂ (R.dim n) ≤ ε₁ n)
    (hδ : ∀ᶠ n in Filter.atTop, δ₂ (R.dim n) ≤ δ₁ n) :
    UniformPACLearnableAt C₁ ε₁ δ₁ := by
  obtain ⟨L, m, hm, hLe⟩ := hL
  refine ⟨R.pullbackLearner L, fun n => m (R.dim n), hm.comp R.dim_ppt, ?_⟩
  filter_upwards [R.mapConcept_mem, R.mapConcept_apply, R.dim_tendsto.eventually hLe, hε, hδ] with
    n hmem happ hLn hεn hδn using
    (R.learnsAt_pullbackLearner L hmem happ hLn).mono subset_rfl hεn hδn

section Transport
include R

/-- **Pitt-Warmuth preservation of weak uniform PPT PAC learnability** ([PittWarmuth1990]). -/
theorem weakUniformPACLearnable (hL : WeakUniformPACLearnable C₂) :
    WeakUniformPACLearnable C₁ := by
  obtain ⟨L, m, p, r, hm, hp, hr, hp0, hr0, hLe⟩ := hL
  refine ⟨R.pullbackLearner L, fun n => m (R.dim n), fun n => p (R.dim n), fun n => r (R.dim n),
    hm.comp R.dim_ppt, hp.comp R.dim_ppt.polynomiallyBounded,
    hr.comp R.dim_ppt.polynomiallyBounded, fun n => hp0 (R.dim n), fun n => hr0 (R.dim n), ?_⟩
  filter_upwards [R.mapConcept_mem, R.mapConcept_apply, R.dim_tendsto.eventually hLe] with
    n hmem happ hLn using R.learnsAt_pullbackLearner L hmem happ hLn

/-- **Pitt-Warmuth preservation of strong uniform PPT PAC learnability** ([PittWarmuth1990]). -/
theorem uniformPACLearnable (hL : UniformPACLearnable C₂) : UniformPACLearnable C₁ := by
  obtain ⟨learn, eval, m, hlearn, heval, hm, hLe⟩ := hL
  have _ := R.dim_ppt
  have hrows := R.computableInPolyTime_mapRows
  have _ := R.mapWord_ppt
  let learn₁ (n a b : ℕ) (rows : List (List Bool × Bool)) :=
    learn (R.dim n) a b (rows.map fun r => (R.mapWord n r.1, r.2))
  let eval₁ (p : List Bool × List Bool) := eval (p.1, R.mapWord p.2.length p.2)
  let enc4 := encProd encUnary (encProd encUnary (encProd encUnary Validation.encRows))
  refine ⟨learn₁, eval₁, fun n a b => m (R.dim n) a b,
    hlearn.preprocess (input := enc4)
      (prepare := fun p : ℕ × ℕ × ℕ × List (List Bool × Bool) =>
        (R.dim p.1, p.2.1, p.2.2.1, p.2.2.2.map fun r => (R.mapWord p.1 r.1, r.2))) (by
        have htr := hrows.comp (show ComputableInPolyTime
          (fun p : ℕ × ℕ × ℕ × List (List Bool × Bool) => (p.1, p.2.2.2)) enc4
          (encProd encUnary Validation.encRows) by realize_ppt [enc4, Validation.encRows])
        realize_ppt [enc4, Validation.encRows]),
    heval.comp (show ComputableInPolyTime
      (fun p : List Bool × List Bool => (p.1, R.mapWord p.2.length p.2))
      Validation.encEval Validation.encEval by realize_ppt [Validation.encEval]),
    hm.comp (show ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => (R.dim p.1, p.2.1, p.2.2))
      (encProd encUnary (encProd encUnary encUnary))
      (encProd encUnary (encProd encUnary encUnary)) by realize_ppt), ?_⟩
  filter_upwards [R.mapConcept_mem, R.mapConcept_apply, R.dim_tendsto.eventually hLe] with
    n hmem happ hLn a b ha hb f hf D
  have heq := R.pullback_failProb_eq D f (learn (R.dim n) a b) eval (1 / (a : ℝ)) (happ f hf)
    (m := m (R.dim n) a b)
  simpa only [learn₁, eval₁, List.length_ofFn, heq] using
    hLn a b ha hb (R.mapConcept n f) (hmem f hf) (D.map (R.mapInput n))

/-- Contrapositive transport of weak uniform PPT PAC unlearnability ([PittWarmuth1990]). -/
theorem not_weakUniformPACLearnable (hnot : ¬ WeakUniformPACLearnable C₁) :
    ¬ WeakUniformPACLearnable C₂ :=
  fun h => hnot (R.weakUniformPACLearnable h)

/-- Contrapositive transport of strong uniform PPT PAC unlearnability ([PittWarmuth1990]). -/
theorem not_uniformPACLearnable (hnot : ¬ UniformPACLearnable C₁) :
    ¬ UniformPACLearnable C₂ :=
  fun h => hnot (R.uniformPACLearnable h)

end Transport

end Ops

end PredictionPreservingReduction

/-! ### Inline non-vacuity witnesses -/

-- Non-vacuity witness: constant Boolean functions are strongly and weakly uniformly PPT
-- PAC-learnable from 1 example, and `PredictionPreservingReduction.refl` transports them.
private example :
    UniformPACLearnable (fun n => {f : BooleanFunction n | ∀ x y, f x = f y}) ∧
      WeakUniformPACLearnable (fun n => {f : BooleanFunction n | ∀ x y, f x = f y}) := by
  let C : ∀ n, ConceptClass (BitString n) Bool := fun n => {f | ∀ x y, f x = f y}
  have hstrong : UniformPACLearnable C := by
    refine ⟨fun _ _ _ rows => pure [(rows.headD ([], false)).2], fun p => p.1.headD false,
      fun _ _ _ => 1, by realize_ppt [Validation.encRows], by realize_ppt [Validation.encEval],
      by realize_ppt, Filter.Eventually.of_forall fun n a b ha hb f hf D => ?_⟩
    have hzero (x : BitString n) : distError D f (fun _ => f x) = 0 := by
      rw [show (fun _ : BitString n => f x) = f from funext fun y => hf x y, distError_self]
    rw [show ((sampleRows D f 1).bind fun rows => ProbComp.eval (pure [(rows.headD ([], false)).2]))
        = D.map fun x => [f x] by simp [sampleRows_succ, sampleRows_zero, PMF.map,
          Function.comp_def],
      PMF.toOuterMeasure_map_apply, show (fun x : BitString n => [f x]) ⁻¹'
        {h | 1 / (a : ℝ) < distError D f (fun _ => h.headD false)} = ∅ from Set.ext fun x => by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.headD_cons, hzero,
          Set.mem_empty_iff_false, iff_false, not_lt]
        positivity]
    simp [one_div]
  exact ⟨(PredictionPreservingReduction.refl C).uniformPACLearnable hstrong,
    hstrong.weakUniformPACLearnable⟩

end Cslib.MachineLearning.UniformLearning
