/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import CslibFrontier.MachineLearning.UniformLearning.MembershipOracle
public import CslibFrontier.MachineLearning.UniformLearning.Validation
public import CslibFrontier.MachineLearning.UniformLearning.ValidationCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform oracle-PPT learners and PRF unlearnability

A uniform polynomial-time membership-query learner (`UniformQueryLearner`) is a uniform strict
oracle-PPT algorithm (`IsOraclePPTOn`) that receives the input length `n` in unary, makes adaptive
queries to `membershipOracle f`, and outputs a hypothesis code `h : List Bool` evaluatable in
deterministic polynomial time (`ComputableInPolyTime eval Validation.encEval encBool`), including
De Morgan circuit prefixes via `Validation.runCode` (`UniformQueryLearner.ofCircuitCode`).

This module closes the three structural gaps documented in
`CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.GGM` and tracked on
[#4927](https://github.com/cslib-community/cslib-frontier/issues/4927):

1. **Uniform polynomial-time model.** Both the adaptive query phase and hypothesis evaluation are
   certified by uniform strict polynomial-time Turing-machine bounds (`IsOraclePPTOn` and
   `ComputableInPolyTime`), with no nonuniform circuits or fixed seeds.
2. **Multi-point fresh-sample distinguisher.** Given a learner `L` and polynomial accuracy
   parameters `(c, d)` giving margin `1 / P` with `P = (c + 1) * (n + 1) ^ d`,
   `prfLearnerDistinguisher L c d` runs `L` with length-normalized oracle queries, samples
   `m = 2 * P ^ 2 * (n + 2)` fresh uniform test points, queries the oracle on each, and checks via
   `Validation.check` whether empirical agreement reaches
   `(P + 1) * P * (n + 2) = m * (1 / 2 + 1 / (2 * P))`.
3. **Weak learning and polynomial-security PRFs.** Against any `BooleanPRF` or
   `PseudorandomFunction`, no uniform oracle-PPT learner even weakly learns any concept family
   containing the PRF support on infinitely many input lengths
   (`BooleanPRF.not_frequently_learnsAt`, `BooleanPRF.not_weaklyUniformQueryLearnable`,
   `PseudorandomFunction.not_weaklyUniformQueryLearnable`), matching [GGM1986, Section 4, Theorem 4
   and Corollary, pp. 802-804] and [Valiant1984, Sections 1 and 3, CACM pp. 1135, 1137].

## Main definitions

* `Cslib.MachineLearning.UniformLearning.UniformQueryLearner`: uniform strict oracle-PPT adaptive
  membership-query learner with polynomial-time hypothesis evaluator.
* `Cslib.MachineLearning.UniformLearning.UniformQueryLearner.ofCircuitCode`: constructor for
  learners emitting De Morgan circuit prefixes evaluated by `Validation.runCode`.
* `Cslib.MachineLearning.UniformLearning.UniformQueryLearner.hypothesis`: Boolean function denoted
  by a hypothesis code at arity `n`.
* `Cslib.MachineLearning.UniformLearning.UniformQueryLearner.LearnsAt`: learning a concept class at
  arity `n` with error `ε` and failure probability at most `δ`.
* `Cslib.MachineLearning.UniformLearning.UniformQueryLearnable`: asymptotic uniform oracle-PPT
  learnability with specified error and confidence schedules.
* `Cslib.MachineLearning.UniformLearning.WeaklyUniformQueryLearnable`: asymptotic uniform
  oracle-PPT weak learnability with error `1 / 2 - 1 / p n` and success probability `1 / r n`.
* `Cslib.MachineLearning.UniformLearning.prfDistinguisherMargin`,
  `Cslib.MachineLearning.UniformLearning.prfDistinguisherSamples`,
  `Cslib.MachineLearning.UniformLearning.prfDistinguisherCutoff`,
  `Cslib.MachineLearning.UniformLearning.prfLearnerDistinguisher`: the uniform multi-point
  fresh-sample oracle-PPT distinguisher built from a `UniformQueryLearner`.

## Main results

* `Cslib.MachineLearning.UniformLearning.UniformQueryLearnable.weaklyUniformQueryLearnable`:
  constant-parameter uniform learnability with `ε < 1 / 2` and `δ < 1` implies weak learnability.
* `Cslib.MachineLearning.UniformLearning.isOraclePPT_prfLearnerDistinguisher`: uniform strict
  oracle-PPT certificate for `prfLearnerDistinguisher`.
* `MachineLearning.UniformLearning.succProbability_evalBooleanOracle_prfLearnerDistinguisher_ge`:
  real-game acceptance probability lower bound for a target learned by `L`.
* `Cslib.MachineLearning.UniformLearning.negligible_booleanPRFIdealGame_prfLearnerDistinguisher`:
  ideal-game acceptance probability of `prfLearnerDistinguisher` against a uniformly random
  Boolean function is negligible.
* `Cslib.MachineLearning.UniformLearning.BooleanPRF.not_frequently_learnsAt`: no uniform
  oracle-PPT learner weakly learns a concept family containing a `BooleanPRF` support on
  infinitely many input lengths ([GGM1986, Section 4, Theorem 4 and Corollary, pp. 802-804]).
* `Cslib.MachineLearning.UniformLearning.BooleanPRF.not_weaklyUniformQueryLearnable`,
  `Cslib.MachineLearning.UniformLearning.BooleanPRF.not_uniformQueryLearnable`,
  `Cslib.MachineLearning.UniformLearning.PseudorandomFunction.not_weaklyUniformQueryLearnable`:
  uniform polynomial-time unlearnability of concept families containing any `BooleanPRF` or
  `PseudorandomFunction` ([Valiant1984, Sections 1 and 3, CACM pp. 1135, 1137];
  [GGM1986, Section 4, Theorem 4 and Corollary, pp. 802-804]).

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986], Section 4
  (Theorem 4 and Corollary, J. ACM 33(4), pp. 802-804).
* [L. G. Valiant, *A Theory of the Learnable*][Valiant1984], Sections 1 and 3 (CACM 27(11),
  pp. 1135, 1137).
* Reuses in-repo interfaces authored by Jonathan Katz (`PseudorandomFunction.CircuitLowerBound`),
  Olivia Daniels (`UniformLearning.MembershipOracle`), Vincent Liew (`UniformLearning.Validation`,
  `UniformLearning.ValidationCircuit`), and Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, and
  Renfei Zhou (`Probability.PMF.Uniform`).
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib.Crypto Cslib.Probability PACLearning Turing.MultiTapeTM Finset
open scoped BigOperators ENNReal NNReal

/-! ### Uniform oracle-PPT membership-query learners -/

/-- A uniform strict oracle-PPT adaptive membership-query learner producing hypothesis codes
evaluatable in deterministic polynomial time. -/
structure UniformQueryLearner where
  /-- Adaptive membership-query algorithm: given input dimension `n` in unary, queries the
  Boolean membership oracle and emits a hypothesis code. -/
  learn : ℕ → FunctionOracleComp Unit (List Bool)
  /-- Uniform strict oracle-PPT certificate for `learn`. -/
  learn_ppt : IsOraclePPTOn encUnary encBits learn
  /-- Deterministic evaluator mapping `(code, input)` to a predicted Boolean label. -/
  eval : List Bool × List Bool → Bool
  /-- Uniform deterministic polynomial-time certificate for `eval`. -/
  eval_ppt : ComputableInPolyTime eval Validation.encEval encBool

namespace UniformQueryLearner

/-- Construct a `UniformQueryLearner` emitting De Morgan circuit prefixes evaluated by
`Validation.runCode`. -/
@[expose] def ofCircuitCode (learn : ℕ → FunctionOracleComp Unit (List Bool))
    (learn_ppt : IsOraclePPTOn encUnary encBits learn) : UniformQueryLearner where
  learn := learn
  learn_ppt := learn_ppt
  eval := Validation.runCode
  eval_ppt := Validation.computableInPolyTime_runCode

/-- The `n`-bit Boolean hypothesis represented by `code` under `L.eval`. -/
def hypothesis (L : UniformQueryLearner) (n : ℕ) (code : List Bool) : BooleanFunction n :=
  fun x => L.eval (code, List.ofFn x)

/-- Pointwise evaluation of `L.hypothesis n code`. -/
@[simp, scoped grind =]
theorem hypothesis_apply (L : UniformQueryLearner) (n : ℕ) (code : List Bool) (x : BitString n) :
    L.hypothesis n code x = L.eval (code, List.ofFn x) := by
  unfold hypothesis
  rfl

/-- On any well-formed De Morgan circuit prefix, `ofCircuitCode` evaluates to the circuit's
Boolean function. -/
theorem hypothesis_ofCircuitCode_evalPrefix
    (learn : ℕ → FunctionOracleComp Unit (List Bool))
    (learn_ppt : IsOraclePPTOn encUnary encBits learn) {n : ℕ}
    (C : Circuits.Circuit Circuits.Boolean.signature n 1) (x : BitString n) :
    (ofCircuitCode learn learn_ppt).hypothesis n (Circuits.Boolean.evalPrefix C) x =
      C.eval Circuits.Boolean.interpretation x 0 :=
  Validation.runCode_evalPrefix C x

/-- `L` learns the concept class `C` at input length `n` with error `ε` and failure probability at
most `δ` when run against `membershipOracle f`. -/
def LearnsAt (L : UniformQueryLearner) (n : ℕ) (C : ConceptClass (BitString n) Bool)
    (ε δ : ℝ) : Prop :=
  ∀ f ∈ C,
    ((ProbComp.eval ((L.learn n).run (membershipOracle f))).toOuterMeasure
      {h | ε < uniformError f (L.hypothesis n h)}).toReal ≤ δ

/-- Characterize `LearnsAt` via the probability of emitting a hypothesis with error above `ε`. -/
theorem learnsAt_iff {L : UniformQueryLearner} {n : ℕ} {C : ConceptClass (BitString n) Bool}
    {ε δ : ℝ} :
    L.LearnsAt n C ε δ ↔ ∀ f ∈ C,
      ((ProbComp.eval ((L.learn n).run (membershipOracle f))).toOuterMeasure
        {h | ε < uniformError f (L.hypothesis n h)}).toReal ≤ δ :=
  Iff.rfl

/-- Learning at arity `n` is monotone in a smaller concept class, larger error, and larger failure
probability. -/
theorem LearnsAt.mono {L : UniformQueryLearner} {n : ℕ}
    {C C' : ConceptClass (BitString n) Bool} {ε ε' δ δ' : ℝ}
    (hL : L.LearnsAt n C ε δ) (hC : C' ⊆ C) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    L.LearnsAt n C' ε' δ' :=
  fun f hf =>
    (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      ((ProbComp.eval _).toOuterMeasure.mono fun _ hh => hε.trans_lt hh)).trans
      ((hL f (hC hf)).trans hδ)

end UniformQueryLearner

/-- A concept family `C` is uniformly oracle-PPT query-learnable with error schedule `ε` and
failure-probability schedule `δ` if some `UniformQueryLearner` achieves `(ε n, δ n)` for all
sufficiently large `n`. -/
def UniformQueryLearnable (C : ∀ n, ConceptClass (BitString n) Bool) (ε δ : ℕ → ℝ) : Prop :=
  ∃ L : UniformQueryLearner, ∀ᶠ n in Filter.atTop, L.LearnsAt n (C n) (ε n) (δ n)

/-- Unfold `UniformQueryLearnable` as existence of an eventually accurate `UniformQueryLearner`. -/
theorem uniformQueryLearnable_iff {C : ∀ n, ConceptClass (BitString n) Bool} {ε δ : ℕ → ℝ} :
    UniformQueryLearnable C ε δ ↔
      ∃ L : UniformQueryLearner, ∀ᶠ n in Filter.atTop, L.LearnsAt n (C n) (ε n) (δ n) :=
  Iff.rfl

/-- `UniformQueryLearnable` is monotone in smaller concept classes and weaker error/confidence
schedules. -/
theorem UniformQueryLearnable.mono {C C' : ∀ n, ConceptClass (BitString n) Bool}
    {ε ε' δ δ' : ℕ → ℝ} (hL : UniformQueryLearnable C ε δ)
    (hC : ∀ᶠ n in Filter.atTop, C' n ⊆ C n) (hε : ∀ᶠ n in Filter.atTop, ε n ≤ ε' n)
    (hδ : ∀ᶠ n in Filter.atTop, δ n ≤ δ' n) :
    UniformQueryLearnable C' ε' δ' := by
  obtain ⟨L, hLe⟩ := hL
  exact ⟨L, by filter_upwards [hLe, hC, hε, hδ] with n hn hCn hεn hδn using hn.mono hCn hεn hδn⟩

/-- A concept family `C` is weakly uniformly oracle-PPT query-learnable if some
`UniformQueryLearner` achieves error `1 / 2 - 1 / p n` with success probability at least `1 / r n`
for polynomially bounded positive `p, r` and all sufficiently large `n`. -/
def WeaklyUniformQueryLearnable (C : ∀ n, ConceptClass (BitString n) Bool) : Prop :=
  ∃ (L : UniformQueryLearner) (p r : ℕ → ℕ),
    PolynomiallyBounded p ∧ PolynomiallyBounded r ∧
      (∀ n, 0 < p n) ∧ (∀ n, 0 < r n) ∧
      ∀ᶠ n in Filter.atTop, L.LearnsAt n (C n) (1 / 2 - 1 / (p n : ℝ)) (1 - 1 / (r n : ℝ))

/-- Unfold `WeaklyUniformQueryLearnable`. -/
theorem weaklyUniformQueryLearnable_iff {C : ∀ n, ConceptClass (BitString n) Bool} :
    WeaklyUniformQueryLearnable C ↔
      ∃ (L : UniformQueryLearner) (p r : ℕ → ℕ),
        PolynomiallyBounded p ∧ PolynomiallyBounded r ∧
          (∀ n, 0 < p n) ∧ (∀ n, 0 < r n) ∧
          ∀ᶠ n in Filter.atTop, L.LearnsAt n (C n) (1 / 2 - 1 / (p n : ℝ)) (1 - 1 / (r n : ℝ)) :=
  Iff.rfl

/-- `WeaklyUniformQueryLearnable` is monotone in smaller concept classes. -/
theorem WeaklyUniformQueryLearnable.mono {C C' : ∀ n, ConceptClass (BitString n) Bool}
    (hL : WeaklyUniformQueryLearnable C) (hC : ∀ᶠ n in Filter.atTop, C' n ⊆ C n) :
    WeaklyUniformQueryLearnable C' := by
  obtain ⟨L, p, r, hp, hr, hp0, hr0, hLe⟩ := hL
  exact ⟨L, p, r, hp, hr, hp0, hr0, by
    filter_upwards [hLe, hC] with n hn hCn using hn.mono hCn le_rfl le_rfl⟩

/-- Constant-parameter uniform learnability with error `ε < 1 / 2` and failure probability `δ < 1`
implies `WeaklyUniformQueryLearnable`. -/
theorem UniformQueryLearnable.weaklyUniformQueryLearnable
    {C : ∀ n, ConceptClass (BitString n) Bool} {ε δ : ℝ}
    (hL : UniformQueryLearnable C (fun _ => ε) (fun _ => δ))
    (hε : ε < 1 / 2) (hδ : δ < 1) :
    WeaklyUniformQueryLearnable C := by
  obtain ⟨L, hLe⟩ := hL
  let P : ℕ := max 1 ⌈(1 / 2 - ε)⁻¹⌉₊
  let R : ℕ := max 1 ⌈(1 - δ)⁻¹⌉₊
  have hPpos : 0 < P := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hRpos : 0 < R := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hεle : ε ≤ 1 / 2 - 1 / (P : ℝ) := by
    have h1 : (1 / 2 - ε)⁻¹ ≤ (P : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 : 1 / (P : ℝ) ≤ 1 / 2 - ε := by
      rw [one_div]
      exact (inv_le_comm₀ (Nat.cast_pos.mpr hPpos) (by linarith)).mpr h1
    linarith
  have hδle : δ ≤ 1 - 1 / (R : ℝ) := by
    have h1 : (1 - δ)⁻¹ ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 : 1 / (R : ℝ) ≤ 1 - δ := by
      rw [one_div]
      exact (inv_le_comm₀ (Nat.cast_pos.mpr hRpos) (by linarith)).mpr h1
    linarith
  refine ⟨L, fun _ => P, fun _ => R, PolynomiallyBounded.const P, PolynomiallyBounded.const R,
    fun _ => hPpos, fun _ => hRpos, ?_⟩
  filter_upwards [hLe] with n hn using hn.mono subset_rfl hεle hδle

/-! ### Multi-point fresh-sample distinguisher -/

/-- Inverse-margin polynomial `P(n) = (c + 1) * (n + 1) ^ d` used by `prfLearnerDistinguisher`. -/
@[expose] def prfDistinguisherMargin (c d n : ℕ) : ℕ :=
  (c + 1) * (n + 1) ^ d

/-- `prfDistinguisherMargin c d n` is always positive. -/
theorem one_le_prfDistinguisherMargin (c d n : ℕ) : 1 ≤ prfDistinguisherMargin c d n := by
  unfold prfDistinguisherMargin
  exact Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (Nat.succ_pos n))

/-- Number of fresh uniform challenge points `2 * P(n) ^ 2 * (n + 2)` queried by
`prfLearnerDistinguisher`. -/
@[expose] def prfDistinguisherSamples (c d n : ℕ) : ℕ :=
  2 * prfDistinguisherMargin c d n ^ 2 * (n + 2)

/-- Agreement cutoff `(P(n) + 1) * P(n) * (n + 2) = m * (1 / 2 + 1 / (2 * P(n)))` used by
`prfLearnerDistinguisher`. -/
@[expose] def prfDistinguisherCutoff (c d n : ℕ) : ℕ :=
  (prfDistinguisherMargin c d n + 1) * prfDistinguisherMargin c d n * (n + 2)

private def normalizeWord (n : ℕ) (w : List Bool) : List Bool :=
  w.take n ++ List.replicate (n - w.length) false

private theorem length_normalizeWord (n : ℕ) (w : List Bool) :
    (normalizeWord n w).length = n := by
  simp only [normalizeWord, List.length_append, List.length_take, List.length_replicate]
  omega

private theorem ofList_normalizeWord (n : ℕ) (w : List Bool) :
    BitString.ofList n (normalizeWord n w) = BitString.ofList n w := by
  funext i
  simp only [BitString.ofList, normalizeWord, List.getD_eq_getElem?_getD]
  by_cases hi : i.val < w.length
  · have hlt : i.val < (w.take n).length := by
      simp only [List.length_take]
      omega
    rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt i.isLt]
  · have hlen : (w.take n).length = w.length := by
      have : w.length ≤ n := by omega
      simp [List.length_take, Nat.min_eq_right this]
    have hge : (w.take n).length ≤ i.val := by omega
    have hw : w.length ≤ i.val := by omega
    rw [List.getElem?_append_right hge, List.getElem?_eq_none hw, Option.getD_none, hlen,
      List.getElem?_replicate, ite_eq_left (show i.val - w.length < n - w.length by omega),
      Option.getD_some]

private def normalizeQuery (n : ℕ) (request : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  List.take 1 <$> ProbOracleComp.query ((), normalizeWord n request.2)

private def labelChallengePoint (x : List Bool) :
    FunctionOracleComp Unit (List Bool × Bool) := do
  let reply ← List.take 1 <$> ProbOracleComp.query ((), x)
  pure (x, reply.headD false)

/-- Uniform multi-point fresh-sample distinguisher built from `L : UniformQueryLearner` and
polynomial accuracy parameters `(c, d)`: run `L.learn n` with queries normalized to length `n`,
sample `prfDistinguisherSamples c d n` fresh uniform `n`-bit points, query the oracle on each,
and accept via `Validation.check L.eval` iff empirical agreement reaches
`prfDistinguisherCutoff c d n`. -/
noncomputable def prfLearnerDistinguisher (L : UniformQueryLearner) (c d : ℕ) :
    OracleDistinguisher :=
  fun n _ => do
    let h ← ProbOracleComp.simulate (normalizeQuery n) (L.learn n)
    let zs ← ProbOracleComp.sample
      (OracleComp.replicate (prfDistinguisherSamples c d n) (BitString.sampleList n))
    let rows ← zs.mapM labelChallengePoint
    pure (Validation.check L.eval ⟨prfDistinguisherCutoff c d n, h, rows⟩)

private theorem computableInPolyTime_prfDistinguisherMargin (c d : ℕ) :
    ComputableInPolyTime (prfDistinguisherMargin c d) encUnary encUnary := by
  unfold prfDistinguisherMargin
  have : ∀ k : ℕ, ComputableInPolyTime (fun n : ℕ => (n + 1) ^ k) encUnary encUnary := by
    intro k
    induction k with
    | zero => simpa using ComputableInPolyTime.const (1 : ℕ)
    | succ k ih =>
      simp_rw [pow_succ]
      realize_ppt
  have _ := this d
  realize_ppt

private theorem computableInPolyTime_prfDistinguisherSamples (c d : ℕ) :
    ComputableInPolyTime (prfDistinguisherSamples c d) encUnary encUnary := by
  have _ := computableInPolyTime_prfDistinguisherMargin c d
  unfold prfDistinguisherSamples
  simp_rw [sq]
  realize_ppt

private theorem computableInPolyTime_prfDistinguisherCutoff (c d : ℕ) :
    ComputableInPolyTime (prfDistinguisherCutoff c d) encUnary encUnary := by
  have _ := computableInPolyTime_prfDistinguisherMargin c d
  unfold prfDistinguisherCutoff
  realize_ppt

private theorem computableInPolyTime_checkTriple (L : UniformQueryLearner) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool × Bool) =>
        Validation.check L.eval ⟨p.1, p.2.1, p.2.2⟩)
      (encProd encUnary (encProd encBits Validation.encRows)) encBool := by
  have _ : ComputableInPolyTime L.eval (encProd encBits encBits) encBool := L.eval_ppt
  unfold Validation.check Validation.score Validation.encRows
  polytime

/-- Uniform strict oracle-PPT certificate for `prfLearnerDistinguisher`. -/
theorem isOraclePPT_prfLearnerDistinguisher (L : UniformQueryLearner) (c d : ℕ) :
    IsOraclePPT encBool (prfLearnerDistinguisher L c d) := by
  have hnorm : IsOraclePPTOn
      (encStatelessHandlerCall encUnary (encFinEnum Unit)) encBits
      (fun pair : ℕ × (Unit × List Bool) => normalizeQuery pair.1 pair.2) := by
    unfold normalizeQuery normalizeWord encStatelessHandlerCall
    exact IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hsim : IsOraclePPTOn encUnary encBits
      (fun n => ProbOracleComp.simulate (normalizeQuery n) (L.learn n)) :=
    L.learn_ppt.isOraclePPTOn_simulate ComputableInPolyTime.id' hnorm
  have hsamp : IsPPTOn encUnary (encList encBits)
      (fun n => OracleComp.replicate (prfDistinguisherSamples c d n) (BitString.sampleList n)) := by
    have _ := computableInPolyTime_prfDistinguisherSamples c d
    realize_ppt
  have hlbl : IsOraclePPTOn encBits (encProd encBits encBool) labelChallengePoint := by
    have _ : IsOraclePPTOn (Operation := Unit) encBits encBits
        (fun x => List.take 1 <$> ProbOracleComp.query ((), x)) :=
      IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
    realize_ppt [labelChallengePoint]
  have hchk := computableInPolyTime_checkTriple L
  have hcut := computableInPolyTime_prfDistinguisherCutoff c d
  apply IsOraclePPTOn.isOraclePPT
  unfold prfLearnerDistinguisher
  refine (hsim.preprocess (prepare := Prod.fst) (by realize_ppt)).bind_with
    (middle := encBits) ?_
  refine ((hsamp.isOraclePPTOn.preprocess
    (prepare := fun p : (ℕ × List Bool) × List Bool => p.1.1) (by realize_ppt)).bind_with
      (middle := encList encBits) ?_)
  refine ((IsOraclePPTOn.mapMWith (item := encBits) (output := encProd encBits encBool)
    (by realize_ppt) (hlbl.preprocess (prepare := Prod.snd) (by realize_ppt))).bind_with
      (middle := Validation.encRows) ?_)
  have hprep : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × List (List Bool)) × List (List Bool × Bool) =>
        (prfDistinguisherCutoff c d p.1.1.1.1, p.1.1.2, p.2))
      (encProd (encProd (encProd (encProd encUnary encBits) encBits) (encList encBits))
        Validation.encRows)
      (encProd encUnary (encProd encBits Validation.encRows)) := by
    unfold Validation.encRows
    realize_ppt
  exact (hchk.comp hprep).isOraclePPTOn

/-! ### Exact evaluation law against a fixed Boolean function -/

private theorem eval_replicate_sampleList (m n : ℕ) :
    ProbComp.eval (OracleComp.replicate m (BitString.sampleList n)) =
      (PMF.uniformOfFintype (Fin m → BitString n)).map
        fun z => List.ofFn fun j => List.ofFn (z j) := by
  simpa only [BitString.eval_sampleList, BitString.uniformList] using
    ProbComp.eval_replicate_of_uniform m (BitString.sampleList n) List.ofFn
      (by simp [BitString.eval_sampleList, BitString.uniformList])

private theorem run_normalize_eq_membership (L : UniformQueryLearner) (n : ℕ)
    (f : BooleanFunction n) :
    (ProbOracleComp.simulate (normalizeQuery n) (L.learn n)).run
        (fun req => pure (booleanOracle n f req.2)) =
      (L.learn n).run (membershipOracle f) := by
  rw [ProbOracleComp.run_simulate]
  congr 1
  funext ⟨⟨⟩, w⟩
  simp only [normalizeQuery, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    booleanOracle, length_normalizeWord, ↓reduceIte, ofList_normalizeWord, List.take_succ_cons,
    List.take_zero, membershipOracle]

private theorem run_mapM_labelChallengePoint {m n : ℕ} (f : BooleanFunction n)
    (z : Fin m → BitString n) :
    ((List.ofFn fun j => List.ofFn (z j)).mapM labelChallengePoint).run
        (fun req => pure (booleanOracle n f req.2)) =
      pure (Validation.rows f z) := by
  simp only [ProbOracleComp.run_mapM, labelChallengePoint, ProbOracleComp.run_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure,
    pure_bind, List.mapM_pure, List.map_ofFn, Function.comp_def, booleanOracle,
    List.length_ofFn, ↓reduceIte, BitString.ofList_ofFn, List.take_succ_cons, List.take_zero,
    List.headD_cons, Validation.rows]

/-- Exact evaluation law of `prfLearnerDistinguisher L c d` against a fixed `f : BooleanFunction n`:
run `L.learn n` against `membershipOracle f`, draw `m` independent uniform points `z`, and test
whether `QueryLearner.agreeCount f (L.hypothesis n h) z` reaches the cutoff. -/
theorem evalBooleanOracle_prfLearnerDistinguisher (L : UniformQueryLearner) (c d n : ℕ)
    (f : BooleanFunction n) :
    evalBooleanOracle (prfLearnerDistinguisher L c d) n f =
      (ProbComp.eval ((L.learn n).run (membershipOracle f))).bind fun h =>
        (PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).map fun z =>
          decide (prfDistinguisherCutoff c d n ≤
            QueryLearner.agreeCount f (L.hypothesis n h) z) := by
  simp only [evalBooleanOracle, prfLearnerDistinguisher, ProbOracleComp.run_bind,
    run_normalize_eq_membership, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbComp.eval_bind, eval_replicate_sampleList, PMF.bind_map, Function.comp_def,
    run_mapM_labelChallengePoint, ProbComp.eval_pure, PMF.pure_bind,
    Validation.check, Validation.score_rows _ f (L.hypothesis n _) _ (fun _ => rfl)]
  rfl

/-! ### Real-game acceptance lower bound -/

private theorem exp_neg_add_two_le_half (n : ℕ) :
    Real.exp (-((n + 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h3 : Real.exp (-((n + 2 : ℕ) : ℝ)) ≤ Real.exp (-2) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  rw [Real.exp_neg 2] at h3
  have h4 : (Real.exp 2)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  exact h3.trans h4

private theorem prfDistinguisherCutoff_eq_samples_mul (c d n : ℕ) :
    (prfDistinguisherCutoff c d n : ℝ) =
      (prfDistinguisherSamples c d n : ℝ) *
        (1 / 2 + 1 / (2 * (prfDistinguisherMargin c d n : ℝ))) := by
  have hPne : (prfDistinguisherMargin c d n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (one_le_prfDistinguisherMargin c d n)).ne'
  unfold prfDistinguisherCutoff prfDistinguisherSamples
  push_cast
  field_simp [hPne]

private theorem hoeffding_exponent_eq (c d n : ℕ) :
    -2 * (Fintype.card (Fin (prfDistinguisherSamples c d n)) : ℝ) *
      (1 / (2 * (prfDistinguisherMargin c d n : ℝ))) ^ 2 = -((n + 2 : ℕ) : ℝ) := by
  have hPne : (prfDistinguisherMargin c d n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (one_le_prfDistinguisherMargin c d n)).ne'
  rw [Fintype.card_fin]
  unfold prfDistinguisherSamples
  push_cast
  field_simp [hPne]

/-- Hoeffding lower-tail bound on fresh uniform test points: if `uniformError f g` is at most
`1 / 2 - 1 / prfDistinguisherMargin c d n`, then empirical agreement falls below
`prfDistinguisherCutoff c d n` with probability at most `exp(-(n + 2))`. -/
theorem toOuterMeasure_agreeCount_lt_cutoff_le {n c d : ℕ}
    (f g : BooleanFunction n)
    (herr : uniformError f g ≤ 1 / 2 - 1 / (prfDistinguisherMargin c d n : ℝ)) :
    ((PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).toOuterMeasure
      {z | QueryLearner.agreeCount f g z < prfDistinguisherCutoff c d n}).toReal ≤
      Real.exp (-((n + 2 : ℕ) : ℝ)) := by
  set P : ℕ := prfDistinguisherMargin c d n
  set m : ℕ := prfDistinguisherSamples c d n
  have hPne : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr (one_le_prfDistinguisherMargin c d n)).ne'
  have hH := PMF.pi_sum_le_mean_sub_card_mul
    (fun _ : Fin m => PMF.uniformOfFintype (BitString n))
    (fun _ a => if g a = f a then (1 : ℝ) else 0)
    (fun _ a _ => by split_ifs <;> norm_num) (show 0 ≤ (1 : ℝ) / (2 * P) by positivity)
  rw [PMF.pi_uniformOfFintype, hoeffding_exponent_eq c d n] at hH
  have hmean : ∑ a : BitString n, ((PMF.uniformOfFintype (BitString n)) a).toReal *
      (if g a = f a then (1 : ℝ) else 0) = 1 - uniformError f g := by
    have h2 := PMF.toOuterMeasure_toReal_add_compl (PMF.uniformOfFintype (BitString n))
      {a | g a = f a}
    change ((PMF.uniformOfFintype (BitString n)).toOuterMeasure {a | g a = f a}).toReal +
      ((PMF.uniformOfFintype (BitString n)).toOuterMeasure {a | g a ≠ f a}).toReal = 1 at h2
    rw [toOuterMeasure_uniformOfFintype_ne, ENNReal.toReal_ofReal (uniformError_nonneg f g)] at h2
    have h3 : ∑ a : BitString n, ((PMF.uniformOfFintype (BitString n)) a).toReal *
        (if g a = f a then (1 : ℝ) else 0) =
        ((PMF.uniformOfFintype (BitString n)).toOuterMeasure {a | g a = f a}).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal]
      exact Finset.sum_congr rfl fun a _ => by by_cases ha : g a = f a <;> simp [ha]
    linarith
  have hcut := prfDistinguisherCutoff_eq_samples_mul c d n
  have hsub : {z : Fin m → BitString n |
      QueryLearner.agreeCount f g z < prfDistinguisherCutoff c d n} ⊆
      {z : Fin m → BitString n |
        ∑ i : Fin m, (if g (z i) = f (z i) then (1 : ℝ) else 0) ≤
          (∑ _i : Fin m, ∑ a : BitString n, ((PMF.uniformOfFintype (BitString n)) a).toReal *
            (if g a = f a then (1 : ℝ) else 0)) - Fintype.card (Fin m) * (1 / (2 * P))} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hz ⊢
    have hsum : (∑ i : Fin m, if g (z i) = f (z i) then (1 : ℝ) else 0) =
        (QueryLearner.agreeCount f g z : ℝ) := by
      rw [QueryLearner.agreeCount_eq_card, Finset.natCast_card_filter]
    have hzR : (QueryLearner.agreeCount f g z : ℝ) < prfDistinguisherCutoff c d n := by
      exact_mod_cast hz
    have h2 := mul_le_mul_of_nonneg_left (show 1 / 2 + 1 / (P : ℝ) ≤ 1 - uniformError f g by
      linarith) (Nat.cast_nonneg (α := ℝ) m)
    have h3 : (m : ℝ) * (1 / 2 + 1 / (P : ℝ)) - (m : ℝ) * (1 / (2 * P)) =
        (m : ℝ) * (1 / 2 + 1 / (2 * P)) := by
      field_simp [hPne]
      ring
    linarith
  exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub)).trans hH

/-- **Real-game completeness of `prfLearnerDistinguisher`**: if `L` learns `{f}` with error
`1 / 2 - 1 / prfDistinguisherMargin c d n` and failure probability at most `1 - 1 / r`,
then `prfLearnerDistinguisher L c d` accepts `f` with probability at least `1 / (2 * r)`. -/
theorem succProbability_evalBooleanOracle_prfLearnerDistinguisher_ge
    (L : UniformQueryLearner) (c d n r : ℕ) (f : BooleanFunction n)
    (hL : L.LearnsAt n {f}
      (1 / 2 - 1 / (prfDistinguisherMargin c d n : ℝ)) (1 - 1 / (r : ℝ))) :
    (1 : ℝ) / (2 * r) ≤
      (Game.succProbability (evalBooleanOracle (prfLearnerDistinguisher L c d) n f) : ℝ) := by
  let μ := ProbComp.eval ((L.learn n).run (membershipOracle f))
  let good : Set (List Bool) :=
    {h | uniformError f (L.hypothesis n h) ≤ 1 / 2 - 1 / (prfDistinguisherMargin c d n : ℝ)}
  let test (h : List Bool) : PMF Bool :=
    (PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).map fun z =>
      decide (prfDistinguisherCutoff c d n ≤ QueryLearner.agreeCount f (L.hypothesis n h) z)
  have hgood_prob : 1 / (r : ℝ) ≤ (μ.toOuterMeasure good).toReal := by
    have hcomp := PMF.toOuterMeasure_toReal_add_compl μ good
    have hbad : (μ.toOuterMeasure goodᶜ).toReal ≤ 1 - 1 / (r : ℝ) := by
      have heq : goodᶜ = {h | 1 / 2 - 1 / (prfDistinguisherMargin c d n : ℝ) <
          uniformError f (L.hypothesis n h)} := by
        ext h
        simp [good]
      rw [heq]
      exact hL f (Set.mem_singleton_self f)
    linarith
  have hgood_test : ∀ h ∈ good, (1 / 2 : ℝ≥0∞) ≤ test h true := by
    intro h hh
    have hfail := (toOuterMeasure_agreeCount_lt_cutoff_le (c := c) (d := d) f
      (L.hypothesis n h) hh).trans (exp_neg_add_two_le_half n)
    have hfalse : (test h false).toReal ≤ 1 / 2 := by
      have heq : test h false =
          (PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).toOuterMeasure
            {z | QueryLearner.agreeCount f (L.hypothesis n h) z <
              prfDistinguisherCutoff c d n} := by
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        congr 1
        ext z
        simp
      rwa [heq]
    have htrue : (1 / 2 : ℝ) ≤ (test h true).toReal := by
      have := Cslib.Probability.PMF.toReal_false_eq_one_sub (test h)
      linarith
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (test h) true),
      show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
    exact ENNReal.ofReal_le_ofReal htrue
  have hbind : (1 / 2 : ℝ≥0∞) * μ.toOuterMeasure good ≤ (μ.bind test) true := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun h => ?_
    by_cases hh : h ∈ good
    · rw [Set.indicator_of_mem hh, mul_comm]
      exact mul_le_mul_right (hgood_test h hh) (μ h)
    · rw [Set.indicator_of_notMem hh, mul_zero]
      exact zero_le
  rw [evalBooleanOracle_prfLearnerDistinguisher, Game.coe_succProbability]
  have htr := ENNReal.toReal_mono (PMF.apply_ne_top _ true) hbind
  rw [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num] at htr
  have h1 : 1 / (2 * (r : ℝ)) = 1 / 2 * (1 / (r : ℝ)) := by ring
  linarith [mul_le_mul_of_nonneg_left hgood_prob (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-! ### Ideal-game acceptance upper bound via lazy random-oracle completion -/

private def adaptToBitStringOracle (n : ℕ) (prog : FunctionOracleComp Unit (List Bool)) :
    ProbOracleComp (fun _ : BitString n => Bool) (List Bool) :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      fun req => (fun b => [b]) <$> ProbOracleComp.query (BitString.ofList n req.2))
    prog

private theorem interpret_adaptToBitStringOracle (n : ℕ)
    (prog : FunctionOracleComp Unit (List Bool)) (f : BooleanFunction n) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
        (adaptToBitStringOracle n prog) =
      ProbComp.eval (prog.run (membershipOracle f)) := by
  simp only [adaptToBitStringOracle, OracleComp.interpret_interpret,
    OracleComp.interpret_sumHandler, ProbOracleComp.interpret_sample, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, ProbOracleComp.eval_run, membershipOracle, ProbComp.eval_pure]
  congr 1
  funext q
  cases q with
  | inl k => simp [ProbComp.unifFin]
  | inr req => simp [OracleComp.sumHandler]

private theorem isQueryBounded_adaptToBitStringOracle {n q : ℕ}
    {prog : FunctionOracleComp Unit (List Bool)} (hq : prog.IsQueryBounded q) :
    (adaptToBitStringOracle n prog).IsQueryBounded q :=
  hq.interpret fun
    | .inl _ => ProbOracleComp.IsQueryBounded.sample _
    | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

private theorem pi_map_comp_embedding {ι κ α : Type*} [Fintype ι] [Fintype κ] [Finite α]
    (p : ι → PMF α) (e : κ ↪ ι) :
    (PMF.pi p).map (fun f j => f (e j)) = PMF.pi (fun j => p (e j)) := by
  classical
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  ext v
  let s : ι → Set α := Function.extend e (fun j => {v j}) (fun _ => Set.univ)
  have hmeas : Measurable (fun f : ι → α => fun j => f (e j)) :=
    Measurable.of_eval fun j => measurable_pi_apply (e j)
  have hpre : (fun f : ι → α => fun j => f (e j)) ⁻¹' {v} = Set.univ.pi s := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
    refine ⟨fun hf x => ?_, fun hf => funext fun j => ?_⟩
    · by_cases hx : ∃ j, e j = x
      · obtain ⟨j, rfl⟩ := hx
        simpa [s, e.injective.extend_apply] using congrFun hf j
      · simp [s, Function.extend_apply' _ _ _ hx]
    · simpa [s, e.injective.extend_apply] using hf (e j)
  rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    ← PMF.toMeasure_map _ _ hmeas,
    MeasureTheory.Measure.map_apply hmeas (measurableSet_singleton v),
    hpre, PMF.toMeasure_pi, MeasureTheory.Measure.pi_pi, PMF.pi_apply]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e)) fun x _ hx => by
    have hnex : ¬ ∃ j, e j = x := by simpa using hx
    simp [s, Function.extend_apply' _ _ _ hnex]]
  rw [Finset.prod_image (fun _ _ _ _ h => e.injective h)]
  exact Finset.prod_congr rfl fun j _ => by
    simp [s, e.injective.extend_apply, PMF.toMeasure_apply_singleton]

/-- Hoeffding upper-tail bound on fresh injective challenge points outside a lazy random-oracle
cache: under uniform completion of `cache`, any fixed hypothesis `g` reaches
`prfDistinguisherCutoff c d n` agreements with probability at most `exp(-(n + 2))`. -/
theorem complete_agreeCount_ge_cutoff_le {n c d : ℕ}
    (cache : RandomOracle.Cache (fun _ : BitString n => Bool))
    (g : BooleanFunction n) (z : Fin (prfDistinguisherSamples c d n) → BitString n)
    (hfresh : ∀ j, cache (z j) = none) (hinj : Function.Injective z) :
    (((RandomOracle.complete (fun _ : BitString n => PMF.uniformOfFintype Bool) cache).map
      fun f => decide (prfDistinguisherCutoff c d n ≤
        QueryLearner.agreeCount f g z)) true).toReal ≤
      Real.exp (-((n + 2 : ℕ) : ℝ)) := by
  let P : ℕ := prfDistinguisherMargin c d n
  let m : ℕ := prfDistinguisherSamples c d n
  let e : Fin m ↪ BitString n := ⟨z, hinj⟩
  have hmap : (RandomOracle.complete (fun _ : BitString n => PMF.uniformOfFintype Bool) cache).map
      (fun f j => f (e j)) = PMF.pi (fun _ : Fin m => PMF.uniformOfFintype Bool) := by
    rw [RandomOracle.complete, pi_map_comp_embedding]
    exact congrArg PMF.pi (funext fun j => by simp [e, hfresh j])
  have hrew : ((RandomOracle.complete (fun _ : BitString n => PMF.uniformOfFintype Bool) cache).map
      fun f => decide (prfDistinguisherCutoff c d n ≤ QueryLearner.agreeCount f g z)) =
      (PMF.pi (fun _ : Fin m => PMF.uniformOfFintype Bool)).map fun b =>
        decide (prfDistinguisherCutoff c d n ≤
          (Finset.univ.filter fun j : Fin m => g (z j) = b j).card) := by
    rw [← hmap, PMF.map_comp]
    refine congrArg _ (funext fun f => ?_)
    simp only [Function.comp_def, QueryLearner.agreeCount_eq_card, e, Function.Embedding.coeFn_mk]
    rfl
  rw [hrew, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hH := PMF.pi_sum_ge_mean_add_card_mul
    (fun _ : Fin m => PMF.uniformOfFintype Bool)
    (fun j b => if g (z j) = b then (1 : ℝ) else 0)
    (fun _ b _ => by split_ifs <;> norm_num) (show 0 ≤ (1 : ℝ) / (2 * P) by positivity)
  rw [hoeffding_exponent_eq c d n] at hH
  have hmean (j : Fin m) : ∑ b : Bool, ((PMF.uniformOfFintype Bool) b).toReal *
      (if g (z j) = b then (1 : ℝ) else 0) = 1 / 2 := by
    cases g (z j) <;> simp [PMF.uniformOfFintype_apply]
  have hcut := prfDistinguisherCutoff_eq_samples_mul c d n
  refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((PMF.pi _).toOuterMeasure.mono fun b hb => ?_)).trans hH
  simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hb
  simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.natCast_card_filter]
  have hbR : (prfDistinguisherCutoff c d n : ℝ) ≤
      ((Finset.univ.filter fun j : Fin m => g (z j) = b j).card : ℝ) := by exact_mod_cast hb
  linarith

private theorem toOuterMeasure_bad_challenge_le {n m q : ℕ}
    (cache : RandomOracle.Cache (fun _ : BitString n => Bool))
    (hcard : (Finset.univ.filter fun x : BitString n => (cache x).isSome = true).card ≤ q) :
    ((PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      {z | ¬ ((∀ j, cache (z j) = none) ∧ Function.Injective z)}).toReal ≤
      ((m * q + m ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  let μ := PMF.uniformOfFintype (Fin m → BitString n)
  let E_hit (j : Fin m) : Set (Fin m → BitString n) := {z | (cache (z j)).isSome = true}
  let E_col (p : Fin m × Fin m) : Set (Fin m → BitString n) :=
    if p.1 = p.2 then ∅ else {z | z p.1 = z p.2}
  have hsub : {z : Fin m → BitString n |
      ¬ ((∀ j, cache (z j) = none) ∧ Function.Injective z)} ⊆
      (⋃ j : Fin m, E_hit j) ∪ (⋃ p : Fin m × Fin m, E_col p) := by
    intro z hz
    simp only [Set.mem_ofPred_eq, not_and_or, not_forall, Function.Injective] at hz
    rcases hz with ⟨j, hj⟩ | hni
    · exact Or.inl (Set.mem_iUnion.mpr ⟨j, by simpa [E_hit, Option.isSome_iff_ne_none] using hj⟩)
    · push Not at hni
      obtain ⟨i, j, hij, hne⟩ := hni
      exact Or.inr (Set.mem_iUnion.mpr ⟨(i, j), by simp [E_col, hne, hij]⟩)
  have hhit (j : Fin m) : (μ.toOuterMeasure (E_hit j)).toReal ≤ (q : ℝ) / (2 : ℝ) ^ n := by
    rw [show μ.toOuterMeasure (E_hit j) = (PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {x | (cache x).isSome = true} from by
      rw [← PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin m => BitString n) j,
        PMF.toOuterMeasure_map_apply]
      rfl, PMF.toOuterMeasure_uniformOfFintype_toReal]
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      div_le_div_of_nonneg_right (by exact_mod_cast hcard : _ ≤ (q : ℝ))
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
  have hcol (p : Fin m × Fin m) : (μ.toOuterMeasure (E_col p)).toReal ≤ 1 / (2 : ℝ) ^ n := by
    by_cases heq : p.1 = p.2
    · simp [E_col, heq]
    · simp only [E_col, ite_eq_right heq]
      refine (ENNReal.toReal_mono (by simp)
        (PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update p.1 _
          (q := ((2 : ℝ≥0∞) ^ n)⁻¹) fun z => ?_)).trans_eq (by simp)
      rw [show {s : BitString n | Function.update z p.1 s ∈ {w | w p.1 = w p.2}} = {z p.2} from
        Set.ext fun s => by simp [Function.update_of_ne (Ne.symm heq)],
        PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      simp [Fintype.card_bool, Fintype.card_fin]
  have hne1 : ∑ j : Fin m, μ.toOuterMeasure (E_hit j) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => PMF.toOuterMeasure_ne_top μ (E_hit j)
  have hne2 : ∑ p : Fin m × Fin m, μ.toOuterMeasure (E_col p) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun p _ => PMF.toOuterMeasure_ne_top μ (E_col p)
  have hunion := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩)
    ((μ.toOuterMeasure.mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans
      (add_le_add (MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure E_hit)
        (MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure E_col))))
  rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_sum fun _ _ => PMF.toOuterMeasure_ne_top _ _,
    ENNReal.toReal_sum fun _ _ => PMF.toOuterMeasure_ne_top _ _] at hunion
  refine hunion.trans ((add_le_add (Finset.sum_le_sum fun j _ => hhit j)
    (Finset.sum_le_sum fun p _ => hcol p)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul]
  push_cast
  ring

/-- Post-query completion acceptance bound: given a lazy random-oracle cache with at most `q`
defined entries and any fixed hypothesis `g`, the multi-point fresh-sample test accepts a uniform
completion with probability at most `exp(-(n + 2)) + (m * q + m ^ 2) / 2 ^ n`. -/
theorem ideal_cache_step_le {n c d q : ℕ}
    (cache : RandomOracle.Cache (fun _ : BitString n => Bool)) (g : BooleanFunction n)
    (hcard : (Finset.univ.filter fun x : BitString n => (cache x).isSome = true).card ≤ q) :
    (((RandomOracle.complete (fun _ : BitString n => PMF.uniformOfFintype Bool) cache).bind
      fun f => (PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).map
        fun z => decide (prfDistinguisherCutoff c d n ≤
          QueryLearner.agreeCount f g z)) true).toReal ≤
      Real.exp (-((n + 2 : ℕ) : ℝ)) +
        ((prfDistinguisherSamples c d n * q + prfDistinguisherSamples c d n ^ 2 : ℕ) : ℝ) /
          (2 : ℝ) ^ n := by
  let μz := PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)
  let compl := RandomOracle.complete (fun _ : BitString n => PMF.uniformOfFintype Bool) cache
  let goodPred (z : Fin (prfDistinguisherSamples c d n) → BitString n) : Prop :=
    (∀ j, cache (z j) = none) ∧ Function.Injective z
  rw [show (compl.bind fun f => μz.map fun z =>
      decide (prfDistinguisherCutoff c d n ≤ QueryLearner.agreeCount f g z)) =
      μz.bind fun z => compl.map fun f =>
        decide (prfDistinguisherCutoff c d n ≤ QueryLearner.agreeCount f g z) from by
    simp only [PMF.map]
    exact PMF.bind_comm compl μz _,
    PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ goodPred]
  refine add_le_add ?_ ?_
  · have hsum1 : ∑ z, (μz z).toReal = 1 := by
      have h1 : ∑ z, μz z = 1 := by simpa [tsum_fintype] using μz.tsum_coe
      rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, h1, ENNReal.toReal_one]
    refine (Finset.sum_le_sum (g := fun z => (μz z).toReal * Real.exp (-((n + 2 : ℕ) : ℝ)))
      fun z hz => by
        rw [ENNReal.toReal_mul]
        obtain ⟨hfr, hinj⟩ := (Finset.mem_filter.mp hz).2
        exact mul_le_mul_of_nonneg_left (complete_agreeCount_ge_cutoff_le cache g z hfr hinj)
          ENNReal.toReal_nonneg).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right ((Finset.sum_le_univ_sum_of_nonneg fun _ =>
      ENNReal.toReal_nonneg).trans_eq hsum1) (Real.exp_pos _).le).trans_eq (one_mul _)
  · refine (Finset.sum_le_sum (g := fun z => (μz z).toReal) fun z _ => by
      rw [ENNReal.toReal_mul]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (ENNReal.ofReal_one ▸ PMF.coe_le_one _ _))).trans ?_
    rw [show ∑ z ∈ Finset.univ.filter (fun z => ¬ goodPred z), (μz z).toReal =
        (μz.toOuterMeasure {z | ¬ goodPred z}).toReal from by
      rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ => by by_cases hz : goodPred z <;> simp [hz]]
    exact toOuterMeasure_bad_challenge_le cache hcard

/-- **Finite-`n` ideal-game soundness of `prfLearnerDistinguisher`**: if `(L.learn n)` makes at most
`q` membership queries, then `prfLearnerDistinguisher L c d` accepts a uniformly random Boolean
function with probability at most `exp(-(n + 2)) + (m * q + m ^ 2) / 2 ^ n`, where
`m = prfDistinguisherSamples c d n`. -/
theorem succProbability_booleanPRFIdealGame_prfLearnerDistinguisher_le
    (L : UniformQueryLearner) (c d n q : ℕ) (hq : (L.learn n).IsQueryBounded q) :
    (Game.succProbability (booleanPRFIdealGame (prfLearnerDistinguisher L c d) n) : ℝ) ≤
      Real.exp (-((n + 2 : ℕ) : ℝ)) +
        ((prfDistinguisherSamples c d n * q + prfDistinguisherSamples c d n ^ 2 : ℕ) : ℝ) /
          (2 : ℝ) ^ n := by
  classical
  let dist : BitString n → PMF Bool := fun _ => PMF.uniformOfFintype Bool
  let prog := adaptToBitStringOracle n (L.learn n)
  let post (h : List Bool) (f : BooleanFunction n) : PMF Bool :=
    (PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).map fun z =>
      decide (prfDistinguisherCutoff c d n ≤ QueryLearner.agreeCount f (L.hypothesis n h) z)
  have hlazy := RandomOracle.run_interpret_answer_complete_prob dist prog (fun _ => none)
  simp only [PMF.monad_bind_eq_bind] at hlazy
  have heager : booleanPRFIdealGame (prfLearnerDistinguisher L c d) n =
      ((RandomOracle.complete dist (fun _ => none)).bind fun f =>
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
          prog).map (·, f)).bind fun p => post p.1 p.2 := by
    have hcompl : RandomOracle.complete dist (fun _ => none) =
        PMF.uniformOfFintype (BooleanFunction n) := by
      simpa [RandomOracle.complete, dist] using
        (PMF.pi_uniformOfFintype (ι := BitString n) (α := fun _ => Bool))
    simp only [booleanPRFIdealGame, hcompl, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      interpret_adaptToBitStringOracle, prog, post]
    congr 1
    funext f
    exact evalBooleanOracle_prfLearnerDistinguisher L c d n f
  rw [heager, ← hlazy]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  let run := ProbOracleComp.runWith (RandomOracle.answer dist) prog (fun _ => none)
  set B : ℝ := Real.exp (-((n + 2 : ℕ) : ℝ)) +
    ((prfDistinguisherSamples c d n * q + prfDistinguisherSamples c d n ^ 2 : ℕ) : ℝ) /
      (2 : ℝ) ^ n
  have hbound : ∀ p ∈ run.support,
      (((RandomOracle.complete dist p.2).bind fun f => post p.1 f) true).toReal ≤ B := by
    intro ⟨h, cache⟩ hp
    have hmem : (h, cache) ∈ ((ProbOracleComp.runWith (memoize dist) prog []).map
        fun z => (z.1, RandomOracle.ofList z.2)).support := by
      rwa [RandomOracle.run_interpret_memoize_prob, RandomOracle.ofList_nil]
    obtain ⟨⟨h', listCache⟩, hlist, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hlen : listCache.length ≤ q := by
      have hcb := RandomOracle.memoize_cache_bounds_prob dist prog (fun _ => 0) q 0
        (isQueryBounded_adaptToBitStringOracle hq)
        (OracleComp.QueriesSatisfy.of_forall (fun | .inl _ => trivial | .inr _ => le_rfl) prog)
        [] listCache h' hlist
      simpa using hcb.1
    exact ideal_cache_step_le (RandomOracle.ofList listCache) (L.hypothesis n h')
      ((RandomOracle.card_filter_lookup_isSome_le listCache).trans hlen)
  rw [Game.coe_succProbability]
  have hle : (run.bind fun p => (RandomOracle.complete dist p.2).bind fun f => post p.1 f) true ≤
      ENNReal.ofReal B := by
    rw [PMF.bind_apply]
    calc ∑' p, run p * ((RandomOracle.complete dist p.2).bind fun f => post p.1 f) true
        ≤ ∑' p, run p * ENNReal.ofReal B := by
          refine tsum_le_tsum fun p => ?_
          by_cases hp : p ∈ run.support
          · refine mul_le_mul_right ?_ (run p)
            rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ true)]
            exact ENNReal.ofReal_le_ofReal (hbound p hp)
          · simp [(PMF.apply_eq_zero_iff run p).mpr hp]
      _ = (∑' p, run p) * ENNReal.ofReal B := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal B := by rw [run.tsum_coe, one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem exp_neg_add_two_le_inv_two_pow (n : ℕ) :
    Real.exp (-((n + 2 : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    rw [show (n : ℝ) = n * 1 by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ zero_le_two h1 n
  have h3 : Real.exp (n : ℝ) ≤ Real.exp ((n + 2 : ℕ) : ℝ) :=
    Real.exp_le_exp.mpr (Nat.cast_le (α := ℝ).mpr (Nat.le_add_right n 2))
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (h2.trans h3)

/-- The ideal-game acceptance probability of `prfLearnerDistinguisher L c d` against a uniformly
random Boolean function is negligible. -/
theorem negligible_booleanPRFIdealGame_prfLearnerDistinguisher
    (L : UniformQueryLearner) (c d : ℕ) :
    Negligible fun n =>
      Game.succProbability (booleanPRFIdealGame (prfLearnerDistinguisher L c d) n) := by
  obtain ⟨cq, dq, hq⟩ := L.learn_ppt.query_bounds
  let Q (n : ℕ) : ℕ := cq * (n + 1) ^ dq
  have hQ_bound : ∀ n, (L.learn n).IsQueryBounded (Q n) := fun n => by
    have hb := (hq n).1
    simpa only [encUnary_apply, List.length_replicate, Q] using hb
  let num (n : ℕ) : ℕ :=
    1 + prfDistinguisherSamples c d n * Q n + prfDistinguisherSamples c d n ^ 2
  have hnum_poly : PolynomiallyBounded num := by
    dsimp only [num, prfDistinguisherSamples, prfDistinguisherMargin, Q]
    fun_prop
  have hneg : Negligible fun n => (num n : ℝ≥0) / (2 : ℝ≥0) ^ n := by negligible
  refine negligible_of_le hneg fun n => ?_
  rw [← NNReal.coe_le_coe]
  have hstep := succProbability_booleanPRFIdealGame_prfLearnerDistinguisher_le L c d n (Q n)
    (hQ_bound n)
  have hexp := exp_neg_add_two_le_inv_two_pow n
  refine hstep.trans ?_
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrhs : (((num n : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) =
      ((2 : ℝ) ^ n)⁻¹ +
        ((prfDistinguisherSamples c d n * Q n + prfDistinguisherSamples c d n ^ 2 : ℕ) : ℝ) /
          (2 : ℝ) ^ n := by
    push_cast [num, NNReal.coe_div, NNReal.coe_pow]
    field_simp
    ring
  linarith

/-! ### Uniform PRF unlearnability theorems -/

/-- **Uniform PRF unlearnability (infinitely-often weak form)**
([GGM1986, Section 4, Theorem 4 and Corollary, pp. 802-804];
[Valiant1984, Sections 1 and 3, CACM pp. 1135, 1137]):
if `D` is a `BooleanPRF` whose support is eventually contained in the concept family `C`, then no
`UniformQueryLearner` weakly learns `C n` with error `1 / 2 - 1 / p n` and confidence `1 / r n`
(for polynomially bounded eventually positive `p, r`) on infinitely many input lengths `n`. -/
theorem BooleanPRF.not_frequently_learnsAt {D : ∀ n, PMF (BooleanFunction n)}
    (hD : BooleanPRF D) {C : ∀ n, ConceptClass (BitString n) Bool}
    (hC : ∀ᶠ n in Filter.atTop, ∀ f ∈ (D n).support, f ∈ C n)
    (L : UniformQueryLearner) {p r : ℕ → ℕ}
    (hp : PolynomiallyBounded p) (hr : PolynomiallyBounded r)
    (hp0 : ∀ᶠ n in Filter.atTop, 0 < p n) (hr0 : ∀ᶠ n in Filter.atTop, 0 < r n) :
    ¬ ∃ᶠ n in Filter.atTop, L.LearnsAt n (C n) (1 / 2 - 1 / (p n : ℝ)) (1 - 1 / (r n : ℝ)) := by
  intro hfreq
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
  let adv := prfLearnerDistinguisher L c d
  have hreal_neg : Negligible fun n => Game.succProbability (booleanPRFRealGame D adv n) :=
    negligible_of_le
      ((negligible_booleanPRFIdealGame_prfLearnerDistinguisher L c d).add
        (hD adv (isOraclePPT_prfLearnerDistinguisher L c d)))
      fun n => Game.succProbability_le_add_of_advantage_le
        (g₀ := booleanPRFRealGame D adv n) (g₁ := booleanPRFIdealGame adv n) le_rfl
  have hsmall := hreal_neg.eventually_le_inv_polynomial
    (p := fun n => 4 * (r n + 1)) (by fun_prop) (fun n => Nat.mul_pos (by decide) (Nat.succ_pos _))
  have hcontra : ∃ᶠ _n : ℕ in Filter.atTop, False := by
    refine (hfreq.and_eventually (hC.and (hsmall.and (hp0.and hr0)))).mono
      fun n ⟨hLn, hCn, hsm, hp0n, hr0n⟩ => ?_
    have hP : p n ≤ prfDistinguisherMargin c d n :=
      (hcd n).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have hmargin : 1 / 2 - 1 / (p n : ℝ) ≤ 1 / 2 - 1 / (prfDistinguisherMargin c d n : ℝ) := by
      have := one_div_le_one_div_of_le (Nat.cast_pos (α := ℝ).mpr hp0n)
        (Nat.cast_le (α := ℝ).mpr hP)
      linarith
    have hpt : ∀ f ∈ (D n).support,
        ENNReal.ofReal (1 / (2 * (r n : ℝ))) ≤ evalBooleanOracle adv n f true := by
      intro f hf
      have hge := succProbability_evalBooleanOracle_prfLearnerDistinguisher_ge L c d n (r n)
        f (hLn.mono (Set.singleton_subset_iff.mpr (hCn f hf)) hmargin le_rfl)
      rw [Game.coe_succProbability] at hge
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ true)]
      exact ENNReal.ofReal_le_ofReal hge
    have havg : (1 : ℝ) / (2 * (r n : ℝ)) ≤
        (Game.succProbability (booleanPRFRealGame D adv n) : ℝ) := by
      have hbind : ENNReal.ofReal (1 / (2 * (r n : ℝ))) ≤ booleanPRFRealGame D adv n true := by
        rw [booleanPRFRealGame, PMF.bind_apply]
        calc ENNReal.ofReal (1 / (2 * (r n : ℝ)))
            = (∑' f, D n f) * ENNReal.ofReal (1 / (2 * (r n : ℝ))) := by
              rw [(D n).tsum_coe, one_mul]
          _ = ∑' f, D n f * ENNReal.ofReal (1 / (2 * (r n : ℝ))) := ENNReal.tsum_mul_right.symm
          _ ≤ ∑' f, D n f * evalBooleanOracle adv n f true := by
              refine tsum_le_tsum fun f => ?_
              by_cases hf : f ∈ (D n).support
              · exact mul_le_mul_right (hpt f hf) (D n f)
              · simp [(PMF.apply_eq_zero_iff (D n) f).mpr hf]
      have htr := ENNReal.toReal_mono (PMF.apply_ne_top _ true) hbind
      rw [ENNReal.toReal_ofReal (by positivity)] at htr
      simpa only [Game.coe_succProbability] using htr
    have hrpos : (0 : ℝ) < r n := Nat.cast_pos.mpr hr0n
    have hsmR : (Game.succProbability (booleanPRFRealGame D adv n) : ℝ) ≤
        1 / (4 * ((r n : ℝ) + 1)) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hsm
    have : (4 : ℝ) * ((r n : ℝ) + 1) ≤ 2 * r n :=
      (one_div_le_one_div (by positivity : (0 : ℝ) < 2 * r n)
        (by positivity : (0 : ℝ) < 4 * ((r n : ℝ) + 1))).mp (havg.trans hsmR)
    linarith
  exact hcontra.exists.elim fun _ h => h

/-- **Uniform PRF weak unlearnability** ([GGM1986, Section 4, Theorem 4 and Corollary, pp. 802-804];
[Valiant1984, Sections 1 and 3, CACM pp. 1135, 1137]): no concept family eventually containing the
support of a `BooleanPRF` is `WeaklyUniformQueryLearnable`. -/
theorem BooleanPRF.not_weaklyUniformQueryLearnable {D : ∀ n, PMF (BooleanFunction n)}
    (hD : BooleanPRF D) {C : ∀ n, ConceptClass (BitString n) Bool}
    (hC : ∀ᶠ n in Filter.atTop, ∀ f ∈ (D n).support, f ∈ C n) :
    ¬ WeaklyUniformQueryLearnable C := by
  rintro ⟨L, p, r, hp, hr, hp0, hr0, hLe⟩
  exact BooleanPRF.not_frequently_learnsAt hD hC L hp hr
    (Filter.Eventually.of_forall hp0) (Filter.Eventually.of_forall hr0) hLe.frequently

/-- No concept family eventually containing the support of a `BooleanPRF` is uniformly oracle-PPT
learnable at any constant error `ε < 1 / 2` and failure probability `δ < 1`. -/
theorem BooleanPRF.not_uniformQueryLearnable {D : ∀ n, PMF (BooleanFunction n)}
    (hD : BooleanPRF D) {C : ∀ n, ConceptClass (BitString n) Bool}
    (hC : ∀ᶠ n in Filter.atTop, ∀ f ∈ (D n).support, f ∈ C n) {ε δ : ℝ}
    (hε : ε < 1 / 2) (hδ : δ < 1) :
    ¬ UniformQueryLearnable C (fun _ => ε) (fun _ => δ) :=
  fun hL => BooleanPRF.not_weaklyUniformQueryLearnable hD hC (hL.weaklyUniformQueryLearnable hε hδ)

/-- **Keyed word-PRF unlearnability**: if `family` is a uniform `PseudorandomFunction` and `C n`
eventually contains the first-output-bit functions `KabanetsCai.restriction (family key) n n` for
all `n`-bit keys, then `C` is not `WeaklyUniformQueryLearnable`. -/
theorem PseudorandomFunction.not_weaklyUniformQueryLearnable
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family)
    {C : ∀ n, ConceptClass (BitString n) Bool}
    (hC : ∀ᶠ n in Filter.atTop, ∀ key : List Bool, key.length = n →
      KabanetsCai.restriction (family key) n n ∈ C n) :
    ¬ WeaklyUniformQueryLearnable C := by
  refine BooleanPRF.not_weaklyUniformQueryLearnable hF.booleanPRF ?_
  filter_upwards [hC] with n hCn f hf
  obtain ⟨key, hkey, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hf
  exact hCn key (BitString.length_of_mem_support_uniformList hkey)

/-! ### Inline non-vacuity witnesses -/

-- Non-vacuity witness: a concrete `UniformQueryLearner` reading the oracle at `0^n` and outputting
-- a 1-bit constant-function code learns the class of constant Boolean functions with zero error
-- and zero failure probability at every input length `n`.
private example :
    WeaklyUniformQueryLearnable (fun n => {f : BooleanFunction n | ∀ x y, f x = f y}) := by
  let learner : UniformQueryLearner := {
    learn := fun n =>
      (fun reply => [reply.headD false]) <$>
        (List.take 1 <$> ProbOracleComp.query ((), List.replicate n false))
    learn_ppt := by
      have hq : IsOraclePPTOn (Operation := Unit) encUnary encBits
          (fun n => List.take 1 <$> ProbOracleComp.query ((), List.replicate n false)) :=
        IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
      exact hq.map (by realize_ppt)
    eval := fun p => p.1.headD false
    eval_ppt := by
      unfold Validation.encEval
      realize_ppt }
  have hlearn : UniformQueryLearnable (fun n => {f : BooleanFunction n | ∀ x y, f x = f y})
      (fun _ => 0) (fun _ => 0) := by
    refine ⟨learner, Filter.Eventually.of_forall fun n f hf => ?_⟩
    have heval : ProbComp.eval ((learner.learn n).run (membershipOracle f)) =
        PMF.pure [f (BitString.ofList n (List.replicate n false))] := by
      simp [learner, ProbOracleComp.run_map, ProbOracleComp.run_query, membershipOracle]
    rw [heval, PMF.toOuterMeasure_pure_apply]
    have hhyp : learner.hypothesis n [f (BitString.ofList n (List.replicate n false))] = f := by
      funext x
      simpa [learner, UniformQueryLearner.hypothesis] using
        hf (BitString.ofList n (List.replicate n false)) x
    simp [hhyp]
  exact hlearn.weaklyUniformQueryLearnable (by norm_num) (by norm_num)

end Cslib.MachineLearning.UniformLearning
