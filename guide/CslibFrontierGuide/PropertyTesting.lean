/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Computability.PropertyTesting.Linearity
import CslibFrontier.Computability.PropertyTesting.Dictator
import Mathlib.Tactic.NormNum

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Property Testing" =>
%%%
tag := "property-testing"
%%%

A property tester asks a global question while reading only a few entries of a large input.
Linearity testing is the smallest revealing example. Given the truth table of a Boolean function
on the cube, can three queries tell whether it is a parity?

The answer has two parts. One BLR trial queries the table at independent uniform points `x` and
`y`, and at their sum `x + y`. Every parity passes. A function whose relative Hamming distance
from every parity is at least `ε` passes with probability at most `1 - ε`. Repeating the trial
`k` times reduces that upper bound to `(1 - ε) ^ k` and makes at most `3 * k` queries.

This is a query bound, not a machine-running-time claim. The input is already a truth table:
evaluating an entry is one query. Sampling points, storing them, and representing an exponentially
large table belong to a separate cost model.

```
import CslibFrontier.Computability.PropertyTesting.Linearity
import CslibFrontier.Computability.PropertyTesting.Dictator
import Mathlib.Tactic.NormNum

open Cslib Cslib.BitString Finset
open PCP HadamardTester
open scoped BigOperators
```

```lean -show
open Cslib Cslib.BitString Finset
open PCP HadamardTester
open scoped BigOperators
```

# Can three queries test whether a truth table is linear?
%%%
tag := "linearity-testing"
%%%

A single trial checks the equation
`f x ^^ f y = f (x + y)`, where `^^` is exclusive-or and addition on bit strings is
coordinatewise exclusive-or. Passing one trial is evidence, not a certificate: a nonlinear
function may pass for many choices of `x` and `y`.

Conjunction on two bits is a compact counterexample. It is not a parity, yet it passes on ten of
the sixteen ordered pairs of points, so its exact one-trial acceptance probability is `5 / 8`.

```lean
/-- Conjunction on the two-bit cube. -/
def twoBitAnd (x : Fin 2 → Bool) : Bool :=
  x 0 && x 1

theorem blrAcceptance_twoBitAnd : blrAcceptance twoBitAnd = 5 / 8 := by
  simp only [blrAcceptance, Fin.expect_univ_cons, Fintype.expect_bool,
    Fintype.expect_unique]
  simp only [twoBitAnd, Nat.reduceAdd, Fin.isValue, Fin.cons_zero,
    Fin.cons_one, Bool.and_self, bne_self_eq_false, Pi.add_apply,
    Bool.add_eq_xor, ↓reduceIte, Bool.and_true, Bool.bne_true,
    Bool.not_false, add_self_div_two, Bool.and_false,
    Bool.bne_false, Bool.false_eq_true, Bool.true_eq_false,
    add_zero, zero_div, one_div, zero_add]
  norm_num

example : (blrTest (Fin 2)).acceptProb twoBitAnd = 5 / 8 := by
  rw [acceptProb_blrTest, blrAcceptance_twoBitAnd]
```

The first theorem computes the average directly; the second uses Frontier's bridge from the BLR
average to the local tester's acceptance probability. Two independent repetitions square the
probability. They still do not reject every nonlinear table.

```lean
example :
    ((blrTest (Fin 2)).repeatAll 2).acceptProb twoBitAnd = 25 / 64 := by
  rw [LocalTest.acceptProb_repeatAll, acceptProb_blrTest,
    blrAcceptance_twoBitAnd]
  norm_num
```

A fixed random seed makes the three queried points visible. The seed below chooses the two
singleton bit strings. Conjunction returns `false`, `false`, and `true`, so the equation fails.
The parity of both coordinates passes on the same queries.

```lean
example :
    ((blrTest (Fin 2)).decisionTree
      (![true, false], ![false, true])).eval twoBitAnd = false := by
  decide

example :
    ((blrTest (Fin 2)).decisionTree
      (![true, false], ![false, true])).eval (parityOn {0, 1}) = true := by
  decide
```

Change `twoBitAnd` to another truth table, or change either point in the seed, to trace exactly
which three entries are read and whether the equation holds.

## What does repetition guarantee?

Completeness is one-sided: for every finite cube, every parity, and every number of independent
trials, acceptance has probability one.

```lean
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (S : Finset ι) :
    ((blrTest ι).repeatAll k).acceptProb (parityOn S) = 1 :=
  acceptProb_repeatAll_blrTest_parityOn k S
```

Soundness needs an explicit promise. The quantifier is over every parity `parityOn S`; distance is
the number of differing table entries divided by the cube size `2 ^ Fintype.card ι`. Under that
promise, `k` independent trials accept with probability at most `(1 - ε) ^ k`.

```lean
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {ε : ℝ}
    (hfar : ∀ S : Finset ι,
      ε ≤ (hammingDist f (parityOn S) : ℝ) / 2 ^ Fintype.card ι)
    (k : ℕ) :
    ((blrTest ι).repeatAll k).acceptProb f ≤ (1 - ε) ^ k :=
  acceptProb_repeatAll_blrTest_le hfar k
```

Finally, the decision tree counts table reads along a run. Repeated coordinates still count as
queries, so this is a worst-case upper bound rather than a claim that every run touches exactly
`3 * k` distinct entries.

```lean
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (r : Fin k → (ι → Bool) × (ι → Bool)) :
    (((blrTest ι).repeatAll k).decisionTree r).depth ≤ 3 * k :=
  depth_decisionTree_repeatAll_blrTest_le k r
```

The completeness, soundness, and query-bound statements above are checked Lean declarations.
The exact `5 / 8` and `25 / 64` calculations are checked examples derived from the definitions.
The soundness theorem uses the formalized BLR result attributed to O'Donnell, Theorem 1.30 and
Example 7.3; its [BLR linearity testing result record][local-testing] and the
[amplification result record][amplification] link the theorem names to the cited source. The
[Analysis of Boolean Functions chapter][boolean-analysis] develops the Fourier viewpoint behind
the test.

# Can a three-query tester distinguish parity from a dictator?
%%%
tag := "dictator-testing"
%%%

A dictator is the function that returns one fixed input coordinate, called a long-code table
in Frontier (`longCode i`). Every dictator is a parity, but the parity of two coordinates is not
a dictator. A linearity tester cannot distinguish these two kinds of table: both pass every
BLR trial. On the two-bit cube, the function `x 0 ^^ x 1` differs from either single-coordinate
function at two of the four inputs.

```lean
example : (blrTest (Fin 2)).acceptProb (parityOn {0, 1}) = 1 := by
  rw [acceptProb_blrTest, blrAcceptance_parityOn]
```

To distinguish them, change the correlation between the three queried points. The not-all-equal
(NAE) test independently chooses, for each coordinate, one of the six nonconstant triples of
bits, uniformly. Use the three columns as query points. Accept if the three returned bits are
not all equal.

For a single-coordinate function the returned triple is exactly the triple sampled at that
coordinate, so it always passes. For two-bit parity, the returned triple is the coordinatewise
exclusive-or of two independent sampled triples. Equal triples give three zeros, and
complementary triples give three ones. For each of the six first triples there are exactly two
rejecting second triples. Thus NAE rejects on 12 of the 36 ordered pairs and accepts on 24.

The sampling is also a three-candidate election: a coordinate represents a voter; its three
bits say which candidate wins each of the cyclic pairwise comparisons according to that voter's
ranking. A uniform ranking gives each nonconstant triple once. An all-equal output describes a
cycle, whereas a nonconstant output has a Condorcet winner (a candidate beating both opponents).
The bridge {name}`Cslib.BitString.acceptProb_naeTest` equates the NAE acceptance probability
with the probability of such a winner. Following the existing Condorcet election test, the next
example counts the 24 winning profiles and converts the count into a probability.

```lean
theorem naeAcceptance_twoBitParity :
    (naeTest (Fin 2)).acceptProb (parityOn {0, 1}) = 2 / 3 := by
  have hcard : #{π : Fin 2 → Equiv.Perm (Fin 3) |
      ∃ c, IsCondorcetWinner
        (fun _ => parityOn ({0, 1} : Finset (Fin 2))) π c} = 24 := by
    decide +kernel
  rw [acceptProb_naeTest, condorcetWinnerProb,
    Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const,
    hcard, Fintype.card_fun, Fintype.card_perm]
  norm_num [Nat.factorial]
```

## Why mix tests instead of running both?

NAE alone also accepts a negated dictator on every trial, since complementing three
nonconstant bits preserves the NAE condition. BLR excludes this particular false positive:
a negated coordinate has `f 0 = true`, contrary to the parity equation. The tests therefore
check different conditions.

Running both on independent random coins uses six query slots and has rejection rate at least
`1 / 10` ({name}`Cslib.BitString.isLocalTester_blrAndNaeTest`). Instead, toss a fair coin to
choose either BLR or NAE. The resulting BLR+NAE test uses only three query slots and its
acceptance probability is the average of the two acceptance probabilities
({name}`Cslib.BitString.acceptProb_blrPlusNaeTest`). The two-bit parity now passes with
probability `5 / 6`, not one; a dictator still passes with certainty.

```lean
example :
    (blrPlusNaeTest (Fin 2)).acceptProb (parityOn {0, 1}) = 5 / 6 := by
  rw [acceptProb_blrPlusNaeTest, blrAcceptance_parityOn,
    ← acceptProb_naeTest, naeAcceptance_twoBitParity]
  norm_num

example (i : Fin 2) :
    (blrPlusNaeTest (Fin 2)).acceptProb (longCode i) = 1 :=
  isLocalTester_blrPlusNaeTest.complete _ ⟨i, rfl⟩
```

The general theorem ({name}`Cslib.BitString.isLocalTester_blrPlusNaeTest`) guarantees a
rejection rate of at least `1 / 20` relative to the distance from the nearest dictator.
If a table differs from every single-coordinate function on at least an `ε` fraction of
the inputs, for `0 ≤ ε ≤ 1` its acceptance probability is at most `1 - ε / 20`.
That is a bound, not an exact rejection probability. For instance, the two-bit parity is
`1 / 2`-far from each dictator; the guarantee is rejection at least `1 / 40`, while the
example above gives the stronger exact value `1 / 6`.

```lean
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {ε : ℝ} (hε : ε ≤ 1)
    (hfar : ∀ i : ι,
      ε ≤ (hammingDist f (longCode i) : ℝ) /
        Fintype.card (ι → Bool)) :
    (blrPlusNaeTest ι).acceptProb f ≤ 1 - (1 / 20) * ε := by
  apply isLocalTester_blrPlusNaeTest.acceptProb_le_of_far hε
  rintro _ ⟨i, rfl⟩
  exact hfar i
```

Why does this guarantee hold? A small failure probability for the mixture means that neither
component fails often. The BLR analysis supplies a nearby parity and the NAE analysis forces
large Fourier weight on singleton sets. Parseval's identity then rules out a nearby parity
supported on zero or multiple coordinates. The proof uses uniform finite-table distance,
not a particular distribution of real-world inputs. Three is the size of the query layout;
it is not a running-time bound or a guarantee of three distinct table entries.

The general rejection rates are O'Donnell's Theorems 7.6 and 7.7
in [Analysis of Boolean Functions, §7.1, pp. 174–177][dictator-source].
The [BLR+NAE dictator testing result record][local-testing] links Vincent Liew's formalized
statements to that source. The Condorcet calculation uses the definitions and proof pattern
in the [maintained election tests][condorcet-tests] by Vincent Liew and Samuel Schlesinger.
The examples above are Lean statements; the counting and Fourier explanations are editorial.

[local-testing]: https://www.cslib.io/cslib-frontier/viz/results.html#r=odonnell-dictator-local-testing
[amplification]: https://www.cslib.io/cslib-frontier/viz/results.html#r=odonnell-local-tester-amplification
[boolean-analysis]: https://www.cslib.io/cslib-frontier/guide/Analysis-of-Boolean-Functions/#boolean-analysis
[dictator-source]: https://arxiv.org/abs/2105.10386v1
[condorcet-tests]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/BooleanAnalysisCondorcetElection.lean
