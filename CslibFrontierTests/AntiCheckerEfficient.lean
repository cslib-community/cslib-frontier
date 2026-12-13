/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.MCSP.AntiChecker.Efficient
import CslibFrontier.Computability.MCSP.AntiChecker.Generator
import CslibFrontier.Computability.MCSP.AntiChecker.Oracle.PolyTime
import CslibFrontier.Computability.MCSP.Magnification.AntiChecker

/-!
# Tests for efficient anti-checkers, anti-checker oracles, and the generator

Covers OPS Lemma 4.1, Gap-MCSP oracle circuits, contradictory vs. empty oracle queries, and the
anti-checker generator under `P/poly` and empty oracles.
-/

namespace CslibFrontierTests.AntiCheckerEfficient

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.MCSP.AntiChecker
  Cslib.Complexity Turing.MultiTapeTM Filter

-- OPS Lemma 4.1 at `β = 1 / 100`: for all large `n`, a circuit with `2 ^ (n + k n / 100)` gates
-- outputs `⌊2 ^ (n / 10)⌋₊` strings that catch every small circuit on a hard function.
example (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ C : Circuit signature (2 ^ n) (⌊(2 : ℝ) ^ (10 * (1 / 100 : ℝ) * n)⌋₊ * n),
        (C.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + k * (1 / 100 : ℝ) * n) ∧
        ∀ f : BooleanFunction n,
          ⌊(2 : ℝ) ^ ((1 / 100 : ℝ) * n)⌋₊ < complexity interpretation (single f) →
          IsAntiChecker (computableFunctions n ⌊(2 : ℝ) ^ ((1 / 100 : ℝ) * n) / (10 * n)⌋₊) f
            (Set.range fun i =>
              BitString.block (C.eval interpretation (MCSP.truthTable n f)) i) := by
  obtain ⟨k, hk⟩ := exists_antiChecker_circuit_of_NP_subset_PPoly hNP
  exact ⟨k, hk _ (by norm_num)⟩

-- The explicit form: under `NP ⊆ P/poly`, one constant bounds the circuit for every `n`, `s` and
-- number of output blocks at least the number of rounds.
example (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c : ℕ, ∀ n s : ℕ, 0 < n →
      ∃ C : Circuit signature (2 ^ n) (antiCheckerRounds n s * n),
        C.size ≤ 2 ^ n * c * (n + s + 1) ^ c := by
  obtain ⟨c, hc⟩ := exists_antiChecker_circuit_le_of_NP_subset_PPoly hNP
  exact ⟨c, fun n s hn => (hc n s _ hn le_rfl).imp fun _ h => h.1⟩

-- Gap-MCSP oracle circuits at `n = 1` with thresholds `1` and `9`, the least `s₂` the gap allows:
-- the circuit accepts the truth table of a constant function, which has one gate. At `n = 1` every
-- function has fewer than `9` gates, so there are no no-instances to reject; the large-`n` example
-- below is the non-vacuous use.
example : ∃ E : Circuit oracleSignature (2 ^ 1) 1,
    E.size ≤ 5000 * 2 ^ 1 * 9 ^ 5 ∧
    E.eval (oracleInterpretation antiCheckerOracle) (MCSP.truthTable 1 fun _ => false) 0 =
      true := by
  obtain ⟨E, hsize, -, -, -, hyes, -⟩ :=
    exists_oracleCircuit_gapMCSP (s₁ := fun _ => 1) (s₂ := fun _ => 9) (n := 1) (by norm_num)
  refine ⟨E, hsize, hyes _ ?_⟩
  rw [GapMCSP.ofFn_mem_yesSet_iff, Equiv.symm_apply_apply, complexity_const]

-- The thresholds of OPS Lemma 4.1 meet the gap condition for all large `n`, so
-- `Gap-MCSP[⌊2 ^ (β n) / 10 n⌋₊, ⌊2 ^ (β n)⌋₊]` has the oracle circuits for all large `n`.
example {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Circuit oracleSignature (2 ^ n) 1,
      E.size ≤ 5000 * 2 ^ n * ⌊(2 : ℝ) ^ (β * n)⌋₊ ^ 5 ∧
      (∀ T : BitString (2 ^ n),
        List.ofFn T ∈ GapMCSP.yesSet (fun n => ⌊(2 : ℝ) ^ (β * n) / (10 * n)⌋₊) →
        E.eval (oracleInterpretation antiCheckerOracle) T 0 = true) ∧
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.noSet (fun n => ⌊(2 : ℝ) ^ (β * n)⌋₊) →
        E.eval (oracleInterpretation antiCheckerOracle) T 0 = false) := by
  filter_upwards [eventually_mul_floor_div_add_le_floor hβ] with n hn
  obtain ⟨E, hsize, -, -, -, hyes, hno⟩ :=
    exists_oracleCircuit_gapMCSP (s₁ := fun n => ⌊(2 : ℝ) ^ (β * n) / (10 * n)⌋₊)
      (s₂ := fun n => ⌊(2 : ℝ) ^ (β * n)⌋₊) hn
  exact ⟨E, hsize, hyes, hno⟩

section OracleAndGenerator

-- Contradictory samples at one input are a yes-query at power `1` and threshold `0`.
example (n s : ℕ) (x : BitString n) :
    encQuery (Query.ofSamples n s 1 0 [(x, false), (x, true)]) ∈ antiCheckerOracle := by
  by_contra h
  obtain ⟨g, -, hg⟩ := encQuery_ofSamples_one_zero_notMem_antiCheckerOracle_iff.1 h
  have h0 := hg (x, false) (by simp)
  have h1 := hg (x, true) (by simp)
  simp_all

-- No samples are a no-query at power `1` and threshold `0` for circuits with one gate.
example (n : ℕ) : encQuery (Query.ofSamples n 1 1 0 []) ∉ antiCheckerOracle :=
  encQuery_ofSamples_one_zero_notMem_antiCheckerOracle_iff.2
    ⟨fun _ => true, mem_computableFunctions_iff_complexity_le.2 (complexity_const true).le,
      by simp⟩

-- Under `NP ⊆ P/poly`, a `P/poly` language agreeing with the anti-checker oracle is a threshold
-- oracle for the greedy at every positive power.
open scoped Classical in
example (hNP : NP encBits ⊆ PPolyOn encBits) (n s ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ O ∈ PPoly, IsThresholdOracle (validCertificates n s) (certificateFunction n s) ℓ
      (fun P u => decide (encQuery (Query.ofSamples n s ℓ u P) ∈ O)) := by
  obtain ⟨O, hO, h⟩ := exists_mem_PPoly_agrees_antiCheckerOracle hNP
  exact ⟨O, hO, isThresholdOracle_of_eq_true_iff hℓ fun P u => by
    rw [decide_eq_true_iff]
    exact h _⟩

-- A query with one sample on three inputs has `2 (3 + 2 + 4 + 5) + 4 + (4 · 3 + 5) = 49` bits.
example (P : List (BitString 3 × Bool)) (hP : P.length = 1) :
    (encQuery (Query.ofSamples 3 2 4 5 P)).length = 49 := by
  rw [length_encQuery_ofSamples, hP]

-- Under `NP ⊆ P/poly`, the generator with a `P/poly` oracle builds an anti-checker.
example (hNP : NP encBits ⊆ PPolyOn encBits) {n : ℕ} (hn : 0 < n) (s : ℕ) :
    ∃ O ∈ PPoly, ∀ f : BooleanFunction n,
      n * s + complexity interpretation (single (strictMajority n)) <
          complexity interpretation (single f) →
        IsAntiChecker (computableFunctions n s) f
          {x | x ∈ (samplesOf ((generator n s (antiCheckerPower n s) (antiCheckerRounds n s)).eval
            (oracleInterpretation O) (MCSP.truthTable n f))).map Prod.fst} := by
  obtain ⟨O, hO, h⟩ := exists_mem_PPoly_agrees_antiCheckerOracle hNP
  exact ⟨O, hO, fun f hf => isAntiChecker_samplesOf_generator hn h hf⟩

-- Under the empty oracle no query is accepted, so one round picks the default input.
example (n s ℓ : ℕ) (f : BooleanFunction n) :
    samplesOf ((generator n s ℓ 1).eval (oracleInterpretation 0) (MCSP.truthTable n f)) =
      [(default, f default)] := by
  have hnone : ∀ P u, queryOracle (0 : Language Bool) n s ℓ P u = false := fun P u => by
    rw [Bool.eq_false_iff, ne_eq, queryOracle_eq_true_iff]
    exact Language.notMem_zero _
  have hfind : (BitString.enum n).find? (fun _ => false) = none := List.find?_eq_none.2 (by simp)
  rw [samplesOf_eval_generator]
  simp [greedy, AntiChecker.step, AntiChecker.select, hnone, hfind]

example (s ℓ : ℕ) : (generator 1 s ℓ 2).size = 36 ∧
    (generator 1 s ℓ 2).program.cost OracleOp.queryWeight = 4 := by
  constructor <;> norm_num [size_generator, cost_generator]

/-- Non-vacuity of the Gap-MCSP locality bound at `s₁ n = n`, `n = 100`: each oracle gate reads
strictly fewer than `2 ^ 100` bits. -/
example : 5000 * (100 * 100 + 2 + 2 * 100 * (100 + 2)) ^ 5 < 2 ^ 100 := by
  norm_num

end OracleAndGenerator

end CslibFrontierTests.AntiCheckerEfficient
