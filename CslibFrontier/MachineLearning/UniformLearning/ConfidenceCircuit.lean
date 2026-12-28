/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Minterms
public import CslibFrontier.Computability.Circuit.Boolean.PopulationCount
import CslibFrontier.Computability.Circuit.Boolean.Simps

/-!
# Circuits for confidence amplification

Use one independently trained circuit per prefix. When there are fewer inputs
than prefixes, use the disjunction of the positively labeled minterms instead.
Both layouts are fixed by the dimensions and use only linear gate overhead.

## Main results

* `eval_mux` and `eval_table` give the semantics of the two layouts.
* `size_amplifier_le` bounds their De Morgan gate counts.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.Validation

open Circuits BitString Finset

variable {n d u : ℕ}

private def mask (k : ℕ) (i : Fin k) : Formula Boolean.signature (k + k) :=
  (Formula.input (Fin.castAdd k i)).and (Formula.input (Fin.natAdd k i))

/-- Select one of the subcircuits by the leading bits of the input. -/
def mux (hd : d ≤ n) (C : Fin (2 ^ d) → Circuit Boolean.signature n 1) :
    Circuit Boolean.signature n 1 :=
  (Boolean.linearThresholdCircuit (2 ^ d) 1).comp
    ((Circuit.pi fun i => (mask (2 ^ d) i).toCircuit).comp
      (((Boolean.mintermCircuit d).comp (Circuit.wiring Boolean.signature (Fin.castLE hd))).append
        (Circuit.pi C)))

/-- The prefix determines the selected wire. -/
theorem eval_mux (hd : d ≤ n) (C : Fin (2 ^ d) → Circuit Boolean.signature n 1)
    (x : BitString n) :
    (mux hd C).eval Boolean.interpretation x 0 =
      (C (equivFin d (x ∘ Fin.castLE hd))).eval Boolean.interpretation x 0 := by
  rw [mux, Circuit.eval_comp, Boolean.eval_linearThresholdCircuit, single_apply,
    threshold_one_right, Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [circuit_simps, mask, Function.comp_def]
  simp

private def term (p : BitString n × Bool) : Formula Boolean.signature (2 ^ n) :=
  if p.2 then Formula.input (equivFin n p.1) else Formula.const false

/-- One term per example, with minterm wires shared across examples. -/
def table (xs : Fin u → BitString n × Bool) : Circuit Boolean.signature n 1 :=
  (Boolean.linearThresholdCircuit u 1).comp
    ((Circuit.pi fun i => (term (xs i)).toCircuit).comp (Boolean.mintermCircuit n))

/-- Every labeled example is classified correctly, even with duplicate rows. -/
theorem eval_table (f : BooleanFunction n) (x : Fin u → BitString n) (j : Fin u) :
    (table fun i => (x i, f (x i))).eval Boolean.interpretation (x j) 0 = f (x j) := by
  rw [table, Circuit.eval_comp, Boolean.eval_linearThresholdCircuit, single_apply,
    threshold_one_right, Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : f (x i) = true
    · have he : x j = x i := by simpa [circuit_simps, term, h] using hi
      rw [he, h]
    · simp [circuit_simps, term, h] at hi
  · exact fun h => ⟨j, by simp [circuit_simps, term, h]⟩

/-- A fixed layout with subcircuit and labeled minterm instructions. -/
@[expose] def amplifier (C : Fin (2 ^ d) → Circuit Boolean.signature n 1)
    (xs : Fin u → BitString n × Bool) : Circuit Boolean.signature n 1 :=
  if hd : d ≤ n then mux hd C else table xs

/-- The gate overhead beyond the supplied subcircuits is linear in the
number of prefixes and the number of minterm instructions. -/
theorem size_amplifier_le (C : Fin (2 ^ d) → Circuit Boolean.signature n 1)
    (xs : Fin u → BitString n × Bool) :
    (amplifier C xs).size ≤ 481 * (2 ^ d + u + 1) + ∑ i, (C i).size := by
  unfold amplifier
  split
  · have hm := Boolean.size_mintermCircuit_add_three_le d
    have ht := Boolean.size_linearThresholdCircuit_le (2 ^ d) 1
    simp [mux, Circuit.size_comp, Circuit.size_append, Circuit.size_pi, mask]
    omega
  · next hd =>
    have hm := Boolean.size_mintermCircuit_add_three_le n
    have ht := Boolean.size_linearThresholdCircuit_le u 1
    have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge hd)
    have hs : ∑ i, (term (xs i)).toCircuit.size ≤ u := by
      have h (i : Fin u) : (term (xs i)).toCircuit.size ≤ 1 := by
        unfold term
        split <;> simp
      simpa using sum_le_sum (s := univ) fun i _ => h i
    rw [table, Circuit.size_comp, Circuit.size_comp, Circuit.size_pi]
    omega

end Cslib.MachineLearning.UniformLearning.Validation
