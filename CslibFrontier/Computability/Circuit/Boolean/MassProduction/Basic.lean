/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.Circuit.Boolean.NonconstantCost
public import Cslib.Computability.Circuit.Boolean.Complexity
import CslibFrontier.Computability.Circuit.Simulation

/-!
# Boolean circuit mass production

Mass complexity is the minimum cost of evaluating a Boolean function on several independent
input blocks. Constants are free; NOT, AND and OR each cost one. The circuits and interpretation
are CSLib's, and the minimum is the existing weighted source complexity with raw inputs supplied.

The discrete exponential copy budget is `2 ^ (numerator * inputs / denominator)`, with natural
division implementing the floor. The bounding constant is chosen before the input length,
function and number of copies. These definitions state the eventual and every-positive-length
versions; the exponential-range theorem requires further constructions.

## Main definitions

* `Cslib.Circuits.Boolean.MassProduction.massComplexity`: minimum cost of independent copies.
* `Cslib.Circuits.Boolean.MassProduction.rationalCopyBudget`: discrete copy budget
  `2 ^ (numerator * inputs / denominator)`.
* `Cslib.Circuits.Boolean.MassProduction.MassProductionBound`: the bound at one input length.
* `Cslib.Circuits.Boolean.MassProduction.MassProducesAt`,
  `Cslib.Circuits.Boolean.MassProduction.MassProducesAtAllLengths`: the eventual and all-length
  rational-rate statements.
* `Cslib.Circuits.Boolean.MassProduction.ExponentialMassProduction`: the all-length statement
  for every fixed nonnegative rational exponent below one.

## Main results

* `Cslib.Circuits.Boolean.MassProduction.massComplexity_le_iff`: a finite budget has a circuit.
* `Cslib.Circuits.Boolean.MassProduction.massComplexity_mono`: monotonicity in the copy count.
* `Cslib.Circuits.Boolean.MassProduction.massComplexity_le_complexity`: comparison with size.
* `Cslib.Circuits.Boolean.MassProduction.massComplexity_le_replicate`: the naive upper bound.
* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_table_le`: prepare a batch and retained
  state together, evaluate the table once, and decode while preserving the shared preparation.

## References

* Adapted from MassProduction/Statement.lean and MassProduction/DirectProduct.lean in
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction].
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.MassProduction

variable {n k : ℕ} {f : (Fin n → Bool) → Bool}

/-- Minimum cost of evaluating `f` on independent blocks, with constants free. -/
noncomputable def massComplexity (f : (Fin n → Bool) → Bool) (k : ℕ) : ℕ∞ :=
  ecomplexityFrom interpretation nonconstantCost (directProduct f k) id

/-- Every finite bound is witnessed by a circuit with that nonconstant-gate budget. -/
theorem massComplexity_le_iff {b : ℕ} : massComplexity f k ≤ b ↔
    ∃ c : Circuit signature (k * n) k, c.Computes interpretation (directProduct f k) ∧
      c.program.cost nonconstantCost ≤ b :=
  ecomplexityFrom_le_iff

/-- The Boolean basis implements every finite direct product, including at zero inputs. -/
theorem massComplexity_ne_top : massComplexity f k ≠ ⊤ :=
  ecomplexityFrom_ne_top_iff.mpr (Interpretation.IsComplete.exists_computes _)

/-- Some circuit attains the minimum cost. This is an existence theorem, not an efficient
algorithm for finding a minimum circuit. -/
theorem exists_computes_cost_eq_massComplexity :
    ∃ c : Circuit signature (k * n) k, c.Computes interpretation (directProduct f k) ∧
      (c.program.cost nonconstantCost : ℕ∞) = massComplexity f k :=
  exists_computesFrom_cost_eq_ecomplexityFrom (ecomplexityFrom_ne_top_iff.mp massComplexity_ne_top)

/-- Charging only nonconstant gates costs at most the minimum size, which counts every gate. -/
theorem massComplexity_le_complexity :
    massComplexity f k ≤ complexity interpretation (directProduct f k) := by
  obtain ⟨c, hc, hsize⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := directProduct f k)
  exact massComplexity_le_iff.mpr ⟨c, hc, (Program.cost_nonconstantCost_le _).trans hsize.le⟩

/-- Evaluating zero copies of `f` has mass complexity zero. -/
@[simp] theorem massComplexity_zero : massComplexity f 0 = 0 :=
  ecomplexityFrom_directProduct_zero

/-- Discarding copies cannot increase minimum cost, including discarding all copies. -/
theorem massComplexity_mono {small large : ℕ} (h : small ≤ large) :
    massComplexity f small ≤ massComplexity f large :=
  ecomplexityFrom_directProduct_mono h

/-- Naive independent replication costs at most the number of copies times one-copy cost. -/
theorem massComplexity_le_replicate (k : ℕ) :
    massComplexity f k ≤ (k : ℕ∞) * ecomplexityFrom interpretation nonconstantCost (single f) id :=
  ecomplexityFrom_directProduct_le k

/-- Rewiring every input block adds no cost. -/
theorem massComplexity_comp_wiring_le {p : ℕ} (select : Fin n → Fin p) (k : ℕ) :
    massComplexity (fun x => f (x ∘ select)) k ≤ massComplexity f k :=
  ecomplexityFrom_directProduct_comp_wiring_le select k

/-- Prepare retained state and a batch of addresses with one shared circuit, evaluate the fixed
table on all addresses, then decode from the retained state and the answers. The preparation
outputs its `r` retained bits first, followed by `k` consecutive `L`-bit address blocks.
The table cost ignores constant gates; the preparation and decoder are charged their full size. -/
theorem ecomplexityFrom_table_le {L r p : ℕ} (F : BooleanFunction L)
    (prepare : BitString n → BitString (r + k * L))
    (decode : BitString (r + k) → BitString p) :
    ecomplexityFrom interpretation nonconstantCost
        (fun x => decode (Fin.append (prepare x ∘ Fin.castAdd (k * L))
          (directProduct F k (prepare x ∘ Fin.natAdd r)))) id ≤
      massComplexity F k +
        (complexity interpretation prepare + complexity interpretation decode : ℕ) := by
  obtain ⟨ca, ha, hsa⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := prepare)
  obtain ⟨cf, hf, hsf⟩ := exists_computes_cost_eq_massComplexity (f := F) (k := k)
  obtain ⟨cd, hd, hsd⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := decode)
  let c := cd.comp (((Circuit.id signature r).parallel cf).comp ca)
  have hc : c.ComputesFrom interpretation
      (fun x => decode (Fin.append (prepare x ∘ Fin.castAdd (k * L))
        (directProduct F k (prepare x ∘ Fin.natAdd r)))) id := by
    intro x
    simp only [c, id_eq, Circuit.eval_comp, Circuit.eval_parallel,
      Circuit.id, Circuit.eval_wiring, Function.comp_id]
    rw [ha x, hf _, hd _]
  have hcost : c.program.cost nonconstantCost ≤
      ca.size + cf.program.cost nonconstantCost + cd.size := by
    have haCost := Program.cost_nonconstantCost_le ca.program
    have hdCost := Program.cost_nonconstantCost_le cd.program
    simp only [c, Circuit.cost_program_comp, Circuit.cost_program_parallel,
      Circuit.id, Circuit.cost_program_wiring, zero_add]
    omega
  calc
    _ ≤ (c.program.cost nonconstantCost : ℕ∞) := ecomplexityFrom_le_of_computesFrom c hc
    _ ≤ (ca.size + cf.program.cost nonconstantCost + cd.size : ℕ) := by exact_mod_cast hcost
    _ = _ := by
      rw [hsa, hsd, Nat.cast_add, Nat.cast_add, hsf, Nat.cast_add]
      ac_rfl

/-- The copy budget at rational exponent `numerator / denominator`, rounding down. -/
def rationalCopyBudget (numerator denominator inputs : ℕ) : ℕ :=
  2 ^ (numerator * inputs / denominator)

/-- `rationalCopyBudget` is monotone in the numerator. -/
theorem rationalCopyBudget_mono_numerator {small large denominator inputs : ℕ}
    (h : small ≤ large) :
    rationalCopyBudget small denominator inputs ≤ rationalCopyBudget large denominator inputs :=
  Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.mul_le_mul_right inputs h))

/-- `rationalCopyBudget` is monotone in the input length. -/
theorem rationalCopyBudget_mono_inputs {numerator denominator small large : ℕ}
    (h : small ≤ large) :
    rationalCopyBudget numerator denominator small ≤
      rationalCopyBudget numerator denominator large :=
  Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.mul_le_mul_left numerator h))

/-- The uniform bound at one input length, for a positive denominator and every function and
positive allowed copy count. -/
def MassProductionBound (numerator denominator constant inputs : ℕ) : Prop :=
  0 < denominator ∧
    ∀ (f : (Fin inputs → Bool) → Bool) (copies : ℕ), 0 < copies →
      copies ≤ rationalCopyBudget numerator denominator inputs →
        massComplexity f copies ≤ (constant * (2 ^ inputs / inputs) : ℕ)

/-- Decreasing the allowed numerator preserves a bound at one input length. -/
theorem MassProductionBound.mono_numerator {small large denominator constant inputs : ℕ}
    (h : MassProductionBound large denominator constant inputs) (hle : small ≤ large) :
    MassProductionBound small denominator constant inputs :=
  ⟨h.1, fun f copies hc hb => h.2 f copies hc (hb.trans (rationalCopyBudget_mono_numerator hle))⟩

/-- Eventual mass production at a fixed rational exponent with positive denominator. The constant
and cutoff may depend on the exponent, but are uniform in input length, function and number of
copies. -/
def MassProducesAt (numerator denominator : ℕ) : Prop :=
  0 < denominator ∧
    ∃ constant cutoff : ℕ, ∀ inputs : ℕ, 0 < inputs → cutoff ≤ inputs →
      MassProductionBound numerator denominator constant inputs

/-- Mass production at every positive input length, with a positive denominator and one constant
for the fixed exponent. -/
def MassProducesAtAllLengths (numerator denominator : ℕ) : Prop :=
  0 < denominator ∧
    ∃ constant : ℕ, ∀ inputs : ℕ, 0 < inputs →
      MassProductionBound numerator denominator constant inputs

/-- Every fixed nonnegative rational exponent below one has an all-length bound. -/
def ExponentialMassProduction : Prop :=
  ∀ numerator denominator : ℕ, 0 < denominator → numerator < denominator →
    MassProducesAtAllLengths numerator denominator

/-- An all-length bound holds eventually. -/
theorem MassProducesAtAllLengths.eventually {numerator denominator : ℕ}
    (h : MassProducesAtAllLengths numerator denominator) :
    MassProducesAt numerator denominator := by
  obtain ⟨hden, constant, h⟩ := h
  exact ⟨hden, constant, 0, fun inputs positive _ => h inputs positive⟩

/-- Decreasing the allowed numerator preserves eventual mass production. -/
theorem MassProducesAt.mono_numerator {small large denominator : ℕ}
    (h : MassProducesAt large denominator) (hle : small ≤ large) :
    MassProducesAt small denominator := by
  obtain ⟨hden, constant, cutoff, h⟩ := h
  exact ⟨hden, constant, cutoff, fun inputs hp hc => (h inputs hp hc).mono_numerator hle⟩

/-- Decreasing the allowed numerator preserves all-length mass production. -/
theorem MassProducesAtAllLengths.mono_numerator {small large denominator : ℕ}
    (h : MassProducesAtAllLengths large denominator) (hle : small ≤ large) :
    MassProducesAtAllLengths small denominator := by
  obtain ⟨hden, constant, h⟩ := h
  exact ⟨hden, constant, fun inputs hp => (h inputs hp).mono_numerator hle⟩

end Cslib.Circuits.Boolean.MassProduction
