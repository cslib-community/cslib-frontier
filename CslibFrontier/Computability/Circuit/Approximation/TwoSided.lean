/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Approximation
import CslibFrontier.Computability.Circuit.Simulation

/-!
# Two-sided approximation dichotomy

In Razborov's and Alon–Boppana's method of approximations [Razborov1985], [AlonBoppana1987],
[Jukna, Chapter 9][Jukna2012], a single approximate interpretation is paired with two one-sided
`Cslib.Circuits.Approximation.Scheme`s: a positive scheme on test inputs where the circuit outputs
`true` and a negative scheme on test inputs where it outputs `false`. If the circuit does not
exhaust the positive error budget, its approximate output is correct on at least one positive
sample (`Scheme.exists_mem_relation_of_cost_lt`). When every such approximate value also accepts a
large fraction of the negative samples, the circuit must instead exhaust the negative error budget
(`card_le_cost_or_le_mul_cost`, `card_le_mul_size_or_le_mul_size`).

## Main results

* `Cslib.Circuits.Approximation.Scheme.exists_mem_relation_of_cost_lt`: a circuit whose error cost
  is below `samples.card` is approximately correct on some sample.
* `Cslib.Circuits.Approximation.Scheme.card_filter_decode_eq_true_le_cost`: a circuit outputting
  `false` on `samples` has at most its negative error cost many samples decoding to `true`.
* `Cslib.Circuits.Approximation.card_le_cost_or_le_mul_cost`,
  `Cslib.Circuits.Approximation.card_le_mul_size_or_le_mul_size`: the two-sided separator
  dichotomy, in terms of `Program.cost` and in terms of `Circuit.size`.
* `Cslib.Circuits.Approximation.lt_of_le_mul_or_le_mul`: converts a two-sided linear budget
  dichotomy into a strict lower bound on size.

## References

* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 9][Jukna2012]
-/

public section

namespace Cslib.Circuits.Approximation

open Finset

variable {σ : Signature} {A : Type*} {n : ℕ}

/-- If a circuit computes `target` on `samples` and its total error cost is strictly smaller than
`samples.card`, then its approximate output is correct on at least one sample in `samples`. -/
theorem Scheme.exists_mem_relation_of_cost_lt {U Sample : Type*}
    {exact : Interpretation σ U} {approx : Interpretation σ A} {decode : A → Sample → U}
    {exactInput : Sample → Fin n → U} {approxInput : Fin n → A}
    (S : Scheme exact approx decode exactInput approxInput)
    (samples : Finset Sample) (C : Circuit σ n 1) {target : Sample → U}
    (hC : ∀ s ∈ samples, C.eval exact (exactInput s) 0 = target s)
    (hcost : C.program.cost S.errorCost < samples.card) :
    ∃ s ∈ samples, S.relation (target s) (decode (C.eval approx approxInput 0) s) := by
  classical
  have hF := (S.card_failures_le_cost samples C hC).trans_lt hcost
  obtain ⟨s, hs, hns⟩ := exists_mem_notMem_of_card_lt_card hF
  exact ⟨s, hs, not_not.1 fun h => hns (S.mem_failures.2 ⟨hs, h⟩)⟩

/-- For a Boolean scheme rejecting the pair `(false, true)`, a circuit outputting `false` on every
sample of `samples` has at most `C.program.cost S.errorCost` samples in `samples` on which its
approximate output decodes to `true`. -/
theorem Scheme.card_filter_decode_eq_true_le_cost {Sample : Type*}
    {exact : Interpretation σ Bool} {approx : Interpretation σ A} {decode : A → Sample → Bool}
    {exactInput : Sample → Fin n → Bool} {approxInput : Fin n → A}
    (S : Scheme exact approx decode exactInput approxInput)
    (hrel : ¬S.relation false true) (samples : Finset Sample) (C : Circuit σ n 1)
    (hC : ∀ s ∈ samples, C.eval exact (exactInput s) 0 = false) :
    (samples.filter fun s => decode (C.eval approx approxInput 0) s = true).card ≤
      C.program.cost S.errorCost := by
  classical
  refine (card_le_card fun s hs => ?_).trans
    (S.card_failures_le_cost samples C (target := fun _ => false) hC)
  obtain ⟨hs, htrue⟩ := mem_filter.1 hs
  exact S.mem_failures.2 ⟨hs, htrue ▸ hrel⟩

variable {Pos Neg : Type*} {exact : Interpretation σ Bool} {approx : Interpretation σ A}
  {decodePos : A → Pos → Bool} {posInput : Pos → Fin n → Bool}
  {decodeNeg : A → Neg → Bool} {negInput : Neg → Fin n → Bool} {approxInput : Fin n → A}

/-- **Two-sided approximation dichotomy (by program cost).** Given a positive and a negative
scheme sharing the same approximate interpretation and inputs, if every approximate value
accepting some sample in `pos` accepts enough samples in `neg` that `M ≤ m * #accepted`, then any
circuit outputting `true` on `pos` and `false` on `neg` exhausts either the positive or the
negative error cost. -/
theorem card_le_cost_or_le_mul_cost
    (Spos : Scheme exact approx decodePos posInput approxInput)
    (Sneg : Scheme exact approx decodeNeg negInput approxInput)
    (hrelPos : ∀ {b}, Spos.relation true b → b = true)
    (hrelNeg : ¬Sneg.relation false true)
    (pos : Finset Pos) (neg : Finset Neg) {m M : ℕ} {C : Circuit σ n 1}
    (hCpos : ∀ x ∈ pos, C.eval exact (posInput x) 0 = true)
    (hCneg : ∀ y ∈ neg, C.eval exact (negInput y) 0 = false)
    (hsep : ∀ a : A, (∃ x ∈ pos, decodePos a x = true) →
      M ≤ m * (neg.filter fun y => decodeNeg a y = true).card) :
    pos.card ≤ C.program.cost Spos.errorCost ∨
      M ≤ m * C.program.cost Sneg.errorCost := by
  refine or_iff_not_imp_left.2 fun hpos => ?_
  obtain ⟨x, hx, hrel⟩ := Spos.exists_mem_relation_of_cost_lt pos C hCpos (not_le.1 hpos)
  exact (hsep _ ⟨x, hx, hrelPos hrel⟩).trans
    (Nat.mul_le_mul_left m (Sneg.card_filter_decode_eq_true_le_cost hrelNeg neg C hCneg))

/-- **Two-sided approximation dichotomy (by circuit size).** Specializing
`card_le_cost_or_le_mul_cost` to uniform per-gate error caps `δpos` and `δneg`, every separating
circuit satisfies either `pos.card ≤ δpos * C.size` or `M ≤ m * δneg * C.size`. -/
theorem card_le_mul_size_or_le_mul_size
    (Spos : Scheme exact approx decodePos posInput approxInput)
    (Sneg : Scheme exact approx decodeNeg negInput approxInput)
    (hrelPos : ∀ {b}, Spos.relation true b → b = true)
    (hrelNeg : ¬Sneg.relation false true)
    {δpos δneg m M : ℕ}
    (hδpos : ∀ op, Spos.errorCost op ≤ δpos)
    (hδneg : ∀ op, Sneg.errorCost op ≤ δneg)
    (pos : Finset Pos) (neg : Finset Neg) {C : Circuit σ n 1}
    (hCpos : ∀ x ∈ pos, C.eval exact (posInput x) 0 = true)
    (hCneg : ∀ y ∈ neg, C.eval exact (negInput y) 0 = false)
    (hsep : ∀ a : A, (∃ x ∈ pos, decodePos a x = true) →
      M ≤ m * (neg.filter fun y => decodeNeg a y = true).card) :
    pos.card ≤ δpos * C.size ∨ M ≤ m * δneg * C.size :=
  (card_le_cost_or_le_mul_cost Spos Sneg hrelPos hrelNeg pos neg hCpos hCneg hsep).imp
    (fun h => h.trans (C.program.cost_le_mul hδpos))
    fun h => (h.trans (Nat.mul_le_mul_left m (C.program.cost_le_mul hδneg))).trans_eq
      (Nat.mul_assoc _ _ _).symm

/-- If `s` meets at least one of the two linear lower bounds `B₁ ≤ δ₁ * s` or `B₂ ≤ δ₂ * s`, then
`s` strictly exceeds every `t` staying strictly below both budgets. -/
theorem lt_of_le_mul_or_le_mul {B₁ B₂ δ₁ δ₂ t s : ℕ}
    (h : B₁ ≤ δ₁ * s ∨ B₂ ≤ δ₂ * s) (h₁ : δ₁ * t < B₁) (h₂ : δ₂ * t < B₂) : t < s := by
  by_contra! hs
  rcases h with h' | h'
  · exact (h'.trans (Nat.mul_le_mul_left _ hs)).not_gt h₁
  · exact (h'.trans (Nat.mul_le_mul_left _ hs)).not_gt h₂

end Cslib.Circuits.Approximation
