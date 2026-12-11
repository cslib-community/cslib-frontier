/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearSize
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.TableauReduction
import Mathlib.Tactic.Linarith

/-!
# `E ^ NP` does not have linear-size circuits

**Corollary C.1** of [OpenAI2026ETH] (Appendix C.1, p. 51): `E ^ NP ⊄ SIZE (O (n))`. The manuscript
derives it from Williams's theorem that, if the Exponential Time Hypothesis is false, then `E ^ NP`
does not have linear-size circuits ([Williams2010], Theorem 6.1, printed pp. 20–21), applied to the
subexponential-time `k`-SAT algorithm that its Theorem 1.1 supplies. Here the proof uses
`CountingNativeEndpoint.decidableInSubexpTime_KSAT`, through
`CircuitCounting.decidableInSubexpTime_CircuitSAT_size`. That library theorem is proved without
hypotheses, from the interpolation-scale counting bound of Sections 3–6 and Appendices A–B of
[OpenAI2026ETH], a manuscript that has not been peer reviewed; the present statement has no
hypotheses either.

## Statement

`SIZE (fun n => C * n + C)` is the set of languages whose length-`n` slices have fan-in-2 De Morgan
circuits (constants, NOT, AND, OR) with at most `C * n + C` gates. The manuscript's `SIZE (O (n))`
allows any constant, and bounded fan-in gates, which is the same class up to the constant.
The statement is `exists_mem_ENP_forall_not_mem_SIZE_linear`: **one** language, chosen before `C`.
The order of quantifiers is the content: for each `C` separately, a finite language with one hard
slice (by counting) is in `P ⊆ E ⊆ E ^ NP` and already lies outside `SIZE (C * n + C)`.
`exists_mem_ENP_forall_exists_hard_length` states what the result means: for every `C`, the lengths
`n` at which the language needs more than `C * n + C` gates are unbounded.

## Differences from the source

* Williams sketches the theorem for a single-tape machine and a tableau of size `O (2 ^ (3 n))`.
  Here the multi-tape tableau of the library (`Tableau.succinctCNF`) is decoded directly by a
  linear-size circuit (see `AlgorithmsToLowerBounds.TableauReduction`).
* Its clause addresses have linearly many bits. This suffices because the satisfiability algorithm
  is available with saving `2 ^ (δ * size)` for every `δ > 0` (the ETH-false form), so `δ` is chosen
  after the circuit-size constant.
* The stronger Corollary 1.4 is proved separately in `AlgorithmsToLowerBounds.Quantitative`,
  using the fixed-density counting bound of Appendix D.

## Main results

* `Cslib.Complexity.exists_mem_ENP_forall_not_mem_SIZE_linear`: `E ^ NP ⊄ SIZE (O (n))`.
* `Cslib.Complexity.exists_mem_ENP_forall_exists_hard_length`: the same language has, for every `C`,
  arbitrarily long lengths whose slices need more than `C * n + C` gates.

## References

* [OpenAI2026ETH], Appendix C.1, Corollary C.1.
* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010],
  author's May 4, 2010 version, Theorem 6.1 (printed pp. 20–21).
-/

public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean AlgorithmsToLowerBounds

/-- **Corollary C.1: `E ^ NP ⊄ SIZE (O (n))`.** There is a language `L` in `E ^ NP` such that for
every constant `C`, `L` is not in `SIZE (C * n + C)`: it has no family of fan-in-2 De Morgan
circuits with at most `C * n + C` gates at every input length `n`. The language is fixed first and
`C` afterwards (it is the witness language of the tableau reduction of a language outside
`NTIME (2 ^ n / (n + 1) ^ k)`).

The proof uses `CountingNativeEndpoint.decidableInSubexpTime_KSAT`, proved without hypotheses in
the library from the interpolation-scale counting bound of Sections 3–6 and Appendices A–B of
[OpenAI2026ETH], whose manuscript has not been peer reviewed. -/
theorem exists_mem_ENP_forall_not_mem_SIZE_linear :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * n + C) :=
  exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction fun _ hH => nonempty_linearReduction hH

/-- If a language is outside `SIZE (C * n + C)` for every `C`, then for every `C` and `N` some
length `n ≥ N` has a slice of circuit complexity above `C * n + C`. (Each length has a finite
complexity, so finitely many exceptional lengths are absorbed into the constant.) -/
private theorem exists_hard_length_of_forall_not_mem_SIZE {L : Language Bool}
    (h : ∀ C : ℕ, L ∉ SIZE (fun n => C * n + C)) (C N : ℕ) :
    ∃ n, N ≤ n ∧ C * n + C < complexity interpretation (single (L.slice n)) := by
  by_contra hno
  push Not at hno
  obtain ⟨B, hB⟩ : ∃ B, B = (Finset.range N).sup
      (fun n => complexity interpretation (single (L.slice n))) := ⟨_, rfl⟩
  refine h (C + B) fun n => ?_
  by_cases hn : N ≤ n
  · calc complexity interpretation (single (L.slice n)) ≤ C * n + C := hno n hn
      _ ≤ (C + B) * n + (C + B) := by nlinarith [Nat.zero_le (B * n), Nat.zero_le B]
  · have hle : complexity interpretation (single (L.slice n)) ≤ B := by
      rw [hB]
      exact Finset.le_sup (f := fun n => complexity interpretation (single (L.slice n)))
        (Finset.mem_range.2 (not_le.1 hn))
    calc complexity interpretation (single (L.slice n)) ≤ B := hle
      _ ≤ (C + B) * n + (C + B) := by nlinarith [Nat.zero_le (C * n), Nat.zero_le (B * n)]

/-- **The result with its meaning visible.** There is a language `L` in `E ^ NP` such that for every
`C` and `N` some length `n ≥ N` has a slice `L.slice n` whose circuit complexity (least number of
fan-in-2 De Morgan gates) exceeds `C * n + C`. -/
theorem exists_mem_ENP_forall_exists_hard_length :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C N : ℕ, ∃ n, N ≤ n ∧ C * n + C < complexity interpretation (single (L.slice n)) := by
  obtain ⟨L, hL, h⟩ := exists_mem_ENP_forall_not_mem_SIZE_linear
  exact ⟨L, hL, exists_hard_length_of_forall_not_mem_SIZE h⟩

end Cslib.Complexity
