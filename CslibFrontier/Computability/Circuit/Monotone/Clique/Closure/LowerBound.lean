/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.Negative
public import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.Positive
import CslibFrontier.Computability.Circuit.Approximation.TwoSided

/-!
# The Alon–Boppana lower bound for monotone clique separators

Evaluate a monotone circuit separating the graphs with a `k`-clique from the `g`-colourable graphs,
for `g < k`, in the closed approximators of width `l` closed under `r`-fold implication
(`Cslib.Circuits.Monotone.ClosedApproximator.interpretation`). The circuit accepts the complete
graphs on `k`-sets, so unless it exhausts the positive budget
(`Cslib.Circuits.Monotone.Closure.Positive.scheme`) the approximator at its output accepts one of
them and is nonempty. If `2 l ^ 2 ≤ g`, a nonempty approximator accepts at least half of the
colourings with `g` colours, on which the circuit says `false`, so the circuit exhausts the
negative budget (`Cslib.Circuits.Monotone.Closure.Negative.scheme`)
(`Cslib.Circuits.Monotone.Closure.choose_le_or_pow_le_mul_size`).

This is the argument of [Alon and Boppana, Lemma 3.10 and Theorem 3.11][AlonBoppana1987], whose
proof reads the circuit only on cliques and on complete multipartite graphs; their `s₂` and
`s₁ - 1` are our `k` and `g`. The output step applies the shared two-sided dichotomy
(`Cslib.Circuits.Approximation.card_le_mul_size_or_le_mul_size`) rather than their case split on
whether the output approximator accepts every graph, and the closure is charged per step with the
crude step bound; both change only constants. The bounds are explicit
(`Cslib.Circuits.Monotone.Closure.lt_size_of_separates`).

## Main results

* `Cslib.Circuits.Monotone.Closure.choose_le_or_pow_le_mul_size`: the dichotomy, for separating
  circuits.
* `Cslib.Circuits.Monotone.Closure.lt_size_of_separates`: the lower bound with explicit budgets.

## References

* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*, Theorem 7.2][Krajicek1997]
-/

public section

open Cslib.BitString.Graph

namespace Cslib.Circuits.Monotone.Closure

open Cslib.Circuits.Clique Finset

variable {n k r l : ℕ}

private theorem Positive.errorCost_le (op : Op) :
    Positive.errorCost n k r l op ≤ Positive.errorCap n k r l := by
  cases op <;> simp [Positive.errorCost]

/-- **The Alon–Boppana dichotomy.** A monotone circuit separating the graphs with a `k`-clique from
the `g`-colourable graphs on `n` vertices, for `g < k`, exhausts the positive or the negative error
budget of the closed approximators of width `l ≥ 2` with `2 l ^ 2 ≤ g`. -/
theorem choose_le_or_pow_le_mul_size [Fact (2 ≤ r)] {g : ℕ} (hl : 2 ≤ l) (hg : 2 * l ^ 2 ≤ g)
    (hgk : g < k) {C : Circuit signature (edgeCount n) 1}
    (hC : Separates k g fun x => C.eval interpretation x 0) :
    n.choose k ≤ Positive.errorCap n k r l * C.size ∨
      g ^ n ≤ 2 * Negative.errorCap n g r l * C.size := by
  have hlk : l ≤ k := by
    have := Nat.le_self_pow two_ne_zero l
    omega
  have hcard : (univ : Finset (CliqueSet n k)).card = n.choose k := by
    rw [card_univ, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Approximation.card_le_mul_size_or_le_mul_size
    (Positive.scheme (n := n) (k := k) (r := r) hl hlk)
    (Negative.scheme (n := n) (g := g) (r := r) hl)
    Bool.eq_true_of_true_le (fun h => Bool.false_ne_true (h rfl))
    Positive.errorCost_le (fun _ => le_rfl) univ univ
    (fun c _ => hC.ofFinset_eq_true (mem_powersetCard.1 c.property).2)
    (fun c _ => hC.ofColoring_eq_false c)
    fun a ⟨c, _, hc⟩ => ?_
  have hn : 0 < n := by
    have := c.val.card_le_univ
    rw [(mem_powersetCard.1 c.property).2, Fintype.card_fin] at this
    omega
  obtain ⟨s, hs, -⟩ := ClosedApproximator.decode_eq_true.1 hc
  refine (Monotone.Negative.half_le_card_acceptedColorings (r := g) hn hg
    (fun t ht => mem_smallSets.1 (a.subset_ambient ht)) ⟨s, hs⟩).trans
    (Nat.mul_le_mul_left 2 (card_le_card fun y hy => ?_))
  exact mem_filter.2 ⟨mem_univ _, ClosedApproximator.decode_eq_true.2 (mem_filter.1 hy).2⟩

/-- **The Alon–Boppana lower bound for separating circuits, with explicit budgets.** Every monotone
circuit separating the graphs with a `k`-clique from the `g`-colourable graphs on `n` vertices, for
`g < k`, has more than `s` gates, for every `s` below both error budgets of the closed
approximators with `r ≥ 2` implying sets and width `l ≥ 2`, if `2 l ^ 2 ≤ g`. -/
theorem lt_size_of_separates {g : ℕ} (hr : 2 ≤ r) (hl : 2 ≤ l) (hg : 2 * l ^ 2 ≤ g)
    (hgk : g < k) {s : ℕ} (hpos : Positive.errorCap n k r l * s < n.choose k)
    (hneg : 2 * Negative.errorCap n g r l * s < g ^ n)
    {C : Circuit signature (edgeCount n) 1}
    (hC : Separates k g fun x => C.eval interpretation x 0) :
    s < C.size :=
  have : Fact (2 ≤ r) := ⟨hr⟩
  Approximation.lt_of_le_mul_or_le_mul (choose_le_or_pow_le_mul_size (r := r) hl hg hgk hC)
    hpos hneg

end Cslib.Circuits.Monotone.Closure
