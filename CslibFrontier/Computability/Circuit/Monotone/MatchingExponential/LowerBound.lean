/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Explicit
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.BlowUp
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Monotone circuits for perfect matching need exponential size

1. The walks of length seventeen make every torus an expander (`expands_walk`).
2. When the nodes of an expander are replaced by blocks of a suitable constant size, the resulting
   graph is exponentially hard (`blowUp_hard`). This is the heart of the argument.
3. These graphs have one finite description (`exists_blueprint`). It gives bipartite graphs of
   degree at most three on any number of vertices, which are still hard
   (`Blueprint.hardToSeparate_graph`).

The note also shows that these graphs are computable in logarithmic space, through Reingold's
theorem. That part is not ported: the theorems below assert the existence of the graphs only.

## Main results

* `exists_hard_graph`: bipartite graphs `Γ n` of degree at most three such that every monotone
  circuit that accepts the perfect matchings of `Γ n` and rejects its subgraphs with a surplus has
  size `2 ^ Ω(n)`.
* `degreeThree_lower_bound`: in particular, deciding perfect matching on the subgraphs of `Γ n`
  needs monotone circuits of size `2 ^ Ω(n)`.
* `matching_lower_bound`: deciding whether a bipartite graph with `n` vertices on each side has a
  perfect matching needs monotone circuits of size `2 ^ Ω(n)`.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching],
  Theorem 1.1 and Theorem 4.1(a)
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

theorem NeedsExponentialSize.mono {ι : ℕ → Type} {Task Task' : ∀ n, MonotoneCircuit (ι n) → Prop}
    (h : NeedsExponentialSize Task) (imp : ∀ n C, Task' n C → Task n C) :
    NeedsExponentialSize Task' :=
  let ⟨c, hc, n₀, bound⟩ := h
  ⟨c, hc, n₀, fun n hn C hC => bound n hn C (imp n C hC)⟩

/-- The torus has `Ω(n)` points, so a bound that is exponential in its number of points is
`2 ^ Ω(n)`. -/
theorem Blueprint.needsExponentialSize (B : Blueprint) {m₀ : ℕ}
    (hard : ∀ q [NeZero q], m₀ ≤ q ^ 2 →
      HardToSeparate (unionOfPerms (B.perms q)) (2 ^ (2 * q ^ 2))) :
    NeedsExponentialSize fun n C => C.Separates (B.graph n) := by
  have pos : (0 : ℝ) < 2 * B.kinds := by have := B.kinds_pos; positivity
  refine ⟨(2 * B.kinds : ℝ)⁻¹, inv_pos.2 pos, B.kinds + 4 * B.kinds * m₀,
    fun n hn C separates => ?_⟩
  have linear := (B.side_spec (n := n) (by omega)).2
  have large : m₀ ≤ B.side n ^ 2 :=
    Nat.le_of_mul_le_mul_left (c := 4 * B.kinds) (by omega) (by have := B.kinds_pos; omega)
  have size := B.hardToSeparate_graph (by omega) (hard _ large) C separates
  calc (2 : ℝ) ^ ((2 * B.kinds : ℝ)⁻¹ * n) ≤ 2 ^ ((2 * B.side n ^ 2 : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ((inv_mul_le_iff₀ pos).2 ?_)
        exact_mod_cast linear.trans_eq (by ring)
    _ ≤ C.size := by rw [Real.rpow_natCast]; exact_mod_cast size.le

/-- **Theorem 4.1(a), with degree three.** Some bipartite graphs of degree at most three are
exponentially hard to separate. -/
theorem exists_hard_graph :
    ∃ Γ : ∀ n, BipartiteGraph (Fin n),
      (∀ n, DegreeAtMost (Γ n) 3) ∧ NeedsExponentialSize fun n C => C.Separates (Γ n) := by
  -- The size `t` of the blocks is chosen first, and does not depend on the torus.
  obtain ⟨t, pos, m₀, hard⟩ := blowUp_hard (Fin 17 → Generator)
  have : NeZero t := ⟨pos.ne'⟩
  obtain ⟨B, contains⟩ :=
    exists_blueprint (fun word : Fin 17 → Generator => (List.ofFn word).reverse) (Fin t)
  refine ⟨B.graph, B.degreeAtMost_graph, B.needsExponentialSize (m₀ := m₀) fun q _ => ?_⟩
  rw [show q ^ 2 = Fintype.card (Torus q) by simp [sq]]
  exact fun large => contains q _ (hard (Torus q) _ (expands_walk q) large)

/-- **Theorem 1.1, second half.** Deciding perfect matching on the subgraphs of some bipartite
graphs of degree at most three needs monotone circuits of size `2 ^ Ω(n)`. -/
theorem degreeThree_lower_bound :
    ∃ Γ : ∀ n, BipartiteGraph (Fin n), (∀ n, DegreeAtMost (Γ n) 3) ∧
      NeedsExponentialSize fun n C => C.DecidesWithin (Γ n) HasPerfectMatching :=
  let ⟨Γ, degree, hard⟩ := exists_hard_graph
  ⟨Γ, degree, hard.mono fun _ _ decides => decides.separates⟩

/-- **Theorem 1.1, first half.** Every monotone circuit that decides whether a bipartite graph with
`n` vertices on each side has a perfect matching has size `2 ^ Ω(n)`. -/
theorem matching_lower_bound :
    NeedsExponentialSize fun n (C : MonotoneCircuit (Fin n × Fin n)) =>
      C.Decides HasPerfectMatching :=
  let ⟨_, _, hard⟩ := degreeThree_lower_bound
  hard.mono fun _ _ decides X _ => decides X

end MonotoneMatching

end Cslib.CryptoNotes
