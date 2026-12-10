/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Formula.Split

/-!
# Spira's theorem: balancing formulas

**Spira's theorem** [Spira1971], [Jukna, Chapter 6][Jukna2012]: every De Morgan formula with
`L` leaves has an equivalent formula with at most `4 ⌈log₂ L⌉` AND and OR gates on every path
(`Boolean.exists_formula_depthWith_le_four_mul_clog`). Conversely a formula with at most `d` AND
and OR gates on every path has at most `2 ^ d` leaves
(`Boolean.leafSize_le_two_pow_depthWith_binaryCost`). So the formula depth of a function is at most
four times the logarithm of the leaf size of any formula for it
(`Boolean.formulaDepth_le_four_mul_clog`), and some formula for it has at most `2` to the formula
depth leaves (`Boolean.exists_computes_leafSize_le_two_pow_formulaDepth`).

The proof splits a formula `F` with `L ≥ 2` leaves at a subformula `G` with between `L / 3` and
`2 L / 3` leaves (`Formula.exists_split`). Then
`F ≡ (G ∧ F[G := 1]) ∨ (¬G ∧ F[G := 0])`, where each of the three formulas has at most `2 L / 3`
leaves and is balanced recursively, at the cost of two AND and OR gates per level. Two facts that
the monotone case (`Monotone.exists_formula_depthWith_le_four_mul_clog`) uses too are not special
to De Morgan formulas: the recursion (`Formula.split_induction`), over any basis of fan-in at most
two, and the end of it, where a formula with one leaf depends on one input
(`Formula.exists_dependsOn_eval_of_leafSize_eq_one`), over every basis.

## Main results

* `Cslib.Circuits.Boolean.exists_formula_depthWith_le_four_mul_clog`: Spira's theorem.
* `Cslib.Circuits.Boolean.leafSize_le_two_pow_depthWith_binaryCost`: the converse bound.
* `Cslib.Circuits.Boolean.formulaDepth_le_four_mul_clog`,
  `Cslib.Circuits.Boolean.exists_computes_leafSize_le_two_pow_formulaDepth`: formula depth and the
  logarithm of formula leaf size agree up to a factor of four.

## References

* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

@[expose] public section

namespace Cslib.Circuits

namespace Boolean

open Finset Formula

variable {n : ℕ}

/-- `G` followed by the one-bit function `g`, without adding AND or OR gates: a constant, `G`, or
its negation. -/
private def postcomp (G : Formula signature n) (g : Bool → Bool) : Formula signature n :=
  if g false = g true then const (g false) else if g true then G else G.not

private theorem eval_postcomp (G : Formula signature n) (g : Bool → Bool) (x : BitString n) :
    (postcomp G g).eval interpretation x = g (G.eval interpretation x) := by
  cases h₀ : g false <;> cases h₁ : g true <;> cases hG : G.eval interpretation x <;>
    simp [postcomp, h₀, h₁, hG]

private theorem depthWith_postcomp_le (G : Formula signature n) (g : Bool → Bool) :
    (postcomp G g).depthWith binaryCost ≤ G.depthWith binaryCost := by
  unfold postcomp
  split_ifs <;> simp

/-- A formula with at most one leaf has an equivalent formula without AND or OR gates. -/
private theorem exists_depthWith_eq_zero (F : Formula signature n) (hF : F.leafSize ≤ 1) :
    ∃ G : Formula signature n, (∀ x, G.eval interpretation x = F.eval interpretation x) ∧
      G.depthWith binaryCost = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hF with h₀ | h₁
  · exact ⟨const (F.eval interpretation fun _ => false),
      fun x => (eval_const _ _).trans (eval_eq_of_leafSize_eq_zero h₀ interpretation _ x), by simp⟩
  -- the formula is a one-bit function of the input at its leaf
  obtain ⟨i, hi⟩ := exists_dependsOn_eval_of_leafSize_eq_one h₁ interpretation
  refine ⟨postcomp (input i) fun v => F.eval interpretation fun _ => v, fun x => ?_,
    Nat.le_zero.1 (depthWith_postcomp_le _ _)⟩
  rw [eval_postcomp, eval_input]
  exact hi fun j hj => by rw [Set.mem_singleton_iff.1 hj]

/-- **Spira's theorem.** Every De Morgan formula with `L` leaves has an equivalent formula with at
most `4 ⌈log₂ L⌉` AND and OR gates on every path. -/
theorem exists_formula_depthWith_le_four_mul_clog (F : Formula signature n) :
    ∃ G : Formula signature n, (∀ x, G.eval interpretation x = F.eval interpretation x) ∧
      G.depthWith binaryCost ≤ 4 * Nat.clog 2 F.leafSize := by
  refine (split_induction (p := fun k F => ∃ G : Formula signature n,
      (∀ x, G.eval interpretation x = F.eval interpretation x) ∧ G.depthWith binaryCost ≤ 2 * k)
    Boolean.arity_le_two
    (fun _ F hF => (exists_depthWith_eq_zero F hF).imp fun _ ⟨hG, hd⟩ => ⟨hG, by omega⟩)
    (fun k G C ⟨G', hG', hGd⟩ hC => ?_) F).imp fun _ ⟨hG, hd⟩ => ⟨hG, by omega⟩
  obtain ⟨C₁, hC₁, hC₁d⟩ := hC (const true) (leafSize_const _)
  obtain ⟨C₀, hC₀, hC₀d⟩ := hC (const false) (leafSize_const _)
  refine ⟨(G'.and C₁).or (G'.not.and C₀), fun x => ?_, ?_⟩
  · simp only [circuit_simps, hG', hC₁, hC₀, eval_substLast]
    cases G.eval interpretation x <;> simp
  · simp only [depthWith_or, depthWith_and, depthWith_not, binaryCost_and, binaryCost_or,
      binaryCost_not]
    omega

/-- A De Morgan formula with at most `d` AND and OR gates on every path has at most `2 ^ d`
leaves. -/
theorem leafSize_le_two_pow_depthWith_binaryCost (F : Formula signature n) :
    F.leafSize ≤ 2 ^ F.depthWith binaryCost := by
  induction F with
  | input i => simp
  | gate op args ih =>
    have hle (j : Fin (signature.Arity op)) :
        (args j).leafSize ≤ 2 ^ (univ.sup fun j => (args j).depthWith binaryCost) :=
      (ih j).trans (Nat.pow_le_pow_right (by decide)
        (le_sup (f := fun j => (args j).depthWith binaryCost) (mem_univ j)))
    rw [leafSize_gate, depthWith_gate]
    cases op with
    | const c => simp
    | not => simpa using hle 0
    | and | or =>
      simp only [binaryCost_and, binaryCost_or]
      rw [Fin.sum_univ_two, pow_succ, mul_two]
      exact Nat.add_le_add (hle _) (hle _)

/-- The formula depth of a function is at most `4 ⌈log₂ L⌉` for every formula with `L` leaves
computing it. -/
theorem formulaDepth_le_four_mul_clog {f : BooleanFunction n} {F : Formula signature n}
    (hF : F.Computes interpretation f) : formulaDepth f ≤ 4 * Nat.clog 2 F.leafSize := by
  obtain ⟨G, hG, hd⟩ := exists_formula_depthWith_le_four_mul_clog F
  exact (formulaDepth_le fun x => (hG x).trans (hF x)).trans hd

/-- Conversely, some formula for a function has at most `2 ^ d` leaves, where `d` is its formula
depth. -/
theorem exists_computes_leafSize_le_two_pow_formulaDepth (f : BooleanFunction n) :
    ∃ F : Formula signature n, F.Computes interpretation f ∧ F.leafSize ≤ 2 ^ formulaDepth f := by
  obtain ⟨F, hF, hd⟩ := exists_computes_depthWith_eq_formulaDepth f
  exact ⟨F, hF, hd ▸ leafSize_le_two_pow_depthWith_binaryCost F⟩

end Boolean

end Cslib.Circuits
