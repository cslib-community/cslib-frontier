/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.Formula
import CslibFrontier.Computability.Circuit.Boolean.Spira

/-!
# Balancing monotone formulas

Balancing by the method of Spira [Spira1971], for monotone formulas [Wegener1983]: every monotone
formula with `L` leaves has an equivalent monotone formula with at most `4 ⌈log₂ L⌉` AND and OR
gates on every path (`Cslib.Circuits.Monotone.exists_formula_depthWith_le_four_mul_clog`). So the
monotone formula depth of a function is at most four times `⌈log₂ L⌉` for every monotone formula
with `L` leaves computing it (`Cslib.Circuits.Monotone.eformulaDepth_le_four_mul_clog`), and lower
bounds on monotone formula depth give lower bounds on monotone formula size.

The recursion is that of the De Morgan case (`Cslib.Circuits.Formula.split_induction`): split `F`
at a subformula `G` with between a third and two thirds of the leaves and balance the pieces. The
pieces are recombined without negation, as `F ≡ F[G := 0] ∨ (G ∧ F[G := 1])`, which holds since
monotonicity puts `F[G := 0]` below `F[G := 1]`.

## Main results

* `Cslib.Circuits.Monotone.exists_formula_depthWith_le_four_mul_clog`: balancing monotone formulas.
* `Cslib.Circuits.Monotone.eformulaDepth_le_four_mul_clog`: monotone formula depth is at most
  four times the logarithm of monotone formula leaf size.

## References

* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [I. Wegener, *Relating monotone formula size and monotone depth of Boolean
  functions*][Wegener1983]
-/

public section

namespace Cslib.Circuits.Monotone

variable {n : ℕ}

/-- A monotone formula with at most one leaf has an equivalent monotone formula without AND or OR
gates: a constant or an input. -/
private theorem exists_depthWith_eq_zero (F : Formula signature n) (hF : F.leafSize ≤ 1) :
    ∃ G : Formula signature n, (∀ x, G.eval interpretation x = F.eval interpretation x) ∧
      G.depthWith binaryCost = 0 := by
  have hlow (x : BitString n) : F.eval interpretation (fun _ => false) ≤ F.eval interpretation x :=
    monotone_eval F fun _ => Bool.false_le _
  have hhigh (x : BitString n) : F.eval interpretation x ≤ F.eval interpretation fun _ => true :=
    monotone_eval F fun _ => Bool.le_true _
  by_cases h : F.eval interpretation (fun _ => false) = F.eval interpretation fun _ => true
  · exact ⟨const (F.eval interpretation fun _ => false),
      fun x => (eval_const _ _).trans (le_antisymm (hlow x) ((hhigh x).trans_eq h.symm)), by simp⟩
  -- otherwise `F` is not constant, so it has a leaf, and it is the input there
  have h₁ : F.leafSize = 1 := le_antisymm hF <| Nat.one_le_iff_ne_zero.2 fun h₀ =>
    h (Formula.eval_eq_of_leafSize_eq_zero h₀ _ _ _)
  obtain ⟨i, hi⟩ := Formula.exists_dependsOn_eval_of_leafSize_eq_one h₁ interpretation
  have hends : F.eval interpretation (fun _ => false) = false ∧
      F.eval interpretation (fun _ => true) = true := by
    have hle := hlow fun _ => true
    revert h hle
    cases F.eval interpretation (fun _ => false) <;>
      cases F.eval interpretation (fun _ => true) <;> decide
  refine ⟨.input i, fun x => ?_, rfl⟩
  have hx : F.eval interpretation (fun _ => x i) = F.eval interpretation x :=
    hi fun j hj => by rw [Set.mem_singleton_iff.1 hj]
  rw [Formula.eval_input, ← hx]
  cases x i
  exacts [hends.1.symm, hends.2.symm]

/-- **Balancing monotone formulas** [Wegener1983], by the method of Spira [Spira1971]: every
monotone formula with `L` leaves has an equivalent monotone formula with at most `4 ⌈log₂ L⌉` AND
and OR gates on every path. -/
theorem exists_formula_depthWith_le_four_mul_clog (F : Formula signature n) :
    ∃ G : Formula signature n, (∀ x, G.eval interpretation x = F.eval interpretation x) ∧
      G.depthWith binaryCost ≤ 4 * Nat.clog 2 F.leafSize := by
  refine (Formula.split_induction (p := fun k F => ∃ G : Formula signature n,
      (∀ x, G.eval interpretation x = F.eval interpretation x) ∧ G.depthWith binaryCost ≤ 2 * k)
    (fun op => by rcases op with (_ | _) | _ | _ <;> decide)
    (fun _ F hF => (exists_depthWith_eq_zero F hF).imp fun _ ⟨hG, hd⟩ => ⟨hG, by omega⟩)
    (fun k G C ⟨G', hG', hGd⟩ hC => ?_) F).imp fun _ ⟨hG, hd⟩ => ⟨hG, by omega⟩
  obtain ⟨C₁, hC₁, hC₁d⟩ := hC (const true) rfl
  obtain ⟨C₀, hC₀, hC₀d⟩ := hC (const false) rfl
  refine ⟨or C₀ (and G' C₁), fun x => ?_, ?_⟩
  · have hle : C.eval interpretation (Fin.snoc x false) ≤ C.eval interpretation (Fin.snoc x true) :=
      monotone_eval C fun i => by induction i using Fin.lastCases <;> simp
    simp only [eval_or, eval_and, hG', hC₁, hC₀, Formula.eval_substLast, eval_const]
    revert hle
    cases G.eval interpretation x <;> cases C.eval interpretation (Fin.snoc x false) <;>
      cases C.eval interpretation (Fin.snoc x true) <;> decide
  · simp only [depthWith_or, depthWith_and, binaryCost_or, binaryCost_and]
    omega

/-- The monotone formula depth of a function is at most `4 ⌈log₂ L⌉` for every monotone formula
with `L` leaves computing it. -/
theorem eformulaDepth_le_four_mul_clog {f : BooleanFunction n} {F : Formula signature n}
    (hF : F.Computes interpretation f) : eformulaDepth f ≤ 4 * Nat.clog 2 F.leafSize := by
  obtain ⟨G, hG, hd⟩ := exists_formula_depthWith_le_four_mul_clog F
  exact (Formula.minDepthWith_le fun x => (hG x).trans (hF x)).trans (by exact_mod_cast hd)

end Cslib.Circuits.Monotone
