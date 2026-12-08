/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Monotone.Formula
import CslibFrontier.Computability.Circuit.Formula.Split
import CslibFrontier.Computability.Circuit.Unfolding
import Mathlib.Data.Nat.Log

/-!
# Balancing monotone formulas

Balancing by the method of Spira [Spira1971], for monotone formulas [Wegener1983]: every monotone
formula with `L` leaves has an equivalent monotone formula with at most `4 ⌈log₂ L⌉` AND and OR
gates on every path (`Cslib.Circuits.Monotone.exists_formula_depthWith_le_four_mul_clog`). So the
monotone formula depth of a function is at most four times `⌈log₂ L⌉` for every monotone formula
with `L` leaves computing it (`Cslib.Circuits.Monotone.eformulaDepth_le_four_mul_clog`), and lower
bounds on monotone formula depth give lower bounds on monotone formula size.

The recursion is that of the De Morgan case (`Cslib.Circuits.Formula.split_induction`): while `F`
has at least two leaves, split it at a subformula `G` with between a third and two thirds of them
and balance the pieces. The pieces are recombined without negation, as
`F ≡ F[G := 0] ∨ (G ∧ F[G := 1])`, which holds since monotonicity puts `F[G := 0]` below
`F[G := 1]`.

## Main results

* `Cslib.Circuits.Monotone.exists_formula_depthWith_le_four_mul_clog`: balancing monotone formulas.
* `Cslib.Circuits.Monotone.eformulaDepth_le_four_mul_clog`: monotone formula depth is at most
  four times the logarithm of monotone formula leaf size.
* `Cslib.Circuits.Monotone.eformulaDepth_le_circuit_depthWith`,
  `Cslib.Circuits.Monotone.eformulaDepth_le_circuit_depth`: circuit unfolding bounds on monotone
  formula depth.
* `Cslib.Circuits.Monotone.two_pow_lt_leafSize_of_eformulaDepth`: exponential monotone formula
  leaf-size lift from linear `eformulaDepth` lower bounds.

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
    arity_le_two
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

/-- Unfolding a monotone circuit `C` gives a monotone formula of at most `C.depthWith binaryCost`
levels. -/
theorem eformulaDepth_le_circuit_depthWith {f : BooleanFunction n}
    (C : Circuit signature n 1) (hC : C.Computes interpretation (single f)) :
    eformulaDepth f ≤ (C.depthWith binaryCost : ℕ∞) :=
  (Formula.minDepthWith_le (hC.toFormula 0)).trans
    (by exact_mod_cast C.depthWith_toFormula_le 0 binaryCost)

/-- Unfolding a monotone circuit `C` gives a monotone formula of at most `C.depth` levels. -/
theorem eformulaDepth_le_circuit_depth {f : BooleanFunction n}
    (C : Circuit signature n 1) (hC : C.Computes interpretation (single f)) :
    eformulaDepth f ≤ (C.depth : ℕ∞) := by
  refine (eformulaDepth_le_circuit_depthWith C hC).trans ?_
  have hcost : ∀ op : Op, binaryCost op ≤ 1 := fun op => by cases op <;> simp [binaryCost]
  exact_mod_cast Circuit.depthWith_le_depth hcost C

/-- Turning a linear monotone depth bound `(m : ℕ∞) ≤ a * eformulaDepth f + b` (with `b < m`) into
an exponential monotone formula leaf-size lower bound via monotone Spira balancing [Spira1971],
[Wegener1983] (`eformulaDepth_le_four_mul_clog`). -/
theorem two_pow_lt_leafSize_of_eformulaDepth {N m a b : ℕ} {f : BooleanFunction N}
    (hdepth : (m : ℕ∞) ≤ a * eformulaDepth f + b) (hm : b < m)
    {F : Formula signature N} (hF : F.Computes interpretation f) :
    2 ^ ((m - b - 1) / (4 * a)) < F.leafSize := by
  have h1 : (m : ℕ∞) ≤ a * ((4 * Nat.clog 2 F.leafSize : ℕ) : ℕ∞) + b :=
    hdepth.trans (add_le_add (mul_le_mul_right (eformulaDepth_le_four_mul_clog hF) a) le_rfl)
  have hnat : m ≤ a * (4 * Nat.clog 2 F.leafSize) + b := by
    exact_mod_cast h1
  set t := (m - b - 1) / (4 * a)
  have hmul : 4 * a * t ≤ m - b - 1 := Nat.mul_div_le (m - b - 1) (4 * a)
  have ht : t < Nat.clog 2 F.leafSize := by
    by_contra hge
    have hle : Nat.clog 2 F.leafSize ≤ t := Nat.not_lt.mp hge
    have h4 : 4 * a * Nat.clog 2 F.leafSize ≤ 4 * a * t := Nat.mul_le_mul_left (4 * a) hle
    have hrew : a * (4 * Nat.clog 2 F.leafSize) = 4 * a * Nat.clog 2 F.leafSize := by
      rw [← mul_assoc, mul_comm a 4]
    omega
  by_contra hle
  have hc : Nat.clog 2 F.leafSize ≤ t :=
    (Nat.clog_mono_right 2 (Nat.not_lt.mp hle)).trans_eq (Nat.clog_pow 2 t (by decide))
  omega

end Cslib.Circuits.Monotone
