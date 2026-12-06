/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Combination
public import CslibFrontier.Logics.Propositional.Tseitin
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Logics.Propositional.Algebraic.CNF.Parity
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Tseitin formulas are easy for the Nullstellensatz in characteristic `2`

Over a ring of characteristic `2`, the clause polynomials of the Tseitin formula of a multigraph
with odd total charge add up to `1` (`Cslib.Logic.PL.CNF.sum_toBoolPolys_tseitinFormula`, via
`Cslib.Logic.PL.CNF.sum_toBoolPolys_parityOnEq` at each vertex and the handshake argument). So if
every vertex has at most `k` edges other than self-loops, the formula has a simultaneous
Nullstellensatz refutation of linear monomial size `≤ 2 ^ (2 * k) * |V|` and degree `≤ k`, with
every multiplier `1` and without the Boolean axioms
(`Cslib.Logic.PL.CNF.exists_ns_refutation_tseitinFormula_of_charP_two`). This yields both the
degree-`k` refutation (`Cslib.Logic.PL.CNF.ns_refutableInDegree_tseitinFormula_of_charP_two`) and
the linear-size refutation with Boolean axioms
(`Cslib.Logic.PL.CNF.ns_refutableInSize_tseitinFormula_of_charP_two`). No connectivity is needed.

This is the easy side of the gap between characteristics of
[Buss, Grigoriev, Impagliazzo and Pitassi][BussGrigorievImpagliazzoPitassi2001]. In characteristic
other than `2`, Tseitin formulas on a connected multigraph need refutations of degree at least
`e(G) / 2` (`Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree`), which is
linear in the number of vertices on expanders of constant degree. So the hypothesis `2 ≠ 0` of the
lower bound cannot be dropped.

## Main results

* `Cslib.Logic.PL.CNF.sum_toBoolPolys_tseitinFormula`: in characteristic `2`, the Boolean clause
  polynomials of an odd-charged Tseitin formula sum to `1`.
* `Cslib.Logic.PL.CNF.exists_ns_refutation_tseitinFormula_of_charP_two`: simultaneous linear-size
  (`≤ 2 ^ (2 * k) * |V|`) and degree-`k` Nullstellensatz refutation in characteristic `2` (without
  Boolean axioms).
* `Cslib.Logic.PL.CNF.ns_refutableInDegree_tseitinFormula_of_charP_two`: degree-`k` Nullstellensatz
  refutation in characteristic `2`.
* `Cslib.Logic.PL.CNF.ns_refutableInSize_tseitinFormula_of_charP_two`: linear-size Nullstellensatz
  refutation in characteristic `2` (with Boolean axioms).

## References

* [S. Buss, D. Grigoriev, R. Impagliazzo, T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*][BussGrigorievImpagliazzoPitassi2001]
-/

public section

namespace Cslib.Logic.PL.CNF

open Finset MvPolynomial Cslib.Logic.PL.Algebraic

variable {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {ends : E → Sym2 V} {χ : V → Bool} [CommRing R] [CharP R 2]

/-- In characteristic `2`, the Boolean clause polynomials of a Tseitin formula with odd total
charge sum to `1`. -/
theorem sum_toBoolPolys_tseitinFormula (h : parityOn univ χ = true) :
    ((tseitinFormula ends χ).toBoolPolys R).sum = 1 := by
  have hcharge : ∑ v, (if χ v then (1 : MvPolynomial E R) else 0) = 1 := by
    have hodd : #{v | χ v = true} % 2 = 1 := by simpa [parityOn] using h
    rw [sum_boole, CharP.cast_eq_mod (R := MvPolynomial E R) (p := 2) #{v | χ v = true},
      hodd, Nat.cast_one]
  have hhand : ∑ v, ∑ i ∈ Multigraph.incidence ends v, (X i : MvPolynomial E R) = 0 := by
    rw [sum_comm' (t' := univ) (s' := fun e => if (ends e).IsDiag then ∅ else (ends e).toFinset)]
    · refine sum_eq_zero fun e _ => ?_
      by_cases he : (ends e).IsDiag
      · simp [he]
      · simp only [he, ↓reduceIte, sum_const, Sym2.card_toFinset_of_not_isDiag _ he,
          CharTwo.two_nsmul]
    · intro v e
      by_cases he : (ends e).IsDiag <;> simp [he, Sym2.mem_toFinset]
  rw [CNF.toBoolPolys, tseitinFormula, List.map_flatMap, List.flatMap, List.sum_flatten,
    List.map_map, sum_map_toList]
  change ∑ v : V, ((parityOnEq (Multigraph.incidence ends v) (χ v)).toBoolPolys R).sum = 1
  rw [sum_congr rfl fun v _ => sum_toBoolPolys_parityOnEq (R := R)
    (Multigraph.incidence ends v) (χ v), sum_add_distrib, hcharge, hhand, add_zero]

/-- In characteristic `2`, a Tseitin formula with odd total charge whose vertices have at most `k`
edges other than self-loops has a simultaneous Nullstellensatz refutation of linear monomial size
`≤ 2 ^ (2 * k) * |V|` and degree `≤ k`, with every multiplier `1` and without Boolean axioms. -/
theorem exists_ns_refutation_tseitinFormula_of_charP_two {k : ℕ}
    (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k) (h : parityOn univ χ = true) :
    ∃ P, NS.IsProof ((tseitinFormula ends χ).toBoolPolys R) P 1 ∧
      NS.size ((tseitinFormula ends χ).toBoolPolys R) P ≤ 2 ^ (2 * k) * Fintype.card V ∧
      NS.degree ((tseitinFormula ends χ).toBoolPolys R) P ≤ k := by
  let F := (tseitinFormula ends χ).toBoolPolys R
  refine ⟨fun _ => 1, ?_, ?_, NS.degree_le_iff.2 fun i _ => ?_⟩
  · change ∑ i : Fin F.length, F.get i * 1 = 1
    simp only [mul_one, ← Fin.sum_ofFn, List.ofFn_get]
    exact sum_toBoolPolys_tseitinFormula (R := R) h
  · have h1 : (1 : MvPolynomial E R).support.card ≤ 1 := by
      rw [← C_1, C_apply]
      exact card_support_monomial_le_one _ _
    have hterm (i : Fin F.length) :
        (F.get i).support.card * (1 : MvPolynomial E R).support.card ≤ 2 ^ k := by
      obtain ⟨c, hc, heq⟩ := List.mem_map.1 (List.get_mem F i)
      rw [← heq]
      exact (Nat.mul_le_mul_left _ h1).trans <| (mul_one _).le.trans <|
        (Clause.card_support_toBoolPoly_le c).trans
          (Nat.pow_le_pow_right two_pos (length_le_of_mem_tseitinFormula hk hc))
    have hlen : F.length ≤ Fintype.card V * 2 ^ k := by
      simpa [F, CNF.toBoolPolys] using length_tseitinFormula_le (χ := χ) hk
    calc NS.size F (fun _ => 1)
        ≤ ∑ _ : Fin F.length, 2 ^ k := Finset.sum_le_sum fun i _ => hterm i
      _ = F.length * 2 ^ k := by simp
      _ ≤ (Fintype.card V * 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right _ hlen
      _ = 2 ^ (2 * k) * Fintype.card V := by
          rw [two_mul, pow_add]
          ring
  · obtain ⟨c, hc, heq⟩ := List.mem_map.1 (List.get_mem F i)
    rw [← heq, totalDegree_one, add_zero]
    exact (Clause.totalDegree_toBoolPoly_le c).trans (length_le_of_mem_tseitinFormula hk hc)

/-- In characteristic `2`, **a Tseitin formula with odd total charge whose vertices have at most
`k` edges other than self-loops has a Nullstellensatz refutation of degree `k`**: its clause
polynomials add up to `1`. The Boolean axioms are not needed, and neither is connectivity. -/
theorem ns_refutableInDegree_tseitinFormula_of_charP_two {k : ℕ}
    (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k) (h : parityOn univ χ = true) :
    NS.RefutableInDegree ((tseitinFormula ends χ).toBoolPolys R) k := by
  obtain ⟨P, hP, -, hdeg⟩ := exists_ns_refutation_tseitinFormula_of_charP_two (R := R) hk h
  exact ⟨P, hP, hdeg⟩

/-- In characteristic `2`, a Tseitin formula with odd total charge whose vertices have at most `k`
edges other than self-loops has a Nullstellensatz refutation of linear monomial size
`≤ 2 ^ (2 * k) * |V|` (with Boolean axioms). -/
theorem ns_refutableInSize_tseitinFormula_of_charP_two {k : ℕ}
    (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k) (h : parityOn univ χ = true) :
    NS.RefutableInSize ((tseitinFormula ends χ).toBoolPolys R ++ boolAxioms E R)
      (2 ^ (2 * k) * Fintype.card V) := by
  obtain ⟨P, hP, hs, -⟩ := exists_ns_refutation_tseitinFormula_of_charP_two (R := R) hk h
  exact NS.RefutableInSize.mono ⟨P, hP, hs⟩ (List.subset_append_left _ _) le_rfl

end Cslib.Logic.PL.CNF
