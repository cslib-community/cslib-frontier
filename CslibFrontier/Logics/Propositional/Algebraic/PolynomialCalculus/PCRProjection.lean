/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Tseitin
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRTranslation

/-!
# Degree-preserving projection from PCR to PC and linear PCR Tseitin degree lower bounds

The affine substitution `X (v, true) ↦ X v`, `X (v, false) ↦ 1 - X v`
(`aeval (Literal.truthPoly R)`) projects any twin-variable `PCR` refutation of degree `d` of a
duplicate-free CNF `φ` (`∀ c ∈ φ, c.Nodup`) onto a single-variable `PC` refutation of the exact
same degree `d` over any commutative ring `R`
[AlekhnovichBenSassonRazborovWigderson2002] [BussNordstrom2021].

Composing this projection with
`Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree`
[BenSassonWigderson2001] [BussGrigorievImpagliazzoPitassi2001] lifts the graph-level bound
`minBalancedCut ends ≤ 2 * d` and the linear `Ω(n)` degree lower bound on constant-width Tseitin
expanders over fields with `2 ≠ 0` directly to twin-variable `PCR` for all `n ≥ 2`.

## Main results

* `Cslib.Logic.PL.PC.RefutableInDegree.of_pcr`: exact degree-`d` projection from `PCR` to `PC` for
  duplicate-free CNFs.
* `Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree`: graph-level `PCR`
  degree lower bound `minBalancedCut ends ≤ 2 * d` over every field with `2 ≠ 0`.
* `Cslib.Logic.PL.CNF.exists_forall_pcr_refutableInDegree_le`: unconditional linear `PCR` degree
  lower bound `n ≤ 36000 * d` on constant-width `O(n)`-variable Tseitin expanders over every field
  with `2 ≠ 0` (for all `n ≥ 2`).

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space complexity in propositional
  calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow — resolution made
  simple*][BenSassonWigderson2001]
* [S. Buss, D. Grigoriev, R. Impagliazzo, T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*][BussGrigorievImpagliazzoPitassi2001]
* [S. Buss, J. Nordström, *Proof complexity and SAT solving*, §7.5.2][BussNordstrom2021]
-/

public section

namespace Cslib.Logic.PL

universe u

open Finset MvPolynomial Cslib.Logic.PL.Algebraic

namespace PC

section Projection

variable {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R]

/-- **Degree-preserving projection from `PCR` to `PC`**
[AlekhnovichBenSassonRazborovWigderson2002] [BussNordstrom2021]: over any commutative ring `R`,
substituting `X (v, true) ↦ X v` and `X (v, false) ↦ 1 - X v` converts any degree-`d` `PCR`
refutation of a duplicate-free CNF `φ` (`∀ c ∈ φ, c.Nodup`) into a single-variable `PC` refutation
of the exact same degree `d`. -/
theorem RefutableInDegree.of_pcr {φ : CNF V} {d : ℕ} (hnd : ∀ c ∈ φ, c.Nodup)
    (h : RefutableInDegree (φ.toPCRPolys R) d) :
    RefutableInDegree (φ.toBoolPolys R ++ boolAxioms V R) d := by
  have hdedup : φ.map List.dedup = φ := by
    simpa only [List.map_id'] using List.map_congr_left fun c hc => (hnd c hc).dedup
  simpa [hdedup] using h.of_pcr_dedup

end Projection

end PC

private theorem nodup_of_mem_tseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → Bool} {c : Clause E}
    (hc : c ∈ CNF.tseitinFormula ends χ) : c.Nodup := by
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc
  obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
  exact (Finset.nodup_toList _).map fun _ _ h => congrArg Prod.fst h

namespace Tseitin

/-- Over any field with `2 ≠ 0`, a degree-`d` `PCR` refutation of the Tseitin formula of a connected
multigraph with at least two vertices satisfies `minBalancedCut ends ≤ 2 * d` (combining the
Ben-Sasson–Wigderson expansion form of `minBalancedCut_le_two_mul_of_pc_refutableInDegree`
[BenSassonWigderson2001] [BussGrigorievImpagliazzoPitassi2001] with exact-degree `PCR → PC`
projection [AlekhnovichBenSassonRazborovWigderson2002] [BussNordstrom2021]). -/
theorem minBalancedCut_le_two_mul_of_pcr_refutableInDegree {V E K : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [Field K] (h2 : (2 : K) ≠ 0) {ends : E → Sym2 V}
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V) {χ : V → Bool}
    {d : ℕ} (hd : PC.RefutableInDegree ((CNF.tseitinFormula ends χ).toPCRPolys K) d) :
    Multigraph.minBalancedCut ends ≤ 2 * d :=
  minBalancedCut_le_two_mul_of_pc_refutableInDegree h2 hG hV
    (hd.of_pcr fun _ hc => nodup_of_mem_tseitinFormula hc)

end Tseitin

namespace CNF

/-- **Linear `PCR` degree lower bound on constant-width Tseitin expanders over fields with `2 ≠ 0`**
[BussGrigorievImpagliazzoPitassi2001] [AlekhnovichBenSassonRazborovWigderson2002]: for every
`n ≥ 2`, there exists an unsatisfiable CNF `φ` on `m ≤ 120 * n` variables with at most
`2 ^ 120 * n` clauses of length at most `120` whose `PCR` refutation degree `d` over every field
`K` with `(2 : K) ≠ 0` satisfies `n ≤ 36000 * d`. The constants and non-constructive expander
existence are those of this formalization, proved from `Multigraph.exists_expander` and
`Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree`. -/
theorem exists_forall_pcr_refutableInDegree_le :
    ∀ n ≥ 2, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ (K : Type u) [Field K], (2 : K) ≠ 0 → ∀ d,
        PC.RefutableInDegree (φ.toPCRPolys K) d → n ≤ 36000 * d := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm, ends, hdeg, hG, he⟩ := Multigraph.exists_expander n hn
  let χ : Fin n → Bool := fun v => decide (v = 0)
  refine ⟨m, hm, tseitinFormula ends χ, ?_, fun c hc => ?_, not_satisfiable_tseitinFormula ?_,
    fun K _ h2 d hd => ?_⟩
  · simpa [mul_comm] using length_tseitinFormula_le (χ := χ) hdeg
  · exact length_le_of_mem_tseitinFormula hdeg hc
  · simp [χ, parityOn, filter_eq']
  have hcut := Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree h2 hG
    (by simpa using hn) hd
  have hmul : (n : ℕ∞) ≤ 18000 * (2 * (d : ℕ∞)) := he.trans (by gcongr)
  have hnat : n ≤ 18000 * (2 * d) := by exact_mod_cast hmul
  omega

end CNF

end Cslib.Logic.PL
