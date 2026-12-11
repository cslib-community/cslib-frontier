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
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Ring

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

section Helpers

private theorem totalDegree_add_one_le_of_X_mul_le {σ R : Type*} [CommSemiring R] {v : σ}
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ≠ 0) (h : (X v * p).totalDegree ≤ d) :
    p.totalDegree + 1 ≤ d := by
  classical
  obtain ⟨m, hm, hdeg⟩ := p.support.exists_mem_eq_sup (support_nonempty.2 hp) Finsupp.degree
  have hmem : Finsupp.single v 1 + m ∈ (X v * p).support := by
    rw [mem_support_iff, X, coeff_monomial_mul', one_mul]
    simp only [le_self_add, ↓reduceIte, add_tsub_cancel_left]
    exact mem_support_iff.1 hm
  have hle : (Finsupp.single v 1 + m).degree ≤ d :=
    (show (Finsupp.single v 1 + m).degree ≤ (X v * p).totalDegree from le_totalDegree hmem).trans h
  have hmd : (Finsupp.single v 1 + m).degree = 1 + m.degree := by simp
  have htot : p.totalDegree = m.degree := hdeg
  omega

private theorem eq_nil_of_isProof_nil {σ R : Type*} [CommSemiring R]
    {ls : List (MvPolynomial σ R)} (h : IsProof [] ls) : ls = [] := by
  induction h with
  | nil => rfl
  | mem _ hf => simp at hf
  | linear _ _ _ hp _ ih =>
    subst ih
    simp at hp
  | mulVar _ _ hp ih =>
    subst ih
    simp at hp

private theorem exists_mem_of_toPCRPolys_ne_nil {V R : Type*} [DecidableEq V] [Fintype V]
    [CommRing R] {φ : CNF V} (hne : φ.toPCRPolys R ≠ []) :
    ∃ f, f ∈ φ.toBoolPolys R ++ boolAxioms V R := by
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hne
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨c, hc, -⟩ := List.mem_map.1 hg
    exact ⟨c.toBoolPoly R, List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)⟩
  · rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨v, -, -⟩ := List.mem_map.1 hg
      exact ⟨boolAxiom v, List.mem_append_right _ (boolAxiom_mem_boolAxioms v)⟩
    · obtain ⟨⟨v, -⟩, -⟩ := mem_boolAxioms.1 hg
      exact ⟨boolAxiom v, List.mem_append_right _ (boolAxiom_mem_boolAxioms v)⟩

private theorem aeval_toPCRPoly_eq_toBoolPoly {V R : Type*} [DecidableEq V] [CommRing R]
    {c : Clause V} (hnd : c.Nodup) :
    aeval (Literal.truthPoly R) (c.toPCRPoly R) = c.toBoolPoly R := by
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [List.nodup_cons] at hnd
    rw [Clause.toPCRPoly_cons_of_not_mem hnd.1, map_mul, aeval_X, Literal.truthPoly_negate,
      Clause.toBoolPoly_cons, ih hnd.2]

end Helpers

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
  obtain ⟨ls, hls, h1, hd⟩ := h
  set F := φ.toBoolPolys R ++ boolAxioms V R
  let ψ : MvPolynomial (Literal V) R →ₐ[R] MvPolynomial V R := aeval (Literal.truthPoly R)
  have hmap_deg : ∀ p, (ψ p).totalDegree ≤ p.totalDegree := fun p => by
    total_degree [Literal.totalDegree_truthPoly_le]
  have hmem : ∀ p ∈ ls, p ∈ (derivable F d).comap ψ.toLinearMap := by
    refine hls.mem_of_degree_le hd ((derivable F d).comap ψ.toLinearMap) ?_ ?_
    · intro f hf hfd
      change ψ f ∈ derivable F d
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
        have hceq : ψ (c.toPCRPoly R) = c.toBoolPoly R := aeval_toPCRPoly_eq_toBoolPoly (hnd c hc)
        exact hceq ▸ mem_derivable_of_mem
          (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
          (hceq ▸ (hmap_deg _).trans hfd)
      · rcases List.mem_append.1 hf with hf | hf
        · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hf
          have hzero : ψ (PCR.complementAxiom v) = 0 := by
            simp [ψ, PCR.complementAxiom, Literal.truthPoly]
          exact hzero ▸ zero_mem _
        · obtain ⟨⟨v, b⟩, rfl⟩ := mem_boolAxioms.1 hf
          have hb : ψ (boolAxiom (v, b)) = boolAxiom v := by
            cases b
            · simp [ψ, boolAxiom, Literal.truthPoly]
              ring
            · simp [ψ, boolAxiom, Literal.truthPoly]
          exact hb ▸ mem_derivable_of_mem
            (List.mem_append_right _ (boolAxiom_mem_boolAxioms v))
            (hb ▸ (hmap_deg _).trans hfd)
    · intro l p hp hlp
      change ψ (X l * p) ∈ derivable F d
      have hp' : ψ p ∈ derivable F d := hp
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · obtain ⟨v, b⟩ := l
        have hpdeg : p.totalDegree + 1 ≤ d := totalDegree_add_one_le_of_X_mul_le hp0 hlp
        have hXdeg : (X v * ψ p).totalDegree ≤ d := by total_degree
        have hXp : X v * ψ p ∈ derivable F d := X_mul_mem_derivable hp' hXdeg
        rw [map_mul, aeval_X]
        cases b
        · have : Literal.truthPoly R (v, false) * ψ p = ψ p - X v * ψ p := by
            simp [Literal.truthPoly, sub_mul]
          exact this ▸ Submodule.sub_mem _ hp' hXp
        · simpa [Literal.truthPoly] using hXp
  have h1_der : (1 : MvPolynomial V R) ∈ derivable F d := by
    simpa [ψ] using hmem 1 h1
  rcases subsingleton_or_nontrivial R with hss | hnt
  · have hne : φ.toPCRPolys R ≠ [] := fun hemp => by
      simp [eq_nil_of_isProof_nil (hemp ▸ hls)] at h1
    obtain ⟨f, hfF⟩ := exists_mem_of_toPCRPolys_ne_nil hne
    exact exists_isProof_of_mem_derivable hfF
      (by
        rw [Subsingleton.elim f 0]
        simp)
      h1_der
  · obtain ⟨g, hg, hg_ls, hne⟩ := hls.exists_mem_input_eval_ne_zero h1
      (Literal.toPolyAssignment R fun _ => false)
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
      have hceq : ψ (c.toPCRPoly R) = c.toBoolPoly R := aeval_toPCRPoly_eq_toBoolPoly (hnd c hc)
      have hgd : (c.toPCRPoly R).totalDegree ≤ d := (PC.degree_le_iff.1 hd) _ hg_ls
      exact exists_isProof_of_mem_derivable
        (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
        (hceq ▸ (hmap_deg _).trans hgd) h1_der
    · exact absurd (PCR.eval_eq_zero_of_mem_axioms (fun _ => false) hg) hne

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
