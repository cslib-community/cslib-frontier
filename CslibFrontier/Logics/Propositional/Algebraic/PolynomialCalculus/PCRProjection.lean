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
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinExpander
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Tactic.Ring

/-!
# Degree-preserving projection from PCR to PC and linear PCR Tseitin degree lower bounds

The affine substitution `X (v, true) ↦ X v`, `X (v, false) ↦ 1 - X v`
(`aeval (Literal.truthPoly R)`) projects any twin-variable `PCR` refutation of degree `d` of a CNF
`φ` (whose clauses have length at most `k`) onto a single-variable `PC` refutation of degree at most
`max d k` over any commutative ring `R` [AlekhnovichBenSassonRazborovWigderson2002].

Composing this projection with
`Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree` and
`Cslib.Logic.PL.CNF.exists_forall_pc_refutableInDegree_le`
[BussGrigorievImpagliazzoPitassi2001] lifts the linear `PC` degree lower bound on Tseitin expanders
over fields with `2 ≠ 0` directly to twin-variable `PCR`.

## Main results

* `Cslib.Logic.PL.PC.RefutableInDegree.of_pcr`: degree-preserving projection from `PCR` to `PC`.
* `Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree`: graph-level `PCR`
  degree lower bound `minBalancedCut ends ≤ 2 * max d k` over every field with `2 ≠ 0`.
* `Cslib.Logic.PL.CNF.exists_forall_pcr_refutableInDegree_le`: unconditional linear `PCR` degree
  lower bound `n ≤ 36000 * d` on constant-width `O(n)`-variable Tseitin expanders over every field
  with `2 ≠ 0` (for all `n ≥ 4320001`).

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space complexity in propositional
  calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [S. Buss, D. Grigoriev, R. Impagliazzo, T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*][BussGrigorievImpagliazzoPitassi2001]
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

private theorem boolAxiom_one_sub_truthPoly {V R : Type*} [CommRing R] (l : Literal V) :
    (1 - l.truthPoly R) ^ 2 - (1 - l.truthPoly R) = boolAxiom l.1 := by
  obtain ⟨v, b⟩ := l
  cases b
  · simp [Literal.truthPoly, boolAxiom]
  · simp [Literal.truthPoly, boolAxiom]
    ring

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

end Helpers

section Projection

variable {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R]

private theorem sub_aeval_toPCRPoly_mem_derivable {F : List (MvPolynomial V R)} {D : ℕ}
    (hbool : boolAxioms V R ⊆ F) (c : Clause V) (hcD : c.length ≤ D) :
    Clause.toBoolPoly R c - aeval (Literal.truthPoly R) (Clause.toPCRPoly c R) ∈
      derivable F D := by
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [Clause.toBoolPoly_cons]
    rw [List.length_cons] at hcD
    have hl1 : (1 - l.truthPoly R).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp) (Literal.totalDegree_truthPoly_le l))
    have hdiff_deg :
        (Clause.toBoolPoly R c - aeval (Literal.truthPoly R) (Clause.toPCRPoly c R)).totalDegree ≤
          c.length := by
      have h1 : (Clause.toBoolPoly R c).totalDegree ≤ c.length := Clause.totalDegree_toBoolPoly_le c
      have h2 : (aeval (Literal.truthPoly R) (Clause.toPCRPoly c R)).totalDegree ≤ c.length :=
        (totalDegree_aeval_le Literal.totalDegree_truthPoly_le _).trans
          ((Clause.totalDegree_toPCRPoly_le c).trans (List.toFinset_card_le c))
      exact totalDegree_sub_le h1 h2
    have hih_step : (1 - l.truthPoly R) *
        (Clause.toBoolPoly R c - aeval (Literal.truthPoly R) (Clause.toPCRPoly c R)) ∈
        derivable F D :=
      mul_mem_derivable (ih (by omega)) (by omega)
    by_cases hl : l ∈ c
    · rw [Clause.toPCRPoly_cons_of_mem hl]
      set q : MvPolynomial V R := aeval (Literal.truthPoly R) (Clause.toPCRPoly c R)
      have hdecomp :
          (1 - l.truthPoly R) * Clause.toBoolPoly R c - q =
            (1 - l.truthPoly R) * (Clause.toBoolPoly R c - q) +
              ((1 - l.truthPoly R) * q - q) := by ring
      rw [hdecomp]
      refine Submodule.add_mem _ hih_step ?_
      set r : MvPolynomial V R := ∏ l' ∈ c.toFinset.erase l, (1 - l'.truthPoly R)
      have hq : q = (1 - l.truthPoly R) * r := by
        simp only [q, r, Clause.toPCRPoly, map_prod, aeval_X, Literal.truthPoly_negate]
        exact (Finset.mul_prod_erase _ _ (List.mem_toFinset.2 hl)).symm
      have hfactor : (1 - l.truthPoly R) * q - q = r * boolAxiom l.1 := by
        rw [hq, ← boolAxiom_one_sub_truthPoly l]
        ring
      have hrdeg : r.totalDegree ≤ c.length - 1 := by
        have hprod : r.totalDegree ≤ (c.toFinset.erase l).card * 1 :=
          totalDegree_finsetProd_le_card_mul fun l' _ =>
            (totalDegree_sub _ _).trans (max_le (by simp) (Literal.totalDegree_truthPoly_le l'))
        rw [mul_one, Finset.card_erase_of_mem (List.mem_toFinset.2 hl)] at hprod
        exact hprod.trans (Nat.sub_le_sub_right (List.toFinset_card_le c) 1)
      have hclen : 1 ≤ c.length := List.length_pos_of_mem hl
      have hbdeg : (boolAxiom l.1 : MvPolynomial V R).totalDegree ≤ 2 :=
        totalDegree_boolAxiom_le l.1
      rw [hfactor]
      exact mul_mem_derivable (mem_derivable_of_mem (hbool (boolAxiom_mem_boolAxioms l.1))
        (by omega)) (by omega)
    · rw [Clause.toPCRPoly_cons_of_not_mem hl, map_mul, aeval_X, Literal.truthPoly_negate,
        ← mul_sub]
      exact hih_step

/-- **Degree-preserving projection from `PCR` to `PC`**
[AlekhnovichBenSassonRazborovWigderson2002]: over any commutative ring `R`, substituting
`X (v, true) ↦ X v` and `X (v, false) ↦ 1 - X v` converts any degree-`d` `PCR` refutation of a
CNF `φ` whose clauses have length at most `k` into a `PC` refutation of degree at most
`max d k`. -/
theorem RefutableInDegree.of_pcr {φ : CNF V} {d k : ℕ} (hk : ∀ c ∈ φ, c.length ≤ k)
    (h : RefutableInDegree (φ.toPCRPolys R) d) :
    RefutableInDegree (φ.toBoolPolys R ++ boolAxioms V R) (max d k) := by
  obtain ⟨ls, hls, h1, hd⟩ := h
  set F := φ.toBoolPolys R ++ boolAxioms V R
  set D := max d k
  let ψ : MvPolynomial (Literal V) R →ₐ[R] MvPolynomial V R := aeval (Literal.truthPoly R)
  have hmap_deg : ∀ p, (ψ p).totalDegree ≤ p.totalDegree :=
    totalDegree_aeval_le Literal.totalDegree_truthPoly_le
  have hmem : ∀ p ∈ ls, p ∈ (derivable F D).comap ψ.toLinearMap := by
    refine hls.mem_of_degree_le hd ((derivable F D).comap ψ.toLinearMap) ?_ ?_
    · intro f hf hfd
      change ψ f ∈ derivable F D
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
        have hcl : c.length ≤ D := (hk c hc).trans (le_max_right _ _)
        have hcbool : c.toBoolPoly R ∈ derivable F D :=
          mem_derivable_of_mem (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
            ((Clause.totalDegree_toBoolPoly_le c).trans hcl)
        have hsub : c.toBoolPoly R - ψ (c.toPCRPoly R) ∈ derivable F D :=
          sub_aeval_toPCRPoly_mem_derivable (List.subset_append_right _ _) c hcl
        have heq : ψ (c.toPCRPoly R) = c.toBoolPoly R - (c.toBoolPoly R - ψ (c.toPCRPoly R)) := by
          ring
        exact heq ▸ Submodule.sub_mem _ hcbool hsub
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
          have hbD : (boolAxiom v : MvPolynomial V R).totalDegree ≤ D :=
            hb ▸ (hmap_deg _).trans (hfd.trans (le_max_left _ _))
          exact hb ▸ mem_derivable_of_mem
            (List.mem_append_right _ (boolAxiom_mem_boolAxioms v)) hbD
    · intro l p hp hlp
      change ψ (X l * p) ∈ derivable F D
      have hp' : ψ p ∈ derivable F D := hp
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · obtain ⟨v, b⟩ := l
        have hpdeg : p.totalDegree + 1 ≤ D :=
          (totalDegree_add_one_le_of_X_mul_le hp0 hlp).trans (le_max_left _ _)
        have hXdeg : (X v * ψ p).totalDegree ≤ D :=
          (totalDegree_mul _ _).trans
            ((Nat.add_le_add_right (totalDegree_X_le v) _).trans
              (by have := hmap_deg p; omega))
        have hXp : X v * ψ p ∈ derivable F D := X_mul_mem_derivable hp' hXdeg
        rw [map_mul, aeval_X]
        cases b
        · have : Literal.truthPoly R (v, false) * ψ p = ψ p - X v * ψ p := by
            simp [Literal.truthPoly, sub_mul]
          exact this ▸ Submodule.sub_mem _ hp' hXp
        · simpa [Literal.truthPoly] using hXp
  have h1_der : (1 : MvPolynomial V R) ∈ derivable F D := by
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
  · obtain ⟨g, hg, -, hne⟩ := hls.exists_mem_input_eval_ne_zero h1
      (Literal.toPolyAssignment R fun _ => false)
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
      exact exists_isProof_of_mem_derivable
        (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
        ((Clause.totalDegree_toBoolPoly_le c).trans ((hk c hc).trans (le_max_right _ _))) h1_der
    · exact absurd (PCR.eval_eq_zero_of_mem_axioms (fun _ => false) hg) hne

end Projection

end PC

namespace Tseitin

/-- Over any field with `2 ≠ 0`, a degree-`d` `PCR` refutation of the Tseitin formula of a connected
multigraph with maximum vertex incidence `≤ k` satisfies `minBalancedCut ends ≤ 2 * max d k`
[BussGrigorievImpagliazzoPitassi2001] [AlekhnovichBenSassonRazborovWigderson2002]. -/
theorem minBalancedCut_le_two_mul_of_pcr_refutableInDegree {V E K : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [Field K] (h2 : (2 : K) ≠ 0) {ends : E → Sym2 V}
    (hG : (Multigraph.toSimpleGraph ends).Connected) {χ : V → Bool} {k d : ℕ}
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    (hd : PC.RefutableInDegree ((CNF.tseitinFormula ends χ).toPCRPolys K) d) :
    Multigraph.minBalancedCut ends ≤ 2 * max d k :=
  minBalancedCut_le_two_mul_of_pc_refutableInDegree h2 hG
    (hd.of_pcr fun _ hc => CNF.length_le_of_mem_tseitinFormula hdeg hc)

end Tseitin

namespace CNF

/-- **Linear `PCR` degree lower bound on constant-width Tseitin expanders over fields with `2 ≠ 0`**
[BussGrigorievImpagliazzoPitassi2001] [AlekhnovichBenSassonRazborovWigderson2002]: for every
`n ≥ 4320001`, there exists an unsatisfiable CNF `φ` on `m ≤ 120 * n` variables with at most
`2 ^ 120 * n` clauses of length at most `120` whose `PCR` refutation degree `d` over every field
`K` with `(2 : K) ≠ 0` satisfies `n ≤ 36000 * d`. The constants are those of this formalization,
lifted from `exists_forall_pc_refutableInDegree_le` via `PC.RefutableInDegree.of_pcr`. -/
theorem exists_forall_pcr_refutableInDegree_le :
    ∀ n ≥ 4320001, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ (K : Type u) [Field K], (2 : K) ≠ 0 → ∀ d,
        PC.RefutableInDegree (φ.toPCRPolys K) d → n ≤ 36000 * d := by
  intro n hn
  obtain ⟨m, hm, φ, hlen, hcl, hunsat, hpc⟩ :=
    exists_forall_pc_refutableInDegree_le.{u} n (by omega)
  refine ⟨m, hm, φ, hlen, hcl, hunsat, fun K _ h2 d hd => ?_⟩
  have := hpc K h2 (max d 120) (hd.of_pcr hcl)
  omega

end CNF

end Cslib.Logic.PL
