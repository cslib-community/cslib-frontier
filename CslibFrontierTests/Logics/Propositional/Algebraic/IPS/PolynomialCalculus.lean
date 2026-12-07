/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus

/-!
# Client tests for `PC / PCR ≤ IPS_LIN`

Exercises the public surface of
`CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus` from a strict `module`
client:

* Concrete `PC` refutation of `[X 0 * X 1 - 1, X 0]` over `ℤ` using `mem`, `mulVar`, and `linear`,
  plus an extra zero line exercising `PC.IsProof.exists_nonzero`, compiled via
  `IPS.RefutableInLinearSizeAndDegree.of_pc_size`.
* Concrete twin-variable `PCR` refutation of the unsatisfiable 2-clause CNF
  `[[(0, true)], [(0, false)]]` over `ℤ`, compiled directly via
  `IPS.RefutableInLinearSizeAndDegree.of_pc_size` and certifying unsatisfiability via
  `CNF.not_satisfiable_of_ips_pcr`.
* Positive and negative boundary witnesses for `IPS.IsLinearInAxioms`: linearity holds for
  `X (Sum.inl 0) * X (Sum.inr 0) + C 2 * X (Sum.inr 1)` and fails for both axiom-degree-`0`
  (`1`, `X (Sum.inl 0)`) and axiom-degree-`2` (`X (Sum.inr 0) * X (Sum.inr 1)`) polynomials.
* Boundary witness showing `[Nontrivial R]` is necessary in
  `IPS.RefutableInLinearSizeAndDegree.of_pc_size`: over `PUnit`, `[0]` has a size-`0` `PC`
  refutation (`1 = 0`), whereas every `IPS.Certificate` has size at least `1`.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Algebraic.IPS.PolynomialCalculus

open MvPolynomial Cslib.Logic.PL

/-- Concrete `PC` refutation of `[X 0 * X 1 - 1, X 0]` over `ℤ` exercising `mem`, `mulVar`,
`linear`, and zero-line stripping (`PC.IsProof.exists_nonzero`): the 5-line proof has a `0` line
and `PC.size ≤ 5`, compiling into an `IPS_LIN` refutation of node size `≤ 25` and degree `≤ 5`. -/
example :
    IPS.RefutableInLinearSizeAndDegree
      ([X 0 * X 1 - 1, X 0] : List (MvPolynomial (Fin 2) ℤ)) 25 5 := by
  let F : List (MvPolynomial (Fin 2) ℤ) := [X 0 * X 1 - 1, X 0]
  have h1 : PC.IsProof F [X 0] := PC.IsProof.nil.mem (by simp [F])
  have h2 : PC.IsProof F [X 0 * X 1 - 1, X 0] := h1.mem (by simp [F])
  have h3 : PC.IsProof F [X 1 * X 0, X 0 * X 1 - 1, X 0] :=
    h2.mulVar 1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h4 : PC.IsProof F [0, X 1 * X 0, X 0 * X 1 - 1, X 0] := by
    have hlin := h3.linear (0 : ℤ) 0 List.mem_cons_self List.mem_cons_self
    simpa using hlin
  have h5 : PC.IsProof F [1, 0, X 1 * X 0, X 0 * X 1 - 1, X 0] := by
    have hlin := h4.linear (1 : ℤ) (-1 : ℤ)
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have heq : C (1 : ℤ) * (X 1 * X 0 : MvPolynomial (Fin 2) ℤ) +
        C (-1 : ℤ) * (X 0 * X 1 - 1) = 1 := by
      simp [mul_comm]
    rwa [heq] at hlin
  have hs_mon : ∀ (m : Fin 2 →₀ ℕ), (monomial m (1 : ℤ)).support.card ≤ 1 := fun m =>
    (Finset.card_le_card support_monomial_subset).trans_eq (Finset.card_singleton _)
  have hs1 : (1 : MvPolynomial (Fin 2) ℤ).support.card ≤ 1 := hs_mon 0
  have hsx0 : (X 0 : MvPolynomial (Fin 2) ℤ).support.card ≤ 1 := hs_mon (Finsupp.single 0 1)
  have hsx10 : (X 1 * X 0 : MvPolynomial (Fin 2) ℤ).support.card ≤ 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
    exact hs_mon _
  have hsax : (X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℤ).support.card ≤ 2 := by
    rw [sub_eq_add_neg, X, X, monomial_mul_monomial, one_mul]
    refine (Finset.card_le_card support_add).trans ((Finset.card_union_le _ _).trans ?_)
    rw [support_neg]
    have hprod := hs_mon (Finsupp.single 0 1 + Finsupp.single 1 1)
    omega
  have hsize : PC.size ([1, 0, X 1 * X 0, X 0 * X 1 - 1, X 0] : List (MvPolynomial (Fin 2) ℤ)) ≤
      5 := by
    simp only [PC.size_cons, PC.size_nil, support_zero, Finset.card_empty]
    omega
  exact IPS.RefutableInLinearSizeAndDegree.of_pc_size ⟨_, h5, List.mem_cons_self, hsize⟩

/-- Twin-variable `PCR` refutation of the unsatisfiable 2-clause CNF `[[(0, true)], [(0, false)]]`
over `ℤ`, compiled directly into `IPS_LIN` via `IPS.RefutableInLinearSizeAndDegree.of_pc_size` and
certifying unsatisfiability. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    (∃ s d, IPS.RefutableInLinearSizeAndDegree (φ.toPCRPolys ℤ) s d) ∧ ¬ φ.Satisfiable := by
  intro φ
  let F := φ.toPCRPolys ℤ
  have hmem_pos : (X ((0 : Fin 1), false) : MvPolynomial (Literal (Fin 1)) ℤ) ∈ F := by
    have : Clause.toPCRPoly [(0, true)] ℤ = X ((0 : Fin 1), false) := by
      simp [Clause.toPCRPoly, Std.Sat.Literal.negate]
    rw [← this]
    exact List.mem_append_left _ (List.mem_map.2 ⟨[(0, true)], by simp [φ], rfl⟩)
  have hmem_neg : (X ((0 : Fin 1), true) : MvPolynomial (Literal (Fin 1)) ℤ) ∈ F := by
    have : Clause.toPCRPoly [(0, false)] ℤ = X ((0 : Fin 1), true) := by
      simp [Clause.toPCRPoly, Std.Sat.Literal.negate]
    rw [← this]
    exact List.mem_append_left _ (List.mem_map.2 ⟨[(0, false)], by simp [φ], rfl⟩)
  have hmem_comp :
      (X ((0 : Fin 1), true) + X ((0 : Fin 1), false) - 1 :
        MvPolynomial (Literal (Fin 1)) ℤ) ∈ F :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨0, by simp, rfl⟩))
  have h1 : PC.IsProof F [X (0, false)] := PC.IsProof.nil.mem hmem_pos
  have h2 : PC.IsProof F [X (0, true), X (0, false)] := h1.mem hmem_neg
  have h3 : PC.IsProof F [X (0, true) + X (0, false) - 1, X (0, true), X (0, false)] :=
    h2.mem hmem_comp
  have h4 : PC.IsProof F
      [X (0, true) + X (0, false), X (0, true) + X (0, false) - 1, X (0, true), X (0, false)] := by
    have hlin := h3.linear (1 : ℤ) 1
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa using hlin
  have h5 : PC.IsProof F
      [1, X (0, true) + X (0, false), X (0, true) + X (0, false) - 1,
        X (0, true), X (0, false)] := by
    have hlin := h4.linear (1 : ℤ) (-1 : ℤ) List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have heq : C (1 : ℤ) * (X ((0 : Fin 1), true) + X (0, false)) +
        C (-1 : ℤ) * (X (0, true) + X (0, false) - 1) = 1 := by
      simp
    rwa [heq] at hlin
  have hips := IPS.RefutableInLinearSizeAndDegree.of_pc_size ⟨_, h5, List.mem_cons_self, le_rfl⟩
  exact ⟨⟨_, _, hips⟩, CNF.not_satisfiable_of_ips_pcr hips.refutableInLinearSize.refutableInSize⟩

/-- Positive and negative boundary witnesses for `IPS.IsLinearInAxioms`: closed under input-variable
multiplication and linear combinations, while ruling out both axiom-degree-`0` (`1`, `X (inl 0)`)
and axiom-degree-`2` (`X (inr 0) * X (inr 1)`) polynomials. -/
example :
    IPS.IsLinearInAxioms
      (X (Sum.inl 0) * X (Sum.inr 0) + C (2 : ℤ) * X (Sum.inr 1) :
        MvPolynomial (Fin 1 ⊕ Fin 2) ℤ) ∧
    ¬ IPS.IsLinearInAxioms (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ) ∧
    ¬ IPS.IsLinearInAxioms (X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ) ∧
    ¬ IPS.IsLinearInAxioms
      (X (Sum.inr 0) * X (Sum.inr 1) : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ) := by
  refine ⟨((IPS.isLinearInAxioms_X_inr 0).X_inl_mul 0).add
      ((IPS.isLinearInAxioms_X_inr 1).C_mul 2), ?_, ?_, ?_⟩
  · intro h
    have h0 : (0 : Fin 1 ⊕ Fin 2 →₀ ℕ) ∈ (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ).support := by
      rw [mem_support_iff, coeff_one]
      simp
    have := h 0 h0
    simp at this
  · intro h
    have hx : Finsupp.single (Sum.inl 0 : Fin 1 ⊕ Fin 2) 1 ∈
        (X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ).support := by
      rw [mem_support_iff, coeff_X]
      simp
    have := h _ hx
    simp at this
  · intro h
    let d : Fin 1 ⊕ Fin 2 →₀ ℕ :=
      Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 1) 1
    have hmem : d ∈ (X (Sum.inr 0) * X (Sum.inr 1) : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ).support := by
      rw [X, X, monomial_mul_monomial, one_mul, mem_support_iff, coeff_monomial]
      simp [d]
    have hsum := h d hmem
    simp [d, Fin.sum_univ_two, Finsupp.single_apply] at hsum

/-- `[Nontrivial R]` is necessary in `IPS.RefutableInLinearSizeAndDegree.of_pc_size`: over `PUnit`,
`[0]` admits a size-`0` `PC` refutation (`1 = 0`), whereas no `IPS.Certificate` has size `0`. -/
example :
    PC.RefutableInSize ([0] : List (MvPolynomial (Fin 1) PUnit)) 0 ∧
    ¬ IPS.RefutableInSize ([0] : List (MvPolynomial (Fin 1) PUnit)) 0 := by
  refine ⟨⟨[0], PC.IsProof.nil.mem List.mem_cons_self,
      Subsingleton.elim (1 : MvPolynomial (Fin 1) PUnit) 0 ▸ List.mem_cons_self,
      by simp [PC.size]⟩, ?_⟩
  rintro ⟨C, -, hsz⟩
  have hzero : C.inputCount = 0 ∧ C.circuit.size = 0 := by
    unfold IPS.Certificate.size at hsz
    omega
  cases h : C.circuit.outputs 0 with
  | input i =>
    have := i.isLt
    omega
  | gate g =>
    have := g.isLt
    omega

end CslibFrontierTests.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
