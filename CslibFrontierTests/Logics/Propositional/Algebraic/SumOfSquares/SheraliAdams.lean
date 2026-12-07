/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Client tests for `Algebraic.SumOfSquares.SheraliAdams` and `0/1` Tseitin `SOS.Psatz`

Verifies explicit static Sherali–Adams refutations, the `SA ≤ Psatz` simulation and soundness,
concrete non-vacuity instances of `PseudoExpectation` and `LocalDistribution`, resolution width
simulation and CNF completeness, the Dantchev–Martin–Rhodes pigeonhole lower bound and degree-`2`
SoS vs. degree-`n` Sherali–Adams separation, and the `0/1` Positivstellensatz and Sherali–Adams
Tseitin lower bounds over `ℤ` and `ℚ`.
-/

namespace CslibFrontierTests.SheraliAdams

open MvPolynomial Finset Cslib.Logic.PL

/-! ### Explicit static Sherali–Adams refutation, `SA ≤ Psatz` bridge, and soundness -/

/-- Explicit degree-`1` static Sherali–Adams refutation of `{X 0, 1 - X 0, X 0 - 1, -X 0}` over
`ℤ`, its zero-loss lift to `SOS.Psatz`, and soundness. -/
example :
    let I : Set (MvPolynomial (Fin 1) ℤ) :=
      {f | f = X 0 ∨ f = 1 - X 0 ∨ f = X 0 - 1 ∨ f = -X 0}
    SheraliAdams.RefutableInDegree I (SOS.Psatz.booleanAxioms (Fin 1) ℤ) 1 ∧
      SOS.Psatz.RefutableInDegree I (SOS.Psatz.booleanAxioms (Fin 1) ℤ) 1 ∧
      ¬ ∃ x : Fin 1 → ℤ, (∀ f ∈ I, 0 ≤ MvPolynomial.eval x f) ∧
        (∀ g ∈ SOS.Psatz.booleanAxioms (Fin 1) ℤ, MvPolynomial.eval x g = 0) ∧
        ∀ v, 0 ≤ x v ∧ 0 ≤ 1 - x v := by
  intro I
  let t1 : SheraliAdams.Term (Fin 1) ℤ :=
    ⟨∅, ∅, Finset.disjoint_empty_left ∅, some (X (0 : Fin 1) - 1), 1⟩
  let t2 : SheraliAdams.Term (Fin 1) ℤ :=
    ⟨∅, ∅, Finset.disjoint_empty_left ∅, some (-X (0 : Fin 1)), 1⟩
  have hsa : SheraliAdams.RefutableInDegree I (SOS.Psatz.booleanAxioms (Fin 1) ℤ) 1 := by
    refine SheraliAdams.RefutableInDegree.of_list [] [t1, t2] (by simp) (by simp) ?_ ?_ ?_ ?_
    · intro t ht f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · have hfeq : f = X 0 - 1 := (by simpa [t1] using hf : X 0 - 1 = f).symm
        subst hfeq
        exact Or.inr (Or.inr (Or.inl rfl))
      · have hfeq : f = -X 0 := (by simpa [t2] using hf : -X 0 = f).symm
        subst hfeq
        exact Or.inr (Or.inr (Or.inr rfl))
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact zero_le_one
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp only [t1, SheraliAdams.Term.degree_def, Finset.card_empty, zero_add, Option.elim_some]
        exact (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (le_of_eq (MvPolynomial.totalDegree_X 0))
            (by
              rw [MvPolynomial.totalDegree_one]
              omega))
      · simp only [t2, SheraliAdams.Term.degree_def, Finset.card_empty, zero_add, Option.elim_some,
          MvPolynomial.totalDegree_neg]
        exact le_of_eq (MvPolynomial.totalDegree_X 0)
    · have hsum : t1.toPoly + t2.toPoly = (-1 : MvPolynomial (Fin 1) ℤ) := by
        simp only [t1, t2, SheraliAdams.Term.toPoly_def, SheraliAdams.juntaPoly_def,
          Finset.prod_empty, Option.elim_some, id_eq, map_one, one_mul]
        ring
      simpa [List.sum_cons, add_assoc] using hsum
  exact ⟨hsa,
    SOS.Psatz.RefutableInDegree.of_sheraliAdams
      (fun v => by simp [I, Fin.eq_zero v]) (fun v => by simp [I, Fin.eq_zero v]) hsa,
    hsa.not_exists_eval⟩

/-! ### Non-vacuity instances of `PseudoExpectation` and `LocalDistribution` -/

/-- Concrete `PseudoExpectation.ofEval` evaluation on `Fin 2` over `ℤ`. -/
example :
    (SheraliAdams.PseudoExpectation.ofEval (I := SOS.Psatz.boxIneqs (Fin 2) ℤ)
      (E := SOS.Psatz.booleanAxioms (Fin 2) ℤ) (d := 2) (fun _ : Fin 2 => (0 : ℤ))
      (by
        intro f hf
        rcases SOS.Psatz.mem_boxIneqs.mp hf with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> simp)
      (by
        intro g hg q _
        rw [SOS.Psatz.mem_booleanAxioms] at hg
        obtain ⟨v, rfl⟩ := hg
        simp [map_sub, map_mul, map_pow])
      (fun _ => ⟨le_rfl, zero_le_one⟩)).toLinearMap (X 0 + 1) = 1 := by
  simp only [SheraliAdams.PseudoExpectation.ofEval_toLinearMap, AlgHom.toLinearMap_apply,
    map_add, map_one, aeval_X, zero_add]

/-- Concrete inhabited `LocalDistribution` (point mass on all-`true`) on `Fin 2` over `ℚ`, ruling
out degree-`2` Sherali–Adams refutations of the box constraints. -/
example :
    ∃ μ : SheraliAdams.LocalDistribution (SOS.Psatz.boxIneqs (Fin 2) ℚ) 2,
      μ.toPseudoExpectation.toLinearMap 1 = 1 ∧
      ¬ SheraliAdams.RefutableInDegree (SOS.Psatz.boxIneqs (Fin 2) ℚ)
        (SOS.Psatz.booleanAxioms (Fin 2) ℚ) 2 := by
  let prob : ∀ U : Finset (Fin 2), #U ≤ 2 → (↥U → Bool) → ℚ :=
    fun _ _ y => if y = fun _ => true then 1 else 0
  have hmom (S : Finset (Fin 2)) :
      (if hS : #S ≤ 2 then
        ∑ y ∈ Finset.univ.filter (fun y : ↥S → Bool => ∀ s : ↥S, y s = true), prob S hS y
      else 0) = 1 := by
    have hS : #S ≤ 2 := (Finset.card_le_univ S).trans (by decide)
    simp only [hS, ↓reduceDIte, prob, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
      true_and, implies_true, ↓reduceIte]
  have hmap : SheraliAdams.PseudoExpectation.multilinearMomentMap (R := ℚ)
      (fun S => if hS : #S ≤ 2 then
        ∑ y ∈ Finset.univ.filter (fun y : ↥S → Bool => ∀ s : ↥S, y s = true), prob S hS y
      else 0) = (aeval (fun _ : Fin 2 => (1 : ℚ))).toLinearMap := by
    refine LinearMap.ext fun p => ?_
    induction p using MvPolynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | monomial α c =>
      rw [SheraliAdams.PseudoExpectation.multilinearMomentMap_monomial, hmom, mul_one,
        AlgHom.toLinearMap_apply, aeval_monomial]
      simp [Finsupp.prod]
  let μ : SheraliAdams.LocalDistribution (SOS.Psatz.boxIneqs (Fin 2) ℚ) 2 :=
    { prob := prob
      prob_nonneg := fun _ _ y => by
        dsimp only [prob]
        split_ifs <;> norm_num
      sum_prob_eq_one := fun _ _ => by simp [prob]
      consistent := fun {U V} _ _ hUV z => by
        dsimp only [prob]
        by_cases hz : z = fun _ => true
        · subst hz
          simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
            implies_true]
        · simp only [hz, ↓reduceIte]
          refine Finset.sum_eq_zero fun y hy => ite_eq_right fun h => hz <| funext fun u => ?_
          rw [← (Finset.mem_filter.1 hy).2 u, h]
      term_nonneg := fun pos neg _ factor hf _ => by
        rw [hmap, AlgHom.toLinearMap_apply, map_mul, SheraliAdams.juntaPoly_def, map_mul,
          map_prod, map_prod]
        refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by simp)
          (Finset.prod_nonneg fun _ _ => by simp)) ?_
        cases factor with
        | none => simp
        | some f =>
          rcases SOS.Psatz.mem_boxIneqs.mp (hf f rfl) with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> simp }
  exact ⟨μ, μ.toPseudoExpectation.map_one, μ.toPseudoExpectation.not_refutableInDegree⟩

/-! ### CNF resolution width simulation, `SA ≤ Psatz`, and completeness -/

/-- Explicit width-`1` Resolution proof of `[[(0, true)], [(0, false)]]` yields a degree-`2`
Sherali–Adams refutation, a degree-`2` Positivstellensatz refutation, unsatisfiability, and
completeness witness over `ℤ` and `ℚ`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    SheraliAdams.RefutableInDegree (SOS.Psatz.cnfIneqs (R := ℤ) φ)
        (SOS.Psatz.booleanAxioms (Fin 1) ℤ) 2 ∧
      SOS.Psatz.RefutableInDegree (SOS.Psatz.cnfIneqs (R := ℤ) φ)
        (SOS.Psatz.booleanAxioms (Fin 1) ℤ) 2 ∧
      ¬ φ.Satisfiable ∧
      SheraliAdams.RefutableInDegree (SOS.Psatz.cnfIneqs (R := ℚ) φ)
        (SOS.Psatz.booleanAxioms (Fin 1) ℚ) (Fintype.card (Fin 1) + 1) := by
  intro φ
  let c1 : Clause (Fin 1) := [(0, true)]
  let c2 : Clause (Fin 1) := [(0, false)]
  have hc1 : c1 ∈ φ := by simp [φ, c1]
  have hc2 : c2 ∈ φ := by simp [φ, c2]
  have hp : φ.IsProof [c2, c1] := CNF.IsProof.mem (CNF.IsProof.mem CNF.IsProof.nil hc1) hc2
  have hres_proof : φ.IsProof (c1.resolvent c2 0 :: [c2, c1]) :=
    CNF.IsProof.resolvent 0 hp (by simp) (by simp) (by simp [c1]) (by simp [c2])
  have hres_empty : c1.resolvent c2 0 = [] := by decide
  have hw : φ.RefutableInWidth 1 := by
    refine ⟨c1.resolvent c2 0 :: [c2, c1], hres_proof, by simp [hres_empty], fun c hc => ?_⟩
    simp only [hres_empty, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have hsaZ := CNF.RefutableInWidth.sheraliAdams (R := ℤ) hw
  have hunsat := SheraliAdams.not_satisfiable_of_refutableInDegree hsaZ
  exact ⟨hsaZ, SOS.Psatz.RefutableInDegree.of_sheraliAdams_cnf hsaZ, hunsat,
    SheraliAdams.refutableInDegree_of_not_satisfiable hunsat⟩

/-! ### Dantchev–Martin–Rhodes pigeonhole bound and degree-`2` SoS vs. SA separation -/

/-- Concrete separation on `PHP^{101}_{100}` over `ℤ` and `ℚ`: degree-`2` Positivstellensatz
refutes `PHP^{101}_{100}`, while static Sherali–Adams has no degree-`99` refutation and requires
degree `100 ≤ d ≤ 101`. -/
example :
    SOS.Psatz.RefutableInDegree (SOS.Psatz.cnfIneqs (R := ℤ) (CNF.pigeonhole 101 100))
        (SOS.Psatz.booleanAxioms (Fin 101 × Fin 100) ℤ) 2 ∧
      ¬ SheraliAdams.RefutableInDegree (SOS.Psatz.cnfIneqs (R := ℤ) (CNF.pigeonhole 101 100))
        (SOS.Psatz.booleanAxioms (Fin 101 × Fin 100) ℤ) 99 ∧
      (∀ d : ℕ, SheraliAdams.RefutableInDegree
        (SOS.Psatz.cnfIneqs (R := ℚ) (CNF.pigeonhole 101 100))
        (SOS.Psatz.booleanAxioms (Fin 101 × Fin 100) ℚ) d → 100 ≤ d) ∧
      SheraliAdams.RefutableInDegree (SOS.Psatz.cnfIneqs (R := ℤ) (CNF.pigeonhole 101 100))
        (SOS.Psatz.booleanAxioms (Fin 101 × Fin 100) ℤ) 101 := by
  obtain ⟨hsos, _, hsa101⟩ :=
    SheraliAdams.separation_sos_two_vs_sheraliAdams_pigeonhole (R := ℤ) 100
  exact ⟨hsos, SheraliAdams.not_refutableInDegree_pigeonhole_sub_one (by decide : 1 ≤ 100),
    fun _ h => SheraliAdams.le_of_refutableInDegree_pigeonhole h, hsa101⟩

/-! ### `0/1` Positivstellensatz and Sherali–Adams Tseitin lower bounds -/

/-- Concrete `0/1` Positivstellensatz and Sherali–Adams degree lower bound on the triangle Tseitin
CNF formula (`e(K₃) ≥ 2`, max degree `2`): no degree-`0` refutation over `ℤ`. -/
example :
    let ends : Fin 3 → Sym2 (Fin 3) := fun i => s(i, i + 1)
    let χ : Fin 3 → Bool := fun v => decide (v = 0)
    ¬ SOS.Psatz.RefutableInDegree (SOS.Psatz.cnfIneqs (R := ℤ) (CNF.tseitinFormula ends χ))
        (SOS.Psatz.booleanAxioms (Fin 3) ℤ) 0 ∧
      ¬ SheraliAdams.RefutableInDegree (SOS.Psatz.cnfIneqs (R := ℤ) (CNF.tseitinFormula ends χ))
        (SOS.Psatz.booleanAxioms (Fin 3) ℤ) 0 := by
  intro ends χ
  have hG : (Cslib.Multigraph.toSimpleGraph ends).Connected :=
    (Cslib.Multigraph.connected_toSimpleGraph_iff ends).2 ⟨⟨0⟩, by decide⟩
  have hdeg : ∀ v : Fin 3, #(Cslib.Multigraph.incidence ends v) ≤ 2 := by decide
  have hcut : 2 ≤ Cslib.Multigraph.minBalancedCut ends :=
    (Cslib.Multigraph.le_minBalancedCut_iff ends (by decide)).2 (by decide)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := SOS.Psatz.minBalancedCut_le_of_tseitinFormula hG hdeg h
    omega
  · have := SheraliAdams.minBalancedCut_le_of_tseitinFormula hG hdeg h
    omega

/-- Expander Tseitin family instantiated at `n = 4320000` over `ℤ`: degree at least `1`. -/
example :
    ∃ m ≤ 120 * 4320000, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * 4320000 ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ d : ℕ,
        SheraliAdams.RefutableInDegree
          (SOS.Psatz.cnfIneqs (R := ℤ) φ) (SOS.Psatz.booleanAxioms (Fin m) ℤ) d →
          1 ≤ d := by
  obtain ⟨m, hm, φ, hlen, hw, hunsat, hlb⟩ :=
    SheraliAdams.exists_forall_refutableInDegree_tseitin_le 4320000 (by decide)
  refine ⟨m, hm, φ, hlen, hw, hunsat, fun d hd => ?_⟩
  have h := hlb ℤ d hd
  omega

end CslibFrontierTests.SheraliAdams
