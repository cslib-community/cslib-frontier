/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Basic
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.DynamicPsatz
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.HalfCube
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Pigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Resolution
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.GraphIsomorphism
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.ThreeXORSeparation
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! # Tests for Sum-of-Squares, Sherali–Adams, Lovász–Schrijver, and 3-XOR -/

set_option linter.privateModule false

/-! ## Logics/Propositional/Algebraic/SumOfSquares/SheraliAdams.lean -/

section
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
      ineq_nonneg := fun pos neg _ f hf _ => by
        rw [hmap, AlgHom.toLinearMap_apply, map_mul, SheraliAdams.juntaPoly_def, map_mul,
          map_prod, map_prod]
        refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by simp)
          (Finset.prod_nonneg fun _ _ => by simp)) ?_
        rcases SOS.Psatz.mem_boxIneqs.mp hf with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> simp }
  exact ⟨μ, μ.toPseudoExpectation.map_one, μ.toPseudoExpectation.not_refutableInDegree⟩

/-- Uniform `0/1` distribution on `Fin 2` over `ℚ` with empty constraint set `I = ∅` needs only
`prob_nonneg`, `sum_prob_eq_one`, and `consistent` (`ineq_nonneg` is vacuous); its
`multilinearMomentMap` matches `μ.prob` on non-trivial mixed juntas. -/
example :
    ∃ μ : SheraliAdams.LocalDistribution (∅ : Set (MvPolynomial (Fin 2) ℚ)) 2,
      μ.toPseudoExpectation.toLinearMap (SheraliAdams.juntaPoly {0} {1}) = (1 / 4 : ℚ) ∧
      ¬ SheraliAdams.RefutableInDegree (∅ : Set (MvPolynomial (Fin 2) ℚ))
        (SOS.Psatz.booleanAxioms (Fin 2) ℚ) 2 := by
  let prob : ∀ U : Finset (Fin 2), #U ≤ 2 → (↥U → Bool) → ℚ :=
    fun U _ _ => (2 ^ #U : ℚ)⁻¹
  let μ : SheraliAdams.LocalDistribution (∅ : Set (MvPolynomial (Fin 2) ℚ)) 2 :=
    { prob := prob
      prob_nonneg := fun _ _ _ => by dsimp only [prob]; positivity
      sum_prob_eq_one := fun U _ => by
        dsimp only [prob]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀]
        positivity
      consistent := fun {U V} _ _ hUV z => by
        dsimp only [prob]
        have hsub : U.card ≤ V.card := Finset.card_le_card hUV
        have hfib : (Finset.univ.filter fun y : ↥V → Bool =>
              ∀ u : ↥U, y ⟨u.val, hUV u.property⟩ = z u).card =
            2 ^ (V.card - U.card) := by
          let e : ↥(Finset.univ.filter fun y : ↥V → Bool =>
                ∀ u : ↥U, y ⟨u.val, hUV u.property⟩ = z u) ≃
              (↥(V \ U) → Bool) :=
            { toFun := fun y v => y.val ⟨v.val, Finset.sdiff_subset v.property⟩
              invFun := fun g =>
                ⟨fun v => if hv : v.val ∈ U then z ⟨v.val, hv⟩ else
                    g ⟨v.val, Finset.mem_sdiff.2 ⟨v.property, hv⟩⟩,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u => by simp [u.property]⟩⟩
              left_inv := fun y => Subtype.ext (funext fun v => by
                by_cases hv : v.val ∈ U
                · simpa [hv] using ((Finset.mem_filter.1 y.property).2 ⟨v.val, hv⟩).symm
                · simp [hv])
              right_inv := fun g => funext fun v => by
                simp [(Finset.mem_sdiff.1 v.property).2] }
          rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_bool, Finset.card_sdiff_of_subset hUV]
        rw [Finset.sum_const, hfib, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
        rw [← pow_add, Nat.sub_add_cancel hsub]
      ineq_nonneg := fun _ _ _ _ hf => False.elim hf }
  refine ⟨μ, ?_, μ.toPseudoExpectation.not_refutableInDegree⟩
  rw [μ.toPseudoExpectation_toLinearMap,
    μ.multilinearMomentMap_juntaPoly (by decide) (by decide)]
  have hcard2 : #({0} ∪ {1} : Finset (Fin 2)) = 2 := by decide
  norm_num [μ, prob, hcard2]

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
    (Cslib.Multigraph.le_minBalancedCut_iff ends).2 fun S hne h1 h2 =>
      Nat.cast_le.2 (by
        revert S hne h1 h2
        decide)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle := SOS.Psatz.minBalancedCut_le_of_tseitinFormula hG (by decide) hdeg h
    have h0 : (2 : ℕ∞) ≤ 0 := by simpa using hcut.trans hle
    exact absurd h0 (by decide)
  · have hle := SheraliAdams.minBalancedCut_le_of_tseitinFormula hG (by decide) hdeg h
    have h0 : (2 : ℕ∞) ≤ 0 := by simpa using hcut.trans hle
    exact absurd h0 (by decide)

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
end

/-! ## Logics/Propositional/Algebraic/LovaszSchrijver.lean -/

section
namespace CslibFrontierTests.LovaszSchrijver

open Cslib.Logic.PL MvPolynomial Finset

/-! ## Concrete `boxLift ⊊ LS ⊊ LS_+` and half-cube corner rank `= n` witnesses -/

example :
    LS.InRound .ls (halfCubeCornerSysPolys (R := ℝ) 2) 2 (-1) ∧
      ¬ LS.InRound .lsPlus (halfCubeCornerSysPolys (R := ℝ) 2) 1 (-1) ∧
      ¬ LS.InRound .lsPlus (halfCubeCornerSysPolys (R := ℝ) 2) 0 (-1) :=
  ⟨(halfCubeCornerSysPolys_rank_exact_n (R := ℝ) (k := .ls) rfl 2).1,
    (halfCubeCornerSysPolys_rank_exact_n (R := ℝ) (k := .lsPlus) rfl 2).2 1 (by omega),
    (halfCubeCornerSysPolys_rank_exact_n (R := ℝ) (k := .lsPlus) rfl 2).2 0 (by omega)⟩

example :
    LS.InRound .ls (halfCubeCornerSysPolys (R := ℤ) 1) 1 (-1) ∧
      ¬ ∃ s, LS.RefutableInSize .boxLift (halfCubeCornerSysPolys (R := ℚ) 1) s :=
  ⟨halfCubeCornerSysPolys_inRound (R := ℤ) (k := .ls) rfl 1,
    halfCubeCornerSysPolys_not_refutable_boxLift (R := ℚ) (by omega)⟩

/-! ## Resolution simulation and completeness over `ℤ` and `ℝ` -/

example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    ∃ s, LS.RefutableInSize .ls (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial (Fin 1) ℤ)) s := by
  intro φ
  refine (LS.exists_refutableInSize_iff_not_satisfiable (R := ℤ) (k := .ls) rfl φ).2 ?_
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have h1 := hσ [(0, true)] (by simp [φ])
  have h2 := hσ [(0, false)] (by simp [φ])
  simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at h1 h2
  cases hσ0 : σ 0 <;> simp_all

example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    DynamicPsatz.RefutableInDegree
      (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial (Fin 1) ℝ))
      (SOS.Psatz.booleanAxioms (Fin 1) ℝ) 2 := by
  intro φ
  refine (DynamicPsatz.refutableInDegree_two_iff_not_satisfiable (R := ℝ) φ).2 ?_
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have h1 := hσ [(0, true)] (by simp [φ])
  have h2 := hσ [(0, false)] (by simp [φ])
  simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at h1 h2
  cases hσ0 : σ 0 <;> simp_all

/-! ## Dynamic vs. Static Positivstellensatz separation and `Ω(n)` Tseitin bound -/

example :
    ∃ I : Set (MvPolynomial (Fin 2) ℤ),
      DynamicPsatz.RefutableInDegree I ∅ 2 ∧ ¬ SOS.Psatz.RefutableInDegree I ∅ 2 :=
  DynamicPsatz.exists_dynamicPsatz_two_and_not_static_two (R := ℤ)

example :
    ∃ I : Set (MvPolynomial (Fin 2) ℝ),
      DynamicPsatz.RefutableInDegree I ∅ 2 ∧ ¬ SOS.Psatz.RefutableInDegree I ∅ 2 :=
  DynamicPsatz.exists_dynamicPsatz_two_and_not_static_two (R := ℝ)

example :
    ∃ m ≤ 120 * 2, ∃ P : ParitySystem (Fin m),
      P.length = 2 ∧ (∀ e ∈ P, #e.vars ≤ 120) ∧ (∀ a, ¬ P.Holds a) ∧
      ∀ d : ℕ, DynamicPsatz.FormalRefutable
        (∅ : Set (MvPolynomial (Fin m) ℝ)) {g | g ∈ P.toPolys ℝ} d → 2 ≤ 18000 * d := by
  obtain ⟨m, hm, P, hlen, hvars, hunsat, hb⟩ :=
    DynamicPsatz.exists_forall_dynamicPsatz_formalRefutable_le 2 (by omega)
  exact ⟨m, hm, P, hlen, hvars, hunsat, hb ℝ⟩

/-! ## `PHP^4_3` (`LS_+` round `1` vs `LS` rank `≥ 2`) -/

example :
    LS.InRound .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole 4 3) :
        Set (MvPolynomial (Fin 4 × Fin 3) ℝ)) 1 (-1) ∧
      LS.RefutableInSize .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole 4 3) :
        Set (MvPolynomial (Fin 4 × Fin 3) ℝ)) (6 * (3 + 1) * (4 + 1) ^ 2) ∧
      ¬ LS.InRound .ls (SOS.Psatz.cnfIneqs (CNF.pigeonhole 4 3) :
        Set (MvPolynomial (Fin 4 × Fin 3) ℝ)) 1 (-1) :=
  ⟨pigeonhole_inRound_lsPlus_one (R := ℝ) (by omega),
    pigeonhole_lsPlus_refutableInSize (R := ℝ) (by omega),
    pigeonhole_ls_rank_ge (n := 3) (by omega) (R := ℝ) (by omega)⟩

end CslibFrontierTests.LovaszSchrijver
end

/-! ## Logics/Propositional/Algebraic/SumOfSquares/GraphIsomorphism.lean -/

section
namespace CslibFrontierTests.GraphIsomorphism

open Finset SimpleGraph Cslib.Logic.PL Cslib.Logic.PL.SheraliAdams Cslib.Logic.FO FirstOrder
  Language

/-! ### 1. Small concrete graphs: `K₃`, `P₃`, `K₂` -/

/-- `K₃` is isomorphic to itself, so `(SOS.Psatz.boxIneqs _ R, isoEqs K3 K3)` has a `{0, 1}`
solution and no Sherali–Adams refutation at any degree over `ℤ` or `ℚ`. -/
example (d : ℕ) :
    let K3 : SimpleGraph (Fin 3) := ⊤
    (∃ x : Fin 3 × Fin 3 → ℚ,
      (∀ f ∈ SOS.Psatz.boxIneqs (Fin 3 × Fin 3) ℚ, 0 ≤ MvPolynomial.eval x f) ∧
      (∀ g ∈ isoEqs (R := ℚ) K3 K3, MvPolynomial.eval x g = 0)) ∧
    (∃ x : Fin 3 × Fin 3 → ZMod 2,
      ∀ g ∈ isoQuadEqs (R := ZMod 2) K3 K3, MvPolynomial.eval x g = 0) ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (Fin 3 × Fin 3) ℤ) (isoEqs (R := ℤ) K3 K3) d ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (Fin 3 × Fin 3) ℚ) (isoEqs (R := ℚ) K3 K3) d := by
  intro K3
  refine ⟨exists_eval_isoEqs_iff.2 ⟨SimpleGraph.Iso.refl⟩,
    exists_eval_isoQuadEqs_iff.2 ⟨SimpleGraph.Iso.refl⟩,
    (Iso.isoPseudoExpectation (R := ℤ) SimpleGraph.Iso.refl d).not_refutableInDegree,
    (Iso.isoPseudoExpectation (R := ℚ) SimpleGraph.Iso.refl d).not_refutableInDegree⟩

/-- Ordinary-`import` client check of `Iso.isoPseudoExpectation_toLinearMap` and
`wlQuadPseudoExpectation_toLinearMap_eq`. -/
example (d : ℕ) (p : MvPolynomial (Fin 3 × Fin 3) ℚ) :
    let K3 : SimpleGraph (Fin 3) := ⊤
    (Iso.isoPseudoExpectation (R := ℚ) (SimpleGraph.Iso.refl (G := K3)) d).toLinearMap
        (MvPolynomial.X (0, 0)) = 1 ∧
      (wlQuadPseudoExpectation (R := ℚ) (k := 1) (G := K3) (H := K3)
        (fun _ => rfl)).toLinearMap p =
        (wlPseudoExpectation (R := ℚ) (k := 1) (G := K3) (H := K3)
          (fun _ => rfl)).toLinearMap p := by
  intro K3
  refine ⟨?_, congrArg (fun f => f p) (wlQuadPseudoExpectation_toLinearMap_eq (fun _ => rfl))⟩
  simp only [Iso.isoPseudoExpectation_toLinearMap, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X,
    isoEval_apply, RelIso.refl_apply, ↓reduceIte]

/-- Concrete degree-`1` static Sherali–Adams refutation of `K₃` vs `P₃` over `ℚ` (and hence
non-isomorphism `IsEmpty (K3 ≃g P3)`). -/
example :
    let K3 : SimpleGraph (Fin 3) := ⊤
    let P3 : SimpleGraph (Fin 3) :=
      { Adj := fun u v =>
          (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
        symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> tauto⟩
        loopless := ⟨fun v h => by fin_cases v <;> simp at h⟩ }
    RefutableInDegree (SOS.Psatz.boxIneqs (Fin 3 × Fin 3) ℚ) (isoEqs (R := ℚ) K3 P3) 1 ∧
    IsEmpty (K3 ≃g P3) := by
  intro K3 P3
  have hcard_eq : ∀ (P : Fin 3 → Prop) [DecidablePred P] (S : Finset (Fin 3)),
      (∀ x, P x ↔ x ∈ S) → #(Finset.univ.filter P) = #S := fun P _ S hS =>
    congrArg Finset.card (by ext x; simpa only [mem_filter, mem_univ, true_and] using hS x)
  have href := refutableInDegree_one_iso_of_edgeCount_ne (R := ℚ) K3 P3 (by
    have hK : (∑ v : Fin 3, #(Finset.univ.filter (K3.Adj v))) = 6 := by
      rw [Fin.sum_univ_three,
        hcard_eq _ ({1, 2} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide),
        hcard_eq _ ({0, 2} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide),
        hcard_eq _ ({0, 1} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide)]
      decide
    have hP : (∑ w : Fin 3, #(Finset.univ.filter (P3.Adj w))) = 4 := by
      rw [Fin.sum_univ_three,
        hcard_eq _ ({1} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide),
        hcard_eq _ ({0, 2} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide),
        hcard_eq _ ({1} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide)]
      decide
    refine ne_of_eq_of_ne ?_ (ne_of_ne_of_eq (by decide : (6 : ℕ) ≠ 4) ?_)
    · exact (Finset.sum_congr rfl fun v _ => congrArg Finset.card (by ext x; simp)).trans hK
    · exact ((Finset.sum_congr rfl fun w _ => congrArg Finset.card (by ext x; simp)).trans hP).symm)
  exact ⟨href, isEmpty_iso_of_refutableInDegree_iso href⟩

/-- Concrete degree-`1` static Sherali–Adams refutation of `K₂` vs `K₃` over `ℚ` via vertex-count
mismatch. -/
example :
    RefutableInDegree (SOS.Psatz.boxIneqs (Fin 2 × Fin 3) ℚ)
      (isoEqs (R := ℚ) (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3))) 1 :=
  refutableInDegree_one_iso_of_card_ne (R := ℚ) (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3))
    (by decide)

/-! ### 2. Concrete non-isomorphic `1`-WL-equivalent pair: `C₆` vs `K₃ ⊔ K₃` -/

private def C6 : SimpleGraph (Fin 6) where
  Adj u v := (u + 1 = v) ∨ (v + 1 = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by fin_cases v <;> simp at h⟩

private def TwoK3 : SimpleGraph (Fin 2 × Fin 3) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private def c6BaseFun : Fin 6 → Fin 2 × Fin 3
  | 0 => (0, 0) | 1 => (0, 1) | 5 => (0, 2)
  | 2 => (1, 0) | 3 => (1, 1) | 4 => (1, 2)

private lemma c6_twoK3_bij_neighbor (u : Fin 6) (w : Fin 2 × Fin 3) :
    ∃ f : Fin 6 ≃ Fin 2 × Fin 3, f u = w ∧ ∀ v : Fin 6, C6.Adj u v ↔ TwoK3.Adj w (f v) := by
  have hf0_bij : Function.Bijective c6BaseFun := by decide
  have hf0_adj : ∀ x : Fin 6, C6.Adj 0 x ↔ TwoK3.Adj (0, 0) (c6BaseFun x) := by
    dsimp [C6, TwoK3]
    decide
  have hrot_adj : ∀ u' x y : Fin 6, C6.Adj (x + u') (y + u') ↔ C6.Adj x y := by
    dsimp [C6]
    decide
  have haut_adj : ∀ (w' x y : Fin 2 × Fin 3),
      TwoK3.Adj (x.1 + w'.1, x.2 + w'.2) (y.1 + w'.1, y.2 + w'.2) ↔ TwoK3.Adj x y := by
    dsimp [TwoK3]
    decide
  let e0 : Fin 6 ≃ Fin 2 × Fin 3 := Equiv.ofBijective c6BaseFun hf0_bij
  let ew : Fin 2 × Fin 3 ≃ Fin 2 × Fin 3 :=
    Equiv.prodCongr (Equiv.addRight w.1) (Equiv.addRight w.2)
  refine ⟨((Equiv.addRight u).symm.trans e0).trans ew, ?_, ?_⟩
  · have h0 : (Equiv.addRight u).symm u = 0 := by simp
    change ((c6BaseFun ((Equiv.addRight u).symm u)).1 + w.1,
      (c6BaseFun ((Equiv.addRight u).symm u)).2 + w.2) = w
    rw [h0]
    simp [c6BaseFun]
  · intro v
    have h1 : C6.Adj u v ↔ C6.Adj 0 ((Equiv.addRight u).symm v) := by
      simpa using hrot_adj u 0 ((Equiv.addRight u).symm v)
    have h2 := haut_adj w (0, 0) (c6BaseFun ((Equiv.addRight u).symm v))
    have hw0 : ((0 : Fin 2) + w.1, (0 : Fin 3) + w.2) = w := by simp
    rw [hw0] at h2
    change C6.Adj u v ↔ TwoK3.Adj w
      ((c6BaseFun ((Equiv.addRight u).symm v)).1 + w.1,
        (c6BaseFun ((Equiv.addRight u).symm v)).2 + w.2)
    rw [h1, hf0_adj, ← h2]

private lemma c6_twoK3_bijPebbleWinsForever :
    (letI := C6.structure
     letI := TwoK3.structure
     BijPebbleWinsForever Language.graph (k := 2) ∅
       (fun _ : Fin 2 => (0 : Fin 6)) (fun _ : Fin 2 => ((0, 0) : Fin 2 × Fin 3))) := by
  let := C6.structure
  let := TwoK3.structure
  refine genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.2
    ⟨fun S a b => PartialIsoOn Language.graph S a b, ⟨fun h => h, ?_⟩, partialIsoOn_empty _ _⟩
  intro S a b _ i
  let j : Fin 2 := 1 - i
  have hjne : j ≠ i := by fin_cases i <;> decide
  have hfin2 : ∀ x : Fin 2, x = i ∨ x = j := fun x => by fin_cases i <;> fin_cases x <;> decide
  by_cases hother : j ∈ S
  · obtain ⟨f, hfu, hfadj⟩ := c6_twoK3_bij_neighbor (a j) (b j)
    refine ⟨f, fun c => ⟨fun x _ y _ => ?_, fun {l} R g _ => ?_⟩⟩
    · rcases hfin2 x with rfl | rfl <;> rcases hfin2 y with rfl | rfl
      · simp
      · simp only [Function.update_self, Function.update_of_ne hjne]
        rw [← hfu]
        exact eq_comm.trans (f.injective.eq_iff.symm.trans eq_comm)
      · simp only [Function.update_self, Function.update_of_ne hjne]
        rw [← hfu]
        exact f.injective.eq_iff.symm
      · simp
    · match l, R with
      | 2, .adj =>
        change C6.Adj (Function.update a i c (g 0)) (Function.update a i c (g 1)) ↔
          TwoK3.Adj (Function.update b i (f c) (g 0)) (Function.update b i (f c) (g 1))
        rcases hfin2 (g 0) with h0 | h0 <;> rcases hfin2 (g 1) with h1 | h1 <;>
          simp only [h0, h1, Function.update_self, Function.update_of_ne hjne]
        · exact iff_of_false C6.irrefl TwoK3.irrefl
        · rw [C6.adj_comm, TwoK3.adj_comm]
          exact hfadj c
        · exact hfadj c
        · exact iff_of_false C6.irrefl TwoK3.irrefl
  · let e0 : Fin 6 ≃ Fin 2 × Fin 3 := Equiv.ofBijective c6BaseFun (by decide)
    refine ⟨e0, fun c => ?_⟩
    have hSsub : insert i S = {i} := by
      ext x
      rcases hfin2 x with rfl | rfl
      · simp
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hjne, false_or, iff_false]
        exact hother
    rw [hSsub]
    refine ⟨fun x hx y hy => ?_, fun {l} R g hg => ?_⟩
    · simp only [Set.mem_singleton_iff] at hx hy
      subst hx hy
      simp
    · match l, R with
      | 2, .adj =>
        have h0 : g 0 = i := by simpa using hg 0
        have h1 : g 1 = i := by simpa using hg 1
        change C6.Adj (Function.update a i c (g 0)) (Function.update a i c (g 1)) ↔
          TwoK3.Adj (Function.update b i (e0 c) (g 0)) (Function.update b i (e0 c) (g 1))
        rw [h0, h1]
        exact iff_of_false C6.irrefl TwoK3.irrefl

/-- `C₆` (on `Fin 6`) and `K₃ ⊔ K₃` (on `Fin 2 × Fin 3`) are non-isomorphic (`K₃ ⊔ K₃` has a
triangle while `C₆` is triangle-free), yet Duplicator wins the infinite `2`-pebble bijective game
from `∅`, ruling out degree-`1` Sherali–Adams refutations for `isoEqs` and degree-`2` refutations
for `isoQuadEqs` over both `ℤ` and `ℚ`. -/
example :
    IsEmpty (C6 ≃g TwoK3) ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℤ) (isoEqs (R := ℤ) C6 TwoK3) 1 ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℚ) (isoEqs (R := ℚ) C6 TwoK3) 1 ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℤ) (isoQuadEqs (R := ℤ) C6 TwoK3) 2 := by
  have hnoiso : IsEmpty (C6 ≃g TwoK3) := ⟨fun e => by
    have h01 : TwoK3.Adj (0, 0) (0, 1) := by dsimp [TwoK3]; decide
    have h12 : TwoK3.Adj (0, 1) (0, 2) := by dsimp [TwoK3]; decide
    have h02 : TwoK3.Adj (0, 0) (0, 2) := by dsimp [TwoK3]; decide
    have hnotri : ∀ a b c : Fin 6, ¬ (C6.Adj a b ∧ C6.Adj b c ∧ C6.Adj a c) := by
      dsimp [C6]
      decide
    exact hnotri _ _ _
      ⟨e.symm.map_adj_iff.2 h01, e.symm.map_adj_iff.2 h12, e.symm.map_adj_iff.2 h02⟩⟩
  exact ⟨hnoiso,
    not_refutableInDegree_iso_of_bijPebbleWinsForever (R := ℤ) c6_twoK3_bijPebbleWinsForever,
    not_refutableInDegree_iso_of_bijPebbleWinsForever (R := ℚ) c6_twoK3_bijPebbleWinsForever,
    not_refutableInDegree_isoQuad_of_bijPebbleWinsForever (R := ℤ) c6_twoK3_bijPebbleWinsForever⟩

/-! ### 3. Cai–Fürer–Immerman Sherali–Adams lower bound instantiations -/

/-- Unconditional Sherali–Adams degree lower bound on `cfiEven 2` vs `cfiOdd 2` over `ℤ` and `ℚ`,
together with `exists_nonisomorphic_not_refutableInDegree_iso 3` and
`exists_nonisomorphic_linear_degree_not_refutableInDegree_iso`. -/
example :
    IsEmpty (cfiEven 2 ≃g cfiOdd 2) ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℤ)
        (isoEqs (R := ℤ) (cfiEven 2) (cfiOdd 2)) 2 ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℚ)
        (isoEqs (R := ℚ) (cfiEven 2) (cfiOdd 2)) 2 ∧
    (∃ (G H : SimpleGraph (Fin (14 * (2 * 3 + 3) ^ 2))),
      IsEmpty (G ≃g H) ∧
      ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℤ) (isoEqs (R := ℤ) G H) 3) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ (N : ℕ) (G H : SimpleGraph (Fin N)),
      100 ≤ N ∧ IsEmpty (G ≃g H) ∧
      ¬ RefutableInDegree (SOS.Psatz.boxIneqs (Fin N × Fin N) ℤ)
          (isoEqs (R := ℤ) G H) ⌊c * (N : ℝ)⌋₊) := by
  obtain ⟨G, H, hne, _, hnr⟩ := exists_nonisomorphic_not_refutableInDegree_iso 3
  obtain ⟨c, hc, hlin⟩ := exists_nonisomorphic_linear_degree_not_refutableInDegree_iso
  obtain ⟨N, G', H', hN, hne', _, hnr'⟩ := hlin 100
  exact ⟨isEmpty_iso_cfiEven_cfiOdd 2,
    not_refutableInDegree_iso_cfiEven_cfiOdd (R := ℤ) 2,
    not_refutableInDegree_iso_cfiEven_cfiOdd (R := ℚ) 2,
    ⟨G, H, hne, hnr ℤ⟩,
    ⟨c, hc, N, G', H', hN, hne', hnr' ℤ⟩⟩

end CslibFrontierTests.GraphIsomorphism
end

/-! ## Logics/Propositional/Algebraic/SumOfSquares/ThreeXORSeparation.lean -/

section
namespace CslibFrontierTests.ThreeXORSeparation

open Finset Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-! ### 1. Concrete 3-uniform boundary expander (`m = 2, n = 4`, `r = 2`) -/

/-- `{0, 1, 2}` and `{0, 1, 3}` form a concrete `(2, 1/2)` unique-boundary expander on `4`
variables (`#∂₁({0}) = 3`, `#∂₁({1}) = 3`, `#∂₁({0, 1}) = 2`), yielding a concrete 8-clause
3-CNF with `¬ Derives 0 ∅ true` and `¬ SOS.RefutableInDegree _ 0` over `ℚ`. -/
example :
    let H : Fin 2 → Finset (Fin 4) := ![{0, 1, 2}, {0, 1, 3}]
    let b : Fin 2 → Bool := ![false, true]
    (∀ e, #(H e) = 3) ∧
    IsBoundaryExpander H 2 ∧
    (xorCNF H b).length = 8 ∧
    (∀ c ∈ xorCNF H b, c.length = 3) ∧
    ¬ (xorParitySystem H b).Derives 0 ∅ true ∧
    ¬ SOS.RefutableInDegree ((xorParitySystem H b).toPolys ℚ) 0 := by
  intro H b
  have hk : ∀ e : Fin 2, #(H e) = 3 := by decide
  have hExp : IsBoundaryExpander H 2 := by
    intro S hS1 _
    have hcases : S = {0} ∨ S = {1} ∨ S = {0, 1} := by
      revert S hS1; decide
    rcases hcases with rfl | rfl | rfl <;> decide
  exact ⟨hk, hExp, length_xorCNF_eq_four_mul hk b, fun c hc => length_of_mem_xorCNF hk b hc,
    not_derives_xorParitySystem_empty_true hExp (by decide) (by decide) b,
    not_sos_refutableInDegree_xorParitySystem (R := ℚ) hExp (by decide) (by decide) b⟩

/-! ### 2. Concrete unsatisfiable 3-XOR CNF & `NS(ZMod 2)` refutation witness -/

/-- Two identical 3-variable parity equations with opposite right-hand sides (`x₀ ⊕ x₁ ⊕ x₂ = 0`
and `x₀ ⊕ x₁ ⊕ x₂ = 1`) give an unsatisfiable 8-clause 3-CNF admitting an explicit `NS(ZMod 2)`
refutation of degree `≤ 3` and size `≤ 64`. -/
example :
    let H : Fin 2 → Finset (Fin 3) := fun _ => {0, 1, 2}
    let b : Fin 2 → Bool := ![false, true]
    ¬ (xorCNF H b).Satisfiable ∧
    NS.RefutableInDegree ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin 3) (ZMod 2)) 3 ∧
    NS.RefutableInSize ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin 3) (ZMod 2)) 64 := by
  intro H b
  have hk : ∀ e : Fin 2, #(H e) = 3 := by decide
  have hAT : ∀ v : Fin 3, ∑ e : Fin 2, (if v ∈ H e then (1 : ZMod 2) else 0) = 0 := by decide
  have hbs : ∑ e : Fin 2, (if b e then (1 : ZMod 2) else 0) = 1 := by decide
  obtain ⟨P, hP, hsz, hdeg⟩ :=
    exists_ns_refutation_xorCNF_of_charP_two (R := ZMod 2) hk hAT hbs
  refine ⟨?_, ⟨P, hP, hdeg⟩, ⟨P, hP, hsz⟩⟩
  rintro ⟨a, ha⟩
  have hholds := (eval_xorCNF_eq_true_iff H b a).1 ha
  have h0 := hholds ⟨{0, 1, 2}, false⟩ (List.mem_ofFn.2 ⟨0, rfl⟩)
  have h1 := hholds ⟨{0, 1, 2}, true⟩ (List.mem_ofFn.2 ⟨1, rfl⟩)
  exact Bool.false_ne_true (h0.symm.trans h1)

/-! ### 3. Master separation instantiation at `n = 2 ^ 48` over `ZMod 2`, `ℚ`, and `ℝ` -/

/-- Non-vacuous instantiation of `exists_unsat_rhs_of_lt` (`3 < 4`) and
`exists_threeXOR_ns_pc_vs_sos_separation` at `n = 2 ^ 48` over `ZMod 2`, `ℚ`, and `ℝ`. -/
example :
    (∃ b : Fin 4 → Bool,
      ¬ ∃ a : Fin 3 → Bool,
        (xorParitySystem (fun _ : Fin 4 => ({0, 1, 2} : Finset (Fin 3))) b).Holds a) ∧
    ∃ (H : Fin (2 ^ 48 + 1) → Finset (Fin (2 ^ 48))) (b : Fin (2 ^ 48 + 1) → Bool),
      (∀ e, #(H e) = 3) ∧
      (xorCNF H b).length = 4 * (2 ^ 48 + 1) ∧
      ¬ (xorCNF H b).Satisfiable ∧
      (¬ ∃ a : Fin (2 ^ 48) → Bool, (xorParitySystem H b).Holds a) ∧
      (∃ P,
        NS.IsProof ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin (2 ^ 48)) (ZMod 2)) P 1 ∧
        NS.degree ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin (2 ^ 48)) (ZMod 2)) P ≤ 3 ∧
        NS.size ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin (2 ^ 48)) (ZMod 2)) P ≤
          32 * (2 ^ 48 + 1)) ∧
      (∃ ls,
        PC.IsProof ((xorCNF H b).toBoolPolys (ZMod 2) ++ boolAxioms (Fin (2 ^ 48)) (ZMod 2)) ls ∧
        1 ∈ ls ∧ PC.degree ls ≤ 3 ∧
        PC.size ls ≤ (32 * (2 ^ 48 + 1)) ^ 2 + 4 * (32 * (2 ^ 48 + 1))) ∧
      ¬ SOS.RefutableInDegree ((xorParitySystem H b).toPolys ℝ) 4 ∧
      ¬ SOS.Psatz.RefutableInDegree
          (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin (2 ^ 48)) ℚ))
          (SOS.Psatz.booleanAxioms (Fin (2 ^ 48)) ℚ) 1 := by
  obtain ⟨b₀, -, hunsat₀, -, -⟩ :=
    exists_unsat_rhs_of_lt (by decide : 3 < 4) (fun _ : Fin 4 => ({0, 1, 2} : Finset (Fin 3)))
  obtain ⟨H, b, hk, hlen, -, hφ_unsat, hP_unsat, hns, hpc, hsos, hpsatz⟩ :=
    exists_threeXOR_ns_pc_vs_sos_separation (2 ^ 48) le_rfl
  obtain ⟨Q, hQ, hQdeg, hQsz⟩ := hns (ZMod 2)
  obtain ⟨ls, hls, h1, hls_deg, hls_sz⟩ := hpc (ZMod 2)
  exact ⟨⟨b₀, hunsat₀⟩, H, b, hk, hlen, hφ_unsat, hP_unsat,
    ⟨Q, hQ, hQdeg, hQsz⟩, ⟨ls, hls, h1, hls_deg, hls_sz⟩, hsos ℝ, hpsatz ℚ⟩

end CslibFrontierTests.ThreeXORSeparation
end
