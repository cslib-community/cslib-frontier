/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (finite-field BMS depth-4 PIT non-vacuity tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.FiniteFieldBMSDepthFour
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Concrete Non-Vacuity Tests for Finite-Field BMS Depth-4 PIT and Modular Exponentiation

Verifies computability, nontrivial finite-field witnesses across prime fields (`ZMod 2`, `ZMod 5`,
`ZMod 7`, `ZMod 17`, `ZMod 65537`), concrete `WordRAM` execution traces of `modPowCode` (including
`powMod` boundary cases `m = 0`, `m = 1`, and `m = 17`), and strictly standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) for all headline theorems of
`CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.FiniteFieldBMSDepthFour`.
-/

public section

namespace CslibFrontierTests.FiniteFieldBMSDepthFour

open Cslib.Circuits.Arithmetic Cslib.Algorithms.WordRAM.BMSModPow Finset MvPolynomial

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### 1. Computable Checks of `bmsSparseShift`, `bmsFieldPoint`, and `modPowCode` -/

/-- Concrete computable evaluation of `bmsSparseShift` and `bmsFieldPoint` over `ZMod 17`. -/
theorem bmsFieldPoint_zmod17_example :
    let a : Fin 3 → ZMod 17 := bmsSparseShift 3 1 ![1] ![4]
    bmsFieldPoint 3 2 a (2 : ZMod 17) ![3, 5] 0 = 8 ∧
    bmsFieldPoint 3 2 a (2 : ZMod 17) ![3, 5] 1 = 16 ∧
    bmsFieldPoint 3 2 a (2 : ZMod 17) ![3, 5] 2 = 9 := by
  decide

/-- Concrete `WordRAM` interpreter check (`Code.eval`) of `modPowCode` on `3 ^ 13 % 17 = 12`
at word width `w = 10` (`17 ^ 2 = 289 < 1024 = 2 ^ 10`). -/
theorem modPowCode_eval_example :
    ((modPowCode.eval 10 10 (.init [3, 13, 17])).map fun yn => yn.fst.regs 0) = some 12 := by
  decide

/-- Concrete `WordRAM` interpreter checks of `modPowCode` at the `powMod` boundary moduli:
`m = 0` returns `1 = powMod 0 7 5` and `m = 1` returns `0 = powMod 1 7 5`. -/
theorem modPowCode_eval_boundaries :
    ((modPowCode.eval 10 10 (.init [7, 5, 0])).map fun yn => yn.fst.regs 0) = some 1 ∧
    ((modPowCode.eval 10 10 (.init [7, 5, 1])).map fun yn => yn.fst.regs 0) = some 0 := by
  decide

/-! ### 2. Non-Vacuity Witnesses for All-Char Jacobian, Perron, and Positive-Char Obstructions -/

/-- Concrete `ZMod 2` witness exercising `exists_jacobian_minor_ne_zero_imp_algebraicIndependent`
on `g = ![X 0 + X 1 ^ 2, X 1]`, whose `2 × 2` Jacobian determinant is `1 ≠ 0` in `ZMod 2`. -/
theorem witness_charTwo_jacobian_soundness :
    AlgebraicIndependent (ZMod 2)
      (![X 0 + X 1 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)) := by
  refine exists_jacobian_minor_ne_zero_imp_algebraicIndependent _ ⟨Function.Embedding.refl _, ?_⟩
  have hdet :
      ((jacobianMatrix (![X 0 + X 1 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod 2))).submatrix
        id (Function.Embedding.refl _)).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, Function.Embedding.refl_apply, jacobianMatrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, pderiv_X, pderiv_pow,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  rw [hdet]
  exact one_ne_zero

/-- Concrete Perron-threshold witness over `ZMod 5` (`r = 2, m = 2, 2 ^ 2 = 4 < 5`). -/
theorem witness_perron_zmod5 :
    AlgebraicIndependent (ZMod 5)
      (![X 0 ^ 2 + X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod 5)) ↔
    ∃ c : Fin 2 ↪ Fin 2,
      ((jacobianMatrix (![X 0 ^ 2 + X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod 5))).submatrix
        id c).det ≠ 0 := by
  refine algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP_gt
    (p := 5) (r := 2) (by decide) (Or.inr (by decide)) _ fun a => ?_
  fin_cases a
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left 2 (totalDegree_X_le (0 : Fin 2))).trans (by omega))
    · exact (totalDegree_X_le (1 : Fin 2)).trans (by omega)
  · exact (totalDegree_X_le (1 : Fin 2)).trans (by omega)

/-- Concrete non-vacuity check of `koszul_jacobian_wedge_obstruction_charP` at `p = 2`. -/
theorem witness_koszul_charTwo :
    let g : Fin 2 → MvPolynomial (Fin 3) (ZMod 2) := ![X 0 ^ 2 + X 2, X 1 ^ 2 + X 2]
    Irreducible (g 0) ∧ Irreducible (g 1) ∧ AlgebraicIndependent (ZMod 2) g ∧
      ∀ c : Fin 2 ↪ Fin 3, ((jacobianMatrix g).submatrix id c).det = 0 :=
  koszul_jacobian_wedge_obstruction_charP 2

/-- Concrete non-vacuity check of `naive_char_gt_deg_refuted_mod_five`. -/
theorem witness_naive_mod_five :
    let g : Fin 3 → MvPolynomial (Fin 3) (ZMod 5) :=
      ![X 1 * X 2, X 0 * X 2 ^ 2, X 0 ^ 2 * X 1]
    (∀ a : Fin 3, (g a).totalDegree ≤ 3) ∧ AlgebraicIndependent (ZMod 5) g ∧
      (jacobianMatrix g).det = 0 :=
  naive_char_gt_deg_refuted_mod_five

/-! ### 3. Nontrivial Finite-Field BMS Hitting-Set & Lower-Bound Witnesses -/

/-- Nontrivial finite-field BMS witness over `ZMod 7` (`n = 4`, `r = 2`, `R = 1`, `m = 3 > R`,
`d = 2`, grids of sizes `2, 4, 5`):
- `bottom = ![u, u ^ 2, u + 1]` where `u = X 0 + X 1 + X 2 + X 3` has `m = 3 > 1 = R` bottom
  polynomials whose algebraic rank is genuinely bounded by `R = 1` (not by `m ≤ R`);
- `f = u ^ 4 + u * (u + 1)` has total degree `4 = r * d`;
- BOTH conjuncts of `isHittingSet_bmsFiniteFieldHittingSet` hold with certified cardinality
  `H.card ≤ 240 < 625 = (r * d + 1) ^ n < 2401 = |ZMod 7| ^ 4`, strictly beating the
  Schwartz–Zippel grid. -/
theorem witness_bms_zmod7_beats_schwartz_zippel :
    let T_shift : Finset (ZMod 7) := {0, 1}
    let T_param : Finset (ZMod 7) := {0, 1, 2, 3}
    let T_eval : Finset (ZMod 7) := {0, 1, 2, 3, 4}
    let H := bmsFiniteFieldHittingSet (ZMod 7) 4 2 1 T_shift T_param T_eval
    let u : MvPolynomial (Fin 4) (ZMod 7) := X 0 + X 1 + X 2 + X 3
    let f : MvPolynomial (Fin 4) (ZMod 7) := u ^ 4 + u * (u + 1)
    f ∈ BoundedAlgRankDepthFourSet (ZMod 7) 4 2 1 3 2 ∧
    f ≠ 0 ∧
    (∃ pt ∈ H, MvPolynomial.eval pt f ≠ 0) ∧
    H.card ≤ 240 ∧
    H.card < (2 * 2 + 1) ^ 4 := by
  intro T_shift T_param T_eval H u f
  have hu_deg : u.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_X_le 3))
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_X_le 2))
    exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le 0) (totalDegree_X_le 1))
  have hdeg_bot : ∀ a : Fin 3,
      ((![u, u ^ 2, u + 1] : Fin 3 → MvPolynomial (Fin 4) (ZMod 7)) a).totalDegree ≤ 2 := by
    intro a
    fin_cases a
    · exact hu_deg.trans (by omega)
    · exact (totalDegree_pow u 2).trans (by omega)
    · exact (totalDegree_add u 1).trans (max_le (hu_deg.trans (by omega)) (by simp))
  have hdeg_top :
      (X (1 : Fin 3) ^ 2 + X 0 * X 2 : MvPolynomial (Fin 3) (ZMod 7)).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 2).trans
        ((Nat.mul_le_mul_left 2 (totalDegree_X_le (1 : Fin 3))).trans (by omega))
    · exact (totalDegree_mul _ _).trans
        (Nat.add_le_add (totalDegree_X_le (0 : Fin 3)) (totalDegree_X_le (2 : Fin 3)))
  have halg : ∀ S : Finset (Fin 3),
      AlgebraicIndependent (ZMod 7)
        (fun s : S => (![u, u ^ 2, u + 1] : Fin 3 → MvPolynomial (Fin 4) (ZMod 7)) s.val) →
      S.card ≤ 1 := by
    intro S hS
    let q : Fin 3 → Polynomial (ZMod 7) := ![Polynomial.X, Polynomial.X ^ 2, Polynomial.X + 1]
    let Φ : Polynomial (ZMod 7) →ₐ[ZMod 7] MvPolynomial (Fin 4) (ZMod 7) := Polynomial.aeval u
    have hq_ind : AlgebraicIndependent (ZMod 7) (fun s : S => q s.val) := by
      rw [algebraicIndependent_iff] at hS ⊢
      intro P hP
      apply hS P
      have hcomp : aeval (fun s : S => (![u, u ^ 2, u + 1] :
            Fin 3 → MvPolynomial (Fin 4) (ZMod 7)) s.val) P =
          Φ (aeval (fun s : S => q s.val) P) := by
        have hq_i (i : Fin 3) :
            (![u, u ^ 2, u + 1] : Fin 3 → MvPolynomial (Fin 4) (ZMod 7)) i = Φ (q i) := by
          fin_cases i <;> simp [Φ, q]
        rw [comp_aeval_apply]
        congr 2
        funext s
        exact hq_i s.val
      rw [hcomp, hP, map_zero]
    have htr := hq_ind.lift_cardinalMk_le_trdeg
    rw [Polynomial.trdeg_of_isDomain] at htr
    simp only [Cardinal.mk_fintype, Fintype.card_coe, Cardinal.lift_natCast, Cardinal.lift_one,
      Nat.cast_le_one] at htr
    exact htr
  have hmem : f ∈ BoundedAlgRankDepthFourSet (ZMod 7) 4 2 1 3 2 := by
    refine ⟨{
      bottom := ![u, u ^ 2, u + 1]
      topPoly := X 1 ^ 2 + X 0 * X 2
      bottom_deg_le := hdeg_bot
      top_deg_le := hdeg_top
      algRank_le := halg
    }, ?_⟩
    simp only [map_add, map_pow, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, f]
    ring
  have hf0 : f ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (![1, 0, 0, 0] : Fin 4 → ZMod 7)) h0
    simp only [f, u, map_add, map_pow, map_mul, map_one, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hev
    exact absurd hev (by decide)
  obtain ⟨hhit, hcard⟩ := isHittingSet_bmsFiniteFieldHittingSet (F := ZMod 7) (p := 7)
    (n := 4) (r := 2) (R := 1) (m := 3) (d := 2)
    (by decide) (by decide) (Or.inr (by decide))
    (T_shift := T_shift) (T_param := T_param) (T_eval := T_eval)
    (Or.inr (by decide)) (by decide) (by decide)
  have hcard240 : H.card ≤ 240 :=
    hcard.trans (by decide : 4 ^ (1 * (2 - 1)) * (T_shift.card + 1) ^ (1 * (2 - 1)) *
      T_param.card * T_eval.card ^ 1 ≤ 240)
  exact ⟨hmem, hf0, hhit f hmem hf0, hcard240, lt_of_le_of_lt hcard240 (by decide)⟩

/-- Nontrivial Heintz–Schnorr–Agrawal lower-bound witness over `ZMod 5` (`n = 3, r = 1, R = 1,
m = 3, d = 2`, hitting-set ceiling `1 * 1 * 3 * 3 ^ 1 = 9 < 10 = Nat.choose 5 2`):
takes `T` to be all `10` monomials of total degree `≤ 2 = r * d` in `3` variables, so the
synthesized nonzero polynomial `f ∉ BoundedAlgRankDepthFourSet (ZMod 5) 3 1 1 3 2` genuinely has
`f.totalDegree ≤ 2 = r * d` (ruling out any trivial degree obstruction). Also exercises the
`W = 0` empty-shift regime (`T_shift = ∅`). -/
theorem witness_hsa_lower_bound_zmod5_in_degree_cone :
    let T : Finset (Fin 3 →₀ ℕ) :=
      ((Fintype.piFinset fun _ : Fin 3 => Finset.range 3).filter
        fun α : Fin 3 → ℕ => α 0 + α 1 + α 2 ≤ 2).image Finsupp.equivFunOnFinite.symm
    ∃ f : MvPolynomial (Fin 3) (ZMod 5),
      f ≠ 0 ∧ f.support ⊆ T ∧ f.totalDegree ≤ 2 ∧
      f ∉ BoundedAlgRankDepthFourSet (ZMod 5) 3 1 1 3 2 := by
  intro T
  have hT_card : T.card = 10 := by
    rw [Finset.card_image_of_injective _ Finsupp.equivFunOnFinite.symm.injective]
    decide
  obtain ⟨f, hf0, hfT, hfnot⟩ := exists_notMem_boundedAlgRankDepthFourSet_of_card_lt
    (F := ZMod 5) (p := 5) (n := 3) (r := 1) (R := 1) (m := 3) (d := 2)
    (by decide) (by decide) (Or.inr (by decide))
    (T_shift := ∅) (T_param := {0, 1, 2}) (T_eval := {0, 1, 2})
    (Or.inl rfl) (by decide) (by decide) T (by rw [hT_card]; decide)
  have hf_deg : f.totalDegree ≤ 2 := by
    rw [totalDegree]
    refine Finset.sup_le fun μ hμ => ?_
    have hmem := hfT hμ
    simp only [T, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hmem
    obtain ⟨α, ⟨_, hα⟩, rfl⟩ := hmem
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    exact hα
  exact ⟨f, hf0, hfT, hf_deg, hfnot⟩

/-- Concrete parameter check for `ZMod 65537` (`n = 16, r = 2, R = 4, d = 100`) confirming
simultaneous satisfiability of all BMS finite-field hypotheses on a standard 16-bit prime field. -/
theorem witness_bms_zmod65537_params :
    2 ^ 4 < 65537 ∧ 4 * (2 - 1) < 65537 ∧ 16 ^ 4 ≤ 65537 ∧ 2 * 100 < 65537 := by
  decide

/-- Concrete non-vacuity witness for `modPow_computesInTime_bmsKronecker` at `p = 17, n = 4, R = 2`.
-/
theorem witness_wordRAM_bmsKronecker_zmod17 :
    ∃ steps,
      Cslib.WordRAM.Executes 10 (modPowCode.program 0) (.init [3, 2 * 4 ^ 1, 17])
        (3 ^ (2 * 4 ^ 1) % 17) steps ∧
      steps ≤ 32 * ((2 + 1) * (Nat.log 2 4 + 1) + 2) ∧
      ((3 ^ (2 * 4 ^ 1) % 17 : ℕ) : ZMod 17) = (3 : ZMod 17) ^ (2 * 4 ^ 1) :=
  modPow_computesInTime_bmsKronecker (n := 4) (R := 2) (p := 17) (s := 3) (w := 10)
    (by decide) (by decide) ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
    ⟨by decide, fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> decide⟩

/-! ### 4. Standard-Axiom `#print axioms` Guards -/

/--
info: 'Cslib.Circuits.Arithmetic.exists_jacobian_minor_ne_zero_imp_algebraicIndependent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_jacobian_minor_ne_zero_imp_algebraicIndependent

/--
info: 'Cslib.Circuits.Arithmetic.algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP_gt

/--
info: 'Cslib.Circuits.Arithmetic.koszul_jacobian_wedge_obstruction_charP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms koszul_jacobian_wedge_obstruction_charP

/--
info: 'Cslib.Circuits.Arithmetic.naive_char_gt_deg_refuted_mod_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms naive_char_gt_deg_refuted_mod_five

/--
info: 'Cslib.Circuits.Arithmetic.isHittingSet_bmsFiniteFieldHittingSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isHittingSet_bmsFiniteFieldHittingSet

/--
info: 'Cslib.Circuits.Arithmetic.exists_notMem_boundedAlgRankDepthFourSet_of_card_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_notMem_boundedAlgRankDepthFourSet_of_card_lt

/--
info: 'Cslib.Algorithms.WordRAM.BMSModPow.modPow_computesInTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modPow_computesInTime

/--
info: 'Cslib.Algorithms.WordRAM.BMSModPow.modPow_computesInTime_bmsKronecker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modPow_computesInTime_bmsKronecker

end CslibFrontierTests.FiniteFieldBMSDepthFour
