/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BSS.OrderedTree
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.NormNum

/-!
# Tests for algebraic computation trees, ordered trees, and BSS machines
-/

namespace CslibTests.BSS.AlgTree

open Cslib.BSS MvPolynomial

/-- Depth and evaluation of a depth-2 `AlgTree` over `ℚ` computing `(x₀ + x₁) * x₀`. -/
example :
    let T : AlgTree ℚ (Fin 2) (AlgArg ℚ (Fin 2)) :=
      .comp .add (.input 0) (.input 1) <|
        .comp .mul (.val 0) (.input 0) <|
          .leaf (.val 1)
    T.depth = 2 ∧ T.evalArg ![3, 4] = some 21 := by
  intro T
  refine ⟨rfl, ?_⟩
  simp only [T, AlgTree.evalArg, AlgTree.runFrom_comp_add, AlgTree.runFrom_comp_mul,
    AlgTree.runFrom_leaf, AlgArg.eval, List.getD_eq_getElem?_getD, Option.map_some]
  norm_num

/-- Generic-path rational extraction produces a rational representation for `(x₀ + x₁) * x₀`. -/
example :
    ∃ N D : MvPolynomial (Fin 2) ℚ,
      D ≠ 0 ∧ ((X 0 + X 1) * X 0 : MvPolynomial (Fin 2) ℚ) * D = N ∧
      Cslib.Circuits.Arithmetic.HasCircuit N 13 ∧ Cslib.Circuits.Arithmetic.HasCircuit D 13 := by
  let T : AlgTree ℚ (Fin 2) (AlgArg ℚ (Fin 2)) :=
    .comp .add (.input 0) (.input 1) <|
      .comp .mul (.val 0) (.input 0) <|
        .leaf (.val 1)
  refine T.exists_rational_repr_of_infinite fun x => ?_
  simp [T, AlgTree.evalArg, AlgTree.runFrom_comp_add, AlgTree.runFrom_comp_mul,
    AlgTree.runFrom_leaf, AlgArg.eval]

/-- A concrete uniform BSS machine that loads `x₀`, adds `1`, and halts unrolls soundly. -/
example :
    let M : BSSMachine ℚ :=
      { numWork := 2
        numIdx := 2
        prog := [.idxZero 1, .load 0 1, .constLoad 1 1, .arith .add 0 0 1, .halt 0] }
    M.run 5 ![3] = .halted 4 ∧
      (M.unroll 1 5).evalArg ![3] = some 4 ∧
      (M.unroll 1 5).depth ≤ 5 := by
  intro M
  have hrun : M.run 5 ![3] = .halted 4 := by
    dsimp [M, BSSMachine.run, BSSMachine.runFrom, BSSMachine.step, BSSMachine.initState,
      BSSInstr.exec]
    norm_num [Function.update]
  exact ⟨hrun, M.evalArg_unroll_of_halted hrun, M.depth_unroll_le 1 5⟩

end CslibTests.BSS.AlgTree

namespace CslibTests.BSS.OrderedTree

open Cslib.BSS MvPolynomial

/-- A concrete ordered computation tree branching on `0 < x₀`. -/
example :
    let T : OrdAlgTree ℚ (Fin 1) (AlgArg ℚ (Fin 1)) :=
      .branch .pos (.input 0) (.leaf (.const 1)) (.leaf (.const (-1)))
    T.evalArg ![2] = some 1 ∧ T.evalArg ![-3] = some (-1) := by
  intro T
  refine ⟨?_, ?_⟩
  · simp [T, AlgTree.evalArg, AlgTree.runFrom_branch, AlgTree.runFrom_leaf, AlgArg.eval]
  · simp [T, AlgTree.evalArg, AlgTree.runFrom_branch, AlgTree.runFrom_leaf, AlgArg.eval]
    norm_num

/-- Univariate positivity above `cauchyBound` on `X - 2 ∈ ℚ[X]`. -/
example :
    0 < (Polynomial.X - Polynomial.C (2 : ℚ)).eval
      (cauchyBound (Polynomial.X - Polynomial.C (2 : ℚ))) := by
  have hlc : 0 < (Polynomial.X - Polynomial.C (2 : ℚ)).leadingCoeff := by
    simp [Polynomial.leadingCoeff_X_sub_C]
  exact eval_pos_of_cauchyBound_le hlc le_rfl

/-- Univariate positivity within `posRadius` on `1 - X ∈ ℚ[X]`. -/
example :
    0 < (Polynomial.C (1 : ℚ) - Polynomial.X).eval
      (posRadius (Polynomial.C (1 : ℚ) - Polynomial.X)) := by
  have h0 : 0 < (Polynomial.C (1 : ℚ) - Polynomial.X).coeff 0 := by simp
  exact eval_pos_of_le_posRadius h0 (posRadius_pos h0) le_rfl

/-- Rational extraction on an `OrdAlgTree ℚ` computing `x₀ + 1`. -/
example :
    ∃ N D : MvPolynomial (Fin 1) ℚ,
      D ≠ 0 ∧ (X 0 + 1 : MvPolynomial (Fin 1) ℚ) * D = N ∧
      Cslib.Circuits.Arithmetic.HasCircuit N 8 ∧ Cslib.Circuits.Arithmetic.HasCircuit D 8 := by
  let T : OrdAlgTree ℚ (Fin 1) (AlgArg ℚ (Fin 1)) :=
    .comp .add (.input 0) (.const 1) (.leaf (.val 0))
  refine T.exists_rational_repr fun x => ?_
  simp [T, AlgTree.evalArg, AlgTree.runFrom_comp_add, AlgTree.runFrom_leaf, AlgArg.eval]

/-- Concrete 5-slot compilation of a halting equality-branching BSS machine into `OrdBSSMachine`. -/
example :
    let M : BSSMachine ℚ := { numWork := 1, numIdx := 1, prog := [.constLoad 0 2, .halt 0] }
    M.toOrdBSSMachine.run 10 (Fin.elim0 : Fin 0 → ℚ) = .halted 2 := by
  intro M
  refine M.toOrdBSSMachine_run_of_halted (fuel := 2) ?_
  dsimp [M, BSSMachine.run, BSSMachine.runFrom, BSSMachine.step, BSSMachine.initState,
    BSSInstr.exec]
  simp [Function.update]

/-- Unbounded-size polynomial-depth tree collapse (`ADT_poly`): every Boolean-slice predicate
family over `ℚ` lies in `ADT_poly ℚ` via depth-`≤ 3 * n` `AlgTree`s. -/
example :
    ∀ S : ∀ n, (Fin n → Bool) → Prop,
      ({ inputDim := fun n => n
         mem := fun n => { x : Fin n → ℚ | ∃ b : Fin n → Bool, x = boolToField b ∧ S n b } } :
        AlgLanguage ℚ) ∈ ADT_poly ℚ := by
  classical
  intro S
  refine ⟨Cslib.PolynomiallyBounded.id, fun n => 3 * n,
    (Cslib.PolynomiallyBounded.const 3).mul Cslib.PolynomiallyBounded.id, fun N => ?_⟩
  have hbuild : ∀ (m k : ℕ) (hk : k ≤ N) (_ : m = N - k)
      (pref : (i : Fin N) → i.val < k → Bool) (nextVal : ℕ),
      ∃ T : AlgTree ℚ (Fin N) Bool, T.depth ≤ 3 * m ∧
        ∀ (x : Fin N → ℚ) (vals : List ℚ), vals.length = nextVal →
          (∀ i (hi : i.val < k), x i = if pref i hi then 1 else 0) →
          T.evalFrom x vals = some (decide (∃ b : Fin N → Bool, x = boolToField b ∧ S N b)) := by
    intro m
    induction m with
    | zero =>
      intro k hk hm pref _
      have hk_eq : k = N := by omega
      let b₀ : Fin N → Bool := fun i => pref i (hk_eq ▸ i.isLt)
      refine ⟨.leaf (decide (S N b₀)), by simp [AlgTree.depth], fun x vals _ hpref => ?_⟩
      have hx_eq : x = boolToField b₀ := funext fun i => hpref i (hk_eq ▸ i.isLt)
      have heq_prop : (∃ b : Fin N → Bool, x = boolToField b ∧ S N b) ↔ S N b₀ := by
        refine ⟨?_, fun hS => ⟨b₀, hx_eq, hS⟩⟩
        rintro ⟨b, hb, hSb⟩
        have hb_eq : b = b₀ := funext fun i => by
          have hcomp := congrFun (hb.symm.trans hx_eq) i
          cases h1 : b i <;> cases h2 : b₀ i <;>
            simp only [boolToField, h1, h2, Bool.false_eq_true, ↓reduceIte] at hcomp
          · rfl
          · norm_num at hcomp
          · norm_num at hcomp
          · rfl
        exact hb_eq ▸ hSb
      simp [AlgTree.evalFrom_leaf, heq_prop]
    | succ m ih =>
      intro k hk hm pref nextVal
      have hlt : k < N := by omega
      let pref0 : (i : Fin N) → i.val < k + 1 → Bool :=
        fun i hi => if heq : i.val = k then false else pref i (by omega)
      let pref1 : (i : Fin N) → i.val < k + 1 → Bool :=
        fun i hi => if heq : i.val = k then true else pref i (by omega)
      obtain ⟨T0, h0d, h0ev⟩ := ih (k + 1) hlt (by omega) pref0 nextVal
      obtain ⟨T1, h1d, h1ev⟩ := ih (k + 1) hlt (by omega) pref1 (nextVal + 1)
      refine ⟨.branch .zero (.input ⟨k, hlt⟩) T0
        (.comp .sub (.input ⟨k, hlt⟩) (.const 1) (.branch .zero (.val nextVal) T1 (.leaf false))),
        ?_, fun x vals hlen hpref => ?_⟩
      · simp only [AlgTree.depth]
        omega
      · rw [AlgTree.evalFrom_branch]
        split_ifs with hxk
        · simp only [BranchSem.branchPred, AlgArg.eval] at hxk
          refine h0ev x vals hlen fun i hi => ?_
          by_cases heq : i.val = k
          · have hi_eq : i = ⟨k, hlt⟩ := Fin.ext heq
            simp [pref0, hi_eq, hxk]
          · simp [pref0, heq, hpref i (by omega)]
        · simp only [BranchSem.branchPred, AlgArg.eval] at hxk
          subst hlen
          have hval : (vals ++ [x ⟨k, hlt⟩ - 1])[vals.length]?.getD 0 = x ⟨k, hlt⟩ - 1 := by simp
          rw [AlgTree.evalFrom_comp_sub, AlgTree.evalFrom_branch]
          split_ifs with hxk1
          · simp only [BranchSem.branchPred, AlgArg.eval, List.getD_eq_getElem?_getD, hval] at hxk1
            have hxk_eq : x ⟨k, hlt⟩ = 1 := sub_eq_zero.mp hxk1
            refine h1ev x _ (by simp) fun i hi => ?_
            by_cases heq : i.val = k
            · have hi_eq : i = ⟨k, hlt⟩ := Fin.ext heq
              simp [pref1, hi_eq, hxk_eq]
            · simp [pref1, heq, hpref i (by omega)]
          · simp only [BranchSem.branchPred, AlgArg.eval, List.getD_eq_getElem?_getD, hval] at hxk1
            rw [AlgTree.evalFrom_leaf]
            congr 1
            symm
            rw [decide_eq_false_iff_not]
            rintro ⟨b, rfl, _⟩
            cases hbk : b ⟨k, hlt⟩ <;> simp [boolToField, hbk] at hxk hxk1
  obtain ⟨T, hTd, hTev⟩ :=
    hbuild N 0 (Nat.zero_le N) (Nat.sub_zero N) (fun _ h => absurd h (Nat.not_lt_zero _)) 0
  refine ⟨T, hTd, fun x => ?_⟩
  simp only [AlgTree.Accepts, AlgTree.eval, hTev x [] rfl (fun _ h => absurd h (Nat.not_lt_zero _))]
  simp

end CslibTests.BSS.OrderedTree
