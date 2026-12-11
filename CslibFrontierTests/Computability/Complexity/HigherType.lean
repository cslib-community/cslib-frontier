/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.HigherType.FunctionOracleMachine
import CslibFrontier.Computability.Complexity.HigherType.SecondOrderPoly
import CslibFrontier.Computability.Complexity.HigherType.Type2PolyTime
import CslibFrontier.Init

/-!
# Higher-Type Function Oracle Machine, Second-Order Poly, and Type-2 PolyTime Tests

Consolidated concrete function-oracle machine runs, second-order polynomial evaluations (+ axiom
guard), and Type-2 polytime tests.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.HigherType.FunctionOracleMachine

open Turing Turing.MultiTapeTM Cslib.Complexity.HigherType

/-- Concrete two-stage state `Bool × ℕ`: `(false, v)` queries the oracle on `v` and transitions to
`(true, f v)`, after which `(true, w)` halts with `w`. -/
def singleQueryMachine : FunctionOracleMachine (Bool × ℕ) where
  encState := encProd encBool encNat
  init x := (false, x)
  step s := if s.1 then .halt s.2 else .query s.2 (true, 0)
  resume _ ans := (true, ans)
  init_poly := (ComputableInPolyTime.const false).prod ComputableInPolyTime.id'
  step_poly :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.fst encBool encNat)
      (computableInPolyTime_oracleAction_halt (ComputableInPolyTime.snd encBool encNat))
      (computableInPolyTime_oracleAction_query
        (ComputableInPolyTime.snd encBool encNat)
        ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.const 0)))
  resume_poly :=
    (ComputableInPolyTime.const true).prod
      (ComputableInPolyTime.snd (encProd encBool encNat) encNat)

/-- Second-order polynomial cost bound `4 · |f|(|x|) + 5 · |x| + 20` for `singleQueryMachine`. -/
def singleQueryBound : SecondOrderPoly :=
  .add (.add (.mul (.const 4) (.apply .var)) (.mul (.const 5) .var)) (.const 20)

/-- `singleQueryMachine` computes oracle application `(f, x) ↦ f x` within `singleQueryBound`. -/
theorem singleQueryMachine_computesInCost :
    singleQueryMachine.ComputesInCost (fun f x => f x) singleQueryBound := by
  intro f x
  refine ⟨2, ?_, ?_⟩
  · simp [FunctionOracleMachine.run, FunctionOracleMachine.runFrom,
      FunctionOracleMachine.initialRunState, FunctionOracleMachine.stepRunState,
      singleQueryMachine]
  · have hf : (f x).size ≤ oracleLength f x.size := size_apply_le_oracleLength f le_rfl
    have hbool : ∀ b : Bool, (encBool b).length = 1 := by decide
    simp only [FunctionOracleMachine.run, FunctionOracleMachine.runFrom, Function.iterate_succ,
      Function.iterate_zero, Function.id_def, Function.comp_apply,
      FunctionOracleMachine.initialRunState, FunctionOracleMachine.stepRunState,
      singleQueryMachine, ↓reduceIte, Bool.false_eq_true, length_encProd, hbool, encNat_apply,
      Nat.size_eq_bits_len, Nat.size_zero, singleQueryBound, SecondOrderPoly.eval]
    omega

/-- Concrete execution check: `singleQueryMachine` halts in 2 steps with query list `[5]` and
output `26` on `n ↦ n * n + 1`. -/
example :
    let f : ℕ → ℕ := fun n => n * n + 1
    (singleQueryMachine.run f 2 5).current = .inr 26 ∧
      (singleQueryMachine.run f 2 5).steps = 2 ∧
      (singleQueryMachine.run f 2 5).queries = [5] := by
  intro f
  have h1 : singleQueryMachine.run f 1 5 =
      singleQueryMachine.stepRunState f (singleQueryMachine.initialRunState 5) := rfl
  have h2 : singleQueryMachine.run f 2 5 =
      singleQueryMachine.stepRunState f (singleQueryMachine.run f 1 5) := rfl
  have hcur1 : (singleQueryMachine.run f 1 5).current = .inl (true, 26) := by
    rw [h1, singleQueryMachine.stepRunState_query f rfl rfl]; rfl
  have hcur2 : (singleQueryMachine.run f 2 5).current = .inr 26 := by
    rw [h2, singleQueryMachine.stepRunState_halt f hcur1 rfl]
  have hsteps : (singleQueryMachine.run f 2 5).steps = 2 := by
    rw [h2, singleQueryMachine.stepRunState_halt f hcur1 rfl,
      h1, singleQueryMachine.stepRunState_query f rfl rfl]; rfl
  have hq : (singleQueryMachine.run f 2 5).queries = [5] := by
    rw [h2, singleQueryMachine.stepRunState_halt f hcur1 rfl,
      h1, singleQueryMachine.stepRunState_query f rfl rfl]; rfl
  exact ⟨hcur2, hsteps, hq⟩

/-- Dynamic bound and multi-tape Turing time equivalence instantiate cleanly on
`singleQueryMachine`. -/
theorem singleQueryMachine_turingTime :
    (∃ c d : ℕ, ∀ f x fuel,
      let rs := singleQueryMachine.run f fuel x
      let maxAns := rs.queries.foldl (fun acc q => max acc (f q).size) 0
      rs.cost ≤ c * (max maxAns x.size + 1) ^ d) ∧
    (∃ Q : SecondOrderPoly, ∀ f x,
      let B := singleQueryBound.eval (oracleLength f) x.size
      x.size + singleQueryMachine.turingCostFrom id id f B
          (singleQueryMachine.initialRunState x) ≤
        Q.eval (oracleLength f) x.size) :=
  ⟨singleQueryMachine_computesInCost.dynamic_bound, by
    obtain ⟨Q, hQ⟩ := singleQueryMachine_computesInCost.exists_turingTime_secondOrderPoly
      (tInit := fun n => n) (tStep := id) (tResume := id)
      Cslib.PolynomiallyBounded.id Cslib.PolynomiallyBounded.id Cslib.PolynomiallyBounded.id
    exact ⟨Q, hQ⟩⟩

/-- Exposed encodings and Turing cost step equations are transparent across module boundaries. -/
example (f : ℕ → ℕ) :
    encOracleAction encNat (.halt 3) =
      encSum encNat (encSum encNat (encProd encNat encNat)) (.inl 3) ∧
    encOracleAction encNat (.compute 4) =
      encSum encNat (encSum encNat (encProd encNat encNat)) (.inr (.inl 4)) ∧
    encOracleAction encNat (.query 5 6) =
      encSum encNat (encSum encNat (encProd encNat encNat)) (.inr (.inr (5, 6))) ∧
    singleQueryMachine.turingCostFrom id id f 0 (singleQueryMachine.initialRunState 5) = 0 ∧
    singleQueryMachine.turingCostFrom id id f 1 (singleQueryMachine.initialRunState 5) =
      singleQueryMachine.turingStepCharge id id f (singleQueryMachine.initialRunState 5) := by
  refine ⟨encOracleAction_halt encNat 3, encOracleAction_compute encNat 4,
    encOracleAction_query encNat 5 6, FunctionOracleMachine.turingCostFrom_zero _ _ _ _ _, ?_⟩
  rw [FunctionOracleMachine.turingCostFrom_succ, FunctionOracleMachine.turingCostFrom_zero,
    add_zero]

end CslibFrontierTests.Computability.Complexity.HigherType.FunctionOracleMachine

namespace CslibFrontierTests.Computability.Complexity.HigherType.SecondOrderPoly

open Cslib.Complexity.HigherType Cslib.Complexity.HigherType.SecondOrderPoly

-- Oracle length of identity, zero, and a `{0, 1}`-valued oracle.
example :
    oracleLength id 5 = 5 ∧
      oracleLength (fun _ => 0) 5 = 0 ∧
      oracleLength (fun x => x % 2) 5 ≤ 1 :=
  ⟨oracleLength_id 5, oracleLength_const_zero 5,
    oracleLength_le_one_of_le_one (fun x => Nat.le_of_lt_succ (Nat.mod_lt x (by decide))) 5⟩

-- Concrete evaluation, type-0 substitution, and type-1 substitution on `F(n + 1) * n`.
example :
    let P : SecondOrderPoly := .mul (.apply (.add .var (.const 1))) .var
    let Q : SecondOrderPoly := .add (.apply .var) (.const 2)
    P.depth = 1 ∧
      P.eval (· * 3) 4 = 60 ∧
      (P.substVar (.const 2)).eval (· + 10) 99 = 26 ∧
      (P.substOracle Q).eval (· * 2) 3 = 30 ∧
      (P.substOracle Q).depth ≤ P.depth * Q.depth := by
  refine ⟨rfl, rfl, by simp, by simp, depth_substOracle_le _ _⟩

-- Embedding univariate `Polynomial ℕ` at depth 0 and collapsing bounded oracles.
example (n : ℕ) :
    let p : Polynomial ℕ := Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
    let P : SecondOrderPoly := .add (.apply .var) .var
    (fromPoly p).depth = 0 ∧
      (fromPoly p).eval (fun m => 2 ^ m) n = n ^ 2 + 3 * n + 5 ∧
      P.eval (fun m => m % 3) n ≤ (P.collapseConst 2).eval n := by
  refine ⟨by simp, by simp, ?_⟩
  exact SecondOrderPoly.eval_le_collapseConst _
    (fun m => Nat.le_of_lt_succ (Nat.mod_lt m (by decide))) n

-- Strict asymptotic oracle-depth hierarchy: no depth-`≤ 2` expression dominates `iterApply 3`.
example (P : SecondOrderPoly) (hP : P.depth ≤ 2) :
    ¬ ∀ F : ℕ → ℕ, Monotone F → ∀ n, (iterApply 3).eval F n ≤ P.eval F n := fun h =>
  not_dominated_iterApply_of_depth_le 2 P hP fun F hF => ⟨0, fun n _ => h F hF n⟩

-- Guard axiom-minimality: `eval_substOracle` is purely constructive (`[propext]` only).
/--
info: 'Cslib.Complexity.HigherType.SecondOrderPoly.eval_substOracle' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms eval_substOracle

end CslibFrontierTests.Computability.Complexity.HigherType.SecondOrderPoly

namespace CslibFrontierTests.Computability.Complexity.HigherType.Type2PolyTime

open Cslib.Complexity.HigherType

-- Every fixed iterate `f^[k] x` is in `Type2PolyTime` (contrast with `not_type2PolyTime_iterOracle`
-- for `f^[x.size] x`), and type-2 oracle substitution composes `Φ(f, x) = f (f x)` with
-- `Ψ(f, y) = Nat.pair (f y) y`.
example (k : ℕ) : Type2PolyTime (fun f x => f^[k] x) := by
  induction k with
  | zero => exact Type2PolyTime.id
  | succ k ih =>
    exact (Type2PolyTime.oracleApply.comp ih).congr fun f x =>
      (Function.iterate_succ_apply' f k x).symm

example : Type2PolyTime (fun f x =>
    let g := fun y => Nat.pair (f y) y
    g (g x)) :=
  (Type2PolyTime.oracleApply.comp Type2PolyTime.oracleApply).compOracle
    (Type2PolyTime.oracleApply.pair Type2PolyTime.id)

-- Boolean-oracle collapse yields a uniform ordinary polynomial bound on cost and queries.
example :
    ∃ (State : Type) (M : FunctionOracleMachine State) (q : Polynomial ℕ),
      ∀ (ω : ℕ → Bool) (x : ℕ),
        let f := fun n => (ω n).toNat
        let B := q.eval x.size
        (M.run f B x).current = .inr (f (f x)) ∧
          (M.run f B x).cost ≤ B ∧
          (M.run f B x).queries.length ≤ B := by
  obtain ⟨State, M, q, hq⟩ :=
    (Type2PolyTime.oracleApply.comp Type2PolyTime.oracleApply).collapse_boolOracle
  exact ⟨State, M, q, fun ω x =>
    ⟨(hq ω x).1, (hq ω x).2.1, (hq ω x).2.2.2⟩⟩

-- Forward first-order equivalence derives polynomial-time computability of `x ↦ Nat.pair x x`
-- from type-2 closure, and `iterOracle` evaluates concretely while lying outside `Type2PolyTime`.
example :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x : ℕ => Nat.pair x x)
      Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  type2PolyTime_constOracle_iff_computableInPolyTime.mp
    (Type2PolyTime.id.pair Type2PolyTime.id)

example : iterOracle (· + 1) 5 = 8 ∧ ¬ Type2PolyTime iterOracle :=
  ⟨by decide, not_type2PolyTime_iterOracle⟩

end CslibFrontierTests.Computability.Complexity.HigherType.Type2PolyTime
