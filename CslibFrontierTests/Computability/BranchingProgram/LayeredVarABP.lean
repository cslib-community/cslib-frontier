/-
Copyright (c) 2026 Contributors to cslib-frontier, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.LayeredVarABP
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Ring-Independent `LayeredVarABP`

Ordinary-`import` client checks (no `import all`, zero exported declarations, zero `native_decide`,
zero `sorry`) covering:
* Boundary cases: `length = 0` (`eval = 1`), `length = 1` sharpness boundary (showing every
  length-1 `LayeredVarABP` computes `0` or a single variable, justifying `2 ≤ length` for `add`),
  and `σ = Empty` (`eval = 1` at `length = 0`, `eval = 0` at `length ≥ 1`);
* Concrete combinator witnesses: `singleVar`, `monomial`, `concat` + `add` computing
  `X 0 * X 1 + X 2 * X 3` with exact `length = 2`, `width = 2`, `vertexCount = 4`, `edgeCount = 4`,
  plus `reverse`, `rename`, and `padWidth`;
* Universal base-change `ℤ →+* ZMod 2` (`eval_map`) on `2 * X 0 * X 1`, witnessing a polynomial
  that is nonzero over `ℤ` yet maps to `0` over `ZMod 2`;
* Scalar specialization (`aeval_eval`, `aeval_eval_eq_layerProdAt`), path-sum characterization
  (`eval_eq_sum_paths`, `evalAt_eq_sum_paths`), homogeneity & degree (`isHomogeneous_eval`,
  `totalDegree_eval_le`), and the exact `toABP` bridge to `Cslib.BranchingPrograms.ABP`;
* Standard-axiom `#guard_msgs in #print axioms` audits for public headline theorems.
-/

open Cslib.BranchingPrograms
open MvPolynomial (X)

/-- `length = 0` boundary: both `zero 0` and `monomial []` have width `1`, vertex count `1`,
edge count `0`, and evaluate to `1` over `ℤ`. -/
example :
    let Z0 : LayeredVarABP (Fin 2) := LayeredVarABP.zero 0
    let M0 : LayeredVarABP (Fin 2) := LayeredVarABP.monomial []
    Z0.length = 0 ∧ Z0.width = 1 ∧ Z0.vertexCount = 1 ∧ Z0.edgeCount = 0 ∧
      Z0.eval (R := ℤ) = 1 ∧
    M0.length = 0 ∧ M0.width = 1 ∧ M0.vertexCount = 1 ∧ M0.edgeCount = 0 ∧
      M0.eval (R := ℤ) = 1 := by
  refine ⟨rfl, LayeredVarABP.width_zero 0, LayeredVarABP.vertexCount_zero 0,
    LayeredVarABP.edgeCount_zero 0, LayeredVarABP.eval_of_length_zero _ rfl,
    rfl, LayeredVarABP.width_monomial [], LayeredVarABP.vertexCount_monomial [],
    LayeredVarABP.edgeCount_monomial [], ?_⟩
  simp only [LayeredVarABP.eval_monomial, List.map_nil, List.prod_nil]

/-- `length = 1` sharpness boundary: `(zero 1).eval = 0`, and NO length-1 `LayeredVarABP (Fin 2)`
can compute `X 0 + X 1` over `ℤ` (justifying the `2 ≤ A.length` hypothesis of `add`). -/
example :
    (LayeredVarABP.zero (σ := Fin 2) 1).eval (R := ℤ) = 0 ∧
    ∀ A : LayeredVarABP (Fin 2), A.length = 1 →
      A.eval (R := ℤ) ≠ X (0 : Fin 2) + X (1 : Fin 2) := by
  refine ⟨LayeredVarABP.eval_zero le_rfl, fun A h1 heq => ?_⟩
  have hcase : A.eval (R := ℤ) = 0 ∨ ∃ x : Fin 2, A.eval (R := ℤ) = X x := by
    rw [A.eval_of_length_one h1]
    cases A.edgeLabel _ _ _ with
    | none => exact Or.inl rfl
    | some x => exact Or.inr ⟨x, rfl⟩
  rcases hcase with h0 | ⟨x, hx⟩
  · have hval := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℤ))) (h0.symm.trans heq)
    simp only [map_zero, map_add, MvPolynomial.eval_X] at hval
    omega
  · have hval := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℤ))) (hx.symm.trans heq)
    simp only [map_add, MvPolynomial.eval_X] at hval
    omega

/-- Concrete `singleVar` and `monomial` witnesses with exact measures and evaluation. -/
example :
    let S := LayeredVarABP.singleVar (0 : Fin 4)
    let M := LayeredVarABP.monomial ([0, 1] : List (Fin 4))
    S.length = 1 ∧ S.width = 1 ∧ S.vertexCount = 2 ∧ S.edgeCount = 1 ∧
      S.eval (R := ℤ) = X (0 : Fin 4) ∧
    M.length = 2 ∧ M.width = 1 ∧ M.vertexCount = 3 ∧ M.edgeCount = 2 ∧
      M.eval (R := ℤ) = X (0 : Fin 4) * X (1 : Fin 4) := by
  refine ⟨rfl, LayeredVarABP.width_singleVar _, LayeredVarABP.vertexCount_singleVar _,
    LayeredVarABP.edgeCount_singleVar _, LayeredVarABP.eval_singleVar _,
    rfl, LayeredVarABP.width_monomial _, LayeredVarABP.vertexCount_monomial _,
    LayeredVarABP.edgeCount_monomial _, ?_⟩
  simp only [LayeredVarABP.eval_monomial, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]

/-- Concrete `concat` + `add` witness computing `X 0 * X 1 + X 2 * X 3` with exact `length = 2`,
`width = 2`, `vertexCount = 4`, `edgeCount = 4`, degree homogeneity, scalar specialization, and
`reverse` / `rename` invariance. -/
example :
    let A := (LayeredVarABP.singleVar (0 : Fin 4)).concat (LayeredVarABP.singleVar 1)
    let B := (LayeredVarABP.singleVar (2 : Fin 4)).concat (LayeredVarABP.singleVar 3)
    let P := A.add B (by decide) (by decide)
    let f : Fin 4 → Fin 4 := fun i => ⟨(i.val + 1) % 4, by omega⟩
    let v : Fin 4 → ℤ := ![2, 3, 5, 7]
    P.length = 2 ∧
    P.width = 2 ∧
    P.vertexCount = 4 ∧
    P.edgeCount = 4 ∧
    P.edgeCount ≤ P.length * P.width ^ 2 ∧
    P.eval (R := ℤ) = X (0 : Fin 4) * X 1 + X 2 * X 3 ∧
    (P.eval (R := ℤ)).IsHomogeneous 2 ∧
    (P.eval (R := ℤ)).totalDegree ≤ 2 ∧
    P.reverse.width = 2 ∧
    P.reverse.vertexCount = 4 ∧
    P.reverse.edgeCount = 4 ∧
    P.reverse.eval (R := ℤ) = X (0 : Fin 4) * X 1 + X 2 * X 3 ∧
    (P.rename f).width = 2 ∧
    (P.rename f).vertexCount = 4 ∧
    (P.rename f).edgeCount = 4 ∧
    (P.rename f).eval (R := ℤ) = X (1 : Fin 4) * X 2 + X 3 * X 0 ∧
    P.rename id = P ∧
    (P.rename f).rename f = P.rename (f ∘ f) ∧
    MvPolynomial.aeval v (P.eval (R := ℤ)) = 41 ∧
    (P.layerProdAt v P.length le_rfl) P.source P.sink = 41 := by
  intro A B P f v
  have hA_w : A.width = 1 := by
    simp only [A, LayeredVarABP.width_concat, LayeredVarABP.width_singleVar, max_self]
  have hB_w : B.width = 1 := by
    simp only [B, LayeredVarABP.width_concat, LayeredVarABP.width_singleVar, max_self]
  have hP_w : P.width = 2 := by
    apply le_antisymm
    · calc P.width ≤ A.width + B.width := LayeredVarABP.width_add_le A B (by decide) (by decide)
        _ = 2 := by rw [hA_w, hB_w]
    · have h1 : P.layerSize ⟨1, by decide⟩ ≤ P.width := P.layerSize_le_width ⟨1, by decide⟩
      have hsz : P.layerSize ⟨1, by decide⟩ = 2 := rfl
      omega
  have hA_vc : A.vertexCount = 3 := by
    have h : A.vertexCount + 1 =
        (LayeredVarABP.singleVar (0 : Fin 4)).vertexCount +
        (LayeredVarABP.singleVar (1 : Fin 4)).vertexCount :=
      LayeredVarABP.vertexCount_concat _ _
    simp only [LayeredVarABP.vertexCount_singleVar] at h
    omega
  have hB_vc : B.vertexCount = 3 := by
    have h : B.vertexCount + 1 =
        (LayeredVarABP.singleVar (2 : Fin 4)).vertexCount +
        (LayeredVarABP.singleVar (3 : Fin 4)).vertexCount :=
      LayeredVarABP.vertexCount_concat _ _
    simp only [LayeredVarABP.vertexCount_singleVar] at h
    omega
  have hP_vc : P.vertexCount = 4 := by
    have h : P.vertexCount + 2 = A.vertexCount + B.vertexCount :=
      LayeredVarABP.vertexCount_add A B (by decide) (by decide)
    omega
  have hP_ec : P.edgeCount = 4 := by
    simp only [P, A, B, LayeredVarABP.edgeCount_add, LayeredVarABP.edgeCount_concat,
      LayeredVarABP.edgeCount_singleVar]
  have hP_eval : P.eval (R := ℤ) = X (0 : Fin 4) * X 1 + X 2 * X 3 := by
    simp only [P, A, B, LayeredVarABP.eval_add, LayeredVarABP.eval_concat,
      LayeredVarABP.eval_singleVar]
  have hP_aeval : MvPolynomial.aeval v (P.eval (R := ℤ)) = 41 := by
    rw [hP_eval]
    simp only [map_add, map_mul, MvPolynomial.aeval_X, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
    norm_num
  refine ⟨rfl, hP_w, hP_vc, hP_ec, ?_, hP_eval, P.isHomogeneous_eval, P.totalDegree_eval_le,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.rename_id, P.rename_comp f f, hP_aeval, ?_⟩
  · exact P.edgeCount_le_length_mul_width_sq
  · rw [LayeredVarABP.width_reverse, hP_w]
  · rw [LayeredVarABP.vertexCount_reverse, hP_vc]
  · rw [LayeredVarABP.edgeCount_reverse, hP_ec]
  · rw [LayeredVarABP.eval_reverse, hP_eval]
  · rw [LayeredVarABP.width_rename, hP_w]
  · rw [LayeredVarABP.vertexCount_rename, hP_vc]
  · rw [LayeredVarABP.edgeCount_rename, hP_ec]
  · rw [← LayeredVarABP.eval_rename, hP_eval]
    simp only [map_add, map_mul, MvPolynomial.rename_X, f]
    rfl
  · rw [← P.aeval_eval_eq_layerProdAt (R := ℤ) v, hP_aeval]

/-- Universal base-change witness `ℤ →+* ZMod 2` (`eval_map`): `D = A.add A` computes
`2 * X 0 * X 1`, which is nonzero over `ℤ` yet maps to `0` over `ZMod 2`. -/
example :
    let A := LayeredVarABP.monomial ([0, 1] : List (Fin 2))
    let D := A.add A rfl (by decide)
    D.eval (R := ℤ) = 2 * (X (0 : Fin 2) * X 1) ∧
    D.eval (R := ℤ) ≠ 0 ∧
    MvPolynomial.map (Int.castRingHom (ZMod 2)) (D.eval (R := ℤ)) = D.eval (R := ZMod 2) ∧
    D.eval (R := ZMod 2) = 0 := by
  intro A D
  have hD_Z : D.eval (R := ℤ) = 2 * (X (0 : Fin 2) * X 1) := by
    simp only [D, A, LayeredVarABP.eval_add, LayeredVarABP.eval_monomial, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, two_mul]
  have hD_ne : D.eval (R := ℤ) ≠ 0 := by
    intro h0
    have hval := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℤ))) (hD_Z.symm.trans h0)
    simp only [map_mul, map_ofNat, MvPolynomial.eval_X, map_zero] at hval
    omega
  have hD_mod2 : D.eval (R := ZMod 2) = 0 := by
    have h1 : D.eval (R := ZMod 2) = (2 : MvPolynomial (Fin 2) (ZMod 2)) * (X 0 * X 1) := by
      simp only [D, A, LayeredVarABP.eval_add, LayeredVarABP.eval_monomial, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, two_mul]
    have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (R := ZMod 2) (σ := Fin 2)) 2]
      have hchar : (2 : ZMod 2) = 0 := rfl
      rw [hchar, map_zero]
    rw [h1, h2, zero_mul]
  exact ⟨hD_Z, hD_ne, D.eval_map (Int.castRingHom (ZMod 2)), hD_mod2⟩

/-- Path-sum check, `padWidth` preservation, and exact `toABP` bridge check on concrete
witnesses. -/
example :
    let A := LayeredVarABP.monomial ([0, 1] : List (Fin 4))
    let B := LayeredVarABP.monomial ([2, 3] : List (Fin 4))
    let P := A.add B (by decide) (by decide)
    let Q := A.padWidth 5
    let v : Fin 4 → ℤ := ![2, 3, 5, 7]
    (∑ p : P.Path, ∏ k : Fin P.length,
        Option.elim (P.edgeLabel k (p k.castSucc) (p k.succ)) 0 (X (R := ℤ))) =
      X (0 : Fin 4) * X 1 + X 2 * X 3 ∧
    (∑ p : P.Path, ∏ k : Fin P.length,
        Option.elim (P.edgeLabel k (p k.castSucc) (p k.succ)) 0 v) = 41 ∧
    Q.length = 2 ∧ Q.width = 5 ∧ Q.edgeCount = 2 ∧
      Q.eval (R := ℤ) = X (0 : Fin 4) * X 1 ∧
    ((P.toABP ℤ : Cslib.BranchingPrograms.ABP ℤ 4 P.vertexCount).edgeCount = 4) ∧
    (P.toABP ℤ).eval (X (R := ℤ)) = P.eval (R := ℤ) ∧
    (P.toABP ℤ).eval v = 41 := by
  intro A B P Q v
  have hP_eval : P.eval (R := ℤ) = X (0 : Fin 4) * X 1 + X 2 * X 3 := by
    simp only [P, A, B, LayeredVarABP.eval_add, LayeredVarABP.eval_monomial, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hP_at : P.evalAt v = 41 := by
    rw [← P.aeval_eval (R := ℤ) v, hP_eval]
    simp only [map_add, map_mul, MvPolynomial.aeval_X, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
    norm_num
  have hQ_w : Q.width = 5 :=
    A.width_padWidth_of_le (by decide) (by rw [LayeredVarABP.width_monomial]; omega)
  have hP_ec : P.edgeCount = 4 := by
    simp only [P, A, B, LayeredVarABP.edgeCount_add, LayeredVarABP.edgeCount_monomial,
      List.length_cons, List.length_nil]
  refine ⟨(P.eval_eq_sum_paths (R := ℤ)).symm.trans hP_eval,
    (P.evalAt_eq_sum_paths v).symm.trans hP_at, rfl, hQ_w, ?_, ?_, ?_,
    P.eval_toABP_X (R := ℤ), ?_⟩
  · simp only [Q, A, LayeredVarABP.edgeCount_padWidth, LayeredVarABP.edgeCount_monomial,
      List.length_cons, List.length_nil]
  · simp only [Q, A, LayeredVarABP.eval_padWidth, LayeredVarABP.eval_monomial, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  · rw [LayeredVarABP.edgeCount_toABP, hP_ec]
  · rw [LayeredVarABP.eval_toABP, hP_at]

/-- `σ = Empty` boundary: `eval = 1` when `length = 0`, and `eval = 0` when `1 ≤ length`. -/
example :
    (LayeredVarABP.zero (σ := Empty) 0).eval (R := ℤ) = 1 ∧
    (LayeredVarABP.zero (σ := Empty) 2).eval (R := ℤ) = 0 ∧
    (∀ A : LayeredVarABP Empty, A.length = 0 → A.eval (R := ℤ) = 1) ∧
    (∀ A : LayeredVarABP Empty, 1 ≤ A.length → A.eval (R := ℤ) = 0) :=
  ⟨LayeredVarABP.eval_of_length_zero _ rfl,
   LayeredVarABP.eval_eq_zero_of_isEmpty _ (by decide),
   fun A h0 => A.eval_of_length_zero h0,
   fun A hpos => A.eval_eq_zero_of_isEmpty hpos⟩

/-! ### Standard-axiom guards -/

/-- info: 'Cslib.BranchingPrograms.LayeredVarABP.eval_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.LayeredVarABP.eval_map

/-- info: 'Cslib.BranchingPrograms.LayeredVarABP.aeval_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.LayeredVarABP.aeval_eval

/-- info: 'Cslib.BranchingPrograms.LayeredVarABP.eval_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.LayeredVarABP.eval_rename

/-- info: 'Cslib.BranchingPrograms.LayeredVarABP.eval_eq_sum_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.LayeredVarABP.eval_eq_sum_paths

/-- info: 'Cslib.BranchingPrograms.LayeredVarABP.isHomogeneous_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.LayeredVarABP.isHomogeneous_eval

/-- info: 'Cslib.BranchingPrograms.LayeredVarABP.eval_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.LayeredVarABP.eval_reverse

/-- info: 'Cslib.BranchingPrograms.LayeredVarABP.eval_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.LayeredVarABP.eval_concat

/-- info: 'Cslib.BranchingPrograms.LayeredVarABP.eval_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.LayeredVarABP.eval_add

/-- info: 'Cslib.BranchingPrograms.LayeredVarABP.eval_padWidth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.LayeredVarABP.eval_padWidth

/-- info: 'Cslib.BranchingPrograms.LayeredVarABP.eval_toABP_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.LayeredVarABP.eval_toABP_X
