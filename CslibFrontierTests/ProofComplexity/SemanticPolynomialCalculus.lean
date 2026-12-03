/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PseudoReduction
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Semantic
import CslibFrontier.Logics.Propositional.Pigeonhole.Bit
import Mathlib.Tactic.FinCases

/-!
# Tests: semantic polynomial calculus and the bit pigeonhole principle

Three pigeons with one address bit (`BPHP` with two holes) have an explicit semantic refutation of
degree `2` with eleven lines (`lines`). With two pigeons the formula is satisfiable, and evaluation
at a satisfying assignment is a nonzero pseudo-reduction operator in every degree, even when all
the axioms are taken as background. A last example uses the background to refute in degree `0` an
axiom of degree `1`.
-/

namespace CslibFrontierTests.ProofComplexity.SemanticPolynomialCalculus

open Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-- Three pigeons and two holes: two addresses and three pairs of pigeons give six clauses. -/
example : (CNF.bitPigeonhole 3 1).length = 6 := by decide

/-- The clause polynomials of the bit pigeonhole formula, as functions on the cube. -/
private noncomputable abbrev axioms (m ℓ : ℕ) : Set ((Fin m × Fin ℓ → Bool) → ZMod 2) :=
  evalCubeHom (Fin m × Fin ℓ) (ZMod 2) '' {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}

/-! ### An explicit semantic refutation -/

/-- The address bit of the pigeon `i`. -/
private def y (i : Fin 3) : (Fin 3 × Fin 1 → Bool) → ZMod 2 := fun x => bitVal (ZMod 2) (x (i, 0))

private theorem collision_mem {i j : Fin 3} (h : i < j) (b : Bool)
    (f : (Fin 3 × Fin 1 → Bool) → ZMod 2)
    (hf : ∀ x : Fin 3 × Fin 1 → Bool, f x = if x (i, 0) = b ∧ x (j, 0) = b then 1 else 0) :
    f ∈ axioms 3 1 := by
  refine ⟨_, List.mem_map_of_mem (CNF.mem_bitPigeonhole.2 ⟨i, j, fun _ => b, h, rfl⟩),
    funext fun x => ?_⟩
  rw [evalCubeHom_apply, Clause.eval_toBoolPoly, hf]
  simp only [CNF.eval_bitHoleClause, ne_eq, funext_iff, Fin.forall_fin_one]
  by_cases hi : x (i, 0) = b <;> by_cases hj : x (j, 0) = b <;> simp [hi, hj]

/-- The pigeons `i < j` do not both take the hole `0`. -/
private theorem zero_zero_mem {i j : Fin 3} (h : i < j) : (1 - y i) * (1 - y j) ∈ axioms 3 1 :=
  collision_mem h false _ fun x => by
    cases hi : x (i, 0) <;> cases hj : x (j, 0) <;> simp [y, hi, hj]

/-- The pigeons `i < j` do not both take the hole `1`. -/
private theorem one_one_mem {i j : Fin 3} (h : i < j) : y i * y j ∈ axioms 3 1 :=
  collision_mem h true _ fun x => by
    cases hi : x (i, 0) <;> cases hj : x (j, 0) <;> simp [y, hi, hj]

/-- The collision clauses show `y 0 ≠ y 1` and `y 1 ≠ y 2`, hence `y 0 = y 2`, hence
`y 0 y 2 = 1`, and then `1`. -/
private def lines : Fin 11 → (Fin 3 × Fin 1 → Bool) → ZMod 2 :=
  ![(1 - y 0) * (1 - y 1), y 0 * y 1, y 0 + y 1 + 1,
    (1 - y 1) * (1 - y 2), y 1 * y 2, y 1 + y 2 + 1,
    y 0 + y 2, (1 - y 0) * (1 - y 2), y 0 * y 2 + 1, y 0 * y 2, 1]

private theorem lines_mem (j : Fin 11) : lines j ∈ lowDegree (ZMod 2) (Fin 3 × Fin 1) 2 := by
  have h (i : Fin 3) : y i ∈ lowDegree (ZMod 2) (Fin 3 × Fin 1) 1 := bitVal_mem_lowDegree _
  have h' (i : Fin 3) : y i ∈ lowDegree (ZMod 2) (Fin 3 × Fin 1) 2 :=
    lowDegree_mono one_le_two (h i)
  -- the products are elaborated without the expected degree `2`, which they reach as `1 + 1`
  have hmul (i k : Fin 3) : y i * y k ∈ lowDegree (ZMod 2) (Fin 3 × Fin 1) 2 :=
    (mul_mem_lowDegree (h i) (h k) :)
  have hco (i k : Fin 3) : (1 - y i) * (1 - y k) ∈ lowDegree (ZMod 2) (Fin 3 × Fin 1) 2 :=
    (mul_mem_lowDegree (one_sub_mem_lowDegree (h i)) (one_sub_mem_lowDegree (h k)) :)
  have h1 := one_mem_lowDegree (R := ZMod 2) (ι := Fin 3 × Fin 1) 2
  revert j
  simp only [Fin.forall_fin_succ, lines, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.forall_iff, and_true]
  exact ⟨hco 0 1, hmul 0 1, add_mem (add_mem (h' 0) (h' 1)) h1, hco 1 2, hmul 1 2,
    add_mem (add_mem (h' 1) (h' 2)) h1, add_mem (h' 0) (h' 2), hco 0 2, add_mem (hmul 0 2) h1,
    hmul 0 2, h1⟩

/-- A binary inference between lines, checked on the eight assignments of the three bits. -/
private theorem infer {j i₁ i₂ : Fin 11} (h₁ : i₁ < j) (h₂ : i₂ < j)
    (h : ∀ a : Fin 3 → Bool, lines i₁ (fun p => a p.1) = 0 → lines i₂ (fun p => a p.1) = 0 →
      lines j (fun p => a p.1) = 0) :
    ∃ i₁ i₂ : Fin 11, i₁ < j ∧ i₂ < j ∧
      {x | lines i₁ x = 0} ∩ {x | lines i₂ x = 0} ⊆ {x | lines j x = 0} := by
  refine ⟨i₁, i₂, h₁, h₂, fun x hx => ?_⟩
  have hx' : (fun p : Fin 3 × Fin 1 => x (p.1, 0)) = x :=
    funext fun p => by rw [Subsingleton.elim 0 p.2]
  have key := h fun i => x (i, 0)
  simp only [hx'] at key
  exact key hx.1 hx.2

/-- Three pigeons and two holes have a semantic refutation of degree `2`. -/
example : SemanticPC.RefutableInDegree (axioms 3 1) 2 := by
  refine ⟨11, lines, lines_mem, fun j => ?_, 10,
    Set.eq_empty_of_forall_notMem fun x h => (by decide : (1 : ZMod 2) ≠ 0) h⟩
  fin_cases j
  · exact .inl ⟨_, zero_zero_mem (i := 0) (j := 1) (by decide), rfl⟩
  · exact .inl ⟨_, one_one_mem (i := 0) (j := 1) (by decide), rfl⟩
  · exact .inr (.inr (infer (i₁ := 0) (i₂ := 1) (by decide) (by decide) (by decide)))
  · exact .inl ⟨_, zero_zero_mem (i := 1) (j := 2) (by decide), rfl⟩
  · exact .inl ⟨_, one_one_mem (i := 1) (j := 2) (by decide), rfl⟩
  · exact .inr (.inr (infer (i₁ := 3) (i₂ := 4) (by decide) (by decide) (by decide)))
  · exact .inr (.inr (infer (i₁ := 2) (i₂ := 5) (by decide) (by decide) (by decide)))
  · exact .inl ⟨_, zero_zero_mem (i := 0) (j := 2) (by decide), rfl⟩
  · exact .inr (.inr (infer (i₁ := 6) (i₂ := 7) (by decide) (by decide) (by decide)))
  · exact .inl ⟨_, one_one_mem (i := 0) (j := 2) (by decide), rfl⟩
  · exact .inr (.inr (infer (i₁ := 8) (i₂ := 9) (by decide) (by decide) (by decide)))

/-! ### A nonzero pseudo-reduction operator -/

/-- The pigeon `1` takes the hole `1` and the pigeon `0` the hole `0`. -/
private def sat : Fin 2 × Fin 1 → Bool := fun x => decide (x.1 = 1)

private theorem eval_sat : (CNF.bitPigeonhole 2 1).eval sat = true := by decide

/-- Evaluation at `sat` of the functions of degree at most `k`. -/
private def evalSat (k : ℕ) : lowDegree (ZMod 2) (Fin 2 × Fin 1) k →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj sat ∘ₗ (lowDegree (ZMod 2) (Fin 2 × Fin 1) k).subtype

private theorem apply_sat_of_mem_axioms {f : (Fin 2 × Fin 1 → Bool) → ZMod 2}
    (hf : f ∈ axioms 2 1) : f sat = 0 := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  rw [evalCubeHom_apply, Clause.eval_toBoolPoly, (CNF.eval_eq_true_iff _ _).1 eval_sat c hc,
    ite_eq_left rfl]

private theorem apply_sat_of_mem_span {g : (Fin 2 × Fin 1 → Bool) → ZMod 2}
    (hg : g ∈ Ideal.span (axioms 2 1)) : g sat = 0 :=
  (Ideal.span_le.2 (fun _ hf => RingHom.mem_ker.2 (apply_sat_of_mem_axioms hf)) :
    Ideal.span (axioms 2 1) ≤ RingHom.ker (Pi.evalRingHom (fun _ => ZMod 2) sat)) hg

/-- Two pigeons and two holes, with every axiom also in the background: evaluation at a satisfying
assignment is a pseudo-reduction operator in every degree. -/
example (k : ℕ) : PC.IsPseudoReduction (Ideal.span (axioms 2 1)) (axioms 2 1) (evalSat k) where
  map_axiom f hf q h := by
    have hf0 : f sat = 0 := by
      rcases hf with rfl | hf
      exacts [rfl, apply_sat_of_mem_axioms hf]
    exact (sub_eq_zero.1 (apply_sat_of_mem_span h)).trans hf0
  map_bitVal_mul p q i h hp := by
    change (p : (Fin 2 × Fin 1 → Bool) → ZMod 2) sat = 0 at hp
    exact (sub_eq_zero.1 (apply_sat_of_mem_span h)).trans (mul_eq_zero_of_right _ hp)

/-- That operator is not zero: it does not vanish on the constant `1`. -/
example (k : ℕ) : evalSat k ≠ 0 := fun h =>
  (by decide : (1 : ZMod 2) ≠ 0) (LinearMap.congr_fun h ⟨1, one_mem_lowDegree (R := ZMod 2) k⟩)

/-! ### Degrees modulo background -/

/-- With the background `x = 0`, the axiom `1 - x` of degree `1` is congruent to `1`, so it is
refuted already in degree `0`. -/
example : (1 : (Fin 1 → Bool) → ZMod 2) ∈
    PC.cubeDerivableModulo (Ideal.span {fun x => bitVal (ZMod 2) (x 0)})
      {fun x => 1 - bitVal (ZMod 2) (x 0)} 0 := by
  refine PC.mem_cubeDerivableModulo_of_sub_mem (Set.mem_insert_of_mem _ rfl) (one_mem_lowDegree 0)
    (Ideal.subset_span (Set.mem_singleton_iff.2 (funext fun x => ?_)))
  simp

end CslibFrontierTests.ProofComplexity.SemanticPolynomialCalculus
