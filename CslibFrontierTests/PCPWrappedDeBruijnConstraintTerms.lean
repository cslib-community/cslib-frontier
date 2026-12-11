/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnConstraintTerms
import Mathlib.Tactic.FinCases

/-! A checked client for the translated alphabet slice over GF(8). -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPWrappedDeBruijnConstraintTerms

open Cslib Cslib.PCP Cslib.BinaryField Polynomial

private instance : Fact (Irreducible (polyOfBits ([true, true, false] ++ [true]))) :=
  ⟨by
    change Irreducible (polyOfBits (11 : ℕ).bits)
    rw [polyOfBits_bits]
    exact (isIrreducibleCode_iff 11).mp (by decide)⟩

-- The true tag picks slot one even though the vertex predicate always rejects.
private theorem translated_alphabet_slice :
    let tail := [true, true, false]
    let decode := fieldOfBits (modulusBasis tail)
    let original := [true, true, false]
    let translated := [true, true, true]
    let terms := wrappedDeBruijnConstraintTerms [true] tail 1 [[true]]
      [original, translated] (fun _ _ _ => false)
    let p := polynomialOfTerms (modulusBasis tail) terms
    let x := fun (value : List Bool) (j : ℕ) =>
      if j = 18 then decode translated else if j = 1 then decode value else 0
    MvPolynomial.eval (x [true]) p = 0 ∧ MvPolynomial.eval (x []) p ≠ 0 := by
  intro tail decode original translated terms p x
  let roots := [original, translated]
  have hinj : Function.Injective (fun i : Fin roots.length => decode (roots.getD i [])) := by
    intro i j heq
    have hbit := congrArg (fun a => (modulusBasis tail).repr a (2 : Fin 3)) heq
    simp only [decode, repr_fieldOfBits] at hbit
    change Fin 2 at i j
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact ((by decide : ¬ _) hbit).elim
  have heval (value : List Bool) : MvPolynomial.eval (x value) p = 0 ↔
      decode value = decode [true] := by
    dsimp only [p, terms]
    rw [eval_wrappedDeBruijnConstraintTerms [true] tail 1 [[true]] roots (fun _ _ _ => false)
      [true, true] true (by simp [roots, translated]) (x value) hinj
      (by simp [x, translated, decode])]
    simp only [ite_true, eval_polynomialOfTerms_alphabetMembershipTerms,
      List.map_singleton, List.mem_singleton]
    exact Iff.rfl
  have hne : decode [] ≠ decode [true] := by
    simp [decode, fieldOfBits_nil, fieldOfBits_modulusBasis_one]
  exact ⟨(heval [true]).mpr rfl, fun h => hne ((heval []).mp h)⟩

end CslibFrontierTests.PCPWrappedDeBruijnConstraintTerms
