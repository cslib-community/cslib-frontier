/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.ReadOnceExtractorLowerBound
import CslibFrontier.Probability.Extractor.LeftoverHash
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `ReadOnceExtractorLowerBound`

Concrete witnesses exercising
`Cslib.BranchingPrograms.rpow_lt_card_state_of_isStrongExtractor_readOnce`
via the inner-product strong extractor over `GF(2)` and an explicit read-once branching program.
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Computability.BranchingProgram.ReadOnceExtractorLowerBound

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Probability Cslib.Probability.PMF

private theorem isStrongExtractor_innerProd (N : ℕ) :
    IsStrongExtractor
      (fun (x : BitString N) (s : BitString N) =>
        BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0)
      (3 : ℝ) ((1 / 2 : ℝ) / 2) := by
  have hraw : IsStrongExtractor
      (fun (x : BitString N) (rows : Fin 1 → BitString N) => BitString.LinearHash.hash rows x)
      (3 : ℝ) ((1 / 2 : ℝ) / 2) := by
    refine BitString.LinearHash.isStrongExtractor N 1 (δ := 1 / 2) (by norm_num) ?_
    have hlog : Real.logb 2 (1 / 2 : ℝ)⁻¹ = 1 := by
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    rw [hlog]
    norm_num
  intro src hsrc
  let eS : (Fin 1 → BitString N) ≃ BitString N := Equiv.funUnique (Fin 1) (BitString N)
  let eO : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  let e : ((Fin 1 → BitString N) × BitString 1) ≃ (BitString N × Bool) :=
    Equiv.prodCongr eS eO
  have hm := dist_map_le
    (src.bind fun x => (PMF.uniformOfFintype (Fin 1 → BitString N)).map fun rows =>
      (rows, BitString.LinearHash.hash rows x))
    (PMF.uniformOfFintype ((Fin 1 → BitString N) × BitString 1)) e
  have heq_lhs :
      ((src.bind fun x => (PMF.uniformOfFintype (Fin 1 → BitString N)).map fun rows =>
        (rows, BitString.LinearHash.hash rows x)).map e) =
      (src.bind fun x => (PMF.uniformOfFintype (BitString N)).map fun s =>
        (s, BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0)) := by
    rw [PMF.map_bind]
    congr 1
    funext x
    rw [PMF.map_comp, ← uniformOfFintype_map_equiv eS, PMF.map_comp]
    refine congrArg (fun f => (PMF.uniformOfFintype (Fin 1 → BitString N)).map f)
      (funext fun rows => ?_)
    simp only [Function.comp_apply, e, eS, eO, Equiv.prodCongr_apply, Equiv.funUnique_apply,
      Prod.map_apply]
    have hrows : (fun _ : Fin 1 => rows default) = rows := funext fun i => by fin_cases i; rfl
    rw [hrows]
    rfl
  rw [heq_lhs, uniformOfFintype_map_equiv] at hm
  exact hm.trans (hraw src hsrc)

/-- Explicit read-once branching program of length `4 + 4` storing `x : BitString 4` in its first
`4` steps and accumulating `∑ j, x j * s j` over `GF(2)` in its final `4` steps. -/
private def innerProdROP4 : ReadOnceProgram (4 + 4) (BitString 4 × Bool) Bool where
  start := (fun _ => false, false)
  step i st b :=
    if h : i.val < 4 then
      (Function.update st.1 ⟨i.val, h⟩ b, st.2)
    else
      (st.1, st.2 ^^ (st.1 ⟨i.val - 4, by omega⟩ && b))
  accept st := st.2

private theorem eval_innerProdROP4 (x s : BitString 4) :
    innerProdROP4.eval (Fin.append x s) = BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0 := by
  revert x s
  decide

/-- Unconditional concrete instantiation of `rpow_lt_card_state_of_isStrongExtractor_readOnce` on
`innerProdROP4` (with zero hypotheses). -/
example : (2 : ℝ) < Fintype.card (BitString 4 × Bool) := by
  have hlb := rpow_lt_card_state_of_isStrongExtractor_readOnce _
    (isStrongExtractor_innerProd 4) (by norm_num) innerProdROP4 eval_innerProdROP4
  have h2 : (2 : ℝ) ^ (((4 : ℕ) : ℝ) - 3) = 2 := by norm_num
  rwa [h2] at hlb

/-- Concrete `N = 6, r = 6, k = 3` inner-product strong extractor (error `1 / 4 < 1 / 2`) forcing
strictly more than `2 ^ (6 - 3) = 8` states in any source-first `ReadOnceProgram 12 S Bool`. -/
example {S : Type*} [Fintype S] (prog : ReadOnceProgram (6 + 6) S Bool)
    (hComp : ∀ (x : BitString 6) (s : BitString 6),
      prog.eval (Fin.append x s) = BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0) :
    (8 : ℝ) < Fintype.card S := by
  have hlb := rpow_lt_card_state_of_isStrongExtractor_readOnce _
    (isStrongExtractor_innerProd 6) (by norm_num) prog hComp
  have h8 : (2 : ℝ) ^ (((6 : ℕ) : ℝ) - 3) = 8 := by norm_num
  rwa [h8] at hlb

end CslibFrontierTests.Computability.BranchingProgram.ReadOnceExtractorLowerBound
