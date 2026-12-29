/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Amplify.SetHSS
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Amplify.TrojanSKE
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Non-vacuity and nonlinear AND-gate tests for `SetHSS` and `TrojanSKE`

Exercises `SetHSS` and `TrojanSKE` on concrete boundary and nonlinear circuit instances:

1. **Nonlinear 2-input AND De Morgan circuit (`andCircuit`)**: verifies all four truth-table rows
   (`00 → 0`, `01 → 0`, `10 → 0`, `11 → 1`), proving non-affineness.
2. **`SetHSS` boundary, `SetGen`, and `xorEvalCircuitSetHSS` witnesses**: exercises `xorShare` at
   `Q = 0, 1` (no `0 < Q`), `eval_xorShare_subset_eq` on duplicate indices `[0, 0]` (no `Nodup`),
   exact failure probability `1 / 4` in `eval_sampleBernoulliSetSystem_all_marked` at
   `(m, ℓ, r) = (2, 2, 1)`, and `xorEvalCircuitSetHSS` PPT / correctness / compactness.
3. **`TrojanSKE` and `trojanCircuit` witnesses**: exercises `trojanCircuit` on nonlinear
   `andCircuit` with `otpTrojanSKE 2`, checking exact gate count, both evaluation branches
   (`b = false` and `b = true`), and `otpTrojanSKE_ind_zero`.
-/

public section

namespace CslibFrontierTests.Crypto.FEAmplifyCombiner

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Crypto
open Cslib.Crypto.Obfuscation.FE Cslib.Crypto.Obfuscation.FE.Amplify Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Nonlinear 2-input AND De Morgan circuit -/

/-- One-gate nonlinear 2-input, 1-output De Morgan AND circuit (`b₀ && b₁`). -/
@[expose] def andCircuit : MultiBoolCircuit :=
  ⟨2, 1, ⟨.gate .empty ⟨.and, ![.input 0, .input 1]⟩, fun _ => .gate ⟨0, by omega⟩⟩⟩

/-- `andCircuit` evaluates `[a, b]` to `[a && b]`. -/
theorem andCircuit_evalList (a b : Bool) : andCircuit.evalList [a, b] = [a && b] := by
  cases a <;> cases b <;> decide

/-- Full truth table of `andCircuit` (confirming nonlinearity: `f(00) ⊕ f(01) ⊕ f(10) ≠ f(11)`). -/
theorem andCircuit_truthTable :
    andCircuit.evalList [false, false] = [false] ∧
    andCircuit.evalList [false, true] = [false] ∧
    andCircuit.evalList [true, false] = [false] ∧
    andCircuit.evalList [true, true] = [true] := by
  exact ⟨andCircuit_evalList false false, andCircuit_evalList false true,
    andCircuit_evalList true false, andCircuit_evalList true true⟩

/-! ### 2. `SetHSS` boundary, `JKMS20` Bernoulli `SetGen`, and `xorEvalCircuitSetHSS` witnesses -/

/-- Boundary behavior of `xorShare` at `Q = 0` and `Q = 1` (requiring no `0 < Q` hypothesis). -/
theorem xorShare_boundary_zero_one :
    xorShare 0 [true, false] = pure [] ∧ xorShare 1 [true, false] = pure [[true, false]] := by
  refine ⟨rfl, ?_⟩
  simp [xorShare, sampleList, shareFromRandom, listXor, listRows, List.range_succ]

/-- Duplicate-index proper-subset privacy witness for `eval_xorShare_subset_eq` (`idxs = [0, 0]`,
no `Nodup` hypothesis required). -/
theorem xorShare_subset_duplicate_witness :
    (ProbComp.eval (xorShare 3 [false, true])).map
        (fun sh => ([⟨0, by omega⟩, ⟨0, by omega⟩] : List (Fin 3)).map fun i => sh.getD i.val []) =
      (ProbComp.eval (xorShare 3 [true, false])).map
        (fun sh =>
          ([⟨0, by omega⟩, ⟨0, by omega⟩] : List (Fin 3)).map fun i => sh.getD i.val []) :=
  eval_xorShare_subset_eq (Q := 3) (idxs := [⟨0, by omega⟩, ⟨0, by omega⟩]) (by decide) rfl

/-- Exact unmarked-element failure probability `1 / 4` of `sampleBernoulliSetSystem 2 2 1` with one
marked slot `marked = {0}`. -/
theorem sampleBernoulliSetSystem_concrete_prob :
    let marked : Finset (Fin 2) := {0}
    let markedBits := List.ofFn fun i : Fin 2 => decide (i ∈ marked)
    Game.succProbability ((ProbComp.eval (sampleBernoulliSetSystem 2 2 1)).bind fun S =>
        PMF.pure (!(S.hasUnmarked markedBits))) = 1 / 4 := by
  intro marked markedBits
  rw [eval_sampleBernoulliSetSystem_all_marked 2 2 1 marked]
  have hcard : marked.card = 1 := Finset.card_singleton 0
  rw [hcard, pow_one, pow_one]
  apply NNReal.eq
  rw [NNReal.coe_pow, NNReal.coe_sub tsub_le_self, NNReal.coe_sub (by norm_num)]
  norm_num

/-- Non-vacuity witness for `xorEvalCircuitSetHSS (fun _ => 2)` on nonlinear `andCircuit`. -/
theorem xorEvalCircuitSetHSS_witness :
    (xorEvalCircuitSetHSS (fun _ => 2)).IsPPT ∧
    (xorEvalCircuitSetHSS (fun _ => 2)).Correct ∧
    (xorEvalCircuitSetHSS (fun _ => 2)).HasCompactParams :=
  ⟨xorEvalCircuitSetHSS_isPPT (ComputableInPolyTime.const 2),
   xorEvalCircuitSetHSS_correct fun _ => by omega,
   xorEvalCircuitSetHSS_hasCompactParams (by fun_prop)⟩

/-! ### 3. `TrojanSKE` and `trojanCircuit` witnesses on nonlinear `andCircuit` -/

/-- Non-vacuous witness of `trojanCircuit` and `otpTrojanSKE 2` on nonlinear `andCircuit`. -/
theorem trojanCircuit_andCircuit_witness (κ T : ℕ) :
    let S := otpTrojanSKE 2 (by omega)
    let d := S.decCircuit κ [false] 1
    (trojanCircuit andCircuit d).circuit.size = 1 + d.size + 4 ∧
    (trojanCircuit andCircuit d).evalList ([true, true] ++ [false, false] ++ [false]) = [true] ∧
    (trojanCircuit andCircuit d).evalList ([false, false] ++ [true, false] ++ [true]) = [true] ∧
    CircuitIndistinguishableAt 2 T 0
      (ProbComp.eval (S.keyGen κ >>= fun k => S.enc κ k [false]))
      (ProbComp.eval (S.keyGen κ >>= fun k => S.enc κ k [true])) := by
  intro S d
  refine ⟨by simp [trojanCircuit_size, andCircuit], ?_, ?_,
    otpTrojanSKE_ind_zero (by omega) rfl (by simp) (by simp)⟩
  · rw [trojanCircuit_evalList_false andCircuit d rfl rfl, andCircuit_evalList]
    rfl
  · rw [trojanCircuit_evalList_true andCircuit d rfl rfl]
    simp only [S, d, otpTrojanSKE, prgTrojanSKE]
    decide

end CslibFrontierTests.Crypto.FEAmplifyCombiner
