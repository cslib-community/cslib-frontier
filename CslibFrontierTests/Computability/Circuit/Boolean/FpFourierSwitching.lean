/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.CircuitSwitching
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching`

Concrete `p = 3` witnesses covering:
* ternary decision-tree Fourier coefficients and `levelL1` bounds (`Core`);
* `fill` / `outside` boundaries and `card_filter_withFree_step` with `B₁ ⊈ withFree`
  (`Restriction`);
* `FpDNF` evaluation, `fpDecode_fpEncode`, and counting switching (`DNFSwitching`);
* `genNonzeroAnd` / `genParityZero` evaluations, `L₁` shrinkage, and the `q = 1 / (p - 1)` phase
  transition (`GenAndL1`);
* `FpCircuit` evaluation, `FpTree.toDNF`, and LMN `L₂` Fourier tail bounds (`CircuitSwitching`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.FpFourierSwitching

open Finset Cslib.Fourier Cslib.Circuits.Boolean.FpFourierSwitching

/-! ### Core ternary decision-tree Fourier witnesses -/

/-- Depth-1 ternary decision tree on `2` variables returning `1`, `-1`, `0` on `x 0 = 0, 1, 2`. -/
private def sampleTree : FpTree 3 2 :=
  .branch 0 fun | 0 => .leaf 1 | 1 => .leaf (-1) | 2 => .leaf 0

private lemma sampleTree_norm_le_one (x : Fin 2 → ZMod 3) : ‖sampleTree.eval x‖ ≤ 1 := by
  have h : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases h (x 0) with hx | hx | hx <;> simp [sampleTree, FpTree.eval, hx]

example :
    freqSupp ![(1 : ZMod 3), 0] = {0} ∧
    #(univ.filter fun α : Fin 2 → ZMod 3 => #(freqSupp α) = 1 ∧ freqSupp α ⊆ univ) = 4 ∧
    sampleTree.depth = 1 ∧
    fourierCoeff sampleTree.eval (zmodPiChar ![1, 2]) = 0 ∧
    levelL1 sampleTree.eval 1 ≤ 2 := by
  refine ⟨by decide, by rw [card_freqSupp_eq_subset]; decide, by decide,
    fpFourierCoeff_eval_eq_zero_of_depth_lt sampleTree (by decide), ?_⟩
  have h := fpFourierLevelL1_eval_le_choose sampleTree sampleTree_norm_le_one 1
  rw [show sampleTree.depth = 1 from by decide, Nat.choose_self, Nat.cast_one, one_mul,
    pow_one] at h
  exact h.trans_eq (sub_eq_iff_eq_add.2 (by exact_mod_cast (rfl : 3 = 2 + 1)))

/-! ### Restriction boundaries (`fill` / `outside` and `B₁ ⊈ withFree`) -/

example :
    fill (outside ({(0 : Fin 2)} : Finset (Fin 2)) (fun _ => (2 : ZMod 3)))
        (fun _ => (1 : ZMod 3)) 0 = (1 : ZMod 3) ∧
      fill (outside ({(0 : Fin 2)} : Finset (Fin 2)) (fun _ => (2 : ZMod 3)))
        (fun _ => (1 : ZMod 3)) 1 = (2 : ZMod 3) ∧
      2 * #((withFree 2 2 0).filter fun ρ => ρ 0 = some 0 ∧ ρ 1 = some 0) ≤
        (1 + 1) * #(withFree 2 2 0) :=
  ⟨by decide, by decide,
    card_filter_withFree_step (p := 2) (n := 2) (ℓ₁ := 1) (ℓ₂ := 0) (M := 2) (G₁ := 1) (G₂ := 1)
      (by decide) (by decide) {fun _ => some 0} (fun ρ => ρ 0 = some 0 ∧ ρ 1 = some 0)
      (by decide) (by decide)⟩

/-! ### Ternary DNF encoding invertibility and switching -/

/-- Width-2 ternary DNF `(x₀ ∈ {1, 2} ∧ x₁ ∈ {0}) ∨ (x₀ ∈ {0})`. -/
private def sampleDNF : FpDNF 3 2 :=
  [[(0, {1, 2}), (1, {0})], [(0, {0})]]

private theorem sampleDNF_wf : sampleDNF.WellFormed 2 := by
  intro t ht
  simp only [sampleDNF, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp
  · refine ⟨by decide, by decide, ?_⟩
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    simp

open Classical in
example :
    sampleDNF.eval ![1, 0] = true ∧
    sampleDNF.eval ![0, 2] = true ∧
    sampleDNF.eval ![2, 1] = false ∧
    canonTree sampleDNF 0 (fun _ => none) = .leaf 0 ∧
    (canonTree sampleDNF 3 (fun _ => none)).depth = 2 ∧
    (canonTree sampleDNF 3 (fun _ => none)).eval ![1, 0] = 1 ∧
    (canonTree sampleDNF 3 (fun _ => none)).eval ![2, 1] = 0 ∧
    canonPathLen sampleDNF 0 (fun _ => none) ![1, 0] = 0 ∧
    canonPathLen sampleDNF 3 (fun _ => none) ![1, 0] = 2 ∧
    fpEncode sampleDNF ![1, 0] 0 (fun _ => none) = (fun _ => none, []) ∧
    (fpEncode sampleDNF ![1, 0] 1 (fun _ => none)).2 = [(0, 1, true)] ∧
    fpDecode sampleDNF (fun _ => none) [] = (fun _ => none) ∧
    fpDecode sampleDNF ![some 1, some 0] [(0, 2, true)] 0 = none ∧
    fpDecode sampleDNF ![some 1, some 0] [(0, 2, true)] 1 = some 0 ∧
    (let ρ₀ : FpRestrict 3 2 := fun _ => none
     let r := fpEncode sampleDNF ![1, 0] 1 ρ₀
     #(freeCoords r.1) + 1 = #(freeCoords ρ₀) ∧ r.2.length = 1 ∧
       fpDecode sampleDNF r.1 r.2 = ρ₀) ∧
    (let ρ₀ : FpRestrict 3 2 := fun _ => none
     #((withFreeExt ρ₀ 2).filter fun ρ => ¬ ShallowFp 1 ρ sampleDNF.eval) ≤
       #(withFreeExt ρ₀ 1) * (2 * 3 * 2) ^ 1) := by
  have hfl : sampleDNF.firstLive (fun _ : Fin 2 => (none : Option (ZMod 3))) =
      some [(0, {1, 2}), (1, {0})] := by decide
  have hfl₁ : sampleDNF.firstLive (![some 1, some 0] : FpRestrict 3 2) =
      some [(0, {1, 2}), (1, {0})] := by decide
  have hfree : FpTerm.freeLits (p := 3) (n := 2) [(0, {1, 2}), (1, {0})] (fun _ => none) =
      [(0, {1, 2}), (1, {0})] := by decide
  have hlen : 1 ≤ canonPathLen sampleDNF 3 (fun _ => none) ![1, 0] := by decide
  rcases fpEncode_spec sampleDNF_wf ![1, 0] 1 3 (fun _ => none) hlen with
    ⟨_, hcard, hcodelen, _, _⟩
  refine ⟨by decide, by decide, by decide, rfl, by decide, ?_, ?_, rfl, rfl,
    by rw [fpEncode.eq_def], ?_, by rw [fpDecode.eq_def], ?_, ?_,
    ⟨hcard, hcodelen, fpDecode_fpEncode sampleDNF_wf ![1, 0] hlen⟩,
    fpDNF_card_switching_le sampleDNF_wf (fun _ => none) (by decide : 1 ≤ 2)⟩
  · rw [eval_canonTree sampleDNF_wf 3 _ (by decide),
      show sampleDNF.eval (fill (fun _ => none) ![1, 0]) = true from by decide]
    rfl
  · rw [eval_canonTree sampleDNF_wf 3 _ (by decide),
      show sampleDNF.eval (fill (fun _ => none) ![2, 1]) = false from by decide]
    rfl
  · rw [fpEncode.eq_def]
    simp only [hfl, hfree]
    rw [fpEncode.eq_def]
    decide
  · rw [fpDecode.eq_def]
    simp only [hfl₁]
    simp [decodeStage, fpDecode.eq_def, eraseList]
  · rw [fpDecode.eq_def]
    simp only [hfl₁]
    simp [decodeStage, fpDecode.eq_def, eraseList]

/-! ### Generalized `AND`, generalized parity, and `q = 1 / (p - 1)` phase transition -/

example :
    genNonzeroAnd 3 2 ![1, 2] = 1 ∧
    genNonzeroAnd 3 2 ![0, 2] = 0 ∧
    genParityZero 3 2 ![1, 2] = 1 ∧
    genParityZero 3 2 ![1, 1] = 0 ∧
    fourierL1 (genNonzeroAnd 3 2) = 16 / 9 ∧
    (∑ J : Finset (Fin 2), ∑ z : Fin 2 → ZMod 3,
      fpRestrictWeight 3 2 (1 / 4) J *
        fourierL1 (fun x => genAnd 3 2 0 (J.piecewise x z))) = 25 / 36 ∧
    ((3 : ℝ) - 1) * (1 + 1 / 4) / 3 < 1 ∧
    ¬ (((3 : ℝ) - 1) * (1 + 3 / 4) / 3 < 1) ∧
    fourierTail (genParityZero 3 2) 2 = 2 / 9 := by
  have h1 : ∀ i : Fin 2, (![(1 : ZMod 3), 2] i) ≠ (0 : Fin 2 → ZMod 3) i := by decide
  have h2 : ¬ ∀ i : Fin 2, (![(0 : ZMod 3), 2] i) ≠ (0 : Fin 2 → ZMod 3) i := by decide
  have h3 : (∑ i : Fin 2, ![(1 : ZMod 3), 2] i) = 0 := by decide
  have h4 : (∑ i : Fin 2, ![(1 : ZMod 3), 1] i) ≠ 0 := by decide
  refine ⟨by rw [genNonzeroAnd, genAnd]; exact ite_eq_left_iff.2 fun h => absurd h1 h,
    by rw [genNonzeroAnd, genAnd]; simp only [h2, ↓reduceIte],
    by simp only [genParityZero, h3, ↓reduceIte],
    by simp only [genParityZero, h4, ↓reduceIte],
    by rw [fpFourierL1_genAnd]; norm_num,
    by rw [expect_fpFourierL1_restrict_genAnd]; norm_num,
    (fp_l1_phase_transition (p := 3) (by decide)).1 (by norm_num),
    (fp_l1_phase_transition (p := 3) (by decide)).not.1 (by norm_num),
    by rw [fpFourierTail_genParityZero (by decide)]; norm_num⟩

/-! ### `FpCircuit` evaluation, `FpTree.toDNF`, and LMN `L₂` Fourier tail -/

/-- Depth-1 `FpCircuit 3 2` computing `(x₀ ∈ {1, 2}) ∧ ¬(x₁ ∈ {0})`. -/
private def sampleCircuit : FpCircuit 3 2 where
  size := 4
  gate
    | ⟨0, _⟩ => .lit 0 {1, 2}
    | ⟨1, _⟩ => .lit 1 {0}
    | ⟨2, _⟩ => .not ⟨1, Nat.one_lt_two⟩
    | ⟨3, _⟩ => .and [⟨0, Nat.zero_lt_succ 2⟩, ⟨2, Nat.lt_succ_self 2⟩]
  out := ⟨3, by decide⟩

example :
    sampleCircuit.eval ![1, 2] = true ∧
    sampleCircuit.eval ![0, 2] = false ∧
    sampleCircuit.eval ![2, 0] = false := by
  have hev0 (x : Fin 2 → ZMod 3) :
      sampleCircuit.evalGate x ⟨0, by decide⟩ = decide (x 0 ∈ ({1, 2} : Finset (ZMod 3))) := by
    rw [FpCircuit.evalGate.eq_def]; rfl
  have hev1 (x : Fin 2 → ZMod 3) :
      sampleCircuit.evalGate x ⟨1, by decide⟩ = decide (x 1 ∈ ({0} : Finset (ZMod 3))) := by
    rw [FpCircuit.evalGate.eq_def]; rfl
  have hev2 (x : Fin 2 → ZMod 3) :
      sampleCircuit.evalGate x ⟨2, by decide⟩ = !decide (x 1 ∈ ({0} : Finset (ZMod 3))) := by
    rw [FpCircuit.evalGate.eq_def]
    exact congrArg (!·) (hev1 x)
  have hev (x : Fin 2 → ZMod 3) :
      sampleCircuit.eval x = (decide (x 0 ∈ ({1, 2} : Finset (ZMod 3))) &&
        !decide (x 1 ∈ ({0} : Finset (ZMod 3)))) := by
    rw [FpCircuit.eval, FpCircuit.evalGate.eq_def]
    have hgate : sampleCircuit.gate sampleCircuit.out =
        .and [⟨0, Nat.zero_lt_succ 2⟩, ⟨2, Nat.lt_succ_self 2⟩] := rfl
    rw [hgate]
    simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, Bool.and_true]
    exact congrArg₂ (· && ·) (hev0 x) (hev2 x)
  simp only [hev]
  decide

example :
    let t : FpTree 3 2 := .branch 0 fun | 0 => .leaf 1 | 1 => .leaf 0 | 2 => .leaf 1
    let litCircuit8 : FpCircuit 3 8 := ⟨1, fun | ⟨0, _⟩ => .lit 0 {1}, ⟨0, by decide⟩⟩
    (t.toDNF 1).WellFormed t.depth ∧
    (t.toDNF 1).eval ![0, 1] = true ∧
    (t.toDNF 1).eval ![1, 2] = false ∧
    fourierTail (fun x => if litCircuit8.eval x then (1 : ℂ) else 0) 8 ≤ 1 / 2 := by
  intro t litCircuit8
  refine ⟨t.toDNF_wellFormed 1, (t.toDNF_eval 1 ![0, 1]).2 rfl, ?_, ?_⟩
  · rw [Bool.eq_false_iff]
    intro h
    have h1 := (t.toDNF_eval 1 ![1, 2]).1 h
    norm_num [t, FpTree.eval] at h1
  · have hdepth : litCircuit8.depth = 0 := by rw [FpCircuit.depth, FpCircuit.gateDepth]; rfl
    have h := fpCircuit_fpFourierTail_le (p := 3) (n := 8) (s := 2) (k := 8)
      (by decide) (by decide) litCircuit8 (by rw [hdepth]; decide)
    exact h.trans_eq (by simp [litCircuit8]; norm_num)

end CslibFrontierTests.Computability.Circuit.Boolean.FpFourierSwitching
