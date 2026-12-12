/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Activation
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Activity
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ActivityBounds
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Capacity
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.CapacityCircuit
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Components
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.InnerProduct
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Menus
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.PendingBias
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Potential
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ScalarActivity
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SupportBound
import CslibFrontier.Computability.Circuit.Frontier.TwoSidedWitness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Weighted-threshold activity, capacity, cut, pending-bias, support, and strict-margin tests

Consolidated boundary and non-vacuity witnesses for Hamming-ball activity bounds, scalar-block
capacity decompositions, mixed-activation / cut / direction-menu / pending-bias bounds, Cover
coding, strict-margin unique sinks, and `n = 2,000,000` quantitative regressions separating the
direct-support, random-cut, and incidence bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WeightedThresholdBounds

open Cslib Cslib.Circuits Cslib.BitString Finset Matrix
open Cslib.Circuits.Boolean.WeightedThreshold

/-! ### Shared concrete circuits and 1-bit rectangle-freeness -/

private def readInput : Program signature 1 1 :=
  Program.empty.gate ⟨⟨1, fun _ => 1, 1⟩, fun _ => .input 0⟩

private def negatePrior : Program signature 1 2 :=
  readInput.gate ⟨⟨1, fun _ => -1, 0⟩, fun _ => .gate 0⟩

private def withUnused : Program signature 1 3 :=
  negatePrior.gate ⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩

private theorem negatePrior_eval (x : Fin 1 → Bool) :
    negatePrior.eval interpretation x 1 = !x 0 := by
  have hread : negatePrior.eval interpretation x 0 = x 0 := by
    change readInput.eval interpretation x (Fin.last 0) = x 0
    rw [readInput, Program.eval_gate_last]
    cases hx : x 0 <;> simp [Line.eval, interpretation, hx]
  change (readInput.gate _).eval interpretation x (Fin.last 1) = !x 0
  rw [Program.eval_gate_last]
  change decide ((0 : ℝ) ≤ ∑ _ : Fin 1, (-1 : ℝ) *
    (negatePrior.eval interpretation x 0).toNat) = !x 0
  rw [hread]
  cases x 0 <;> simp

private def negateCircuit : Circuit signature 1 1 := ⟨negatePrior, fun _ => .gate 1⟩

private theorem oneBit_rectangleFree (f : (Fin 1 → Bool) → Bool) (b : Bool) :
    Frontier.RectangleFree {x | f x = b} 2 := by
  apply Frontier.rectangleFree_iff.mpr
  intro X A B _
  by_cases h : (0 : Fin 1) ∈ X
  · right
    have hX : X = Set.univ := by ext i; fin_cases i; simp [h]
    subst X
    have : B.ncard ≤ 1 := by simpa using Set.ncard_le_ncard (Set.subset_univ B)
    omega
  · left
    have hX : X = ∅ := by ext i; fin_cases i; simp [h]
    subst X
    have : A.ncard ≤ 1 := by simpa using Set.ncard_le_ncard (Set.subset_univ A)
    omega

private abbrev andCircuit : Circuit signature 2 1 :=
  ⟨Program.empty.gate ⟨⟨2, fun _ => 1, 2⟩, Wire.input⟩, fun _ => .gate 0⟩

private theorem andCircuit_computes (x y : Fin 1 → Bool) :
    andCircuit.eval interpretation
      (inputOfSplit (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm x y) 0 = x ⬝ᵥ y := by
  change (Program.empty.gate _).eval interpretation _ (Fin.last 0) = _
  rw [Program.eval_gate_last]
  cases hx : x 0 <;> cases hy : y 0 <;>
    dsimp only [Line.eval, interpretation, Function.comp_apply, Wire.elim] <;>
    norm_num [Fin.sum_univ_two, inputOfSplit, finSumFinEquiv, Fin.addCases,
      dotProduct, Bool.mul_eq_and, hx, hy]

/-! ### Activity bounds and inner-product activity boundaries -/

/-- Hamming-ball counts at zero/partial/oversized radii and non-injective coordinate expansion. -/
example :
    #{x : Fin 3 → Bool | weight x ≤ 0} = 1 ∧
    #{x : Fin 3 → Bool | weight x ≤ 1} = 4 ∧
    #{x : Fin 3 → Bool | weight x ≤ 5} = 8 ∧
    weight ((fun _ : Fin 1 => true) ∘ (fun _ : Fin 2 => 0)) > weight (fun _ : Fin 1 => true) := by
  decide

private def trueGate : Program signature 0 1 :=
  Program.empty.gate ⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩

/-- A nullary active gate has `inputActivity = 0 < 1 = gateActivity`. -/
example : inputActivity trueGate = 0 ∧ gateActivity trueGate = 1 := by
  have hEval (x : Fin 0 → Bool) : trueGate.eval interpretation x 0 = true := by
    change (Program.empty.gate _).eval interpretation x (Fin.last 0) = true
    rw [Program.eval_gate_last]
    norm_num [Line.eval, interpretation]
  refine ⟨Nat.eq_zero_of_le_zero (by simpa [inputGates] using inputActivity_le_card trueGate),
    Nat.le_antisymm (gateActivity_le trueGate) ?_⟩
  have h := (gateActivity_le_iff trueGate).mp le_rfl Fin.elim0
  simpa [weight_eq_sum_toNat, hEval] using h

/-- Optimized binomial bound requires `e ≤ q`; one threshold gate cannot compute 4-bit IP;
`andCircuit` achieves `inputActivity = gateActivity = 1` and `≥ 2` attainable transcripts. -/
example :
    (¬ (∑ j ∈ range 5, ((1 : ℕ).choose j : ℝ)) ≤ (Real.exp 1 / 4) ^ (4 : ℕ)) ∧
    (inputActivity andCircuit.program = 1 ∧ gateActivity andCircuit.program = 1 ∧
      2 ≤ (attainableTranscripts andCircuit.program).card) ∧
    (∀ (p : Program signature 8 1) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
        (readout : (Fin 1 → Bool) → Bool),
      ¬ ∀ x y, readout (p.eval interpretation (inputOfSplit split x y)) = x ⬝ᵥ y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hpow : (3 / 4 : ℝ) ^ (4 : ℕ) < 1 := by norm_num
    have hle : (Real.exp 1 / 4) ^ (4 : ℕ) ≤ (3 / 4 : ℝ) ^ (4 : ℕ) := by
      gcongr
      exact le_of_lt Real.exp_one_lt_three
    norm_num [sum_range_succ, Nat.choose] at h
    linarith
  · have hpos := inputActivity_pos_of_dotProduct andCircuit.program
      (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm (fun z => z 0) (by decide)
      andCircuit_computes
    have hle := inputActivity_le_card andCircuit.program
    have hcard : (inputGates andCircuit.program).card ≤ 1 := by
      simpa using card_le_univ (inputGates andCircuit.program)
    have hgle := inputActivity_le_gateActivity andCircuit.program
    have hgcard : gateActivity andCircuit.program ≤ 1 := gateActivity_le andCircuit.program
    have htr : 2 ≤ (attainableTranscripts andCircuit.program).card ^ 2 :=
      two_pow_le_card_attainableTranscripts_sq_of_dotProduct andCircuit.program
        (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm (fun z => z 0) andCircuit_computes
    refine ⟨by omega, by omega, by nlinarith⟩
  · intro p split readout h
    have hpos := inputActivity_pos_of_dotProduct p split readout (by decide) h
    have hle := inputActivity_le_gateActivity p
    have hg_le := gateActivity_le p
    have hg : gateActivity p = 1 := by omega
    have hrpow := gateActivity_mul_rpow_le_of_dotProduct p split readout (by decide) h
    rw [Fintype.card_fin, hg] at hrpow
    norm_num at hrpow
    have h4 := (inv_mul_le_iff₀ (Real.exp_pos 1)).mp hrpow
    linarith [Real.exp_one_lt_three]

/-! ### Scalar-block capacity decompositions and circuit costs -/

example :
    ¬ ChangesAtMost (fun t : ℕ => decide (2 ≤ t)) 0 ∧
    (BlockKind.oneDim 0).cost = 1 ∧ (BlockKind.oneDim 1).cost = 4 ∧
    (BlockKind.oneDim 3).cost = 12 ∧ (BlockKind.summary 2).cost = 2 := by
  refine ⟨fun h => ?_, by decide, by decide, by decide, by decide⟩
  have := h id monotone_id {1} (by simp)
  simp at this

example {n : ℕ} {H : Type*} (prev next : (Fin n → Bool) → H) :
    ¬ (BlockKind.summary 0).Step prev next := by
  intro h
  obtain ⟨σ, _, _⟩ := h ∅
  exact Fin.elim0 (σ fun _ => false)

private def coordinateScalar : BlockDecomposition (fun x : Fin 1 → Bool => x 0) Bool where
  length := 1
  kind := fun _ => .oneDim 1
  history := fun i x => if i = 0 then false else x 0
  output := id
  history_zero := by simp
  step := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    refine ⟨fun _ => 1, fun _ t => decide ((1 : ℝ) ≤ t),
      fun _ => ChangesAtMost.decide_le 1, fun x => ?_⟩
    cases hx : x 0 <;> simp [weightedSum, hx]
  output_history := by simp

private theorem withUnused_inputGates : inputGates withUnused = {0} := by
  ext gate
  simp only [mem_inputGates]
  fin_cases gate
  · change (∃ i, lineWeight (⟨⟨1, fun _ => 1, 1⟩, fun _ => .input 0⟩ :
      Line signature 1 3) (.input i) ≠ 0) ↔ _
    simp [lineWeight]
  · change (∃ i, lineWeight (⟨⟨1, fun _ => -1, 0⟩, fun _ => .gate 0⟩ :
      Line signature 1 3) (.input i) ≠ 0) ↔ _
    simp [lineWeight]
  · change (∃ i, lineWeight ((⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩ :
      Line signature 1 2).mapWires Wire.Renaming.castSucc) (.input i) ≠ 0) ↔ _
    have hz (i : Fin 1) : lineWeight
        ((⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩ : Line signature 1 2).mapWires
          Wire.Renaming.castSucc) (.input i) = 0 :=
      Finset.sum_eq_zero fun a _ => a.elim0
    simp only [hz, ne_eq, not_true_eq_false, exists_false, Finset.mem_singleton]
    decide

example (readout : (Fin 3 → Bool) → Bool) (x : Fin 1 → Bool) :
    coordinateScalar.cost = 4 ∧
    (blockDecomposition withUnused readout).cost = 4 ∧
    (blockDecomposition withUnused (fun z => z 1)).history 2 x 1 = !x 0 ∧
    (blockDecomposition withUnused (fun z => z 1)).history 2 x 2 = false ∧
    (blockDecomposition withUnused (fun z => z 1)).history 3 x 2 = true := by
  refine ⟨by simp [coordinateScalar, BlockDecomposition.cost, BlockKind.cost],
    by simp [cost_blockDecomposition, withUnused_inputGates], ?_, rfl, ?_⟩
  · change (negatePrior.gate _).eval interpretation x (Fin.castSucc 1) = !x 0
    rw [Program.eval_gate_castSucc]
    exact negatePrior_eval x
  · change (negatePrior.gate _).eval interpretation x (Fin.last 2) = true
    rw [Program.eval_gate_last]
    simp [Line.eval, interpretation]

/-! ### Mixed-activation, cut, support, block-excess, pending-bias, and direction-menu clients -/

private def constActivationCircuit : Circuit activationSignature 1 1 :=
  ⟨Program.empty.gate ⟨⟨1, fun _ => 1, fun _ => false⟩, fun _ => .input 0⟩, fun _ => .gate 0⟩

example :
    2 ^ 1 < 4 * 2 ^ 2 *
      ∏ _ ∈ activationInputGates constActivationCircuit.program, max 1 (4 * 0) := by
  refine circuit_two_pow_lt_of_activations (f := fun _ => false) constActivationCircuit
    ⟨(0 : Fin 1), rfl⟩ (fun _ => 0) (fun j _ => ?_) (fun x => ?_) (oneBit_rectangleFree _)
  · fin_cases j
    exact ChangesAtMost.const false
  · change (Program.empty.gate _).eval activationInterpretation x (Fin.last 0) = false
    rw [Program.eval_gate_last]
    rfl

example :
    (2 : ℝ) < 9 * (inputGates negateCircuit.program).card +
      3 * (Nat.log 2 (1 + (inputGates negateCircuit.program).card) : ℝ) + 7 ∧
    1 < (inputGates negateCircuit.program).card + 2 * 1 ∧
    (pendingBiasStates negatePrior 1).card ≤ 2 ∧
    2 ^ 1 < 4 * 2 ^ 2 * ∏ a : Fin negateCircuit.size,
      min (4 ^ (directionGates negateCircuit.program id a).card)
        (max 1 (4 * directionMenuSum negateCircuit.program id a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := circuit_two_mul_lt_of_inputSupport_card_le_three
      negateCircuit ⟨(1 : Fin 2), rfl⟩ negatePrior_eval (oneBit_rectangleFree _)
      (fun gate => (Finset.card_le_univ _).trans (by decide)) 0 (k := 1) le_rfl
    norm_num at h ⊢
    linarith
  · exact circuit_lt_of_inputSupport_card_le_two negateCircuit ⟨(1 : Fin 2), rfl⟩
      negatePrior_eval (oneBit_rectangleFree _)
      (fun _ => le_trans (Finset.card_le_univ _) (by decide)) (L := 1) le_rfl
  · refine card_pendingBiasStates_le_add_one_of_row_const negatePrior 1 (fun _ => -1) fun i j => ?_
    fin_cases i; fin_cases j
    change lineWeight (negatePrior.lines (Fin.last 1)) (.gate 0) = -1
    rw [negatePrior, Program.lines_gate_last]
    change (∑ a : Fin 1 with (Wire.gate 0 : Wire 1 2) = Wire.gate 0, (-1 : ℝ)) = -1
    simp
  · exact circuit_two_pow_lt_of_directionMenus negateCircuit ⟨(1 : Fin 2), rfl⟩ id
      (inputWeight negateCircuit.program) (fun _ => 1)
      (fun _ _ => (one_smul ℝ _).symm) negatePrior_eval (oneBit_rectangleFree _)

/-! ### Pending-bias column-lattice box separation and boundary checks -/

-- Columns `(1, 1)` (twice) and `(0, -m)` (twice) yield a lattice box of size at most 9
-- inside an ambient product box of size `3 * (3 + 2 * m)` for every `m ≥ 3` (e.g. `9 < 771` at
-- `m = 127`), while the empty row family has a single empty state.
example (m : ℕ) (hm : 3 ≤ m) :
    let w : Fin 2 → Fin 4 → ℤ := ![![1, 1, 0, 0], ![1, 1, -(m : ℤ), -(m : ℤ)]]
    (biasLatticeBox w).card ≤ 9 ∧
      ∏ i : Fin 2, (1 + ∑ j : Fin 4, (w i j).natAbs) = 3 * (3 + 2 * m) ∧
      (biasLatticeBox (Fin.elim0 : Fin 0 → Fin 2 → ℤ)).card = 1 := by
  intro w
  have hrow0 : 1 + ∑ j : Fin 4, (w 0 j).natAbs = 3 := by
    simp [w, Fin.sum_univ_four]
  have hrow1 : 1 + ∑ j : Fin 4, (w 1 j).natAbs = 3 + 2 * m := by
    simp only [w, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.natAbs_one, Int.natAbs_neg, Int.natAbs_natCast]
    omega
  have hrel (v : biasLatticeBox w) :
      ∃ q : ℕ, q < 3 ∧ (v.val 1).val = (v.val 0).val + m * q := by
    obtain ⟨z, hz⟩ := (mem_biasLatticeBox w v.val).mp v.property
    have h0 := hz 0
    have h1 := hz 1
    have hneg : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
    simp only [w, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, zero_mul, add_zero, le_refl, zero_le_one, hneg, ↓reduceIte, neg_neg] at h0 h1
    have hlt0 : (v.val 0).val < 3 := hrow0 ▸ (v.val 0).isLt
    have hlt1 : (v.val 1).val < 3 + 2 * m := hrow1 ▸ (v.val 1).isLt
    have hdiff : ((v.val 1).val : ℤ) - (v.val 0).val = (m : ℤ) * (2 - z 2 - z 3) := by linarith
    have hq0 : 0 ≤ 2 - z 2 - z 3 := by nlinarith
    have hq2 : 2 - z 2 - z 3 < 3 := by nlinarith
    refine ⟨(2 - z 2 - z 3).toNat, by omega, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hq0]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Fintype.card_coe (biasLatticeBox w)]
    refine (Fintype.card_le_of_injective (fun v : biasLatticeBox w =>
      ((⟨(v.val 0).val, hrow0 ▸ (v.val 0).isLt⟩ : Fin 3),
       (⟨(hrel v).choose, (hrel v).choose_spec.1⟩ : Fin 3))) fun u v huv => ?_).trans_eq
      (by decide)
    apply Subtype.ext
    funext i
    have h0 : (u.val 0).val = (v.val 0).val := congrArg (fun p => p.fst.val) huv
    have hq : (hrel u).choose = (hrel v).choose := congrArg (fun p => p.snd.val) huv
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext (((hrel u).choose_spec.2.trans (by rw [hq, h0])).trans
        (hrel v).choose_spec.2.symm)
  · simp [Fin.prod_univ_two, hrow0, hrow1]
  · refine card_eq_one.mpr ⟨fun i => i.elim0, eq_singleton_iff_unique_mem.mpr ⟨?_, fun _ _ =>
      funext fun i => i.elim0⟩⟩
    rw [mem_biasLatticeBox]
    exact ⟨fun _ => 0, fun i => i.elim0⟩

-- Concrete program witness: gate 1 has integer weight `-3` on gate 0, so the column-lattice bound
-- gives at most `2` pending-bias states (matching the exact count) strictly below the ambient
-- product box size `4`.
example :
    let p : Program signature 1 2 :=
      readInput.gate ⟨⟨1, fun _ => -3, 0⟩, fun _ => .gate 0⟩
    (pendingBiasStates p 1).card ≤ 2 ∧
      ∏ _i ∈ (univ : Finset (Fin 1)), (1 + ∑ _j : Fin 1, ((-3 : ℤ)).natAbs) = 4 := by
  intro p
  have hw : ∀ i ∈ (univ : Finset (Fin 1)), ∀ j : Fin 1,
      gateWeight p ⟨1 + i.val, by omega⟩ ⟨j.val, by have := i.isLt; omega⟩ = (-3 : ℤ) := by
    intro i _ j
    fin_cases i
    fin_cases j
    change lineWeight (p.lines (Fin.last 1)) (.gate 0) = ((-3 : ℤ) : ℝ)
    rw [show p = readInput.gate ⟨⟨1, fun _ => -3, 0⟩, fun _ => .gate 0⟩ from rfl,
      Program.lines_gate_last]
    change (∑ _a : Fin 1 with (Wire.gate 0 : Wire 1 2) = Wire.gate 0, (-3 : ℝ)) = ((-3 : ℤ) : ℝ)
    simp
  refine ⟨(card_pendingBiasStates_le_latticeBox p 1 univ
    (fun _ _ h => funext fun i => h i (mem_univ i)) (fun _ _ => -3) hw).trans ?_, by decide⟩
  rw [← Fintype.card_coe (biasLatticeBox _)]
  refine (Fintype.card_le_of_injective
    (fun v : biasLatticeBox (fun (_ : (univ : Finset (Fin 1))) (_ : Fin 1) => (-3 : ℤ)) =>
      decide ((v.val ⟨0, mem_univ 0⟩).val = 0)) fun u v huv => ?_).trans_eq (by decide)
  obtain ⟨zu, hzu⟩ := (mem_biasLatticeBox _ u.val).mp u.property
  obtain ⟨zv, hzv⟩ := (mem_biasLatticeBox _ v.val).mp v.property
  have hu := hzu ⟨0, mem_univ 0⟩
  have hv := hzv ⟨0, mem_univ 0⟩
  simp only [Fin.sum_univ_one, show ¬ ((0 : ℤ) ≤ -3) by omega, ↓reduceIte, neg_neg] at hu hv
  have hult := (u.val ⟨0, mem_univ 0⟩).isLt
  have hvlt := (v.val ⟨0, mem_univ 0⟩).isLt
  simp only [Fin.sum_univ_one, Int.natAbs_neg] at hult hvlt
  have hiff : (u.val ⟨0, mem_univ 0⟩).val = 0 ↔ (v.val ⟨0, mem_univ 0⟩).val = 0 := by
    simpa [decide_eq_decide] using huv
  apply Subtype.ext
  funext i
  obtain ⟨i, hi⟩ := i
  fin_cases i
  exact Fin.ext (by
    change (u.val ⟨0, mem_univ 0⟩).val = (v.val ⟨0, mem_univ 0⟩).val
    omega)

/-! ### Cover coding and strict-margin unique sinks -/

example (z : Fin 3 → Bool) (t : ℕ) (ht : t < BitString.ballSize 3 2) :
    BitString.coverDecode 3 3 (BitString.coverRank 3 z) = z ∧
    BitString.coverRank 2 (BitString.coverDecode 3 2 t) = t ∧
    BitString.weight (BitString.coverDecode 3 2 t) ≤ 2 :=
  ⟨BitString.coverDecode_coverRank z (BitString.weight_le_length z),
   BitString.coverRank_coverDecode ht,
   BitString.weight_coverDecode_le 3 2 t⟩

private def sampleStrictMarginProgram : StrictMarginProgram 1 2 where
  inputWeight i _ := if i = 0 then 2 else 0
  gateWeight i j := if i = 1 ∧ j = 0 then -2 else 0
  threshold i := if i = 0 then 1 else -1
  gateWeight_eq_zero_of_le i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  one_le_abs_score x z i := by
    fin_cases i <;> simp
    · cases x 0 <;> norm_num
    · cases z 0 <;> norm_num

example (fixed : Finset (Fin 2)) (val : Fin 2 → Bool) (x : Fin 1 → Bool) (z : Fin 2 → Bool)
    (i : Fin 2) :
    (sampleStrictMarginProgram.ilpValid (fun _ => 1) x z ↔ z = sampleStrictMarginProgram.eval x) ∧
    sampleStrictMarginProgram.sweep fixed val x z 2 =
      sampleStrictMarginProgram.faceEval fixed val x ∧
    sampleStrictMarginProgram.priority i ≤ (2 + 1) ^ (2 - 1 - i.val) := by
  have habs (j : Fin 2) : |sampleStrictMarginProgram.score x z j| ≤ 1 := by
    fin_cases j <;>
      simp [StrictMarginProgram.score, StrictMarginProgram.inputSum,
        StrictMarginProgram.internalSum, sampleStrictMarginProgram]
    · cases x 0 <;> norm_num
    · cases z 0 <;> norm_num
  refine ⟨sampleStrictMarginProgram.ilpValid_iff_eq_eval habs,
    sampleStrictMarginProgram.sweep_eq_faceEval fixed val x z,
    sampleStrictMarginProgram.priority_le_pow (by norm_num) (fun j k hkj => by
      fin_cases j <;> fin_cases k <;> simp [sampleStrictMarginProgram]) i⟩

/-! ### Quantitative direct-support, random-cut, and incidence regressions -/

section SupportBoundAsymptotics

-- The hypotheses used in the large finite lower-bound clients below are jointly satisfiable.
example : ∃ f : Cslib.BooleanFunction 2000000,
    ∀ b : Bool, Frontier.RectangleFree {x | f x = b} 32000016 := by
  simpa using Frontier.exists_twoSided_rectangleFree 2000000

-- The old bound is compatible with 1,050,000 input-reading gates.
example : 2000000 ≤ 2 * (1050000 + 25) := by norm_num

-- The random-cut theorem rules out that budget and forces at least 1,052,028 gates.
example {g : ℕ} (p : Program signature 2000000 g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction 2000000}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} 32000016)
    (hsupport : ∀ gate, (inputSupport p gate).card ≤ 3) :
    1052028 ≤ (inputGates p).card := by
  have h := le_inputGates_of_inputSupport_card_le p readout hreadout hf hsupport 39
    (k := 25) (by norm_num)
  norm_num at h
  have hsqrt : Real.sqrt 4000000 = 2000 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  rw [hsqrt] at h
  by_contra! hsmall
  have hq : (inputGates p).card ≤ 1052027 := by omega
  have hqR : ((inputGates p).card : ℝ) ≤ 1052027 := by exact_mod_cast hq
  linarith

-- The generic random-cut coefficient is a strict improvement over one half.
example : (1 : ℝ) / (2 * (1 - (1 / 2 : ℝ) ^ 3)) = 4 / 7 ∧ (1 / 2 : ℝ) < 4 / 7 := by
  norm_num

-- The incidence theorem at the same witnessed parameters forces at least 1,321,177 gates.
example {g : ℕ} (p : Program signature 2000000 g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction 2000000}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} 32000016)
    (hsupport : ∀ gate, (inputSupport p gate).card ≤ 3) :
    1321177 ≤ (inputGates p).card := by
  have h := two_mul_lt_inputGates_of_inputSupport_card_le_three
    p readout hreadout hf hsupport 255 (k := 25) (by norm_num)
  by_contra! hsmall
  have hq : (inputGates p).card ≤ 1321176 := by omega
  have hlog : Nat.log 2 (2000000 + (inputGates p).card) ≤ 21 := by
    have h := Nat.log_mono_right (b := 2) (show 2000000 + (inputGates p).card ≤ 3321176
      by omega)
    exact h.trans (by decide)
  have hqR : ((inputGates p).card : ℝ) ≤ 1321176 := by exact_mod_cast hq
  have hlogR : (Nat.log 2 (2000000 + (inputGates p).card) : ℝ) ≤ 21 :=
    by exact_mod_cast hlog
  norm_num at h
  linarith

-- The incidence coefficient exceeds both the previous library endpoint and the transversal
-- comparison obtained by combining the classical rank-three transversal bound with rank two.
example : (4 / 7 : ℝ) < 2 / 3 ∧ (3 / 5 : ℝ) < 2 / 3 := by
  norm_num

end SupportBoundAsymptotics

end CslibFrontierTests.WeightedThresholdBounds
