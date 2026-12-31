/-
Copyright (c) 2026 Christian Reitwiessner, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Circuit.Quantum.CoherentUncompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
# Quantum verification of classical witnesses

`QCMA` uses the ordinary uniform circuit verifiers of `QMA`, but restricts both witness
quantifiers to computational basis states. As in [Aharonov, Naveh][AharonovNaveh2002],
Definition 4, the verifier has completeness `2 / 3` and soundness `1 / 3` on decision problems.

Claim 1 of the same source measures the witness before running the verifier to show
`QCMA ⊆ QMA`. In the library's Hadamard–Toffoli model, which measures at the end, we instead
copy the basis label onto fresh wires and leave them untouched. The different labels prevent
interference between different proofs, without copying an arbitrary quantum state.

## Main definitions

* `Cslib.Complexity.QCMA`: quantum classical Merlin–Arthur.

## Main results

* `Cslib.Complexity.QCMA_subset_QMA`: quantum witnesses can implement classical-witness
  verification without affecting the error bounds.

## References

* [D. Aharonov, T. Naveh, *Quantum NP – A Survey*][AharonovNaveh2002], §2, Definition 4
  and Claim 1, p. 3.
-/

public section

namespace Cslib.Quantum

open Finset GateCode Turing.MultiTapeTM

/-- Record the basis label of the witness outside the original verifier's register. -/
private abbrev recordBasisWitness (V : UniformVerifierFamily) : UniformVerifierFamily where
  witnessLength := V.witnessLength
  width n := V.width n + V.witnessLength n
  gates n := copyBlockCodes n (V.width n) (V.witnessLength n) ++ V.gates n
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    fun_prop
  computableInPolyTime_gates := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    have := V.computableInPolyTime_gates
    fun_prop
  le_width n := (V.le_width n).trans (Nat.le_add_right ..)
  width_pos n := (V.width_pos n).trans_le (Nat.le_add_right ..)
  add_witnessLength_le n := (V.add_witnessLength_le n).trans (Nat.le_add_right ..)
  wellFormed n g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_copyBlockCodes
        ((V.add_witnessLength_le n).trans (Nat.le_add_right ..)) le_rfl
        (Or.inr (V.add_witnessLength_le n)) g hg).2
    · exact (V.wellFormed n g hg).mono (Nat.le_add_right ..)

/-- The retained labels turn acceptance into a weighted sum of the basis-witness probabilities. -/
private theorem acceptProb_recordBasisWitness (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    (recordBasisWitness V).acceptProb x ψ =
      ∑ z, ‖ψ.ofLp z‖ ^ 2 * V.acceptProb x (ket z) := by
  classical
  let n := x.length
  let w := V.witnessLength n
  let W := V.width n
  let N := W + w
  have hw : n + w ≤ W := V.add_witnessLength_le n
  have hW : W ≤ N := Nat.le_add_right W w
  let witness : Fin w ↪ Fin N := blockEmb n (hw.trans hW)
  let active : Fin W ↪ Fin N := blockEmb 0 (by omega)
  let label : Fin w ↪ Fin N := blockEmb W le_rfl
  let X (z : Fin w → Bool) :=
    classicalRun (copyBlockCodes n W w) (glue witness z (inputState N x))
  let branch (z : Fin w → Bool) :=
    (Circuit.ofCodes W (V.gates n)).eval (ket (inputState W (x ++ List.ofFn z)))
  have hcopy : IsClassical N (copyBlockCodes n W w) :=
    isClassical_copyBlockCodes (hw.trans hW) le_rfl (Or.inr hw)
  have hactive (z : Fin w → Bool) : X z ∘ active = inputState W (x ++ List.ofFn z) := by
    funext j
    have hj := j.isLt
    change X z (active j) = _
    rw [← readBit_fin (X z) (active j)]
    change readBit (classicalRun (copyBlockCodes n W w) (glue witness z (inputState N x)))
      (j : ℕ) = _
    rw [readBit_classicalRun_copyBlockCodes (show W + w ≤ N from le_rfl) (Or.inr hw),
      ite_eq_right (by omega), glue_blockEmb_inputState _ _ rfl,
      readBit_of_lt _ (hj.trans_le hW)]
    rfl
  have hlabel (z : Fin w → Bool) (j : Fin w) : X z (label j) = z j := by
    have hj := j.isLt
    have hdisj (i : Fin w) : witness i ≠ label j := by
      intro hi
      have hv := congrArg Fin.val hi
      simp only [witness, label, blockEmb_apply_val] at hv
      have := i.isLt
      omega
    rw [← readBit_fin (X z) (label j)]
    change readBit (classicalRun (copyBlockCodes n W w) (glue witness z (inputState N x)))
      ((j : ℕ) + W) = _
    rw [readBit_classicalRun_copyBlockCodes (show W + w ≤ N from le_rfl) (Or.inr hw),
      ite_eq_left (by omega), show n + ((j : ℕ) + W - W) = (j : ℕ) + n by omega]
    change (readBit _ (label j).val ^^ readBit _ (witness j).val) = _
    rw [readBit_fin, readBit_fin, glue_of_not _ _ _ hdisj, glue_apply_emb]
    have hz : inputState N x (label j) = false :=
      List.getD_eq_default _ _ (by simp only [label, blockEmb_apply_val]; omega)
    rw [hz, Bool.false_xor]
  have hdistinct (z z' : Fin w → Bool) (h : AgreeOff active (X z) (X z')) : z = z' := by
    funext j
    rw [← hlabel z j, ← hlabel z' j]
    exact h (label j) fun i hi => by
      have hv := congrArg Fin.val hi
      simp only [active, label, blockEmb_apply_val, Nat.add_zero] at hv
      have := i.isLt
      omega
  have hprefix (z : Fin w → Bool) :
      (Circuit.ofCodes N (copyBlockCodes n W w)).eval
          (ket (glue witness z (inputState N x))) = ket (X z) :=
    Circuit.eval_ofCodes_ket hcopy _
  have hmap : Circuit.ofCodes N (V.gates n) =
      (Circuit.ofCodes W (V.gates n)).mapWires active := by
    have h := Circuit.ofCodes_map_shift (o := 0) (m := W) (N := N) (by omega) (V.wellFormed n)
    rwa [show GateCode.shift 0 = id from funext GateCode.shift_zero, List.map_id] at h
  have hbranch (z : Fin w → Bool) :
      (Circuit.ofCodes N (V.gates n)).eval (ket (X z)) = embedState active (X z) (branch z) := by
    rw [hmap]
    conv_lhs => rw [← glue_self active (X z), ← embedState_ket]
    rw [Circuit.eval_mapWires_embedState, hactive]
  change measureProb (Circuit.eval (Circuit.ofCodes N (copyBlockCodes n W w ++ V.gates n))
    (embedState witness (inputState N x) ψ)) (accepting N) = _
  rw [Circuit.ofCodes_append, Circuit.eval_append, embedState_eq_sum, map_sum, map_sum]
  simp only [map_smul, hprefix, hbranch, measureProb_sum_embedState active X hdistinct]
  refine sum_congr rfl fun z _ => congrArg (‖ψ.ofLp z‖ ^ 2 * ·) ?_
  rw [measureProb_embedState_accepting (V.width_pos n) ((V.width_pos n).trans_le hW)
    active rfl, V.acceptProb_ket]
  rfl

private example (F : UniformCircuitFamily) (x : List Bool)
    (ψ : Qubits ((UniformVerifierFamily.ofCircuitFamily F).witnessLength x.length)) (hψ : ‖ψ‖ = 1) :
    (recordBasisWitness (.ofCircuitFamily F)).acceptProb x ψ = F.acceptProb x := by
  rw [acceptProb_recordBasisWitness]
  simp only [UniformVerifierFamily.acceptProb_ofCircuitFamily, norm_ket, one_pow, one_mul,
    ← sum_mul, ← EuclideanSpace.norm_sq_eq, hψ]

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Finset

variable {α : Type} {enc : α ↪ List Bool}

/-- Quantum verification with a classical witness, completeness `2 / 3` and soundness `1 / 3`. -/
@[expose] def QCMA (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ V : UniformVerifierFamily, ∀ a,
    (a ∈ A → ∃ w : Fin (V.witnessLength (enc a).length) → Bool,
      2 / 3 ≤ V.acceptProb (enc a) (ket w)) ∧
    (a ∉ A → ∀ w : Fin (V.witnessLength (enc a).length) → Bool,
      V.acceptProb (enc a) (ket w) ≤ 1 / 3)}

/-- `QCMA ⊆ QMA` (Aharonov–Naveh, Claim 1): retain the witness basis label on an untouched
register so the acceptance probability is an average over classical proofs. -/
theorem QCMA_subset_QMA : QCMA enc ⊆ QMA enc := by
  rintro A ⟨V, hV⟩
  refine mem_QMA.mpr ⟨recordBasisWitness V, fun a => ⟨?_, ?_⟩⟩
  · intro ha
    obtain ⟨w, hw⟩ := (hV a).1 ha
    refine ⟨ket w, norm_ket _, ?_⟩
    rw [acceptProb_recordBasisWitness, sum_eq_single w (fun z _ h => by simp [h]) (by simp)]
    simpa using hw
  · intro ha ψ hψ
    rw [acceptProb_recordBasisWitness]
    calc
      _ ≤ ∑ z, ‖ψ.ofLp z‖ ^ 2 * (1 / 3 : ℝ) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ((hV a).2 ha z) (by positivity)
      _ = 1 / 3 := by rw [← sum_mul, ← EuclideanSpace.norm_sq_eq, hψ, one_pow, one_mul]

end Cslib.Complexity
