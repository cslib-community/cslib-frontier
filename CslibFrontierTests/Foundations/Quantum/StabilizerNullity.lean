/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.StabilizerNullity
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Client Witnesses for `StabilizerNullity`

Concrete finite-dimensional witnesses exercising `pauliSymp`, `hermPauliOp`, `IsCliffordUnitary`
(via the non-Pauli Hadamard gate `H^{⊗2}`), `AdaptiveCliffordT` (using `.clifford`, `.pauliMeas`,
`.tGate`, and `.halt` with classical feed-forward), `stabilizerNullity_adaptive_le`,
`magicLocalHamiltonian_adaptive_tGate_lb`, `toricTwisted_adaptive_tGate_lb`,
`stabilizerRenyi2_energy_nonRobust`, and `psiK_nullity_vs_renyi2`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.StabilizerNullity

open Cslib.Quantum Cslib.BitString Matrix

private noncomputable def hadamard2 : Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
  ⟨hadamardN 2, hadamardN_mem_unitaryGroup 2⟩

private lemma hadamardN2_ne_one : hadamardN 2 ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h (0 : Fin 2 → Bool)) (fun _ => true)
  rw [hadamardN_apply, Matrix.one_apply, ite_eq_right (by decide), zero_dotProduct,
    show (0 : Bool) = false from rfl, signVal_false, Complex.ofReal_one, mul_one] at h01
  norm_num at h01

private lemma hadamardN_mul_pauliXPow_mul_hadamardN {n : ℕ} (a : Fin n → Bool) :
    hadamardN n * pauliXPow a * hadamardN n = pauliZPow a := by
  have hcancel (u : Fin n → Bool) : u + a + a = u :=
    funext fun i => by change ((u i ^^ a i) ^^ a i) = u i; cases u i <;> cases a i <;> rfl
  have hmul : hadamardN n * pauliXPow a = pauliZPow a * hadamardN n := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (y + a)
      (fun w _ hw => by
        rw [pauliXPow_apply, ite_eq_right (fun heq => hw (by rw [heq, hcancel])), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Matrix.mul_apply, Finset.sum_eq_single x
      (fun w _ hw => by rw [pauliZPow_apply, ite_eq_right hw.symm, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [pauliXPow_apply, ite_eq_left (hcancel y).symm, mul_one, pauliZPow_apply,
      ite_eq_left rfl, hadamardN_apply, hadamardN_apply, dotProduct_add,
      show signVal (x ⬝ᵥ y + x ⬝ᵥ a) = signVal (x ⬝ᵥ y) * signVal (x ⬝ᵥ a) from signVal_xor _ _,
      Complex.ofReal_mul, dotProduct_comm a x]
    ring
  rw [hmul, Matrix.mul_assoc, hadamardN_mul_self, Matrix.mul_one]

private lemma hadamard2_isClifford : IsCliffordUnitary hadamard2 := by
  intro p
  let x' := (toZModSpace (Fin 2)).symm p.1
  let z' := (toZModSpace (Fin 2)).symm p.2
  have hZ : hadamardN 2 * pauliZPow z' * hadamardN 2 = pauliXPow z' := by
    have hX := hadamardN_mul_pauliXPow_mul_hadamardN z'
    calc hadamardN 2 * pauliZPow z' * hadamardN 2
        = hadamardN 2 * (hadamardN 2 * pauliXPow z' * hadamardN 2) * hadamardN 2 := by rw [hX]
      _ = (hadamardN 2 * hadamardN 2) * pauliXPow z' * (hadamardN 2 * hadamardN 2) := by
          noncomm_ring
      _ = pauliXPow z' := by rw [hadamardN_mul_self, Matrix.one_mul, Matrix.mul_one]
  have hy : yCount (p.2, p.1) = yCount p := by
    unfold yCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  refine ⟨(p.2, p.1), z' ⬝ᵥ x', ?_⟩
  change hadamardN 2 * hermPauliOp p * (hadamardN 2)ᴴ = _
  rw [(hadamardN_isHermitian 2).eq, hermPauliOp, hermPauliOp, hy,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hmid : hadamardN 2 * (pauliXPow x' * pauliZPow z') * hadamardN 2 =
      (signVal (z' ⬝ᵥ x') : ℂ) • (pauliXPow z' * pauliZPow x') := by
    calc hadamardN 2 * (pauliXPow x' * pauliZPow z') * hadamardN 2
        = (hadamardN 2 * pauliXPow x' * hadamardN 2) *
            (hadamardN 2 * pauliZPow z' * hadamardN 2) := by
          calc hadamardN 2 * (pauliXPow x' * pauliZPow z') * hadamardN 2
              = hadamardN 2 * pauliXPow x' * (1 * pauliZPow z') * hadamardN 2 := by noncomm_ring
            _ = hadamardN 2 * pauliXPow x' *
                  ((hadamardN 2 * hadamardN 2) * pauliZPow z') * hadamardN 2 := by
                rw [hadamardN_mul_self]
            _ = _ := by noncomm_ring
      _ = pauliZPow x' * pauliXPow z' := by rw [hadamardN_mul_pauliXPow_mul_hadamardN, hZ]
      _ = (signVal (z' ⬝ᵥ x') : ℂ) • (pauliXPow z' * pauliZPow x') := pauliZPow_mul_pauliXPow z' x'
  rw [hmid, smul_smul]
  congr 1
  cases z' ⬝ᵥ x' <;> simp [signVal, mul_comm]

/-- A concrete adaptive Clifford + `T` circuit on 2 qubits exercising `.clifford` (`H^{⊗2}`),
`.pauliMeas` (projective `Z₀` measurement), classical feed-forward branching, `.tGate`, and `.halt`.
-/
noncomputable def adaptiveCliffordTWitnessCircuit : AdaptiveCliffordT (2 + 0) 1 :=
  .clifford hadamard2 hadamard2_isClifford
    (.pauliMeas (0, Pi.single 0 1)
      (.tGate 0 .halt)
      (.clifford hadamard2 hadamard2_isClifford (.tGate 1 .halt)))

/-- Single-qubit `X` and `Z` symplectic vectors have `pauliSymp = 1` and anticommute. -/
theorem pauliSymp_single_qubit_witness :
    let px : PauliVec 1 := (fun _ => 1, 0)
    let pz : PauliVec 1 := (0, fun _ => 1)
    pauliSymp px pz = 1 ∧
      hermPauliOp px * hermPauliOp pz = -(hermPauliOp pz * hermPauliOp px) := by
  intro px pz
  have hsymp : pauliSymp px pz = 1 := rfl
  have hcomm := hermPauliOp_mul_comm_iff px pz
  rw [hsymp] at hcomm
  refine ⟨hsymp, ?_⟩
  simpa only [one_ne_zero, ↓reduceIte, neg_smul, one_smul] using hcomm

/-- Non-degenerate adaptive Clifford + `T` circuit witness on `magicLocalHamiltonian 2` using a
non-identity Clifford unitary (`H^{⊗2}`), mid-circuit Pauli measurement with feed-forward, and one
`T`-gate per branch, verifying `IsDensityMatrix`, `stabilizerNullity ≤ 1`, and the adaptive energy
lower bound `(2 - 1) / 2 * ((2 - √2) / 4)`. -/
theorem adaptive_circuit_witness :
    hadamardN 2 ≠ 1 ∧
      IsDensityMatrix (adaptiveCliffordTWitnessCircuit.outputSystemState 2 0) ∧
      (∀ b ∈ adaptiveCliffordTWitnessCircuit.branches (ket (fun _ => false)),
        0 < b.1 ∧ ‖b.2‖ = 1 ∧ stabilizerNullity b.2 ≤ 1) ∧
      (1 / 2 : ℝ) * ((2 - Real.sqrt 2) / 4) ≤
        (magicLocalHamiltonian 2).energy
          (adaptiveCliffordTWitnessCircuit.outputSystemState 2 0) := by
  have hlb := magicLocalHamiltonian_adaptive_tGate_lb adaptiveCliffordTWitnessCircuit
  norm_num at hlb
  exact ⟨hadamardN2_ne_one, adaptiveCliffordTWitnessCircuit.isDensityMatrix_outputSystemState,
    stabilizerNullity_adaptive_le adaptiveCliffordTWitnessCircuit, hlb⟩

/-- Concrete instances of `toricTwisted_adaptive_tGate_lb`, `magicLocalHamiltonian_frustrationFree`,
`stabilizerRenyi2_energy_nonRobust` (at `ε = 1 / 2`, exercising the full `(0, 1]` range), and
`psiK_nullity_vs_renyi2`. -/
theorem separation_and_toric_witness :
    let C : AdaptiveCliffordT (2 * 3 * 3 + 0) 0 := .halt
    ((toricTwistedHamiltonian 3).energy (C.outputSystemState (2 * 3 * 3) 0) >
        ((((3 / 3) ^ 2 : ℕ) : ℝ) / (4 * (3 : ℝ) * (3 : ℝ))) * ((2 - Real.sqrt 2) / 4)) ∧
    (∃ ψ : Qubits 1, ‖ψ‖ = 1 ∧
      (magicLocalHamiltonian 1).energy (pureState ψ) ≤ 1 / 2 ∧
      stabilizerRenyi2 ψ ≤ 4 * Real.logb 2 2 + 4) ∧
    (‖psiK 1‖ = 1 ∧ stabilizerNullity (psiK 1) = 1 ∧ stabilizerRenyi2 (psiK 1) < 16) := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hlb := toricTwisted_adaptive_tGate_lb (by omega) C hle
    norm_num at hlb
  · obtain ⟨ψ, hnorm, he, _, hm2⟩ :=
      stabilizerRenyi2_energy_nonRobust (magicLocalHamiltonian 1)
        (magicLocalHamiltonian_frustrationFree 1) (ε := 1 / 2) (by norm_num) (by norm_num)
    refine ⟨ψ, hnorm, he, ?_⟩
    simpa only [one_div_div, div_one] using hm2
  · obtain ⟨hn, _, hnull, _, hm2⟩ := psiK_nullity_vs_renyi2 (K := 1) le_rfl
    exact ⟨hn, hnull, hm2⟩

/-- Exercising relaxed hypotheses on `stabilizerNullity_clifford_le` (no unit-norm hypothesis) and
`toricTwisted_adaptive_tGate_lb` (at `L = 1`). -/
theorem relaxed_hypotheses_witness :
    (∃ U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ,
      IsCliffordUnitary U ∧
        stabilizerNullity (unitaryEquiv U ((2 : ℂ) • ket (fun _ : Fin 2 => false))) ≤
          stabilizerNullity ((2 : ℂ) • ket (fun _ : Fin 2 => false))) ∧
    (∀ (C : AdaptiveCliffordT (2 * 1 * 1 + 0) 0),
      (toricTwistedHamiltonian 1).energy (C.outputSystemState (2 * 1 * 1) 0) ≤
        ((((1 / 3) ^ 2 : ℕ) : ℝ) / (4 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) *
          ((2 - Real.sqrt 2) / 4) →
      ((((1 / 3) ^ 2 : ℕ) : ℝ) / 2) ≤ ((0 : ℕ) : ℝ)) :=
  ⟨⟨hadamard2, hadamard2_isClifford, stabilizerNullity_clifford_le hadamard2_isClifford _⟩,
    fun C h => toricTwisted_adaptive_tGate_lb le_rfl C h⟩

/-- Non-commuting-`P₂` witness (`N = 3, K = 2`, `P₁ 0 = Z₀`, `P₂ 0 = X₀ X₂`, `P₁ 1 = Z₁`,
`P₂ 1 = X₁ Z₂`) with `ω(P₂ 0, P₂ 1) = 1`, exercising `isotropic_centralizer_dim_le`,
`stabilizerNullity_energy_lb`, and `adaptive_tGate_energy_lb` without `ω(P₂ i, P₂ j) = 0` or an
explicit `hpair` hypothesis on the energy bounds. -/
theorem noncommuting_P2_witness :
    let P₁ : Fin 2 → PauliVec 3 := ![((0 : Fin 3 → ZMod 2), ![1, 0, 0]), (0, ![0, 1, 0])]
    let P₂ : Fin 2 → PauliVec 3 := ![((![1, 0, 1] : Fin 3 → ZMod 2), 0), (![0, 1, 0], ![0, 0, 1])]
    pauliSymp (P₂ 0) (P₂ 1) = 1 ∧
      Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (PauliVec 3)) +
          (Finset.univ : Finset (Fin 2)).card ≤ 3 ∧
      ∃ H : CheckHamiltonian 3 2,
        (∀ i, H.checks i = (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i))) ∧
        (max (0 : ℝ) ((2 : ℝ) - (stabilizerNullity (ket (fun _ : Fin (3 + 0) => false)) : ℝ)) /
            (2 : ℝ)) * ((2 - Real.sqrt 2) / 4) ≤
          H.energy (systemReducedState 3 0 (ket (fun _ => false))) ∧
        (max (0 : ℝ) ((2 : ℝ) - ((0 : ℕ) : ℝ)) / (2 : ℝ)) * ((2 - Real.sqrt 2) / 4) ≤
          H.energy
            ((AdaptiveCliffordT.halt : AdaptiveCliffordT (3 + 0) 0).outputSystemState 3 0) := by
  intro P₁ P₂
  have hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1 := by decide
  have hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 := by
    decide
  let H : CheckHamiltonian 3 2 :=
    { checks := fun i => (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i))
      isHermitian := fun i => by
        rw [IsHermitian, conjTranspose_smul, conjTranspose_add, (hermPauliOp_isHermitian _).eq,
          (hermPauliOp_isHermitian _).eq]
        congr 1
        simp only [one_div, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      sq_eq_one := fun i => by
        have hanti : hermPauliOp (P₁ i) * hermPauliOp (P₂ i) +
            hermPauliOp (P₂ i) * hermPauliOp (P₁ i) = 0 := by
          rw [hermPauliOp_mul_comm_iff, hpair i, ite_eq_right one_ne_zero, neg_one_smul,
            neg_add_cancel]
        have hsq2 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * 2 = 1 := by
          rw [one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
          norm_num
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
          hermPauliOp_mul_self, hermPauliOp_mul_self]
        have hadd : (1 : Matrix _ _ ℂ) + hermPauliOp (P₁ i) * hermPauliOp (P₂ i) +
            (hermPauliOp (P₂ i) * hermPauliOp (P₁ i) + 1) = (2 : ℂ) • 1 := by
          calc _ = ((1 : Matrix _ _ ℂ) + 1) + (hermPauliOp (P₁ i) * hermPauliOp (P₂ i) +
                hermPauliOp (P₂ i) * hermPauliOp (P₁ i)) := by abel
            _ = (2 : ℂ) • 1 := by rw [hanti, add_zero, two_smul]
        rw [hadd, smul_smul, hsq2, one_smul] }
  refine ⟨by decide, isotropic_centralizer_dim_le P₁ P₂ hpair hcomm ⊥
    (fun _ hp _ _ => by rcases hp with rfl; exact pauliSymp_zero_left _) Finset.univ
    (fun _ _ _ hq => by
      rcases hq with rfl
      exact ⟨pauliSymp_zero_left _, pauliSymp_zero_left _⟩),
    H, fun _ => rfl, stabilizerNullity_energy_lb H (Function.Embedding.refl _) P₁ P₂ hcomm
      (fun _ => rfl) (norm_ket _),
    adaptive_tGate_energy_lb H (Function.Embedding.refl _) P₁ P₂ hcomm (fun _ => rfl)
      (.halt : AdaptiveCliffordT (3 + 0) 0)⟩

end CslibFrontierTests.Foundations.Quantum.StabilizerNullity
