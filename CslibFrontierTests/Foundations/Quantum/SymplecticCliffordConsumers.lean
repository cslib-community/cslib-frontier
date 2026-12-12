/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.SymplecticCliffordConsumers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Client Witnesses for `SymplecticCliffordConsumers`

Concrete finite-dimensional witnesses exercising all three consumers of
`CslibFrontier/Foundations/Quantum/SymplecticCliffordNormalForm.lean`:
1. `checkHamiltonian_hyperbolic_clifford_equiv_magic_self`,
   `checkHamiltonian_hyperbolic_clifford_equiv_magic`,
   `magicLocalHamiltonianOn_submatrix_append`, and `checkHamiltonian_hyperbolic_tGate_optimal`
   on an entangled 2-qubit `K = 2` commuting hyperbolic Hamiltonian and a `K = 1 < 2 = n`
   rotated hyperbolic Hamiltonian.
2. `exists_stabilizerCode_cliffordEncoder`, `StabilizerCodeCliffordEncoder.encodeUnitary`, and
   `StabilizerCodeCliffordEncoder.encode_stabilizes` on a non-CSS `[[3, 1]]` stabilizer code.
3. `exists_unitStabilizerLabel_ket_zero`, `exists_clifford_stabilizerVec_to_ket_zero`, and
   `clifford_transitive_stabilizerVec` on distinct 1-qubit (`|+⟩` vs a `Y`-eigenstate `|±i⟩`) and
   2-qubit (Bell vs `|00⟩`) stabilizer states, plus `n = 0` boundary checks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Quantum.SymplecticCliffordConsumers

open Cslib.Quantum Cslib.BitString Matrix
open scoped Kronecker

private noncomputable def mkHyperbolicCheckH {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1) : CheckHamiltonian n K where
  checks i := (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i))
  isHermitian i := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, (hermPauliOp_isHermitian _).eq,
      (hermPauliOp_isHermitian _).eq]
    congr 1; simp only [one_div, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  sq_eq_one i := by
    have hanti : hermPauliOp (P₁ i) * hermPauliOp (P₂ i) +
        hermPauliOp (P₂ i) * hermPauliOp (P₁ i) = 0 := by
      rw [hermPauliOp_mul_comm_iff, hpair i, ite_eq_right one_ne_zero, neg_one_smul, neg_add_cancel]
    have h2 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * 2 = 1 := by
      rw [one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
      hermPauliOp_mul_self, hermPauliOp_mul_self]
    have hadd : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        hermPauliOp (P₁ i) * hermPauliOp (P₂ i) +
        (hermPauliOp (P₂ i) * hermPauliOp (P₁ i) + 1) = (2 : ℂ) • 1 := by
      calc _ = ((1 : Matrix _ _ ℂ) + 1) +
            (hermPauliOp (P₁ i) * hermPauliOp (P₂ i) +
             hermPauliOp (P₂ i) * hermPauliOp (P₁ i)) := by abel
        _ = (2 : ℂ) • 1 := by rw [hanti, add_zero, two_smul]
    rw [hadd, smul_smul, h2, one_smul]

/-- Result 1 witness (`n = 2, K = 2`): entangled commuting hyperbolic `CheckHamiltonian` with
`P₁ = ![X₀ X₁, Z₀ Z₁]` and `P₂ = ![Z₀, X₁]` is Clifford-conjugate to `magicLocalHamiltonian 2`
and has a matching `2`-`T`-gate `0`-ancilla preparation circuit (no `< 2`-`T`-gate circuit can
reach zero energy). -/
theorem hyperbolic_two_qubit_magic_witness :
    let P₁ : Fin 2 → PauliVec 2 := ![(![1, 1], 0), (0, ![1, 1])]
    let P₂ : Fin 2 → PauliVec 2 := ![(0, ![1, 0]), (![0, 1], 0)]
    let H := mkHyperbolicCheckH P₁ P₂ (by decide)
    H.IsCommuting ∧
      (∃ U : unitaryGroup (Fin 2 → Bool) ℂ, IsCliffordUnitary U ∧
        H.conjugate U = magicLocalHamiltonian 2) ∧
      (∃ C : AdaptiveCliffordT (2 + 0) 2, H.energy (C.outputSystemState 2 0) = 0) ∧
      (∀ (a t : ℕ) (C : AdaptiveCliffordT (2 + a) t),
        H.energy (C.outputSystemState 2 a) = 0 → 2 ≤ t) := by
  intro P₁ P₂ H
  have hcomm : ∀ i j : Fin 2, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 := by decide
  have hcomm2 : ∀ i j : Fin 2, i ≠ j → pauliSymp (P₂ i) (P₂ j) = 0 := by decide
  have hC : H.IsCommuting := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have h11 : hermPauliOp (P₁ i) * hermPauliOp (P₁ j) =
          hermPauliOp (P₁ j) * hermPauliOp (P₁ i) := by
        rw [hermPauliOp_mul_comm_iff, (hcomm i j hij).1, ite_eq_left rfl, one_smul]
      have h12 : hermPauliOp (P₁ i) * hermPauliOp (P₂ j) =
          hermPauliOp (P₂ j) * hermPauliOp (P₁ i) := by
        rw [hermPauliOp_mul_comm_iff, (hcomm i j hij).2, ite_eq_left rfl, one_smul]
      have h21 : hermPauliOp (P₂ i) * hermPauliOp (P₁ j) =
          hermPauliOp (P₁ j) * hermPauliOp (P₂ i) := by
        rw [hermPauliOp_mul_comm_iff, pauliSymp_comm, (hcomm j i (Ne.symm hij)).2, ite_eq_left rfl,
          one_smul]
      have h22 : hermPauliOp (P₂ i) * hermPauliOp (P₂ j) =
          hermPauliOp (P₂ j) * hermPauliOp (P₂ i) := by
        rw [hermPauliOp_mul_comm_iff, hcomm2 i j hij, ite_eq_left rfl, one_smul]
      dsimp only [H, mkHyperbolicCheckH]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
        mul_add, add_mul, mul_add, mul_add, h11, h12, h21, h22]
      congr 2; abel
  obtain ⟨hup, hlb⟩ := checkHamiltonian_hyperbolic_tGate_optimal H hC P₁ P₂ hcomm (fun _ => rfl)
  refine ⟨hC, checkHamiltonian_hyperbolic_clifford_equiv_magic_self H hC P₁ P₂ hcomm
      (fun _ => rfl), hup, fun a t C h0 => ?_⟩
  have hle := hlb a t C
  rw [h0] at hle
  have hc_pos : 0 < (2 - Real.sqrt 2) / 4 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
    linarith
  by_contra ht
  have hmax : (0 : ℝ) < max (0 : ℝ) ((2 : ℝ) - (t : ℝ)) / (2 : ℝ) := by
    have ht_lt : (t : ℝ) < 2 := by exact_mod_cast (by omega : t < 2)
    exact div_pos (lt_max_of_lt_right (by linarith)) two_pos
  linarith [mul_pos hmax hc_pos]

/-- Result 1 witness (`K = 1 < 2 = n`): single rotated check `(Z₀ X₁ + X₀) / √2` on 2 qubits is
Clifford-equivalent to `magicLocalHamiltonianOn 2 1` (`= (magicLocalHamiltonian 1) ⊗ₖ 1`) and
prepared at energy `0` using `1` `T`-gate and `0` ancillas, while `t = 0` circuits have positive
energy `≥ (2 - √2) / 4`. -/
theorem hyperbolic_embedded_magic_witness :
    let P₁ : Fin 1 → PauliVec 2 := fun _ => (![0, 1], ![1, 0])
    let P₂ : Fin 1 → PauliVec 2 := fun _ => (![1, 0], 0)
    let H := mkHyperbolicCheckH P₁ P₂ (by decide)
    (∃ (hKn : 1 ≤ 2) (U : unitaryGroup (Fin 2 → Bool) ℂ), IsCliffordUnitary U ∧
      H.conjugate U = magicLocalHamiltonianOn 2 1 hKn) ∧
    (∃ C : AdaptiveCliffordT (2 + 0) 1, H.energy (C.outputSystemState 2 0) = 0) ∧
    (∀ (a : ℕ) (C : AdaptiveCliffordT (2 + a) 0),
      (2 - Real.sqrt 2) / 4 ≤ H.energy (C.outputSystemState 2 a)) := by
  intro P₁ P₂ H
  have hC : H.IsCommuting := fun i j => by
    have : i = j := Subsingleton.elim i j; subst this; rfl
  have hcomm : ∀ i j : Fin 1, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨hup, hlb⟩ := checkHamiltonian_hyperbolic_tGate_optimal H hC P₁ P₂ hcomm (fun _ => rfl)
  refine ⟨checkHamiltonian_hyperbolic_clifford_equiv_magic H hC P₁ P₂ hcomm (fun _ => rfl),
    hup, fun a C => ?_⟩
  simpa only [Nat.cast_one, Nat.cast_zero, sub_zero, max_eq_right zero_le_one, div_self one_ne_zero,
    one_mul] using hlb a 0 C

/-- Result 1 witness (`splitAppendEquiv` & `magicLocalHamiltonianOn_submatrix_append`):
on `n = 2, K = 1`, `splitAppendEquiv` splits `(true, false)` into `![true, false]` and
`magicLocalHamiltonianOn 2 1` conjugates to `(magicLocalHamiltonian 1) ⊗ₖ 1`. -/
theorem magicLocalHamiltonianOn_submatrix_append_witness :
    let hKn : 1 ≤ 2 := by decide
    (splitAppendEquiv hKn (fun _ => true, fun _ => false) = ![true, false]) ∧
    (((magicLocalHamiltonianOn 2 1 hKn).checks 0).submatrix
        (splitAppendEquiv hKn) (splitAppendEquiv hKn) =
      (magicLocalHamiltonian 1).checks 0 ⊗ₖ
        (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) := by
  intro hKn
  refine ⟨funext fun q => ?_, magicLocalHamiltonianOn_submatrix_append hKn 0⟩
  fin_cases q <;> rfl

/-- Result 2 witness: non-CSS `[[3, 1]]` stabilizer code generated by `X₀ Y₁ Z₂` and `Z₀ Y₁ X₂`
has `logicalDim = 1` and admits a `StabilizerCodeCliffordEncoder` mapping its 2 stabilizer/
destabilizer pairs and 1 logical `(X̄, Z̄)` pair to single-qubit `(X_j, Z_j)` operators, whose
inverse encodes `|000⟩` into a state stabilized by all of `C.stab`. -/
theorem non_css_31_clifford_encoder_witness :
    let g₀ : PauliVec 3 := (![1, 1, 0], ![0, 1, 1])
    let g₁ : PauliVec 3 := (![0, 1, 1], ![1, 1, 0])
    let C : StabilizerCode 3 :=
      { stab := Submodule.span (ZMod 2) {g₀, g₁}
        isotropic := fun p hp q hq => by
          rw [Submodule.mem_span_pair] at hp hq
          rcases hp with ⟨a₀, a₁, rfl⟩
          rcases hq with ⟨b₀, b₁, rfl⟩
          have h01 : pauliSymp g₀ g₁ = 0 := by decide
          rw [pauliSymp_add_left, pauliSymp_add_right, pauliSymp_add_right,
            pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_left, pauliSymp_smul_right,
            pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_left, pauliSymp_smul_right,
            pauliSymp_self, pauliSymp_self, h01, pauliSymp_comm g₁ g₀, h01]
          ring }
    C.logicalDim = 1 ∧
      ∃ E : StabilizerCodeCliffordEncoder C,
        IsCliffordUnitary E.unitary ∧
        IsCliffordUnitary E.encodeUnitary ∧
        (∀ i : Fin C.logicalDim, E.logicalX i ∈ C.centralizer ∧ E.logicalZ i ∈ C.centralizer ∧
          E.logicalX i ∉ C.stab) ∧
        C.stab ≤ stabilizerSubspace (unitaryEquiv E.encodeUnitary (ket (fun _ => false))) := by
  intro g₀ g₁ C
  have hli : LinearIndependent (ZMod 2) ![g₀, g₁] :=
    Fintype.linearIndependent_iff.mpr fun c hc => by
      rw [Fin.sum_univ_two] at hc
      have hc0 : c 0 = 0 := by
        have h := congrArg (fun p => pauliSymp p (0, ![1, 0, 0])) hc
        rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left, pauliSymp_zero_left] at h
        have h0 : pauliSymp g₀ (0, ![1, 0, 0]) = 1 := by decide
        have h1 : pauliSymp g₁ (0, ![1, 0, 0]) = 0 := by decide
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, h0, h1, mul_one,
          mul_zero, add_zero] at h
        exact h
      have hc1 : c 1 = 0 := by
        have h := congrArg (fun p => pauliSymp p (0, ![0, 0, 1])) hc
        rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left, pauliSymp_zero_left] at h
        have h0 : pauliSymp g₀ (0, ![0, 0, 1]) = 0 := by decide
        have h1 : pauliSymp g₁ (0, ![0, 0, 1]) = 1 := by decide
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, h0, h1, mul_zero,
          mul_one, zero_add] at h
        exact h
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
  have hrange : Set.range ![g₀, g₁] = {g₀, g₁} := by
    ext p
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  have hdim_stab : Module.finrank (ZMod 2) C.stab = 2 := by
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g₀, g₁}) = 2
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hk : C.logicalDim = 1 := by
    change 3 - Module.finrank (ZMod 2) C.stab = 1
    rw [hdim_stab]
  obtain ⟨E⟩ := exists_stabilizerCode_cliffordEncoder C
  have hnotS (i : Fin C.logicalDim) : E.logicalX i ∉ C.stab := fun hmem => by
    have hz : pauliSymp (E.logicalX i) (E.logicalZ i) = 0 := by
      rw [pauliSymp_comm]
      exact (E.logicalZ_mem_centralizer i) _ hmem
    rw [E.logical_symp i] at hz
    exact one_ne_zero hz
  have hZ : ∀ j : Fin (Module.finrank (ZMod 2) C.stab),
      hermPauliOp (0, Pi.single ⟨j.val, Nat.lt_of_lt_of_le j.isLt
        (isotropic_finrank_le C.stab C.isotropic)⟩ 1) *ᵥ (ket (fun _ : Fin 3 => false)).ofLp =
        (ket (fun _ : Fin 3 => false)).ofLp := fun j => by
    let j' : Fin 3 := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (isotropic_finrank_le C.stab C.isotropic)⟩
    change hermPauliOp (0, Pi.single j' 1) *ᵥ (ket (fun _ : Fin 3 => false)).ofLp = _
    rw [← bitEquiv_symm_true, ← toZModSpace_single j' true, hermPauliOp_of_Z]
    ext y
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ => false)
      (fun z _ hz => by rw [ket_apply, ite_eq_right hz, mul_zero])
      (fun hm => absurd (Finset.mem_univ _) hm),
      ket_apply, pauliZPow_apply]
    by_cases hy : y = fun _ => false
    · subst hy
      have hdot : Pi.single j' true ⬝ᵥ (fun _ : Fin 3 => false) = false := dotProduct_zero _
      rw [ite_eq_left rfl, ite_eq_left rfl, hdot, signVal_false, Complex.ofReal_one, mul_one,
        ket_apply, ite_eq_left rfl]
    · rw [ite_eq_right hy, zero_mul, ket_apply, ite_eq_right hy]
  have hne0 : (ket (fun _ : Fin 3 => false) : Qubits 3) ≠ 0 := fun h => by
    have := congrArg norm h; rw [norm_ket, norm_zero] at this; exact one_ne_zero this
  exact ⟨hk, E, E.isClifford, E.encodeUnitary_isClifford,
    fun i => ⟨E.logicalX_mem_centralizer i, E.logicalZ_mem_centralizer i, hnotS i⟩,
    (E.encode_stabilizes hne0 hZ).2⟩

/-- Result 3 witness (1 qubit): `|+⟩` and a `Y`-eigenstate `|±i⟩` are distinct
`UnitStabilizerLabel 1` states mapped to one another by an explicit Clifford unitary. -/
theorem clifford_transitive_one_qubit_witness :
    let SX : Submodule (ZMod 2) (PauliVec 1) := Submodule.span (ZMod 2) {(![1], 0)}
    let SY : Submodule (ZMod 2) (PauliVec 1) := Submodule.span (ZMod 2) {(![1], ![1])}
    have _hSX_iso : IsIsotropic SX := fun p hp q hq => by
      rcases Submodule.mem_span_singleton.mp hp with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hq with ⟨b, rfl⟩
      rw [pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_self, mul_zero, mul_zero]
    have _hSY_iso : IsIsotropic SY := fun p hp q hq => by
      rcases Submodule.mem_span_singleton.mp hp with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hq with ⟨b, rfl⟩
      rw [pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_self, mul_zero, mul_zero]
    have _hSX_dim : Module.finrank (ZMod 2) SX = 1 := finrank_span_singleton (by decide)
    have _hSY_dim : Module.finrank (ZMod 2) SY = 1 := finrank_span_singleton (by decide)
    ∃ (L₁ L₂ : UnitStabilizerLabel 1),
      stabilizerProjector L₁ ≠ stabilizerProjector L₂ ∧
      ∃ U : unitaryGroup (Fin 1 → Bool) ℂ, IsCliffordUnitary U ∧
        (∃ c : ℂ, ‖c‖ = 1 ∧ unitaryEquiv U (stabilizerVec L₁) = c • stabilizerVec L₂) ∧
        U.val * stabilizerProjector L₁ * U.valᴴ = stabilizerProjector L₂ := by
  intro SX SY hSX_iso hSY_iso hSX_dim hSY_dim
  obtain ⟨χ₁⟩ := exists_compatibleSign hSX_iso
  obtain ⟨χ₂⟩ := exists_compatibleSign hSY_iso
  let L₁ : UnitStabilizerLabel 1 := ⟨⟨SX, hSX_iso, hSX_dim⟩, χ₁⟩
  let L₂ : UnitStabilizerLabel 1 := ⟨⟨SY, hSY_iso, hSY_dim⟩, χ₂⟩
  have hne : stabilizerProjector L₁ ≠ stabilizerProjector L₂ := fun h => by
    have heq := stabilizerProjector_injective h
    have hmem : ((![1], 0) : PauliVec 1) ∈ L₂.lagrangian.carrier := by
      rw [← heq]; exact Submodule.mem_span_singleton_self _
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    fin_cases c <;> revert hc <;> decide
  exact ⟨L₁, L₂, hne, clifford_transitive_stabilizerVec L₁ L₂⟩

private lemma span_bell_finrank :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {((![1, 1], 0) : PauliVec 2), (0, ![1, 1])}) =
      2 := by
  have hli : LinearIndependent (ZMod 2) ![((![1, 1], 0) : PauliVec 2), (0, ![1, 1])] :=
    Fintype.linearIndependent_iff.mpr fun c hc => by
      rw [Fin.sum_univ_two] at hc
      have hc0 : c 0 = 0 := by
        have h := congrArg (fun p => pauliSymp p (0, ![1, 0])) hc
        rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left, pauliSymp_zero_left] at h
        have h0 : pauliSymp ((![1, 1], 0) : PauliVec 2) (0, ![1, 0]) = 1 := by decide
        have h1 : pauliSymp ((0, ![1, 1]) : PauliVec 2) (0, ![1, 0]) = 0 := by decide
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, h0, h1, mul_one,
          mul_zero, add_zero] at h
        exact h
      have hc1 : c 1 = 0 := by
        have h := congrArg (fun p => pauliSymp p (![1, 0], 0)) hc
        rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left, pauliSymp_zero_left] at h
        have h0 : pauliSymp ((![1, 1], 0) : PauliVec 2) (![1, 0], 0) = 0 := by decide
        have h1 : pauliSymp ((0, ![1, 1]) : PauliVec 2) (![1, 0], 0) = 1 := by decide
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, h0, h1, mul_zero,
          mul_one, zero_add] at h
        exact h
      intro i; fin_cases i <;> assumption
  have hr : Set.range ![((![1, 1], 0) : PauliVec 2), (0, ![1, 1])] =
      {(![1, 1], 0), (0, ![1, 1])} := by
    ext p
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]

/-- Result 3 witness (2 qubits): a 2-qubit Bell stabilizer state is mapped by a Clifford unitary
to the computational basis state `L₀` (`|00⟩⟨00|`). -/
theorem clifford_transitive_bell_witness :
    let SBell : Submodule (ZMod 2) (PauliVec 2) :=
      Submodule.span (ZMod 2) {(![1, 1], 0), (0, ![1, 1])}
    have _hBell_iso : IsIsotropic SBell := fun p hp q hq => by
      rw [Submodule.mem_span_pair] at hp hq
      rcases hp with ⟨a₀, a₁, rfl⟩; rcases hq with ⟨b₀, b₁, rfl⟩
      have h01 : pauliSymp ((![1, 1], 0) : PauliVec 2) (0, ![1, 1]) = 0 := by decide
      rw [pauliSymp_add_left, pauliSymp_add_right, pauliSymp_add_right,
        pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_left, pauliSymp_smul_right,
        pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_left, pauliSymp_smul_right,
        pauliSymp_self, pauliSymp_self, h01, pauliSymp_comm (0, ![1, 1]), h01]
      ring
    ∃ (L_bell L₀ : UnitStabilizerLabel 2),
      stabilizerProjector L₀ = pureState (ket (fun _ => false)) ∧
      stabilizerProjector L_bell ≠ stabilizerProjector L₀ ∧
      ∃ U : unitaryGroup (Fin 2 → Bool) ℂ, IsCliffordUnitary U ∧
        U.val * stabilizerProjector L_bell * U.valᴴ = stabilizerProjector L₀ := by
  intro SBell hBell_iso
  obtain ⟨χBell⟩ := exists_compatibleSign hBell_iso
  let L_bell : UnitStabilizerLabel 2 := ⟨⟨SBell, hBell_iso, span_bell_finrank⟩, χBell⟩
  obtain ⟨L₀, hL₀⟩ := exists_unitStabilizerLabel_ket_zero 2
  have hne : stabilizerProjector L_bell ≠ stabilizerProjector L₀ := fun h => by
    let p : PauliVec 2 := (![1, 1], 0)
    have hp : p ∈ L_bell.lagrangian.carrier :=
      Submodule.mem_span_pair.mpr ⟨1, 0, by simp only [one_smul, zero_smul, add_zero]; rfl⟩
    have hX := hermPauliOp_mul_stabilizerProjector L_bell hp
    rw [h, hL₀] at hX
    have hent := congrFun (congrFun hX (fun _ => true)) (fun _ => false)
    have hp_X : hermPauliOp p = pauliXPow (fun _ => true) := by
      have hvec : (toZModSpace (Fin 2) (fun _ => true), 0) = p := by decide
      rw [← hvec, hermPauliOp_of_X]
    have hLHS : (hermPauliOp p * pureState (ket (fun _ : Fin 2 => false)))
        (fun _ => true) (fun _ => false) = 1 := by
      rw [hp_X, Matrix.mul_apply, Finset.sum_eq_single (fun _ => false)
        (fun w _ hw => by simp only [pureState_apply, ket_apply, ite_eq_right hw, zero_mul,
          mul_zero])
        (fun hm => absurd (Finset.mem_univ _) hm)]
      simp only [pauliXPow_apply, pureState_apply, ket_apply, ↓reduceIte, star_one, mul_one]
      have hadd : (fun _ : Fin 2 => false) = (fun _ => true) + (fun _ => true) := by decide
      rw [ite_eq_left hadd]
    have hRHS : ((signVal (L_bell.sign.bit ⟨p, hp⟩) : ℂ) •
        pureState (ket (fun _ : Fin 2 => false))) (fun _ => true) (fun _ => false) = 0 := by
      simp only [Matrix.smul_apply, pureState_apply, ket_apply, ↓reduceIte, smul_eq_mul, star_one,
        mul_one]
      have hne_ft : ¬ ((fun _ : Fin 2 => true) = fun _ : Fin 2 => false) := by decide
      rw [ite_eq_right hne_ft, mul_zero]
    rw [hLHS, hRHS] at hent
    exact one_ne_zero hent
  obtain ⟨U, hU, _, hconj⟩ := clifford_transitive_stabilizerVec L_bell L₀
  exact ⟨L_bell, L₀, hL₀, hne, U, hU, hconj⟩

/-- `n = 0` boundary checks for all three consumers. -/
theorem zero_qubit_boundary_witness :
    (∃ C : AdaptiveCliffordT (0 + 0) 0,
      (magicLocalHamiltonian 0).energy (C.outputSystemState 0 0) = 0) ∧
    Nonempty (StabilizerCodeCliffordEncoder
      ({ stab := ⊥,
         isotropic := fun _ hp _ _ => by
           rw [Submodule.mem_bot] at hp; rw [hp, pauliSymp_zero_left] } :
        StabilizerCode 0)) ∧
    (∀ L₁ L₂ : UnitStabilizerLabel 0,
      ∃ U : unitaryGroup (Fin 0 → Bool) ℂ, IsCliffordUnitary U ∧
        U.val * stabilizerProjector L₁ * U.valᴴ = stabilizerProjector L₂) := by
  have h0_magic := (checkHamiltonian_hyperbolic_tGate_optimal (magicLocalHamiltonian 0)
    (magicLocalHamiltonian_commuting 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).1
  refine ⟨h0_magic, exists_stabilizerCode_cliffordEncoder _, fun L₁ L₂ => ?_⟩
  obtain ⟨U, hU, _, hconj⟩ := clifford_transitive_stabilizerVec L₁ L₂
  exact ⟨U, hU, hconj⟩

end CslibFrontierTests.Foundations.Quantum.SymplecticCliffordConsumers
