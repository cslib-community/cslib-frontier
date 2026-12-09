/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Advice
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.MarkedVerifier
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PhaseConcentration
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev

/-!
# Aaronson–Kuperberg Quantum Advice Separation (`BQP^U/qpoly ⊄ QCMA^U/poly`)

Constructs a single non-unary block-reflection unitary oracle `U : Cslib.Quantum.UnitaryOracle`
(`Cslib.Quantum.IsBlockReflectionOracle U`) whose canonical language
`Cslib.Quantum.unitaryBlockMarkedLanguage U` lies simultaneously in
`BQPWithUnitaryOracleQPoly U encBits` (`BQP^U/qpoly`) and `QMAWithUnitaryOracle U encBits`
(`QMA^U`), yet outside `QCMAWithUnitaryOraclePoly U encBits` (`QCMA^U/poly`), following
[Aaronson and Kuperberg][AaronsonKuperberg2007].

## Why a non-unary block-reflection oracle is required

Every unary (tally) language `L ⊆ {1^n}` lies in `P/1 ⊆ BQP^U/poly ⊆ QCMA^U/poly` via a single
classical advice bit per input length, so the unary marked-state language `unitaryMarkedLanguage U`
cannot separate `BQP^U/qpoly` from `BQP^U/poly` or `QCMA^U/poly`. Instead, at each input length
`n ≥ 1`, a secret Boolean predicate `g : (Fin n → Bool) → Bool` and unit state `ψ : Qubits n`
define the `(2 * n)`-qubit block-diagonal reflection unitary
`Cslib.Quantum.blockReflectGate g ψ hψ`, acting on `|x, z⟩` as `|x⟩ ⊗ R_ψ |z⟩` when `g x = true`
and as the identity `|x, z⟩` when `g x = false`.

## Proof outline

1. **Block-reflection BBBV hybrid bound:**
   Because `blockReflectGate g ψ hψ` is block-diagonal in the first `n` control qubits, any
   uncontrolled or controlled (forward or inverse) query on `2 * n` qubits perturbs a state `φ` by
   at most `2 √(queryWeight A_tgt ψ φ)`, where `A_tgt` selects the second `n` target wires,
   uniformly in `g`. Telescoping along the base `V`-trajectory (`V (2 * n) = 1`) yields the BBBV
   hybrid inequality of [Bennett, Bernstein, Brassard and Vazirani][BBBV1997].
2. **Phase concentration:**
   Combining the block-reflection hybrid bound with
   `Cslib.Quantum.exists_phaseState_forall_lt_of_sq_le_queryWeight` and union-bounding over any
   finite family `ι` of cardinality `≤ 2 ^ M` shows that whenever
   `32 * T ^ 2 * (M + 1) < ε ^ 2 * 2 ^ n`, some Boolean phase state `phaseState f` shifts
   acceptance probabilities by `< ε` across all `i : ι`.
3. **1-query `BQP^U/qpoly` and `QMA^U` verifier:**
   Uses one controlled `U_{2n}` phase-kickback query on wires `0, …, 2n - 1` controlled by qubit
   `2n`, achieving exact completeness `1` with the length-dependent `n`-qubit state `ψ_n` and exact
   soundness `0` for every witness when `g x = false` or `x = []`.
4. **Stage diagonalization:** At stage `k` for `V = enum k`, pick `n ≥ 1` with `st.bound < 2 * n`,
   `W_n + 1 ≤ 2 ^ n`, and `1152 * T_n ^ 2 * (2 * W_n + 2) < 2 ^ n`, and pick `W_n + 1` distinct
   length-`n` inputs. Since `∑_{a=0}^{W_n} 2^a = 2^{W_n + 1} - 1 < 2^{W_n + 1}`, pigeonhole gives a
   predicate `g` disagreeing with the base-oracle `1 / 2`-threshold behavior of `V` for every
   advice length `a ≤ W_n` and every classical advice string `s : Fin a → Bool`. Applying phase
   concentration at `ε = 1 / 6` across all `(W_n + 1) * 2^{W_n} ≤ 2^{2 * W_n + 1}` pairs
   `(inp i, z)` defeats every `(a, s)` simultaneously.

## Main definitions

* `Cslib.Quantum.leftHalf`, `Cslib.Quantum.rightHalf`, `Cslib.Quantum.blockPair`,
  `Cslib.Quantum.blockReflectGate`: `(2 * n)`-qubit block-diagonal Householder reflection
  controlled by a Boolean predicate `g`.
* `Cslib.Quantum.IsBlockReflectionOracle`, `Cslib.Quantum.unitaryBlockMarkedLanguage`:
  block-reflection oracles and their canonical language.

## Main results

* `Cslib.Quantum.mem_unitaryBlockMarkedLanguage_iff`: canonical membership characterization.
* `Cslib.Complexity.unitaryBlockMarkedLanguage_mem_BQPWithUnitaryOracleQPoly`,
  `Cslib.Complexity.unitaryBlockMarkedLanguage_mem_QMAWithUnitaryOracle`: 1-query upper bounds.
* `Cslib.Complexity.exists_blockReflectionOracle_advice_and_proof_separation`: single
  block-reflection oracle separating `BQP^U/qpoly` and `QMA^U` from `QCMA^U/poly`.
* `Cslib.Complexity.exists_BQPWithUnitaryOraclePoly_ssubset_QPoly`: `∃ U, BQP^U/poly ⊂ BQP^U/qpoly`.
* `Cslib.Complexity.exists_simultaneous_advice_and_proof_separations`: single unitary oracle
  witnessing `BQP^U/poly ⊂ BQP^U/qpoly`, `QCMA^U ⊂ QMA^U`, and `BQP^U/qpoly ⊄ QCMA^U/poly`
  [Aaronson and Kuperberg][AaronsonKuperberg2007].

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Splitting `(2 * n)`-bit strings and block-diagonal Householder reflections -/

/-- First `n` bits of a `(2 * n)`-bit string. -/
@[expose] def leftHalf {n : ℕ} (u : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => u ⟨i.val, by omega⟩

/-- Second `n` bits of a `(2 * n)`-bit string. -/
@[expose] def rightHalf {n : ℕ} (u : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => u ⟨n + i.val, by omega⟩

/-- Concatenate two `n`-bit strings into a `(2 * n)`-bit string. -/
@[expose] def blockPair {n : ℕ} (x z : Fin n → Bool) : Fin (2 * n) → Bool :=
  Fin.append x z ∘ Fin.cast (two_mul n)

@[simp] theorem leftHalf_blockPair {n : ℕ} (x z : Fin n → Bool) :
    leftHalf (blockPair x z) = x := by
  funext i
  have hcast : Fin.cast (two_mul n) ⟨i.val, by omega⟩ = Fin.castAdd n i := Fin.ext rfl
  simp only [leftHalf, blockPair, Function.comp_apply, hcast, Fin.append_left]

@[simp] theorem rightHalf_blockPair {n : ℕ} (x z : Fin n → Bool) :
    rightHalf (blockPair x z) = z := by
  funext i
  have hcast : Fin.cast (two_mul n) ⟨n + i.val, by omega⟩ = Fin.natAdd n i := Fin.ext rfl
  simp only [rightHalf, blockPair, Function.comp_apply, hcast, Fin.append_right]

@[simp] theorem blockPair_leftHalf_rightHalf {n : ℕ} (u : Fin (2 * n) → Bool) :
    blockPair (leftHalf u) (rightHalf u) = u := by
  funext j
  by_cases hj : j.val < n
  · have hcast : Fin.cast (two_mul n) j = Fin.castAdd n ⟨j.val, hj⟩ := Fin.ext rfl
    simp only [blockPair, Function.comp_apply, hcast, Fin.append_left, leftHalf, Fin.eta]
  · have hcast : Fin.cast (two_mul n) j = Fin.natAdd n ⟨j.val - n, by omega⟩ :=
      Fin.ext (by dsimp only [Fin.cast, Fin.natAdd]; omega)
    simp only [blockPair, Function.comp_apply, hcast, Fin.append_right, rightHalf]
    exact congrArg u (Fin.ext (by dsimp only; omega))

private def blockPairEquiv (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin (2 * n) → Bool) where
  toFun p := blockPair p.1 p.2
  invFun u := (leftHalf u, rightHalf u)
  left_inv p := Prod.ext (leftHalf_blockPair p.1 p.2) (rightHalf_blockPair p.1 p.2)
  right_inv u := blockPair_leftHalf_rightHalf u

/-- Matrix entries of the `(2 * n)`-qubit block-diagonal reflection unitary acting as `R_ψ` on the
second `n` qubits when `g` holds on the first `n` qubits, and as the identity otherwise. -/
private noncomputable def blockReflectMatrix {n : ℕ} (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ :=
  fun y x =>
    if leftHalf y ≠ leftHalf x then 0
    else if g (leftHalf x) = false then (if y = x then 1 else 0)
    else (reflectGate ψ hψ : Matrix _ _ ℂ) (rightHalf y) (rightHalf x)

private theorem reflectGate_conjTranspose {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    (reflectGate ψ hψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (reflectGate ψ hψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  simp only [conjTranspose_apply, reflectGate_apply, star_sub, star_mul', star_ofNat, star_star]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte, star_one]
    ring
  · have h' : y ≠ x := fun e => h e.symm
    simp only [h, h', ↓reduceIte, star_zero]
    ring

private theorem reflectGate_mul_self {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    (reflectGate ψ hψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (reflectGate ψ hψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
  have h := congrArg Subtype.val (mul_inv_cancel (reflectGate ψ hψ))
  rw [reflectGate_inv] at h
  exact h

private theorem blockReflectMatrix_conjTranspose {n : ℕ} (g : (Fin n → Bool) → Bool)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    (blockReflectMatrix g ψ hψ)ᴴ = blockReflectMatrix g ψ hψ := by
  ext y x
  simp only [conjTranspose_apply, blockReflectMatrix]
  by_cases hl : leftHalf y = leftHalf x
  · have hne1 : ¬(leftHalf x ≠ leftHalf y) := not_not.mpr hl.symm
    have hne2 : ¬(leftHalf y ≠ leftHalf x) := not_not.mpr hl
    rw [ite_eq_right hne1, ite_eq_right hne2, hl]
    cases hg : g (leftHalf x)
    · by_cases hyx : y = x
      · subst hyx
        simp
      · have hxy : x ≠ y := fun h => hyx h.symm
        simp [hyx, hxy]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hct := congrFun (congrFun (reflectGate_conjTranspose hψ) (rightHalf y)) (rightHalf x)
      simpa only [conjTranspose_apply] using hct
  · have hne' : leftHalf x ≠ leftHalf y := fun h => hl h.symm
    simp [hl, hne']

private theorem blockReflectMatrix_mul_self {n : ℕ} (g : (Fin n → Bool) → Bool)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    blockReflectMatrix g ψ hψ * blockReflectMatrix g ψ hψ = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hl : leftHalf y = leftHalf x
  · cases hg : g (leftHalf x)
    · rw [Finset.sum_eq_single x]
      · simp only [blockReflectMatrix, hl, ne_eq, not_true_eq_false, ↓reduceIte, hg]
        by_cases hyx : y = x <;> simp [hyx]
      · intro z _ hzx
        by_cases hlz : leftHalf z = leftHalf x
        · simp only [blockReflectMatrix, hlz, ne_eq, not_true_eq_false, ↓reduceIte, hg, hzx,
            mul_zero]
        · simp only [blockReflectMatrix, hlz, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero]
      · intro hm
        exact absurd (mem_univ x) hm
    · have hsum :
          ∑ z : Fin (2 * n) → Bool,
              blockReflectMatrix g ψ hψ y z * blockReflectMatrix g ψ hψ z x =
            ∑ w : Fin n → Bool,
              (reflectGate ψ hψ : Matrix _ _ ℂ) (rightHalf y) w *
                (reflectGate ψ hψ : Matrix _ _ ℂ) w (rightHalf x) := by
        have hre := (Fintype.sum_equiv (blockPairEquiv n)
          (fun p : (Fin n → Bool) × (Fin n → Bool) =>
            blockReflectMatrix g ψ hψ y (blockPair p.1 p.2) *
              blockReflectMatrix g ψ hψ (blockPair p.1 p.2) x)
          (fun z : Fin (2 * n) → Bool =>
            blockReflectMatrix g ψ hψ y z * blockReflectMatrix g ψ hψ z x)
          (fun _ => rfl)).symm
        rw [hre, Fintype.sum_prod_type, Finset.sum_eq_single (leftHalf x)]
        · refine Finset.sum_congr rfl fun w _ => ?_
          simp only [blockReflectMatrix, leftHalf_blockPair, rightHalf_blockPair, hl, ne_eq,
            not_true_eq_false, ↓reduceIte, hg, Bool.true_eq_false]
        · intro u _ hux
          refine Finset.sum_eq_zero fun w _ => ?_
          simp only [blockReflectMatrix, leftHalf_blockPair, hux, ne_eq, not_false_eq_true,
            ↓reduceIte, mul_zero]
        · intro hm
          exact absurd (mem_univ _) hm
      rw [hsum, ← Matrix.mul_apply, reflectGate_mul_self hψ, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx
        simp
      · have hryx : rightHalf y ≠ rightHalf x := by
          intro hreq
          apply hyx
          rw [← blockPair_leftHalf_rightHalf y, ← blockPair_leftHalf_rightHalf x, hl, hreq]
        simp [hyx, hryx]
  · have hyx : y ≠ x := fun h => hl (congrArg leftHalf h)
    rw [ite_eq_right hyx]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : leftHalf y = leftHalf z
    · have hzx : leftHalf z ≠ leftHalf x := hyz ▸ hl
      simp only [blockReflectMatrix, hzx, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero]
    · simp only [blockReflectMatrix, hyz, ne_eq, not_false_eq_true, ↓reduceIte, zero_mul]

/-- The `(2 * n)`-qubit **block-diagonal Householder reflection gate** acting on `|x, z⟩` as
`|x⟩ ⊗ R_ψ |z⟩` when `g x = true` and `|x, z⟩` when `g x = false`
[Aaronson and Kuperberg][AaronsonKuperberg2007]. -/
noncomputable def blockReflectGate {n : ℕ} (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : Gate (2 * n) :=
  ⟨blockReflectMatrix g ψ hψ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockReflectMatrix_conjTranspose,
      blockReflectMatrix_mul_self g hψ]⟩

@[simp] theorem blockReflectGate_apply {n : ℕ} (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (y x : Fin (2 * n) → Bool) :
    (blockReflectGate g ψ hψ : Matrix _ _ ℂ) y x =
      if leftHalf y ≠ leftHalf x then 0
      else if g (leftHalf x) = false then (if y = x then 1 else 0)
      else (reflectGate ψ hψ : Matrix _ _ ℂ) (rightHalf y) (rightHalf x) := by
  unfold blockReflectGate blockReflectMatrix
  rfl

@[simp] theorem blockReflectGate_inv {n : ℕ} (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (blockReflectGate g ψ hψ)⁻¹ = blockReflectGate g ψ hψ :=
  inv_eq_of_mul_eq_one_right (Subtype.ext (blockReflectMatrix_mul_self g hψ))

theorem blockReflectGate_const_false {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    blockReflectGate (fun _ => false) ψ hψ = 1 := by
  apply Subtype.ext
  ext y x
  simp only [blockReflectGate_apply, Submonoid.coe_one, Matrix.one_apply, ↓reduceIte]
  by_cases hyx : y = x
  · subst hyx
    simp
  · by_cases hl : leftHalf y = leftHalf x
    · simp [hl, hyx]
    · simp [hl, hyx]

/-- Action of `blockReflectGate g ψ hψ` on a computational basis state `ket (blockPair x z)`. -/
private theorem unitaryEquiv_blockReflectGate_append {n : ℕ} (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (x z : Fin n → Bool) (u : Fin (2 * n) → Bool) :
    (unitaryEquiv (blockReflectGate g ψ hψ) (ket (blockPair x z))).ofLp u =
      if leftHalf u ≠ x then 0
      else if g x = false then (if u = blockPair x z then 1 else 0)
      else (unitaryEquiv (reflectGate ψ hψ) (ket z)).ofLp (rightHalf u) := by
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (blockPair x z)]
  · rw [ket_apply, ite_eq_left rfl, mul_one, blockReflectGate_apply, leftHalf_blockPair,
      rightHalf_blockPair]
    by_cases hl : leftHalf u ≠ x
    · rw [ite_eq_left hl, ite_eq_left hl]
    · rw [ite_eq_right hl, ite_eq_right hl]
      cases hg : g x
      · rfl
      · simp only [Bool.true_eq_false, ↓reduceIte]
        rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single z]
        · rw [ket_apply, ite_eq_left rfl, mul_one]
        · intro w _ hwz
          rw [ket_apply, ite_eq_right hwz, mul_zero]
        · intro hm
          exact absurd (mem_univ z) hm
  · intro w _ hw
    rw [ket_apply, ite_eq_right hw, mul_zero]
  · intro hm
    exact absurd (mem_univ _) hm

/-- Replace arity `2 * n` of a unitary oracle `V` by `blockReflectGate g ψ hψ`. -/
private noncomputable def plantBlockReflection (V : UnitaryOracle) (n : ℕ)
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : UnitaryOracle :=
  fun k => if h : k = 2 * n then h ▸ blockReflectGate g ψ hψ else V k

private theorem plantBlockReflection_self (V : UnitaryOracle) (n : ℕ)
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    plantBlockReflection V n g ψ hψ (2 * n) = blockReflectGate g ψ hψ := by
  simp [plantBlockReflection]

private theorem plantBlockReflection_ne (V : UnitaryOracle) {n k : ℕ}
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (h : k ≠ 2 * n) :
    plantBlockReflection V n g ψ hψ k = V k := by
  simp [plantBlockReflection, h]

/-- A unitary oracle `U` is a **block-reflection oracle** if every even arity `2 * n` (`n ≥ 1`) is
a block-diagonal Householder reflection `blockReflectGate g ψ hψ`, and arity `0` and all odd
arities act as the identity. -/
@[expose] def IsBlockReflectionOracle (U : UnitaryOracle) : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    ∃ (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
      U (2 * n) = blockReflectGate g ψ hψ) ∧
  (∀ r : ℕ, r = 0 ∨ r % 2 = 1 → U r = 1)

/-- Canonical non-unary language determined solely by a unitary oracle `U`: a nonempty string `x`
of length `n ≥ 1` belongs to `unitaryBlockMarkedLanguage U` iff `U (2 * n)` acts nontrivially on
the `|x⟩`-block `|x, z⟩` for some `z : Fin n → Bool`. -/
@[expose] def unitaryBlockMarkedLanguage (U : UnitaryOracle) : Set (List Bool) :=
  {x | 1 ≤ x.length ∧
    ∃ z : Fin x.length → Bool,
      unitaryEquiv (U (2 * x.length))
        (ket (blockPair (fun i : Fin x.length => x[i.val]) z)) ≠
      ket (blockPair (fun i : Fin x.length => x[i.val]) z)}

/-- When `U (2 * n) = blockReflectGate g ψ hψ`, membership of a length-`n` string `x` (`n ≥ 1`) in
`unitaryBlockMarkedLanguage U` coincides with `g x = true`. -/
theorem mem_unitaryBlockMarkedLanguage_iff {U : UnitaryOracle} {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin n → Bool) → Bool} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (hUn : U (2 * n) = blockReflectGate g ψ hψ)
    (x : List Bool) (hx : x.length = n) :
    x ∈ unitaryBlockMarkedLanguage U ↔ g (fun i : Fin n => x[i.val]'(by omega)) = true := by
  subst hx
  set xv : Fin x.length → Bool := fun i => x[i.val]
  constructor
  · rintro ⟨_, z, hne⟩
    by_contra hgf
    have hfalse : g xv = false := Bool.eq_false_iff.mpr hgf
    apply hne
    rw [hUn]
    ext u
    rw [unitaryEquiv_blockReflectGate_append g ψ hψ xv z u, ket_apply]
    by_cases hl : leftHalf u ≠ xv
    · rw [ite_eq_left hl]
      have hne_u : u ≠ blockPair xv z := fun h => hl (by rw [h, leftHalf_blockPair])
      rw [ite_eq_right hne_u]
    · rw [ite_eq_right hl, ite_eq_left hfalse]
  · intro hgt
    refine ⟨hn, ?_⟩
    have hex : ∃ z : Fin x.length → Bool, ψ.ofLp z ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsq : ‖ψ‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_eq_zero fun z _ => by rw [hall z, norm_zero, zero_pow two_ne_zero]
      rw [hψ, one_pow] at hsq
      norm_num at hsq
    obtain ⟨z, hz⟩ := hex
    refine ⟨z, ?_⟩
    rw [hUn]
    intro heq
    have hpt := congrArg (fun v : Qubits (2 * x.length) => v.ofLp (blockPair xv z)) heq
    rw [unitaryEquiv_blockReflectGate_append g ψ hψ xv z (blockPair xv z),
      leftHalf_blockPair, rightHalf_blockPair, ite_eq_right (not_not.mpr rfl),
      hgt, ite_eq_right (by decide : ¬(true = false)), unitaryEquiv_reflectGate,
      WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply, ket_apply, ite_eq_left rfl, ite_eq_left rfl] at hpt
    have hinner : inner ℂ ψ (ket z) = star (ψ.ofLp z) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single z]
      · simp [ket_apply]
      · intro w _ hwz; simp [ket_apply, hwz]
      · intro hm; exact absurd (mem_univ z) hm
    rw [hinner] at hpt
    have hzero : (2 : ℂ) * star (ψ.ofLp z) * ψ.ofLp z = 0 := by
      linear_combination -hpt
    have hprod : star (ψ.ofLp z) * ψ.ofLp z = 0 := by
      rcases mul_eq_zero.mp hzero with h2 | h2
      · rcases mul_eq_zero.mp h2 with h2' | h2'
        · norm_num at h2'
        · rw [h2', zero_mul]
      · rw [h2, mul_zero]
    rcases mul_eq_zero.mp hprod with hs | hs
    · exact hz (star_eq_zero.mp hs)
    · exact hz hs

/-! ### Single-step block-reflection perturbation and BBBV hybrid bound -/

/-- The first `n` (predicate-control) wires of a `(2 * n)`-wire placement `A`. -/
private def sourceHalfEmb {n W : ℕ} (A : Fin (2 * n) ↪ Fin W) : Fin n ↪ Fin W where
  toFun i := A ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (by
    have := congrArg Fin.val (A.injective h)
    dsimp only at this
    exact this)

/-- The second `n` (reflection-target) wires of a `(2 * n)`-wire placement `A`. -/
private def targetHalfEmb {n W : ℕ} (A : Fin (2 * n) ↪ Fin W) : Fin n ↪ Fin W where
  toFun i := A ⟨n + i.val, by omega⟩
  inj' i j h := Fin.ext (by
    have := congrArg Fin.val (A.injective h)
    dsimp only at this
    omega)

private theorem sourceHalfEmb_not_mem_targetHalfEmb {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    (i : Fin n) : ¬∃ j : Fin n, targetHalfEmb A j = sourceHalfEmb A i := by
  rintro ⟨j, hj⟩
  have := congrArg Fin.val (A.injective hj)
  dsimp only at this
  omega

/-- Extract the `n`-bit control prefix on `sourceHalfEmb A` from a workspace slice `r` off
`targetHalfEmb A`. -/
private def inputOfSlice {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    (r : {j // ¬∃ i, targetHalfEmb A i = j} → Bool) : Fin n → Bool :=
  fun i => r ⟨sourceHalfEmb A i, sourceHalfEmb_not_mem_targetHalfEmb A i⟩

/-- Any `W`-qubit unitary `G` that is block-diagonal off `At` and acts on each `At`-slice `r` as
`reflectGate ψ hψ` when `P r` holds and as the identity otherwise perturbs `φ` by at most
`2 * √(queryWeight At ψ φ)`. -/
private theorem norm_sub_le_of_slice_reflect {n W : ℕ} (At : Fin n ↪ Fin W)
    (G : Gate W) (P : ({j // ¬∃ i, At i = j} → Bool) → Prop) [DecidablePred P]
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits W)
    (hoff : ∀ (z z' : Fin n → Bool) (r r' : {j // ¬∃ i, At i = j} → Bool), r ≠ r' →
      (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (z', r')) = 0)
    (hdiag : ∀ (z z' : Fin n → Bool) (r : {j // ¬∃ i, At i = j} → Bool),
      (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (z', r)) =
        if P r then (reflectGate ψ hψ : Matrix _ _ ℂ) z z' else if z = z' then 1 else 0) :
    ‖unitaryEquiv G φ - φ‖ ≤ 2 * Real.sqrt (queryWeight At ψ φ) := by
  have hpoint (z : Fin n → Bool) (r : {j // ¬∃ i, At i = j} → Bool) :
      ((unitaryEquiv G φ - φ).ofLp ((splitEquiv At).symm (z, r))) =
        if P r then -(2 * inner ℂ ψ (registerSlice At φ r)) * ψ.ofLp z else 0 := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, mulVec, dotProduct]
    have hre := Fintype.sum_equiv (splitEquiv At)
      (fun v : Fin W → Bool => (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) v * φ.ofLp v)
      (fun p : (Fin n → Bool) × ({j // ¬∃ i, At i = j} → Bool) =>
        (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm p) *
          φ.ofLp ((splitEquiv At).symm p))
      (fun v => by rw [Equiv.symm_apply_apply])
    rw [hre, Fintype.sum_prod_type]
    have hsum :
        ∑ z' : Fin n → Bool, ∑ r' : {j // ¬∃ i, At i = j} → Bool,
            (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (z', r')) *
              φ.ofLp ((splitEquiv At).symm (z', r')) =
          ∑ z' : Fin n → Bool,
            (if P r then (reflectGate ψ hψ : Matrix _ _ ℂ) z z' else if z = z' then 1 else 0) *
              (registerSlice At φ r).ofLp z' := by
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [Finset.sum_eq_single r]
      · rw [hdiag z z' r]; rfl
      · intro r' _ hr'
        rw [hoff z z' r r' hr'.symm, zero_mul]
      · intro hm
        exact absurd (mem_univ r) hm
    rw [hsum]
    by_cases hP : P r
    · simp only [hP, ↓reduceIte]
      have hact := congrArg (fun v : Qubits n => v.ofLp z)
        (unitaryEquiv_reflectGate ψ hψ (registerSlice At φ r))
      simp only [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hact
      rw [hact]
      change (registerSlice At φ r).ofLp z - 2 * inner ℂ ψ (registerSlice At φ r) * ψ.ofLp z -
        (registerSlice At φ r).ofLp z = _
      ring
    · simp only [hP, ↓reduceIte]
      rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte, one_mul, registerSlice]
        exact sub_self _
      · intro z' _ hz'
        simp [Ne.symm hz']
      · intro hm
        exact absurd (mem_univ z) hm
  have hsq : ‖unitaryEquiv G φ - φ‖ ^ 2 ≤ 4 * queryWeight At ψ φ := by
    rw [EuclideanSpace.norm_sq_eq]
    have hre := Fintype.sum_equiv (splitEquiv At)
      (fun v : Fin W → Bool => ‖(unitaryEquiv G φ - φ).ofLp v‖ ^ 2)
      (fun p : (Fin n → Bool) × ({j // ¬∃ i, At i = j} → Bool) =>
        ‖(unitaryEquiv G φ - φ).ofLp ((splitEquiv At).symm p)‖ ^ 2)
      (fun v => by rw [Equiv.symm_apply_apply])
    rw [hre, Fintype.sum_prod_type_right]
    simp_rw [hpoint]
    rw [queryWeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hP : P r
    · simp only [hP, ↓reduceIte]
      have hterm (z : Fin n → Bool) :
          ‖-(2 * inner ℂ ψ (registerSlice At φ r)) * ψ.ofLp z‖ ^ 2 =
            (4 * ‖inner ℂ ψ (registerSlice At φ r)‖ ^ 2) * ‖ψ.ofLp z‖ ^ 2 := by
        rw [norm_mul, norm_neg, norm_mul, Complex.norm_ofNat, mul_pow, mul_pow]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hψ, one_pow, mul_one]
    · simp only [hP, ↓reduceIte, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
      positivity
  have hqnn : 0 ≤ queryWeight At ψ φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrhs : (2 * Real.sqrt (queryWeight At ψ φ)) ^ 2 = 4 * queryWeight At ψ φ := by
    rw [mul_pow, Real.sq_sqrt hqnn]
    norm_num
  nlinarith [norm_nonneg (unitaryEquiv G φ - φ), Real.sqrt_nonneg (queryWeight At ψ φ)]

private theorem leftHalf_splitEquiv_symm {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    (z : Fin n → Bool) (r : {j // ¬∃ i, targetHalfEmb A i = j} → Bool) :
    leftHalf ((splitEquiv (targetHalfEmb A)).symm (z, r) ∘ A) = inputOfSlice A r := by
  funext i
  exact splitEquiv_symm_apply_of_not (targetHalfEmb A) z r (sourceHalfEmb A i)
    (sourceHalfEmb_not_mem_targetHalfEmb A i)

private theorem rightHalf_splitEquiv_symm {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    (z : Fin n → Bool) (r : {j // ¬∃ i, targetHalfEmb A i = j} → Bool) :
    rightHalf ((splitEquiv (targetHalfEmb A)).symm (z, r) ∘ A) = z := by
  funext i
  exact splitEquiv_symm_apply_wire (targetHalfEmb A) z r i

private theorem index_lt_half_of_not_targetHalf {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    {j : {j // ¬∃ i, targetHalfEmb A i = j}} {k : Fin (2 * n)} (hk : A k = j.val) : k.val < n := by
  by_contra hge
  apply j.property
  refine ⟨⟨k.val - n, by omega⟩, ?_⟩
  have hkeq : (⟨n + (k.val - n), by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp only; omega)
  change A ⟨n + (k.val - n), by omega⟩ = j.val
  rw [hkeq]
  exact hk

private theorem norm_place_blockReflectGate_sub_le {n W : ℕ} (A : Fin (2 * n) ↪ Fin W)
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits W) :
    ‖unitaryEquiv (place A (blockReflectGate g ψ hψ)) φ - φ‖ ≤
      2 * Real.sqrt (queryWeight (targetHalfEmb A) ψ φ) := by
  set At := targetHalfEmb A
  refine norm_sub_le_of_slice_reflect At (place A (blockReflectGate g ψ hψ))
    (fun r => g (inputOfSlice A r) = true) ψ hψ φ (fun z z' r r' hrr' => ?_) (fun z z' r => ?_)
  · set u := (splitEquiv At).symm (z, r)
    set v := (splitEquiv At).symm (z', r')
    have ⟨j, hj⟩ : ∃ j : {j // ¬∃ i, At i = j}, r j ≠ r' j := by
      by_contra hall
      push Not at hall
      exact hrr' (funext hall)
    by_cases hjA : ∃ k : Fin (2 * n), A k = j.val
    · obtain ⟨k, hk⟩ := hjA
      have hklt := index_lt_half_of_not_targetHalf A hk
      have hne_l : leftHalf (u ∘ A) ≠ leftHalf (v ∘ A) := fun heq => by
        have h1 := congrFun heq ⟨k.val, hklt⟩
        simp only [leftHalf, Function.comp_apply,
          show (⟨k.val, by omega⟩ : Fin (2 * n)) = k from Fin.ext rfl, hk, u, v,
          splitEquiv_symm_apply_of_not At z r j.val j.property,
          splitEquiv_symm_apply_of_not At z' r' j.val j.property] at h1
        exact hj h1
      rw [place_apply]
      split_ifs
      · rw [blockReflectGate_apply, ite_eq_left hne_l]
      · rfl
    · have hne_off : ¬∀ q, (¬∃ k, A k = q) → u q = v q := fun hall => by
        have h1 := hall j.val hjA
        simp only [u, v, splitEquiv_symm_apply_of_not At z r j.val j.property,
          splitEquiv_symm_apply_of_not At z' r' j.val j.property] at h1
        exact hj h1
      rw [place_apply, ite_eq_right hne_off]
  · set u := (splitEquiv At).symm (z, r)
    set v := (splitEquiv At).symm (z', r)
    have hoff : ∀ q, (¬∃ k, A k = q) → u q = v q := fun q hq => by
      have hqt : ¬∃ i, At i = q := fun ⟨i, hi⟩ => hq ⟨⟨n + i.val, by omega⟩, hi⟩
      simp only [u, v, splitEquiv_symm_apply_of_not At z r q hqt,
        splitEquiv_symm_apply_of_not At z' r q hqt]
    rw [place_apply, ite_eq_left hoff, blockReflectGate_apply,
      leftHalf_splitEquiv_symm A z r, leftHalf_splitEquiv_symm A z' r,
      rightHalf_splitEquiv_symm A z r, rightHalf_splitEquiv_symm A z' r,
      ite_eq_right (not_not.mpr rfl)]
    cases g (inputOfSlice A r)
    · simp only [↓reduceIte, Bool.false_eq_true]
      by_cases hzz : z = z'
      · subst hzz
        simp [u, v]
      · have huv : u ∘ A ≠ v ∘ A := fun h =>
          hzz (by rw [← rightHalf_splitEquiv_symm A z r, ← rightHalf_splitEquiv_symm A z' r, h])
        simp [hzz, huv]
    · simp only [Bool.true_eq_false, ↓reduceIte]

private theorem norm_place_controlled_blockReflectGate_sub_le {n W : ℕ}
    (A : Fin (2 * n) ↪ Fin W) (c : Fin W) (hc : ∀ i, A i ≠ c)
    (A' : Fin (2 * n + 1) ↪ Fin W) (h0 : A' 0 = c) (hsucc : ∀ i, A' i.succ = A i)
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits W) :
    ‖unitaryEquiv (place A' (Gate.controlledGate (blockReflectGate g ψ hψ))) φ - φ‖ ≤
      2 * Real.sqrt (queryWeight (targetHalfEmb A) ψ φ) := by
  set At := targetHalfEmb A
  have hcnot : ¬∃ i, At i = c := fun ⟨i, hi⟩ => hc ⟨n + i.val, by omega⟩ hi
  have htail (u : Fin W → Bool) : Fin.tail (u ∘ A') = u ∘ A := by
    funext i
    simp only [Fin.tail, Function.comp_apply, hsucc]
  refine norm_sub_le_of_slice_reflect At (place A' (Gate.controlledGate (blockReflectGate g ψ hψ)))
    (fun r => r ⟨c, hcnot⟩ = true ∧ g (inputOfSlice A r) = true) ψ hψ φ
    (fun z z' r r' hrr' => ?_) (fun z z' r => ?_)
  · set u := (splitEquiv At).symm (z, r)
    set v := (splitEquiv At).symm (z', r')
    have ⟨j, hj⟩ : ∃ j : {j // ¬∃ i, At i = j}, r j ≠ r' j := by
      by_contra hall
      push Not at hall
      exact hrr' (funext hall)
    have hneq_j : u j.val ≠ v j.val := by
      simp only [u, v, splitEquiv_symm_apply_of_not At z r j.val j.property,
        splitEquiv_symm_apply_of_not At z' r' j.val j.property]
      exact hj
    by_cases hjc : j.val = c
    · have hne0 : (u ∘ A') 0 ≠ (v ∘ A') 0 := by
        simpa only [Function.comp_apply, h0, ← hjc] using hneq_j
      rw [place_apply]
      split_ifs
      · rw [Gate.controlledGate_apply, ite_eq_left hne0]
      · rfl
    · by_cases hjA : ∃ k : Fin (2 * n), A k = j.val
      · obtain ⟨k, hk⟩ := hjA
        have hklt := index_lt_half_of_not_targetHalf A hk
        have hne_k : u (A k) ≠ v (A k) := hk.symm ▸ hneq_j
        have hne_l : leftHalf (Fin.tail (u ∘ A')) ≠ leftHalf (Fin.tail (v ∘ A')) := fun heq => by
          have h1 := congrFun heq ⟨k.val, hklt⟩
          simp only [leftHalf, Fin.tail, Function.comp_apply, hsucc,
            show (⟨k.val, by omega⟩ : Fin (2 * n)) = k from Fin.ext rfl] at h1
          exact hne_k h1
        have hne_A' : u ∘ A' ≠ v ∘ A' := fun h => hne_k (by
          simpa only [Function.comp_apply, hsucc] using congrFun h k.succ)
        rw [place_apply]
        split_ifs
        · rw [Gate.controlledGate_apply]
          by_cases h0eq : (u ∘ A') 0 = (v ∘ A') 0
          · rw [ite_eq_right (not_not.mpr h0eq)]
            cases (v ∘ A') 0
            · rw [ite_eq_left rfl, ite_eq_right hne_A']
            · rw [ite_eq_right (by decide : ¬(true = false)), blockReflectGate_apply,
                ite_eq_left hne_l]
          · rw [ite_eq_left h0eq]
        · rfl
      · have hjA' : ¬∃ k : Fin (2 * n + 1), A' k = j.val := by
          rintro ⟨k, hk⟩
          exact Fin.cases (fun h0j => hjc (h0.symm.trans h0j).symm)
            (fun i hi => hjA ⟨i, (hsucc i).symm.trans hi⟩) k hk
        rw [place_apply, ite_eq_right fun hall => hneq_j (hall j.val hjA')]
  · set u := (splitEquiv At).symm (z, r)
    set v := (splitEquiv At).symm (z', r)
    have hoff : ∀ q, (¬∃ k, A' k = q) → u q = v q := fun q hq => by
      have hqt : ¬∃ i, At i = q :=
        fun ⟨i, hi⟩ => hq ⟨(⟨n + i.val, by omega⟩ : Fin (2 * n)).succ, (hsucc _).trans hi⟩
      simp only [u, v, splitEquiv_symm_apply_of_not At z r q hqt,
        splitEquiv_symm_apply_of_not At z' r q hqt]
    have hu0 : (u ∘ A') 0 = r ⟨c, hcnot⟩ := by
      simp only [Function.comp_apply, h0, u, splitEquiv_symm_apply_of_not At z r c hcnot]
    have hv0 : (v ∘ A') 0 = r ⟨c, hcnot⟩ := by
      simp only [Function.comp_apply, h0, v, splitEquiv_symm_apply_of_not At z' r c hcnot]
    rw [place_apply, ite_eq_left hoff, Gate.controlledGate_apply, hu0, hv0,
      ite_eq_right (not_not.mpr rfl)]
    cases r ⟨c, hcnot⟩
    · simp only [↓reduceIte, Bool.false_eq_true, false_and]
      by_cases hzz : z = z'
      · subst hzz
        simp [u, v]
      · have huv : u ∘ A' ≠ v ∘ A' := fun h => hzz (by
          rw [← rightHalf_splitEquiv_symm A z r, ← rightHalf_splitEquiv_symm A z' r,
            ← htail u, ← htail v, h])
        simp [hzz, huv]
    · simp only [Bool.true_eq_false, ↓reduceIte, true_and, blockReflectGate_apply, htail, u, v, At,
        leftHalf_splitEquiv_symm A z r, leftHalf_splitEquiv_symm A z' r,
        rightHalf_splitEquiv_symm A z r, rightHalf_splitEquiv_symm A z' r, ne_eq,
        not_true_eq_false]
      cases g (inputOfSlice A r)
      · simp only [↓reduceIte, Bool.false_eq_true]
        by_cases hzz : z = z'
        · subst hzz
          simp
        · have huv : (splitEquiv (targetHalfEmb A)).symm (z, r) ∘ A ≠
              (splitEquiv (targetHalfEmb A)).symm (z', r) ∘ A :=
            fun h => hzz (by
              rw [← rightHalf_splitEquiv_symm A z r, ← rightHalf_splitEquiv_symm A z' r, h])
          simp [hzz, huv]
      · simp only [Bool.true_eq_false, ↓reduceIte]

private theorem inv_cast_blockReflectGate {k n : ℕ} (h : k = 2 * n)
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (h ▸ blockReflectGate g ψ hψ : Gate k)⁻¹ = h ▸ blockReflectGate g ψ hψ := by
  subst h
  exact blockReflectGate_inv g ψ hψ

private theorem oracle_eq_one_of_eq {k n : ℕ} (h : k = 2 * n) {V : UnitaryOracle}
    (hVn : V (2 * n) = 1) : V k = 1 := by
  subst h
  exact hVn

private theorem norm_queryStep_plantBlockReflection_sub_le {W n : ℕ} {V : UnitaryOracle}
    (hVn : V (2 * n) = 1) (q : UnitaryOracleQueryCode) (hq : q.WellFormed W)
    (hlen : q.wires.length = 2 * n) (g : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits W) :
    ‖(q.toPlacedGate (plantBlockReflection V n g ψ hψ) hq).eval φ -
        (q.toPlacedGate V hq).eval φ‖ ≤
      2 * Real.sqrt (queryWeight
        (targetHalfEmb ((Fin.castOrderIso hlen).symm.toEmbedding.trans (q.targetEmb hq)))
        ψ φ) := by
  have hcoreU :
      (bif q.inv then (plantBlockReflection V n g ψ hψ q.wires.length)⁻¹
        else plantBlockReflection V n g ψ hψ q.wires.length) =
      hlen ▸ blockReflectGate g ψ hψ := by
    have hU : plantBlockReflection V n g ψ hψ q.wires.length = hlen ▸ blockReflectGate g ψ hψ := by
      rw [plantBlockReflection, dite_eq_left hlen]
    rw [hU, inv_cast_blockReflectGate hlen g ψ hψ]
    cases q.inv <;> rfl
  have hcoreV : (bif q.inv then (V q.wires.length)⁻¹ else V q.wires.length) = 1 := by
    rw [oracle_eq_one_of_eq hlen hVn, inv_one]
    cases q.inv <;> rfl
  rcases q with ⟨inv, ctrl, wires⟩
  dsimp only at hlen hcoreU hcoreV
  cases ctrl with
  | none =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.eval, PlacedGate.matrix]
    have hsub :
        ∀ (m : ℕ) (hm : m = 2 * n) (E : Fin m ↪ Fin W) (G : Gate m)
          (hG : G = hm ▸ blockReflectGate g ψ hψ),
          ‖unitaryEquiv (place E G) φ - unitaryEquiv (place E 1) φ‖ ≤
            2 * Real.sqrt (queryWeight
              (targetHalfEmb ((Fin.castOrderIso hm).symm.toEmbedding.trans E)) ψ φ) := by
      intro m hm E G hG
      subst hm; subst hG
      rw [map_one, unitaryEquiv_one]
      have hE : (Fin.castOrderIso rfl).symm.toEmbedding.trans E = E := by ext i; rfl
      rw [hE]
      exact norm_place_blockReflectGate_sub_le E g ψ hψ φ
    have h1 := hsub wires.length hlen (UnitaryOracleQueryCode.targetEmb hq) _ hcoreU
    rwa [show (bif inv then (V wires.length)⁻¹ else V wires.length) = 1 from hcoreV]
  | some c =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.eval, PlacedGate.matrix]
    have hsub :
        ∀ (m : ℕ) (hm : m = 2 * n) (E : Fin m ↪ Fin W) (E' : Fin (m + 1) ↪ Fin W)
          (h0 : E' 0 = ⟨c, (hq.2.2 c rfl).1⟩) (hsucc : ∀ i, E' i.succ = E i)
          (hc_disj : ∀ i, E i ≠ ⟨c, (hq.2.2 c rfl).1⟩)
          (G : Gate m) (hG : G = hm ▸ blockReflectGate g ψ hψ),
          ‖unitaryEquiv (place E' (Gate.controlledGate G)) φ -
              unitaryEquiv (place E' (Gate.controlledGate 1)) φ‖ ≤
            2 * Real.sqrt (queryWeight
              (targetHalfEmb ((Fin.castOrderIso hm).symm.toEmbedding.trans E)) ψ φ) := by
      intro m hm E E' h0 hsucc hc_disj G hG
      subst hm; subst hG
      rw [Gate.controlledGate_one, map_one, unitaryEquiv_one]
      have hE : (Fin.castOrderIso rfl).symm.toEmbedding.trans E = E := by ext i; rfl
      rw [hE]
      exact norm_place_controlled_blockReflectGate_sub_le E ⟨c, (hq.2.2 c rfl).1⟩
        hc_disj E' h0 hsucc g ψ hψ φ
    have hc_disj : ∀ i : Fin wires.length,
        UnitaryOracleQueryCode.targetEmb hq i ≠ ⟨c, (hq.2.2 c rfl).1⟩ := fun i hi => by
      have hval : wires[i.val] = c := congrArg Fin.val hi
      exact (hq.2.2 c rfl).2 (hval ▸ List.getElem_mem i.isLt)
    have h1 := hsub wires.length hlen (UnitaryOracleQueryCode.targetEmb hq)
      (UnitaryOracleQueryCode.controlledEmb hq rfl) (Fin.ext rfl) (fun _ => Fin.ext rfl)
      hc_disj _ hcoreU
    rwa [show (bif inv then (V wires.length)⁻¹ else V wires.length) = 1 from hcoreV]

private theorem toCircuit_cons_query_eval {W : ℕ} (U : UnitaryOracle)
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed W) (gs : UnitaryOracleCircuit) (φ : Qubits W) :
    (UnitaryOracleCircuit.toCircuit W U (.query q :: gs)).eval φ =
      (UnitaryOracleCircuit.toCircuit W U gs).eval ((q.toPlacedGate U hq).eval φ) := by
  rw [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
    UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq]
  exact Circuit.eval_cons _ _ _

private theorem sum_sqrt_queryWeight_cast {W n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (A : Fin m₂ → (Fin n ↪ Fin W)) (ψ : Qubits n) (φ : Fin m₂ → Qubits W) :
    ∑ t : Fin m₁, Real.sqrt (queryWeight (A (Fin.cast h t)) ψ (φ (Fin.cast h t))) =
      ∑ t : Fin m₂, Real.sqrt (queryWeight (A t) ψ (φ t)) :=
  Fintype.sum_equiv (Fin.castOrderIso h).toEquiv _ _ fun _ => rfl

private theorem exists_querySteps_norm_eval_plantBlockReflection_sub_le {W n : ℕ}
    {V : UnitaryOracle} (hVn : V (2 * n) = 1) (codes : UnitaryOracleCircuit)
    (hcodes : ∀ g ∈ codes, g.WellFormed W) (φ₀ : Qubits W) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (A : Fin (codes.queryCountAt (2 * n)) → (Fin n ↪ Fin W))
      (φ : Fin (codes.queryCountAt (2 * n)) → Qubits W),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
        ‖(UnitaryOracleCircuit.toCircuit W (plantBlockReflection V n g ψ hψ) codes).eval φ₀ -
            (UnitaryOracleCircuit.toCircuit W V codes).eval φ₀‖ ≤
          2 * ∑ t : Fin (codes.queryCountAt (2 * n)),
            Real.sqrt (queryWeight (A t) ψ (φ t)) := by
  induction codes generalizing φ₀ with
  | nil =>
    have h0 : UnitaryOracleCircuit.queryCountAt (2 * n) [] = 0 := rfl
    refine ⟨fun t => Fin.elim0 (Fin.cast h0 t), fun t => Fin.elim0 (Fin.cast h0 t),
      fun t => Fin.elim0 (Fin.cast h0 t), fun g ψ hψ => ?_⟩
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil, sub_self,
      norm_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  | cons inst gs ih =>
    have hinst : inst.WellFormed W := hcodes inst (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed W := fun g' hg' => hcodes g' (List.mem_cons_of_mem _ hg')
    cases inst with
    | gate c =>
      have hcnt : UnitaryOracleCircuit.queryCountAt (2 * n) (.gate c :: gs) =
          UnitaryOracleCircuit.queryCountAt (2 * n) gs := by
        simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt]
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
        (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hinst)
      obtain ⟨A, φ, hnorm, hbound⟩ :=
        ih hgs (pg.eval φ₀) (by rw [LinearIsometryEquiv.norm_map, hφ₀])
      refine ⟨fun t => A (Fin.cast hcnt t), fun t => φ (Fin.cast hcnt t),
        fun t => hnorm _, fun g ψ hψ => ?_⟩
      simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
        UnitaryOracleGateCode.toPlacedGate?, hpg, Circuit.eval_cons]
      exact (hbound g ψ hψ).trans_eq (congrArg (2 * ·) (sum_sqrt_queryWeight_cast hcnt A ψ φ).symm)
    | query q =>
      have hq : q.WellFormed W := hinst
      set pgV := q.toPlacedGate V hq
      obtain ⟨Arest, φrest, hnorm, hbound⟩ :=
        ih hgs (pgV.eval φ₀) (by rw [LinearIsometryEquiv.norm_map, hφ₀])
      by_cases hlen : q.wires.length = 2 * n
      · have hcnt : UnitaryOracleCircuit.queryCountAt (2 * n) (.query q :: gs) =
            UnitaryOracleCircuit.queryCountAt (2 * n) gs + 1 := by
          simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt, hlen]
        let A₀ : Fin n ↪ Fin W :=
          targetHalfEmb ((Fin.castOrderIso hlen).symm.toEmbedding.trans (q.targetEmb hq))
        let Aall : Fin (UnitaryOracleCircuit.queryCountAt (2 * n) gs + 1) → Fin n ↪ Fin W :=
          Fin.cases A₀ Arest
        let φall : Fin (UnitaryOracleCircuit.queryCountAt (2 * n) gs + 1) → Qubits W :=
          Fin.cases φ₀ φrest
        refine ⟨fun t => Aall (Fin.cast hcnt t), fun t => φall (Fin.cast hcnt t),
          fun t => Fin.cases (motive := fun s => ‖φall s‖ = 1) hφ₀ hnorm (Fin.cast hcnt t),
          fun g ψ hψ => ?_⟩
        set U := plantBlockReflection V n g ψ hψ
        rw [toCircuit_cons_query_eval U q hq, toCircuit_cons_query_eval V q hq,
          sum_sqrt_queryWeight_cast hcnt Aall ψ φall, Fin.sum_univ_succ, mul_add]
        have htri := norm_sub_le_norm_sub_add_norm_sub
          ((UnitaryOracleCircuit.toCircuit W U gs).eval ((q.toPlacedGate U hq).eval φ₀))
          ((UnitaryOracleCircuit.toCircuit W U gs).eval (pgV.eval φ₀))
          ((UnitaryOracleCircuit.toCircuit W V gs).eval (pgV.eval φ₀))
        rw [← map_sub, LinearIsometryEquiv.norm_map] at htri
        exact htri.trans (add_le_add
          (norm_queryStep_plantBlockReflection_sub_le hVn q hq hlen g ψ hψ φ₀) (hbound g ψ hψ))
      · have hcnt : UnitaryOracleCircuit.queryCountAt (2 * n) (.query q :: gs) =
            UnitaryOracleCircuit.queryCountAt (2 * n) gs := by
          simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt, hlen]
        refine ⟨fun t => Arest (Fin.cast hcnt t), fun t => φrest (Fin.cast hcnt t),
          fun t => hnorm _, fun g ψ hψ => ?_⟩
        set U := plantBlockReflection V n g ψ hψ
        have hpg_eq : q.toPlacedGate U hq = pgV := by
          simp only [pgV, UnitaryOracleQueryCode.toPlacedGate, U,
            plantBlockReflection_ne V g ψ hψ hlen]
        rw [toCircuit_cons_query_eval U q hq, hpg_eq, toCircuit_cons_query_eval V q hq]
        exact (hbound g ψ hψ).trans_eq
          (congrArg (2 * ·) (sum_sqrt_queryWeight_cast hcnt Arest ψ φrest).symm)

/-- **Squared acceptance-probability BBBV hybrid bound for block reflections**: for any well-formed
unitary-oracle circuit on `W` qubits making `T = codes.queryCountAt (2 * n)` queries at arity
`2 * n`, there exist `T` `n`-qubit wire embeddings `A` and unit states `φ` along the base
`V`-trajectory (independent of `g` and `ψ`) such that for every predicate `g` and unit `ψ`,
`(p_{U} - p_{V})² ≤ 4 T ∑_{t : Fin T} queryWeight (A t) ψ (φ t)`. -/
private theorem exists_querySteps_sq_acceptProb_plantBlockReflection_sub_le {W n : ℕ}
    {V : UnitaryOracle}
    (hVn : V (2 * n) = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed W)
    (φ₀ : Qubits W) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (A : Fin (codes.queryCountAt (2 * n)) → (Fin n ↪ Fin W))
      (φ : Fin (codes.queryCountAt (2 * n)) → Qubits W),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
        (measureProb
            ((UnitaryOracleCircuit.toCircuit W (plantBlockReflection V n g ψ hψ) codes).eval φ₀)
            (accepting W) -
          measureProb ((UnitaryOracleCircuit.toCircuit W V codes).eval φ₀) (accepting W)) ^ 2 ≤
          4 * (codes.queryCountAt (2 * n) : ℝ) *
            ∑ t : Fin (codes.queryCountAt (2 * n)), queryWeight (A t) ψ (φ t) := by
  obtain ⟨A, φ, hnorm, hbound⟩ :=
    exists_querySteps_norm_eval_plantBlockReflection_sub_le hVn codes hcodes φ₀ hφ₀
  refine ⟨A, φ, hnorm, fun g ψ hψ => ?_⟩
  have hn1 :
      ‖(UnitaryOracleCircuit.toCircuit W (plantBlockReflection V n g ψ hψ) codes).eval φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hφ₀]
  have hn2 : ‖(UnitaryOracleCircuit.toCircuit W V codes).eval φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hφ₀]
  have hle := (abs_measureProb_sub_le_norm_sub hn1 hn2 (accepting W)).trans (hbound g ψ hψ)
  have hcs :
      (∑ t : Fin (codes.queryCountAt (2 * n)),
          Real.sqrt (queryWeight (A t) ψ (φ t))) ^ 2 ≤
        (codes.queryCountAt (2 * n) : ℝ) *
          ∑ t : Fin (codes.queryCountAt (2 * n)), queryWeight (A t) ψ (φ t) := by
    have h1 := sq_sum_le_card_mul_sum_sq
      (s := (univ : Finset (Fin (codes.queryCountAt (2 * n)))))
      (f := fun t => Real.sqrt (queryWeight (A t) ψ (φ t)))
    simp only [card_univ, Fintype.card_fin] at h1
    refine h1.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun t _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    (measureProb
        ((UnitaryOracleCircuit.toCircuit W (plantBlockReflection V n g ψ hψ) codes).eval φ₀)
        (accepting W) -
      measureProb ((UnitaryOracleCircuit.toCircuit W V codes).eval φ₀) (accepting W)) ^ 2
      = |measureProb
          ((UnitaryOracleCircuit.toCircuit W (plantBlockReflection V n g ψ hψ) codes).eval φ₀)
          (accepting W) -
        measureProb ((UnitaryOracleCircuit.toCircuit W V codes).eval φ₀) (accepting W)| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (2 * ∑ t : Fin (codes.queryCountAt (2 * n)),
          Real.sqrt (queryWeight (A t) ψ (φ t))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = 4 * (∑ t : Fin (codes.queryCountAt (2 * n)),
          Real.sqrt (queryWeight (A t) ψ (φ t))) ^ 2 := by ring
    _ ≤ 4 * ((codes.queryCountAt (2 * n) : ℝ) *
          ∑ t : Fin (codes.queryCountAt (2 * n)), queryWeight (A t) ψ (φ t)) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = 4 * (codes.queryCountAt (2 * n) : ℝ) *
          ∑ t : Fin (codes.queryCountAt (2 * n)), queryWeight (A t) ψ (φ t) := by ring

/-! ### Phase concentration for block reflections -/

/-- **Phase concentration for block reflections**: given `V (2 * n) = 1`, a predicate
`g : (Fin n → Bool) → Bool`, a finite index set `ι` of cardinality `≤ 2 ^ M`, a family of unit
initial states `init : ι → Qubits W`, and `ε > 0` with
`32 * T ^ 2 * (M + 1) < ε ^ 2 * 2 ^ n` (`T = codes.queryCountAt (2 * n)`), there exists a Boolean
phase state `phaseState f` whose planted block reflection shifts the acceptance probability by
strictly less than `ε` for every `i : ι`. -/
private theorem exists_phaseState_forall_blockReflection_acceptProb_close {W n M : ℕ} {ι : Type*}
    [Fintype ι] {V : UnitaryOracle} (hVn : V (2 * n) = 1) (codes : UnitaryOracleCircuit)
    (hcodes : ∀ g ∈ codes, g.WellFormed W) (g : (Fin n → Bool) → Bool)
    (hcard : Fintype.card ι ≤ 2 ^ M) (init : ι → Qubits W) (hinit : ∀ i, ‖init i‖ = 1)
    {ε : ℝ} (hε : 0 < ε)
    (hparam : 32 * (codes.queryCountAt (2 * n) : ℝ) ^ 2 * (M + 1 : ℝ) < ε ^ 2 * (2 : ℝ) ^ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ i : ι,
        |measureProb ((UnitaryOracleCircuit.toCircuit W
              (plantBlockReflection V n g (phaseState f) (norm_phaseState f)) codes).eval
                (init i))
            (accepting W) -
          measureProb ((UnitaryOracleCircuit.toCircuit W V codes).eval (init i)) (accepting W)| <
          ε := by
  by_cases hT0 : codes.queryCountAt (2 * n) = 0
  · refine ⟨fun _ => false, fun i => ?_⟩
    have hnoq : ∀ q, UnitaryOracleGateCode.query q ∈ codes → q.wires.length ≠ 2 * n := by
      intro q hq hlen
      have hpos : 0 < codes.queryCountAt (2 * n) := by
        rw [UnitaryOracleCircuit.queryCountAt, List.countP_pos_iff]
        exact ⟨.query q, hq, by simp [UnitaryOracleGateCode.isQueryAt, hlen]⟩
      omega
    have hcirc :
        UnitaryOracleCircuit.toCircuit W
            (plantBlockReflection V n g (phaseState fun _ => false) (norm_phaseState _)) codes =
          UnitaryOracleCircuit.toCircuit W V codes :=
      UnitaryOracleCircuit.toCircuit_congr fun q hq =>
        plantBlockReflection_ne V g _ _ (hnoq q hq)
    rw [hcirc, sub_self, abs_zero]
    exact hε
  · refine exists_phaseState_forall_lt_of_sq_le_queryWeight (W := W) (Nat.pos_of_ne_zero hT0)
      hcard _ (fun i => ?_) hε hparam
    obtain ⟨A, φ, hnorm, hbound⟩ :=
      exists_querySteps_sq_acceptProb_plantBlockReflection_sub_le hVn codes hcodes
        (init i) (hinit i)
    exact ⟨A, φ, hnorm, fun f => by
      rw [sq_abs]
      exact hbound g (phaseState f) (norm_phaseState f)⟩

/-! ### 1-Query `blockMarkedStateVerifier` for `BQP^U/qpoly` and `QMA^U` -/

private def blockVerifierInstructions (n : ℕ) : UnitaryOracleCircuit :=
  [ .gate (false, (true, 2 * n, [])),
    .query ⟨false, some (2 * n), List.range (2 * n)⟩,
    .gate (false, (true, 2 * n, [])) ] ++
  (GateCode.swapWireCodes 0 (2 * n)).map fun g => .gate (false, g)

private def blockVerifierDesc (ℓ : ℕ) : UnitaryOracleCircuitDescription :=
  if ℓ = 0 then
    { width := 1, witnessLength := 0, instructions := [] }
  else
    { width := 2 * ℓ + 1, witnessLength := ℓ, instructions := blockVerifierInstructions ℓ }

private theorem blockQuery_wellFormed (n : ℕ) :
    (UnitaryOracleQueryCode.mk false (some (2 * n)) (List.range (2 * n))).WellFormed
      (2 * n + 1) := by
  refine ⟨List.nodup_range, fun w hw => by rw [List.mem_range] at hw; omega, fun c hc => ?_⟩
  cases hc
  exact ⟨by omega, fun hmem => by rw [List.mem_range] at hmem; omega⟩

private theorem blockVerifierDesc_wellFormed (ℓ : ℕ) : (blockVerifierDesc ℓ).WellFormed ℓ := by
  unfold blockVerifierDesc
  split_ifs with h0
  · subst h0
    exact ⟨by dsimp only; omega, by dsimp only; omega, fun _ h => by cases h⟩
  · refine ⟨by dsimp only; omega, by dsimp only; omega, fun g hg => ?_⟩
    dsimp only at hg ⊢
    unfold blockVerifierInstructions at hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1
      rcases hg1 with rfl | rfl | rfl
      · exact ⟨by omega, rfl⟩
      · exact blockQuery_wellFormed ℓ
      · exact ⟨by omega, rfl⟩
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg2
      exact (GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) gc hgc).2

/-- **1-query polynomial-time uniform verifier family** for `unitaryBlockMarkedLanguage U`: on
inputs of length `n ≥ 1`, applies `H(2n)`, controlled-`U_{2n}` on wires `0, …, 2n - 1` controlled
by qubit `2n`, `H(2n)`, and `SWAP(0, 2n)`. -/
private def blockMarkedStateVerifier : UniformUnitaryOracleVerifierFamily where
  description := blockVerifierDesc
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription UnitaryOracleQueryCode in
    have hphase : ComputableInPolyTime (fun g : GateCode => (false, g))
        encGateCode encPhaseGateCode := by
      unfold encPhaseGateCode
      fun_prop
    have hgate : ComputableInPolyTime (fun g : GateCode => UnitaryOracleGateCode.gate (false, g))
        encGateCode encUnitaryOracleGateCode := by
      fun_prop
    have hswap : ComputableInPolyTime (fun n : ℕ => GateCode.swapWireCodes 0 (2 * n))
        encUnary (encList encGateCode) := by
      unfold GateCode.swapWireCodes
      fun_prop
    have hmid : ComputableInPolyTime
        (fun n : ℕ =>
          [ UnitaryOracleGateCode.gate (false, (true, 2 * n, [])),
            UnitaryOracleGateCode.query ⟨false, some (2 * n), List.range (2 * n)⟩,
            UnitaryOracleGateCode.gate (false, (true, 2 * n, [])) ])
        encUnary (encList encUnitaryOracleGateCode) := by
      fun_prop
    have hinst : ComputableInPolyTime blockVerifierInstructions encUnary
        (encList encUnitaryOracleGateCode) := by
      unfold blockVerifierInstructions
      fun_prop
    have hcond : ComputableInPolyTime (fun ℓ : ℕ => decide (ℓ = 0)) encUnary encBool :=
      (ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.id' (α := ℕ)).prod (.const 1))).of_enc_eq fun ℓ =>
        congrArg encBool (by by_cases h : ℓ = 0 <;> simp [h])
    unfold blockVerifierDesc
    exact ComputableInPolyTime.ite_decide hcond (.const _) (by fun_prop)
  wellFormed := blockVerifierDesc_wellFormed

/-- Restricting a sum over `Fin W → Bool` against `embedState e s w` collapses to the `n`-bit
witness register `Fin n → Bool` via `glue e · s`. -/
private theorem sum_embedState_eq_sum_glue {n W : ℕ} (e : Fin n ↪ Fin W)
    (s : Fin W → Bool) (w : Qubits n) (f : (Fin W → Bool) → ℂ) :
    ∑ z : Fin W → Bool, f z * (embedState e s w).ofLp z =
      ∑ x' : Fin n → Bool, f (glue e x' s) * w.ofLp x' := by
  have hzero : ∀ z : Fin W → Bool, ¬AgreeOff e z s → f z * (embedState e s w).ofLp z = 0 :=
    fun z hz => by rw [embedState_apply, ite_eq_right hz, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (univ.filter fun z => AgreeOff e z s))
    (fun z _ hz => hzero z (by simpa only [mem_filter, mem_univ, true_and] using hz))]
  refine Finset.sum_bij (fun z _ => z ∘ e) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [mem_filter, mem_univ, true_and] at hz₁ hz₂
    funext j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      exact congrFun heq i
    · push Not at hj
      exact (hz₁ j hj).trans (hz₂ j hj).symm
  · intro x' _
    exact ⟨glue e x' s, mem_filter.mpr ⟨mem_univ _, agreeOff_glue e x' s⟩, glue_comp e x' s⟩
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    have hglue : glue e (z ∘ e) s = z := by
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [glue_apply_emb, Function.comp_apply]
      · push Not at hj
        rw [glue_of_not _ _ _ hj, hz j hj]
    rw [embedState_apply, ite_eq_left hz, hglue]

private theorem agreeOff_blockEmb_iff {n : ℕ} (u s : Fin (2 * n + 1) → Bool) :
    AgreeOff (blockEmb n (by omega : n + n ≤ 2 * n + 1)) u s ↔
      u ⟨2 * n, by omega⟩ = s ⟨2 * n, by omega⟩ ∧
      (fun i : Fin n => u ⟨i.val, by omega⟩) = (fun i : Fin n => s ⟨i.val, by omega⟩) := by
  set e : Fin n ↪ Fin (2 * n + 1) := blockEmb n (by omega : n + n ≤ 2 * n + 1)
  constructor
  · intro h
    refine ⟨h ⟨2 * n, by omega⟩ (fun i hi => by
      have := congrArg Fin.val hi
      simp only [e, blockEmb_apply_val] at this
      omega),
      funext fun i => h ⟨i.val, by omega⟩ (fun j hj => by
        have := congrArg Fin.val hj
        simp only [e, blockEmb_apply_val] at this
        omega)⟩
  · rintro ⟨h2n, hlow⟩ j hj
    by_cases hlt : j.val < n
    · exact congrFun hlow ⟨j.val, hlt⟩
    · by_cases hlt2 : j.val < 2 * n
      · exfalso
        exact hj ⟨j.val - n, by omega⟩ (Fin.ext (by simp only [e, blockEmb_apply_val]; omega))
      · rw [show j = ⟨2 * n, by omega⟩ from Fin.ext (by dsimp only; omega), h2n]

private theorem place_controlled_blockReflectGate_entry {n : ℕ}
    (A' : Fin (2 * n + 1) ↪ Fin (2 * n + 1))
    (h0 : A' 0 = ⟨2 * n, by omega⟩)
    (hsucc : ∀ i : Fin (2 * n), A' i.succ = ⟨i.val, by omega⟩)
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (s y : Fin (2 * n + 1) → Bool) (x' : Fin n → Bool)
    (hy : AgreeOff (blockEmb n (by omega : n + n ≤ 2 * n + 1)) y s) :
    (place A' (Gate.controlledGate (blockReflectGate g ψ hψ)) : Matrix _ _ ℂ) y
        (glue (blockEmb n (by omega : n + n ≤ 2 * n + 1)) x' s) =
      if s ⟨2 * n, by omega⟩ = true ∧ g (fun i : Fin n => s ⟨i.val, by omega⟩) = true then
        (reflectGate ψ hψ : Matrix _ _ ℂ) (y ∘ blockEmb n (by omega : n + n ≤ 2 * n + 1)) x'
      else if y ∘ blockEmb n (by omega : n + n ≤ 2 * n + 1) = x' then 1 else 0 := by
  set e : Fin n ↪ Fin (2 * n + 1) := blockEmb n (by omega : n + n ≤ 2 * n + 1)
  have hoff_vac : ∀ j, (¬∃ i, A' i = j) → y j = glue e x' s j := fun j hj => by
    exfalso
    apply hj
    by_cases h2n : j.val = 2 * n
    · exact ⟨0, h0.trans (Fin.ext h2n.symm)⟩
    · exact ⟨(⟨j.val, by omega⟩ : Fin (2 * n)).succ, (hsucc _).trans (Fin.ext rfl)⟩
  have hlt_tail (u : Fin (2 * n + 1) → Bool) :
      leftHalf (Fin.tail (u ∘ A')) = fun i : Fin n => u ⟨i.val, by omega⟩ := by
    funext i
    simp only [leftHalf, Fin.tail, Function.comp_apply, hsucc]
  have hrt_tail (u : Fin (2 * n + 1) → Bool) : rightHalf (Fin.tail (u ∘ A')) = u ∘ e := by
    funext i
    have hidx : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) = e i :=
      Fin.ext (by simp only [e, blockEmb_apply_val]; omega)
    simp only [rightHalf, Fin.tail, Function.comp_apply, hsucc, hidx]
  obtain ⟨hy2n, hylow⟩ := (agreeOff_blockEmb_iff y s).mp hy
  obtain ⟨hz2n, hzlow⟩ := (agreeOff_blockEmb_iff (glue e x' s) s).mp (agreeOff_glue e x' s)
  have hy0 : (y ∘ A') 0 = s ⟨2 * n, by omega⟩ := by simp only [Function.comp_apply, h0, hy2n]
  have hz0 : (glue e x' s ∘ A') 0 = s ⟨2 * n, by omega⟩ := by
    simp only [Function.comp_apply, h0, hz2n]
  rw [place_apply, ite_eq_left hoff_vac, Gate.controlledGate_apply, hy0, hz0,
    ite_eq_right (not_not.mpr rfl)]
  cases s ⟨2 * n, by omega⟩
  · simp only [↓reduceIte, Bool.false_eq_true, false_and]
    by_cases heq : y ∘ e = x'
    · have hyz : y ∘ A' = glue e x' s ∘ A' := funext fun i =>
        Fin.cases (by rw [hy0, hz0]) (fun k => by
          by_cases hlt : k.val < n
          · simp only [Function.comp_apply, hsucc]
            exact (congrFun hylow ⟨k.val, hlt⟩).trans (congrFun hzlow ⟨k.val, hlt⟩).symm
          · have hk : (⟨k.val, by omega⟩ : Fin (2 * n + 1)) = e ⟨k.val - n, by omega⟩ :=
              Fin.ext (by simp only [e, blockEmb_apply_val]; omega)
            simp only [Function.comp_apply, hsucc, hk, glue_apply_emb]
            exact congrFun heq ⟨k.val - n, by omega⟩) i
      simp [heq, hyz]
    · have hyz : y ∘ A' ≠ glue e x' s ∘ A' := fun h => heq (by
        simpa only [Function.comp_apply, hrt_tail, glue_comp] using
          congrArg (rightHalf ∘ Fin.tail) h)
      simp [heq, hyz]
  · simp only [Bool.true_eq_false, ↓reduceIte, true_and, blockReflectGate_apply,
      hlt_tail, hrt_tail, glue_comp, hylow, hzlow, ne_eq, not_true_eq_false]
    cases g (fun i : Fin n => s ⟨i.val, by omega⟩)
    · simp only [↓reduceIte, Bool.false_eq_true]
      by_cases heq : y ∘ e = x'
      · have htail : Fin.tail (y ∘ A') = Fin.tail (glue e x' s ∘ A') := by
          rw [← blockPair_leftHalf_rightHalf (Fin.tail (y ∘ A')),
            ← blockPair_leftHalf_rightHalf (Fin.tail (glue e x' s ∘ A')),
            hlt_tail, hlt_tail, hrt_tail, hrt_tail, hylow, hzlow, glue_comp, heq]
        simp [heq, htail]
      · have htail : Fin.tail (y ∘ A') ≠ Fin.tail (glue e x' s ∘ A') := fun h => heq (by
          simpa only [hrt_tail, glue_comp] using congrArg rightHalf h)
        simp [heq, htail]
    · simp only [Bool.true_eq_false, ↓reduceIte]

/-- Action of controlled `blockReflectGate g ψ hψ` (with control `2n` and targets `0, …, 2n - 1`)
on an embedded witness state `embedState (blockEmb n _) s w`. -/
private theorem eval_controlled_blockReflectGate_embedState {n : ℕ}
    (A' : Fin (2 * n + 1) ↪ Fin (2 * n + 1))
    (h0 : A' 0 = ⟨2 * n, by omega⟩)
    (hsucc : ∀ i : Fin (2 * n), A' i.succ = ⟨i.val, by omega⟩)
    (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (s : Fin (2 * n + 1) → Bool) (w : Qubits n) :
    unitaryEquiv (place A' (Gate.controlledGate (blockReflectGate g ψ hψ)))
        (embedState (blockEmb n (by omega : n + n ≤ 2 * n + 1)) s w) =
      embedState (blockEmb n (by omega : n + n ≤ 2 * n + 1)) s
        (if s ⟨2 * n, by omega⟩ = true ∧ g (fun i : Fin n => s ⟨i.val, by omega⟩) = true then
          unitaryEquiv (reflectGate ψ hψ) w
        else w) := by
  set e : Fin n ↪ Fin (2 * n + 1) := blockEmb n (by omega : n + n ≤ 2 * n + 1)
  have hoff_vac (y z : Fin (2 * n + 1) → Bool) :
      ∀ j, (¬∃ i, A' i = j) → y j = z j := fun j hj => by
    exfalso
    apply hj
    by_cases h2n : j.val = 2 * n
    · exact ⟨0, h0.trans (Fin.ext h2n.symm)⟩
    · exact ⟨(⟨j.val, by omega⟩ : Fin (2 * n)).succ, (hsucc _).trans (Fin.ext rfl)⟩
  have hlt_tail (u : Fin (2 * n + 1) → Bool) :
      leftHalf (Fin.tail (u ∘ A')) = fun i : Fin n => u ⟨i.val, by omega⟩ := by
    funext i
    simp only [leftHalf, Fin.tail, Function.comp_apply, hsucc]
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, embedState_apply]
  by_cases hy : AgreeOff e y s
  · rw [ite_eq_left hy, sum_embedState_eq_sum_glue]
    have hentry (x' : Fin n → Bool) :
        (place A' (Gate.controlledGate (blockReflectGate g ψ hψ)) : Matrix _ _ ℂ) y (glue e x' s) =
          if s ⟨2 * n, by omega⟩ = true ∧ g (fun i : Fin n => s ⟨i.val, by omega⟩) = true then
            (reflectGate ψ hψ : Matrix _ _ ℂ) (y ∘ e) x'
          else if y ∘ e = x' then 1 else 0 :=
      place_controlled_blockReflectGate_entry A' h0 hsucc g ψ hψ s y x' hy
    have hsum_eq :
        ∑ x' : Fin n → Bool,
            (place A' (Gate.controlledGate (blockReflectGate g ψ hψ)) : Matrix _ _ ℂ) y
              (glue e x' s) * w.ofLp x' =
          ∑ x' : Fin n → Bool,
            (if s ⟨2 * n, by omega⟩ = true ∧ g (fun i : Fin n => s ⟨i.val, by omega⟩) = true then
              (reflectGate ψ hψ : Matrix _ _ ℂ) (y ∘ e) x'
            else if y ∘ e = x' then 1 else 0) * w.ofLp x' :=
      Finset.sum_congr rfl fun x' _ => congrArg (· * w.ofLp x') (hentry x')
    rw [hsum_eq]
    by_cases hcond : s ⟨2 * n, by omega⟩ = true ∧ g (fun i : Fin n => s ⟨i.val, by omega⟩) = true
    · simp only [hcond, and_self, ↓reduceIte]
      rw [unitaryEquiv_apply, mulVec, dotProduct]
    · simp only [hcond, ↓reduceIte]
      rw [Finset.sum_eq_single (y ∘ e)]
      · simp
      · intro x' _ hx'
        simp [Ne.symm hx']
      · intro hm
        exact absurd (mem_univ _) hm
  · rw [ite_eq_right hy, sum_embedState_eq_sum_glue]
    refine Finset.sum_eq_zero fun x' _ => ?_
    obtain ⟨hz2n, hzlow⟩ := (agreeOff_blockEmb_iff (glue e x' s) s).mp (agreeOff_glue e x' s)
    rw [place_apply, ite_eq_left (hoff_vac _ _), Gate.controlledGate_apply]
    by_cases h2n : y ⟨2 * n, by omega⟩ = s ⟨2 * n, by omega⟩
    · have hy0 : (y ∘ A') 0 = s ⟨2 * n, by omega⟩ := by simp only [Function.comp_apply, h0, h2n]
      have hz0 : (glue e x' s ∘ A') 0 = s ⟨2 * n, by omega⟩ := by
        simp only [Function.comp_apply, h0, hz2n]
      have hlow_ne : (fun i : Fin n => y ⟨i.val, by omega⟩) ≠
          (fun i : Fin n => s ⟨i.val, by omega⟩) := fun h =>
        hy ((agreeOff_blockEmb_iff y s).mpr ⟨h2n, h⟩)
      rw [hy0, hz0, ite_eq_right (not_not.mpr rfl)]
      cases s ⟨2 * n, by omega⟩
      · have hyz : y ∘ A' ≠ glue e x' s ∘ A' := fun h => hlow_ne (by
          simpa only [Function.comp_apply, hlt_tail, hzlow] using
            congrArg (leftHalf ∘ Fin.tail) h)
        simp [hyz]
      · simp only [Bool.true_eq_false, ↓reduceIte, blockReflectGate_apply, hlt_tail, hzlow,
          hlow_ne, ne_eq, not_false_eq_true, zero_mul]
    · have h0ne : (y ∘ A') 0 ≠ (glue e x' s ∘ A') 0 := by
        simp only [Function.comp_apply, h0, hz2n]
        exact h2n
      rw [ite_eq_left h0ne, zero_mul]

private theorem blockMarkedStateVerifier_witnessLength_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (blockMarkedStateVerifier.description ℓ).witnessLength = ℓ := by
  change (blockVerifierDesc ℓ).witnessLength = ℓ
  unfold blockVerifierDesc
  rw [ite_eq_right (by omega)]

private theorem blockMarkedStateVerifier_acceptProb_eq_of_pos (U : UnitaryOracle)
    (x : List Bool) (hx : 1 ≤ x.length)
    (w : Qubits (blockMarkedStateVerifier.description x.length).witnessLength) :
    let n := x.length
    let W := 2 * n + 1
    let φ : Qubits n :=
      WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos hx))
    blockMarkedStateVerifier.acceptProb U x w =
      measureProb
        ((UnitaryOracleCircuit.toCircuit W U (blockVerifierInstructions n)).eval
          (embedState (blockEmb n (by omega : n + n ≤ W)) (inputState W x) φ))
        (accepting W) := by
  intro n W φ
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
    UniformUnitaryOracleVerifierFamily.initialState UniformUnitaryOracleVerifierFamily.witnessQubits
  have hne : x.length ≠ 0 := by omega
  have haux :
      ∀ (D : UnitaryOracleCircuitDescription)
        (hD : D = { width := W, witnessLength := n, instructions := blockVerifierInstructions n })
        (hwf : D.WellFormed x.length) (w' : Qubits D.witnessLength)
        (hw' : ∀ z : Fin n → Bool, φ.ofLp z = w'.ofLp (z ∘ Fin.cast (by rw [hD]))),
        measureProb
          ((UnitaryOracleCircuit.toCircuit D.width U D.instructions).eval
            (embedState (blockEmb x.length hwf.input_le) (inputState D.width x) w'))
          (accepting D.width) =
        measureProb
          ((UnitaryOracleCircuit.toCircuit W U (blockVerifierInstructions n)).eval
            (embedState (blockEmb n (by omega : n + n ≤ W)) (inputState W x) φ))
          (accepting W) := by
    intro D hD hwf w' hw'
    subst hD
    have hweq : w' = φ := by ext z; exact (hw' z).symm
    rw [hweq]
  exact haux (blockMarkedStateVerifier.description x.length)
    (by change blockVerifierDesc x.length = _; unfold blockVerifierDesc; rw [ite_eq_right hne])
    (blockMarkedStateVerifier.wellFormed x.length) w (fun _ => rfl)

/-- Shared controlled-`U_{2n}` query action inside `blockVerifierInstructions n` on an embedded
witness state with control qubit `2n` set to `b` and input register initialized to `x`. -/
private theorem eval_blockVerifier_ctrlQuery {n : ℕ} {U : UnitaryOracle}
    {g : (Fin n → Bool) → Bool} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (hUn : U (2 * n) = blockReflectGate g ψ hψ) (x : List Bool) (hx : x.length = n)
    (b : Bool) (φ : Qubits n) :
    let W := 2 * n + 1
    let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
    let k : Fin W := ⟨2 * n, by omega⟩
    (UnitaryOracleCircuit.toCircuit W U
      [.query ⟨false, some (2 * n), List.range (2 * n)⟩]).eval
        (embedState e (Function.update (inputState W x) k b) φ) =
      embedState e (Function.update (inputState W x) k b)
        (if b = true ∧ g (fun i : Fin n => x[i.val]'(by omega)) = true then
          unitaryEquiv (reflectGate ψ hψ) φ
        else φ) := by
  subst hx
  intro W e k
  have hs₀_low : (fun i : Fin x.length => inputState W x ⟨i.val, by omega⟩) =
      (fun i : Fin x.length => x[i.val]) := by
    funext i
    have := readBit_inputState (m := W) (x := x) (by omega : x.length ≤ W) i.val
    rw [readBit_of_lt _ (by omega : i.val < W), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem i.isLt, Option.getD_some] at this
    exact this
  have hupd_low :
      (fun i : Fin x.length => Function.update (inputState W x) k b ⟨i.val, by omega⟩) =
        (fun i : Fin x.length => x[i.val]) := by
    funext i
    rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [k] at this; omega)]
    exact congrFun hs₀_low i
  have hqwf := blockQuery_wellFormed x.length
  have hwl : (List.range (2 * x.length)).length = 2 * x.length := List.length_range
  set A' : Fin (2 * x.length + 1) ↪ Fin W :=
    (Fin.castOrderIso (by simp [List.length_range])).symm.toEmbedding.trans
      (UnitaryOracleQueryCode.controlledEmb hqwf rfl)
  have hA'0 : A' 0 = k := Fin.ext rfl
  have hA'succ : ∀ i : Fin (2 * x.length), A' i.succ = ⟨i.val, by omega⟩ := fun i => Fin.ext (by
    simp only [A', Function.Embedding.trans_apply]
    change ((2 * x.length) :: List.range (2 * x.length))[i.val + 1]'(by simp) = i.val
    simp)
  have hq_eval (v : Qubits W) :
      (UnitaryOracleCircuit.toCircuit W U
        [.query ⟨false, some (2 * x.length), List.range (2 * x.length)⟩]).eval v =
        unitaryEquiv (place A' (Gate.controlledGate (blockReflectGate g ψ hψ))) v := by
    rw [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hqwf, Circuit.eval_cons, Circuit.eval_nil]
    simp only [UnitaryOracleQueryCode.toPlacedGate, Bool.cond_false, PlacedGate.eval,
      PlacedGate.matrix]
    have haux : ∀ (m : ℕ) (hm : m = 2 * x.length) (B : Fin (m + 1) ↪ Fin W)
        (hB : B = (Fin.castOrderIso (congrArg (· + 1) hm)).toEmbedding.trans A'),
        unitaryEquiv (place B (Gate.controlledGate (U m))) v =
          unitaryEquiv (place A' (Gate.controlledGate (blockReflectGate g ψ hψ))) v := by
      intro m hm B hB
      subst hm; subst hB
      rw [hUn]
      congr 2
    exact haux (List.range (2 * x.length)).length hwl
      (UnitaryOracleQueryCode.controlledEmb hqwf rfl) (by ext i; simp [A'])
  rw [hq_eval, eval_controlled_blockReflectGate_embedState A' hA'0 hA'succ g ψ hψ
    (Function.update (inputState W x) k b) φ, Function.update_self, hupd_low]

private theorem eval_blockVerifier_mid (n : ℕ) (U : UnitaryOracle) (φ : Qubits (2 * n + 1)) :
    (UnitaryOracleCircuit.toCircuit (2 * n + 1) U
      [ .gate (false, (true, 2 * n, [])),
        .query ⟨false, some (2 * n), List.range (2 * n)⟩,
        .gate (false, (true, 2 * n, [])) ]).eval φ =
      (Circuit.ofCodes (2 * n + 1) [(true, 2 * n, [])]).eval
        ((UnitaryOracleCircuit.toCircuit (2 * n + 1) U
          [.query ⟨false, some (2 * n), List.range (2 * n)⟩]).eval
          ((Circuit.ofCodes (2 * n + 1) [(true, 2 * n, [])]).eval φ)) := by
  have hsplit :
      ([ .gate (false, (true, 2 * n, [])),
         .query ⟨false, some (2 * n), List.range (2 * n)⟩,
         .gate (false, (true, 2 * n, [])) ] : UnitaryOracleCircuit) =
      ([.gate (false, (true, 2 * n, []))] ++
        [.query ⟨false, some (2 * n), List.range (2 * n)⟩]) ++
        [.gate (false, (true, 2 * n, []))] := rfl
  have hgate : UnitaryOracleCircuit.toCircuit (2 * n + 1) U [.gate (false, (true, 2 * n, []))] =
      Circuit.ofCodes (2 * n + 1) [(true, 2 * n, [])] :=
    UnitaryOracleCircuit.toCircuit_map_gateCode (2 * n + 1) U [(true, 2 * n, [])]
  rw [hsplit, UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
    Circuit.eval_append, Circuit.eval_append, hgate]

/-- Exact completeness `= 1`: on any length-`n` input `x` (`n ≥ 1`) with
`U (2 * n) = blockReflectGate g ψ hψ` and `g x = true`, `blockMarkedStateVerifier` accepts with
probability `1` given the length-dependent quantum state `ψ` (cast to `witnessLength`). -/
private theorem blockMarkedStateVerifier_acceptProb_yes {n : ℕ} (hn : 1 ≤ n) {U : UnitaryOracle}
    {g : (Fin n → Bool) → Bool} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (hUn : U (2 * n) = blockReflectGate g ψ hψ)
    (x : List Bool) (hx : x.length = n)
    (hgx : g (fun i : Fin n => x[i.val]'(by omega)) = true)
    (w : Qubits (blockMarkedStateVerifier.description x.length).witnessLength)
    (hw : ∀ z : Fin n → Bool,
      ψ.ofLp z =
        w.ofLp (z ∘ Fin.cast ((blockMarkedStateVerifier_witnessLength_pos (by omega)).trans hx))) :
    blockMarkedStateVerifier.acceptProb U x w = 1 := by
  subst hx
  rw [blockMarkedStateVerifier_acceptProb_eq_of_pos U x hn w]
  let n := x.length
  let W := 2 * n + 1
  let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
  let k : Fin W := ⟨2 * n, by omega⟩
  set s₀ := inputState W x
  have hφ_eq :
      (WithLp.toLp 2 fun z =>
        w.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos hn)) : Qubits n) = ψ := by
    ext z
    exact (hw z).symm
  rw [hφ_eq]
  have hs₀k : s₀ k = false := by
    have := readBit_inputState_of_le (m := W) (x := x) (c := 2 * n) (by omega)
    rwa [readBit_of_lt _ (by omega : 2 * n < W)] at this
  have hs₀_upd : Function.update s₀ k false = s₀ := Function.update_eq_self_iff.mpr hs₀k.symm
  have hk_disj : ∀ i : Fin n, e i ≠ k := fun i hi => by
    have := congrArg Fin.val hi; simp only [e, blockEmb_apply_val, k] at this; omega
  have hQ1 := eval_blockVerifier_ctrlQuery hψ hUn x rfl false ψ
  dsimp only at hQ1
  rw [show inputState W x = s₀ from rfl, hs₀_upd, ite_eq_right (by simp)] at hQ1
  have hQ2 := eval_blockVerifier_ctrlQuery hψ hUn x rfl true ψ
  dsimp only at hQ2
  rw [show inputState W x = s₀ from rfl, ite_eq_left ⟨rfl, hgx⟩, unitaryEquiv_reflectGate_self,
    map_neg] at hQ2
  have hstep_mid :
      (UnitaryOracleCircuit.toCircuit W U
        [ .gate (false, (true, 2 * n, [])),
          .query ⟨false, some (2 * n), List.range (2 * n)⟩,
          .gate (false, (true, 2 * n, [])) ]).eval (embedState e s₀ ψ) =
        embedState e (Function.update s₀ k true) ψ := by
    rw [eval_blockVerifier_mid, eval_hadamard_embedState e k hk_disj s₀ hs₀k ψ,
      map_add, map_smul, map_smul, hQ1, hQ2, smul_neg, ← sub_eq_add_neg]
    exact eval_hadamard_minus_embedState e k hk_disj s₀ hs₀k ψ
  have hfull :
      (UnitaryOracleCircuit.toCircuit W U (blockVerifierInstructions n)).eval
          (embedState e s₀ ψ) =
        (Circuit.ofCodes W (GateCode.swapWireCodes 0 (2 * n))).eval
          (embedState e (Function.update s₀ k true) ψ) := by
    unfold blockVerifierInstructions
    rw [UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
      UnitaryOracleCircuit.toCircuit_map_gateCode, hstep_mid]
  rw [hfull]
  set final := (Circuit.ofCodes W (GateCode.swapWireCodes 0 (2 * n))).eval
    (embedState e (Function.update s₀ k true) ψ)
  have hcl := GateCode.isClassical_swapWireCodes (width := W) (by omega : 0 ≠ 2 * n)
    (by omega : 0 < W) (by omega : 2 * n < W)
  have hnorm_final : ‖final‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, hψ]
  have hvanish : ∀ y ∈ (accepting W)ᶜ, final.ofLp y = 0 := by
    intro y hy
    rw [Finset.mem_compl, mem_accepting (by omega : 0 < W)] at hy
    have hy0 : y ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr hy
    rw [show final = ∑ z : Fin n → Bool, ψ.ofLp z •
        ket (GateCode.classicalRun (GateCode.swapWireCodes 0 (2 * n))
          (glue e z (Function.update s₀ k true))) by
      dsimp only [final, W]
      rw [embedState_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, Circuit.eval_ofCodes_ket hcl]]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    have hbit0 :
        GateCode.classicalRun (GateCode.swapWireCodes 0 (2 * n))
          (glue e z (Function.update s₀ k true)) ⟨0, by omega⟩ = true := by
      have hsw := GateCode.readBit_classicalRun_swapWireCodes (by omega : 0 ≠ 2 * n)
        (by omega : 0 < W) (by omega : 2 * n < W) (glue e z (Function.update s₀ k true))
      rw [readBit_of_lt _ (by omega : 0 < W), readBit_of_lt _ (by omega : 2 * n < W),
        glue_of_not _ _ _ hk_disj, Function.update_self] at hsw
      exact hsw
    have hne_y : y ≠ GateCode.classicalRun (GateCode.swapWireCodes 0 (2 * n))
        (glue e z (Function.update s₀ k true)) := fun heq => by rw [heq, hbit0] at hy0; cases hy0
    rw [ite_eq_right hne_y, mul_zero]
  have hcompl0 : measureProb final (accepting W)ᶜ = 0 := by
    unfold measureProb
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [hvanish y hy, norm_zero, zero_pow two_ne_zero]
  have htot := measureProb_compl final (accepting W)
  rw [hnorm_final, one_pow, hcompl0] at htot
  linarith

/-- Exact soundness `= 0` on the empty string `x = []` for any oracle `U` and any witness `w`. -/
private theorem blockMarkedStateVerifier_acceptProb_nil (U : UnitaryOracle)
    (w : Qubits (blockMarkedStateVerifier.description 0).witnessLength) :
    blockMarkedStateVerifier.acceptProb U [] w = 0 := by
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
    UniformUnitaryOracleVerifierFamily.initialState UniformUnitaryOracleVerifierFamily.witnessQubits
  change measureProb
    ((UnitaryOracleCircuit.toCircuit 1 U []).eval
      (embedState (blockEmb 0 (by omega : 0 + 0 ≤ 1)) (inputState 1 [])
        (WithLp.toLp 2 fun z => w.ofLp z)))
    (accepting 1) = 0
  simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil]
  unfold measureProb
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [mem_accepting Nat.one_pos] at hy
  have hnot : ¬AgreeOff (blockEmb 0 (by omega : 0 + 0 ≤ 1)) y (inputState 1 []) := by
    intro hagree
    have h0 := hagree ⟨0, Nat.one_pos⟩ (fun i => Fin.elim0 i)
    rw [hy] at h0
    simp [inputState] at h0
  rw [embedState_apply, ite_eq_right hnot, norm_zero, zero_pow two_ne_zero]

/-- Exact soundness `= 0` when `g x = false` (for any witness state `w`). -/
private theorem blockMarkedStateVerifier_acceptProb_no {n : ℕ} (hn : 1 ≤ n) {U : UnitaryOracle}
    {g : (Fin n → Bool) → Bool} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (hUn : U (2 * n) = blockReflectGate g ψ hψ)
    (x : List Bool) (hx : x.length = n)
    (hgx : g (fun i : Fin n => x[i.val]'(by omega)) = false)
    (w : Qubits (blockMarkedStateVerifier.description x.length).witnessLength) :
    blockMarkedStateVerifier.acceptProb U x w = 0 := by
  subst hx
  rw [blockMarkedStateVerifier_acceptProb_eq_of_pos U x hn w]
  let n := x.length
  let W := 2 * n + 1
  let e : Fin n ↪ Fin W := blockEmb n (by omega : n + n ≤ W)
  let k : Fin W := ⟨2 * n, by omega⟩
  set s₀ := inputState W x
  set φ : Qubits n :=
    WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos hn))
  have hs₀k : s₀ k = false := by
    have := readBit_inputState_of_le (m := W) (x := x) (c := 2 * n) (by omega)
    rwa [readBit_of_lt _ (by omega : 2 * n < W)] at this
  have hs₀_upd : Function.update s₀ k false = s₀ := Function.update_eq_self_iff.mpr hs₀k.symm
  have hk_disj : ∀ i : Fin n, e i ≠ k := fun i hi => by
    have := congrArg Fin.val hi; simp only [e, blockEmb_apply_val, k] at this; omega
  have hQ1 := eval_blockVerifier_ctrlQuery hψ hUn x rfl false φ
  dsimp only at hQ1
  rw [show inputState W x = s₀ from rfl, hs₀_upd, ite_eq_right (by simp)] at hQ1
  have hQ2 := eval_blockVerifier_ctrlQuery hψ hUn x rfl true φ
  dsimp only at hQ2
  rw [show inputState W x = s₀ from rfl, hgx, ite_eq_right (by simp)] at hQ2
  have hstep_mid :
      (UnitaryOracleCircuit.toCircuit W U
        [ .gate (false, (true, 2 * n, [])),
          .query ⟨false, some (2 * n), List.range (2 * n)⟩,
          .gate (false, (true, 2 * n, [])) ]).eval (embedState e s₀ φ) =
        embedState e s₀ φ := by
    rw [eval_blockVerifier_mid]
    have hq_fix :
        (UnitaryOracleCircuit.toCircuit W U
          [.query ⟨false, some (2 * n), List.range (2 * n)⟩]).eval
          ((Circuit.ofCodes W [(true, 2 * n, [])]).eval (embedState e s₀ φ)) =
        (Circuit.ofCodes W [(true, 2 * n, [])]).eval (embedState e s₀ φ) := by
      rw [eval_hadamard_embedState e k hk_disj s₀ hs₀k φ, map_add, map_smul, map_smul, hQ1, hQ2]
    rw [hq_fix]
    simpa [List.reverse_singleton] using
      Circuit.eval_ofCodes_reverse (m := W) (gs := [(true, 2 * n, [])])
        (fun _ hg => (List.mem_singleton.mp hg) ▸ ⟨by omega, rfl⟩) (embedState e s₀ φ)
  have hfull :
      (UnitaryOracleCircuit.toCircuit W U (blockVerifierInstructions n)).eval
          (embedState e s₀ φ) =
        (Circuit.ofCodes W (GateCode.swapWireCodes 0 (2 * n))).eval (embedState e s₀ φ) := by
    unfold blockVerifierInstructions
    rw [UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
      UnitaryOracleCircuit.toCircuit_map_gateCode, hstep_mid]
  rw [hfull]
  have hcl := GateCode.isClassical_swapWireCodes (width := W) (by omega : 0 ≠ 2 * n)
    (by omega : 0 < W) (by omega : 2 * n < W)
  unfold measureProb
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [mem_accepting (by omega : 0 < W)] at hy
  have hvanish :
      ((Circuit.ofCodes W (GateCode.swapWireCodes 0 (2 * n))).eval (embedState e s₀ φ)).ofLp y =
        0 := by
    rw [show (Circuit.ofCodes W (GateCode.swapWireCodes 0 (2 * n))).eval (embedState e s₀ φ) =
        ∑ z : Fin n → Bool, φ.ofLp z •
          ket (GateCode.classicalRun (GateCode.swapWireCodes 0 (2 * n)) (glue e z s₀)) by
      dsimp only [W]
      rw [embedState_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, Circuit.eval_ofCodes_ket hcl]]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    have hbit0 :
        GateCode.classicalRun (GateCode.swapWireCodes 0 (2 * n)) (glue e z s₀)
          ⟨0, by omega⟩ = false := by
      have hsw := GateCode.readBit_classicalRun_swapWireCodes (by omega : 0 ≠ 2 * n)
        (by omega : 0 < W) (by omega : 2 * n < W) (glue e z s₀)
      rw [readBit_of_lt _ (by omega : 0 < W), readBit_of_lt _ (by omega : 2 * n < W),
        glue_of_not _ _ _ hk_disj, hs₀k] at hsw
      exact hsw
    have hne_y : y ≠ GateCode.classicalRun (GateCode.swapWireCodes 0 (2 * n)) (glue e z s₀) :=
      fun heq => by rw [heq, hbit0] at hy; cases hy
    rw [ite_eq_right hne_y, mul_zero]
  rw [hvanish, norm_zero, zero_pow two_ne_zero]

end Cslib.Quantum

namespace Cslib.Complexity

open Finset Filter Quantum Turing.MultiTapeTM

/-! ### 1-Query `BQP^U/qpoly` and `QMA^U` upper bounds for `unitaryBlockMarkedLanguage U` -/

/-- **1-Query `BQP^U/qpoly` Upper Bound** [Aaronson and Kuperberg][AaronsonKuperberg2007]:
for every block-reflection oracle `U` (`IsBlockReflectionOracle U`),
`unitaryBlockMarkedLanguage U` lies in `BQPWithUnitaryOracleQPoly U encBits`, decided by
`blockMarkedStateVerifier` with exact completeness `1`, exact soundness `0`, and a single
length-dependent `n`-qubit quantum advice state `ψ n`. -/
theorem unitaryBlockMarkedLanguage_mem_BQPWithUnitaryOracleQPoly {U : UnitaryOracle}
    (hU : IsBlockReflectionOracle U) :
    unitaryBlockMarkedLanguage U ∈ BQPWithUnitaryOracleQPoly U encBits := by
  classical
  let adv : (n : ℕ) → Qubits (blockMarkedStateVerifier.description n).witnessLength := fun n =>
    if h : 1 ≤ n then
      let ψ := Classical.choose (Classical.choose_spec (hU.1 n h))
      WithLp.toLp 2 fun z =>
        ψ.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos h).symm)
    else
      ket (fun _ => false)
  have hadv_norm : ∀ n, ‖adv n‖ = 1 := by
    intro n
    dsimp only [adv]
    split_ifs with h
    · set ψ := Classical.choose (Classical.choose_spec (hU.1 n h))
      have hψ : ‖ψ‖ = 1 :=
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hU.1 n h)))
      have hsq :
          ‖(WithLp.toLp 2 fun z =>
              ψ.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos h).symm) :
              Qubits (blockMarkedStateVerifier.description n).witnessLength)‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv
          (Equiv.arrowCongr
            (Fin.castOrderIso (blockMarkedStateVerifier_witnessLength_pos h)).toEquiv
            (Equiv.refl Bool))
          (fun z => ‖ψ.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos h).symm)‖ ^ 2)
          (fun z => ‖ψ.ofLp z‖ ^ 2) (fun _ => rfl)
      nlinarith [norm_nonneg (WithLp.toLp 2 fun z =>
        ψ.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos h).symm) :
        Qubits (blockMarkedStateVerifier.description n).witnessLength), hψ]
    · exact norm_ket _
  refine ⟨blockMarkedStateVerifier, adv, hadv_norm, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hn : 1 ≤ x.length := hx.1
    set g := Classical.choose (hU.1 x.length hn)
    set ψ := Classical.choose (Classical.choose_spec (hU.1 x.length hn))
    have hψ : ‖ψ‖ = 1 :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hU.1 x.length hn)))
    have hUn : U (2 * x.length) = blockReflectGate g ψ hψ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hU.1 x.length hn)))
    have hgx : g (fun i : Fin x.length => x[i.val]) = true :=
      (mem_unitaryBlockMarkedLanguage_iff hn hψ hUn x rfl).mp hx
    change 2 / 3 ≤ blockMarkedStateVerifier.acceptProb U x (adv x.length)
    have hacc := blockMarkedStateVerifier_acceptProb_yes hn hψ hUn x rfl hgx (adv x.length)
      (fun z => by
        simp only [adv, dite_eq_left hn]
        exact congrArg ψ.ofLp (by funext i; simp))
    rw [hacc]
    norm_num
  · change blockMarkedStateVerifier.acceptProb U x (adv x.length) ≤ 1 / 3
    by_cases hx0 : x.length = 0
    · have hnil : x = [] := List.eq_nil_of_length_eq_zero hx0
      subst hnil
      rw [blockMarkedStateVerifier_acceptProb_nil]
      norm_num
    · have hn : 1 ≤ x.length := by omega
      obtain ⟨g, ψ, hψ, hUn⟩ := hU.1 x.length hn
      have hgx : g (fun i : Fin x.length => x[i.val]) = false := by
        by_contra hne
        have hgt : g (fun i : Fin x.length => x[i.val]) = true :=
          Bool.eq_true_of_not_eq_false hne
        exact hx ((mem_unitaryBlockMarkedLanguage_iff hn hψ hUn x rfl).mpr hgt)
      rw [blockMarkedStateVerifier_acceptProb_no hn hψ hUn x rfl hgx (adv x.length)]
      norm_num

/-- **1-Query `QMA^U` Upper Bound**: for every block-reflection oracle `U`,
`unitaryBlockMarkedLanguage U ∈ QMAWithUnitaryOracle U encBits`. -/
theorem unitaryBlockMarkedLanguage_mem_QMAWithUnitaryOracle {U : UnitaryOracle}
    (hU : IsBlockReflectionOracle U) :
    unitaryBlockMarkedLanguage U ∈ QMAWithUnitaryOracle U encBits := by
  refine ⟨blockMarkedStateVerifier, fun x => ⟨fun hx => ?_, fun hx w _ => ?_⟩⟩
  · have hn : 1 ≤ x.length := hx.1
    obtain ⟨g, φ, hφ, hUn⟩ := hU.1 x.length hn
    have hgx : g (fun i : Fin x.length => x[i.val]) = true :=
      (mem_unitaryBlockMarkedLanguage_iff hn hφ hUn x rfl).mp hx
    let w : Qubits (blockMarkedStateVerifier.description x.length).witnessLength :=
      WithLp.toLp 2 fun z =>
        φ.ofLp (z ∘ Fin.cast (blockMarkedStateVerifier_witnessLength_pos hn).symm)
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = ‖φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv
          (Equiv.arrowCongr
            (Fin.castOrderIso (blockMarkedStateVerifier_witnessLength_pos hn)).toEquiv
            (Equiv.refl Bool))
          (fun z => ‖w.ofLp z‖ ^ 2) (fun z => ‖φ.ofLp z‖ ^ 2) (fun _ => rfl)
      nlinarith [norm_nonneg w, hφ]
    refine ⟨w, hw_norm, ?_⟩
    change 2 / 3 ≤ blockMarkedStateVerifier.acceptProb U x w
    rw [blockMarkedStateVerifier_acceptProb_yes hn hφ hUn x rfl hgx w
      (fun z => congrArg φ.ofLp (by funext i; simp))]
    norm_num
  · change blockMarkedStateVerifier.acceptProb U x w ≤ 1 / 3
    by_cases hx0 : x.length = 0
    · have hnil : x = [] := List.eq_nil_of_length_eq_zero hx0
      subst hnil
      dsimp only [encBits] at w
      rw [blockMarkedStateVerifier_acceptProb_nil U w]
      norm_num
    · have hn : 1 ≤ x.length := by omega
      obtain ⟨g, φ, hφ, hUn⟩ := hU.1 x.length hn
      have hgx : g (fun i : Fin x.length => x[i.val]) = false := by
        by_contra hne
        exact hx ((mem_unitaryBlockMarkedLanguage_iff hn hφ hUn x rfl).mpr
          (Bool.eq_true_of_not_eq_false hne))
      rw [blockMarkedStateVerifier_acceptProb_no hn hφ hUn x rfl hgx w]
      norm_num

/-! ### Stage diagonalization defeating every `QCMA^U/poly` verifier -/

private theorem exists_blockStageLen (V : UniformUnitaryOracleVerifierFamily) (B : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ B < 2 * n ∧
      (V.description n).witnessLength + 1 ≤ 2 ^ n ∧
      1152 * (((V.description n).instructions.queryCountAt (2 * n) : ℝ) ^ 2) *
        (2 * ((V.description n).witnessLength : ℝ) + 2) < (2 : ℝ) ^ n := by
  obtain ⟨c, d, hpoly⟩ := V.exists_poly_bound
  let g : ℕ → ℕ := fun n =>
    (c * (n + 1) ^ d + 1) +
      1152 * (c * (n + 1) ^ d) ^ 2 * (2 * (c * (n + 1) ^ d) + 2)
  have hg : Cslib.PolynomiallyBounded g := by
    refine ⟨3 * d + 1, ?_⟩
    filter_upwards [eventually_ge_atTop (max 2 (2306 * (c + 1) ^ 3 * 2 ^ (3 * d + 1)))] with n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hnC : 2306 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) ≤ n := (le_max_right _ _).trans hn
    have hadd : n + 1 ≤ 2 * n := by omega
    have hpow : (n + 1) ^ d ≤ 2 ^ d * n ^ d := by
      calc (n + 1) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left hadd d
        _ = 2 ^ d * n ^ d := mul_pow 2 n d
    have h1 : c * (n + 1) ^ d ≤ (c + 1) * 2 ^ d * n ^ d := by
      calc c * (n + 1) ^ d ≤ (c + 1) * (2 ^ d * n ^ d) :=
            Nat.mul_le_mul (Nat.le_succ c) hpow
        _ = (c + 1) * 2 ^ d * n ^ d := (mul_assoc _ _ _).symm
    have hpos : 1 ≤ (c + 1) * 2 ^ d * n ^ d :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c) (Nat.two_pow_pos d)) (Nat.pow_pos (by omega))
    have h2 : c * (n + 1) ^ d + 1 ≤ (c + 1) * 2 ^ (d + 1) * n ^ d := by
      calc c * (n + 1) ^ d + 1
          ≤ (c + 1) * 2 ^ d * n ^ d + (c + 1) * 2 ^ d * n ^ d := Nat.add_le_add h1 hpos
        _ = (c + 1) * 2 ^ (d + 1) * n ^ d := by ring
    have h2a : c * (n + 1) ^ d + 1 ≤ (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d) := by
      have hge1 : 1 ≤ (c + 1) ^ 2 * 2 ^ (2 * d) * n ^ (2 * d) :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos c)) (Nat.two_pow_pos _))
          (Nat.pow_pos (by omega))
      calc c * (n + 1) ^ d + 1
          ≤ (c + 1) * 2 ^ (d + 1) * n ^ d * 1 := by omega
        _ ≤ (c + 1) * 2 ^ (d + 1) * n ^ d * ((c + 1) ^ 2 * 2 ^ (2 * d) * n ^ (2 * d)) :=
            Nat.mul_le_mul_left _ hge1
        _ = (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d) := by ring
    have h2b : 2 * (c * (n + 1) ^ d) + 2 ≤ 2 * ((c + 1) * 2 ^ (d + 1) * n ^ d) := by omega
    have hmul :
        g n ≤ 2306 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d) := by
      dsimp only [g]
      have hterm2 :
          1152 * (c * (n + 1) ^ d) ^ 2 * (2 * (c * (n + 1) ^ d) + 2) ≤
            2304 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d) := by
        calc
          1152 * (c * (n + 1) ^ d) ^ 2 * (2 * (c * (n + 1) ^ d) + 2)
            ≤ 1152 * ((c + 1) * 2 ^ d * n ^ d) ^ 2 * (2 * ((c + 1) * 2 ^ (d + 1) * n ^ d)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 1152 (Nat.pow_le_pow_left h1 2)) h2b
          _ = 2304 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d) := by ring
      calc (c * (n + 1) ^ d + 1) + 1152 * (c * (n + 1) ^ d) ^ 2 * (2 * (c * (n + 1) ^ d) + 2)
          ≤ (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d) +
              2304 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d) := Nat.add_le_add h2a hterm2
        _ = 2305 * ((c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d)) := by ring
        _ ≤ 2306 * ((c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2306 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d) := by ring
    exact hmul.trans (by
      calc 2306 * (c + 1) ^ 3 * 2 ^ (3 * d + 1) * n ^ (3 * d)
          ≤ n * n ^ (3 * d) := Nat.mul_le_mul_right _ hnC
        _ = n ^ (3 * d + 1) := by rw [pow_succ, mul_comm])
  have hev := hg.eventually_lt_two_pow
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max (B + 1) N, by omega, by omega, ?_, ?_⟩
  · set n := max (B + 1) N
    have hlt_nat : g n < 2 ^ n := hN n (le_max_right _ _)
    have hbound := hpoly n
    have hm : (V.description n).witnessLength ≤ c * (n + 1) ^ d := by omega
    dsimp only [g] at hlt_nat
    omega
  · set n := max (B + 1) N
    have hlt_nat : g n < 2 ^ n := hN n (le_max_right _ _)
    have hbound := hpoly n
    have hT : (V.description n).instructions.queryCountAt (2 * n) ≤ c * (n + 1) ^ d :=
      (UnitaryOracleCircuit.queryCountAt_le_length (2 * n) _).trans (by omega)
    have hm : (V.description n).witnessLength ≤ c * (n + 1) ^ d := by omega
    have hnat :
        1152 * (V.description n).instructions.queryCountAt (2 * n) ^ 2 *
          (2 * (V.description n).witnessLength + 2) < 2 ^ n := by
      have hle :
          1152 * (V.description n).instructions.queryCountAt (2 * n) ^ 2 *
            (2 * (V.description n).witnessLength + 2) ≤
          1152 * (c * (n + 1) ^ d) ^ 2 * (2 * (c * (n + 1) ^ d) + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 1152 (Nat.pow_le_pow_left hT 2)) (by omega)
      dsimp only [g] at hlt_nat
      omega
    exact_mod_cast hnat

private theorem sum_range_two_pow_lt (m : ℕ) :
    ∑ a ∈ Finset.range m, 2 ^ a < 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private structure BlockDiagState where
  oracle : UnitaryOracle
  bound : ℕ
  isBlockRefl : IsBlockReflectionOracle oracle
  trivAbove : ∀ r, bound < r → oracle r = 1

private theorem acceptProb_concatBits_cast (V : UniformUnitaryOracleVerifierFamily)
    (O : UnitaryOracle) {n a : ℕ} (ha : a ≤ (V.description n).witnessLength)
    (s : Fin a → Bool) {x : List Bool} (hx : x.length = n)
    (y : Fin ((V.description x.length).witnessLength - a) → Bool) :
    let y' : Fin ((V.description n).witnessLength - a) → Bool := y ∘ Fin.cast (by rw [hx])
    V.acceptProb O x (ket (concatBits (hx.symm ▸ ha) s y)) =
      measureProb
        ((UnitaryOracleCircuit.toCircuit (V.description n).width O
            (V.description n).instructions).eval
          (embedState (V.witnessQubits n) (inputState (V.description n).width x)
            (ket (concatBits ha s y'))))
        (accepting (V.description n).width) := by
  intro y'
  have haux :
      ∀ (m : ℕ) (hm : m = n) (z : Fin (V.description m).witnessLength → Bool)
        (z' : Fin (V.description n).witnessLength → Bool)
        (hz : ∀ j : Fin (V.description m).witnessLength, z j = z' (Fin.cast (by rw [hm]) j)),
        measureProb
          ((UnitaryOracleCircuit.toCircuit (V.description m).width O
              (V.description m).instructions).eval
            (embedState (V.witnessQubits m) (inputState (V.description m).width x) (ket z)))
          (accepting (V.description m).width) =
        measureProb
          ((UnitaryOracleCircuit.toCircuit (V.description n).width O
              (V.description n).instructions).eval
            (embedState (V.witnessQubits n) (inputState (V.description n).width x) (ket z')))
          (accepting (V.description n).width) := by
    intro m hm z z' hz
    subst hm
    have hzeq : z = z' := funext fun j => by simpa using hz j
    rw [hzeq]
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
    UniformUnitaryOracleVerifierFamily.initialState
  refine haux x.length hx (concatBits (hx.symm ▸ ha) s y) (concatBits ha s y') fun j => ?_
  by_cases hj : j.val < a
  · have h1 : concatBits (hx.symm ▸ ha) s y j = s ⟨j.val, hj⟩ := by
      have hcast : Fin.cast (Nat.add_sub_of_le (hx.symm ▸ ha)).symm j =
          Fin.castAdd _ ⟨j.val, hj⟩ := Fin.ext rfl
      simp only [concatBits, Function.comp_apply, hcast, Fin.append_left]
    have h2 : concatBits ha s y' (Fin.cast (by rw [hx]) j) = s ⟨j.val, hj⟩ := by
      have hcast : Fin.cast (Nat.add_sub_of_le ha).symm (Fin.cast (by rw [hx]) j) =
          Fin.castAdd _ ⟨j.val, hj⟩ := Fin.ext rfl
      simp only [concatBits, Function.comp_apply, hcast, Fin.append_left]
    exact h1.trans h2.symm
  · have hjlt : j.val < (V.description n).witnessLength :=
      lt_of_lt_of_eq j.isLt (congrArg (fun m => (V.description m).witnessLength) hx)
    have h1 : concatBits (hx.symm ▸ ha) s y j = y ⟨j.val - a, by omega⟩ := by
      have hcast : Fin.cast (Nat.add_sub_of_le (hx.symm ▸ ha)).symm j =
          Fin.natAdd a ⟨j.val - a, by omega⟩ :=
        Fin.ext (by dsimp only [Fin.cast, Fin.natAdd]; omega)
      simp only [concatBits, Function.comp_apply, hcast, Fin.append_right]
    have h2 : concatBits ha s y' (Fin.cast (by rw [hx]) j) = y ⟨j.val - a, by omega⟩ := by
      have hcast : Fin.cast (Nat.add_sub_of_le ha).symm (Fin.cast (by rw [hx]) j) =
          Fin.natAdd a ⟨j.val - a, by omega⟩ :=
        Fin.ext (by dsimp only [Fin.cast, Fin.natAdd]; omega)
      simp only [concatBits, Function.comp_apply, hcast, Fin.append_right, y',
        Function.comp_apply, Fin.cast_mk]
    exact h1.trans h2.symm

/-- At stage `(V, st)`, construct a predicate `g` and phase function `f` such that planting
`blockReflectGate g (phaseState f)` at arity `2 * n` defeats every classical advice length
`a ≤ W_n` and every classical advice string `s : Fin a → Bool` simultaneously. -/
private theorem exists_blockDiagOracle (V : UniformUnitaryOracleVerifierFamily)
    (st : BlockDiagState) :
    let n := Classical.choose (exists_blockStageLen V st.bound)
    ∃ (g : (Fin n → Bool) → Bool) (f : (Fin n → Bool) → Bool),
      let U' := plantBlockReflection st.oracle n g (phaseState f) (norm_phaseState f)
      ∀ (a : ℕ) (ha : a ≤ (V.description n).witnessLength) (s : Fin a → Bool),
        ∃ x : List Bool, ∃ hx : x.length = n,
          (g (fun i : Fin n => x[i.val]'(by omega)) = false ∧
            ∃ y : Fin ((V.description x.length).witnessLength - a) → Bool,
              (1 / 3 : ℝ) <
                V.acceptProb U' x (ket (concatBits (hx.symm ▸ ha) s y))) ∨
          (g (fun i : Fin n => x[i.val]'(by omega)) = true ∧
            ∀ y : Fin ((V.description x.length).witnessLength - a) → Bool,
              V.acceptProb U' x (ket (concatBits (hx.symm ▸ ha) s y)) < 2 / 3) := by
  classical
  intro n
  obtain ⟨hn1, hB, hWle, hparam⟩ := Classical.choose_spec (exists_blockStageLen V st.bound)
  set Wn : ℕ := (V.description n).witnessLength
  have hcard_n : Fintype.card (Fin n → Bool) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let inp : Fin (Wn + 1) ↪ (Fin n → Bool) :=
    (Fin.castLEEmb hWle).trans
      ((Fintype.equivFin (Fin n → Bool)).trans (Fin.castOrderIso hcard_n).toEquiv).symm.toEmbedding
  let baseProb (i : Fin (Wn + 1)) (z : Fin Wn → Bool) : ℝ :=
    measureProb
      ((UnitaryOracleCircuit.toCircuit (V.description n).width st.oracle
          (V.description n).instructions).eval
        (embedState (V.witnessQubits n) (inputState (V.description n).width (List.ofFn (inp i)))
          (ket z)))
      (accepting (V.description n).width)
  let hpred (p : Σ a : Fin (Wn + 1), (Fin a.val → Bool)) (i : Fin (Wn + 1)) : Bool :=
    decide (∃ y : Fin (Wn - p.1.val) → Bool,
      (1 / 2 : ℝ) ≤ baseProb i (concatBits (Nat.le_of_lt_succ p.1.isLt) p.2 y))
  have hcard_img :
      (Finset.univ.image hpred).card < (Finset.univ : Finset (Fin (Wn + 1) → Bool)).card := by
    refine Finset.card_image_le.trans_lt ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_sigma, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have hsum : ∑ a : Fin (Wn + 1), Fintype.card (Fin a.val → Bool) =
        ∑ a ∈ Finset.range (Wn + 1), 2 ^ a := by
      simp_rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Fin.sum_univ_eq_sum_range (fun a => 2 ^ a) (Wn + 1)
    rw [hsum]
    exact sum_range_two_pow_lt (Wn + 1)
  obtain ⟨g₀, _, hg₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_img
  let g : (Fin n → Bool) → Bool := Function.extend inp g₀ fun _ => false
  have hg_inp (i : Fin (Wn + 1)) : g (inp i) = g₀ i := inp.injective.extend_apply g₀ _ i
  have hcard_idx : Fintype.card (Fin (Wn + 1) × (Fin Wn → Bool)) ≤ 2 ^ (2 * Wn + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc (Wn + 1) * 2 ^ Wn
        ≤ 2 ^ Wn * 2 ^ Wn := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = 2 ^ (2 * Wn) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (2 * Wn + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let init : (Fin (Wn + 1) × (Fin Wn → Bool)) → Qubits (V.description n).width := fun p =>
    embedState (V.witnessQubits n) (inputState (V.description n).width (List.ofFn (inp p.1)))
      (ket p.2)
  have hparam' :
      32 * ((V.description n).instructions.queryCountAt (2 * n) : ℝ) ^ 2 *
        ((2 * Wn + 1 : ℕ) + 1 : ℝ) < (1 / 6 : ℝ) ^ 2 * (2 : ℝ) ^ n := by
    cast_linarith
  obtain ⟨f, hf⟩ := exists_phaseState_forall_blockReflection_acceptProb_close
    (st.trivAbove (2 * n) hB) (V.description n).instructions (V.wellFormed n).instructions
    g hcard_idx init (fun _ => by rw [LinearIsometry.norm_map, norm_ket])
    (by norm_num : (0 : ℝ) < 1 / 6) hparam'
  refine ⟨g, f, fun a ha s => ?_⟩
  set U' := plantBlockReflection st.oracle n g (phaseState f) (norm_phaseState f)
  have hne_pred : hpred ⟨⟨a, Nat.lt_succ_of_le ha⟩, s⟩ ≠ g₀ := fun heq =>
    hg₀ (Finset.mem_image.mpr ⟨⟨⟨a, Nat.lt_succ_of_le ha⟩, s⟩, Finset.mem_univ _, heq⟩)
  have ⟨i, hi⟩ : ∃ i : Fin (Wn + 1), hpred ⟨⟨a, Nat.lt_succ_of_le ha⟩, s⟩ i ≠ g₀ i := by
    by_contra hall
    push Not at hall
    exact hne_pred (funext hall)
  set x : List Bool := List.ofFn (inp i)
  have hx : x.length = n := List.length_ofFn
  refine ⟨x, hx, ?_⟩
  rw [show (fun j : Fin n => x[j.val]'(by omega)) = inp i from funext fun j => by
    simp only [x, List.getElem_ofFn], hg_inp i]
  cases hg0i : g₀ i
  · left
    refine ⟨rfl, ?_⟩
    rw [hg0i] at hi
    have hpt := Bool.eq_true_of_not_eq_false hi
    simp only [hpred, decide_eq_true_eq] at hpt
    obtain ⟨y', hy'⟩ := hpt
    let y : Fin ((V.description x.length).witnessLength - a) → Bool := y' ∘ Fin.cast (by rw [hx])
    refine ⟨y, ?_⟩
    have htr := acceptProb_concatBits_cast V U' ha s hx y
    rw [show y ∘ Fin.cast (by rw [hx]) = y' from funext fun j => by
      simp only [y, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq]] at htr
    rw [htr]
    have hclose := (abs_lt.mp (hf (i, concatBits ha s y'))).1
    dsimp only [init, baseProb] at hclose hy'
    linarith
  · right
    refine ⟨rfl, fun y => ?_⟩
    rw [hg0i] at hi
    have hpf := Bool.eq_false_iff.mpr hi
    simp only [hpred, decide_eq_false_iff_not, not_exists, not_le] at hpf
    rw [acceptProb_concatBits_cast V U' ha s hx y]
    have hbase := hpf (y ∘ Fin.cast (by rw [hx]))
    have hclose := (abs_lt.mp (hf (i, concatBits ha s (y ∘ Fin.cast (by rw [hx]))))).2
    dsimp only [init, baseProb] at hclose hbase
    linarith

private noncomputable def blockDiagStep (V : UniformUnitaryOracleVerifierFamily)
    (st : BlockDiagState) : ℕ × BlockDiagState :=
  open Classical in
  let n : ℕ := Classical.choose (exists_blockStageLen V st.bound)
  let hspec := Classical.choose_spec (exists_blockStageLen V st.bound)
  let g := Classical.choose (exists_blockDiagOracle V st)
  let f := Classical.choose (Classical.choose_spec (exists_blockDiagOracle V st))
  let U' := plantBlockReflection st.oracle n g (phaseState f) (norm_phaseState f)
  let nextBound : ℕ := max (2 * n) ((V.description n).instructions.maxQueryArity)
  (n,
    { oracle := U'
      bound := nextBound
      isBlockRefl :=
        ⟨fun m hm => by
            by_cases hmn : m = n
            · subst hmn
              exact ⟨g, phaseState f, norm_phaseState f, plantBlockReflection_self ..⟩
            · have hne : 2 * m ≠ 2 * n := by omega
              rw [show U' (2 * m) = st.oracle (2 * m) from
                plantBlockReflection_ne st.oracle g _ _ hne]
              exact st.isBlockRefl.1 m hm,
          fun r hr => by
            have hne : r ≠ 2 * n := by
              rcases hr with rfl | hodd
              · have := hspec.1; omega
              · omega
            rw [show U' r = st.oracle r from plantBlockReflection_ne st.oracle g _ _ hne]
            exact st.isBlockRefl.2 r hr⟩
      trivAbove := fun r hr => by
        have hne : r ≠ 2 * n := by
          have := (le_max_left (2 * n) ((V.description n).instructions.maxQueryArity)).trans_lt hr
          omega
        rw [show U' r = st.oracle r from plantBlockReflection_ne st.oracle g _ _ hne]
        exact st.trivAbove r (lt_of_lt_of_le hspec.2.1 ((le_max_left (2 * n) _).trans hr.le)) })

private noncomputable def blockDiagSeq (enum : ℕ → UniformUnitaryOracleVerifierFamily) :
    ℕ → BlockDiagState
  | 0 =>
    { oracle := fun _ => 1
      bound := 0
      isBlockRefl :=
        ⟨fun _n _ =>
            ⟨fun _ => false, ket (fun _ => false), norm_ket _,
              (blockReflectGate_const_false (ket fun _ => false) (norm_ket _)).symm⟩,
          fun _ _ => rfl⟩
      trivAbove := fun _ _ => rfl }
  | k + 1 => (blockDiagStep (enum k) (blockDiagSeq enum k)).2

private noncomputable def blockDiagStageLen (enum : ℕ → UniformUnitaryOracleVerifierFamily)
    (k : ℕ) : ℕ :=
  (blockDiagStep (enum k) (blockDiagSeq enum k)).1

private theorem blockDiagStep_spec (V : UniformUnitaryOracleVerifierFamily) (st : BlockDiagState) :
    let res := blockDiagStep V st
    let n := res.1
    let st' := res.2
    1 ≤ n ∧
    st.bound < 2 * n ∧
    2 * n ≤ st'.bound ∧
    (V.description n).instructions.maxQueryArity ≤ st'.bound ∧
    (∀ r ≤ st.bound, st'.oracle r = st.oracle r) ∧
    ∃ (g : (Fin n → Bool) → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
      st'.oracle (2 * n) = blockReflectGate g ψ hψ ∧
      ∀ (a : ℕ) (ha : a ≤ (V.description n).witnessLength) (s : Fin a → Bool),
        ∃ x : List Bool, ∃ hx : x.length = n,
          (g (fun i : Fin n => x[i.val]'(by omega)) = false ∧
            ∃ y : Fin ((V.description x.length).witnessLength - a) → Bool,
              (1 / 3 : ℝ) <
                V.acceptProb st'.oracle x (ket (concatBits (hx.symm ▸ ha) s y))) ∨
          (g (fun i : Fin n => x[i.val]'(by omega)) = true ∧
            ∀ y : Fin ((V.description x.length).witnessLength - a) → Bool,
              V.acceptProb st'.oracle x (ket (concatBits (hx.symm ▸ ha) s y)) < 2 / 3) := by
  classical
  unfold blockDiagStep
  dsimp only
  set n : ℕ := Classical.choose (exists_blockStageLen V st.bound)
  obtain ⟨hn1, hB, _, _⟩ := Classical.choose_spec (exists_blockStageLen V st.bound)
  set g := Classical.choose (exists_blockDiagOracle V st)
  set f := Classical.choose (Classical.choose_spec (exists_blockDiagOracle V st))
  have hdefeat := Classical.choose_spec (Classical.choose_spec (exists_blockDiagOracle V st))
  refine ⟨hn1, hB, le_max_left (2 * n) _, le_max_right (2 * n) _, ?_,
    g, phaseState f, norm_phaseState f, plantBlockReflection_self .., hdefeat⟩
  intro r hr
  exact plantBlockReflection_ne st.oracle g _ _ (by omega)

private theorem blockDiagSeq_bound_strictMono (enum : ℕ → UniformUnitaryOracleVerifierFamily) :
    StrictMono (fun k => (blockDiagSeq enum k).bound) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hsp := blockDiagStep_spec (enum k) (blockDiagSeq enum k)
  exact lt_of_lt_of_le hsp.2.1 hsp.2.2.1

private theorem le_blockDiagSeq_bound (enum : ℕ → UniformUnitaryOracleVerifierFamily) (k : ℕ) :
    k ≤ (blockDiagSeq enum k).bound := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (blockDiagSeq enum k).bound < (blockDiagSeq enum (k + 1)).bound :=
      blockDiagSeq_bound_strictMono enum (Nat.lt_succ_self k)
    omega

private theorem blockDiagSeq_oracle_stable (enum : ℕ → UniformUnitaryOracleVerifierFamily)
    {k j r : ℕ} (hkj : k ≤ j) (hr : r ≤ (blockDiagSeq enum k).bound) :
    (blockDiagSeq enum j).oracle r = (blockDiagSeq enum k).oracle r := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hbound_le : (blockDiagSeq enum k).bound ≤ (blockDiagSeq enum m).bound :=
      (blockDiagSeq_bound_strictMono enum).monotone hkm
    have hstep :=
      (blockDiagStep_spec (enum m) (blockDiagSeq enum m)).2.2.2.2.1 r (hr.trans hbound_le)
    exact hstep.trans ih

/-! ### Headline separation theorems -/

/-- **Aaronson–Kuperberg Block-Reflection Oracle Separation**
[Aaronson and Kuperberg][AaronsonKuperberg2007]: there exists a single block-reflection unitary
oracle `U` whose canonical language `unitaryBlockMarkedLanguage U` lies simultaneously in
`BQP^U/qpoly` and `QMA^U`, yet outside `QCMA^U/poly`. -/
theorem exists_blockReflectionOracle_advice_and_proof_separation :
    ∃ U : UnitaryOracle,
      IsBlockReflectionOracle U ∧
      unitaryBlockMarkedLanguage U ∈ BQPWithUnitaryOracleQPoly U encBits ∧
      unitaryBlockMarkedLanguage U ∈ QMAWithUnitaryOracle U encBits ∧
      unitaryBlockMarkedLanguage U ∉ QCMAWithUnitaryOraclePoly U encBits := by
  have : Nonempty UniformUnitaryOracleVerifierFamily := ⟨blockMarkedStateVerifier⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat UniformUnitaryOracleVerifierFamily
  let U : UnitaryOracle := fun r => (blockDiagSeq enum (r + 1)).oracle r
  have hU_eq (k r : ℕ) (hr : r ≤ (blockDiagSeq enum k).bound) :
      U r = (blockDiagSeq enum k).oracle r := by
    by_cases hk : k ≤ r + 1
    · exact blockDiagSeq_oracle_stable enum hk hr
    · have hrk : r + 1 ≤ k := by omega
      have hrb : r ≤ (blockDiagSeq enum (r + 1)).bound := by
        have := le_blockDiagSeq_bound enum (r + 1); omega
      exact (blockDiagSeq_oracle_stable enum hrk hrb).symm
  have hU_refl : IsBlockReflectionOracle U :=
    ⟨fun n hn => (blockDiagSeq enum (2 * n + 1)).isBlockRefl.1 n hn,
      fun r hr => (blockDiagSeq enum (r + 1)).isBlockRefl.2 r hr⟩
  refine ⟨U, hU_refl,
    unitaryBlockMarkedLanguage_mem_BQPWithUnitaryOracleQPoly hU_refl,
    unitaryBlockMarkedLanguage_mem_QMAWithUnitaryOracle hU_refl, ?_⟩
  rintro ⟨V, advLen, hlen, adv, hV⟩
  obtain ⟨k, rfl⟩ := henum V
  have hsp := blockDiagStep_spec (enum k) (blockDiagSeq enum k)
  set n := blockDiagStageLen enum k
  have hn1 : 1 ≤ n := hsp.1
  have h2n_le : 2 * n ≤ (blockDiagSeq enum (k + 1)).bound := hsp.2.2.1
  have hmax_le :
      ((enum k).description n).instructions.maxQueryArity ≤ (blockDiagSeq enum (k + 1)).bound :=
    hsp.2.2.2.1
  obtain ⟨g, ψ, hψ, hU2n_st, hdefeat⟩ := hsp.2.2.2.2.2
  have hU2n : U (2 * n) = blockReflectGate g ψ hψ :=
    (hU_eq (k + 1) (2 * n) h2n_le).trans hU2n_st
  obtain ⟨x, hx, hcase⟩ := hdefeat (advLen n) (hlen n) (adv n)
  have hacc_eq (z : Fin ((enum k).description x.length).witnessLength → Bool) :
      (enum k).acceptProb U x (ket z) =
        (enum k).acceptProb (blockDiagSeq enum (k + 1)).oracle x (ket z) := by
    refine (enum k).acceptProb_congr_of_oracle_eq x (ket z) fun r hr => ?_
    rw [hx] at hr
    exact hU_eq (k + 1) r (hr.trans hmax_le)
  have hsub_eq :
      ((enum k).description x.length).witnessLength - advLen n =
        ((enum k).description x.length).witnessLength - advLen x.length :=
    congrArg (fun m => ((enum k).description x.length).witnessLength - advLen m) hx.symm
  have hadv_eq :
      ∀ (y : Fin (((enum k).description x.length).witnessLength - advLen x.length) → Bool),
        concatBits (hlen x.length) (adv x.length) y =
          concatBits (hx.symm ▸ hlen n) (adv n) (y ∘ Fin.cast hsub_eq) := by
    intro y
    have haux :
        ∀ (m : ℕ) (hm : m = n)
          (y' : Fin (((enum k).description m).witnessLength - advLen m) → Bool),
          concatBits (hlen m) (adv m) y' =
            concatBits (hm.symm ▸ hlen n) (adv n)
              (y' ∘ Fin.cast (congrArg (fun l => ((enum k).description m).witnessLength - advLen l)
                hm.symm)) := by
      intro m hm y'
      subst hm
      rfl
    exact haux x.length hx y
  rcases hcase with ⟨hgf, ⟨y, hy⟩⟩ | ⟨hgt, hall⟩
  · have hnotmem : x ∉ unitaryBlockMarkedLanguage U := by
      intro hmem
      have htrue := (mem_unitaryBlockMarkedLanguage_iff hn1 hψ hU2n x hx).mp hmem
      exact Bool.false_ne_true (hgf.symm.trans htrue)
    let y₀ : Fin (((enum k).description x.length).witnessLength - advLen x.length) → Bool :=
      y ∘ Fin.cast hsub_eq.symm
    have hsound := (hV x).2 hnotmem y₀
    change (enum k).acceptProb U x (ket (concatBits (hlen x.length) (adv x.length) y₀)) ≤ 1 / 3
      at hsound
    rw [hacc_eq, hadv_eq y₀] at hsound
    have hy0_eq : y₀ ∘ Fin.cast hsub_eq = y := by
      funext j; simp only [y₀, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
    rw [hy0_eq] at hsound
    exact (not_le_of_gt hy) hsound
  · have hmem : x ∈ unitaryBlockMarkedLanguage U :=
      (mem_unitaryBlockMarkedLanguage_iff hn1 hψ hU2n x hx).mpr hgt
    obtain ⟨y₀, hy₀⟩ := (hV x).1 hmem
    change 2 / 3 ≤ (enum k).acceptProb U x (ket (concatBits (hlen x.length) (adv x.length) y₀))
      at hy₀
    rw [hacc_eq, hadv_eq y₀] at hy₀
    exact (not_le_of_gt (hall (y₀ ∘ Fin.cast hsub_eq))) hy₀

/-- **Aaronson–Kuperberg Quantum Advice Separation (`BQP^U/poly ⊂ BQP^U/qpoly`)**
[Aaronson and Kuperberg][AaronsonKuperberg2007]: there exists a unitary oracle `U` relative to
which `BQPWithUnitaryOraclePoly U encBits` is strictly contained in
`BQPWithUnitaryOracleQPoly U encBits`. -/
theorem exists_BQPWithUnitaryOraclePoly_ssubset_QPoly :
    ∃ U : UnitaryOracle,
      BQPWithUnitaryOraclePoly U encBits ⊂ BQPWithUnitaryOracleQPoly U encBits := by
  obtain ⟨U, _, hQPoly, _, hnotQCMA⟩ := exists_blockReflectionOracle_advice_and_proof_separation
  refine ⟨U, BQPWithUnitaryOraclePoly_subset_QPoly U encBits, fun hsub => ?_⟩
  exact hnotQCMA (BQPWithUnitaryOraclePoly_subset_QCMAWithUnitaryOraclePoly U encBits (hsub hQPoly))

/-- **Simultaneous Aaronson–Kuperberg Advice and Proof Separations**
[Aaronson and Kuperberg][AaronsonKuperberg2007]: there exists a single unitary oracle `U`
witnessing simultaneously `BQP^U/poly ⊂ BQP^U/qpoly`, `QCMA^U ⊂ QMA^U`, and
`¬ (BQP^U/qpoly ⊆ QCMA^U/poly)`. -/
theorem exists_simultaneous_advice_and_proof_separations :
    ∃ U : UnitaryOracle,
      BQPWithUnitaryOraclePoly U encBits ⊂ BQPWithUnitaryOracleQPoly U encBits ∧
      QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits ∧
      ¬ (BQPWithUnitaryOracleQPoly U encBits ⊆ QCMAWithUnitaryOraclePoly U encBits) := by
  obtain ⟨U, _, hQPoly, hQMA, hnotQCMA⟩ := exists_blockReflectionOracle_advice_and_proof_separation
  refine ⟨U, ?_, ?_, fun hsub => hnotQCMA (hsub hQPoly)⟩
  · exact ⟨BQPWithUnitaryOraclePoly_subset_QPoly U encBits, fun hsub =>
      hnotQCMA (BQPWithUnitaryOraclePoly_subset_QCMAWithUnitaryOraclePoly U encBits (hsub hQPoly))⟩
  · exact ⟨QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle U encBits, fun hsub =>
      hnotQCMA (QCMAWithUnitaryOracle_subset_Poly U encBits (hsub hQMA))⟩

end Cslib.Complexity
