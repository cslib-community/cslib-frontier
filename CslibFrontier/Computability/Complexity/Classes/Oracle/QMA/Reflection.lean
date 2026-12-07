/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Algebra.Order.Chebyshev

/-!
# Householder Reflections, Phase States, and the Unitary BBBV Hybrid Inequality

For a unit state `ψ : Qubits n`, the Householder reflection `R_ψ = I - 2 |ψ⟩⟨ψ|`
(`Cslib.Quantum.reflectGate`) is Hermitian, involutive, unitary, and distinct from the identity
(`R_ψ |ψ⟩ = -|ψ⟩` and `R_ψ |φ⟩ = |φ⟩` whenever `⟨ψ, φ⟩ = 0`).

Specializing to the `2 ^ (2 ^ n)` uniform Boolean phase states
`|ψ_f⟩ = 2^{-n/2} ∑_x (-1)^{f(x)} |x⟩` (`Cslib.Quantum.phaseState`) gives a doubly exponential
family of reflection oracles `plantReflection V n (phaseState f) (norm_phaseState f)` matching the
marked-state oracle problem of [Aaronson and Kuperberg][AaronsonKuperberg2007], Section 3.

Because `R_ψ⁻¹ = R_ψ` and `‖(Λ(R_ψ) - Λ(I)) φ‖ ≤ ‖(R_ψ - I) φ‖`, replacing `V n = 1` by
`R_ψ` at arity `n` perturbs any well-formed unitary-oracle query (uncontrolled or controlled,
forward or inverse) on `m` qubits by at most `2 √(queryWeight A ψ φ)`, where
`queryWeight A ψ φ = ∑_r |⟨ψ, registerSlice A φ r⟩|²` sums the squared overlaps over all
workspace slices `r`. Telescoping along the `V`-trajectory via the hybrid argument of
[Bennett, Bernstein, Brassard and Vazirani][BBBV1997], Theorem 3.3, and applying Cauchy–Schwarz
yields the acceptance-probability perturbation bound
`(p_{U} - p_{V})² ≤ 4 T ∑_{t : Fin T} queryWeight (A t) ψ (φ t)`
(`Cslib.Quantum.exists_querySteps_sq_acceptProb_plantReflection_sub_le`).

## Main definitions

* `Cslib.Quantum.reflectGate`: Householder reflection unitary `I - 2 |ψ⟩⟨ψ|`.
* `Cslib.Quantum.phaseState`: uniform Boolean phase state `2^{-n/2} ∑_x (-1)^{f(x)} |x⟩`.
* `Cslib.Quantum.plantReflection`: replace arity `n` of a unitary oracle by `reflectGate ψ hψ`.
* `Cslib.Quantum.IsReflectionOracle`: every arity is either `1` or a rank-1 Householder
  reflection.
* `Cslib.Quantum.unitaryMarkedLanguage`: unary language `{1^n | n ≥ 1 ∧ U n ≠ 1}`.
* `Cslib.Quantum.registerSlice`, `Cslib.Quantum.queryWeight`: workspace-slice decomposition and
  total squared overlap on a placed query register.

## Main results

* `Cslib.Quantum.unitaryEquiv_reflectGate`: `R_ψ φ = φ - (2 ⟨ψ, φ⟩) • ψ`.
* `Cslib.Quantum.reflectGate_inv`, `Cslib.Quantum.reflectGate_ne_one`: involution and
  nontriviality of `R_ψ`.
* `Cslib.Quantum.norm_phaseState`: every phase state is a unit vector.
* `Cslib.Quantum.sum_norm_sq_registerSlice`: `∑_r ‖registerSlice A φ r‖² = ‖φ‖²`.
* `Cslib.Quantum.exists_querySteps_sq_acceptProb_plantReflection_sub_le`: unitary BBBV hybrid
  bound for arbitrary unitary-oracle circuits (including controlled and inverse queries).

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007],
  Section 3
* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997], Theorem 3.3
-/

public section

namespace Cslib.Quantum

open Finset Matrix

/-! ### Householder reflection gates -/

/-- Matrix entries of the Householder reflection `I - 2 |ψ⟩⟨ψ|` on `n` qubits. -/
private noncomputable def reflectMatrix {n : ℕ} (ψ : Qubits n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x => (if y = x then 1 else 0) - 2 * ψ.ofLp y * star (ψ.ofLp x)

private theorem reflectMatrix_conjTranspose {n : ℕ} (ψ : Qubits n) :
    (reflectMatrix ψ)ᴴ = reflectMatrix ψ := by
  ext y x
  simp only [conjTranspose_apply, reflectMatrix, star_sub, star_mul', star_ofNat, star_star]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, star_one]
    ring
  · have hxy : x ≠ y := fun h => hyx h.symm
    simp only [hyx, hxy, ↓reduceIte, star_zero]
    ring

private theorem sum_mul_star_self_eq_one {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    ∑ z : Fin n → Bool, star (ψ.ofLp z) * ψ.ofLp z = 1 := by
  have hsq : ∑ z : Fin n → Bool, ‖ψ.ofLp z‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hterm (z : Fin n → Bool) :
      star (ψ.ofLp z) * ψ.ofLp z = ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  exact_mod_cast hsq

private theorem reflectMatrix_mul_self {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    reflectMatrix ψ * reflectMatrix ψ = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hexpand :
      ∑ z : Fin n → Bool, reflectMatrix ψ y z * reflectMatrix ψ z x =
        ∑ z : Fin n → Bool,
          ((if y = z then (1 : ℂ) else 0) * (if z = x then 1 else 0) -
            (if y = z then (1 : ℂ) else 0) * (2 * ψ.ofLp z * star (ψ.ofLp x)) -
            (2 * ψ.ofLp y * star (ψ.ofLp z)) * (if z = x then 1 else 0) +
            4 * ψ.ofLp y * star (ψ.ofLp x) * (star (ψ.ofLp z) * ψ.ofLp z)) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [reflectMatrix]
    ring
  rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ z : Fin n → Bool, (if y = z then (1 : ℂ) else 0) * (if z = x then 1 else 0) =
      if y = x then 1 else 0 := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; simp [Ne.symm hzy]
    · intro hm; exact absurd (mem_univ y) hm
  have hs2 : ∑ z : Fin n → Bool,
      (if y = z then (1 : ℂ) else 0) * (2 * ψ.ofLp z * star (ψ.ofLp x)) =
      2 * ψ.ofLp y * star (ψ.ofLp x) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; simp [Ne.symm hzy]
    · intro hm; exact absurd (mem_univ y) hm
  have hs3 : ∑ z : Fin n → Bool,
      (2 * ψ.ofLp y * star (ψ.ofLp z)) * (if z = x then 1 else 0) =
      2 * ψ.ofLp y * star (ψ.ofLp x) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx; simp [hzx]
    · intro hm; exact absurd (mem_univ x) hm
  have hs4 : ∑ z : Fin n → Bool,
      4 * ψ.ofLp y * star (ψ.ofLp x) * (star (ψ.ofLp z) * ψ.ofLp z) =
      4 * ψ.ofLp y * star (ψ.ofLp x) := by
    rw [← Finset.mul_sum, sum_mul_star_self_eq_one hψ, mul_one]
  rw [hs1, hs2, hs3, hs4]
  ring

/-- The **Householder reflection gate** `I - 2 |ψ⟩⟨ψ|` about a unit `n`-qubit state `ψ`. -/
noncomputable def reflectGate {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : Gate n :=
  ⟨reflectMatrix ψ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, reflectMatrix_conjTranspose,
      reflectMatrix_mul_self hψ]⟩

@[simp] theorem reflectGate_apply {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (y x : Fin n → Bool) :
    (reflectGate ψ hψ : Matrix _ _ ℂ) y x =
      (if y = x then 1 else 0) - 2 * ψ.ofLp y * star (ψ.ofLp x) := by
  unfold reflectGate reflectMatrix
  rfl

@[simp] theorem reflectGate_inv {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (reflectGate ψ hψ)⁻¹ = reflectGate ψ hψ :=
  inv_eq_of_mul_eq_one_right (Subtype.ext (reflectMatrix_mul_self hψ))

/-- **Action of `reflectGate ψ hψ` on an arbitrary state `φ`**:
`R_ψ φ = φ - (2 ⟨ψ, φ⟩) • ψ`. -/
theorem unitaryEquiv_reflectGate {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits n) :
    unitaryEquiv (reflectGate ψ hψ) φ = φ - (2 * inner ℂ ψ φ) • ψ := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, reflectGate_apply, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply']
  have hexpand :
      ∑ x : Fin n → Bool, ((if y = x then (1 : ℂ) else 0) - 2 * ψ.ofLp y * star (ψ.ofLp x)) *
          φ.ofLp x =
        ∑ x : Fin n → Bool, (if y = x then (1 : ℂ) else 0) * φ.ofLp x -
          ∑ x : Fin n → Bool, (2 * ψ.ofLp y) * (star (ψ.ofLp x) * φ.ofLp x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hexpand]
  have hs1 : ∑ x : Fin n → Bool, (if y = x then (1 : ℂ) else 0) * φ.ofLp x = φ.ofLp y := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [Ne.symm hxy]
    · intro hm; exact absurd (mem_univ y) hm
  rw [hs1, ← Finset.mul_sum]
  simp only [RCLike.star_def]
  ring

@[simp] theorem unitaryEquiv_reflectGate_self {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    unitaryEquiv (reflectGate ψ hψ) ψ = -ψ := by
  rw [unitaryEquiv_reflectGate, inner_self_eq_norm_sq_to_K, hψ]
  simp only [one_pow, RCLike.ofReal_one, mul_one, two_smul]
  abel

theorem unitaryEquiv_reflectGate_of_inner_eq_zero {n : ℕ} {ψ φ : Qubits n} (hψ : ‖ψ‖ = 1)
    (h : inner ℂ ψ φ = 0) :
    unitaryEquiv (reflectGate ψ hψ) φ = φ := by
  rw [unitaryEquiv_reflectGate, h, mul_zero, zero_smul, sub_zero]

theorem reflectGate_ne_one {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    reflectGate ψ hψ ≠ 1 := by
  intro heq
  have h1 := congrArg (fun G => unitaryEquiv G ψ) heq
  rw [unitaryEquiv_reflectGate_self, unitaryEquiv_one] at h1
  have h2 : (2 : ℂ) • ψ = 0 := by
    calc (2 : ℂ) • ψ = ψ + ψ := two_smul ℂ ψ
      _ = ψ + (-ψ) := by nth_rw 2 [← h1]
      _ = 0 := add_neg_cancel ψ
  have hnorm := congrArg norm h2
  rw [norm_smul, hψ, norm_zero, mul_one] at hnorm
  norm_num at hnorm

/-! ### Boolean phase states and reflection oracles -/

/-- The uniform Boolean **phase state** `|ψ_f⟩ = 2^{-n/2} ∑_{x ∈ {0,1}^n} (-1)^{f(x)} |x⟩`
associated with `f : (Fin n → Bool) → Bool`. -/
@[expose] noncomputable def phaseState {n : ℕ} (f : (Fin n → Bool) → Bool) : Qubits n :=
  WithLp.toLp 2 fun x =>
    ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * (if f x then (-1 : ℂ) else 1)

@[simp] theorem phaseState_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (phaseState f).ofLp x =
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * (if f x then (-1 : ℂ) else 1) :=
  rfl

/-- Every Boolean phase state is a unit vector. -/
theorem norm_phaseState {n : ℕ} (f : (Fin n → Bool) → Bool) : ‖phaseState f‖ = 1 := by
  have hsq : ‖phaseState f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (x : Fin n → Bool) : ‖(phaseState f).ofLp x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
      rw [phaseState_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by positivity)]
      cases f x <;> simp
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (phaseState f)]

/-- Replace arity `n` of a unitary oracle `V` by the Householder reflection `reflectGate ψ hψ`. -/
@[expose] noncomputable def plantReflection (V : UnitaryOracle) (n : ℕ) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) : UnitaryOracle :=
  fun k => if h : k = n then h ▸ reflectGate ψ hψ else V k

@[simp] theorem plantReflection_self (V : UnitaryOracle) (n : ℕ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    plantReflection V n ψ hψ n = reflectGate ψ hψ := by
  simp [plantReflection]

theorem plantReflection_ne (V : UnitaryOracle) {n k : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (h : k ≠ n) : plantReflection V n ψ hψ k = V k := by
  simp [plantReflection, h]

/-- A unitary oracle is a **reflection oracle** when every arity is either the identity or a
Householder reflection about some unit state. -/
@[expose] def IsReflectionOracle (U : UnitaryOracle) : Prop :=
  ∀ n : ℕ, U n = 1 ∨ ∃ ψ : Qubits n, ∃ hψ : ‖ψ‖ = 1, U n = reflectGate ψ hψ

/-- The **marked-state unary language** of a unitary oracle: `1^n ∈ unitaryMarkedLanguage U`
iff `n ≥ 1` and `U n ≠ 1` [Aaronson and Kuperberg][AaronsonKuperberg2007], Section 3. -/
@[expose] def unitaryMarkedLanguage (U : UnitaryOracle) : Set (List Bool) :=
  {x | ∃ n : ℕ, 1 ≤ n ∧ x = List.replicate n true ∧ U n ≠ 1}

/-! ### Workspace-slice decomposition and query weight -/

/-- Slice of an `m`-qubit state `φ` on the `n` qubits selected by `A`, fixing the remaining qubits
to the basis string `r`. -/
@[expose] noncomputable def registerSlice {n m : ℕ} (A : Fin n ↪ Fin m) (φ : Qubits m)
    (r : {j // ¬∃ i, A i = j} → Bool) : Qubits n :=
  WithLp.toLp 2 fun x => φ.ofLp ((splitEquiv A).symm (x, r))

private theorem registerSlice_apply {n m : ℕ} (A : Fin n ↪ Fin m) (φ : Qubits m)
    (r : {j // ¬∃ i, A i = j} → Bool) (x : Fin n → Bool) :
    (registerSlice A φ r).ofLp x = φ.ofLp ((splitEquiv A).symm (x, r)) :=
  rfl

/-- Total squared norm of the workspace slices equals `‖φ‖²`. -/
theorem sum_norm_sq_registerSlice {n m : ℕ} (A : Fin n ↪ Fin m) (φ : Qubits m) :
    ∑ r : {j // ¬∃ i, A i = j} → Bool, ‖registerSlice A φ r‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, registerSlice_apply]
  rw [← Fintype.sum_prod_type_right
    (f := fun p : (Fin n → Bool) × ({j // ¬∃ i, A i = j} → Bool) =>
      ‖φ.ofLp ((splitEquiv A).symm p)‖ ^ 2)]
  exact Fintype.sum_equiv (splitEquiv A).symm
    (fun p : (Fin n → Bool) × ({j // ¬∃ i, A i = j} → Bool) =>
      ‖φ.ofLp ((splitEquiv A).symm p)‖ ^ 2)
    (fun z : Fin m → Bool => ‖φ.ofLp z‖ ^ 2)
    (fun _ => rfl)

/-- Total squared overlap of a unit target state `ψ` with the `A`-register of `φ`, summed across
all orthogonal workspace slices `r`. -/
@[expose] noncomputable def queryWeight {n m : ℕ} (A : Fin n ↪ Fin m) (ψ : Qubits n)
    (φ : Qubits m) : ℝ :=
  ∑ r : {j // ¬∃ i, A i = j} → Bool, ‖inner ℂ ψ (registerSlice A φ r)‖ ^ 2

private theorem queryWeight_nonneg {n m : ℕ} (A : Fin n ↪ Fin m) (ψ : Qubits n) (φ : Qubits m) :
    0 ≤ queryWeight A ψ φ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### Single-step unitary reflection perturbation (uncontrolled, controlled, and inverse) -/

private theorem eval_place_reflectGate_sub {n m : ℕ} (A : Fin n ↪ Fin m) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) (φ : Qubits m) (x : Fin n → Bool) (r : {j // ¬∃ i, A i = j} → Bool) :
    ((unitaryEquiv (place A (reflectGate ψ hψ)) φ - φ).ofLp ((splitEquiv A).symm (x, r))) =
      -(2 * inner ℂ ψ (registerSlice A φ r)) * ψ.ofLp x := by
  rw [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, mulVec, dotProduct]
  have hsum :
      ∑ z : Fin m → Bool, (place A (reflectGate ψ hψ) : Matrix _ _ ℂ)
          ((splitEquiv A).symm (x, r)) z * φ.ofLp z =
        ∑ x' : Fin n → Bool, (reflectGate ψ hψ : Matrix _ _ ℂ) x x' *
          (registerSlice A φ r).ofLp x' := by
    have hre := Fintype.sum_equiv (splitEquiv A)
      (fun z : Fin m → Bool =>
        (place A (reflectGate ψ hψ) : Matrix _ _ ℂ) ((splitEquiv A).symm (x, r)) z * φ.ofLp z)
      (fun p : (Fin n → Bool) × ({j // ¬∃ i, A i = j} → Bool) =>
        (place A (reflectGate ψ hψ) : Matrix _ _ ℂ)
          ((splitEquiv A).symm (x, r)) ((splitEquiv A).symm p) *
          φ.ofLp ((splitEquiv A).symm p))
      (fun z => by rw [Equiv.symm_apply_apply])
    rw [hre, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single r]
    · have hagree : ∀ j, (¬∃ i, A i = j) →
          (splitEquiv A).symm (x, r) j = (splitEquiv A).symm (x', r) j := fun j hj => by
        rw [splitEquiv_symm_apply_of_not A x r j hj, splitEquiv_symm_apply_of_not A x' r j hj]
      have hcomp1 : (splitEquiv A).symm (x, r) ∘ A = x := by
        funext i; exact splitEquiv_symm_apply_wire A x r i
      have hcomp2 : (splitEquiv A).symm (x', r) ∘ A = x' := by
        funext i; exact splitEquiv_symm_apply_wire A x' r i
      rw [place_apply, ite_eq_left hagree, hcomp1, hcomp2, registerSlice_apply]
    · intro r' _ hr'
      have hne : ¬∀ j, (¬∃ i, A i = j) →
          (splitEquiv A).symm (x, r) j = (splitEquiv A).symm (x', r') j := by
        intro hall
        apply hr'
        funext j
        have h := hall j.val j.property
        rw [splitEquiv_symm_apply_of_not A x r j.val j.property,
          splitEquiv_symm_apply_of_not A x' r' j.val j.property] at h
        exact h.symm
      rw [place_apply, ite_eq_right hne, zero_mul]
    · intro hm; exact absurd (mem_univ r) hm
  rw [hsum]
  have hact := congrArg (fun v : Qubits n => v.ofLp x)
    (unitaryEquiv_reflectGate ψ hψ (registerSlice A φ r))
  simp only [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hact
  rw [hact, registerSlice_apply]
  ring

private theorem sum_norm_sq_neg_two_inner_mul {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (c : ℂ) :
    ∑ x : Fin n → Bool, ‖-(2 * c) * ψ.ofLp x‖ ^ 2 = 4 * ‖c‖ ^ 2 := by
  have hterm (x : Fin n → Bool) : ‖-(2 * c) * ψ.ofLp x‖ ^ 2 = (4 * ‖c‖ ^ 2) * ‖ψ.ofLp x‖ ^ 2 := by
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_ofNat, mul_pow, mul_pow]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hψ, one_pow, mul_one]

private theorem norm_place_reflectGate_sub {n m : ℕ} (A : Fin n ↪ Fin m) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) (φ : Qubits m) :
    ‖unitaryEquiv (place A (reflectGate ψ hψ)) φ - φ‖ = 2 * Real.sqrt (queryWeight A ψ φ) := by
  have hsq : ‖unitaryEquiv (place A (reflectGate ψ hψ)) φ - φ‖ ^ 2 = 4 * queryWeight A ψ φ := by
    rw [EuclideanSpace.norm_sq_eq]
    have hre := Fintype.sum_equiv (splitEquiv A)
      (fun z : Fin m → Bool => ‖(unitaryEquiv (place A (reflectGate ψ hψ)) φ - φ).ofLp z‖ ^ 2)
      (fun p : (Fin n → Bool) × ({j // ¬∃ i, A i = j} → Bool) =>
        ‖(unitaryEquiv (place A (reflectGate ψ hψ)) φ - φ).ofLp ((splitEquiv A).symm p)‖ ^ 2)
      (fun z => by rw [Equiv.symm_apply_apply])
    rw [hre, Fintype.sum_prod_type_right]
    simp_rw [eval_place_reflectGate_sub A ψ hψ φ, sum_norm_sq_neg_two_inner_mul hψ]
    rw [← Finset.mul_sum, queryWeight]
  have hrhs : (2 * Real.sqrt (queryWeight A ψ φ)) ^ 2 = 4 * queryWeight A ψ φ := by
    rw [mul_pow, Real.sq_sqrt (queryWeight_nonneg A ψ φ)]
    norm_num
  nlinarith [norm_nonneg (unitaryEquiv (place A (reflectGate ψ hψ)) φ - φ),
    Real.sqrt_nonneg (queryWeight A ψ φ)]

private theorem eval_place_controlled_reflectGate_sub_false {n m : ℕ}
    (A : Fin n ↪ Fin m) (c : Fin m) (hc : ∀ i, A i ≠ c)
    (A' : Fin (n + 1) ↪ Fin m) (h0 : A' 0 = c)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits m)
    (x : Fin n → Bool) (r : {j // ¬∃ i, A i = j} → Bool)
    (hrc : r ⟨c, fun ⟨i, hi⟩ => hc i hi⟩ = false) :
    ((unitaryEquiv (place A' (Gate.controlledGate (reflectGate ψ hψ))) φ - φ).ofLp
      ((splitEquiv A).symm (x, r))) = 0 := by
  have hcnot : ¬∃ i, A i = c := fun ⟨i, hi⟩ => hc i hi
  set z := (splitEquiv A).symm (x, r)
  have hzc : z c = false := (splitEquiv_symm_apply_of_not A x r c hcnot).trans hrc
  rw [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, mulVec, dotProduct]
  have hsum :
      ∑ w : Fin m → Bool,
        (place A' (Gate.controlledGate (reflectGate ψ hψ)) : Matrix _ _ ℂ) z w * φ.ofLp w =
      φ.ofLp z := by
    rw [Finset.sum_eq_single z]
    · have hz0 : (z ∘ A') 0 = false := by simp only [Function.comp_apply, h0, hzc]
      rw [place_apply, ite_eq_left (fun _ _ => rfl), Gate.controlledGate_apply, hz0]
      simp
    · intro w _ hwz
      rw [place_apply]
      split_ifs with hoff
      · rw [Gate.controlledGate_apply]
        by_cases hwc : (z ∘ A') 0 = (w ∘ A') 0
        · have hne0 : ¬((z ∘ A') 0 ≠ (w ∘ A') 0) := not_not.mpr hwc
          have hw0 : (w ∘ A') 0 = false := by rw [← hwc]; simp only [Function.comp_apply, h0, hzc]
          rw [ite_eq_right hne0, ite_eq_left hw0]
          have hneA' : z ∘ A' ≠ w ∘ A' := by
            intro heq
            apply hwz
            funext j
            by_cases hj : ∃ i, A' i = j
            · obtain ⟨i, rfl⟩ := hj; exact (congrFun heq i).symm
            · exact (hoff j hj).symm
          rw [ite_eq_right hneA', zero_mul]
        · rw [ite_eq_left hwc, zero_mul]
      · rw [zero_mul]
    · intro hm; exact absurd (mem_univ z) hm
  rw [hsum, sub_self]

private theorem eval_place_controlled_reflectGate_sub_true {n m : ℕ}
    (A : Fin n ↪ Fin m) (c : Fin m) (hc : ∀ i, A i ≠ c)
    (A' : Fin (n + 1) ↪ Fin m) (h0 : A' 0 = c) (hsucc : ∀ i, A' i.succ = A i)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits m)
    (x : Fin n → Bool) (r : {j // ¬∃ i, A i = j} → Bool)
    (hrc : r ⟨c, fun ⟨i, hi⟩ => hc i hi⟩ = true) :
    ((unitaryEquiv (place A' (Gate.controlledGate (reflectGate ψ hψ))) φ - φ).ofLp
      ((splitEquiv A).symm (x, r))) =
      -(2 * inner ℂ ψ (registerSlice A φ r)) * ψ.ofLp x := by
  have hcnot : ¬∃ i, A i = c := fun ⟨i, hi⟩ => hc i hi
  set z := (splitEquiv A).symm (x, r)
  have hzc : z c = true := (splitEquiv_symm_apply_of_not A x r c hcnot).trans hrc
  rw [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, mulVec, dotProduct]
  have hsum :
      ∑ w : Fin m → Bool,
        (place A' (Gate.controlledGate (reflectGate ψ hψ)) : Matrix _ _ ℂ) z w * φ.ofLp w =
      ∑ x' : Fin n → Bool, (reflectGate ψ hψ : Matrix _ _ ℂ) x x' *
        (registerSlice A φ r).ofLp x' := by
    have hre := Fintype.sum_equiv (splitEquiv A)
      (fun w : Fin m → Bool =>
        (place A' (Gate.controlledGate (reflectGate ψ hψ)) : Matrix _ _ ℂ) z w * φ.ofLp w)
      (fun p : (Fin n → Bool) × ({j // ¬∃ i, A i = j} → Bool) =>
        (place A' (Gate.controlledGate (reflectGate ψ hψ)) : Matrix _ _ ℂ)
          z ((splitEquiv A).symm p) * φ.ofLp ((splitEquiv A).symm p))
      (fun w => by rw [Equiv.symm_apply_apply])
    rw [hre, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single r]
    · set w := (splitEquiv A).symm (x', r)
      have hoff : ∀ j, (¬∃ i, A' i = j) → z j = w j := fun j hj => by
        have hjA : ¬∃ i, A i = j := fun ⟨i, hi⟩ => hj ⟨i.succ, (hsucc i).trans hi⟩
        dsimp only [z, w]
        rw [splitEquiv_symm_apply_of_not A x r j hjA, splitEquiv_symm_apply_of_not A x' r j hjA]
      have hwc : w c = true := by
        dsimp only [w]
        rw [splitEquiv_symm_apply_of_not A x' r c hcnot, hrc]
      have hzc1 : (z ∘ A') 0 = true := by simp only [Function.comp_apply, h0, hzc]
      have hwc1 : (w ∘ A') 0 = true := by simp only [Function.comp_apply, h0, hwc]
      have htail_z : Fin.tail (z ∘ A') = x := by
        funext i; simp only [Fin.tail, Function.comp_apply, hsucc, z, splitEquiv_symm_apply_wire]
      have htail_w : Fin.tail (w ∘ A') = x' := by
        funext i; simp only [Fin.tail, Function.comp_apply, hsucc, w, splitEquiv_symm_apply_wire]
      rw [place_apply, ite_eq_left hoff, Gate.controlledGate_apply, hzc1, hwc1]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false, htail_z, htail_w,
        registerSlice_apply]
      rfl
    · intro r' _ hr'
      set w := (splitEquiv A).symm (x', r')
      by_cases hrc' : r' ⟨c, hcnot⟩ = true
      · have hne : ¬∀ j, (¬∃ i, A' i = j) → z j = w j := by
          intro hall
          apply hr'
          funext j
          by_cases hjc : j.val = c
          · have hjeq : j = ⟨c, hcnot⟩ := Subtype.ext hjc
            rw [hjeq, hrc', hrc]
          · have hjA' : ¬∃ i, A' i = j.val := by
              rintro ⟨i, hi⟩
              refine Fin.cases ?_ (fun k hk => j.property ⟨k, (hsucc k).symm.trans hk⟩) i hi
              intro h0j; exact hjc (h0.symm.trans h0j).symm
            have h := hall j.val hjA'
            dsimp only [z, w] at h
            rw [splitEquiv_symm_apply_of_not A x r j.val j.property,
              splitEquiv_symm_apply_of_not A x' r' j.val j.property] at h
            exact h.symm
        rw [place_apply, ite_eq_right hne, zero_mul]
      · rw [place_apply]
        split_ifs with hoff
        · rw [Gate.controlledGate_apply]
          have hzc1 : (z ∘ A') 0 = true := by simp only [Function.comp_apply, h0, hzc]
          have hwc0 : (w ∘ A') 0 ≠ true := by
            simp only [Function.comp_apply, h0, w, splitEquiv_symm_apply_of_not A x' r' c hcnot]
            exact hrc'
          have hne0 : (z ∘ A') 0 ≠ (w ∘ A') 0 := by rw [hzc1]; exact fun h => hwc0 h.symm
          rw [ite_eq_left hne0, zero_mul]
        · rw [zero_mul]
    · intro hm; exact absurd (mem_univ r) hm
  rw [hsum]
  have hact := congrArg (fun v : Qubits n => v.ofLp x)
    (unitaryEquiv_reflectGate ψ hψ (registerSlice A φ r))
  simp only [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hact
  rw [hact, registerSlice_apply]
  ring

private theorem norm_place_controlled_reflectGate_sub_le {n m : ℕ}
    (A : Fin n ↪ Fin m) (c : Fin m) (hc : ∀ i, A i ≠ c)
    (A' : Fin (n + 1) ↪ Fin m) (h0 : A' 0 = c) (hsucc : ∀ i, A' i.succ = A i)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits m) :
    ‖unitaryEquiv (place A' (Gate.controlledGate (reflectGate ψ hψ))) φ - φ‖ ≤
      2 * Real.sqrt (queryWeight A ψ φ) := by
  have hcnot : ¬∃ i, A i = c := fun ⟨i, hi⟩ => hc i hi
  have hsq : ‖unitaryEquiv (place A' (Gate.controlledGate (reflectGate ψ hψ))) φ - φ‖ ^ 2 ≤
      4 * queryWeight A ψ φ := by
    rw [EuclideanSpace.norm_sq_eq]
    have hre := Fintype.sum_equiv (splitEquiv A)
      (fun z : Fin m → Bool =>
        ‖(unitaryEquiv (place A' (Gate.controlledGate (reflectGate ψ hψ))) φ - φ).ofLp z‖ ^ 2)
      (fun p : (Fin n → Bool) × ({j // ¬∃ i, A i = j} → Bool) =>
        ‖(unitaryEquiv (place A' (Gate.controlledGate (reflectGate ψ hψ))) φ - φ).ofLp
          ((splitEquiv A).symm p)‖ ^ 2)
      (fun z => by rw [Equiv.symm_apply_apply])
    rw [hre, Fintype.sum_prod_type_right, queryWeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    cases hrc : r ⟨c, hcnot⟩
    · simp_rw [eval_place_controlled_reflectGate_sub_false A c hc A' h0 ψ hψ φ _ r hrc]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
    · simp_rw [eval_place_controlled_reflectGate_sub_true A c hc A' h0 hsucc ψ hψ φ _ r hrc,
        sum_norm_sq_neg_two_inner_mul hψ]
      exact le_rfl
  have hrhs : (2 * Real.sqrt (queryWeight A ψ φ)) ^ 2 = 4 * queryWeight A ψ φ := by
    rw [mul_pow, Real.sq_sqrt (queryWeight_nonneg A ψ φ)]
    norm_num
  nlinarith [norm_nonneg (unitaryEquiv (place A' (Gate.controlledGate (reflectGate ψ hψ))) φ - φ),
    Real.sqrt_nonneg (queryWeight A ψ φ)]

/-- Single-step perturbation bound for any well-formed unitary-oracle instruction at arity `n`:
replacing `V n = 1` by `reflectGate ψ hψ` perturbs any state `φ` by at most
`2 * √(queryWeight A ψ φ)`, whether the query is uncontrolled or controlled, forward or inverse. -/
private theorem norm_queryStep_plantReflection_sub_le {m n : ℕ} {V : UnitaryOracle}
    (hVn : V n = 1) (q : UnitaryOracleQueryCode) (hq : q.WellFormed m)
    (hlen : q.wires.length = n) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits m) :
    ‖(q.toPlacedGate (plantReflection V n ψ hψ) hq).eval φ -
        (q.toPlacedGate V hq).eval φ‖ ≤
      2 * Real.sqrt (queryWeight ((Fin.castOrderIso hlen).symm.toEmbedding.trans
        (q.targetEmb hq)) ψ φ) := by
  subst hlen
  have hU : plantReflection V q.wires.length ψ hψ q.wires.length = reflectGate ψ hψ :=
    plantReflection_self V _ ψ hψ
  have hcoreU :
      (bif q.inv then (plantReflection V q.wires.length ψ hψ q.wires.length)⁻¹
        else plantReflection V q.wires.length ψ hψ q.wires.length) = reflectGate ψ hψ := by
    rw [hU, reflectGate_inv]
    cases q.inv <;> rfl
  have hcoreV : (bif q.inv then (V q.wires.length)⁻¹ else V q.wires.length) = 1 := by
    rw [hVn, inv_one]
    cases q.inv <;> rfl
  have hemb_eq :
      (Fin.castOrderIso rfl).symm.toEmbedding.trans (q.targetEmb hq) = q.targetEmb hq := by
    ext i; rfl
  rw [hemb_eq]
  rcases q with ⟨inv, ctrl, wires⟩
  cases ctrl with
  | none =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.eval, PlacedGate.matrix]
    change ‖unitaryEquiv (place (UnitaryOracleQueryCode.targetEmb hq)
        (bif inv then (plantReflection V wires.length ψ hψ wires.length)⁻¹
          else plantReflection V wires.length ψ hψ wires.length)) φ -
      unitaryEquiv (place (UnitaryOracleQueryCode.targetEmb hq)
        (bif inv then (V wires.length)⁻¹ else V wires.length)) φ‖ ≤ _
    rw [hcoreU, hcoreV, map_one, unitaryEquiv_one]
    exact (norm_place_reflectGate_sub (UnitaryOracleQueryCode.targetEmb hq) ψ hψ φ).le
  | some c =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.eval, PlacedGate.matrix]
    change ‖unitaryEquiv (place (UnitaryOracleQueryCode.controlledEmb hq rfl)
        (Gate.controlledGate (bif inv then (plantReflection V wires.length ψ hψ wires.length)⁻¹
          else plantReflection V wires.length ψ hψ wires.length))) φ -
      unitaryEquiv (place (UnitaryOracleQueryCode.controlledEmb hq rfl)
        (Gate.controlledGate (bif inv then (V wires.length)⁻¹ else V wires.length))) φ‖ ≤ _
    rw [hcoreU, hcoreV, Gate.controlledGate_one, map_one, unitaryEquiv_one]
    have hc_disj : ∀ i : Fin wires.length,
        UnitaryOracleQueryCode.targetEmb hq i ≠ ⟨c, (hq.2.2 c rfl).1⟩ := by
      intro i hi
      have hval : wires[i.val] = c := congrArg Fin.val hi
      exact (hq.2.2 c rfl).2 (hval ▸ List.getElem_mem i.isLt)
    exact norm_place_controlled_reflectGate_sub_le (UnitaryOracleQueryCode.targetEmb hq)
      ⟨c, (hq.2.2 c rfl).1⟩ hc_disj (UnitaryOracleQueryCode.controlledEmb hq rfl)
      (Fin.ext rfl) (fun _ => Fin.ext rfl) ψ hψ φ

/-! ### Unitary BBBV hybrid telescope along a circuit -/

private theorem exists_querySteps_cons_same {m n : ℕ} {V : UnitaryOracle}
    {g : UnitaryOracleGateCode} {gs : UnitaryOracleCircuit} {pg : PlacedGate m}
    (hcnt : UnitaryOracleCircuit.queryCountAt n (g :: gs) = UnitaryOracleCircuit.queryCountAt n gs)
    (hpgV : g.toPlacedGate? m V = some pg)
    (hpgU : ∀ (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
      g.toPlacedGate? m (plantReflection V n ψ hψ) = some pg)
    {φ₀ : Qubits m}
    {A : Fin (UnitaryOracleCircuit.queryCountAt n gs) → (Fin n ↪ Fin m)}
    {φ : Fin (UnitaryOracleCircuit.queryCountAt n gs) → Qubits m}
    (hnorm : ∀ t, ‖φ t‖ = 1)
    (hbound : ∀ (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
      ‖(UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) gs).eval (pg.eval φ₀) -
          (UnitaryOracleCircuit.toCircuit m V gs).eval (pg.eval φ₀)‖ ≤
        2 * ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n gs),
          Real.sqrt (queryWeight (A t) ψ (φ t))) :
    ∃ (A' : Fin (UnitaryOracleCircuit.queryCountAt n (g :: gs)) → (Fin n ↪ Fin m))
      (φ' : Fin (UnitaryOracleCircuit.queryCountAt n (g :: gs)) → Qubits m),
      (∀ t, ‖φ' t‖ = 1) ∧
      ∀ (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
        ‖(UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) (g :: gs)).eval φ₀ -
            (UnitaryOracleCircuit.toCircuit m V (g :: gs)).eval φ₀‖ ≤
          2 * ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n (g :: gs)),
            Real.sqrt (queryWeight (A' t) ψ (φ' t)) := by
  refine ⟨fun t => A (Fin.cast hcnt t), fun t => φ (Fin.cast hcnt t), fun t => hnorm _,
    fun ψ hψ => ?_⟩
  have hU : (UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) (g :: gs)).eval φ₀ =
      (UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) gs).eval (pg.eval φ₀) := by
    simp [UnitaryOracleCircuit.toCircuit, hpgU ψ hψ, Circuit.eval_cons]
  have hV : (UnitaryOracleCircuit.toCircuit m V (g :: gs)).eval φ₀ =
      (UnitaryOracleCircuit.toCircuit m V gs).eval (pg.eval φ₀) := by
    simp [UnitaryOracleCircuit.toCircuit, hpgV, Circuit.eval_cons]
  rw [hU, hV]
  refine (hbound ψ hψ).trans_eq ?_
  exact congrArg (2 * ·)
    (Fintype.sum_equiv (Fin.castOrderIso hcnt).toEquiv
      (fun t => Real.sqrt (queryWeight (A (Fin.cast hcnt t)) ψ (φ (Fin.cast hcnt t))))
      (fun t => Real.sqrt (queryWeight (A t) ψ (φ t)))
      (fun _ => rfl)).symm

/-- **Unitary BBBV hybrid telescope**: along any well-formed unitary-oracle circuit `codes` on `m`
qubits making `T = codes.queryCountAt n` queries at arity `n`, there exist `T` wire embeddings
`A` and `T` unit states `φ` along the base `V`-trajectory (independent of `ψ`) such that for
every unit `ψ : Qubits n`, replacing `V n = 1` with `reflectGate ψ hψ` moves the final state by
at most `2 ∑_t √(queryWeight (A t) ψ (φ t))`. -/
private theorem exists_querySteps_norm_eval_plantReflection_sub_le {m n : ℕ} {V : UnitaryOracle}
    (hVn : V n = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed m)
    (φ₀ : Qubits m) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (A : Fin (UnitaryOracleCircuit.queryCountAt n codes) → (Fin n ↪ Fin m))
      (φ : Fin (UnitaryOracleCircuit.queryCountAt n codes) → Qubits m),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
        ‖(UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) codes).eval φ₀ -
            (UnitaryOracleCircuit.toCircuit m V codes).eval φ₀‖ ≤
          2 * ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n codes),
            Real.sqrt (queryWeight (A t) ψ (φ t)) := by
  induction codes generalizing φ₀ with
  | nil =>
    have h0 : UnitaryOracleCircuit.queryCountAt n [] = 0 := rfl
    refine ⟨fun t => Fin.elim0 (Fin.cast h0 t), fun t => Fin.elim0 (Fin.cast h0 t),
      fun t => Fin.elim0 (Fin.cast h0 t), fun ψ hψ => ?_⟩
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil, sub_self,
      norm_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  | cons g gs ih =>
    have hg : g.WellFormed m := hcodes g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed m := fun g' hg' => hcodes g' (List.mem_cons_of_mem _ hg')
    cases g with
    | gate c =>
      have hcnt : UnitaryOracleCircuit.queryCountAt n (.gate c :: gs) =
          UnitaryOracleCircuit.queryCountAt n gs := by
        simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt]
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
        (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hg)
      obtain ⟨A, φ, hnorm, hbound⟩ :=
        ih hgs (pg.eval φ₀) (by rw [LinearIsometryEquiv.norm_map, hφ₀])
      exact exists_querySteps_cons_same hcnt hpg (fun _ _ => hpg) hnorm hbound
    | query q =>
      have hq : q.WellFormed m := hg
      set pgV := q.toPlacedGate V hq
      have hφ₁ : ‖pgV.eval φ₀‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hφ₀]
      obtain ⟨Arest, φrest, hnorm, hbound⟩ := ih hgs (pgV.eval φ₀) hφ₁
      by_cases hlen : q.wires.length = n
      · have hcnt : UnitaryOracleCircuit.queryCountAt n (.query q :: gs) =
            UnitaryOracleCircuit.queryCountAt n gs + 1 := by
          simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt, hlen]
        let A₀ : Fin n ↪ Fin m :=
          (Fin.castOrderIso hlen).symm.toEmbedding.trans (q.targetEmb hq)
        let Aall : Fin (UnitaryOracleCircuit.queryCountAt n gs + 1) → (Fin n ↪ Fin m) :=
          Fin.cases A₀ Arest
        let φall : Fin (UnitaryOracleCircuit.queryCountAt n gs + 1) → Qubits m :=
          Fin.cases φ₀ φrest
        refine ⟨fun t => Aall (Fin.cast hcnt t), fun t => φall (Fin.cast hcnt t),
          fun t => Fin.cases (motive := fun s => ‖φall s‖ = 1) hφ₀ hnorm (Fin.cast hcnt t),
          fun ψ hψ => ?_⟩
        set U := plantReflection V n ψ hψ
        set pgU := q.toPlacedGate U hq
        have hU : (UnitaryOracleCircuit.toCircuit m U (.query q :: gs)).eval φ₀ =
            (UnitaryOracleCircuit.toCircuit m U gs).eval (pgU.eval φ₀) := by
          rw [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
            UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq]
          exact Circuit.eval_cons _ _ _
        have hV : (UnitaryOracleCircuit.toCircuit m V (.query q :: gs)).eval φ₀ =
            (UnitaryOracleCircuit.toCircuit m V gs).eval (pgV.eval φ₀) := by
          rw [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
            UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq]
          exact Circuit.eval_cons _ _ _
        rw [hU, hV]
        have htri := norm_sub_le_norm_sub_add_norm_sub
          ((UnitaryOracleCircuit.toCircuit m U gs).eval (pgU.eval φ₀))
          ((UnitaryOracleCircuit.toCircuit m U gs).eval (pgV.eval φ₀))
          ((UnitaryOracleCircuit.toCircuit m V gs).eval (pgV.eval φ₀))
        have hisom :
            ‖(UnitaryOracleCircuit.toCircuit m U gs).eval (pgU.eval φ₀) -
              (UnitaryOracleCircuit.toCircuit m U gs).eval (pgV.eval φ₀)‖ =
            ‖pgU.eval φ₀ - pgV.eval φ₀‖ := by
          rw [← map_sub, LinearIsometryEquiv.norm_map]
        have hstep := norm_queryStep_plantReflection_sub_le hVn q hq hlen ψ hψ φ₀
        have hsum_eq :
            ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n (.query q :: gs)),
              Real.sqrt (queryWeight (Aall (Fin.cast hcnt t)) ψ (φall (Fin.cast hcnt t))) =
            Real.sqrt (queryWeight A₀ ψ φ₀) +
              ∑ k : Fin (UnitaryOracleCircuit.queryCountAt n gs),
                Real.sqrt (queryWeight (Arest k) ψ (φrest k)) := by
          have hre := Fintype.sum_equiv (Fin.castOrderIso hcnt).toEquiv
            (fun t => Real.sqrt (queryWeight (Aall (Fin.cast hcnt t)) ψ (φall (Fin.cast hcnt t))))
            (fun s => Real.sqrt (queryWeight (Aall s) ψ (φall s)))
            (fun _ => rfl)
          rw [hre, Fin.sum_univ_succ]
          rfl
        rw [hsum_eq, mul_add]
        exact htri.trans (by rw [hisom]; exact add_le_add hstep (hbound ψ hψ))
      · have hcnt : UnitaryOracleCircuit.queryCountAt n (.query q :: gs) =
            UnitaryOracleCircuit.queryCountAt n gs := by
          simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt, hlen]
        have hpgV : (UnitaryOracleGateCode.query q).toPlacedGate? m V = some pgV := by
          simp [UnitaryOracleGateCode.toPlacedGate?, hq, pgV]
        have hpgU (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
            (UnitaryOracleGateCode.query q).toPlacedGate? m (plantReflection V n ψ hψ) =
              some pgV := by
          simp only [UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq, pgV,
            UnitaryOracleQueryCode.toPlacedGate, plantReflection_ne V ψ hψ hlen]
        exact exists_querySteps_cons_same hcnt hpgV hpgU hnorm hbound

/-- **Squared acceptance-probability BBBV hybrid bound**: for any well-formed unitary-oracle
circuit on `m` qubits making `T = codes.queryCountAt n` queries at arity `n`, there exist `T`
wire embeddings `A` and unit states `φ` along the `V`-trajectory (independent of `ψ`) such that
for every unit `ψ : Qubits n`,
`(p_{U} - p_{V})² ≤ 4 T ∑_{t : Fin T} queryWeight (A t) ψ (φ t)`. -/
theorem exists_querySteps_sq_acceptProb_plantReflection_sub_le {m n : ℕ} {V : UnitaryOracle}
    (hVn : V n = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed m)
    (φ₀ : Qubits m) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (A : Fin (UnitaryOracleCircuit.queryCountAt n codes) → (Fin n ↪ Fin m))
      (φ : Fin (UnitaryOracleCircuit.queryCountAt n codes) → Qubits m),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (ψ : Qubits n) (hψ : ‖ψ‖ = 1),
        (measureProb
            ((UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) codes).eval φ₀)
            (accepting m) -
          measureProb ((UnitaryOracleCircuit.toCircuit m V codes).eval φ₀) (accepting m)) ^ 2 ≤
          4 * (UnitaryOracleCircuit.queryCountAt n codes : ℝ) *
            ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n codes),
              queryWeight (A t) ψ (φ t) := by
  obtain ⟨A, φ, hnorm, hbound⟩ :=
    exists_querySteps_norm_eval_plantReflection_sub_le hVn codes hcodes φ₀ hφ₀
  refine ⟨A, φ, hnorm, fun ψ hψ => ?_⟩
  have hn1 : ‖(UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) codes).eval φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hφ₀]
  have hn2 : ‖(UnitaryOracleCircuit.toCircuit m V codes).eval φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hφ₀]
  have habs := abs_measureProb_sub_le_norm_sub hn1 hn2 (accepting m)
  have hle :
      |measureProb
          ((UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) codes).eval φ₀)
          (accepting m) -
        measureProb ((UnitaryOracleCircuit.toCircuit m V codes).eval φ₀) (accepting m)| ≤
      2 * ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n codes),
        Real.sqrt (queryWeight (A t) ψ (φ t)) :=
    habs.trans (hbound ψ hψ)
  have hcs :
      (∑ t : Fin (UnitaryOracleCircuit.queryCountAt n codes),
          Real.sqrt (queryWeight (A t) ψ (φ t))) ^ 2 ≤
        (UnitaryOracleCircuit.queryCountAt n codes : ℝ) *
          ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n codes),
            queryWeight (A t) ψ (φ t) := by
    have h1 := sq_sum_le_card_mul_sum_sq
      (s := (univ : Finset (Fin (UnitaryOracleCircuit.queryCountAt n codes))))
      (f := fun t => Real.sqrt (queryWeight (A t) ψ (φ t)))
    simp only [card_univ, Fintype.card_fin] at h1
    refine h1.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun t _ => Real.sq_sqrt (queryWeight_nonneg _ _ _)
  calc
    (measureProb
        ((UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) codes).eval φ₀)
        (accepting m) -
      measureProb ((UnitaryOracleCircuit.toCircuit m V codes).eval φ₀) (accepting m)) ^ 2
      = |measureProb
          ((UnitaryOracleCircuit.toCircuit m (plantReflection V n ψ hψ) codes).eval φ₀)
          (accepting m) -
        measureProb ((UnitaryOracleCircuit.toCircuit m V codes).eval φ₀) (accepting m)| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (2 * ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n codes),
          Real.sqrt (queryWeight (A t) ψ (φ t))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = 4 * (∑ t : Fin (UnitaryOracleCircuit.queryCountAt n codes),
          Real.sqrt (queryWeight (A t) ψ (φ t))) ^ 2 := by
        ring
    _ ≤ 4 * ((UnitaryOracleCircuit.queryCountAt n codes : ℝ) *
          ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n codes),
            queryWeight (A t) ψ (φ t)) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = 4 * (UnitaryOracleCircuit.queryCountAt n codes : ℝ) *
          ∑ t : Fin (UnitaryOracleCircuit.queryCountAt n codes),
            queryWeight (A t) ψ (φ t) := by ring

end Cslib.Quantum
