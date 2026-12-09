/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Tactic.SumRing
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

Because `‖(Λ(U_r) - I) φ‖ ≤ ‖(U_r - I) φ‖` and `‖(U_r⁻¹ - I) φ‖ = ‖(U_r - I) φ‖`, replacing
`V r = 1` by an arbitrary unitary `U r` at arity `r` perturbs any well-formed unitary-oracle query
(uncontrolled or controlled, forward or inverse) on `m` qubits by at most `‖(U_r[A] - I) φ‖`.
Telescoping along the `V`-trajectory via the hybrid argument of
[Bennett, Bernstein, Brassard and Vazirani][BBBV1997], Theorem 3.3, and applying Cauchy–Schwarz
yields the generic single-arity unitary BBBV hybrid bound
`(p_U(S) - p_V(S))² ≤ T ∑_{t : Fin T} ‖(U_r[A_t] - I) φ_t‖²`
(`Cslib.Quantum.exists_querySteps_sq_measureProb_sub_le`). Pairing this with the block-diagonal
slice-reflection bound `‖(G - I) φ‖² ≤ 4 queryWeight A ψ φ`
(`Cslib.Quantum.norm_sq_sub_le_of_slice_reflect`, where
`queryWeight A ψ φ = ∑_r |⟨ψ, registerSlice A φ r⟩|²`) specializes to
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
* `Cslib.Quantum.norm_sq_sub_le_of_slice_reflect`: slicewise reflection perturbation bound
  `‖G φ - φ‖² ≤ 4 queryWeight A ψ φ`.
* `Cslib.Quantum.exists_querySteps_sq_measureProb_sub_le`: generic single-arity unitary BBBV
  hybrid bound for arbitrary unitary-oracle circuits (including controlled and inverse queries).
* `Cslib.Quantum.exists_querySteps_sq_acceptProb_plantReflection_sub_le`: unitary BBBV hybrid
  bound specialized to planted Householder reflections.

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
  have h1 : (∑ z : Fin n → Bool, reflectMatrix ψ y z * reflectMatrix ψ z x) =
      (if y = x then 1 else 0) - 4 * ψ.ofLp y * star (ψ.ofLp x) +
        4 * ψ.ofLp y * star (ψ.ofLp x) * ∑ z, star (ψ.ofLp z) * ψ.ofLp z := by
    sum_ring [reflectMatrix, mul_sub, sub_mul, mul_ite, ite_mul, mul_one, mul_zero, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, sum_mul_star_self_eq_one hψ]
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
  sum_ring [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    RCLike.star_def]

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

/-! ### Generic single-step unitary perturbation and BBBV hybrid bound -/

private theorem eval_place_controlledGate_apply {n m : ℕ}
    (A : Fin n ↪ Fin m) (c : Fin m) (hc : ∀ i, A i ≠ c)
    (A' : Fin (n + 1) ↪ Fin m) (h0 : A' 0 = c) (hsucc : ∀ i, A' i.succ = A i)
    (G : Gate n) (φ : Qubits m) (z : Fin m → Bool) :
    (unitaryEquiv (place A' (Gate.controlledGate G)) φ).ofLp z =
      if z c = false then φ.ofLp z else (unitaryEquiv (place A G) φ).ofLp z := by
  have hz0 : (z ∘ A') 0 = z c := by simp only [Function.comp_apply, h0]
  have htail (u : Fin m → Bool) : Fin.tail (u ∘ A') = u ∘ A :=
    funext fun i => by simp only [Fin.tail, Function.comp_apply, hsucc]
  have hoff_iff (w : Fin m → Bool) :
      (∀ j, (¬∃ i, A i = j) → z j = w j) ↔
        z c = w c ∧ ∀ j, (¬∃ i, A' i = j) → z j = w j := by
    refine ⟨fun h => ⟨h c fun ⟨i, hi⟩ => hc i hi,
        fun j hj => h j fun ⟨i, hi⟩ => hj ⟨i.succ, (hsucc i).trans hi⟩⟩,
      fun ⟨hzc, hoff⟩ j hj => ?_⟩
    by_cases hjc : j = c
    · exact hjc ▸ hzc
    · refine hoff j fun ⟨i, hi⟩ => ?_
      exact Fin.cases (fun h => hjc (h0.symm.trans h).symm)
        (fun k h => hj ⟨k, (hsucc k).symm.trans h⟩) i hi
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  cases hzc : z c
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single z (fun w _ hwz => ?_) fun hm => absurd (mem_univ z) hm]
    · rw [place_apply, ite_eq_left (fun _ _ => rfl), Gate.controlledGate_apply, hz0, hzc]
      simp
    · rw [place_apply]
      split_ifs with hoff
      · rw [Gate.controlledGate_apply]
        by_cases hwc : (z ∘ A') 0 = (w ∘ A') 0
        · have hw0 : (w ∘ A') 0 = false := by rw [← hwc, hz0, hzc]
          have hneA' : z ∘ A' ≠ w ∘ A' := fun heq => hwz <| funext fun j =>
            if hj : ∃ i, A' i = j then
              let ⟨i, hi⟩ := hj
              hi ▸ (congrFun heq i).symm
            else (hoff j hj).symm
          rw [ite_eq_right (not_not.mpr hwc), ite_eq_left hw0, ite_eq_right hneA', zero_mul]
        · rw [ite_eq_left hwc, zero_mul]
      · rw [zero_mul]
  · simp only [Bool.true_eq_false, ↓reduceIte, unitaryEquiv_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun w _ => congrArg (· * φ.ofLp w) ?_
    rw [place_apply, place_apply]
    split_ifs with hoff' hagree hagree'
    · have hwc : (w ∘ A') 0 = true := by
        simp only [Function.comp_apply, h0, ← ((hoff_iff w).mp hagree).1, hzc]
      rw [Gate.controlledGate_apply, hz0, hzc, hwc, htail, htail]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false]
    · have hne : (z ∘ A') 0 ≠ (w ∘ A') 0 := fun h =>
        hagree ((hoff_iff w).mpr ⟨by simpa only [Function.comp_apply, h0] using h, hoff'⟩)
      rw [Gate.controlledGate_apply, ite_eq_left hne]
    · exact absurd ((hoff_iff w).mp hagree').2 hoff'
    · rfl

private theorem norm_place_controlledGate_sub_le {n m : ℕ}
    (A : Fin n ↪ Fin m) (c : Fin m) (hc : ∀ i, A i ≠ c)
    (A' : Fin (n + 1) ↪ Fin m) (h0 : A' 0 = c) (hsucc : ∀ i, A' i.succ = A i)
    (G : Gate n) (φ : Qubits m) :
    ‖unitaryEquiv (place A' (Gate.controlledGate G)) φ - φ‖ ≤
      ‖unitaryEquiv (place A G) φ - φ‖ := by
  have hsq :
      ‖unitaryEquiv (place A' (Gate.controlledGate G)) φ - φ‖ ^ 2 ≤
        ‖unitaryEquiv (place A G) φ - φ‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun z _ => ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply,
      eval_place_controlledGate_apply A c hc A' h0 hsucc G φ z]
    split_ifs
    · simp only [sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
    · exact le_rfl
  nlinarith [norm_nonneg (unitaryEquiv (place A' (Gate.controlledGate G)) φ - φ),
    norm_nonneg (unitaryEquiv (place A G) φ - φ)]

/-- Single-step perturbation bound for any well-formed unitary-oracle query at arity `r`:
replacing `V r = 1` by an arbitrary unitary `U r` perturbs any state `φ` by at most
`‖(U_r[A] - I) φ‖`, whether the query is uncontrolled or controlled, forward or inverse. -/
private theorem norm_queryStep_sub_le_of_eq_one {m r : ℕ} {V U : UnitaryOracle}
    (hVr : V r = 1) (q : UnitaryOracleQueryCode) (hq : q.WellFormed m)
    (hlen : q.wires.length = r) (φ : Qubits m) :
    ‖(q.toPlacedGate U hq).eval φ - (q.toPlacedGate V hq).eval φ‖ ≤
      ‖unitaryEquiv
          (place ((Fin.castOrderIso hlen).symm.toEmbedding.trans (q.targetEmb hq)) (U r)) φ -
        φ‖ := by
  subst hlen
  have hcoreV : (bif q.inv then (V q.wires.length)⁻¹ else V q.wires.length) = 1 := by
    rw [hVr, inv_one]
    cases q.inv <;> rfl
  have hemb_eq :
      (Fin.castOrderIso rfl).symm.toEmbedding.trans (q.targetEmb hq) = q.targetEmb hq := by
    ext i
    rfl
  rw [hemb_eq]
  have hinv (H : Gate m) : ‖unitaryEquiv H⁻¹ φ - φ‖ = ‖unitaryEquiv H φ - φ‖ := by
    calc ‖unitaryEquiv H⁻¹ φ - φ‖
        = ‖unitaryEquiv H (unitaryEquiv H⁻¹ φ - φ)‖ := (LinearIsometryEquiv.norm_map _ _).symm
      _ = ‖unitaryEquiv H (unitaryEquiv H⁻¹ φ) - unitaryEquiv H φ‖ := by rw [map_sub]
      _ = ‖φ - unitaryEquiv H φ‖ := by rw [← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one]
      _ = ‖unitaryEquiv H φ - φ‖ := norm_sub_rev _ _
  have hdir (A : Fin q.wires.length ↪ Fin m) :
      ‖unitaryEquiv (place A (bif q.inv then (U q.wires.length)⁻¹ else U q.wires.length)) φ - φ‖ =
        ‖unitaryEquiv (place A (U q.wires.length)) φ - φ‖ := by
    cases q.inv
    · rfl
    · dsimp only [cond]
      rw [map_inv, hinv]
  rcases q with ⟨inv, ctrl, wires⟩
  cases ctrl with
  | none =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.eval, PlacedGate.matrix]
    change ‖unitaryEquiv (place (UnitaryOracleQueryCode.targetEmb hq)
        (bif inv then (U wires.length)⁻¹ else U wires.length)) φ -
      unitaryEquiv (place (UnitaryOracleQueryCode.targetEmb hq)
        (bif inv then (V wires.length)⁻¹ else V wires.length)) φ‖ ≤ _
    rw [hcoreV, map_one, unitaryEquiv_one, hdir]
  | some c =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.eval, PlacedGate.matrix]
    change ‖unitaryEquiv (place (UnitaryOracleQueryCode.controlledEmb hq rfl)
        (Gate.controlledGate (bif inv then (U wires.length)⁻¹ else U wires.length))) φ -
      unitaryEquiv (place (UnitaryOracleQueryCode.controlledEmb hq rfl)
        (Gate.controlledGate (bif inv then (V wires.length)⁻¹ else V wires.length))) φ‖ ≤ _
    rw [hcoreV, Gate.controlledGate_one, map_one, unitaryEquiv_one]
    have hc_disj : ∀ i : Fin wires.length,
        UnitaryOracleQueryCode.targetEmb hq i ≠ ⟨c, (hq.2.2 c rfl).1⟩ := fun i hi => by
      have hval : wires[i.val] = c := congrArg Fin.val hi
      exact (hq.2.2 c rfl).2 (hval ▸ List.getElem_mem i.isLt)
    exact (norm_place_controlledGate_sub_le (UnitaryOracleQueryCode.targetEmb hq)
      ⟨c, (hq.2.2 c rfl).1⟩ hc_disj (UnitaryOracleQueryCode.controlledEmb hq rfl)
      (Fin.ext rfl) (fun _ => Fin.ext rfl) _ φ).trans_eq (hdir _)

private theorem exists_querySteps_cons_same {m r : ℕ} {V : UnitaryOracle}
    {g : UnitaryOracleGateCode} {gs : UnitaryOracleCircuit} {pg : PlacedGate m}
    (hcnt : UnitaryOracleCircuit.queryCountAt r (g :: gs) = UnitaryOracleCircuit.queryCountAt r gs)
    (hpgV : g.toPlacedGate? m V = some pg)
    (hpgU : ∀ U : UnitaryOracle, (∀ k, k ≠ r → U k = V k) → g.toPlacedGate? m U = some pg)
    {φ₀ : Qubits m}
    {A : Fin (UnitaryOracleCircuit.queryCountAt r gs) → (Fin r ↪ Fin m)}
    {φ : Fin (UnitaryOracleCircuit.queryCountAt r gs) → Qubits m}
    (hnorm : ∀ t, ‖φ t‖ = 1)
    (hbound : ∀ (U : UnitaryOracle), (∀ k, k ≠ r → U k = V k) →
      ‖(UnitaryOracleCircuit.toCircuit m U gs).eval (pg.eval φ₀) -
          (UnitaryOracleCircuit.toCircuit m V gs).eval (pg.eval φ₀)‖ ≤
        ∑ t : Fin (UnitaryOracleCircuit.queryCountAt r gs),
          ‖unitaryEquiv (place (A t) (U r)) (φ t) - φ t‖) :
    ∃ (A' : Fin (UnitaryOracleCircuit.queryCountAt r (g :: gs)) → (Fin r ↪ Fin m))
      (φ' : Fin (UnitaryOracleCircuit.queryCountAt r (g :: gs)) → Qubits m),
      (∀ t, ‖φ' t‖ = 1) ∧
      ∀ (U : UnitaryOracle), (∀ k, k ≠ r → U k = V k) →
        ‖(UnitaryOracleCircuit.toCircuit m U (g :: gs)).eval φ₀ -
            (UnitaryOracleCircuit.toCircuit m V (g :: gs)).eval φ₀‖ ≤
          ∑ t : Fin (UnitaryOracleCircuit.queryCountAt r (g :: gs)),
            ‖unitaryEquiv (place (A' t) (U r)) (φ' t) - φ' t‖ := by
  refine ⟨fun t => A (Fin.cast hcnt t), fun t => φ (Fin.cast hcnt t), fun t => hnorm _,
    fun U hUV => ?_⟩
  simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, hpgU U hUV, hpgV,
    Circuit.eval_cons]
  exact (hbound U hUV).trans_eq
    (Fintype.sum_equiv (Fin.castOrderIso hcnt).toEquiv _ _ fun _ => rfl).symm

/-- **Generic unitary BBBV hybrid telescope**: along any well-formed unitary-oracle circuit
`codes` on `m` qubits making `T = codes.queryCountAt r` queries at arity `r`, there exist `T` wire
embeddings `A` and `T` unit states `φ` along the base `V`-trajectory (`V r = 1`, independent of
`U`) such that for every unitary oracle `U` agreeing with `V` off arity `r`,
`‖C^U φ₀ - C^V φ₀‖ ≤ ∑_t ‖(U_r[A_t] - I) φ_t‖`. -/
private theorem exists_querySteps_norm_eval_sub_le {m r : ℕ} {V : UnitaryOracle}
    (hVr : V r = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed m)
    (φ₀ : Qubits m) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (A : Fin (UnitaryOracleCircuit.queryCountAt r codes) → (Fin r ↪ Fin m))
      (φ : Fin (UnitaryOracleCircuit.queryCountAt r codes) → Qubits m),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (U : UnitaryOracle), (∀ k, k ≠ r → U k = V k) →
        ‖(UnitaryOracleCircuit.toCircuit m U codes).eval φ₀ -
            (UnitaryOracleCircuit.toCircuit m V codes).eval φ₀‖ ≤
          ∑ t : Fin (UnitaryOracleCircuit.queryCountAt r codes),
            ‖unitaryEquiv (place (A t) (U r)) (φ t) - φ t‖ := by
  induction codes generalizing φ₀ with
  | nil =>
    have h0 : UnitaryOracleCircuit.queryCountAt r [] = 0 := rfl
    refine ⟨fun t => Fin.elim0 (Fin.cast h0 t), fun t => Fin.elim0 (Fin.cast h0 t),
      fun t => Fin.elim0 (Fin.cast h0 t), fun U _ => ?_⟩
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil, sub_self,
      norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  | cons g gs ih =>
    have hg : g.WellFormed m := hcodes g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed m := fun g' hg' => hcodes g' (List.mem_cons_of_mem _ hg')
    cases g with
    | gate c =>
      have hcnt : UnitaryOracleCircuit.queryCountAt r (.gate c :: gs) =
          UnitaryOracleCircuit.queryCountAt r gs := by
        simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt]
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
        (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hg)
      obtain ⟨A, φ, hnorm, hbound⟩ :=
        ih hgs (pg.eval φ₀) (by rw [LinearIsometryEquiv.norm_map, hφ₀])
      exact exists_querySteps_cons_same hcnt hpg (fun _ _ => hpg) hnorm hbound
    | query q =>
      have hq : q.WellFormed m := hg
      set pgV := q.toPlacedGate V hq
      obtain ⟨Arest, φrest, hnorm, hbound⟩ :=
        ih hgs (pgV.eval φ₀) (by rw [LinearIsometryEquiv.norm_map, hφ₀])
      by_cases hlen : q.wires.length = r
      · have hcnt : UnitaryOracleCircuit.queryCountAt r (.query q :: gs) =
            UnitaryOracleCircuit.queryCountAt r gs + 1 := by
          simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt, hlen]
        let A₀ : Fin r ↪ Fin m :=
          (Fin.castOrderIso hlen).symm.toEmbedding.trans (q.targetEmb hq)
        let Aall : Fin (UnitaryOracleCircuit.queryCountAt r gs + 1) → _ := Fin.cases A₀ Arest
        let φall : Fin (UnitaryOracleCircuit.queryCountAt r gs + 1) → _ := Fin.cases φ₀ φrest
        refine ⟨fun t => Aall (Fin.cast hcnt t), fun t => φall (Fin.cast hcnt t),
          fun t => Fin.cases (motive := fun s => ‖φall s‖ = 1) hφ₀ hnorm (Fin.cast hcnt t),
          fun U hUV => ?_⟩
        dsimp only
        rw [show (UnitaryOracleCircuit.toCircuit m U (.query q :: gs)).eval φ₀ =
              (UnitaryOracleCircuit.toCircuit m U gs).eval ((q.toPlacedGate U hq).eval φ₀) from by
            rw [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
              UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq]
            exact Circuit.eval_cons _ _ _,
          show (UnitaryOracleCircuit.toCircuit m V (.query q :: gs)).eval φ₀ =
              (UnitaryOracleCircuit.toCircuit m V gs).eval (pgV.eval φ₀) from by
            rw [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
              UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq]
            exact Circuit.eval_cons _ _ _,
          Fintype.sum_equiv (Fin.castOrderIso hcnt).toEquiv
            (fun t =>
              ‖unitaryEquiv (place (Aall (Fin.cast hcnt t)) (U r)) (φall (Fin.cast hcnt t)) -
                φall (Fin.cast hcnt t)‖)
            (fun s => ‖unitaryEquiv (place (Aall s) (U r)) (φall s) - φall s‖) fun _ => rfl,
          Fin.sum_univ_succ]
        have htri := norm_sub_le_norm_sub_add_norm_sub
          ((UnitaryOracleCircuit.toCircuit m U gs).eval ((q.toPlacedGate U hq).eval φ₀))
          ((UnitaryOracleCircuit.toCircuit m U gs).eval (pgV.eval φ₀))
          ((UnitaryOracleCircuit.toCircuit m V gs).eval (pgV.eval φ₀))
        rw [← map_sub, LinearIsometryEquiv.norm_map] at htri
        exact htri.trans (add_le_add
          (norm_queryStep_sub_le_of_eq_one hVr q hq hlen φ₀) (hbound U hUV))
      · have hcnt : UnitaryOracleCircuit.queryCountAt r (.query q :: gs) =
            UnitaryOracleCircuit.queryCountAt r gs := by
          simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt, hlen]
        exact exists_querySteps_cons_same hcnt
          (by simp [UnitaryOracleGateCode.toPlacedGate?, hq, pgV])
          (fun U hUV => by
            simp only [UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq, pgV,
              UnitaryOracleQueryCode.toPlacedGate, hUV _ hlen])
          hnorm hbound

/-- **Generic single-arity unitary BBBV hybrid bound**: along any well-formed unitary-oracle
circuit `codes` on `m` qubits making `T = codes.queryCountAt r` queries at arity `r`, there exist
`T` wire embeddings `A` and unit states `φ` along the base `V`-trajectory (`V r = 1`, independent
of `U` and `S`) such that for every unitary oracle `U` agreeing with `V` off arity `r` and every
measurement event `S`,
`(p_U(S) - p_V(S))² ≤ T ∑_{t : Fin T} ‖(U_r[A_t] - I) φ_t‖²`
[Bennett, Bernstein, Brassard and Vazirani][BBBV1997], Theorem 3.3. -/
theorem exists_querySteps_sq_measureProb_sub_le {m r : ℕ} {V : UnitaryOracle}
    (hVr : V r = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed m)
    (φ₀ : Qubits m) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (A : Fin (UnitaryOracleCircuit.queryCountAt r codes) → (Fin r ↪ Fin m))
      (φ : Fin (UnitaryOracleCircuit.queryCountAt r codes) → Qubits m),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (U : UnitaryOracle), (∀ k, k ≠ r → U k = V k) →
        ∀ (S : Finset (Fin m → Bool)),
          (measureProb ((UnitaryOracleCircuit.toCircuit m U codes).eval φ₀) S -
              measureProb ((UnitaryOracleCircuit.toCircuit m V codes).eval φ₀) S) ^ 2 ≤
            (UnitaryOracleCircuit.queryCountAt r codes : ℝ) *
              ∑ t : Fin (UnitaryOracleCircuit.queryCountAt r codes),
                ‖unitaryEquiv (place (A t) (U r)) (φ t) - φ t‖ ^ 2 := by
  obtain ⟨A, φ, hnorm, hbound⟩ :=
    exists_querySteps_norm_eval_sub_le hVr codes hcodes φ₀ hφ₀
  refine ⟨A, φ, hnorm, fun U hUV S => ?_⟩
  have hn1 : ‖(UnitaryOracleCircuit.toCircuit m U codes).eval φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hφ₀]
  have hn2 : ‖(UnitaryOracleCircuit.toCircuit m V codes).eval φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hφ₀]
  have hle := (abs_measureProb_sub_le_norm_sub hn1 hn2 S).trans (hbound U hUV)
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (univ : Finset (Fin (UnitaryOracleCircuit.queryCountAt r codes))))
    (f := fun t => ‖unitaryEquiv (place (A t) (U r)) (φ t) - φ t‖)
  simp only [card_univ, Fintype.card_fin] at hcs
  calc
    (measureProb ((UnitaryOracleCircuit.toCircuit m U codes).eval φ₀) S -
        measureProb ((UnitaryOracleCircuit.toCircuit m V codes).eval φ₀) S) ^ 2
      = |measureProb ((UnitaryOracleCircuit.toCircuit m U codes).eval φ₀) S -
          measureProb ((UnitaryOracleCircuit.toCircuit m V codes).eval φ₀) S| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (∑ t : Fin (UnitaryOracleCircuit.queryCountAt r codes),
          ‖unitaryEquiv (place (A t) (U r)) (φ t) - φ t‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ ≤ (UnitaryOracleCircuit.queryCountAt r codes : ℝ) *
          ∑ t : Fin (UnitaryOracleCircuit.queryCountAt r codes),
            ‖unitaryEquiv (place (A t) (U r)) (φ t) - φ t‖ ^ 2 := hcs

/-! ### Slice-reflection perturbation and planted-reflection specialization -/

/-- Any `W`-qubit unitary `G` that is block-diagonal off `At` and acts on each `At`-slice `r` as
`reflectGate ψ hψ` when `P r` holds and as the identity otherwise satisfies
`‖G φ - φ‖² ≤ 4 * queryWeight At ψ φ`. -/
theorem norm_sq_sub_le_of_slice_reflect {n W : ℕ} (At : Fin n ↪ Fin W)
    (G : Gate W) (P : ({j // ¬∃ i, At i = j} → Bool) → Prop) [DecidablePred P]
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (φ : Qubits W)
    (hoff : ∀ (z z' : Fin n → Bool) (r r' : {j // ¬∃ i, At i = j} → Bool), r ≠ r' →
      (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (z', r')) = 0)
    (hdiag : ∀ (z z' : Fin n → Bool) (r : {j // ¬∃ i, At i = j} → Bool),
      (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (z', r)) =
        if P r then (reflectGate ψ hψ : Matrix _ _ ℂ) z z' else if z = z' then 1 else 0) :
    ‖unitaryEquiv G φ - φ‖ ^ 2 ≤ 4 * queryWeight At ψ φ := by
  have hpoint (z : Fin n → Bool) (r : {j // ¬∃ i, At i = j} → Bool) :
      ((unitaryEquiv G φ - φ).ofLp ((splitEquiv At).symm (z, r))) =
        if P r then -(2 * inner ℂ ψ (registerSlice At φ r)) * ψ.ofLp z else 0 := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, mulVec, dotProduct,
      ← Fintype.sum_equiv (splitEquiv At).symm
        (fun p => (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm p) *
          φ.ofLp ((splitEquiv At).symm p))
        _ (fun _ => rfl), Fintype.sum_prod_type]
    have hsum :
        ∑ z' : Fin n → Bool, ∑ r' : {j // ¬∃ i, At i = j} → Bool,
            (G : Matrix _ _ ℂ) ((splitEquiv At).symm (z, r)) ((splitEquiv At).symm (z', r')) *
              φ.ofLp ((splitEquiv At).symm (z', r')) =
          ∑ z' : Fin n → Bool,
            (if P r then (reflectGate ψ hψ : Matrix _ _ ℂ) z z' else if z = z' then 1 else 0) *
              (registerSlice At φ r).ofLp z' := by
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [Finset.sum_eq_single r (fun r' _ hr' => by rw [hoff z z' r r' hr'.symm, zero_mul])
        (fun hm => absurd (mem_univ r) hm), hdiag z z' r]
      rfl
    rw [hsum]
    by_cases hP : P r
    · simp only [hP, ↓reduceIte]
      have hact := congrArg (fun v : Qubits n => v.ofLp z)
        (unitaryEquiv_reflectGate ψ hψ (registerSlice At φ r))
      simp only [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hact
      rw [hact, registerSlice_apply]
      ring
    · simp only [hP, ↓reduceIte]
      rw [Finset.sum_eq_single z (fun z' _ hz' => by simp [Ne.symm hz'])
        (fun hm => absurd (mem_univ z) hm)]
      simp only [↓reduceIte, one_mul, registerSlice_apply]
      exact sub_self _
  rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_equiv (splitEquiv At).symm
    (fun p => ‖(unitaryEquiv G φ - φ).ofLp ((splitEquiv At).symm p)‖ ^ 2) _ (fun _ => rfl),
    Fintype.sum_prod_type_right, queryWeight, Finset.mul_sum]
  simp_rw [hpoint]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hP : P r
  · simp only [hP, ↓reduceIte]
    have hsum_sq :
        ∑ z : Fin n → Bool, ‖-(2 * inner ℂ ψ (registerSlice At φ r)) * ψ.ofLp z‖ ^ 2 =
          (4 * ‖inner ℂ ψ (registerSlice At φ r)‖ ^ 2) * ∑ z : Fin n → Bool, ‖ψ.ofLp z‖ ^ 2 := by
      sum_ring [norm_mul, norm_neg, Complex.norm_ofNat, mul_pow]
    rw [hsum_sq, ← EuclideanSpace.norm_sq_eq, hψ, one_pow, mul_one]
  · simp only [hP, ↓reduceIte, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    positivity

private theorem norm_place_reflectGate_sub_sq_le {n m : ℕ} (A : Fin n ↪ Fin m) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) (φ : Qubits m) :
    ‖unitaryEquiv (place A (reflectGate ψ hψ)) φ - φ‖ ^ 2 ≤ 4 * queryWeight A ψ φ := by
  refine norm_sq_sub_le_of_slice_reflect A (place A (reflectGate ψ hψ)) (fun _ => True) ψ hψ φ
    (fun z z' r r' hrr' => ?_) (fun z z' r => ?_)
  · rw [place_apply, ite_eq_right]
    intro hall
    apply hrr'
    funext j
    have h := hall j.val j.property
    rwa [splitEquiv_symm_apply_of_not A z r j.val j.property,
      splitEquiv_symm_apply_of_not A z' r' j.val j.property] at h
  · have hagree : ∀ j, (¬∃ i, A i = j) →
        (splitEquiv A).symm (z, r) j = (splitEquiv A).symm (z', r) j := fun j hj => by
      rw [splitEquiv_symm_apply_of_not A z r j hj, splitEquiv_symm_apply_of_not A z' r j hj]
    have hcomp1 : (splitEquiv A).symm (z, r) ∘ A = z :=
      funext fun i => splitEquiv_symm_apply_wire A z r i
    have hcomp2 : (splitEquiv A).symm (z', r) ∘ A = z' :=
      funext fun i => splitEquiv_symm_apply_wire A z' r i
    rw [place_apply, ite_eq_left hagree, hcomp1, hcomp2, ite_true]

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
    exists_querySteps_sq_measureProb_sub_le hVn codes hcodes φ₀ hφ₀
  refine ⟨A, φ, hnorm, fun ψ hψ => ?_⟩
  refine (hbound (plantReflection V n ψ hψ) (fun _ hk => plantReflection_ne V ψ hψ hk)
    (accepting m)).trans ?_
  rw [mul_comm (4 : ℝ), mul_assoc]
  gcongr
  rw [Finset.mul_sum]
  gcongr with t
  rw [plantReflection_self]
  exact norm_place_reflectGate_sub_sq_le (A t) ψ hψ (φ t)

end Cslib.Quantum
