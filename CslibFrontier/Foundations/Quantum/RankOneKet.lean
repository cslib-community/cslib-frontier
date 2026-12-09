/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-one product operators and unitary action on computational basis kets

Generic helpers for rank-one product operators and unitary action on computational basis kets:

1. **Complex amplitude norm identity (`star_mul_self_eq_norm_sq`):**
   `star z * z = (‖z‖ : ℂ) ^ 2`.
2. **Unitary action on computational basis kets (`unitaryEquiv_ket_apply`):**
   `(unitaryEquiv U (ket w)).ofLp z = (U : Matrix ι ι ℂ) z w`.
3. **Product rank-1 operators (`prodRank1Matrix`):**
   `⊗_{q ∈ S} |v_q⟩⟨v_q| ⊗ I_{Sᶜ}` on `N` qubits, together with its off-support-guarded entry
   formula (`prodRank1Matrix_apply_eq_ite`), Hermiticity (`prodRank1Matrix_conjTranspose`), and
   idempotence for unit wire vectors (`prodRank1Matrix_mul_self`).

## Main definitions

* `Cslib.Quantum.prodRank1WireEntry`, `Cslib.Quantum.prodRank1Matrix`:
  single-wire entry and `N`-qubit matrix of `⊗_{q ∈ S} |v_q⟩⟨v_q| ⊗ I_{Sᶜ}`.

## Main results

* `Cslib.Quantum.star_mul_self_eq_norm_sq`: `star z * z = (‖z‖ : ℂ) ^ 2`.
* `Cslib.Quantum.unitaryEquiv_ket_apply`: unitary action on `ket w` recovers column `w`.
* `Cslib.Quantum.prodRank1Matrix_apply_eq_ite`: off-support-guarded entry formula.
* `Cslib.Quantum.prodRank1Matrix_conjTranspose`: `prodRank1Matrix` is Hermitian.
* `Cslib.Quantum.prodRank1Matrix_mul_self`: `prodRank1Matrix` is idempotent on unit wire vectors.

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* [NielsenChuang2010].
-/

public section

namespace Cslib.Quantum

open Matrix Finset

/-- Algebraic identity `star z * z = (‖z‖ : ℂ) ^ 2` for complex amplitudes. -/
theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ : ℂ) ^ 2) := by
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Action of a unitary operator on a computational basis state `ket w` recovers column `w`. -/
theorem unitaryEquiv_ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (w z : ι) :
    (unitaryEquiv U (ket w)).ofLp z = (U : Matrix ι ι ℂ) z w := by
  simp [unitaryEquiv_apply, mulVec, dotProduct]

/-! ### Product rank-1 operators `⊗_{q ∈ S} |v_q⟩⟨v_q| ⊗ I_{Sᶜ}` -/

/-- Single-qubit matrix entry of `⊗_{q ∈ S} |v_q⟩⟨v_q| ⊗ I_{Sᶜ}` on wire `q`. -/
@[expose] noncomputable def prodRank1WireEntry {N : ℕ} (S : Finset (Fin N))
    (v : Fin N → Bool → ℂ) (q : Fin N) (y x : Bool) : ℂ :=
  if q ∈ S then v q y * star (v q x) else if y = x then 1 else 0

/-- The `N`-qubit product rank-1 operator `⊗_{q ∈ S} |v_q⟩⟨v_q| ⊗ I_{Sᶜ}`, shared by
`Rank1ControlledPhase.projMatrix` and `ProductProj.matrix`. -/
@[expose] noncomputable def prodRank1Matrix {N : ℕ} (S : Finset (Fin N))
    (v : Fin N → Bool → ℂ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fun y x => ∏ q : Fin N, prodRank1WireEntry S v q (y q) (x q)

/-- Off-support-guarded entry formula for `prodRank1Matrix`. -/
theorem prodRank1Matrix_apply_eq_ite {N : ℕ} (S : Finset (Fin N)) (v : Fin N → Bool → ℂ)
    (y x : Fin N → Bool) :
    prodRank1Matrix S v y x =
      if ∀ q, q ∉ S → y q = x q then
        (∏ q ∈ S, v q (y q)) * star (∏ q ∈ S, v q (x q))
      else 0 := by
  simp only [prodRank1Matrix]
  rw [← Finset.prod_mul_prod_compl S]
  have hS : ∏ q ∈ S, prodRank1WireEntry S v q (y q) (x q) =
      (∏ q ∈ S, v q (y q)) * star (∏ q ∈ S, v q (x q)) := by
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q hq => by simp [prodRank1WireEntry, hq]
  have hSc : ∏ q ∈ Sᶜ, prodRank1WireEntry S v q (y q) (x q) =
      if ∀ q, q ∉ S → y q = x q then 1 else 0 := by
    by_cases hall : ∀ q, q ∉ S → y q = x q
    · rw [ite_eq_left hall]
      refine Finset.prod_eq_one fun q hq => ?_
      have hq' : q ∉ S := Finset.mem_compl.mp hq
      simp [prodRank1WireEntry, hq', hall q hq']
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨q, hq, hne⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_compl.mpr hq) ?_
      simp [prodRank1WireEntry, hq, hne]
  rw [hS, hSc]
  split_ifs <;> simp

/-- Every `prodRank1Matrix` is Hermitian (`(prodRank1Matrix S v)ᴴ = prodRank1Matrix S v`). -/
theorem prodRank1Matrix_conjTranspose {N : ℕ} (S : Finset (Fin N)) (v : Fin N → Bool → ℂ) :
    (prodRank1Matrix S v)ᴴ = prodRank1Matrix S v := by
  ext y x
  simp only [Matrix.conjTranspose_apply, prodRank1Matrix, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : q ∈ S
  · simp [prodRank1WireEntry, hq, star_mul', mul_comm]
  · by_cases hyx : x q = y q
    · simp [prodRank1WireEntry, hq, hyx]
    · simp [prodRank1WireEntry, hq, hyx, Ne.symm hyx]

/-- Whenever every wire vector `v q` (`q ∈ S`) has unit norm, `prodRank1Matrix S v` is
idempotent. -/
theorem prodRank1Matrix_mul_self {N : ℕ} (S : Finset (Fin N)) (v : Fin N → Bool → ℂ)
    (hv : ∀ q ∈ S, ‖v q false‖ ^ 2 + ‖v q true‖ ^ 2 = 1) :
    prodRank1Matrix S v * prodRank1Matrix S v = prodRank1Matrix S v := by
  ext y x
  rw [Matrix.mul_apply]
  simp_rw [prodRank1Matrix, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun q b =>
    prodRank1WireEntry S v q (y q) b * prodRank1WireEntry S v q b (x q))]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Fintype.sum_bool]
  by_cases hq : q ∈ S
  · have hnorm : star (v q true) * v q true + star (v q false) * v q false = 1 := by
      rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq]
      have h1 : ‖v q true‖ ^ 2 + ‖v q false‖ ^ 2 = 1 := by linarith [hv q hq]
      exact_mod_cast h1
    simp only [prodRank1WireEntry, hq, ↓reduceIte]
    calc v q (y q) * star (v q true) * (v q true * star (v q (x q))) +
          v q (y q) * star (v q false) * (v q false * star (v q (x q)))
        = v q (y q) * star (v q (x q)) *
            (star (v q true) * v q true + star (v q false) * v q false) := by ring
      _ = v q (y q) * star (v q (x q)) := by rw [hnorm, mul_one]
  · simp only [prodRank1WireEntry, hq, ↓reduceIte]
    cases y q <;> cases x q <;> simp

end Cslib.Quantum
