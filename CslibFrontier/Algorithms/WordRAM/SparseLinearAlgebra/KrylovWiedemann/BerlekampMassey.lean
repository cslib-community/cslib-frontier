/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Subroutines

import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.Ring

/-!
# Pure and Word-RAM Degree-Adaptive Berlekamp–Massey Synthesis

Internal Berlekamp–Massey development for `Cslib.Algorithms.WordRAM.SparseLinearAlgebra`:

1. **Pure field algebra (`PureBM`):** formalizes Massey's length-change lemma (`massey_lemma`),
   the functional Berlekamp–Massey recurrence (`bmRun`), polynomial reversal (`revPoly`), and
   exact minimal-polynomial recovery (`bmRun_recovers_minpoly`) over an arbitrary field `K`.
2. **Word-RAM realization (`WordRAMBM`):** compiles `berlekampMasseyCode : Code .standard 21` and
   certifies its degree-adaptive instruction bound `O((d + 1) M + d log p)` via the potential
   `bmStepCost` and loop invariant `BMStateInv`.

Imported privately by `PolyEval`, `ProjectedStep`, and `AdaptiveSolver` so none of these internal
declarations enter `KrylovWiedemann`'s public API.

## Main definitions

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal.revPoly`: degree-`L` polynomial reversal.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal.berlekampMasseyCode`: Word-RAM
  Berlekamp–Massey subroutine over `ZMod p`.

## Implementation notes

* `BMRecovery` and `BMStateInv` are `Prop`-valued `structure`s with named fields, replacing
  positional conjunction chains in the amortized cost bound and outer-loop execution proofs.
* `revPoly_pred_revPoly` provides the normal form
  `revPoly (h.natDegree - 1) (revPoly h.natDegree h) = h.divX` used by both solvers' Horner
  evaluators.
* All `Code` definitions are marked `@[expose]` so kernel reduction (`decide +kernel`) in
  `ProjectedStep` and `AdaptiveSolver` can verify `¬ReadsWidth` and `IsRandFree`.

## References

* [J. L. Massey, *Shift-register synthesis and BCH decoding*][Massey1969]
* [E. R. Berlekamp, *Algebraic Coding Theory*][Berlekamp1968]
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal

open Cslib.WordRAM Matrix Polynomial
open Cslib.Algorithms.WordRAM.SparseLinearAlgebra

/-! ## Scalar Krylov projection recurrence lemmas -/

/-- `minpolyVec A b` annihilates the projected scalar sequence `k ↦ u ⬝ᵥ ((A ^ k) *ᵥ b)`. -/
theorem aeval_shift_proj_minpolyVec {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b u : Fin n → K) :
    Polynomial.aeval Cslib.LinearRecurringSeq.shift (minpolyVec A b)
      (fun k => u ⬝ᵥ ((A ^ k) *ᵥ b)) = 0 := funext fun _ => by
  rw [Cslib.LinearRecurringSeq.aeval_shift_apply, annihilatesSeq_of_mul_vec,
    aeval_minpolyVec_mulVec, mulVec_zero, dotProduct_zero]
  rfl

/-- If `u` is Krylov-separating for `(A, b)`, the minimal polynomial of the projected scalar
sequence equals `minpolyVec A b`. -/
theorem eq_minpolyVec_of_isKrylovSeparating {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {b u : Fin n → K} {h : K[X]}
    (hmon : h.Monic)
    (hmin : ∀ g : K[X], h ∣ g ↔
      Polynomial.aeval Cslib.LinearRecurringSeq.shift g (fun k => u ⬝ᵥ ((A ^ k) *ᵥ b)) = 0)
    (hsep : IsKrylovSeparating A b u) :
    h = minpolyVec A b :=
  Polynomial.eq_of_monic_of_associated hmon (minpolyVec_monic A b)
    (associated_of_dvd_dvd
      ((hmin _).mpr (aeval_shift_proj_minpolyVec A b u))
      ((aeval_mulVec_eq_zero_iff A b h).mp
        (hsep h fun k _ => by
          have hk := congr_fun ((hmin h).mp dvd_rfl) k
          simpa [Cslib.LinearRecurringSeq.aeval_shift_apply] using hk)))

/-! ## Pure Berlekamp–Massey algebra over a field -/

section PureBM

variable {K : Type*} [Field K]

private def bmDisc (s : ℕ → K) (C : K[X]) (L k : ℕ) : K :=
  ∑ j ∈ Finset.range (L + 1), C.coeff j * s (k - j)

private structure GeneratesPrefix (s : ℕ → K) (N L : ℕ) (C : K[X]) : Prop where
  coeff_zero : C.coeff 0 = 1
  deg_le : C.natDegree ≤ L
  ann : ∀ k, L ≤ k → k < N → bmDisc s C L k = 0

private theorem massey_lemma {s : ℕ → K} {N L₁ L₂ : ℕ} {C₁ C₂ : K[X]}
    (h₁ : GeneratesPrefix s N L₁ C₁) (hdisc : bmDisc s C₁ L₁ N ≠ 0)
    (h₂ : GeneratesPrefix s (N + 1) L₂ C₂) : N + 1 ≤ L₁ + L₂ := by
  by_contra hlt
  push Not at hlt
  apply hdisc
  have hdouble : (∑ i ∈ Finset.range (L₁ + 1), ∑ j ∈ Finset.range (L₂ + 1),
      C₁.coeff i * C₂.coeff j * s (N - i - j)) = 0 := Finset.sum_eq_zero fun i hi => by
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      (∑ j ∈ Finset.range (L₂ + 1), C₁.coeff i * C₂.coeff j * s (N - i - j))
          = C₁.coeff i * bmDisc s C₂ L₂ (N - i) := by
            rw [bmDisc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [h₂.ann (N - i) (by omega) (by omega), mul_zero]
  rw [Finset.sum_comm, Finset.sum_range_succ'] at hdouble
  have htail : (∑ j ∈ Finset.range L₂, ∑ i ∈ Finset.range (L₁ + 1),
      C₁.coeff i * C₂.coeff (j + 1) * s (N - i - (j + 1))) = 0 := Finset.sum_eq_zero fun j hj => by
    have hj' := Finset.mem_range.mp hj
    calc
      (∑ i ∈ Finset.range (L₁ + 1), C₁.coeff i * C₂.coeff (j + 1) * s (N - i - (j + 1)))
          = C₂.coeff (j + 1) * bmDisc s C₁ L₁ (N - (j + 1)) := by
            rw [bmDisc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by
              rw [Nat.sub_right_comm]
              ring
      _ = 0 := by rw [h₁.ann (N - (j + 1)) (by omega) (by omega), mul_zero]
  rw [htail, zero_add, h₂.coeff_zero] at hdouble
  simpa [bmDisc] using hdouble

private structure BMState (K : Type*) [Field K] where
  C : K[X]
  B : K[X]
  L : ℕ
  degB : ℕ
  shift : ℕ
  bPrev : K

private noncomputable def bmInit (K : Type*) [Field K] : BMState K := ⟨1, 1, 0, 0, 1, 1⟩

private noncomputable def bmStep [DecidableEq K] (s : ℕ → K) (N : ℕ) (st : BMState K) :
    BMState K :=
  let Δ := bmDisc s st.C st.L N
  if Δ = 0 then { st with shift := st.shift + 1 }
  else
    let C' := st.C - C (Δ * st.bPrev⁻¹) * X ^ st.shift * st.B
    if 2 * st.L ≤ N then
      { C := C', B := st.C, L := N + 1 - st.L, degB := st.L, shift := 1, bPrev := Δ }
    else { st with C := C', shift := st.shift + 1 }

private noncomputable def bmRun [DecidableEq K] (s : ℕ → K) : ℕ → BMState K
  | 0 => bmInit K
  | N + 1 => bmStep s N (bmRun s N)

private structure BMInv (s : ℕ → K) (N : ℕ) (st : BMState K) : Prop where
  gen : GeneratesPrefix s N st.L st.C
  bPrev_ne : st.bPrev ≠ 0
  B_c0 : st.B.coeff 0 = 1
  B_deg : st.B.natDegree ≤ st.degB
  shift_pos : 1 ≤ st.shift
  prev : (st.L = 0 ∧ st.B = 1 ∧ st.degB = 0 ∧ st.shift = N + 1 ∧ st.bPrev = 1) ∨
    (0 < st.L ∧ st.shift ≤ N ∧ st.L = (N - st.shift) + 1 - st.degB ∧
      2 * st.degB ≤ N - st.shift ∧ GeneratesPrefix s (N - st.shift) st.degB st.B ∧
      bmDisc s st.B st.degB (N - st.shift) = st.bPrev)
  minimal : ∀ L' C', GeneratesPrefix s N L' C' → st.L ≤ L'

private theorem bmDisc_eq_of_deg_le {s : ℕ → K} {P : K[X]} {d L k : ℕ}
    (hdeg : P.natDegree ≤ d) (hdL : d ≤ L) : bmDisc s P L k = bmDisc s P d k := by
  unfold bmDisc
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdL)) fun j _ hnot => ?_
  have hgt : d < j := by
    simp only [Finset.mem_range] at hnot
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt), zero_mul]

private theorem bmDisc_sub_shift {s : ℕ → K} {P Q : K[X]} {c : K} {sh L degQ k : ℕ}
    (hQ : Q.natDegree ≤ degQ) (hsh : sh + degQ ≤ L) :
    bmDisc s (P - C c * X ^ sh * Q) L k = bmDisc s P L k - c * bmDisc s Q degQ (k - sh) := by
  have hcoeff : ∀ j : ℕ, (P - C c * X ^ sh * Q).coeff j =
      P.coeff j - if sh ≤ j then c * Q.coeff (j - sh) else 0 := fun j => by
    rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs <;> ring
  unfold bmDisc
  simp_rw [hcoeff, sub_mul, Finset.sum_sub_distrib]
  congr 1
  have himg : ((Finset.range (degQ + 1)).image (sh + ·)) ⊆ Finset.range (L + 1) := fun j hj => by
    rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
    have := Finset.mem_range.mp hr
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset himg]
  · rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [Nat.sub_add_eq]
    ring
  · intro j _ hnot
    by_cases hle : sh ≤ j
    · have hgt : degQ < j - sh := by
        by_contra hle'
        exact hnot (Finset.mem_image.mpr ⟨j - sh, Finset.mem_range.mpr (by omega), by omega⟩)
      simp only [hle, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hgt), mul_zero, zero_mul]
    · simp only [hle, ↓reduceIte, zero_mul]

private theorem bmInv_init (s : ℕ → K) : BMInv s 0 (bmInit K) :=
  ⟨⟨by simp [bmInit], by simp [bmInit], fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩,
   one_ne_zero, by simp [bmInit], by simp [bmInit], le_rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩,
   fun _ _ _ => Nat.zero_le _⟩

private theorem bmInv_step [DecidableEq K] {s : ℕ → K} {N : ℕ} {st : BMState K}
    (h : BMInv s N st) : BMInv s (N + 1) (bmStep s N st) := by
  unfold bmStep
  set Δ := bmDisc s st.C st.L N
  by_cases hΔ : Δ = 0
  -- Case 1: zero discrepancy — keep `C` and `L`, increment `shift`.
  · simp only [hΔ, ↓reduceIte]
    refine
      { gen :=
          { coeff_zero := h.gen.coeff_zero
            deg_le := h.gen.deg_le
            ann := fun k hLk hk => by
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
              · exact h.gen.ann k hLk hlt
              · exact hΔ }
        bPrev_ne := h.bPrev_ne
        B_c0 := h.B_c0
        B_deg := h.B_deg
        shift_pos := by
          dsimp only
          exact Nat.le_succ_of_le h.shift_pos
        prev := by
          dsimp only
          rcases h.prev with ⟨hL, hB, hdegB, hsh, hbp⟩ | ⟨hL, hsh, hLeq, h2, hgenB, hdiscB⟩
          · exact Or.inl ⟨hL, hB, hdegB, by omega, hbp⟩
          · have hsub : N + 1 - (st.shift + 1) = N - st.shift := by omega
            exact Or.inr ⟨hL, by omega, hsub ▸ hLeq, hsub ▸ h2, hsub ▸ hgenB, hsub ▸ hdiscB⟩
        minimal := fun L' C' hgen' => h.minimal L' C'
          ⟨hgen'.coeff_zero, hgen'.deg_le, fun k hLk hk => hgen'.ann k hLk (Nat.lt_succ_of_lt hk)⟩ }
  -- Case 2: nonzero discrepancy — cancel `Δ` using shifted `B`, updating `L` if `2 * L ≤ N`.
  · simp only [hΔ, ↓reduceIte]
    set coef : K := Δ * st.bPrev⁻¹
    set C' : K[X] := st.C - C coef * X ^ st.shift * st.B
    have hC'_c0 : C'.coeff 0 = 1 := by
      have hsh_pos := h.shift_pos
      simp only [C', Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul']
      simp [show ¬ st.shift ≤ 0 by omega, h.gen.coeff_zero]
    have hsh_degB_eq : st.shift + st.degB = N + 1 - st.L := by
      rcases h.prev with ⟨hL, -, hdegB, hsh, -⟩ | ⟨hL, hsh, hLeq, -, -, -⟩ <;> omega
    have hminimal_jump : ∀ L' C'', GeneratesPrefix s (N + 1) L' C'' →
        max st.L (N + 1 - st.L) ≤ L' := fun L' C'' hgen'' => by
      have h1 : st.L ≤ L' := h.minimal L' C''
        ⟨hgen''.coeff_zero, hgen''.deg_le, fun k hLk hk => hgen''.ann k hLk (Nat.lt_succ_of_lt hk)⟩
      have h2 := massey_lemma h.gen hΔ hgen''
      omega
    have hgen_C' : ∀ Lnew : ℕ, Lnew = max st.L (N + 1 - st.L) →
        GeneratesPrefix s (N + 1) Lnew C' := fun Lnew hLnew => by
      have hL_le : st.L ≤ Lnew := by omega
      have hsh_le : st.shift + st.degB ≤ Lnew := by omega
      have _ := h.gen.deg_le
      have _ := h.B_deg
      refine ⟨hC'_c0, by nat_degree, fun k hLk hk => ?_⟩
      rw [bmDisc_sub_shift h.B_deg hsh_le, bmDisc_eq_of_deg_le h.gen.deg_le hL_le]
      rcases h.prev with ⟨hL0, -, hdegB0, hsh0, -⟩ | ⟨hLpos, hshN, hLeq, h2, hgenB, hdiscB⟩
      · omega
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · rw [h.gen.ann k (by omega) hlt, hgenB.ann (k - st.shift) (by omega) (by omega),
            mul_zero, sub_zero]
        · rw [hdiscB]
          simp only [coef, Δ]
          rw [mul_assoc, inv_mul_cancel₀ h.bPrev_ne, mul_one, sub_self]
    by_cases hjump : 2 * st.L ≤ N
    · simp only [hjump, ↓reduceIte]
      have hmax : N + 1 - st.L = max st.L (N + 1 - st.L) := by omega
      refine ⟨hgen_C' (N + 1 - st.L) hmax, hΔ, h.gen.coeff_zero, h.gen.deg_le, le_rfl, ?_,
        fun L' C'' hgen'' => hmax ▸ hminimal_jump L' C'' hgen''⟩
      dsimp only
      exact Or.inr ⟨by omega, by omega, by omega, by omega, by simpa using h.gen,
        by rw [Nat.add_sub_cancel]⟩
    · simp only [hjump, ↓reduceIte]
      have hmax : st.L = max st.L (N + 1 - st.L) := by omega
      refine ⟨hgen_C' st.L hmax, h.bPrev_ne, h.B_c0, h.B_deg,
        Nat.le_succ_of_le h.shift_pos, ?_, fun L' C'' hgen'' => hmax ▸ hminimal_jump L' C'' hgen''⟩
      dsimp only
      rcases h.prev with ⟨hL0, -, -, -, -⟩ | ⟨hLpos, hshN, hLeq, h2, hgenB, hdiscB⟩
      · omega
      · have hsub : N + 1 - (st.shift + 1) = N - st.shift := by omega
        exact Or.inr ⟨hLpos, by omega, hsub ▸ hLeq, hsub ▸ h2, hsub ▸ hgenB, hsub ▸ hdiscB⟩

private theorem bmInv_run [DecidableEq K] (s : ℕ → K) (N : ℕ) : BMInv s N (bmRun s N) := by
  induction N with
  | zero => exact bmInv_init s
  | succ N ih => exact bmInv_step ih

/-- Degree-`L` polynomial reversal `∑_{k=0}^L C_{L - k} X^k`. -/
@[expose]
noncomputable def revPoly (L : ℕ) (C : K[X]) : K[X] :=
  ∑ k ∈ Finset.range (L + 1), Polynomial.monomial k (C.coeff (L - k))

/-- Coefficient formula for `revPoly L C`. -/
theorem revPoly_coeff (L : ℕ) (C : K[X]) (k : ℕ) :
    (revPoly L C).coeff k = if k ≤ L then C.coeff (L - k) else 0 := by
  unfold revPoly
  change (Polynomial.lcoeff K k) _ = _
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hk : k ≤ L
  · rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hjk])
      (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)]
    simp [hk]
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj => by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [show j ≠ k by omega]

/-- If `C.coeff 0 = 1`, then `revPoly L C` is monic of exact degree `L`. -/
theorem revPoly_monic {L : ℕ} {C : K[X]} (hc0 : C.coeff 0 = 1) :
    (revPoly L C).Monic ∧ (revPoly L C).natDegree = L := by
  have hdeg_le : (revPoly L C).natDegree ≤ L :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      have hnot : ¬ k ≤ L := by omega
      simp [revPoly_coeff, hnot]
  have hcoeffL : (revPoly L C).coeff L = 1 := by
    rw [revPoly_coeff]
    simp [hc0]
  have hdeg : (revPoly L C).natDegree = L := le_antisymm hdeg_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeffL]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeffL], hdeg⟩

private theorem revPoly_sum_eq_bmDisc (s : ℕ → K) (L : ℕ) (C : K[X]) (t : ℕ) :
    (∑ k ∈ Finset.range (L + 1), (revPoly L C).coeff k * s (t + k)) = bmDisc s C L (t + L) := by
  unfold bmDisc
  refine Finset.sum_bij (fun k _ => L - k)
    (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h => by
      have := Finset.mem_range.mp hk₁
      have := Finset.mem_range.mp hk₂
      omega)
    (fun j hj => ⟨L - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun k hk => by
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : t + L - (L - k) = t + k := by omega
      simp [revPoly_coeff, hk', hsub])

/-- Double reversal `revPoly L (revPoly L h) = h` whenever `h.natDegree ≤ L`. -/
theorem revPoly_revPoly {L : ℕ} {h : K[X]} (hdeg : h.natDegree ≤ L) :
    revPoly L (revPoly L h) = h := by
  ext k
  rw [revPoly_coeff]
  by_cases hk : k ≤ L
  · have hsub : L - (L - k) = k := by omega
    simp only [hk, ↓reduceIte, revPoly_coeff, Nat.sub_le, hsub]
  · simp only [hk, ↓reduceIte]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Horner recurrence step for `revPoly`:
`revPoly (j + 1) C = X * revPoly j C + C (C.coeff (j + 1))`. -/
theorem revPoly_step (C : K[X]) (j : ℕ) :
    revPoly (j + 1) C = X * revPoly j C + Polynomial.C (C.coeff (j + 1)) := by
  ext k
  rw [revPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_C]
  cases k with
  | zero => simp
  | succ k' =>
    rw [Polynomial.coeff_X_mul]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero, revPoly_coeff]
    by_cases hk : k' ≤ j
    · have hk1 : k' + 1 ≤ j + 1 := by omega
      have hsub : j + 1 - (k' + 1) = j - k' := by omega
      simp [hk, hk1, hsub]
    · have hk1 : ¬ k' + 1 ≤ j + 1 := by omega
      simp [hk, hk1]

/-- Dividing `revPoly L C` by `X` yields `revPoly (L - 1) C` when `1 ≤ L`. -/
private theorem revPoly_divX {L : ℕ} (hL : 1 ≤ L) (C : K[X]) :
    (revPoly L C).divX = revPoly (L - 1) C := by
  ext k
  rw [Polynomial.coeff_divX, revPoly_coeff, revPoly_coeff]
  by_cases hk : k ≤ L - 1
  · have hk1 : k + 1 ≤ L := by omega
    have hsub : L - (k + 1) = L - 1 - k := by omega
    simp [hk, hk1, hsub]
  · have hk1 : ¬ k + 1 ≤ L := by omega
    simp [hk, hk1]

/-- Reversing `revPoly h.natDegree h` at degree `h.natDegree - 1` recovers `h.divX`. -/
theorem revPoly_pred_revPoly {h : K[X]} (hpos : 1 ≤ h.natDegree) :
    revPoly (h.natDegree - 1) (revPoly h.natDegree h) = h.divX := by
  rw [← revPoly_divX hpos, revPoly_revPoly le_rfl]

private theorem generatesPrefix_revPoly_of_aeval_shift {s : ℕ → K} {h : K[X]}
    (hmon : h.Monic) (hann : Polynomial.aeval Cslib.LinearRecurringSeq.shift h s = 0) (N : ℕ) :
    GeneratesPrefix s N h.natDegree (revPoly h.natDegree h) :=
  ⟨by rw [revPoly_coeff]; simp [hmon.leadingCoeff],
   Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
     have hnot : ¬ k ≤ h.natDegree := by omega
     simp [revPoly_coeff, hnot],
   fun k hdk _ => by
     have hk_eq : k = (k - h.natDegree) + h.natDegree := by omega
     rw [hk_eq, ← revPoly_sum_eq_bmDisc, revPoly_revPoly le_rfl,
       ← Cslib.LinearRecurringSeq.aeval_shift_apply, hann]
     rfl⟩

/-- Recovery certificate for `bmRun s (2 * M)` on a linear recurring sequence with minimal
polynomial `h` of degree at most `M`. -/
private structure BMRecovery [DecidableEq K] (s : ℕ → K) (h : K[X]) (M : ℕ) : Prop where
  length_eq : (bmRun s (2 * M)).L = h.natDegree
  revPoly_eq : revPoly (bmRun s (2 * M)).L (bmRun s (2 * M)).C = h
  length_le : ∀ N ≤ 2 * M, (bmRun s N).L ≤ h.natDegree
  disc_eq_zero : ∀ N, 2 * h.natDegree ≤ N → bmDisc s (bmRun s N).C (bmRun s N).L N = 0

private theorem bmRun_recovers_minpoly [DecidableEq K] {s : ℕ → K} {h : K[X]} {M : ℕ}
    (hmon : h.Monic)
    (hmin : ∀ g : K[X], h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g s = 0)
    (hdegM : h.natDegree ≤ M) :
    BMRecovery s h M := by
  have hL_le : ∀ N : ℕ, (bmRun s N).L ≤ h.natDegree := fun N =>
    (bmInv_run s N).minimal h.natDegree (revPoly h.natDegree h)
      (generatesPrefix_revPoly_of_aeval_shift hmon ((hmin h).mp dvd_rfl) N)
  have hΔ_zero : ∀ N, 2 * h.natDegree ≤ N → bmDisc s (bmRun s N).C (bmRun s N).L N = 0 := by
    intro N hN
    by_contra hne
    have hLnext := hL_le (N + 1)
    have hLN := hL_le N
    have h2L : 2 * (bmRun s N).L ≤ N := by omega
    have hstep : (bmRun s (N + 1)).L = N + 1 - (bmRun s N).L := by
      simp only [bmRun, bmStep, hne, ↓reduceIte, h2L]
    omega
  set st := bmRun s (2 * M)
  have hinv := bmInv_run s (2 * M)
  have hall_disc : ∀ k, st.L ≤ k → bmDisc s st.C st.L k = 0 := fun k => by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hLk
      by_cases hlt : k < 2 * M
      · exact hinv.gen.ann k hLk hlt
      · by_contra hne
        have hmas := massey_lemma ⟨hinv.gen.coeff_zero, hinv.gen.deg_le,
          fun j hLj hjk => ih j hjk hLj⟩ hne
          (generatesPrefix_revPoly_of_aeval_shift hmon ((hmin h).mp dvd_rfl) (k + 1))
        have := hL_le (2 * M)
        omega
  have hrev_mon := revPoly_monic (L := st.L) hinv.gen.coeff_zero
  have hdvd : h ∣ revPoly st.L st.C := (hmin _).mpr <| funext fun t => by
    rw [Cslib.LinearRecurringSeq.aeval_shift_apply, hrev_mon.2, revPoly_sum_eq_bmDisc]
    exact hall_disc (t + st.L) (Nat.le_add_left _ _)
  have hLeq : st.L = h.natDegree := le_antisymm (hL_le (2 * M))
    (hrev_mon.2 ▸ Polynomial.natDegree_le_of_dvd hdvd hrev_mon.1.ne_zero)
  have heq : revPoly st.L st.C = h := by
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun h0 => hrev_mon.1.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hdeg := Polynomial.natDegree_mul hmon.ne_zero hq_ne
      rw [← hq, hrev_mon.2, hLeq] at hdeg
      omega
    have hq_mon : q.Monic := by
      have hlc : (revPoly st.L st.C).leadingCoeff = h.leadingCoeff * q.leadingCoeff := by
        rw [hq, Polynomial.leadingCoeff_mul]
      rw [hrev_mon.1.leadingCoeff, hmon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg, mul_one]
  exact ⟨hLeq, heq, fun N _ => hL_le N, hΔ_zero⟩

end PureBM

/-! ## Degree-adaptive Berlekamp–Massey on Word-RAM -/

/-- Register embedding of `modInvCode` (`Fin 7`) inside `berlekampMasseyCode` (`Fin 21`). -/
@[expose]
def bmInvEmbed : Fin 7 → Fin 21 := ![18, 1, 9, 15, 16, 17, 19]

private theorem bmInvEmbed_injective : bmInvEmbed.Injective := by decide

/-- Inner discrepancy-accumulation loop of `berlekampMasseyCode`. -/
@[expose]
def bmDiscLoop : Code .standard 21 :=
  let rP : Fin 21 := 1
  let rOne : Fin 21 := 12
  let rDelta : Fin 21 := 14
  let rPtr1 : Fin 21 := 15
  let rPtr2 : Fin 21 := 16
  let rTmp1 : Fin 21 := 18
  let rTmp2 : Fin 21 := 19
  let rCEnd : Fin 21 := 20
  ram[
    while rPtr1 < rCEnd do [
      rPtr2 ← rPtr2 - rOne; rTmp1 ← *rPtr1; rTmp2 ← *rPtr2; rTmp1 ← rTmp1 * rTmp2;
      rDelta ← rDelta + rTmp1; rDelta ← rDelta % rP; rPtr1 ← rPtr1 + rOne
    ]
  ]

/-- Polynomial shifted-AXPY `C ← C + negCoef * X ^ shift * B` using scratch register `rScr`. -/
@[expose]
def bmAxpyCode (rScr : Fin 21) : Code .standard 21 :=
  let rP : Fin 21 := 1
  let rCBase : Fin 21 := 3
  let rBBase : Fin 21 := 4
  let rDegB : Fin 21 := 7
  let rShift : Fin 21 := 8
  let rOne : Fin 21 := 12
  let rPtr1 : Fin 21 := 15
  let rPtr2 : Fin 21 := 16
  let rEnd : Fin 21 := 17
  let rTmp1 : Fin 21 := 18
  let rTmp2 : Fin 21 := 19
  ram[
    rPtr1 ← rBBase; rEnd ← rBBase + rDegB; rEnd ← rEnd + rOne; rPtr2 ← rCBase + rShift;
    while rPtr1 < rEnd do [
      rTmp2 ← *rPtr1; rTmp2 ← rTmp2 * rTmp1; rScr ← *rPtr2; rScr ← rScr + rTmp2;
      rScr ← rScr % rP; *rPtr2 ← rScr; rPtr1 ← rPtr1 + rOne; rPtr2 ← rPtr2 + rOne
    ]
  ]

/-- Non-jump branch (`N < 2 * L`) of `bmOuterBody`. -/
@[expose]
def bmUpdateNonJump : Code .standard 21 :=
  let rShift : Fin 21 := 8
  let rOne : Fin 21 := 12
  ram[ ⟪bmAxpyCode 14⟫; rShift ← rShift + rOne ]

/-- Jump branch (`2 * L ≤ N`) of `bmOuterBody`: copies `C` to `T`, updates `C`, swaps `B`/`T`,
and inverts `Δ` modulo `p`. -/
@[expose]
def bmUpdateJump : Code .standard 21 :=
  let rCBase : Fin 21 := 3
  let rBBase : Fin 21 := 4
  let rTBase : Fin 21 := 5
  let rL : Fin 21 := 6
  let rDegB : Fin 21 := 7
  let rShift : Fin 21 := 8
  let rN : Fin 21 := 10
  let rOne : Fin 21 := 12
  let rZero : Fin 21 := 13
  let rDelta : Fin 21 := 14
  let rPtr1 : Fin 21 := 15
  let rPtr2 : Fin 21 := 16
  let rTmp1 : Fin 21 := 18
  let rTmp2 : Fin 21 := 19
  let rCEnd : Fin 21 := 20
  ram[
    rPtr1 ← rCBase; rPtr2 ← rTBase;
    while rPtr1 < rCEnd do [
      rTmp2 ← *rPtr1; *rPtr2 ← rTmp2; rPtr1 ← rPtr1 + rOne; rPtr2 ← rPtr2 + rOne
    ];
    ⟪bmAxpyCode 13⟫; rZero ← #0;
    rTmp2 ← rBBase; rBBase ← rTBase; rTBase ← rTmp2;
    rDegB ← rL; rTmp2 ← rN + rOne; rL ← rTmp2 - rL; rCEnd ← rCBase + rL; rCEnd ← rCEnd + rOne;
    rShift ← #1; rTmp1 ← rDelta; ⟪modInvCode.rename bmInvEmbed⟫
  ]

/-- Single iteration of the outer Berlekamp–Massey loop over `N = 0, …, 2 * M - 1`. -/
@[expose]
def bmOuterBody : Code .standard 21 :=
  let rP : Fin 21 := 1
  let rSeqBase : Fin 21 := 2
  let rCBase : Fin 21 := 3
  let rL : Fin 21 := 6
  let rShift : Fin 21 := 8
  let rInvB : Fin 21 := 9
  let rN : Fin 21 := 10
  let rOne : Fin 21 := 12
  let rZero : Fin 21 := 13
  let rDelta : Fin 21 := 14
  let rPtr1 : Fin 21 := 15
  let rPtr2 : Fin 21 := 16
  let rEnd : Fin 21 := 17
  let rTmp1 : Fin 21 := 18
  ram[
    rPtr2 ← rSeqBase + rN; rDelta ← *rPtr2; rPtr1 ← rCBase + rOne;
    ⟪bmDiscLoop⟫;
    if rDelta = rZero then [
      rShift ← rShift + rOne
    ] else [
      rTmp1 ← rDelta * rInvB; rTmp1 ← rTmp1 % rP; rTmp1 ← rP - rTmp1; rEnd ← rL + rL;
      if rN < rEnd then [
        ⟪bmUpdateNonJump⟫
      ] else [
        ⟪bmUpdateJump⟫
      ]
    ];
    rN ← rN + rOne
  ]

/-- Degree-adaptive Word-RAM Berlekamp–Massey subroutine synthesizing the reversed minimal
polynomial `revPoly d h` from `2 * M` scalar sequence entries in `O((d + 1) M + d log p)` steps. -/
@[expose]
def berlekampMasseyCode : Code .standard 21 :=
  let rM : Fin 21 := 0
  let rCBase : Fin 21 := 3
  let rBBase : Fin 21 := 4
  let rL : Fin 21 := 6
  let rDegB : Fin 21 := 7
  let rShift : Fin 21 := 8
  let rInvB : Fin 21 := 9
  let rN : Fin 21 := 10
  let rTwoM : Fin 21 := 11
  let rOne : Fin 21 := 12
  let rZero : Fin 21 := 13
  let rPtr1 : Fin 21 := 15
  let rEnd : Fin 21 := 17
  let rCEnd : Fin 21 := 20
  ram[
    rOne ← #1; rZero ← #0; rTwoM ← rM + rM; rPtr1 ← rCBase; rEnd ← rCBase + rM; rEnd ← rEnd + rOne;
    while rPtr1 < rEnd do [
      *rPtr1 ← rZero; rPtr1 ← rPtr1 + rOne
    ];
    *rCBase ← rOne; *rBBase ← rOne; rL ← #0; rDegB ← #0; rShift ← #1; rInvB ← #1; rN ← #0;
    rCEnd ← rCBase + rOne;
    while rN < rTwoM do [ ⟪bmOuterBody⟫ ]
  ]

private theorem sum_half_range (d : ℕ) :
    (∑ k ∈ Finset.range (2 * d), k / 2) = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h2 : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : 2 * d / 2 = d := by omega
    have h2' : (2 * d + 1) / 2 = d := by omega
    rw [h1, h2']
    cases d with
    | zero => simp
    | succ d' =>
      simp only [Nat.add_sub_cancel]
      ring

private noncomputable def bmStepCost {p : ℕ} [Fact p.Prime] (s : ℕ → ZMod p) (N : ℕ) : ℕ :=
  let st := bmRun s N
  if bmDisc s st.C st.L N = 0 then 9 * st.L + 10
  else if 2 * st.L ≤ N then
    9 * st.L + 6 * (st.L + 1) + 10 * (st.degB + 1) + (9 * Nat.log 2 p + 56)
  else 9 * st.L + 10 * (st.degB + 1) + 22

private theorem bmStepCost_sum_le {p M : ℕ} [Fact p.Prime] {s : ℕ → ZMod p}
    {h : Polynomial (ZMod p)} (hmon : h.Monic)
    (hmin : ∀ g : Polynomial (ZMod p),
      h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g s = 0)
    (hdegM : h.natDegree ≤ M) :
    (∑ N ∈ Finset.range (2 * M), bmStepCost s N) + 4 * M + 24 ≤
      (31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 p + 71) + 24 := by
  set d := h.natDegree
  have hrec := bmRun_recovers_minpoly hmon hmin hdegM
  have hL_mono : ∀ N, (bmRun s N).L ≤ (bmRun s (N + 1)).L := fun N => by
    change (bmRun s N).L ≤ (bmStep s N (bmRun s N)).L
    unfold bmStep
    by_cases h1 : bmDisc s (bmRun s N).C (bmRun s N).L N = 0
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> dsimp only <;> omega
  -- Phase 1: decompose each step's cost into base scan, non-jump AXPY, and telescoping jump terms.
  let baseCost (N : ℕ) := 9 * (bmRun s N).L + 10
  let nonJumpExtra (N : ℕ) := if N < 2 * d then 10 * ((bmRun s N).degB + 1) + 12 else 0
  let jumpExtra (N : ℕ) := 3 * ((bmRun s (N + 1)).L ^ 2 - (bmRun s N).L ^ 2) +
    ((bmRun s (N + 1)).L - (bmRun s N).L) * (9 * Nat.log 2 p + 37)
  have hpoint : ∀ N < 2 * M, bmStepCost s N ≤ baseCost N + nonJumpExtra N + jumpExtra N :=
      fun N _ => by
    dsimp only [bmStepCost, baseCost, nonJumpExtra, jumpExtra]
    by_cases hΔ : bmDisc s (bmRun s N).C (bmRun s N).L N = 0
    · simp only [hΔ, ↓reduceIte]
      omega
    · have hNlt : N < 2 * d := by
        by_contra hge
        exact hΔ (hrec.disc_eq_zero N (by omega))
      simp only [hΔ, ↓reduceIte, hNlt]
      by_cases hjump : 2 * (bmRun s N).L ≤ N
      · simp only [hjump, ↓reduceIte]
        have hLnext : (bmRun s (N + 1)).L = N + 1 - (bmRun s N).L := by
          change (bmStep s N (bmRun s N)).L = _
          unfold bmStep
          simp only [hΔ, ↓reduceIte, hjump]
        set a := (bmRun s N).L
        set b := (bmRun s (N + 1)).L
        have hsq : 2 * (a + 1) ≤ (b ^ 2 - a ^ 2) + (b - a) := by
          have hb_eq : b = a + (b - a) := by omega
          have hpow : b ^ 2 = a ^ 2 + 2 * a * (b - a) + (b - a) ^ 2 := by
            conv_lhs => rw [hb_eq]
            ring
          have h1 : 2 * a ≤ 2 * a * (b - a) := Nat.le_mul_of_pos_right _ (by omega)
          have h2 : 1 ≤ (b - a) ^ 2 := Nat.one_le_pow 2 _ (by omega)
          omega
        have hlog : 3 * (b - a) + (9 * Nat.log 2 p + 34) ≤ (b - a) * (9 * Nat.log 2 p + 37) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b - a by omega)
          have := Nat.mul_le_mul_left k (show 3 ≤ 9 * Nat.log 2 p + 37 by omega)
          have hba : b - a = 1 + k := by omega
          rw [hba, Nat.add_mul, one_mul]
          omega
        omega
      · simp only [hjump, ↓reduceIte]
        omega
  -- Phase 2: bound the three partial sums separately and telescope the jump terms.
  have hsum_le : (∑ N ∈ Finset.range (2 * M), bmStepCost s N) ≤
      (∑ N ∈ Finset.range (2 * M), baseCost N) + (∑ N ∈ Finset.range (2 * M), nonJumpExtra N) +
      (∑ N ∈ Finset.range (2 * M), jumpExtra N) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun N hN => hpoint N (Finset.mem_range.mp hN)
  have hbase_le : (∑ N ∈ Finset.range (2 * M), baseCost N) ≤ (18 * d + 20) * M := by
    refine (Finset.sum_le_sum fun N hN => show baseCost N ≤ 9 * d + 10 by
      have := hrec.length_le N (le_of_lt (Finset.mem_range.mp hN))
      dsimp only [baseCost]
      omega).trans ?_
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring_nf
    exact le_rfl
  have hnj_le : (∑ N ∈ Finset.range (2 * M), nonJumpExtra N) ≤ 10 * d * d + 34 * d := by
    have h2d_le : 2 * d ≤ 2 * M := by omega
    rw [← Finset.sum_subset (Finset.range_mono h2d_le) (fun N _ hnot => by
      have hge : ¬ N < 2 * d := by
        simp only [Finset.mem_range] at hnot
        omega
      simp [nonJumpExtra, hge])]
    refine (Finset.sum_le_sum fun N hN => show nonJumpExtra N ≤ 10 * (N / 2) + 22 by
      have hNlt := Finset.mem_range.mp hN
      dsimp only [nonJumpExtra]
      simp only [hNlt, ↓reduceIte]
      rcases (bmInv_run s N).prev with ⟨-, -, h0, -, -⟩ | ⟨-, -, -, h2, -, -⟩ <;> omega).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_half_range]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    cases d with
    | zero => simp
    | succ d' =>
      rw [Nat.add_sub_cancel]
      exact le_of_eq (by ring)
  have htele : ∀ (f : ℕ → ℕ), (∀ N, f N ≤ f (N + 1)) → ∀ K,
      (∑ N ∈ Finset.range K, (f (N + 1) - f N)) = f K - f 0 := fun f hf K => by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have := monotone_nat_of_le_succ hf (Nat.zero_le K)
      have := hf K
      omega
  have hj_le : (∑ N ∈ Finset.range (2 * M), jumpExtra N) ≤
      3 * d * d + d * (9 * Nat.log 2 p + 37) := by
    dsimp only [jumpExtra]
    have hL0 : (bmRun s 0).L = 0 := rfl
    have h0sq : (0 : ℕ) ^ 2 = 0 := rfl
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      htele (fun N => (bmRun s N).L ^ 2) (fun N => Nat.pow_le_pow_left (hL_mono N) 2) (2 * M),
      htele (fun N => (bmRun s N).L) hL_mono (2 * M), hrec.length_eq, hL0, h0sq,
      Nat.sub_zero, Nat.sub_zero, sq, Nat.mul_assoc]
  have hdd : d * d ≤ d * M := Nat.mul_le_mul_left d hdegM
  have h10 : 10 * d * d + 3 * d * d = 13 * (d * d) := by ring
  have hdm : (18 * d + 20) * M + 13 * (d * M) + 4 * M = (31 * d + 24) * M := by ring
  have hdp : d * (9 * Nat.log 2 p + 37) + 34 * d = d * (9 * Nat.log 2 p + 71) := by ring
  omega

private theorem bmDiscLoop_exec {w M p N seqBase cBase : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {C : Polynomial (ZMod p)} {L : ℕ}
    (hN_lt : N < 2 * M) (hL_le_M : L ≤ M) (hL_le_N : L ≤ N) (hC0 : C.coeff 0 = 1)
    (hmod : Fits w (p * p + p + 4)) (hseq_fit : Fits w (seqBase + 2 * M + 2))
    (hc_fit : Fits w (cBase + M + 2))
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hseq : HoldsSeq seqBase (2 * M) p z.mem s)
    (h1 : z.regs 1 = p) (h12 : z.regs 12 = 1) (h14 : z.regs 14 = (s N).val)
    (h15 : z.regs 15 = cBase + 1) (h16 : z.regs 16 = seqBase + N)
    (h20 : z.regs 20 = cBase + L + 1) :
    ∃ u, ExecWithin w bmDiscLoop z u (9 * L + 2) ∧
      u.regs 14 = (bmDisc s C L N).val ∧ u.mem = z.mem ∧
      (∀ i : Fin 21, i.val < 14 ∨ i = 20 → u.regs i = z.regs i) := by
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  unfold bmDiscLoop
  refine WP.exists_execWithin ?_
  let P (pos : ℕ) (u : Data 21) : Prop :=
    cBase + 1 ≤ pos ∧ u.regs 16 = seqBase + N - (pos - (cBase + 1)) ∧
    u.regs 14 = (∑ j ∈ Finset.range (pos - cBase), C.coeff j * s (N - j)).val ∧
    u.mem = z.mem
  wram_loop_count P limit (cBase + L + 1) cost 7 [h15, h16, h20]
  · exact ⟨le_rfl, by simp [hC0, h14]⟩
  · intro pos hlt r m hpos ⟨hlo, hu16, hu14, hum⟩
    set j := pos - cBase
    have hj_pos : 1 ≤ j := by omega
    have hj_le : j ≤ L := by omega
    have hptr2_sub : r 16 - 1 = seqBase + (N - j) := by omega
    have hpos_eq : pos = cBase + j := by omega
    have hc_val : z.mem pos = (C.coeff j).val := by
      rw [hpos_eq]
      exact hC.coeff_mem j (by omega)
    have hs_val : z.mem (r 16 - 1) = (s (N - j)).val := by
      rw [hptr2_sub]
      exact hseq (N - j) (by omega)
    have hacc_lt : r 14 < p := hu14 ▸ ZMod.val_lt _
    have hcj_lt : (C.coeff j).val < p := ZMod.val_lt _
    have hsj_lt : (s (N - j)).val < p := ZMod.val_lt _
    wram_exec [h1, h12, hpos, hum, hc_val, hs_val]
    wram_simp [hpos, hum]
    refine ⟨by omega, by omega, ?_⟩
    have hj1 : pos + 1 - cBase = j + 1 := by omega
    rw [hj1, Finset.sum_range_succ, hu14]
    exact zmod_val_add_mul _ _ _
  · rintro r m - ⟨-, -, hu14, hum⟩
    refine ⟨by omega, ?_, hum, fun i hi => Data.havoc_regs_of_preserves ?_ z r m⟩
    · have hL1 : cBase + L + 1 - cBase = L + 1 := by omega
      rw [hu14, hL1]
      rfl
    · have hne : 14 ≠ i.val ∧ 15 ≠ i.val ∧ 16 ≠ i.val ∧ 18 ≠ i.val ∧ 19 ≠ i.val := by
        rcases hi with h | rfl
        · omega
        · decide
      simp [Code.Preserves, Op.dest, Op.bin, Fin.ext_iff, hne]

private theorem bmAxpyCode_exec {w M p cBase bBase degB shift : ℕ} [Fact p.Prime]
    {rScr : Fin 21} (hScr : rScr = 13 ∨ rScr = 14)
    {C B : Polynomial (ZMod p)} {negCoef : ZMod p}
    (hB_deg : B.natDegree ≤ degB) (hsh_deg : shift + degB ≤ M) (hmod : Fits w (p * p + p + 4))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hB : HoldsPoly bBase degB p z.mem B)
    (h1 : z.regs 1 = p) (h3 : z.regs 3 = cBase) (h4 : z.regs 4 = bBase)
    (h7 : z.regs 7 = degB) (h8 : z.regs 8 = shift) (h12 : z.regs 12 = 1)
    (h18 : z.regs 18 = negCoef.val) :
    ∃ u, ExecWithin w (bmAxpyCode rScr) z u (10 * (degB + 1) + 6) ∧
      HoldsPoly cBase M p u.mem (C + Polynomial.C negCoef * X ^ shift * B) ∧
      Modifies (Block.mk cBase (M + 1)).footprint z.mem u.mem ∧
      (∀ i : Fin 21, i ≠ rScr → i ≠ 15 → i ≠ 16 → i ≠ 17 → i ≠ 19 → u.regs i = z.regs i) := by
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  have hC'_deg : (C + Polynomial.C negCoef * X ^ shift * B).natDegree ≤ M := by
    have _ := hC.natDegree_le
    nat_degree
  wram_exec [bmAxpyCode, h3, h4, h7, h8, h12]
  let P (pos : ℕ) (v : Data 21) : Prop :=
    bBase ≤ pos ∧ v.regs 16 = cBase + shift + (pos - bBase) ∧
    (∀ j ≤ M, v.mem (cBase + j) =
      (C.coeff j + if shift ≤ j ∧ j - shift < pos - bBase then
        negCoef * B.coeff (j - shift) else 0).val) ∧
    Modifies (Block.mk cBase (M + 1)).footprint z.mem v.mem
  wram_loop_count P limit (bBase + degB + 1) cost 8
  · rcases hScr with rfl | rfl <;> decide
  · exact ⟨le_rfl, fun j hj => by simpa using hC.coeff_mem j hj, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hv16, hCv, hvm⟩
    set k := pos - bBase
    have hk_le : k ≤ degB := by omega
    have hb_not := Block.notMem_footprint (a := pos) (b := cBase) (l := M + 1) (by omega)
    have hpos_eq : pos = bBase + k := by omega
    have hbv : m pos = (B.coeff k).val := by
      rw [hvm _ hb_not, hpos_eq]
      exact hB.coeff_mem k hk_le
    have hcv : m (cBase + shift + k) = (C.coeff (shift + k)).val := by
      have h1 := hCv (shift + k) (by omega)
      have hnot : ¬ (shift ≤ shift + k ∧ shift + k - shift < k) := by omega
      rw [Nat.add_assoc]
      simpa only [hnot, ↓reduceIte, add_zero] using h1
    have hb_lt : (B.coeff k).val < p := ZMod.val_lt _
    have hc_lt : (C.coeff (shift + k)).val < p := ZMod.val_lt _
    have hnc_lt : negCoef.val < p := ZMod.val_lt _
    rcases hScr with rfl | rfl <;> (
      wram_exec [h1, h12, h18, hpos, hv16, hbv, hcv]
      wram_simp [hpos, hv16]
      refine ⟨by omega, by omega, fun j hj => ?_,
        Modifies.trans_self hvm (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
      simp only [Data.write_mem, Data.set_mem, Data.havoc_mem]
      by_cases hjeq : j = shift + k
      · subst hjeq
        have haddr : cBase + (shift + k) = cBase + shift + k := by omega
        rw [haddr, Function.update_self, Nat.mul_comm (B.coeff k).val negCoef.val, zmod_val_add_mul]
        simp only [Nat.le_add_right, Nat.add_sub_cancel_left, true_and,
          show k < pos + 1 - bBase by omega, ↓reduceIte]
      · rw [Function.update_of_ne (by omega)]
        simpa only [show (shift ≤ j ∧ j - shift < pos + 1 - bBase) ↔
          (shift ≤ j ∧ j - shift < k) by omega] using hCv j hj)
  · rintro r m - ⟨-, -, hCv, hv1m⟩
    refine ⟨by omega, ⟨hC'_deg, fun j hj => ?_⟩, hv1m, fun i hiS hi15 hi16 hi17 hi19 => ?_⟩
    · have hCj := hCv j hj
      have hlen : bBase + degB + 1 - bBase = degB + 1 := by omega
      rw [hlen] at hCj
      rw [hCj]
      congr 1
      simp only [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul']
      congr 1
      by_cases h1' : shift ≤ j
      · by_cases h2' : j - shift < degB + 1
        · simp [h1', h2']
        · simp only [h1', h2', and_false, ↓reduceIte]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · simp [h1']
    · rw [Data.havoc_regs_of_preserves (by
        simp [Code.Preserves, Op.dest, Op.bin, hi15.symm, hi16.symm, hi19.symm, hiS.symm])]
      rw [Data.set_regs_of_ne hi16, Data.set_regs_of_ne hi17, Data.set_regs_of_ne hi17,
        Data.set_regs_of_ne hi15]

private theorem bmUpdateNonJump_exec {w M p cBase bBase degB shift : ℕ} [Fact p.Prime]
    {C B : Polynomial (ZMod p)} {negCoef : ZMod p}
    (hB_deg : B.natDegree ≤ degB) (hsh_deg : shift + degB ≤ M) (hmod : Fits w (p * p + p + 4))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hB : HoldsPoly bBase degB p z.mem B)
    (h1 : z.regs 1 = p) (h3 : z.regs 3 = cBase) (h4 : z.regs 4 = bBase)
    (h7 : z.regs 7 = degB) (h8 : z.regs 8 = shift) (h12 : z.regs 12 = 1)
    (h18 : z.regs 18 = negCoef.val) (hfit_sh1 : Fits w (shift + 1)) :
    ∃ u, ExecWithin w bmUpdateNonJump z u (10 * (degB + 1) + 7) ∧
      u.regs 8 = shift + 1 ∧
      HoldsPoly cBase M p u.mem (C + Polynomial.C negCoef * X ^ shift * B) ∧
      Modifies (Block.mk cBase (M + 1)).footprint z.mem u.mem ∧
      (∀ i : Fin 21, (i.val < 14 ∧ i ≠ 8) ∨ i = 20 → u.regs i = z.regs i) := by
  wram_exec [bmUpdateNonJump]
  refine WP.of_spec (bmAxpyCode_exec (Or.inr rfl) hB_deg hsh_deg hmod hc_fit hb_fit hdisj_cb
    hC hB h1 h3 h4 h7 h8 h12 h18) ?_
  rintro v1 ⟨hC', hv1m, hpres⟩
  have hv8 := (hpres 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8
  have hv12 := (hpres 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12
  wram_exec [hv8, hv12]
  wram_simp
  refine ⟨hC', hv1m, fun i hi => ?_⟩
  have h8ne : i ≠ 8 := hi.elim (fun ⟨_, h8⟩ => h8) (fun h => by subst h; decide)
  have hne : ∀ k : Fin 21, 14 ≤ k.val → k.val ≤ 19 → i ≠ k := fun k hk1 hk2 heq => by
    subst heq
    rcases hi with ⟨hi, _⟩ | rfl <;> omega
  rw [Data.set_regs_of_ne h8ne]
  exact hpres i (hne 14 (by decide) (by decide)) (hne 15 (by decide) (by decide))
    (hne 16 (by decide) (by decide)) (hne 17 (by decide) (by decide))
    (hne 19 (by decide) (by decide))

private theorem bmUpdateJump_exec {w M p N L degB shift cBase bBase tBase : ℕ} [Fact p.Prime]
    {C B : Polynomial (ZMod p)} {Δ negCoef : ZMod p}
    (hΔ_ne : Δ ≠ 0) (hC_deg : C.natDegree ≤ L) (hB_deg : B.natDegree ≤ degB)
    (hL_le_M : L ≤ M) (hLnew_le_M : N + 1 - L ≤ M) (hsh_deg : shift + degB ≤ M)
    (hmod : Fits w (p * p + p + 4)) (hseq_fit : Fits w (N + 2))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (ht_fit : Fits w (tBase + M + 2)) (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    (hdisj_ct : cBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ cBase)
    (hdisj_bt : bBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ bBase)
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hB : HoldsPoly bBase degB p z.mem B)
    (h1 : z.regs 1 = p) (h3 : z.regs 3 = cBase) (h4 : z.regs 4 = bBase) (h5 : z.regs 5 = tBase)
    (h6 : z.regs 6 = L) (h7 : z.regs 7 = degB) (h8 : z.regs 8 = shift)
    (h10 : z.regs 10 = N) (h12 : z.regs 12 = 1) (h14 : z.regs 14 = Δ.val)
    (h18 : z.regs 18 = negCoef.val) (h20 : z.regs 20 = cBase + L + 1) :
    ∃ u, ExecWithin w bmUpdateJump z u
        (6 * (L + 1) + 10 * (degB + 1) + (9 * Nat.log 2 p + 38)) ∧
      u.regs 4 = tBase ∧ u.regs 5 = bBase ∧ u.regs 6 = N + 1 - L ∧ u.regs 7 = L ∧
      u.regs 8 = 1 ∧ u.regs 9 = Δ⁻¹.val ∧ u.regs 13 = 0 ∧ u.regs 20 = cBase + (N + 1 - L) + 1 ∧
      HoldsPoly cBase M p u.mem (C + Polynomial.C negCoef * X ^ shift * B) ∧
      HoldsPoly tBase L p u.mem C ∧
      Modifies ((Block.mk cBase (M + 1)).footprint ∪
        (Block.mk tBase (M + 1)).footprint) z.mem u.mem ∧
      (∀ i : Fin 21, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 10 ∨ i = 11 ∨ i = 12 →
        u.regs i = z.regs i) := by
  wram_exec * [bmUpdateJump]
  -- Phase 1: snapshot `C[0 .. L]` into temporary buffer `tBase`.
  let Pcopy (pos : ℕ) (v : Data 21) : Prop :=
    cBase ≤ pos ∧ v.regs 16 = tBase + (pos - cBase) ∧
    (∀ k < pos - cBase, v.mem (tBase + k) = (C.coeff k).val) ∧
    Modifies (Block.mk tBase (M + 1)).footprint z.mem v.mem
  wram_loop_count Pcopy limit (cBase + L + 1) cost 4 [h20]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hv16, hcop, hvm⟩
    set k := pos - cBase
    have hpos_eq : pos = cBase + k := by omega
    have hcv : m pos = (C.coeff k).val := by
      rw [hvm _ (Block.notMem_footprint (by omega)), hpos_eq]
      exact hC.coeff_mem k (by omega)
    wram_exec * [hpos, hv16, hcv]
    wram_simp * [hpos, hv16]
    have hw_t : Modifies (Block.mk tBase (M + 1)).footprint m
        (Function.update m (tBase + k) (C.coeff k).val) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    refine ⟨by omega, by omega, fun i hi => ?_, Modifies.trans_self hvm hw_t⟩
    simp only [Data.write_mem, Data.set_mem, Data.havoc_mem]
    by_cases hik : i = k
    · subst hik
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      exact hcop i (by omega)
  -- Phase 2: apply shifted AXPY to `C`, swap `B`/`T`, update `L`, and invert `Δ`.
  · rintro r m - ⟨-, -, hcop, hv1m⟩
    have hT_holds : HoldsPoly tBase L p m C := ⟨hC_deg, fun k hk => hcop k (by omega)⟩
    have hC1 := holdsPoly_frame hC
      (hdisj_ct.elim (fun h => Block.disj_right (by omega))
        (fun h => Block.disj_left (by omega))) hv1m
    have hB1 := holdsPoly_frame hB
      (hdisj_bt.elim (fun h => Block.disj_right (by omega))
        (fun h => Block.disj_left (by omega))) hv1m
    wram_exec *
    wram_call (bmAxpyCode_exec (Or.inl rfl) hB_deg hsh_deg hmod hc_fit hb_fit hdisj_cb)
      [hC1, hB1, h1, h3, h4, h7, h8, h12, h18] with v2 ⟨hC2, hv2m, hpres2⟩
    wram_simp at hv2m
    wram_exec *
    wram_call (ExecWithin.rename_post bmInvEmbed_injective (modInvCode_exec hΔ_ne hmod _
      (by simp only [Data.comap, bmInvEmbed, Function.comp_apply, Matrix.cons_val_zero]; wram_simp)
      (by simp only [Data.comap, bmInvEmbed, Function.comp_apply, Matrix.cons_val_one]
          regs_frame))) with v3 ⟨⟨hv3_inv, hv3_p, hv3_mem⟩, hv3_frame⟩
    simp only [bmInvEmbed, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons] at hv3_inv hv3_p hv3_mem
    wram_simp at hv3_mem
    have hlen_c : cBase + L + 1 - cBase = L + 1 := by omega
    refine ⟨by rw [hlen_c]; omega,
      by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, hv3_inv,
      by regs_frame, by regs_frame, hv3_mem.symm ▸ hC2,
      hv3_mem.symm ▸ holdsPoly_frame hT_holds
        (hdisj_ct.elim (fun h => Block.disj_left (by omega))
          (fun h => Block.disj_right (by omega))) hv2m,
      hv3_mem.symm ▸ Modifies.trans_self (Modifies.mono Finset.subset_union_right hv1m)
        (Modifies.mono Finset.subset_union_left hv2m), fun i hi => ?_⟩
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hv3_p.trans h1.symm | (regs_frame)

/-- Loop invariant for `berlekampMasseyCode` relating machine registers and memory at step `N`
to the functional state `bmRun s N`. -/
private structure BMStateInv {p : ℕ} [Fact p.Prime] (M seqBase cBase bBase tBase : ℕ)
    (s : ℕ → ZMod p) (xmem : ℕ → ℕ) (N : ℕ) (z : Data 21) : Prop where
  step_le : N ≤ 2 * M
  regM : z.regs 0 = M
  regP : z.regs 1 = p
  regSeq : z.regs 2 = seqBase
  regC : z.regs 3 = cBase
  regBT_swap : (z.regs 4 = bBase ∧ z.regs 5 = tBase) ∨ (z.regs 4 = tBase ∧ z.regs 5 = bBase)
  regL : z.regs 6 = (bmRun s N).L
  regDegB : z.regs 7 = (bmRun s N).degB
  regShift : z.regs 8 = (bmRun s N).shift
  regInvB : z.regs 9 = (bmRun s N).bPrev⁻¹.val
  regN : z.regs 10 = N
  regTwoM : z.regs 11 = 2 * M
  regOne : z.regs 12 = 1
  regZero : z.regs 13 = 0
  regCEnd : z.regs 20 = cBase + (bmRun s N).L + 1
  holdsC : HoldsPoly cBase M p z.mem (bmRun s N).C
  holdsB : HoldsPoly (z.regs 4) (bmRun s N).degB p z.mem (bmRun s N).B
  modifies : Modifies ((Block.mk cBase (M + 1)).footprint ∪
    ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint)) xmem z.mem

private theorem bmOuterBody_exec {w M p seqBase cBase bBase tBase N : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {h : Polynomial (ZMod p)} {xmem : ℕ → ℕ} {z : Data 21}
    (hN_lt : N < 2 * M) (hmon : h.Monic)
    (hmin : ∀ g : Polynomial (ZMod p),
      h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g s = 0)
    (hdegM : h.natDegree ≤ M)
    (hmod : Fits w (p * p + p + 4)) (hseq_fit : Fits w (seqBase + 2 * M + 2))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (ht_fit : Fits w (tBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    (hdisj_ct : cBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ cBase)
    (hdisj_bt : bBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ bBase)
    (hseq_z : HoldsSeq seqBase (2 * M) p z.mem s)
    (hI : BMStateInv M seqBase cBase bBase tBase s xmem N z) :
    ∃ z' t, ExecWithin w bmOuterBody z z' t ∧ t + 2 ≤ bmStepCost s N ∧
      BMStateInv M seqBase cBase bBase tBase s xmem (N + 1) z' := by
  obtain ⟨hN_le, h0, h1, h2, h3, hbt, h6, h7, h8, h9, h10, h11, h12, h13, h20, hC, hB, hzm⟩ := hI
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  have hrec := bmRun_recovers_minpoly hmon hmin hdegM
  set st := bmRun s N with hst
  have hinv : BMInv s N st := bmInv_run s N
  have hstL_le_M : st.L ≤ M := (hrec.length_le N hN_lt.le).trans hdegM
  obtain ⟨hstL_le_N, hsh_le_N1⟩ : st.L ≤ N ∧ st.shift ≤ N + 1 := by
    have := hinv.shift_pos
    rcases hinv.prev with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> omega
  obtain ⟨hfit_4, hfit_5⟩ : Fits w (z.regs 4 + M + 2) ∧ Fits w (z.regs 5 + M + 2) :=
    hbt.elim (fun ⟨a, b⟩ => a ▸ b ▸ ⟨hb_fit, ht_fit⟩) (fun ⟨a, b⟩ => a ▸ b ▸ ⟨ht_fit, hb_fit⟩)
  obtain ⟨hdisj_c4, hdisj_c5, hdisj_45⟩ :
      (cBase + M + 1 ≤ z.regs 4 ∨ z.regs 4 + M + 1 ≤ cBase) ∧
      (cBase + M + 1 ≤ z.regs 5 ∨ z.regs 5 + M + 1 ≤ cBase) ∧
      (z.regs 4 + M + 1 ≤ z.regs 5 ∨ z.regs 5 + M + 1 ≤ z.regs 4) :=
    hbt.elim (fun ⟨a, b⟩ => a ▸ b ▸ ⟨hdisj_cb, hdisj_ct, hdisj_bt⟩)
      (fun ⟨a, b⟩ => a ▸ b ▸ ⟨hdisj_ct, hdisj_cb, hdisj_bt.symm⟩)
  have hbt_sub : (Block.mk (z.regs 5) (M + 1)).footprint ⊆ (Block.mk cBase (M + 1)).footprint ∪
      ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint) :=
    hbt.elim (fun ⟨_, b⟩ => b ▸ Finset.subset_union_right.trans' Finset.subset_union_right)
      (fun ⟨_, b⟩ => b ▸ Finset.subset_union_right.trans' Finset.subset_union_left)
  have hsN : z.mem (seqBase + N) = (s N).val := hseq_z N hN_lt
  suffices hwp : WP w bmOuterBody z (fun z' t =>
      t + 2 ≤ bmStepCost s N ∧ BMStateInv M seqBase cBase bBase tBase s xmem (N + 1) z') by
    obtain ⟨z', t, he, ht, hI'⟩ := hwp
    exact ⟨z', t, he, ht, hI'⟩
  -- Phase 1: compute the discrepancy `Δ = bmDisc s st.C st.L N` in register `14`.
  wram_exec * [bmOuterBody, hsN]
  wram_call (bmDiscLoop_exec hN_lt hstL_le_M hstL_le_N hinv.gen.coeff_zero hmod hseq_fit hc_fit hC
    hseq_z (by regs_frame) (by regs_frame) (by wram_simp) (by wram_simp) (by wram_simp)
    (by regs_frame)) with u1 ⟨hu14, hu1m, hpres1⟩
  set Δ := bmDisc s st.C st.L N
  have hfit_sh1 : Fits w (st.shift + 1) := hseq_fit.of_le (by omega)
  by_cases hΔ0 : Δ = 0
  -- Phase 2a: `Δ = 0`, increment `shift` and `N`.
  · have h14_zero : u1.regs 14 = 0 := by rw [hu14, hΔ0, ZMod.val_zero]
    wram_exec * [h14_zero]
    have hst_next : bmRun s (N + 1) = { st with shift := st.shift + 1 } := by
      simp only [bmRun, bmStep, ← hst, show bmDisc s st.C st.L N = 0 from hΔ0, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · simp only [bmStepCost, ← hst, show bmDisc s st.C st.L N = 0 from hΔ0, ↓reduceIte]
      omega
    · refine ⟨by omega, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *,
        ?_, by wram_simp * [hst_next], by wram_simp * [hst_next], by wram_simp * [hst_next],
        by wram_simp * [hst_next], by wram_simp *, by wram_simp *, by wram_simp *,
        by wram_simp *, by wram_simp * [hst_next], ?_, ?_, ?_⟩
      · wram_simp *
        exact hbt
      · rw [hst_next]
        wram_simp [hu1m, hC]
      · rw [hst_next]
        wram_simp * [hu1m, hB]
      · wram_simp [hu1m, hzm]
  -- Phase 2b: `Δ ≠ 0`, compute `-Δ * bPrev⁻¹` and branch on `2 * L ≤ N`.
  · have h14_ne : u1.regs 14 ≠ 0 := fun h0' => hΔ0 ((ZMod.val_eq_zero Δ).mp (hu14 ▸ h0'))
    set coef : ZMod p := Δ * st.bPrev⁻¹
    have hcoef_ne : coef ≠ 0 := mul_ne_zero hΔ0 (inv_ne_zero hinv.bPrev_ne)
    obtain ⟨hneg_val, hfit_neg, -⟩ := zmod_neg_fits hcoef_ne hmod
    have _ := ZMod.val_lt Δ
    have _ := ZMod.val_lt st.bPrev⁻¹
    have hdim_eq : Δ.val * st.bPrev⁻¹.val % p = coef.val := zmod_val_mul Δ st.bPrev⁻¹
    have hsh_degB_eq : st.shift + st.degB = N + 1 - st.L := by
      have := hinv.shift_pos
      rcases hinv.prev with ⟨_, -, _, _, -⟩ | ⟨-, _, _, _, -, -⟩ <;> omega
    have hC_sub_eq : st.C + Polynomial.C (-coef) * X ^ st.shift * st.B =
        st.C - Polynomial.C coef * X ^ st.shift * st.B := by
      simp only [map_neg, neg_mul, sub_eq_add_neg]
    by_cases hjump : 2 * st.L ≤ N
    · have hLnext_le : N + 1 - st.L ≤ M := by
        have hinv' := (hrec.length_le (N + 1) (by omega)).trans hdegM
        simpa only [bmRun, bmStep, ← hst, show bmDisc s st.C st.L N ≠ 0 from hΔ0, hjump,
          ↓reduceIte] using hinv'
      wram_exec * [hu14, h14_ne, hdim_eq, hneg_val, show ¬ N < st.L + st.L by omega]
      wram_call (bmUpdateJump_exec (shift := st.shift) (negCoef := -coef) hΔ0 hinv.gen.deg_le
        hinv.B_deg hstL_le_M hLnext_le (by omega) hmod (hseq_fit.of_le (by omega))
        hc_fit hfit_4 hfit_5 hdisj_c4 hdisj_c5 hdisj_45 (hu1m.symm ▸ hC)
        (hu1m.symm ▸ hB) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
        (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
        (by regs_frame) (by wram_simp) (by regs_frame))
        with u2 ⟨hu2_4, hu2_5, hu2_6, hu2_7, hu2_8, hu2_9, hu2_13, hu2_20, hC', hT', hmod2, hpres2⟩
      wram_exec *
      have hst_next : bmRun s (N + 1) =
          { C := st.C - Polynomial.C coef * X ^ st.shift * st.B
            B := st.C
            L := N + 1 - st.L
            degB := st.L
            shift := 1
            bPrev := Δ } := by
        simp only [bmRun, bmStep, ← hst, show bmDisc s st.C st.L N ≠ 0 from hΔ0, hjump, ↓reduceIte]
        rfl
      refine ⟨?_, ?_⟩
      · simp only [bmStepCost, ← hst, show bmDisc s st.C st.L N ≠ 0 from hΔ0, hjump, ↓reduceIte]
        omega
      · refine ⟨by omega, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *, ?_,
          by wram_simp * [hst_next], by wram_simp * [hst_next], by wram_simp * [hst_next],
          by wram_simp * [hst_next], by wram_simp *, by wram_simp *, by wram_simp *,
          by wram_simp *, by wram_simp * [hst_next], ?_, ?_, ?_⟩
        · wram_simp *
          exact hbt.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)
        · rw [hst_next]
          wram_simp *
          exact hC_sub_eq ▸ hC'
        · rw [hst_next]
          wram_simp *
          exact hT'
        · wram_simp *
          exact Modifies.trans_self hzm
            (Modifies.mono (Finset.union_subset Finset.subset_union_left hbt_sub) (hu1m ▸ hmod2))
    · wram_exec * [hu14, h14_ne, hdim_eq, hneg_val, show N < st.L + st.L by omega]
      wram_call (bmUpdateNonJump_exec (negCoef := -coef) hinv.B_deg (by omega) hmod hc_fit
        hfit_4 hdisj_c4 (hu1m.symm ▸ hC) (hu1m.symm ▸ hB) (by regs_frame) (by regs_frame)
        (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp) hfit_sh1)
        with u2 ⟨hu2_8, hC', hmod2, hpres2⟩
      wram_exec *
      have hst_next : bmRun s (N + 1) =
          { st with
            C := st.C - Polynomial.C coef * X ^ st.shift * st.B
            shift := st.shift + 1 } := by
        simp only [bmRun, bmStep, ← hst, show bmDisc s st.C st.L N ≠ 0 from hΔ0, hjump, ↓reduceIte]
        rfl
      refine ⟨?_, ?_⟩
      · simp only [bmStepCost, ← hst, show bmDisc s st.C st.L N ≠ 0 from hΔ0, hjump, ↓reduceIte]
        omega
      · refine ⟨by omega, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *, ?_,
          by wram_simp * [hst_next], by wram_simp * [hst_next], by wram_simp * [hst_next],
          by wram_simp * [hst_next], by wram_simp *, by wram_simp *, by wram_simp *,
          by wram_simp *, by wram_simp * [hst_next], ?_, ?_, ?_⟩
        · wram_simp *
          exact hbt
        · rw [hst_next]
          wram_simp *
          exact hC_sub_eq ▸ hC'
        · rw [hst_next]
          wram_simp *
          exact holdsPoly_frame hB
            (hdisj_c4.elim (fun h => Block.disj_left (by omega))
              (fun h => Block.disj_right (by omega))) (hu1m ▸ hmod2)
        · wram_simp *
          exact Modifies.trans_self hzm
            (Modifies.mono Finset.subset_union_left (hu1m ▸ hmod2))

/-- Execution specification for `berlekampMasseyCode`: synthesizes `revPoly h.natDegree h` at
`cBase` and returns `h.natDegree` in register `6` in at most
`(31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 p + 71) + 24` instructions. -/
theorem berlekampMasseyCode_exec {w M p seqBase cBase bBase tBase : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {h : Polynomial (ZMod p)}
    (hmon : h.Monic)
    (hmin : ∀ g : Polynomial (ZMod p),
      h ∣ g ↔ Polynomial.aeval Cslib.LinearRecurringSeq.shift g s = 0)
    (hdegM : h.natDegree ≤ M) (hmod : Fits w (p * p + p + 4))
    (hseq_fit : Fits w (seqBase + 2 * M + 2)) (hc_fit : Fits w (cBase + M + 2))
    (hb_fit : Fits w (bBase + M + 2)) (ht_fit : Fits w (tBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    (hdisj_ct : cBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ cBase)
    (hdisj_bt : bBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ bBase)
    (hdisj_sc : seqBase + 2 * M ≤ cBase ∨ cBase + M + 1 ≤ seqBase)
    (hdisj_sb : seqBase + 2 * M ≤ bBase ∨ bBase + M + 1 ≤ seqBase)
    (hdisj_st : seqBase + 2 * M ≤ tBase ∨ tBase + M + 1 ≤ seqBase)
    {x : Data 21} (hseq : HoldsSeq seqBase (2 * M) p x.mem s)
    (hM : x.regs 0 = M) (hp : x.regs 1 = p)
    (hseq_reg : x.regs 2 = seqBase) (hc_reg : x.regs 3 = cBase)
    (hb_reg : x.regs 4 = bBase) (ht_reg : x.regs 5 = tBase) :
    ∃ y, ExecWithin w berlekampMasseyCode x y
        ((31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 p + 71) + 24) ∧
      y.regs 6 = h.natDegree ∧ HoldsPoly cBase h.natDegree p y.mem (revPoly h.natDegree h) ∧
      Modifies ((Block.mk cBase (M + 1)).footprint ∪
        ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint)) x.mem y.mem := by
  obtain ⟨_, _, hfit_1⟩ := fits_mod_p_basics hmod
  have hrec := bmRun_recovers_minpoly hmon hmin hdegM
  let F : Finset ℕ := (Block.mk cBase (M + 1)).footprint ∪
    ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint)
  have hseq_disj : ∀ a ∈ F, a < seqBase ∨ seqBase + 2 * M ≤ a := fun a ha => by
    simp only [F, Finset.mem_union, Block.mem_footprint, Block.Owns] at ha
    rcases ha with h1 | h2 | h3 <;> omega
  -- Phase 1: zero-initialize the `C` buffer `[cBase, cBase + M]`.
  wram_exec [berlekampMasseyCode, hM, hc_reg]
  let P0 (pos : ℕ) (z : Data 21) : Prop :=
    cBase ≤ pos ∧ (∀ k < pos - cBase, z.mem (cBase + k) = 0) ∧ Modifies F x.mem z.mem
  wram_loop_count P0 limit (cBase + M + 1) cost 2 [hc_reg]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hzero, hzm⟩
    wram_exec [hpos]
    wram_simp [hpos]
    refine ⟨by omega, fun k hk => ?_, Modifies.trans_self hzm
      (Modifies.mono Finset.subset_union_left (Modifies.write_of_owns ⟨by omega, by omega⟩ _))⟩
    simp only [Data.write_mem, Data.havoc_mem]
    by_cases hkeq : cBase + k = pos
    · rw [hkeq]
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hkeq]
      exact hzero k (by omega)
  -- Phase 2: run the `2 * M`-step outer Berlekamp–Massey loop under `BMStateInv`.
  · rintro r m - ⟨-, hzero0, hz0m⟩
    wram_exec [hc_reg, hb_reg]
    let μ (N : ℕ) : ℕ := ∑ k ∈ Finset.Ico N (2 * M), bmStepCost s k
    refine WP.of_loop_potential_state (BMStateInv M seqBase cBase bBase tBase s x.mem) μ ?_
      (s := 0) ?_ ?_
    · rintro N z hI hc
      have hN_lt : N < 2 * M := by
        simpa only [Cond.holds_lt, hI.regN, hI.regTwoM] using hc
      obtain ⟨z', t, he, ht, hI'⟩ := bmOuterBody_exec hN_lt hmon hmin hdegM hmod hseq_fit hc_fit
        hb_fit ht_fit hdisj_cb hdisj_ct hdisj_bt (holdsSeq_frame hseq hseq_disj hI.modifies) hI
      refine ⟨N + 1, z', t, he, hI', ?_⟩
      dsimp only [μ]
      rw [Finset.sum_eq_sum_Ico_succ_bot hN_lt]
      omega
    · have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
      have hmod0 : Modifies F x.mem (Function.update (Function.update m cBase 1) bBase 1) :=
        Modifies.trans_self (Modifies.trans_self hz0m (Modifies.mono Finset.subset_union_left
          (Modifies.write_of_owns ⟨by omega, by omega⟩ _)))
          (Modifies.mono (Finset.subset_union_right.trans' Finset.subset_union_left)
            (Modifies.write_of_owns ⟨by omega, by omega⟩ _))
      have hC0_holds :
          HoldsPoly cBase M p (Function.update (Function.update m cBase 1) bBase 1) 1 :=
        ⟨by simp, fun j hj => by
          rw [Function.update_of_ne (by omega)]
          cases j with
          | zero => simp [h1val]
          | succ j' =>
            rw [Function.update_of_ne (by omega)]
            simp [Polynomial.coeff_one, hzero0 (j' + 1) (by omega)]⟩
      have hB0_holds :
          HoldsPoly bBase 0 p (Function.update (Function.update m cBase 1) bBase 1) 1 :=
        ⟨by simp, fun j hj => by
          obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
          simp [h1val]⟩
      refine ⟨Nat.zero_le _, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *,
        Or.inl ⟨by wram_simp *, by wram_simp *⟩,
        by wram_simp * [bmRun, bmInit], by wram_simp * [bmRun, bmInit],
        by wram_simp * [bmRun, bmInit], by wram_simp * [bmRun, bmInit, inv_one, h1val],
        by wram_simp *, ?_, by wram_simp *, by wram_simp *, by wram_simp * [bmRun, bmInit],
        ?_, ?_, ?_⟩
      · wram_simp *
        omega
      · wram_simp * [bmRun, bmInit]
        exact hC0_holds
      · wram_simp * [bmRun, bmInit]
        exact hB0_holds
      · wram_simp *
        exact hmod0
    · rintro N y hI hstop
      have hN_eq : N = 2 * M := by
        have hle := hI.step_le
        have h10 := hI.regN
        have h11 := hI.regTwoM
        simp only [Cond.holds_lt, h10, h11] at hstop
        omega
      subst hN_eq
      have hC_eq : (bmRun s (2 * M)).C = revPoly h.natDegree h := by
        have hrr := revPoly_revPoly (hrec.length_eq ▸ (bmInv_run s (2 * M)).gen.deg_le)
        rw [← hrec.length_eq, hrec.revPoly_eq] at hrr
        exact hrec.length_eq ▸ hrr.symm
      have hsum_bd := bmStepCost_sum_le hmon hmin hdegM
      refine ⟨?_, hI.regL.trans hrec.length_eq,
        ⟨hC_eq ▸ hrec.length_eq ▸ (bmInv_run s (2 * M)).gen.deg_le,
         fun j hj => hC_eq ▸ hI.holdsC.coeff_mem j (hj.trans hdegM)⟩, hI.modifies⟩
      dsimp only [μ]
      rw [Nat.Ico_zero_eq_range]
      omega

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal
