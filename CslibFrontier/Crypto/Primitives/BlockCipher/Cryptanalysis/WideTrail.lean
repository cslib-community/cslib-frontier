/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.BlockCipher.Cryptanalysis.DifferentialLinear
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Daemen–Rijmen Wide-Trail Strategy, Branch Number, and AES MixColumns

This module formalizes the combinatorial and algebraic core of the Daemen–Rijmen wide-trail design
strategy ([DaemenRijmen2001], [DaemenRijmen2002], locator not verified) for Substitution–Permutation
Network (SPN) block ciphers such as AES ([NIST2023FIPS197], locator not verified):

1. **Bundle weight (`bundleWeight`), branch number (`branchNumber`), Singleton bound, and MDS
   diffusion (`IsMDS`)**: for a diffusion map `M : (Fin k → α) → (Fin k → α)`, we prove the
   Singleton upper bound `branchNumber M ≤ k + 1` (`branchNumber_le_add_one`), characterize MDS
   maps `IsMDS M ↔ branchNumber M = k + 1` (`isMDS_iff_branchNumber`), and for `k × k` matrices
   `M` over any field `F` prove equivalence with:
   * every `k × k` submatrix of the systematic matrix `[I; M]` having trivial kernel
     (`isMDS_mulVec_iff_systematic_submatrix_trivial_kernel`) and nonzero determinant
     (`isMDS_mulVec_iff_systematic_submatrix_det_ne_zero`), and
   * every square submatrix of `M` (equivalently every monotone `r × r` submatrix) having nonzero
     determinant (`isMDS_mulVec_iff_forall_submatrix_det_ne_zero`,
     `isMDS_mulVec_iff_forall_orderEmb_submatrix_det_ne_zero`).
2. **SPN state matrix (`State`, `State4x4`), `shiftRows`, `mixColumns`, and 2- and 4-round
   trails**:
   we prove the column-spread inequalities for distinct-column `shiftRows`
   (`bundleWeight_stateCol_le_activeColCount_shiftRows`,
   `bundleWeight_stateCol_shiftRows_le_activeColCount`), the 2-round active S-box lower bound
   (`twoRoundTrail_activeSBoxes_ge_branchNumber`), the general `k × k` 4-round bound
   `branchNumber M ^ 2 ≤ t.activeSBoxes` (`wideTrail_fourRound_activeSBoxes_ge_sq`), and the
   headline AES-style `4 × 4` MDS 4-round theorem **`25 ≤ t.activeSBoxes`**
   (`wideTrail_fourRound_activeSBoxes_ge_25`).
3. **Concrete AES MixColumns over `GF(2⁸)`**: using the FIPS 197 circulant matrix `[2, 3, 1, 1]`
   over `Cslib.BinaryField 8` (and the executable byte-level `Cslib.Crypto.AES.mul` counterpart
   `aesMixColumnsByte`), we prove `aesMixColumnsMatrix ^ 4 = 1`, verify all `1 × 1`, `2 × 2`,
   `3 × 3`, and `4 × 4` minors are nonzero, and establish **`branchNumber aesMixColumns = 5`**
   (`branchNumber_aesMixColumns`, `isMDS_aesMixColumns`, `branchNumber_aesMixColumnsByte`),
   yielding `≥ 25` active S-boxes on every nonzero 4-round AES trail
   (`wideTrail_aes_fourRound_activeSBoxes_ge_25`,
   `wideTrail_aesByte_fourRound_activeSBoxes_ge_25`).
4. **Negative and non-vacuity witnesses**: we prove that the identity diffusion layer `M = id`
   (`branchNumber = 2`) permits a nonzero 4-round trail activating **only `4` S-boxes**
   (`exists_id_fourRoundTrail_activeSBoxes_eq_four`), and include inline checked witnesses for a
   concrete nonzero 4-round `aesMixColumnsByte` trail activating `33 ≥ 25` S-boxes.

## Main definitions

* `Cslib.Crypto.BlockCipher.Cryptanalysis.bundleWeight`: Hamming weight of a `k`-bundle vector.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.branchNumber`: differential/linear branch number `β(M)`.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.IsMDS`: MDS diffusion predicate
  (`branchNumber M = k + 1`).
* `Cslib.Crypto.BlockCipher.Cryptanalysis.systematicMatrix`: systematic `[I; M]` block matrix.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.State`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.State4x4`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.shiftRows`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.mixColumns`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.SameActivePattern`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.TwoRoundTrail`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.FourRoundTrail`: SPN state and trail model.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.aesMixColumnsMatrix`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.aesMixColumns`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.aesMixColumnsByte`: AES MixColumns over `GF(2⁸)` and
  bytes.

## Main results

* `Cslib.Crypto.BlockCipher.Cryptanalysis.branchNumber_le_add_one`: Singleton bound `β(M) ≤ k + 1`.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.isMDS_mulVec_iff_systematic_submatrix_trivial_kernel`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.isMDS_mulVec_iff_forall_submatrix_det_ne_zero`: MDS
  matrix characterizations.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.twoRoundTrail_activeSBoxes_ge_branchNumber`: 2-round
  active S-box lower bound.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.wideTrail_fourRound_activeSBoxes_ge_sq`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.wideTrail_fourRound_activeSBoxes_ge_25`: Daemen–Rijmen
  4-round wide-trail bounds (`≥ β(M)²` and `≥ 25` for `4 × 4` MDS).
* `Cslib.Crypto.BlockCipher.Cryptanalysis.branchNumber_aesMixColumns`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.wideTrail_aes_fourRound_activeSBoxes_ge_25`: AES
  MixColumns achieves `β = 5` and enforces `≥ 25` active S-boxes in 4 rounds.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.exists_id_fourRoundTrail_activeSBoxes_eq_four`: negative
  witness showing `M = id` (`β = 2`) admits a nonzero 4-round trail with only `4` active S-boxes.

## References

* [J. Daemen and V. Rijmen, *The Wide Trail Design Strategy*][DaemenRijmen2001] (locator not
  verified).
* [J. Daemen and V. Rijmen, *The Design of Rijndael: AES -- The Advanced Encryption Standard*]
  [DaemenRijmen2002] (locator not verified).
* [NIST, *Advanced Encryption Standard (AES)*, FIPS 197][NIST2023FIPS197] (locator not verified).
* [R. C. Singleton, *Maximum distance q-nary codes*][Singleton1964] (locator not verified).
-/

public section

namespace Cslib.Crypto.BlockCipher.Cryptanalysis

open Finset Matrix
open scoped BigOperators

/-! ### Bundle Weight, Branch Number, Singleton Bound, and MDS Characterization -/

section BranchNumber

variable {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]

/-- The **bundle (Hamming) weight** of a `k`-bundle vector `x : Fin k → α`: the number of nonzero
coordinates `i : Fin k`. -/
@[expose] def bundleWeight (x : Fin k → α) : ℕ :=
  (Finset.univ.filter fun i : Fin k => x i ≠ 0).card

/-- The zero vector has bundle weight `0`. -/
@[simp, scoped grind =]
theorem bundleWeight_zero : bundleWeight (0 : Fin k → α) = 0 := by
  simp only [bundleWeight, Pi.zero_apply, ne_eq, not_true_eq_false, Finset.filter_false,
    Finset.card_empty]

/-- A vector has bundle weight `0` iff it is the zero vector. -/
@[simp, scoped grind =]
theorem bundleWeight_eq_zero_iff (x : Fin k → α) : bundleWeight x = 0 ↔ x = 0 := by
  unfold bundleWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    have hi := h (Finset.mem_univ i)
    push Not at hi
    exact hi
  · intro h i _
    rw [h]
    simp only [Pi.zero_apply, ne_eq, not_true_eq_false, not_false_eq_true]

/-- A vector has positive bundle weight iff it is nonzero. -/
theorem bundleWeight_pos_iff (x : Fin k → α) : 0 < bundleWeight x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, bundleWeight_eq_zero_iff]

/-- Bundle weight is at most the number of coordinates `k`. -/
theorem bundleWeight_le (x : Fin k → α) : bundleWeight x ≤ k :=
  (Finset.card_filter_le _ _).trans_eq (by simp only [Finset.card_univ, Fintype.card_fin])

scoped grind_pattern bundleWeight_le => bundleWeight x

/-- A single-coordinate nonzero vector `Pi.single i a` has bundle weight `1`. -/
theorem bundleWeight_single (i : Fin k) {a : α} (ha : a ≠ 0) :
    bundleWeight (Pi.single i a) = 1 := by
  unfold bundleWeight
  have hfilt : (Finset.univ.filter fun j : Fin k => (Pi.single i a : Fin k → α) j ≠ 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Pi.single_apply]
    by_cases hji : j = i
    · rw [hji, ite_eq_left rfl]
      exact ⟨fun _ => rfl, fun _ => ha⟩
    · rw [ite_eq_right hji]
      exact ⟨fun h => (h rfl).elim, fun h => (hji h).elim⟩
  rw [hfilt, Finset.card_singleton]

/-- Applying any zero-preserving bijection coordinatewise preserves bundle weight. -/
theorem bundleWeight_map_of_zero_iff {β : Type*} [Zero β] [DecidableEq β]
    (f : α → β) (hf : ∀ a, f a = 0 ↔ a = 0) (x : Fin k → α) :
    bundleWeight (fun i => f (x i)) = bundleWeight x := by
  unfold bundleWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, hf]

/-- Two vectors with identical zero/nonzero support have identical bundle weight. -/
theorem bundleWeight_eq_of_zero_iff {β : Type*} [Zero β] [DecidableEq β]
    {x : Fin k → α} {y : Fin k → β} (h : ∀ i, y i = 0 ↔ x i = 0) :
    bundleWeight y = bundleWeight x := by
  unfold bundleWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, h]

/-- The **branch number** `β(M) = min_{x ≠ 0} (wt(x) + wt(M x))` of a bundle trail-propagation
map `M : (Fin k → α) → (Fin k → α)` (the column diffusion matrix `M_col` for differential trails,
or its inverse transpose `(M_col⁻¹)ᵀ` for linear trails). The underlying set is guaranteed nonempty
whenever `1 ≤ k` and `Nontrivial α`, and all characterizations require those hypotheses. -/
@[expose] noncomputable def branchNumber (M : (Fin k → α) → (Fin k → α)) : ℕ :=
  sInf { n : ℕ | ∃ x : Fin k → α, x ≠ 0 ∧ bundleWeight x + bundleWeight (M x) = n }

/-- Every nonzero input vector `x` satisfies
`branchNumber M ≤ bundleWeight x + bundleWeight (M x)`. -/
theorem branchNumber_le (M : (Fin k → α) → (Fin k → α)) {x : Fin k → α} (hx : x ≠ 0) :
    branchNumber M ≤ bundleWeight x + bundleWeight (M x) :=
  Nat.sInf_le ⟨x, hx, rfl⟩

scoped grind_pattern branchNumber_le => branchNumber M, bundleWeight x

/-- Lower-bound characterization of `branchNumber M` when `k ≥ 1` and `α` is nontrivial. -/
theorem le_branchNumber_iff [Nontrivial α] (hk : 1 ≤ k)
    (M : (Fin k → α) → (Fin k → α)) {b : ℕ} :
    b ≤ branchNumber M ↔ ∀ x : Fin k → α, x ≠ 0 → b ≤ bundleWeight x + bundleWeight (M x) := by
  have hne : ({ n : ℕ | ∃ x : Fin k → α, x ≠ 0 ∧ bundleWeight x + bundleWeight (M x) = n }).Nonempty
      := by
    obtain ⟨a, ha⟩ := exists_ne (0 : α)
    let x : Fin k → α := Pi.single ⟨0, hk⟩ a
    have hx : x ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hk⟩
      simp only [x, Pi.single_eq_same, Pi.zero_apply] at this
      exact ha this
    exact ⟨_, x, hx, rfl⟩
  unfold branchNumber
  rw [le_csInf_iff (OrderBot.bddBelow _) hne]
  constructor
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-- **Singleton bound for diffusion branch number**: for `k ≥ 1` and nontrivial `α`,
`branchNumber M ≤ k + 1` (attained by evaluating at a weight-`1` basis vector `e₀`)
([Singleton1964], [DaemenRijmen2002], locator not verified). -/
theorem branchNumber_le_add_one [Nontrivial α] (hk : 1 ≤ k)
    (M : (Fin k → α) → (Fin k → α)) :
    branchNumber M ≤ k + 1 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : α)
  let e0 : Fin k → α := Pi.single ⟨0, hk⟩ a
  have he0 : e0 ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hk⟩
    simp only [e0, Pi.single_eq_same, Pi.zero_apply] at this
    exact ha this
  have hle := branchNumber_le M he0
  have hw0 : bundleWeight e0 = 1 := bundleWeight_single ⟨0, hk⟩ ha
  have hwM : bundleWeight (M e0) ≤ k := bundleWeight_le (M e0)
  omega

/-- Any map with trivial zero-fiber (`M x = 0 → x = 0`) has branch number at least `2`. -/
theorem two_le_branchNumber_of_zero_fiber [Nontrivial α] (hk : 1 ≤ k)
    (M : (Fin k → α) → (Fin k → α)) (hker : ∀ x, M x = 0 → x = 0) :
    2 ≤ branchNumber M := by
  rw [le_branchNumber_iff hk]
  intro x hx
  have h1 : 1 ≤ bundleWeight x := (bundleWeight_pos_iff x).mpr hx
  have hMx : M x ≠ 0 := fun h => hx (hker x h)
  have h2 : 1 ≤ bundleWeight (M x) := (bundleWeight_pos_iff (M x)).mpr hMx
  omega

/-- The identity diffusion map has branch number `2` for every `k ≥ 1` and nontrivial `α`. -/
@[simp, scoped grind =]
theorem branchNumber_id [Nontrivial α] (hk : 1 ≤ k) :
    branchNumber (id : (Fin k → α) → (Fin k → α)) = 2 := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := exists_ne (0 : α)
    let e0 : Fin k → α := Pi.single ⟨0, hk⟩ a
    have he0 : e0 ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hk⟩
      simp only [e0, Pi.single_eq_same, Pi.zero_apply] at this
      exact ha this
    have hle := branchNumber_le (id : (Fin k → α) → (Fin k → α)) he0
    have hw : bundleWeight e0 = 1 := bundleWeight_single ⟨0, hk⟩ ha
    simp only [id_eq, hw] at hle
    exact hle
  · exact two_le_branchNumber_of_zero_fiber hk id fun _ h => h

/-- Transporting `branchNumber` along any zero-preserving equivalence `e : α ≃ β`. -/
theorem branchNumber_congr_equiv {β : Type*} [Zero β] [DecidableEq β]
    (e : α ≃ β) (he0 : e 0 = 0) (M : (Fin k → α) → (Fin k → α)) :
    branchNumber (fun y : Fin k → β => fun i => e (M (fun j => e.symm (y j)) i)) =
      branchNumber M := by
  have he_iff : ∀ a : α, e a = 0 ↔ a = 0 := fun a => by
    constructor
    · intro h
      exact e.injective (h.trans he0.symm)
    · intro h
      rw [h, he0]
  have he_symm_iff : ∀ b : β, e.symm b = 0 ↔ b = 0 := fun b => by
    rw [← he_iff (e.symm b), e.apply_symm_apply]
  unfold branchNumber
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    let x : Fin k → α := fun j => e.symm (y j)
    have hx : x ≠ 0 := by
      intro h0
      apply hy
      funext j
      exact (he_symm_iff (y j)).mp (congrFun h0 j)
    refine ⟨x, hx, ?_⟩
    rw [bundleWeight_map_of_zero_iff e he_iff (M x),
      bundleWeight_map_of_zero_iff e.symm he_symm_iff y]
  · rintro ⟨x, hx, rfl⟩
    let y : Fin k → β := fun j => e (x j)
    have hy : y ≠ 0 := by
      intro h0
      apply hx
      funext j
      exact (he_iff (x j)).mp (congrFun h0 j)
    refine ⟨y, hy, ?_⟩
    have hxy : (fun j => e.symm (y j)) = x := funext fun j => e.symm_apply_apply (x j)
    rw [hxy, bundleWeight_map_of_zero_iff e he_iff (M x),
      bundleWeight_map_of_zero_iff e he_iff x]

/-- A diffusion map `M : (Fin k → α) → (Fin k → α)` is **Maximum Distance Separable (MDS)** if
its branch number attains the Singleton bound `k + 1`. -/
def IsMDS (M : (Fin k → α) → (Fin k → α)) : Prop :=
  branchNumber M = k + 1

/-- Specification of `IsMDS` as `branchNumber M = k + 1`. -/
theorem isMDS_iff_branchNumber (M : (Fin k → α) → (Fin k → α)) :
    IsMDS M ↔ branchNumber M = k + 1 := Iff.rfl

/-- Every MDS diffusion map has trivial zero-fiber (`M x = 0 → x = 0`). -/
theorem zero_of_isMDS_apply_eq_zero {M : (Fin k → α) → (Fin k → α)}
    (hM : IsMDS M) {x : Fin k → α} (hx : M x = 0) : x = 0 := by
  by_contra hne
  have hle := branchNumber_le M hne
  rw [isMDS_iff_branchNumber] at hM
  rw [hM, hx, bundleWeight_zero, add_zero] at hle
  have hwk := bundleWeight_le x
  omega

end BranchNumber

/-! ### MDS Matrix Characterizations over a Field -/

section MDSMatrix

variable {F : Type*} [Field F] [DecidableEq F] {k : ℕ}

/-- The `(Fin k ⊕ Fin k) × (Fin k)` systematic generator matrix `[I; M]` sending `x` to
`Sum.elim x (M *ᵥ x)`. -/
@[expose] def systematicMatrix (M : Matrix (Fin k) (Fin k) F) :
    Matrix (Fin k ⊕ Fin k) (Fin k) F :=
  Matrix.of fun i j =>
    Sum.elim (fun r => (1 : Matrix (Fin k) (Fin k) F) r j) (fun r => M r j) i

omit [DecidableEq F] in
/-- Applying `systematicMatrix M` to `x` produces `Sum.elim x (M *ᵥ x)`. -/
@[simp, scoped grind =]
theorem systematicMatrix_mulVec (M : Matrix (Fin k) (Fin k) F) (x : Fin k → F) :
    (systematicMatrix M).mulVec x = Sum.elim x (M.mulVec x) := by
  ext i
  cases i with
  | inl r =>
    simp only [Matrix.mulVec, dotProduct, systematicMatrix, Matrix.of_apply, Sum.elim_inl,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | inr r =>
    simp only [Matrix.mulVec, dotProduct, systematicMatrix, Matrix.of_apply, Sum.elim_inr]

/-- Equivalence between `IsMDS M.mulVec` and every `k × k` row-submatrix of the systematic matrix
`[I; M]` having trivial kernel ([Singleton1964], [DaemenRijmen2002], locator not verified). -/
theorem isMDS_mulVec_iff_systematic_submatrix_trivial_kernel (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin k) F) :
    IsMDS M.mulVec ↔
      ∀ (S : Fin k ↪ Fin k ⊕ Fin k) (x : Fin k → F),
        ((systematicMatrix M).submatrix S id).mulVec x = 0 → x = 0 := by
  have hzero_card : ∀ x : Fin k → F,
      (Finset.univ.filter fun p : Fin k ⊕ Fin k => Sum.elim x (M.mulVec x) p = 0).card +
        (bundleWeight x + bundleWeight (M.mulVec x)) = 2 * k := by
    intro x
    have hnz : (Finset.univ.filter fun p : Fin k ⊕ Fin k => ¬ Sum.elim x (M.mulVec x) p = 0).card =
        bundleWeight x + bundleWeight (M.mulVec x) := by
      unfold bundleWeight
      rw [← Finset.card_disjSum]
      congr 1
      ext p
      cases p <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl,
        Sum.elim_inr, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, ne_eq]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k ⊕ Fin k)))
      (p := fun p => Sum.elim x (M.mulVec x) p = 0)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hpart
    omega
  rw [isMDS_iff_branchNumber]
  constructor
  · intro hMDS S x hx
    by_contra hne
    have hsub : Finset.univ.map S ⊆
        Finset.univ.filter fun p : Fin k ⊕ Fin k => Sum.elim x (M.mulVec x) p = 0 := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hi : ((systematicMatrix M).mulVec x) (S i) = 0 := congrFun hx i
      rwa [systematicMatrix_mulVec] at hi
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
    have hzc := hzero_card x
    have hbn := branchNumber_le M.mulVec hne
    rw [hMDS] at hbn
    omega
  · intro hker
    apply le_antisymm (branchNumber_le_add_one hk M.mulVec)
    rw [le_branchNumber_iff hk]
    intro x hx
    by_contra hlt
    push Not at hlt
    have hzc := hzero_card x
    have hZ_ge : k ≤
        (Finset.univ.filter fun p : Fin k ⊕ Fin k => Sum.elim x (M.mulVec x) p = 0).card := by
      omega
    obtain ⟨T, hTZ, hTcard⟩ := Finset.exists_subset_card_eq hZ_ge
    let eT : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe, hTcard])).symm
    let S : Fin k ↪ Fin k ⊕ Fin k := eT.toEmbedding.trans (Function.Embedding.subtype _)
    have hSx : ((systematicMatrix M).submatrix S id).mulVec x = 0 := by
      ext i
      change ((systematicMatrix M).mulVec x) (S i) = 0
      rw [systematicMatrix_mulVec]
      exact (Finset.mem_filter.mp (hTZ (eT i).property)).2
    exact hx (hker S x hSx)

/-- Equivalence between `IsMDS M.mulVec` and every `k × k` row-submatrix of `[I; M]` having
nonzero determinant. -/
theorem isMDS_mulVec_iff_systematic_submatrix_det_ne_zero (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin k) F) :
    IsMDS M.mulVec ↔
      ∀ (S : Fin k ↪ Fin k ⊕ Fin k), ((systematicMatrix M).submatrix S id).det ≠ 0 := by
  rw [isMDS_mulVec_iff_systematic_submatrix_trivial_kernel hk]
  refine forall_congr' fun S => ?_
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  push Not
  exact ⟨fun h x hx hmul => hx (h x hmul), fun h x hmul => by_contra fun hx => h x hx hmul⟩

omit [DecidableEq F] in
private theorem det_submatrix_ne_zero_of_equiv {r : ℕ} (A : Matrix (Fin r) (Fin r) F)
    (σ τ : Fin r ≃ Fin r) (hA : A.det ≠ 0) :
    (A.submatrix σ τ).det ≠ 0 := by
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff] at hA ⊢
  intro ⟨v, hv, hmul⟩
  apply hA
  refine ⟨v ∘ τ.symm, ?_, ?_⟩
  · intro h0
    apply hv
    funext j
    have := congrFun h0 (τ j)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using this
  · ext i
    have h := congrFun hmul (σ.symm i)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Pi.zero_apply] at h ⊢
    calc
      ∑ j : Fin r, A i j * v (τ.symm j)
          = ∑ j : Fin r, A i (τ j) * v (τ.symm (τ j)) :=
            (Equiv.sum_comp τ fun j => A i j * v (τ.symm j)).symm
      _ = ∑ j : Fin r, A i (τ j) * v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Equiv.symm_apply_apply]
      _ = 0 := h

/-- **MacWilliams–Sloane / Daemen–Rijmen minor characterization of MDS matrices**: a `k × k`
matrix `M` over a field `F` (`k ≥ 1`) is MDS iff every square submatrix of `M` is nonsingular
([DaemenRijmen2002], [Singleton1964], locator not verified). -/
theorem isMDS_mulVec_iff_forall_submatrix_det_ne_zero (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin k) F) :
    IsMDS M.mulVec ↔ ∀ (r : ℕ) (I J : Fin r ↪ Fin k), (M.submatrix I J).det ≠ 0 := by
  rw [isMDS_iff_branchNumber]
  constructor
  · intro hMDS r I J
    rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv, hmul⟩
    let x : Fin k → F := Function.extend J v 0
    have hx_J : ∀ j₀, x (J j₀) = v j₀ := fun j₀ => J.injective.extend_apply v 0 j₀
    have hx_out : ∀ j ∉ Finset.univ.map J, x j = 0 := fun j hj =>
      Function.extend_apply' v (0 : Fin k → F) j fun ⟨j₀, h⟩ =>
        hj (Finset.mem_map.mpr ⟨j₀, Finset.mem_univ _, h⟩)
    have hx_ne : x ≠ 0 := fun h0 =>
      hv (funext fun j₀ => by simpa only [hx_J, Pi.zero_apply] using congrFun h0 (J j₀))
    have hwx : bundleWeight x ≤ r := by
      have hsub : (Finset.univ.filter fun j => x j ≠ 0) ⊆ Finset.univ.map J := fun j hj =>
        by_contra fun hnot => (Finset.mem_filter.mp hj).2 (hx_out j hnot)
      exact (Finset.card_le_card hsub).trans_eq (by
        simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin])
    have hMx_I : ∀ i₀, M.mulVec x (I i₀) = 0 := fun i₀ => by
      have hsum : M.mulVec x (I i₀) = ∑ j ∈ Finset.univ.map J, M (I i₀) j * x j := by
        unfold Matrix.mulVec dotProduct
        exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          rw [hx_out j hj, mul_zero]).symm
      rw [hsum, Finset.sum_map]
      have hcongr : ∑ j₀ : Fin r, M (I i₀) (J j₀) * x (J j₀) =
          ((M.submatrix I J).mulVec v) i₀ :=
        Finset.sum_congr rfl fun j₀ _ => by
          rw [hx_J j₀]
          rfl
      rw [hcongr, hmul]
      rfl
    have hwMx : bundleWeight (M.mulVec x) ≤ k - r := by
      have hdisj : Disjoint (Finset.univ.filter fun i => M.mulVec x i ≠ 0) (Finset.univ.map I) :=
        Finset.disjoint_left.mpr fun i hi hI => by
          obtain ⟨i₀, _, rfl⟩ := Finset.mem_map.mp hI
          exact (Finset.mem_filter.mp hi).2 (hMx_I i₀)
      have hu := Finset.card_union_of_disjoint hdisj
      have hle_k : ((Finset.univ.filter fun i => M.mulVec x i ≠ 0) ∪ Finset.univ.map I).card ≤ k :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hcardI : (Finset.univ.map I).card = r := by
        simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      change (Finset.univ.filter fun i => M.mulVec x i ≠ 0).card ≤ k - r
      omega
    have hr_le : r ≤ k := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective I I.injective
    have hbn := branchNumber_le M.mulVec hx_ne
    rw [hMDS] at hbn
    omega
  · intro hdet
    apply le_antisymm (branchNumber_le_add_one hk M.mulVec)
    rw [le_branchNumber_iff hk]
    intro x hx
    by_contra hlt
    push Not at hlt
    let suppX : Finset (Fin k) := Finset.univ.filter fun j => x j ≠ 0
    let zeroY : Finset (Fin k) := Finset.univ.filter fun i => M.mulVec x i = 0
    have hr_pos : 0 < suppX.card := (bundleWeight_pos_iff x).mpr hx
    have hpartY := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i => M.mulVec x i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at hpartY
    have hr_le_zeroY : suppX.card ≤ zeroY.card := by
      have h1 : bundleWeight x = suppX.card := rfl
      have h2 : bundleWeight (M.mulVec x) =
          (Finset.univ.filter fun i => ¬ M.mulVec x i = 0).card := rfl
      have h3 : zeroY.card = (Finset.univ.filter fun i => M.mulVec x i = 0).card := rfl
      omega
    obtain ⟨Iset, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hr_le_zeroY
    let eJ : Fin suppX.card ≃ suppX := (Fintype.equivFinOfCardEq (Fintype.card_coe suppX)).symm
    let eI : Fin suppX.card ≃ Iset :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe Iset).trans hIcard)).symm
    let J : Fin suppX.card ↪ Fin k := eJ.toEmbedding.trans (Function.Embedding.subtype _)
    let I : Fin suppX.card ↪ Fin k := eI.toEmbedding.trans (Function.Embedding.subtype _)
    have hv_ne : (fun j₀ => x (J j₀)) ≠ 0 := fun h0 =>
      (Finset.mem_filter.mp (eJ ⟨0, hr_pos⟩).property).2 (congrFun h0 ⟨0, hr_pos⟩)
    have hmul : (M.submatrix I J).mulVec (fun j₀ => x (J j₀)) = 0 := by
      ext i₀
      have hi_zero : M.mulVec x (I i₀) = 0 := (Finset.mem_filter.mp (hIsub (eI i₀).property)).2
      simp only [Pi.zero_apply]
      rw [← hi_zero]
      unfold Matrix.mulVec dotProduct
      have hsum : ∑ j : Fin k, M (I i₀) j * x j = ∑ j ∈ suppX, M (I i₀) j * x j :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          have hx0 : x j = 0 := by_contra fun hne =>
            hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [hx0, mul_zero]).symm
      rw [hsum, ← Finset.sum_coe_sort suppX]
      exact Equiv.sum_comp eJ fun j : suppX => M (I i₀) j.val * x j.val
    exact hdet suppX.card I J (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv_ne, hmul⟩)

/-- **Monotone-minor characterization of MDS matrices**: it suffices to check determinants of
strictly increasing (`Fin r ↪o Fin k`) submatrices. -/
theorem isMDS_mulVec_iff_forall_orderEmb_submatrix_det_ne_zero (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin k) F) :
    IsMDS M.mulVec ↔ ∀ (r : ℕ) (I J : Fin r ↪o Fin k), (M.submatrix I J).det ≠ 0 := by
  rw [isMDS_mulVec_iff_forall_submatrix_det_ne_zero hk]
  constructor
  · intro h r I J
    exact h r I.toEmbedding J.toEmbedding
  · intro h r I J
    let SI : Finset (Fin k) := Finset.univ.map I
    let SJ : Finset (Fin k) := Finset.univ.map J
    have hSI : SI.card = r := by simp only [SI, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hSJ : SJ.card = r := by simp only [SJ, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let eI : Fin r ↪o Fin k := SI.orderEmbOfFin hSI
    let eJ : Fin r ↪o Fin k := SJ.orderEmbOfFin hSJ
    have hmemI : ∀ i : Fin r, ∃ i' : Fin r, eI i' = I i := by
      intro i
      have hmem : I i ∈ (SI : Set (Fin k)) :=
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [← Finset.range_orderEmbOfFin SI hSI] at hmem
      exact Set.mem_range.mp hmem
    have hmemJ : ∀ j : Fin r, ∃ j' : Fin r, eJ j' = J j := by
      intro j
      have hmem : J j ∈ (SJ : Set (Fin k)) :=
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      rw [← Finset.range_orderEmbOfFin SJ hSJ] at hmem
      exact Set.mem_range.mp hmem
    let σFun : Fin r → Fin r := fun i => Classical.choose (hmemI i)
    let τFun : Fin r → Fin r := fun j => Classical.choose (hmemJ j)
    have hσ_eq : ∀ i, eI (σFun i) = I i := fun i => Classical.choose_spec (hmemI i)
    have hτ_eq : ∀ j, eJ (τFun j) = J j := fun j => Classical.choose_spec (hmemJ j)
    have hσ_inj : Function.Injective σFun := fun i₁ i₂ h =>
      I.injective ((hσ_eq i₁).symm.trans ((congrArg eI h).trans (hσ_eq i₂)))
    have hτ_inj : Function.Injective τFun := fun j₁ j₂ h =>
      J.injective ((hτ_eq j₁).symm.trans ((congrArg eJ h).trans (hτ_eq j₂)))
    let σ : Fin r ≃ Fin r := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    let τ : Fin r ≃ Fin r := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
    have hsub : M.submatrix I J = (M.submatrix eI eJ).submatrix σ τ := by
      ext i j
      simp only [Matrix.submatrix_apply, σ, τ, Equiv.ofBijective_apply, hσ_eq, hτ_eq]
    rw [hsub]
    exact det_submatrix_ne_zero_of_equiv (M.submatrix eI eJ) σ τ (h r eI eJ)

end MDSMatrix

/-! ### SPN State Matrix, ShiftRows, MixColumns, and 2- and 4-Round Wide-Trail Theorems -/

section WideTrailEngine

/-- A `k × k` SPN state matrix indexed by `(row, column)`. -/
abbrev State (k : ℕ) (α : Type*) := Fin k → Fin k → α

/-- A `4 × 4` AES-style SPN state matrix indexed by `(row, column)`. -/
abbrev State4x4 (α : Type*) := State 4 α

/-- Extract column `c` of a `k × k` state matrix `s`. -/
@[expose] def stateCol {k : ℕ} {α : Type*} (s : State k α) (c : Fin k) : Fin k → α :=
  fun r => s r c

/-- Entry `r` of `stateCol s c` is `s r c`. -/
@[simp, scoped grind =]
theorem stateCol_apply {k : ℕ} {α : Type*} (s : State k α) (c r : Fin k) :
    stateCol s c r = s r c := rfl

/-- Total number of active (nonzero) cells in a `k × k` state matrix. -/
@[expose] def stateWeight {k : ℕ} {α : Type*} [Zero α] [DecidableEq α] (s : State k α) : ℕ :=
  ∑ c : Fin k, bundleWeight (stateCol s c)

/-- Number of active (nonzero) columns in a `k × k` state matrix. -/
@[expose] def activeColCount {k : ℕ} {α : Type*} [Zero α] [DecidableEq α] (s : State k α) : ℕ :=
  (Finset.univ.filter fun c : Fin k => stateCol s c ≠ 0).card

/-- `stateWeight` equals the number of nonzero cells `(r, c)`. -/
theorem stateWeight_eq_card_filter {k : ℕ} {α : Type*} [Zero α] [DecidableEq α] (s : State k α) :
    stateWeight s = (Finset.univ.filter fun p : Fin k × Fin k => s p.1 p.2 ≠ 0).card := by
  unfold stateWeight bundleWeight
  let colEmb (c : Fin k) : Fin k ↪ Fin k × Fin k :=
    ⟨fun r => (r, c), fun _ _ h => (Prod.mk.inj h).1⟩
  have hpair :
      (Finset.univ.filter fun p : Fin k × Fin k => s p.1 p.2 ≠ 0) =
        Finset.univ.biUnion fun c : Fin k =>
          (Finset.univ.filter fun r : Fin k => stateCol s c r ≠ 0).map (colEmb c) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
      stateCol_apply]
    constructor
    · intro h
      exact ⟨c, r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩, rfl⟩
    · rintro ⟨c', r', hr', hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact (Finset.mem_filter.mp hr').2
  rw [hpair, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Finset.card_map]
  · intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_map.mp hp₁
    obtain ⟨r₂, _, hEq⟩ := Finset.mem_map.mp hp₂
    exact hne (Prod.mk.inj hEq).2.symm

/-- A state has positive `activeColCount` iff it is nonzero. -/
theorem activeColCount_pos_iff {k : ℕ} {α : Type*} [Zero α] [DecidableEq α] (s : State k α) :
    0 < activeColCount s ↔ s ≠ 0 := by
  unfold activeColCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨c, hc⟩ h0
    have hne := (Finset.mem_filter.mp hc).2
    apply hne
    funext r
    simp only [stateCol_apply, h0, Pi.zero_apply]
  · intro hs
    have hex : ∃ r c, s r c ≠ 0 := by
      by_contra h
      push Not at h
      exact hs (funext fun r => funext fun c => h r c)
    obtain ⟨r, c, hrc⟩ := hex
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun h0 => hrc (congrFun h0 r)⟩⟩

/-- **AES-style distinct-column `ShiftRows`**: row `r` is cyclically shifted left by `r` columns
(`(shiftRows s) r c = s r (c + r)` in `Fin k`, matching FIPS 197, Section 5.1.2, locator not
verified). -/
@[expose] def shiftRows {k : ℕ} {α : Type*} (s : State k α) : State k α :=
  fun r c => s r (c + r)

/-- `shiftRows` preserves the zero state. -/
@[simp, scoped grind =]
theorem shiftRows_zero {k : ℕ} {α : Type*} [Zero α] :
    shiftRows (0 : State k α) = 0 := rfl

/-- `shiftRows` is injective. -/
theorem shiftRows_injective {k : ℕ} {α : Type*} :
    Function.Injective (shiftRows (k := k) (α := α)) := by
  cases k with
  | zero =>
    intro s₁ s₂ _
    funext r
    exact Fin.elim0 r
  | succ k =>
    intro s₁ s₂ h
    funext r c
    have hrc := congrFun (congrFun h r) (c - r)
    simpa only [shiftRows, sub_add_cancel] using hrc

/-- `shiftRows s = 0` iff `s = 0`. -/
@[simp, scoped grind =]
theorem shiftRows_eq_zero_iff {k : ℕ} {α : Type*} [Zero α] (s : State k α) :
    shiftRows s = 0 ↔ s = 0 :=
  ⟨fun h => shiftRows_injective (h.trans shiftRows_zero.symm), fun h => by rw [h, shiftRows_zero]⟩

/-- `shiftRows` preserves total state weight (`stateWeight`). -/
@[simp, scoped grind =]
theorem stateWeight_shiftRows {k : ℕ} {α : Type*} [Zero α] [DecidableEq α] (s : State k α) :
    stateWeight (shiftRows s) = stateWeight s := by
  cases k with
  | zero =>
    simp only [stateWeight, Finset.univ_eq_empty, Finset.sum_empty]
  | succ k =>
    rw [stateWeight_eq_card_filter, stateWeight_eq_card_filter]
    refine Finset.card_bij (fun p _ => (p.1, p.2 + p.1)) ?_ ?_ ?_
    · intro p hp
      have hp' : s p.1 (p.2 + p.1) ≠ 0 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩
    · intro p₁ _ p₂ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h2' : p₁.2 = p₂.2 := add_right_cancel (h1 ▸ h2)
      exact Prod.ext h1 h2'
    · intro q hq
      have hq' : s q.1 q.2 ≠ 0 := (Finset.mem_filter.mp hq).2
      refine ⟨(q.1, q.2 - q.1), ?_, Prod.ext rfl (sub_add_cancel q.2 q.1)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change s q.1 (q.2 - q.1 + q.1) ≠ 0
      rw [sub_add_cancel]
      exact hq'

/-- **Forward column-spread inequality of `shiftRows`**: every active byte in column `c` of `s`
lands in a distinct column of `shiftRows s`, so `bundleWeight (stateCol s c) ≤ activeColCount
(shiftRows s)`. -/
theorem bundleWeight_stateCol_le_activeColCount_shiftRows {k : ℕ} {α : Type*}
    [Zero α] [DecidableEq α] (s : State k α) (c : Fin k) :
    bundleWeight (stateCol s c) ≤ activeColCount (shiftRows s) := by
  cases k with
  | zero => exact Fin.elim0 c
  | succ k =>
    unfold bundleWeight activeColCount
    refine Finset.card_le_card_of_injOn (fun r : Fin (k + 1) => c - r) ?_ ?_
    · intro r hr
      have hr' : s r c ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      intro hcol0
      have hval := congrFun hcol0 r
      simp only [stateCol_apply, shiftRows, sub_add_cancel, Pi.zero_apply] at hval
      exact hr' hval
    · intro r₁ _ r₂ _ h
      exact sub_right_inj.mp h

/-- **Reverse column-spread inequality of `shiftRows`**: every active byte in column `c` of
`shiftRows s` comes from a distinct column of `s`, so `bundleWeight (stateCol (shiftRows s) c) ≤
activeColCount s`. -/
theorem bundleWeight_stateCol_shiftRows_le_activeColCount {k : ℕ} {α : Type*}
    [Zero α] [DecidableEq α] (s : State k α) (c : Fin k) :
    bundleWeight (stateCol (shiftRows s) c) ≤ activeColCount s := by
  cases k with
  | zero => exact Fin.elim0 c
  | succ k =>
    unfold bundleWeight activeColCount
    refine Finset.card_le_card_of_injOn (fun r : Fin (k + 1) => c + r) ?_ ?_
    · intro r hr
      have hr' : s r (c + r) ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      intro hcol0
      have hval := congrFun hcol0 r
      simp only [stateCol_apply, Pi.zero_apply] at hval
      exact hr' hval
    · intro r₁ _ r₂ _ h
      exact add_left_cancel h

/-- Apply a column diffusion map `M` independently to every column of a `k × k` state matrix. -/
@[expose] def mixColumns {k : ℕ} {α : Type*} (M : (Fin k → α) → (Fin k → α)) (s : State k α) :
    State k α :=
  fun r c => M (stateCol s c) r

/-- Column `c` of `mixColumns M s` is `M (stateCol s c)`. -/
@[simp, scoped grind =]
theorem stateCol_mixColumns {k : ℕ} {α : Type*} (M : (Fin k → α) → (Fin k → α))
    (s : State k α) (c : Fin k) :
    stateCol (mixColumns M s) c = M (stateCol s c) := rfl

/-- When `M 0 = 0`, `mixColumns M` never increases the number of active columns. -/
theorem activeColCount_mixColumns_le {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {M : (Fin k → α) → (Fin k → α)} (hM0 : M 0 = 0) (s : State k α) :
    activeColCount (mixColumns M s) ≤ activeColCount s := by
  unfold activeColCount
  refine Finset.card_le_card fun c hc => ?_
  have hc' : M (stateCol s c) ≠ 0 := (Finset.mem_filter.mp hc).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro h0
  rw [h0, hM0] at hc'
  exact hc' rfl

/-- When `M` has trivial zero-fiber (`M x = 0 → x = 0`), `mixColumns M s = 0 → s = 0`. -/
theorem eq_zero_of_mixColumns_eq_zero {k : ℕ} {α : Type*} [Zero α]
    {M : (Fin k → α) → (Fin k → α)} (hker : ∀ x, M x = 0 → x = 0)
    {s : State k α} (hs : mixColumns M s = 0) : s = 0 := by
  funext r c
  have hcol : M (stateCol s c) = 0 := by
    funext r'
    exact congrFun (congrFun hs r') c
  exact congrFun (hker (stateCol s c) hcol) r

/-- **Columnwise branch-number sum inequality**: summing over all columns of a `k × k` state
gives `activeColCount s * branchNumber M ≤ stateWeight s + stateWeight (mixColumns M s)`. -/
theorem activeColCount_mul_branchNumber_le_stateWeight_add {k : ℕ} {α : Type*}
    [Zero α] [DecidableEq α] (M : (Fin k → α) → (Fin k → α)) (s : State k α) :
    activeColCount s * branchNumber M ≤ stateWeight s + stateWeight (mixColumns M s) := by
  unfold stateWeight activeColCount
  rw [← Finset.sum_add_distrib]
  have hsub :
      (Finset.univ.filter fun c : Fin k => stateCol s c ≠ 0).card * branchNumber M =
        ∑ _c ∈ Finset.univ.filter fun c : Fin k => stateCol s c ≠ 0, branchNumber M := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [hsub]
  calc
    (∑ _c ∈ Finset.univ.filter fun c : Fin k => stateCol s c ≠ 0, branchNumber M)
        ≤ ∑ c ∈ Finset.univ.filter fun c : Fin k => stateCol s c ≠ 0,
            (bundleWeight (stateCol s c) + bundleWeight (stateCol (mixColumns M s) c)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [stateCol_mixColumns]
          exact branchNumber_le M (Finset.mem_filter.mp hc).2
    _ ≤ ∑ c : Fin k,
          (bundleWeight (stateCol s c) + bundleWeight (stateCol (mixColumns M s) c)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Two `k × k` states have the **same active-byte pattern** (the differential/linear constraint
enforced by applying bijective S-boxes bytewise in `SubBytes`). -/
@[expose] def SameActivePattern {k : ℕ} {α : Type*} [Zero α] (a b : State k α) : Prop :=
  ∀ r c, b r c = 0 ↔ a r c = 0

/-- Reflexivity of `SameActivePattern`. -/
theorem SameActivePattern.refl {k : ℕ} {α : Type*} [Zero α] (a : State k α) :
    SameActivePattern a a :=
  fun _ _ => Iff.rfl

/-- `SameActivePattern` preserves column bundle weights. -/
theorem SameActivePattern.bundleWeight_stateCol {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {a b : State k α} (h : SameActivePattern a b) (c : Fin k) :
    bundleWeight (stateCol b c) = bundleWeight (stateCol a c) :=
  bundleWeight_eq_of_zero_iff fun r => h r c

/-- `SameActivePattern` preserves total state weight. -/
theorem SameActivePattern.stateWeight {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {a b : State k α} (h : SameActivePattern a b) :
    stateWeight b = stateWeight a := by
  unfold _root_.Cslib.Crypto.BlockCipher.Cryptanalysis.stateWeight
  refine Finset.sum_congr rfl fun c _ => h.bundleWeight_stateCol c

/-- `SameActivePattern` preserves the number of active columns. -/
theorem SameActivePattern.activeColCount {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {a b : State k α} (h : SameActivePattern a b) :
    activeColCount b = activeColCount a := by
  unfold _root_.Cslib.Crypto.BlockCipher.Cryptanalysis.activeColCount
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  constructor <;> intro hne h0 <;> apply hne <;> funext r
  · exact (h r c).mpr (congrFun h0 r)
  · exact (h r c).mp (congrFun h0 r)

/-- `SameActivePattern` preserves being nonzero. -/
theorem SameActivePattern.ne_zero {k : ℕ} {α : Type*} [Zero α]
    {a b : State k α} (h : SameActivePattern a b) (ha : a ≠ 0) : b ≠ 0 := by
  intro hb
  apply ha
  funext r c
  exact (h r c).mp (congrFun (congrFun hb r) c)

/-- A **2-round differential or linear trail** through a `k × k` SPN cipher with `SubBytes`,
distinct-column `shiftRows`, and columnwise trail-propagation map `mixColumns M` (where `M` is the
column diffusion map `M_col` for differential trails and `(M_col⁻¹)ᵀ` for linear trails). -/
structure TwoRoundTrail {k : ℕ} {α : Type*} [Zero α]
    (M : (Fin k → α) → (Fin k → α)) where
  /-- Input state to Round 1 `SubBytes`. -/
  inSB1 : State k α
  /-- Output state of Round 1 `SubBytes`. -/
  outSB1 : State k α
  /-- Round 1 `SubBytes` preserves active byte positions. -/
  sb1_active : SameActivePattern inSB1 outSB1
  /-- Input state to Round 2 `SubBytes`. -/
  inSB2 : State k α
  /-- Round 1 linear layer relation `inSB2 = mixColumns M (shiftRows outSB1)`. -/
  round1_linear : inSB2 = mixColumns M (shiftRows outSB1)
  /-- Output state of Round 2 `SubBytes`. -/
  outSB2 : State k α
  /-- Round 2 `SubBytes` preserves active byte positions. -/
  sb2_active : SameActivePattern inSB2 outSB2

/-- Total number of active S-boxes across a 2-round trail. -/
@[expose] def TwoRoundTrail.activeSBoxes {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {M : (Fin k → α) → (Fin k → α)} (t : TwoRoundTrail M) : ℕ :=
  stateWeight t.inSB1 + stateWeight t.inSB2

/-- **2-round active-column wide-trail bound**: a 2-round trail activates at least
`activeColCount (shiftRows t.outSB1) * branchNumber M` S-boxes. -/
theorem twoRoundTrail_activeColCount_mul_le {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {M : (Fin k → α) → (Fin k → α)} (t : TwoRoundTrail M) :
    activeColCount (shiftRows t.outSB1) * branchNumber M ≤ t.activeSBoxes := by
  unfold TwoRoundTrail.activeSBoxes
  rw [← t.sb1_active.stateWeight, ← stateWeight_shiftRows t.outSB1, t.round1_linear]
  exact activeColCount_mul_branchNumber_le_stateWeight_add M (shiftRows t.outSB1)

/-- **2-round active-S-box bound**: every nonzero 2-round trail activates at least
`branchNumber M` S-boxes (so `≥ 5` for a `4 × 4` MDS diffusion layer)
([DaemenRijmen2001], [DaemenRijmen2002], locator not verified). -/
theorem twoRoundTrail_activeSBoxes_ge_branchNumber {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {M : (Fin k → α) → (Fin k → α)} (t : TwoRoundTrail M) (hnonzero : t.inSB1 ≠ 0) :
    branchNumber M ≤ t.activeSBoxes := by
  have hout1 : t.outSB1 ≠ 0 := t.sb1_active.ne_zero hnonzero
  have hsr1 : shiftRows t.outSB1 ≠ 0 := mt (shiftRows_eq_zero_iff _).mp hout1
  have hcol : 1 ≤ activeColCount (shiftRows t.outSB1) :=
    (activeColCount_pos_iff _).mpr hsr1
  calc
    branchNumber M = 1 * branchNumber M := (one_mul _).symm
    _ ≤ activeColCount (shiftRows t.outSB1) * branchNumber M :=
      Nat.mul_le_mul_right _ hcol
    _ ≤ t.activeSBoxes := twoRoundTrail_activeColCount_mul_le t

/-- A **4-round differential or linear trail** through a `k × k` SPN cipher with `SubBytes`,
distinct-column `shiftRows`, and columnwise trail-propagation map `mixColumns M` (where `M` is the
column diffusion map `M_col` for differential trails and `(M_col⁻¹)ᵀ` for linear trails). -/
structure FourRoundTrail {k : ℕ} {α : Type*} [Zero α]
    (M : (Fin k → α) → (Fin k → α)) where
  /-- Input state to Round 1 `SubBytes`. -/
  inSB1 : State k α
  /-- Output state of Round 1 `SubBytes`. -/
  outSB1 : State k α
  /-- Round 1 `SubBytes` preserves active byte positions. -/
  sb1_active : SameActivePattern inSB1 outSB1
  /-- Input state to Round 2 `SubBytes`. -/
  inSB2 : State k α
  /-- Round 1 linear layer relation `inSB2 = mixColumns M (shiftRows outSB1)`. -/
  round1_linear : inSB2 = mixColumns M (shiftRows outSB1)
  /-- Output state of Round 2 `SubBytes`. -/
  outSB2 : State k α
  /-- Round 2 `SubBytes` preserves active byte positions. -/
  sb2_active : SameActivePattern inSB2 outSB2
  /-- Input state to Round 3 `SubBytes`. -/
  inSB3 : State k α
  /-- Round 2 linear layer relation `inSB3 = mixColumns M (shiftRows outSB2)`. -/
  round2_linear : inSB3 = mixColumns M (shiftRows outSB2)
  /-- Output state of Round 3 `SubBytes`. -/
  outSB3 : State k α
  /-- Round 3 `SubBytes` preserves active byte positions. -/
  sb3_active : SameActivePattern inSB3 outSB3
  /-- Input state to Round 4 `SubBytes`. -/
  inSB4 : State k α
  /-- Round 3 linear layer relation `inSB4 = mixColumns M (shiftRows outSB3)`. -/
  round3_linear : inSB4 = mixColumns M (shiftRows outSB3)
  /-- Output state of Round 4 `SubBytes`. -/
  outSB4 : State k α
  /-- Round 4 `SubBytes` preserves active byte positions. -/
  sb4_active : SameActivePattern inSB4 outSB4

/-- Total number of active S-boxes across a 4-round trail. -/
@[expose] def FourRoundTrail.activeSBoxes {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {M : (Fin k → α) → (Fin k → α)} (t : FourRoundTrail M) : ℕ :=
  stateWeight t.inSB1 + stateWeight t.inSB2 + stateWeight t.inSB3 + stateWeight t.inSB4

/-- First two rounds of a 4-round trail viewed as a `TwoRoundTrail`. -/
@[expose] def FourRoundTrail.firstTwoRounds {k : ℕ} {α : Type*} [Zero α]
    {M : (Fin k → α) → (Fin k → α)} (t : FourRoundTrail M) : TwoRoundTrail M where
  inSB1 := t.inSB1
  outSB1 := t.outSB1
  sb1_active := t.sb1_active
  inSB2 := t.inSB2
  round1_linear := t.round1_linear
  outSB2 := t.outSB2
  sb2_active := t.sb2_active

/-- Last two rounds of a 4-round trail viewed as a `TwoRoundTrail`. -/
@[expose] def FourRoundTrail.lastTwoRounds {k : ℕ} {α : Type*} [Zero α]
    {M : (Fin k → α) → (Fin k → α)} (t : FourRoundTrail M) : TwoRoundTrail M where
  inSB1 := t.inSB3
  outSB1 := t.outSB3
  sb1_active := t.sb3_active
  inSB2 := t.inSB4
  round1_linear := t.round3_linear
  outSB2 := t.outSB4
  sb2_active := t.sb4_active

/-- **General Daemen–Rijmen 4-round wide-trail theorem**: for any `k × k` SPN with distinct-column
`shiftRows` and columnwise diffusion `M` satisfying `M 0 = 0` and trivial zero-fiber
(`∀ x, M x = 0 → x = 0`), every nonzero 4-round trail activates at least `(branchNumber M) ^ 2`
S-boxes ([DaemenRijmen2001], [DaemenRijmen2002], locator not verified). -/
theorem wideTrail_fourRound_activeSBoxes_ge_sq {k : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {M : (Fin k → α) → (Fin k → α)}
    (hM0 : M 0 = 0) (hker : ∀ x, M x = 0 → x = 0)
    (t : FourRoundTrail M) (hnonzero : t.inSB1 ≠ 0) :
    (branchNumber M) ^ 2 ≤ t.activeSBoxes := by
  have hout1 : t.outSB1 ≠ 0 := t.sb1_active.ne_zero hnonzero
  have hx1_ne : shiftRows t.outSB1 ≠ 0 := mt (shiftRows_eq_zero_iff _).mp hout1
  have ha2_ne : t.inSB2 ≠ 0 := by
    intro h0
    rw [t.round1_linear] at h0
    exact hx1_ne (eq_zero_of_mixColumns_eq_zero hker h0)
  have hout2 : t.outSB2 ≠ 0 := t.sb2_active.ne_zero ha2_ne
  have hx2_ne : shiftRows t.outSB2 ≠ 0 := mt (shiftRows_eq_zero_iff _).mp hout2
  have hcol2_pos : 0 < activeColCount (shiftRows t.outSB2) :=
    (activeColCount_pos_iff _).mpr hx2_ne
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hcol2_pos
  have hc_ne : stateCol (shiftRows t.outSB2) c ≠ 0 := (Finset.mem_filter.mp hc).2
  have hbranch_c : branchNumber M ≤
      bundleWeight (stateCol (shiftRows t.outSB2) c) + bundleWeight (stateCol t.inSB3 c) := by
    rw [t.round2_linear, stateCol_mixColumns]
    exact branchNumber_le M hc_ne
  have hleft : bundleWeight (stateCol (shiftRows t.outSB2) c) ≤
      activeColCount (shiftRows t.outSB1) := by
    calc
      bundleWeight (stateCol (shiftRows t.outSB2) c) ≤ activeColCount t.outSB2 :=
        bundleWeight_stateCol_shiftRows_le_activeColCount t.outSB2 c
      _ = activeColCount t.inSB2 := t.sb2_active.activeColCount
      _ = activeColCount (mixColumns M (shiftRows t.outSB1)) := by rw [t.round1_linear]
      _ ≤ activeColCount (shiftRows t.outSB1) := activeColCount_mixColumns_le hM0 _
  have hright : bundleWeight (stateCol t.inSB3 c) ≤
      activeColCount (shiftRows t.outSB3) := by
    calc
      bundleWeight (stateCol t.inSB3 c) = bundleWeight (stateCol t.outSB3 c) :=
        (t.sb3_active.bundleWeight_stateCol c).symm
      _ ≤ activeColCount (shiftRows t.outSB3) :=
        bundleWeight_stateCol_le_activeColCount_shiftRows t.outSB3 c
  have hcols_sum : branchNumber M ≤
      activeColCount (shiftRows t.outSB1) + activeColCount (shiftRows t.outSB3) := by
    omega
  have h12 : activeColCount (shiftRows t.outSB1) * branchNumber M ≤
      stateWeight t.inSB1 + stateWeight t.inSB2 :=
    twoRoundTrail_activeColCount_mul_le t.firstTwoRounds
  have h34 : activeColCount (shiftRows t.outSB3) * branchNumber M ≤
      stateWeight t.inSB3 + stateWeight t.inSB4 :=
    twoRoundTrail_activeColCount_mul_le t.lastTwoRounds
  have hmul : (branchNumber M) ^ 2 ≤
      (activeColCount (shiftRows t.outSB1) + activeColCount (shiftRows t.outSB3)) *
        branchNumber M := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hcols_sum
  rw [Nat.add_mul] at hmul
  unfold FourRoundTrail.activeSBoxes
  omega

/-- **Daemen–Rijmen Wide-Trail 4-Round Theorem (`≥ 25` active S-boxes)**: every nonzero 4-round
trail through a `4 × 4` AES-style SPN with MDS `MixColumns` (`branchNumber M = 5`, `M 0 = 0`)
and distinct-column `shiftRows` activates **at least `25` S-boxes**
([DaemenRijmen2001], [DaemenRijmen2002], locator not verified). -/
theorem wideTrail_fourRound_activeSBoxes_ge_25 {α : Type*} [Zero α] [DecidableEq α]
    {M : (Fin 4 → α) → (Fin 4 → α)}
    (hM0 : M 0 = 0) (hMDS : IsMDS M)
    (t : FourRoundTrail M) (hnonzero : t.inSB1 ≠ 0) :
    25 ≤ t.activeSBoxes := by
  have hker : ∀ x, M x = 0 → x = 0 := fun _ hx => zero_of_isMDS_apply_eq_zero hMDS hx
  have hsq := wideTrail_fourRound_activeSBoxes_ge_sq hM0 hker t hnonzero
  rw [isMDS_iff_branchNumber] at hMDS
  rw [hMDS] at hsq
  exact hsq

/-- **Negative witness for non-MDS diffusion (`M = id`, `β = 2`)**: without MDS column diffusion,
a `4 × 4` SPN with `M = id` admits a nonzero 4-round trail activating **only `4` S-boxes**
(`4 < 25`), showing that the MDS hypothesis is essential and that `(branchNumber M) ^ 2` is tight
at `β = 2`. -/
theorem exists_id_fourRoundTrail_activeSBoxes_eq_four {α : Type*} [Zero α] [DecidableEq α]
    [Nontrivial α] :
    ∃ t : FourRoundTrail (id : (Fin 4 → α) → (Fin 4 → α)),
      t.inSB1 ≠ 0 ∧ t.activeSBoxes = 4 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : α)
  let s : State4x4 α := fun r c => if r = 0 ∧ c = 0 then a else 0
  have hsr : shiftRows s = s := by
    funext r c
    simp only [shiftRows, s]
    by_cases hr : r = 0
    · subst hr
      simp only [add_zero]
    · simp only [hr, false_and, ↓reduceIte]
  have hmc : mixColumns (id : (Fin 4 → α) → (Fin 4 → α)) s = s := rfl
  have hlin : s = mixColumns (id : (Fin 4 → α) → (Fin 4 → α)) (shiftRows s) := by
    rw [hsr, hmc]
  have hs_ne : s ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp only [s, and_self, ↓reduceIte, Pi.zero_apply] at this
    exact ha this
  have hws : stateWeight s = 1 := by
    rw [stateWeight_eq_card_filter]
    have hfilt : (Finset.univ.filter fun p : Fin 4 × Fin 4 => s p.1 p.2 ≠ 0) = {(0, 0)} := by
      ext ⟨r, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
        s]
      by_cases hrc : r = 0 ∧ c = 0
      · rw [ite_eq_left hrc]
        exact ⟨fun _ => hrc, fun _ => ha⟩
      · rw [ite_eq_right hrc]
        exact ⟨fun h => (h rfl).elim, fun h => (hrc h).elim⟩
    rw [hfilt, Finset.card_singleton]
  refine ⟨{
    inSB1 := s
    outSB1 := s
    sb1_active := .refl s
    inSB2 := s
    round1_linear := hlin
    outSB2 := s
    sb2_active := .refl s
    inSB3 := s
    round2_linear := hlin
    outSB3 := s
    sb3_active := .refl s
    inSB4 := s
    round3_linear := hlin
    outSB4 := s
    sb4_active := .refl s
  }, hs_ne, ?_⟩
  simp only [FourRoundTrail.activeSBoxes, hws]

end WideTrailEngine

/-! ### Concrete AES MixColumns over `GF(2⁸)` (`branchNumber = 5`) -/

section AESMixColumns

/-- First row `[0x02, 0x03, 0x01, 0x01]` of the FIPS 197 circulant AES MixColumns matrix
(FIPS 197, Section 5.1.3, Eq. (5.6), locator not verified). -/
@[expose] def aesMixColsCoeffs (j : Fin 4) : ℕ :=
  match j.val with
  | 0 => 0x02
  | 1 => 0x03
  | 2 => 0x01
  | _ => 0x01

/-- Byte entries of the `4 × 4` AES MixColumns circulant matrix: entry `(r, c)` is
`aesMixColsCoeffs (c - r)`. -/
@[expose] def aesMixColsByteMatrix (r c : Fin 4) : ℕ :=
  aesMixColsCoeffs (c - r)

/-- The `4 × 4` AES MixColumns matrix over `Cslib.BinaryField 8 = GF(2⁸)`. -/
@[expose] noncomputable def aesMixColumnsMatrix : Matrix (Fin 4) (Fin 4) (BinaryField 8) :=
  Matrix.of fun r c => byteToGF256 (aesMixColsByteMatrix r c)

/-- The AES MixColumns diffusion map on `Fin 4 → BinaryField 8`. -/
@[expose] noncomputable def aesMixColumns (col : Fin 4 → BinaryField 8) : Fin 4 → BinaryField 8 :=
  aesMixColumnsMatrix.mulVec col

/-- Concrete byte-level AES MixColumns column map on `Fin 4 → Fin (2 ^ 8)`, computed directly
with `Cslib.Crypto.AES.mul` and bitwise XOR. -/
@[expose] def aesMixColumnsByte (col : Fin 4 → Fin (2 ^ 8)) : Fin 4 → Fin (2 ^ 8) :=
  fun r =>
    let b0 := AES.mul (aesMixColsByteMatrix r 0) (col 0).val
    let b1 := AES.mul (aesMixColsByteMatrix r 1) (col 1).val
    let b2 := AES.mul (aesMixColsByteMatrix r 2) (col 2).val
    let b3 := AES.mul (aesMixColsByteMatrix r 3) (col 3).val
    ⟨b0 ^^^ b1 ^^^ b2 ^^^ b3,
      Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (aes_mul_lt _ _) (aes_mul_lt _ _))
        (aes_mul_lt _ _)) (aes_mul_lt _ _)⟩

private def matMulGF256Byte (A B : Fin 4 → Fin 4 → ℕ) (r c : Fin 4) : ℕ :=
  AES.mul (A r 0) (B 0 c) ^^^ AES.mul (A r 1) (B 1 c) ^^^
    AES.mul (A r 2) (B 2 c) ^^^ AES.mul (A r 3) (B 3 c)

private theorem byteToGF256_matMul (A B : Fin 4 → Fin 4 → ℕ) (r c : Fin 4) :
    byteToGF256 (matMulGF256Byte A B r c) =
      ((Matrix.of fun i j => byteToGF256 (A i j)) *
        (Matrix.of fun i j => byteToGF256 (B i j))) r c := by
  simp only [matMulGF256Byte, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four,
    byteToGF256_xor, byteToGF256_mul]

/-- The AES MixColumns matrix satisfies `M ^ 4 = 1` over `BinaryField 8` (and hence `M ^ 3` is
the exact FIPS 197 `InvMixColumns` matrix, locator not verified). -/
theorem aesMixColumnsMatrix_pow_four : aesMixColumnsMatrix ^ 4 = 1 := by
  let M2 : Fin 4 → Fin 4 → ℕ := matMulGF256Byte aesMixColsByteMatrix aesMixColsByteMatrix
  let M4 : Fin 4 → Fin 4 → ℕ := matMulGF256Byte M2 M2
  have hM4_id : ∀ r c : Fin 4, M4 r c = if r = c then 1 else 0 := by
    decide +kernel
  have hsq : aesMixColumnsMatrix * aesMixColumnsMatrix = Matrix.of fun r c => byteToGF256 (M2 r c)
      := by
    ext r c
    exact (byteToGF256_matMul aesMixColsByteMatrix aesMixColsByteMatrix r c).symm
  have hpow4 : aesMixColumnsMatrix ^ 4 =
      (aesMixColumnsMatrix * aesMixColumnsMatrix) *
        (aesMixColumnsMatrix * aesMixColumnsMatrix) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [hpow4, hsq]
  ext r c
  rw [← byteToGF256_matMul M2 M2 r c]
  change byteToGF256 (M4 r c) = (1 : Matrix (Fin 4) (Fin 4) (BinaryField 8)) r c
  rw [hM4_id r c, Matrix.one_apply]
  split_ifs <;> simp only [byteToGF256_one, byteToGF256_zero]

/-- The `4 × 4` AES MixColumns determinant is `1` (hence nonzero). -/
theorem det_aesMixColumnsMatrix : aesMixColumnsMatrix.det = 1 := by
  have hdet4 : aesMixColumnsMatrix.det ^ 4 = 1 := by
    rw [← Matrix.det_pow, aesMixColumnsMatrix_pow_four, Matrix.det_one]
  have hchar : (aesMixColumnsMatrix.det - 1) ^ 4 = 0 := by
    have h2 : ∀ x : BinaryField 8, x + x = 0 := CharTwo.add_self_eq_zero
    have hsub : aesMixColumnsMatrix.det - 1 = aesMixColumnsMatrix.det + 1 :=
      CharTwo.sub_eq_add _ _
    have hsq_add : ∀ x : BinaryField 8, (x + 1) ^ 2 = x ^ 2 + 1 := fun x => by
      rw [add_sq, mul_one, one_pow, add_assoc]
      have h2x : 2 * x = 0 := by rw [two_mul, h2]
      rw [h2x, zero_add]
    have h4 : (aesMixColumnsMatrix.det + 1) ^ 4 = aesMixColumnsMatrix.det ^ 4 + 1 := by
      calc
        (aesMixColumnsMatrix.det + 1) ^ 4 = ((aesMixColumnsMatrix.det + 1) ^ 2) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = (aesMixColumnsMatrix.det ^ 2 + 1) ^ 2 := by rw [hsq_add]
        _ = (aesMixColumnsMatrix.det ^ 2) ^ 2 + 1 := hsq_add _
        _ = aesMixColumnsMatrix.det ^ 4 + 1 := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [hsub, h4, hdet4]
    exact h2 1
  exact sub_eq_zero.mp (by
    by_contra hne
    exact pow_ne_zero 4 hne hchar)

private theorem aesMixCols_minor1_ne_zero :
    ∀ r c : Fin 4, aesMixColsByteMatrix r c < 256 ∧ aesMixColsByteMatrix r c ≠ 0 := by
  decide +kernel

private theorem aesMixCols_minor2_ne_zero :
    ∀ (i0 i1 j0 j1 : Fin 4), i0 < i1 → j0 < j1 →
      (AES.mul (aesMixColsByteMatrix i0 j0) (aesMixColsByteMatrix i1 j1) ^^^
        AES.mul (aesMixColsByteMatrix i0 j1) (aesMixColsByteMatrix i1 j0)) ≠ 0 := by
  decide +kernel

private def aesMixColsMinor3 (i0 i1 i2 j0 j1 j2 : Fin 4) : ℕ :=
  let a := fun r c => aesMixColsByteMatrix r c
  AES.mul (AES.mul (a i0 j0) (a i1 j1)) (a i2 j2) ^^^
    AES.mul (AES.mul (a i0 j0) (a i1 j2)) (a i2 j1) ^^^
    AES.mul (AES.mul (a i0 j1) (a i1 j0)) (a i2 j2) ^^^
    AES.mul (AES.mul (a i0 j1) (a i1 j2)) (a i2 j0) ^^^
    AES.mul (AES.mul (a i0 j2) (a i1 j0)) (a i2 j1) ^^^
    AES.mul (AES.mul (a i0 j2) (a i1 j1)) (a i2 j0)

private theorem aesMixColsMinor3_lt (i0 i1 i2 j0 j1 j2 : Fin 4) :
    aesMixColsMinor3 i0 i1 i2 j0 j1 j2 < 256 := by
  change _ < 2 ^ 8
  exact Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow
      (Nat.xor_lt_two_pow
        (Nat.xor_lt_two_pow
          (Nat.xor_lt_two_pow (aes_mul_lt _ _) (aes_mul_lt _ _))
          (aes_mul_lt _ _))
        (aes_mul_lt _ _))
      (aes_mul_lt _ _))
    (aes_mul_lt _ _)

private theorem aesMixCols_minor3_ne_zero :
    ∀ (i0 i1 i2 j0 j1 j2 : Fin 4), i0 < i1 → i1 < i2 → j0 < j1 → j1 < j2 →
      aesMixColsMinor3 i0 i1 i2 j0 j1 j2 ≠ 0 := by
  decide +kernel

private theorem orderEmb_fin_self_eq_id {k : ℕ} (I : Fin k ↪o Fin k) (i : Fin k) : I i = i := by
  have h1 := Finset.orderEmbOfFin_unique' (s := (Finset.univ : Finset (Fin k)))
    (Fintype.card_fin k) (f := I) (fun _ => Finset.mem_univ _)
  have h2 := Finset.orderEmbOfFin_unique' (s := (Finset.univ : Finset (Fin k)))
    (Fintype.card_fin k) (f := OrderEmbedding.ofStrictMono id strictMono_id)
    (fun _ => Finset.mem_univ _)
  exact congrArg (fun f : Fin k ↪o Fin k => f i) (h1.trans h2.symm)

/-- **AES MixColumns is MDS**: every monotone `r × r` minor of `aesMixColumnsMatrix` is nonzero,
so `IsMDS aesMixColumns` and `branchNumber aesMixColumns = 5`
([DaemenRijmen2002], [NIST2023FIPS197], locator not verified). -/
theorem isMDS_aesMixColumns : IsMDS aesMixColumns := by
  change IsMDS aesMixColumnsMatrix.mulVec
  rw [isMDS_mulVec_iff_forall_orderEmb_submatrix_det_ne_zero (by decide)]
  intro r I J
  have hr : r ≤ 4 := by
    have := Fintype.card_le_of_injective I I.injective
    simpa only [Fintype.card_fin] using this
  match r with
  | 0 =>
    rw [Matrix.det_fin_zero]
    exact one_ne_zero
  | 1 =>
    rw [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply, aesMixColumnsMatrix, Matrix.of_apply]
    obtain ⟨hlt, hne⟩ := aesMixCols_minor1_ne_zero (I 0) (J 0)
    exact mt (byteToGF256_eq_zero_iff hlt).mp hne
  | 2 =>
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, aesMixColumnsMatrix, Matrix.of_apply]
    rw [CharTwo.sub_eq_add, ← byteToGF256_mul, ← byteToGF256_mul, ← byteToGF256_xor]
    have hlt : (AES.mul (aesMixColsByteMatrix (I 0) (J 0)) (aesMixColsByteMatrix (I 1) (J 1)) ^^^
        AES.mul (aesMixColsByteMatrix (I 0) (J 1)) (aesMixColsByteMatrix (I 1) (J 0))) < 256 := by
      change _ < 2 ^ 8
      exact Nat.xor_lt_two_pow (aes_mul_lt _ _) (aes_mul_lt _ _)
    have hne := aesMixCols_minor2_ne_zero (I 0) (I 1) (J 0) (J 1)
      (I.strictMono (by decide)) (J.strictMono (by decide))
    exact mt (byteToGF256_eq_zero_iff hlt).mp hne
  | 3 =>
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, aesMixColumnsMatrix, Matrix.of_apply]
    have hsub : ∀ x y : BinaryField 8, x - y = x + y := CharTwo.sub_eq_add
    simp only [hsub, ← byteToGF256_mul, ← byteToGF256_xor]
    have hlt := aesMixColsMinor3_lt (I 0) (I 1) (I 2) (J 0) (J 1) (J 2)
    have hne := aesMixCols_minor3_ne_zero (I 0) (I 1) (I 2) (J 0) (J 1) (J 2)
      (I.strictMono (by decide)) (I.strictMono (by decide))
      (J.strictMono (by decide)) (J.strictMono (by decide))
    exact mt (byteToGF256_eq_zero_iff hlt).mp hne
  | 4 =>
    have hsub : aesMixColumnsMatrix.submatrix I J = aesMixColumnsMatrix := by
      ext i j
      simp only [Matrix.submatrix_apply, orderEmb_fin_self_eq_id]
    rw [hsub, det_aesMixColumnsMatrix]
    exact one_ne_zero
  | r + 5 =>
    omega

/-- **Exact branch number of AES MixColumns over `GF(2⁸)`**: `branchNumber aesMixColumns = 5`. -/
theorem branchNumber_aesMixColumns : branchNumber aesMixColumns = 5 :=
  (isMDS_iff_branchNumber aesMixColumns).mp isMDS_aesMixColumns

private theorem aesMixColumnsByte_eq_congr (col : Fin 4 → Fin (2 ^ 8)) :
    aesMixColumnsByte col =
      fun r => BinaryField.equivFin (w := 8) (by decide)
        (aesMixColumns (fun j => (BinaryField.equivFin (w := 8) (by decide)).symm (col j)) r) := by
  funext r
  apply (BinaryField.equivFin (w := 8) (by decide)).symm.injective
  rw [Equiv.symm_apply_apply]
  have hval : ∀ m : Fin (2 ^ 8),
      (BinaryField.equivFin (w := 8) (by decide)).symm m = byteToGF256 m.val := fun m => by
    have hm : m.val < 256 := m.isLt
    rw [BinaryField.equivFin_symm_eq_mk_polyOfCode, byteToGF256, Nat.mod_eq_of_lt hm]
  rw [hval]
  simp only [aesMixColumnsByte, aesMixColumns, Matrix.mulVec, dotProduct, aesMixColumnsMatrix,
    Matrix.of_apply, Fin.sum_univ_four, byteToGF256_xor, byteToGF256_mul, hval]

/-- Exact branch number of executable byte-level `aesMixColumnsByte`: `= 5`. -/
theorem branchNumber_aesMixColumnsByte : branchNumber aesMixColumnsByte = 5 := by
  have he0 : BinaryField.equivFin (w := 8) (by decide) 0 = 0 := by
    apply Fin.ext
    have h := BinaryField.val_equivFin_mk_polyOfCode (w := 8) (by decide) (by decide : 0 < 2 ^ 8)
    simpa only [polyOfCode_zero, map_zero, Fin.val_zero] using h
  have hfun : aesMixColumnsByte =
      fun y => fun r => BinaryField.equivFin (w := 8) (by decide)
        (aesMixColumns (fun j => (BinaryField.equivFin (w := 8) (by decide)).symm (y j)) r) :=
    funext aesMixColumnsByte_eq_congr
  rw [hfun, branchNumber_congr_equiv (BinaryField.equivFin (w := 8) (by decide)) he0 aesMixColumns]
  exact branchNumber_aesMixColumns

/-- `aesMixColumns` maps the zero column to the zero column. -/
@[simp, scoped grind =]
theorem aesMixColumns_zero : aesMixColumns 0 = 0 := by
  unfold aesMixColumns
  exact Matrix.mulVec_zero aesMixColumnsMatrix

/-- **AES 4-round Wide-Trail Theorem (differential MixColumns)**: every nonzero 4-round trail
through the actual AES `ShiftRows` and differential `MixColumns` layers over `GF(2⁸)` activates
**at least `25` S-boxes** ([DaemenRijmen2001], [DaemenRijmen2002], [NIST2023FIPS197], locator not
verified). -/
theorem wideTrail_aes_fourRound_activeSBoxes_ge_25
    (t : FourRoundTrail aesMixColumns) (hnonzero : t.inSB1 ≠ 0) :
    25 ≤ t.activeSBoxes :=
  wideTrail_fourRound_activeSBoxes_ge_25 aesMixColumns_zero isMDS_aesMixColumns t hnonzero

/-- **AES 4-round Wide-Trail Theorem (byte-level executable version)**: every nonzero 4-round
trail through `aesMixColumnsByte` activates **at least `25` S-boxes**. -/
theorem wideTrail_aesByte_fourRound_activeSBoxes_ge_25
    (t : FourRoundTrail aesMixColumnsByte) (hnonzero : t.inSB1 ≠ 0) :
    25 ≤ t.activeSBoxes := by
  have h0 : aesMixColumnsByte 0 = 0 := by
    funext r
    apply Fin.ext
    revert r
    decide +kernel
  have hMDS : IsMDS aesMixColumnsByte :=
    (isMDS_iff_branchNumber _).mpr branchNumber_aesMixColumnsByte
  exact wideTrail_fourRound_activeSBoxes_ge_25 h0 hMDS t hnonzero

/-- Non-vacuity witness: a concrete nonzero 4-round trail for executable `aesMixColumnsByte`
starting from a single active byte `(0, 0) = 1`. -/
private def aesByteConcreteFourRoundTrail : FourRoundTrail aesMixColumnsByte :=
  let s1 : State4x4 (Fin (2 ^ 8)) := fun r c => if r = 0 ∧ c = 0 then ⟨1, by decide⟩ else 0
  let s2 := mixColumns aesMixColumnsByte (shiftRows s1)
  let s3 := mixColumns aesMixColumnsByte (shiftRows s2)
  let s4 := mixColumns aesMixColumnsByte (shiftRows s3)
  { inSB1 := s1
    outSB1 := s1
    sb1_active := .refl s1
    inSB2 := s2
    round1_linear := rfl
    outSB2 := s2
    sb2_active := .refl s2
    inSB3 := s3
    round2_linear := rfl
    outSB3 := s3
    sb3_active := .refl s3
    inSB4 := s4
    round3_linear := rfl
    outSB4 := s4
    sb4_active := .refl s4 }

/-- Concrete checked non-vacuity witness: `aesByteConcreteFourRoundTrail` is nonzero and activates
`1 + 4 + 16 + 12 = 33 ≥ 25` S-boxes. -/
private example :
    aesByteConcreteFourRoundTrail.inSB1 ≠ 0 ∧ aesByteConcreteFourRoundTrail.activeSBoxes = 33 := by
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrFun (congrFun h0 0) 0
    exact (by decide : (⟨1, by decide⟩ : Fin (2 ^ 8)) ≠ 0) this
  · unfold aesByteConcreteFourRoundTrail FourRoundTrail.activeSBoxes
      stateWeight bundleWeight stateCol mixColumns shiftRows aesMixColumnsByte
      aesMixColsByteMatrix aesMixColsCoeffs
    decide +kernel

end AESMixColumns

end Cslib.Crypto.BlockCipher.Cryptanalysis
